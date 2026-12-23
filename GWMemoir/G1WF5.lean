import GWMemoir.G1WF3
import GWMemoir.G1WF4

/-!
# The integral of `pr^*α` over the perturbed solution set for `M = T²`

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 9.5.6 (p. 439), Proposition
9.5.13 (1), Theorem 15.4.1 (pp. 701–702) and Theorem 16.6.6 (p. 739), for the bundle
`g1wBundle g1wPT2` over `|G1wObj × T²|`, the projection `pr : Z → T²` (`g1wPr`) and a smooth
`2`-form `α` on `T² = ℝ²/ℤ²`.

* `tameBranchedIntegralEff_eq`: over an effective ep-groupoid `∮ = ∫`.
* **`integral_g1wT`**: for a perturbed solution set `Q` of `g1wT` with the canonical orientation
  `T̂` of `(f, o)`, `∫_Q pr^*α = (1/2) · W · ∫_{T²} α`, where `W` is the signed weight for
  `T̂(1, z = 1, w = 0, m₀)` of the frame of the sheet `{(1, 1, 0)} × T²` given by an orthonormal
  basis `b` of `ℝ²`, at any one point `m₀`, and `∫_{T²} α` is taken for the orientation of `b`.
* **`frWt_g1wOne`**: `W = 2/24` if the frame is positive for the orientation of `ker (f - (σ, 0))'`
  induced by `o` for all branches `σ` (`G1wFrPos`), and `W = -2/24` if it is so for none.
* `d_g1wPrForm`: `pr^*α` is closed.
* **`g1w_integral_eq_of_pair`**: the integral is the same for every pair `(n, U)` that controls
  compactness and every admissible canonically oriented perturbation; `g1w_integral_add_d`: it does
  not change under `α ↦ pr^*α + dη`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization

local notation "Λ₁" => stdLattice 1

/-! ### The effective integral -/

/-- **`∮ = ∫` over an effective ep-groupoid** (Proposition 9.5.13 (1)). -/
theorem tameBranchedIntegralEff_eq {Obj Mor : Type} [TopologicalSpace Obj] [T2Space Obj]
    [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor]
    {X : EpGroupoid Obj Mor} {n : ℕ} {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] {Θ : Obj → ℚ}
    {T : Obj → X.PObj.OrTangent →₀ ℚ} (hX : X.IsEffective) (F : X.FormEval n Ω) (hn : 0 < n)
    (hΘ : X.IsBranchedEpSubgroupoid Θ) (hcpt : X.IsCompactBranched Θ) (hT : X.IsOrientation Θ T)
    (hloc : ∀ x ∈ EpGroupoid.supp Θ, ∃ C : X.OrientedTameStructure n Θ x, C.Represents T)
    (hlocL : ∀ x ∈ EpGroupoid.supp Θ, ∃ C : X.OrientedTameStructure n Θ x,
      C.Represents T ∧ C.rep.HasLUC) (w : Ω) :
    F.tameBranchedIntegralEff hn hΘ hcpt hT hlocL w = F.tameBranchedIntegral hn hΘ hcpt hT hloc w :=
  ((EpGroupoid.proposition_9_5_13_1 (F.sheetIntegration hn) hX hΘ hcpt hT _ _).2 w).symm

/-! ### The integral of `pr^*α` -/

/-- **The integral of `pr^*α` in the model** (Theorem 9.5.4, Definition 9.5.6), for every
orientation `T` of `Θ = Λ ∘ f`. -/
theorem tameBranchedIntegral_g1wPrRep
    {T : G1wObj × G1wT2 → (g1wXM g1wPT2).PObj.OrTangent →₀ ℚ}
    (hbr : (g1wXM g1wPT2).IsBranchedEpSubgroupoid
      fun y => (g1wLamW g1wPT2 (g1wFM g1wPT2 y) : ℚ))
    (hcp : (g1wXM g1wPT2).IsCompactBranched fun y => (g1wLamW g1wPT2 (g1wFM g1wPT2 y) : ℚ))
    (hor : (g1wXM g1wPT2).IsOrientation (fun y => (g1wLamW g1wPT2 (g1wFM g1wPT2 y) : ℚ)) T)
    (hloc : ∀ x ∈ EpGroupoid.supp (fun y => (g1wLamW g1wPT2 (g1wFM g1wPT2 y) : ℚ)),
      ∃ C : (g1wXM g1wPT2).OrientedTameStructure 2
        (fun y => (g1wLamW g1wPT2 (g1wFM g1wPT2 y) : ℚ)) x, C.Represents T)
    (b : OrthonormalBasis (Fin 2) ℝ (StdE 1)) (e₁ : StdE 1)
    (α : ManifoldForm 𝓘(ℝ, StdE 1) G1wT2 2)
    (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, StdE 1) ∞ α) :
    ((g1wStructure g1wPT2).toPolyfoldStructure.X.epFormsInftyEval 2).tameBranchedIntegral
        (Nat.succ_pos 1) hbr hcp hor hloc (g1wPrRep α hα) =
      (2 : ℝ)⁻¹ * G1WLat.frWt (T (g1wObjT e₁)) (g1wFrT b e₁) * g1wTInt Λ₁ b α := by
  have hper : ∀ (γ : (Λ₁).Λ) e, α (torusPi Λ₁ (γ +ᵥ e)) (fun j => b j) =
      α (torusPi Λ₁ e) fun j => b j := fun γ e => by
    have h : torusPi Λ₁ (γ +ᵥ e) = torusPi Λ₁ e := g1wT_pi_eq_iff.2 (by
      change (γ : StdE 1) + e - e ∈ (Λ₁).Λ
      rw [add_sub_cancel_right]; exact γ.2)
    exact congrArg (fun m => α m fun j => b j) h
  have key := (latticeSheet_g1wLamW b).integral_eq (T := T) Fact.out
    ((g1wStructure g1wPT2).toPolyfoldStructure.X.epFormsInftyEval 2) (Nat.succ_pos 1) hbr hcp hor
    hloc (g1wPrRep α hα) (g := fun e => α (torusPi Λ₁ e) fun j => b j)
    (continuous_g1wCoef Λ₁ hα fun j => b j) hper (fun e => ev_g1wPr b α hα e) e₁
  exact key

/-- **The integral over a solution set `(Λ, T)` of the model** (Definition 9.5.6): for the weights
`g1wLamW`, `∫ pr^*α = ∮ pr^*α = (1/2) · W · ∫_{T²} α`. -/
theorem integral_toCompact_g1wPrForm
    (P : ModelSolutionSet (g1wRep isLocallyRn_g1wPT2) 1) (hΛ : P.Λ = g1wLamW g1wPT2)
    (b : OrthonormalBasis (Fin 2) ℝ (StdE 1)) (e₁ : StdE 1)
    (α : ManifoldForm 𝓘(ℝ, StdE 1) G1wT2 2)
    (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, StdE 1) ∞ α) :
    P.toCompact.integral (g1wPrForm α hα) =
        (2 : ℝ)⁻¹ * G1WLat.frWt (P := (g1wXM g1wPT2).PObj) (P.T (g1wObjT e₁)) (g1wFrT b e₁) *
          g1wTInt Λ₁ b α ∧
      P.toCompact.integralEff (g1wPrForm α hα) = P.toCompact.integral (g1wPrForm α hα) := by
  have h1 := P.integral_toCompact (g1wPrRep α hα)
  have h2 := P.integralEff_toCompact (g1wPrRep α hα)
  have h3 : P.toSolution.integralEff ((g1wRep isLocallyRn_g1wPT2).S.A.X.proposition_7_4_10_of_isZhou
      (g1wRep isLocallyRn_g1wPT2).S.isZhou) (g1wPrRep α hα) =
      P.toSolution.integral (g1wPrRep α hα) :=
    tameBranchedIntegralEff_eq (isEffective_g1wXM (PM := g1wPT2)) _ _ _ _ _ _ _ _
  obtain ⟨Λ, hΛp, T, hbr, hcp, hor, hloc⟩ := P
  dsimp only at hΛ
  subst hΛ
  have h4 := tameBranchedIntegral_g1wPrRep hbr hcp hor hloc b e₁ α hα
  rw [g1wPrForm_eq_mk]
  exact ⟨h1.trans h4, h2.trans (h3.trans h1.symm)⟩

set_option maxHeartbeats 1600000 in
-- the model of the orientation is unfolded to `g1wAM g1wPT2`
/-- **The integral of `pr^*α`** (Definition 9.5.6): for a perturbed solution set `Q` of `g1wT`
over `T²` with the canonical orientation of `(f, o)`, `o` over the model `g1wRep`, there is a
canonical orientation `T̂` of `Θ = Λ ∘ f` for `o` with
`∫_Q pr^*α = (1/2) · W · ∫_{T²} α` for all smooth `2`-forms `α`, where `2 = ♯G_x` along the sheet
`{(1, z = 1, w = 0)} × T²` and `W` is the signed weight of the frame `b` of the sheet for `T̂` at
the point `(1, 1, 0, π e₁)`, for every `e₁`; the effective integral is the same. -/
theorem integral_g1wT {o : OrientationRep (g1wFredholmSection isLocallyRn_g1wPT2)}
    (ho : o.a = g1wRep isLocallyRn_g1wPT2)
    {Q : OrientedPerturbation (g1wFredholmSection isLocallyRn_g1wPT2).1 1}
    (ht : Q.t = g1wT g1wPT2) (hcan : IsCanonicalSolutionSet o Q)
    (b : OrthonormalBasis (Fin 2) ℝ (StdE 1)) :
    ∃ (hf : (g1wAM g1wPT2).B.IsScFredholmSection (g1wFM g1wPT2))
      (hsec : (g1wAM g1wPT2).B.HasScPlusSectionsThrough)
      (oo : ∀ y (hy : y ∈ (g1wAM g1wPT2).X.PObj.smoothSet), Orx (g1wFM g1wPT2) hf y hy)
      (T : (g1wAM g1wPT2).Obj → (g1wAM g1wPT2).X.PObj.OrTangent →₀ ℚ),
      HEq oo o.o ∧ IsCanonicalFor (g1wLamW g1wPT2) hf hsec oo 2 T ∧
      ∀ (e₁ : StdE 1) (α : ManifoldForm 𝓘(ℝ, StdE 1) G1wT2 2)
        (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, StdE 1) ∞ α),
        Q.integral (g1wPrForm α hα) = (2 : ℝ)⁻¹ *
            G1WLat.frWt (P := (g1wXM g1wPT2).PObj) (T (g1wObjT e₁)) (g1wFrT b e₁) *
              g1wTInt Λ₁ b α ∧
          Q.integralEff (g1wPrForm α hα) = Q.integral (g1wPrForm α hα) := by
  obtain ⟨a, ha, hF, hsec, t, hot, oo, hoo⟩ := o
  dsimp only at ho
  subst ho
  obtain ⟨P, hP, rfl⟩ := hcan
  have hΛ : P.Λ = g1wLamW g1wPT2 := eq_g1wLamW_of_mk_eq P.isScPlusMultisection ht
  refine ⟨hF.2, hsec, oo, P.T, HEq.rfl, ?_, fun e₁ α hα =>
    integral_toCompact_g1wPrForm P hΛ b e₁ α hα⟩
  have hP' : IsCanonicalFor P.Λ hF.2 hsec oo 2 P.T := hP
  rw [hΛ] at hP'
  exact hP'

/-! ### The sign -/

theorem range_g1wObjT : range g1wObjT = (fun m : G1wT2 => (g1wOne, m)) '' univ := by
  ext y
  constructor
  · rintro ⟨e, rfl⟩; exact ⟨_, mem_univ _, rfl⟩
  · rintro ⟨m, -, rfl⟩
    obtain ⟨e, rfl⟩ := torus_pi_surjective Λ₁ m
    exact ⟨e, rfl⟩

open scoped Classical in
/-- **The signed weight of the frame of the sheet**: `2/24` if the frame is positive for the
orientations of `ker (f - (σ, 0))'` for all `σ` with `det D((z, w) ↦ (-σ(z), w)) < 0`, and `-2/24` if
it is so for none; the `σ` which occur are the branches of `Λ` through `(1, 1, 0)`. -/
theorem frWt_g1wOne {hf : (g1wAM g1wPT2).B.IsScFredholmSection (g1wFM g1wPT2)}
    {hsec : (g1wAM g1wPT2).B.HasScPlusSectionsThrough}
    {oo : ∀ y (hy : y ∈ (g1wAM g1wPT2).X.PObj.smoothSet), Orx (g1wFM g1wPT2) hf y hy}
    {T : (g1wAM g1wPT2).Obj → (g1wAM g1wPT2).X.PObj.OrTangent →₀ ℚ}
    (hT : IsCanonicalFor (g1wLamW g1wPT2) hf hsec oo 2 T) (e : StdE 1)
    (v : Fin 2 → (g1wAM g1wPT2).X.PObj.TangentSpace) (P : Prop)
    (hsgn : ∀ (σ : ℂ → ℂ) (hσ : ContDiff ℝ ∞ σ) (h : σ 1 = 0),
      Bijective (fderiv ℝ (g1wSub σ) g1wOne.2) →
      LinearMap.det (fderiv ℝ (g1wSub σ) g1wOne.2 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) < 0 →
      (G1wFrPos isLocallyRn_g1wPT2 hsec oo (torusPi Λ₁ e) hσ h v ↔ P)) :
    G1WLat.frWt (P := (g1wXM g1wPT2).PObj) (T (g1wObjT e)) v =
      if P then 2 / 24 else -(2 / 24) := by
  obtain ⟨V, σ, h, hzV, hyO, hO, hrep⟩ :=
    exists_isLocalRepOn_g1wLamW (PM := g1wPT2) g1wOne (torusPi Λ₁ e)
  have hw : g1wLamW g1wPT2 (g1wFM g1wPT2 (g1wObjT e)) = 2 / 24 :=
    g1wLamW_g1wFM_one (PM := g1wPT2) (torusPi Λ₁ e)
  have hy : (g1wObjT e : (g1wAM g1wPT2).Obj) ∈ EpGroupoid.supp
      (fun z : (g1wAM g1wPT2).Obj => ((g1wLamW g1wPT2 (g1wFM g1wPT2 z) : ℚ≥0) : ℚ)) := by
    change (0 : ℚ) < ((g1wLamW g1wPT2 (g1wFM g1wPT2 (g1wObjT e)) : ℚ≥0) : ℚ)
    rw [hw]; norm_num
  obtain ⟨W, hW, hyW, hΘ⟩ := g1w_weight_near e
  have key := frWt_canonical (A := g1wAM g1wPT2) hT hy
    (mem_smoothSet_g1wAM isLocallyRn_g1wPT2 _) hW hyW (mem_range_self e) hΘ hO hyO hrep
    (fun l => IsScPlusSectionOn.of_isScPlusSection (isScPlusSection_g1wBrM (h.smooth l))
      isOpen_univ) v P (fun l hl => by
      have h0 : σ l 1 = 0 :=
        ((g1wFM_eq_g1wBrM_iff (PM := g1wPT2) (σ l) g1wOne (torusPi Λ₁ e)).1 hl).2
      obtain ⟨hA, hdet⟩ := g1wSub_deriv h (x := g1wOne.2) hzV h0
      rw [range_g1wObjT]
      exact hsgn (σ l) (h.smooth l) h0 hA hdet)
  refine key.trans ?_
  rw [hw]
  split_ifs <;> norm_num

/-! ### Closedness -/

/-- Three vectors of `ℝ²` are dependent. -/
theorem g1w_not_linearIndependent_three (v : Fin 3 → StdE 1) : ¬ LinearIndependent ℝ v := fun h => by
  have h1 := h.fintype_card_le_finrank
  have h2 : finrank ℝ (StdE 1) = 2 := by simp
  rw [h2, Fintype.card_fin] at h1
  omega

/-- Every smooth `2`-form on `T²` is closed. -/
theorem extDeriv_g1wT2 (α : ManifoldForm 𝓘(ℝ, StdE 1) G1wT2 2) : ManifoldForm.extDeriv α = 0 := by
  funext x
  ext v
  exact AlternatingMap.map_linearDependent (K := ℝ) (M := StdE 1)
    (ManifoldForm.extDeriv α x).toAlternatingMap v (g1w_not_linearIndependent_three v)

/-- A smooth `2`-form on `T²` is a closed sc-form. -/
theorem d_toScForm_g1wT2 (α : ManifoldForm 𝓘(ℝ, StdE 1) G1wT2 2)
    (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, StdE 1) ∞ α) :
    ScForm.d (toScForm 𝓘(ℝ, StdE 1) G1wT2 (Homeomorph.refl G1wT2) α hα) = 0 :=
  d_toScForm_eq_zero (Homeomorph.refl G1wT2) hα
    (extD_formFamily_eq_zero (Homeomorph.refl G1wT2) hα (extDeriv_g1wT2 α))

/-- `d ∘ f̂^* = f̂^* ∘ d` on closed forms (2021 p. 721). -/
theorem g1w_d_pullback {Z W' : Type} [TopologicalSpace Z] [TopologicalSpace W']
    {c : PolyfoldClass Z} {d : PolyfoldClass W'} (ev : ScMap c d) {k : ℕ} {τ : ScForm d k}
    (hτ : ScForm.d τ = 0) : ScForm.d (ScMap.pullback ev k τ) = 0 := by
  have h := LinearMap.congr_fun (ScMap.d_comp_pullback ev k) τ
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hτ, map_zero] at h
  exact h

/-- **`pr^*α` is closed.** -/
theorem d_g1wPrForm (α : ManifoldForm 𝓘(ℝ, StdE 1) G1wT2 2)
    (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, StdE 1) ∞ α) : ScForm.d (g1wPrForm α hα) = 0 := by
  have h := g1w_d_pullback (c := (g1wBundle g1wPT2).polyfold)
    (d := manifoldClass 𝓘(ℝ, StdE 1) G1wT2 (Homeomorph.refl G1wT2)) (g1wPr g1wPT2)
    (d_toScForm_g1wT2 α hα)
  exact h

/-! ### Every admissible perturbation -/

variable {n : (g1wAM g1wPT2).E.toEpGroupoid.OrbitSpace → ℝ}
  {U : Set (g1wAM g1wPT2).X.OrbitSpace}

/-- The integrals of a closed `2`-form over two canonically oriented perturbed solution sets, one
admissible for `(n, U)` and one for `(g1wNorm, Z)`, agree (Theorem 16.6.6). -/
theorem g1w_integral_eq_norm {o : OrientationRep (g1wFredholmSection isLocallyRn_g1wPT2)}
    (H : CanonicalGermInput o (1 + 1))
    (hcc : (g1wFredholmSection isLocallyRn_g1wPT2).1.ControlsCompactness n U)
    {Q Q₁ : OrientedPerturbation (g1wFredholmSection isLocallyRn_g1wPT2).1 1}
    (hQ : Q.IsAdmissible n U) (hcan : IsCanonicalSolutionSet o Q)
    (a₁ : Q₁.IsAdmissible (g1wNorm g1wPT2) univ) (c₁ : IsCanonicalSolutionSet o Q₁)
    (τ : ScForm (g1wBundle g1wPT2).polyfold (1 + 1)) (hτ : ScForm.d τ = 0) :
    Q.integral τ = Q₁.integral τ ∧ Q.integralEff τ = Q₁.integralEff τ := by
  have h1 := admitsBumpFunctions_g1wBundle isLocallyRn_g1wPT2
  have h2 := g1wBundle_boundary_eq_empty isLocallyRn_g1wPT2
  have h3 := hasCompactSolutionSet_g1wFredholmSection isLocallyRn_g1wPT2
  have h4 := controlsCompactness_g1wNorm isLocallyRn_g1wPT2
  exact integral_eq_of_pairs h1 h2 h3 hcc h4 H hQ hcan a₁ c₁ τ hτ

/-- `exists_canonical_g1wT` for a parameter space of dimension `d = m' + 1`. -/
theorem exists_canonical_g1wT_of_eq {M : Type} [TopologicalSpace M] [T2Space M]
    [ParacompactSpace M] [SecondCountableTopology M] [CompactSpace M] {PM : MPolyfold M} {d m' : ℕ}
    (hd : d = m' + 1) (hM : IsLocallyRn PM d) {o : OrientationRep (g1wFredholmSection hM)}
    (H : CanonicalGermInput o (m' + 1)) :
    ∃ Q : OrientedPerturbation (g1wFredholmSection hM).1 m', Q.t = g1wT PM ∧
      Q.IsAdmissible (g1wNorm PM) (univ : Set (g1wAM PM).X.OrbitSpace) ∧
      IsCanonicalSolutionSet o Q := by
  subst hd
  exact exists_canonical_g1wT hM H

/-- **The integral of a closed `2`-form is the same for every pair that controls compactness and
every admissible canonically oriented perturbation** (Theorem 16.6.6), and it is the integral over
a perturbed solution set of `g1wT`. -/
theorem g1w_integral_eq_of_pair {o : OrientationRep (g1wFredholmSection isLocallyRn_g1wPT2)}
    (ho : o.a = g1wRep isLocallyRn_g1wPT2)
    (hcc : (g1wFredholmSection isLocallyRn_g1wPT2).1.ControlsCompactness n U)
    {Q : OrientedPerturbation (g1wFredholmSection isLocallyRn_g1wPT2).1 1}
    (hQ : Q.IsAdmissible n U) (hcan : IsCanonicalSolutionSet o Q) :
    ∃ Q₁ : OrientedPerturbation (g1wFredholmSection isLocallyRn_g1wPT2).1 1,
      Q₁.t = g1wT g1wPT2 ∧ IsCanonicalSolutionSet o Q₁ ∧
      ∀ τ : ScForm (g1wBundle g1wPT2).polyfold (1 + 1), ScForm.d τ = 0 →
        Q.integral τ = Q₁.integral τ ∧ Q.integralEff τ = Q₁.integralEff τ := by
  have H : CanonicalGermInput o (1 + 1) := canonicalGermInput_g1wRep isLocallyRn_g1wPT2 ho
  have h9 := exists_canonical_g1wT_of_eq (m' := 1) (by rfl) isLocallyRn_g1wPT2 H
  obtain ⟨Q₁, ht, a₁, c₁⟩ := h9
  have h10 := g1w_integral_eq_norm H hcc hQ hcan a₁ c₁
  refine ⟨Q₁, ht, c₁, ?_⟩
  exact h10

/-- **`∫_Q (τ + dη) = ∫_Q τ`** (Theorem 16.6.6: `∂Z = ∅`). -/
theorem g1w_integral_add_d {o : OrientationRep (g1wFredholmSection isLocallyRn_g1wPT2)}
    (ho : o.a = g1wRep isLocallyRn_g1wPT2)
    (Q : OrientedPerturbation (g1wFredholmSection isLocallyRn_g1wPT2).1 1)
    (τ : ScForm (g1wBundle g1wPT2).polyfold (1 + 1)) (η : ScForm (g1wBundle g1wPT2).polyfold 1) :
    Q.integral (τ + ScForm.d η) = Q.integral τ ∧ Q.integralEff (τ + ScForm.d η) = Q.integralEff τ := by
  have H : CanonicalGermInput o (1 + 1) := canonicalGermInput_g1wRep isLocallyRn_g1wPT2 ho
  have h1 := g1wBundle_boundary_eq_empty isLocallyRn_g1wPT2
  have h2 := controlsCompactness_g1wNorm isLocallyRn_g1wPT2
  exact (theorem_16_6_6_wellDefined_unconditional h1 h2.1 h2.2.1 h2 H).2.2 Q τ η

end GWMemoir
