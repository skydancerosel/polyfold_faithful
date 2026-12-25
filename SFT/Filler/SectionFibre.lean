import SFT.Filler.SectionFibreOps
import SFT.Filler.SectionFibreRetract
import SFT.Filler.SectionFibreLin
import SFT.Filler.SectionFibreGlue

/-!
# The change of the fibre to the forms along the building at the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 11.2; *Polyfold and SFT Notes II* (arXiv 1808.04939), Section 3.4;
HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6.

Let `ũ₀ = (a₀, u₀)` be the building at the centre of a chart, `Φ` the embedding of `Q`, and `w_p` the component in `ℝᴺ` of the glued map with the parameters `p`. The fibre of the bundle of the chart over `p`
consists of forms with values in the image of `T(ℝ × Q)` along the map `p` in `(ℝ × ℝᴺ) ⊗ ℂ`. Here it is identified with a space of forms along `ũ₀`, that is of forms of the bundle `mapBundle`.

On the core the linear map `T_{ũ₀}(ℝ × Q) → T_{w_p}(ℝ × Q)` is the complex linear part of the projection; near a pair of points of a neck it is the change `Dκ_j(w)⁻¹ Dκ_j(u₀)` of the chart `κ_j`,
applied to the value on `∂_s`; in between it is interpolated with a cut-off (`fibM`).

* `FibreChange`: the families `A(p)`, `B(p)` with their formulas.
* **`exists_fibreChange`**: they exist, for the data `SecCoord` of a chart at a building in all levels.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck (IsCutoff)
open SFT.Fredholm (Ambient tanMap)

local notation "β₀" => Real.smoothTransition

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData

/-! ## 1. Points near an end -/

/-- A property which holds near `x` holds on the disc at `x` for large `s`. -/
theorem exists_start {X : NodedSurface} {W : EndSystem X} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (h : W.IsDisk φ x) {P : X.S → Prop} (hP : ∀ᶠ y in 𝓝 x, P y) :
    ∃ s₀ : ℝ, ∀ z : ℝ × ℝ, s₀ ≤ z.1 → P (X.polar φ z) := by
  have h1 : Tendsto φ.symm (𝓝 0) (𝓝 x) := by
    have h2 := φ.continuousAt_symm (φ.map_source h.hol.1)
    rw [ContinuousAt, φ.left_inv h.hol.1, h.hol.2.1] at h2
    exact h2
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually hP)
  refine ⟨(1 - Real.log r) / (2 * Real.pi), fun z hz => h2 ?_⟩
  rw [dist_zero_right, GWMemoir.norm_expPolar, ← Real.lt_log_iff_exp_lt hr]
  have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).1 hz
  linarith

/-! ## 2. The linear algebra in the target -/

section Target

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

theorem fibLaw_ambient {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) (q : Q) : FibLaw 𝒜.aP 𝒜.aK (Φ q) :=
  ⟨ContinuousLinearMap.ext fun v => 𝒜.aP_aP v, ContinuousLinearMap.ext fun v => 𝒜.aK_aK v, ContinuousLinearMap.ext fun v => 𝒜.aP_aK v, ContinuousLinearMap.ext fun v => 𝒜.aK_aP v⟩

/-- The coordinates of `(ℝ × ℝᴺ) ⊗ ℂ`. -/
def crdL (N : ℕ) : Cx (RN N) ≃L[ℝ] Cx (Fin N → ℝ) :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (crdN N)).prodCongr ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (crdN N))

lemma crdL_mulI {N : ℕ} (z : Cx (RN N)) : crdL N (mulI _ z) = mulI _ (crdL N z) := Prod.ext (map_neg ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (crdN N)) z.2) rfl

lemma crdL_symm_mulI {N : ℕ} (z : Cx (Fin N → ℝ)) : (crdL N).symm (mulI _ z) = mulI _ ((crdL N).symm z) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, crdL_mulI, ContinuousLinearEquiv.apply_symm_apply]

/-- **The vectors `embC` in the coordinates are the vectors `(P z, -K z)`**, `z = (a, TΦ ξ)`. -/
theorem crdL_embC {N : ℕ} {φ : Q → RN N} (hφ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, RN N) φ) (𝒜 : Ambient J fun q => crdN N (φ q)) (q : Q) (v : ℝ × E) :
    crdL N (embC φ J.Jtilde q v) = upC 𝒜.aP 𝒜.aK (crdN N (φ q)) (Fredholm.Ambient.tv (fun q => crdN N (φ q)) q v.1 v.2) := by
  have h1 : dEmb E (fun q => crdN N (φ q)) q = (crdN N : RN N →L[ℝ] (Fin N → ℝ)).comp (dEmb E φ q) := by
    have h2 := mfderiv_comp q ((crdN N).differentiable (φ q)).mdifferentiableAt (hφ q)
    rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv] at h2
    exact h2
  have h3 : ∀ u : ℝ × E, (u.1, crdN N (dEmb E φ q u.2)) = Fredholm.Ambient.tv (fun q => crdN N (φ q)) q u.1 u.2 := fun u =>
    Prod.ext rfl (congrArg (fun L : E →L[ℝ] (Fin N → ℝ) => L u.2) h1).symm
  rw [upC_apply, 𝒜.aP_tv, 𝒜.aK_of (𝒜.aP_tv v.1 v.2), 𝒜.A_tv, embC_apply, hatV_apply, hatV_apply]
  refine Prod.ext (h3 v) ?_
  change (-(J.Jtilde q v).1, crdN N (-dEmb E φ q (J.Jtilde q v).2)) = _
  rw [map_neg]
  exact congrArg Neg.neg (h3 (J.Jtilde q v))

theorem exists_embC {N : ℕ} {φ : Q → RN N} (hφ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, RN N) φ) (𝒜 : Ambient J fun q => crdN N (φ q)) (q : Q) (z : ℝ × (Fin N → ℝ)) :
    ∃ v, upC 𝒜.aP 𝒜.aK (crdN N (φ q)) z = crdL N (embC φ J.Jtilde q v) := by
  obtain ⟨a, ξ, h1⟩ := 𝒜.exists_tv (q := q) z
  exact ⟨(a, ξ), by rw [crdL_embC hφ 𝒜, ← h1, (fibLaw_ambient 𝒜 q).upC_P]⟩

end Target

/-! ## 3. The families `A(p)`, `B(p)` -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (C : SecCoord X 𝒜 h)

/-- `1` for the points of the pair `j`. -/
def pairInd (X : ChartData δ) (x : (NodedSurface.sigma X.Y).S) (j : Pr X.B) : ℝ := by classical exact if ∃ b, pairPt (j, b) = x then 1 else 0

/-- The change `Dκ_j(w)⁻¹ Dκ_j(u)` of the chart at the pair `j`. -/
def chM (j : Pr X.B) (w u : Fin X.N → ℝ) : (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × (Fin X.N → ℝ) := idProd ((C.Λ.Θ' j w).comp (C.Λ.Θ j u))

/-- **The linear map from the tangent space at `u` to the one at `w`**, with the cut-offs `χ_j`. -/
abbrev fibG (w u : Fin X.N → ℝ) (χ : Pr X.B → ℝ) : (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × (Fin X.N → ℝ) := fibM 𝒜.aP 𝒜.aK (chM C) (w, u, χ)

/-- The component in `ℝᴺ` of the glued map at `y`, in the coordinates. -/
abbrev wC (X : ChartData δ) (p : X.Sp 0) (y : (NodedSurface.sigma X.Y).S) : Fin X.N → ℝ := crdN X.N (wAt X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) p.1 X.β y)

/-- The values of a form of `mapBundle`. -/
abbrev evM (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (y : (NodedSurface.sigma X.Y).S) : ((mapBundle 𝒜 h).sp 2 le_rfl) 0 →L[ℝ] E2 →L[ℝ] ℝ × (Fin X.N → ℝ) := (mapBundle 𝒜 h).ev le_rfl 0 y

/-- **The families of fibre maps** `A(p)` from the forms along the glued map to the forms along the building at the centre, and `B(p)` in the other direction. `χ` is the cut-off which is `β(s - s₀)` on the
two discs of a pair `j`, in the component `j`, and `0` elsewhere. -/
structure FibreChange where
  s₀ : ℝ
  one_le : 1 ≤ s₀
  χ : (NodedSurface.sigma X.Y).S → Pr X.B → ℝ
  cut : IsStepCut (endSystem δ X.hB) X.𝓕.𝔅.chart s₀ (pairInd X) χ
  /-- where `χ_j ≠ 0`, the map at the centre has values in the domain of the chart `κ_j` -/
  mem_K : ∀ y ∉ (endSystem δ X.hB).pts, ∀ j, χ y j ≠ 0 → X.B.u y ∈ C.Λ.K j
  A : X.Sp 0 → X.Fm 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0
  B : X.Sp 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0 →L[ℝ] X.Fm 0
  smooth_A : ScFibMap (E := X.Sp) X.tgtSet A
  smooth_B : ScFibMap (E := X.Sp) X.tgtSet B
  𝒱 : Set (X.Sp 0)
  nhds : 𝒱 ∈ 𝓝 X.center
  /-- **on the core** `B(p)` is the complex linear part of the projection -/
  B_core : ∀ p ∈ X.O ∩ 𝒱, ∀ η, ∀ y ∉ (endSystem δ X.hB).pts, y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1) → χ y = 0 → ∀ v,
    crdL X.N (evF 0 y (B p η) v) = upC 𝒜.aP 𝒜.aK (wC X p y) (fibG C (wC X p y) (emC X.L (X.B.u y)) 0 (evM 𝒜 h y η v))
  /-- **on the discs** `B(p)` is the interpolated map, applied to the value on `∂_s` -/
  B_disc : ∀ p ∈ X.O ∩ 𝒱, ∀ η, ∀ x ∈ (endSystem δ X.hB).pts, ∀ z : ℝ × ℝ, 1 ≤ z.1 → ∀ y, y = (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart x) z → y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1) →
    crdL X.N (evF 0 y (B p η) ((NodedSurface.sigma X.Y).ds (X.𝓕.𝔅.chart x) y)) =
      upC 𝒜.aP 𝒜.aK (wC X p y) (fibG C (wC X p y) (emC X.L (X.B.u y)) (χ y) (evM 𝒜 h y η ((NodedSurface.sigma X.Y).ds (X.𝓕.𝔅.chart x) y)))
  /-- `B(p)` is injective at the points used for the glued surface, with the left inverse `A(p)` -/
  A_B : ∀ p ∈ X.O ∩ 𝒱, ∀ η, ∀ y ∉ (endSystem δ X.hB).pts, y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1) → evM 𝒜 h y (A p (B p η)) = evM 𝒜 h y η
  /-- **on the fibre over `p` the inverse of `A(p)` is `B(p)`** -/
  B_A : ∀ p ∈ X.O ∩ 𝒱, ∀ ξ : X.Fm 0, hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar p.1) 0 ξ = ξ →
    (∀ y ∉ (endSystem δ X.hB).pts, y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1) → ∀ v, ∃ z, crdL X.N (evF 0 y ξ v) = upC 𝒜.aP 𝒜.aK (wC X p y) z) → B p (A p ξ) = ξ
  zero_A : ∀ p ∈ X.tgtSet, ∀ ξ, ∀ y ∉ (endSystem δ X.hB).pts, evF 0 y ξ = 0 → evM 𝒜 h y (A p ξ) = 0
  zero_B : ∀ p ∈ X.tgtSet, ∀ η, ∀ y ∉ (endSystem δ X.hB).pts, evM 𝒜 h y η = 0 → evF 0 y (B p η) = 0

theorem center_smooth (hs : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth) : X.center.1 ∈ (GSp δ X.hB X.N).smooth := by
  refine (GSp δ X.hB X.N).mem_smooth_iff.2 fun m => ?_
  obtain ⟨y, hy⟩ := ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).mem_smooth_iff.1 hs m
  refine ⟨((0, 0, (ZSp.par X.v₀, y)) : (GSp δ X.hB X.N) m), ?_⟩
  rw [ScBanach.prod_toBase]
  exact Prod.ext (ScBanach.const_toBase _ m 0) (by rw [ScBanach.prod_toBase]; exact Prod.ext (ScBanach.const_toBase _ m 0) ((ScBanach.prod_toBase _ _ m ((ZSp.par X.v₀, y) : (ZSp δ X.hB X.N) m)).trans (Prod.ext (ScBanach.const_toBase _ m _) hy)))

theorem contDiff_chM (j : Pr X.B) : ContDiff ℝ ∞ fun x : (Fin X.N → ℝ) × (Fin X.N → ℝ) => chM C j x.1 x.2 :=
  Fredholm.AsymMap.contDiff_idProd'.comp (((C.Λ.smooth_Θ' j).comp contDiff_fst).clm_comp ((C.Λ.smooth_Θ j).comp contDiff_snd))

/-- At `w = u` the change of the chart is the identity on the tangent space. -/
theorem chM_diag {j : Pr X.B} {q : Q} (hq : q ∈ C.Λ.K j) : chM C j (emC X.L q) (emC X.L q) * 𝒜.aP (emC X.L q) = 𝒜.aP (emC X.L q) := by
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨a, ξ, h1⟩ := 𝒜.exists_tv (q := q) w
  change chM C j _ _ (𝒜.aP _ w) = 𝒜.aP _ w
  rw [h1, chM, idProd_apply]
  refine Prod.ext rfl ?_
  change C.Λ.Θ' j _ (C.Λ.Θ j _ (tanMap E (emC X.L) q ξ)) = tanMap E (emC X.L) q ξ
  rw [C.Λ.Θ_tan j q hq, C.Λ.Θ'_chartD j q hq]

/-- An anti-linear form is determined by its value on `∂_s`. -/
theorem form_ext_ds {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {ξ ξ' : X.S → E2 →L[ℝ] F}
    (h1 : B.IsForm ξ) (h2 : B.IsForm ξ') {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hd : W.IsDisk φ x) {z : ℝ × ℝ} (hz : 0 ≤ z.1)
    (h : ξ (X.polar φ z) (X.ds φ (X.polar φ z)) = ξ' (X.polar φ z) (X.ds φ (X.polar φ z))) : ξ (X.polar φ z) = ξ' (X.polar φ z) := by
  have h0 : φ (X.polar φ z) ≠ 0 := by rw [hd.apply_polar hz]; exact expPolar_ne_zero z
  rw [← antiForm_eq h1 (hd.polar_notMem hz) hd.hol (hd.polar_mem hz) h0, h, antiForm_eq h2 (hd.polar_notMem hz) hd.hol (hd.polar_mem hz) h0]

/-- The operators `η ↦ (P η, -K η)` and `(x₁, x₂) ↦ ½ (P x₁ + K x₂)` between the forms of `mapBundle` and the forms with values in `(ℝ × ℝᴺ) ⊗ ℂ`. -/
theorem exists_upOp (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) :
    ∃ (I : ScOperator ((mapBundle 𝒜 h).sp 2 le_rfl) (((endSystem δ X.hB).cxBundle (Fin X.N → ℝ)).sp 2 le_rfl)) (D : ScOperator (((endSystem δ X.hB).cxBundle (Fin X.N → ℝ)).sp 2 le_rfl) ((mapBundle 𝒜 h).sp 2 le_rfl)),
      (∀ η y v, ((endSystem δ X.hB).cxBundle (Fin X.N → ℝ)).ev le_rfl 0 y (I 0 η) v = upC 𝒜.aP 𝒜.aK (emC X.L (X.B.u y)) (evM 𝒜 h y η v)) ∧
      ∀ ζ y v, evM 𝒜 h y (D 0 ζ) v = (1 / 2 : ℝ) • (𝒜.aP (emC X.L (X.B.u y)) (((endSystem δ X.hB).cxBundle (Fin X.N → ℝ)).ev le_rfl 0 y ζ v).1 +
        𝒜.aK (emC X.L (X.B.u y)) (((endSystem δ X.hB).cxBundle (Fin X.N → ℝ)).ev le_rfl 0 y ζ v).2) := by
  have hc : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {M : (Fin X.N → ℝ) → G}, ContDiff ℝ ∞ M → ∀ k, (endSystem δ X.hB).IsLoopCoeff k fun y => M (emC X.L (X.B.u y)) := fun {G} _ _ _ {M} hM k => by
    have h1 := ((h.isCylMap (k + 3) 0).target).coeff (by omega) 𝒜.emb.contMDiff hM
    have hkk : k ≤ k + 3 := Nat.le_add_right k 3
    refine ⟨fun y hy => ?_, fun x hx => ?_⟩
    · have : Nonempty (NodedSurface.sigma X.Y).S := ⟨y⟩
      exact LocClass.mono (X := (NodedSurface.sigma X.Y).conn) hkk (h1.loc y hy)
    · obtain ⟨φ, hφ, ρ, w, h2⟩ := h1.end_ x hx
      exact ⟨φ, hφ, ρ, w, h2.smooth, h2.per, P1WiEnd.mono hkk h2.cls⟩
  let M₁ : (Fin X.N → ℝ) → (ℝ × (Fin X.N → ℝ)) →L[ℝ] Cx (Fin X.N → ℝ) := fun q => upC 𝒜.aP 𝒜.aK q
  let M₂ : (Fin X.N → ℝ) → Cx (Fin X.N → ℝ) →L[ℝ] (ℝ × (Fin X.N → ℝ)) := fun q => (1 / 2 : ℝ) • ((𝒜.aP q).comp (ContinuousLinearMap.fst ℝ _ _) + (𝒜.aK q).comp (ContinuousLinearMap.snd ℝ _ _))
  have h1 : ContDiff ℝ ∞ M₁ := by
    have e : M₁ = fun q => (ContinuousLinearMap.inl ℝ (ℝ × (Fin X.N → ℝ)) (ℝ × (Fin X.N → ℝ))).comp (𝒜.aP q) - (ContinuousLinearMap.inr ℝ (ℝ × (Fin X.N → ℝ)) (ℝ × (Fin X.N → ℝ))).comp (𝒜.aK q) :=
      funext fun q => ContinuousLinearMap.ext fun z => by simp [M₁, upC]
    rw [e]
    exact (contDiff_const.clm_comp 𝒜.contDiff_aP).sub (contDiff_const.clm_comp 𝒜.contDiff_aK)
  have h2 : ContDiff ℝ ∞ M₂ := contDiff_const.smul (f := fun _ => (1 / 2 : ℝ)) ((𝒜.contDiff_aP.clm_comp contDiff_const).add (𝒜.contDiff_aK.clm_comp contDiff_const))
  obtain ⟨I, hI⟩ := EndSystem.exists_scOp_of_coeff (mapBundle 𝒜 h) ((endSystem δ X.hB).cxBundle (Fin X.N → ℝ)) (fun k => hc h1 k) le_rfl fun y _ v => ((fibLaw_ambient 𝒜 (X.B.u y)).mulI_upC v).symm
  obtain ⟨D, hD⟩ := EndSystem.exists_scOp_of_coeff ((endSystem δ X.hB).cxBundle (Fin X.N → ℝ)) (mapBundle 𝒜 h) (fun k => hc h2 k) le_rfl fun y _ v => by
    change (1 / 2 : ℝ) • (𝒜.aP _ (-v.2) + 𝒜.aK _ v.1) = 𝒜.aK _ ((1 / 2 : ℝ) • (𝒜.aP _ v.1 + 𝒜.aK _ v.2))
    rw [map_smul, map_add, 𝒜.aK_aP, 𝒜.aK_aK, map_neg, add_comm]
  exact ⟨I, D, fun η y v => congrArg (fun L => L v) (hI 0 η y), fun ζ y v => congrArg (fun L => L v) (hD 0 ζ y)⟩

/-- `½ (P x₁ + K x₂) = P z` for `(x₁, x₂) = (P z, -K z)`. -/
theorem half_upC (q : Q) (z : ℝ × (Fin X.N → ℝ)) : (1 / 2 : ℝ) • (𝒜.aP (emC X.L q) (upC 𝒜.aP 𝒜.aK (emC X.L q) z).1 + 𝒜.aK (emC X.L q) (upC 𝒜.aP 𝒜.aK (emC X.L q) z).2) = 𝒜.aP (emC X.L q) z := by
  rw [upC_apply, 𝒜.aP_aP, map_neg, 𝒜.aK_aK, neg_neg, ← two_smul ℝ, smul_smul]; norm_num

/-- **The families exist.** -/
theorem exists_fibreChange (hs : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth) : Nonempty (FibreChange C) := by
  classical
  obtain ⟨P, i1, i2, i3, 𝓖, f1, f2, f3⟩ := X.exists_family
  have hD := (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB).relOpen
  have hp₀ : X.center.1 ∈ (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB).U := tgtDom_of_mem X.center_mem
  have hsm := center_smooth (X := X) hs
  have hd : ∀ x ∈ (endSystem δ X.hB).pts, (endSystem δ X.hB).IsDisk (X.𝓕.𝔅.chart x) x := fun x hx => f1 ▸ 𝓖.disk x hx
  have hpt : ∀ y ∉ (endSystem δ X.hB).pts, y ∉ X.B.punct := fun y hy h => hy ((mem_pts_iff X.hB).2 (Or.inl h))
  -- the start of the cut-offs
  have k1 : ∀ q : Pr X.B × Bool, ∃ s₀ : ℝ, ∀ z : ℝ × ℝ, s₀ ≤ z.1 → (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt q)) z ∉ X.B.punct →
      X.B.u ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt q)) z) ∈ C.Λ.K q.1 := fun q => by
    obtain ⟨s₀, h1⟩ := exists_start (hd _ ((mem_pts_iff X.hB).2 (pairPt_mem q))) (C.Λ.near q)
    exact ⟨s₀, fun z hz hy => C.Λ.sub q (h1 z hz hy)⟩
  choose s hs' using k1
  obtain ⟨s₁, hs₁⟩ := (Set.finite_range s).bddAbove
  have hs₀ : (1 : ℝ) ≤ max 1 s₁ := le_max_left _ _
  obtain ⟨χ, hχ⟩ := exists_stepCut 𝓖.disk 𝓖.disj hs₀ (pairInd X)
  have hK : ∀ y ∉ (endSystem δ X.hB).pts, ∀ j, χ y j ≠ 0 → X.B.u y ∈ C.Λ.K j := fun y hy j hj => by
    rcases polar_or 𝓖.disk hy with h1 | ⟨x, hx, z, hz, rfl⟩
    · exact (hj (by rw [hχ.core y hy h1]; rfl)).elim
    · rw [hχ.disc x hx z (by linarith), Pi.smul_apply, smul_eq_mul] at hj
      have h2 : ∃ b, pairPt (j, b) = x := by
        by_contra hc
        exact right_ne_zero_of_mul hj (if_neg hc)
      obtain ⟨b, rfl⟩ := h2
      have h3 : max 1 s₁ ≤ z.1 := by
        by_contra hc
        exact left_ne_zero_of_mul hj (Real.smoothTransition.zero_of_nonpos (by linarith))
      rw [f1] at hy ⊢
      exact hs' (j, b) z ((hs₁ (mem_range_self _)).trans ((le_max_right _ _).trans h3)) (hpt _ hy)
  -- the maps
  let 𝓕 := 𝓖.withBase hD.isScDomain hp₀ hsm hs₀ hχ
  let L₃ : (RN X.N × RN X.N × (Pr X.B → ℝ)) →L[ℝ] (Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ) :=
    ((crdN X.N : RN X.N →L[ℝ] (Fin X.N → ℝ))).prodMap (((crdN X.N : RN X.N →L[ℝ] (Fin X.N → ℝ))).prodMap (ContinuousLinearMap.id ℝ _))
  have hu : ∀ y ∉ (endSystem δ X.hB).pts, crdN X.N (𝓖.w X.center.1 y) = emC X.L (X.B.u y) := fun y hy => by rw [f3 y hy]; rfl
  let S := (fun y => ((emC X.L (X.B.u y), emC X.L (X.B.u y), χ y) : (Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ))) '' {y | y ∉ (endSystem δ X.hB).pts}
  have hSb : Bornology.IsBounded S := by
    obtain ⟨C₀, hC₀⟩ := 𝓕.bounded_w hp₀
    refine (isBounded_iff_forall_norm_le).2 ⟨‖L₃‖ * C₀, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have e : ((emC X.L (X.B.u y), emC X.L (X.B.u y), χ y) : (Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ)) = L₃ (𝓕.w X.center.1 y) := by
      rw [← hu y hy]; rfl
    exact (congrArg norm e).le.trans <| (L₃.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC₀ y hy) (norm_nonneg _))
  obtain ⟨B₀, A₀, ε, hε, cB, cA, hBA⟩ := exists_fibreMaps (P := 𝒜.aP) (K := 𝒜.aK) (M := chM C) (Ω := range (emC X.L)) 𝒜.contDiff_aP 𝒜.contDiff_aK (contDiff_chM C)
    (by rintro _ ⟨q, rfl⟩; exact fibLaw_ambient 𝒜 q) hSb (by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨rfl, mem_range_self _, fun j hj => chM_diag C (hK y hy j hj)⟩)
  obtain ⟨MB, b1, b2⟩ := 𝓕.exists_realMul hD (S := fun q => B₀ (L₃ q)) (cB.comp L₃.contDiff)
  obtain ⟨MA, a1, a2⟩ := 𝓕.exists_realMul hD (S := fun q => A₀ (L₃ q)) (cA.comp L₃.contDiff)
  obtain ⟨T, hT⟩ := exists_postOp mulI_mulI mulI_mulI (endSystem δ X.hB) (L := (crdL X.N : Cx (RN X.N) →L[ℝ] Cx (Fin X.N → ℝ))) crdL_mulI le_rfl
  obtain ⟨T', hT'⟩ := exists_postOp mulI_mulI mulI_mulI (endSystem δ X.hB) (L := ((crdL X.N).symm : Cx (Fin X.N → ℝ) →L[ℝ] Cx (RN X.N))) crdL_symm_mulI le_rfl
  obtain ⟨I, D, hI, hDv⟩ := exists_upOp 𝒜 h
  have hL : ∀ p ∈ X.O, ∀ y ∉ (endSystem δ X.hB).pts, y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1) → L₃ (𝓕.w p.1 y) = (wC X p y, emC X.L (X.B.u y), χ y) := fun p hp y hy hyk =>
    Prod.ext (congrArg (crdN X.N) (f2 p hp y hy hyk)) (Prod.ext (hu y hy) rfl)
  -- the neighbourhood
  let r : ℝ := ε / (‖(crdN X.N : RN X.N →L[ℝ] (Fin X.N → ℝ))‖ + 1)
  have hr : 0 < r := by positivity
  let 𝒱 : Set (X.Sp 0) := {p | p.1 ∈ (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB).U → ∀ y ∉ (endSystem δ X.hB).pts, dist (𝓖.w p.1 y) (𝓖.w X.center.1 y) < r}
  have h𝒱 : 𝒱 ∈ 𝓝 X.center := (continuous_fst.tendsto X.center).eventually (eventually_nhdsWithin_iff.1 (𝓖.uniform hp₀ hr))
  have key := fun (p : X.Sp 0) (hp : p ∈ X.O ∩ 𝒱) (y : (NodedSurface.sigma X.Y).S) (hy : y ∉ (endSystem δ X.hB).pts) (hyk : y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1)) =>
    hBA (emC X.L (X.B.u y)) (χ y) ⟨y, hy, rfl⟩ (wC X p y) (by obtain ⟨q, hq⟩ := wAt_mem hp.1 y hy hyk; exact ⟨q, congrArg (crdN X.N) hq⟩) (by
      have h1 := hp.2 (tgtDom_of_mem hp.1) y hy
      rw [← hu y hy, wC, ← f2 p hp.1 y hy hyk, dist_eq_norm, ← map_sub]
      rw [dist_eq_norm] at h1
      have h2 := (crdN X.N : RN X.N →L[ℝ] (Fin X.N → ℝ)).le_opNorm (𝓖.w p.1 y - 𝓖.w X.center.1 y)
      have h3 : r * (‖(crdN X.N : RN X.N →L[ℝ] (Fin X.N → ℝ))‖ + 1) = ε := div_mul_cancel₀ _ (by positivity)
      have h4 := norm_nonneg (crdN X.N : RN X.N →L[ℝ] (Fin X.N → ℝ))
      refine lt_of_le_of_lt h2 ?_
      nlinarith [mul_le_mul_of_nonneg_left h1.le h4])
  -- the directions in which the values are multiplied by `B₀`, `A₀`
  let good : (NodedSurface.sigma X.Y).S → E2 → Prop := fun y v => χ y = 0 ∨ ∃ x ∈ (endSystem δ X.hB).pts, ∃ z : ℝ × ℝ, 1 ≤ z.1 ∧ y = (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart x) z ∧
    v = (NodedSurface.sigma X.Y).ds (X.𝓕.𝔅.chart x) y
  have ext_good : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : (endSystem δ X.hB).EndBundle F} {ξ ξ' : (NodedSurface.sigma X.Y).S → E2 →L[ℝ] F}, B.IsForm ξ → B.IsForm ξ' →
      ∀ y ∉ (endSystem δ X.hB).pts, (∀ v, good y v → ξ y v = ξ' y v) → ξ y = ξ' y := fun {F} _ _ _ {B ξ ξ'} h1 h2 y hy h3 => by
    rcases polar_or hd hy with h4 | ⟨x, hx, z, hz, rfl⟩
    · exact ContinuousLinearMap.ext fun v => h3 v (Or.inl (hχ.core y hy (by rw [f1]; exact h4)))
    · exact form_ext_ds h1 h2 (hd x hx) (by linarith) (h3 _ (Or.inr ⟨x, hx, z, hz, rfl, rfl⟩))
  let evG : (y : (NodedSurface.sigma X.Y).S) → (((endSystem δ X.hB).cxBundle (Fin X.N → ℝ)).sp 2 le_rfl) 0 →L[ℝ] E2 →L[ℝ] Cx (Fin X.N → ℝ) := fun y => ((endSystem δ X.hB).cxBundle (Fin X.N → ℝ)).ev le_rfl 0 y
  have mb : ∀ p ∈ X.O ∩ 𝒱, ∀ y ∉ (endSystem δ X.hB).pts, y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1) → ∀ η v, good y v →
      evG y (MB p.1 (I 0 η)) v = B₀ (wC X p y, emC X.L (X.B.u y), χ y) (upC 𝒜.aP 𝒜.aK (emC X.L (X.B.u y)) (evM 𝒜 h y η v)) := fun p hp y hy hyk η v hv => by
    rcases hv with h0 | ⟨x, hx, z, hz, rfl, rfl⟩
    · refine ((b2 p.1 (tgtDom_of_mem hp.1) (I 0 η)).1 y hy (fun v => ?_) v).trans ?_
      · rw [hL p hp.1 y hy hyk, hI]
        exact ((key p hp y hy hyk).2.2.2.2 h0).1 _
      · rw [hL p hp.1 y hy hyk, hI]
    · have h1 := (b2 p.1 (tgtDom_of_mem hp.1) (I 0 η)).2 x hx z hz
      change evG ((NodedSurface.sigma X.Y).polar (𝓖.φ x) z) _ ((NodedSurface.sigma X.Y).ds (𝓖.φ x) ((NodedSurface.sigma X.Y).polar (𝓖.φ x) z)) = B₀ (L₃ (𝓕.w p.1 ((NodedSurface.sigma X.Y).polar (𝓖.φ x) z)))
        (evG ((NodedSurface.sigma X.Y).polar (𝓖.φ x) z) (I 0 η) ((NodedSurface.sigma X.Y).ds (𝓖.φ x) ((NodedSurface.sigma X.Y).polar (𝓖.φ x) z))) at h1
      rw [f1] at h1
      refine h1.trans ?_
      rw [hL p hp.1 _ hy hyk]
      exact congrArg _ (hI η _ _)
  have ma : ∀ p ∈ X.O ∩ 𝒱, ∀ y ∉ (endSystem δ X.hB).pts, y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1) → ∀ ζ, (∀ v, good y v → ∃ z, evG y ζ v = upC 𝒜.aP 𝒜.aK (wC X p y) z) → ∀ v, good y v →
      evG y (MA p.1 ζ) v = A₀ (wC X p y, emC X.L (X.B.u y), χ y) (evG y ζ v) := fun p hp y hy hyk ζ hζ v hv => by
    rcases hv with h0 | ⟨x, hx, z, hz, rfl, rfl⟩
    · refine ((a2 p.1 (tgtDom_of_mem hp.1) ζ).1 y hy (fun v => ?_) v).trans ?_
      · obtain ⟨z, hz⟩ := hζ v (Or.inl h0)
        change A₀ (L₃ (𝓕.w p.1 y)) (mulI _ (evG y ζ v)) = mulI _ (A₀ (L₃ (𝓕.w p.1 y)) (evG y ζ v))
        rw [hL p hp.1 y hy hyk, hz]
        exact ((key p hp y hy hyk).2.2.2.2 h0).2 _
      · rw [hL p hp.1 y hy hyk]
    · have h1 := (a2 p.1 (tgtDom_of_mem hp.1) ζ).2 x hx z hz
      change evG ((NodedSurface.sigma X.Y).polar (𝓖.φ x) z) _ ((NodedSurface.sigma X.Y).ds (𝓖.φ x) ((NodedSurface.sigma X.Y).polar (𝓖.φ x) z)) = A₀ (L₃ (𝓕.w p.1 ((NodedSurface.sigma X.Y).polar (𝓖.φ x) z)))
        (evG ((NodedSurface.sigma X.Y).polar (𝓖.φ x) z) ζ ((NodedSurface.sigma X.Y).ds (𝓖.φ x) ((NodedSurface.sigma X.Y).polar (𝓖.φ x) z))) at h1
      rw [f1] at h1
      refine h1.trans ?_
      rw [hL p hp.1 _ hy hyk]
  let Am : X.Sp 0 → X.Fm 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0 := fun p => (D 0).comp ((MA p.1).comp (T 0))
  let Bm : X.Sp 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0 →L[ℝ] X.Fm 0 := fun p => (T' 0).comp ((MB p.1).comp (I 0))
  have eT : ∀ ξ y v, evG y (T 0 ξ) v = crdL X.N (evF 0 y ξ v) := fun ξ y v => congrArg (fun L => L v) (hT 0 ξ y)
  have eT' : ∀ ζ y v, crdL X.N (evF 0 y (T' 0 ζ) v) = evG y ζ v := fun ζ y v => (congrArg (fun L => crdL X.N (L v)) (hT' 0 ζ y)).trans ((crdL X.N).apply_symm_apply _)
  have vB : ∀ p ∈ X.O ∩ 𝒱, ∀ y ∉ (endSystem δ X.hB).pts, y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1) → ∀ η v, good y v →
      crdL X.N (evF 0 y (Bm p η) v) = B₀ (wC X p y, emC X.L (X.B.u y), χ y) (upC 𝒜.aP 𝒜.aK (emC X.L (X.B.u y)) (evM 𝒜 h y η v)) := fun p hp y hy hyk η v hv =>
    (eT' _ y v).trans (mb p hp y hy hyk η v hv)
  have vA : ∀ p ∈ X.O ∩ 𝒱, ∀ y ∉ (endSystem δ X.hB).pts, y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1) → ∀ ξ, (∀ v, good y v → ∃ z, crdL X.N (evF 0 y ξ v) = upC 𝒜.aP 𝒜.aK (wC X p y) z) → ∀ v, good y v →
      upC 𝒜.aP 𝒜.aK (emC X.L (X.B.u y)) (evM 𝒜 h y (Am p ξ) v) = A₀ (wC X p y, emC X.L (X.B.u y), χ y) (crdL X.N (evF 0 y ξ v)) := fun p hp y hy hyk ξ hξ v hv => by
    have h1 := ma p hp y hy hyk (T 0 ξ) (fun v hv => by rw [eT]; exact hξ v hv) v hv
    rw [eT] at h1
    obtain ⟨z, hz⟩ := hξ v hv
    obtain ⟨z', hz'⟩ := (key p hp y hy hyk).2.1 z
    have h2 : evM 𝒜 h y (Am p ξ) v = 𝒜.aP (emC X.L (X.B.u y)) z' := by
      refine (hDv (MA p.1 (T 0 ξ)) y v).trans ?_
      change (1 / 2 : ℝ) • (𝒜.aP _ (evG y (MA p.1 (T 0 ξ)) v).1 + 𝒜.aK _ (evG y (MA p.1 (T 0 ξ)) v).2) = _
      rw [h1, hz, hz']
      exact half_upC (X.B.u y) z'
    rw [h2, hz, hz']
    exact (fibLaw_ambient 𝒜 (X.B.u y)).upC_P z'
  have hU := relOpen_tgtSet (X := X)
  have hf : IsScSmooth (E := X.Sp) (F := GSp δ X.hB X.N) X.tgtSet fun p => p.1 := (ScBanach.prodFstOp _ _).isScSmooth hU.isScDomain
  have hid : IsScSmooth (E := X.Sp) (F := X.Sp) X.tgtSet id := isScSmooth_id hU.isScDomain
  have zA : ∀ p ∈ X.tgtSet, ∀ ξ, ∀ y ∉ (endSystem δ X.hB).pts, evF 0 y ξ = 0 → evM 𝒜 h y (Am p ξ) = 0 := fun p hp ξ y hy h0 => ContinuousLinearMap.ext fun v => by
    have h1 : ∀ v, evG y (T 0 ξ) v = 0 := fun v => by rw [eT, h0]; exact map_zero _
    have h2 : evG y (MA p.1 (T 0 ξ)) v = 0 := by
      refine ((a2 p.1 hp (T 0 ξ)).1 y hy (fun v => ?_) v).trans ?_
      · change A₀ _ (mulI _ (evG y (T 0 ξ) v)) = mulI _ (A₀ _ (evG y (T 0 ξ) v))
        rw [h1, map_zero, map_zero, map_zero]
      · change A₀ _ (evG y (T 0 ξ) v) = 0
        rw [h1, map_zero]
    refine (hDv (MA p.1 (T 0 ξ)) y v).trans ?_
    change (1 / 2 : ℝ) • (𝒜.aP _ (evG y (MA p.1 (T 0 ξ)) v).1 + 𝒜.aK _ (evG y (MA p.1 (T 0 ξ)) v).2) = 0
    rw [h2]; simp
  have zB : ∀ p ∈ X.tgtSet, ∀ η, ∀ y ∉ (endSystem δ X.hB).pts, evM 𝒜 h y η = 0 → evF 0 y (Bm p η) = 0 := fun p hp η y hy h0 => ContinuousLinearMap.ext fun v => by
    have h1 : ∀ v, evG y (I 0 η) v = 0 := fun v => (hI η y v).trans (by rw [h0]; exact map_zero _)
    refine (crdL X.N).injective ((eT' _ y v).trans (Eq.trans ?_ (map_zero _).symm))
    refine ((b2 p.1 hp (I 0 η)).1 y hy (fun v => ?_) v).trans ?_
    · change B₀ _ (mulI _ (evG y (I 0 η) v)) = mulI _ (B₀ _ (evG y (I 0 η) v))
      rw [h1, map_zero, map_zero, map_zero]
    · change B₀ _ (evG y (I 0 η) v) = 0
      rw [h1, map_zero]
  refine ⟨{ s₀ := max 1 s₁, one_le := hs₀, χ := χ, cut := f1 ▸ hχ, mem_K := hK, A := Am, B := Bm, smooth_A := ?_, smooth_B := ?_, 𝒱 := 𝒱, nhds := h𝒱, B_core := ?_, B_disc := ?_, A_B := ?_, B_A := ?_, zero_A := zA, zero_B := zB }⟩
  · exact ScFibMap.comp hU hU hid (mapsTo_id _) (ScFibMap.const hU D) (ScFibMap.comp hU hD hf (fun _ h => h) a1 (ScFibMap.const hU T))
  · exact ScFibMap.comp hU hU hid (mapsTo_id _) (ScFibMap.const hU T') (ScFibMap.comp hU hD hf (fun _ h => h) b1 (ScFibMap.const hU I))
  · intro p hp η y hy hyk h0 v
    rw [vB p hp y hy hyk η v (Or.inl h0), (key p hp y hy hyk).1, h0]
  · rintro p hp η x hx z hz y rfl hyk
    have hy := (hd x hx).polar_notMem (p := z) (by linarith)
    rw [vB p hp _ hy hyk η _ (Or.inr ⟨x, hx, z, hz, rfl, rfl⟩), (key p hp _ hy hyk).1]
  · intro p hp η y hy hyk
    refine ext_good (EndBundle.ev_mem_forms _ (Am p (Bm p η))).1 (EndBundle.ev_mem_forms _ η).1 y hy fun v hv => ?_
    have h1 := vA p hp y hy hyk (Bm p η) (fun v hv => ⟨_, (vB p hp y hy hyk η v hv).trans ((key p hp y hy hyk).1 _)⟩) v hv
    rw [vB p hp y hy hyk η v hv, (key p hp y hy hyk).2.2.1] at h1
    have h2 := congrArg Prod.fst h1
    rw [upC_apply, upC_apply] at h2
    have h3 := (EndBundle.ev_mem_forms (B := mapBundle 𝒜 h) (hℓ := le_rfl) (Am p (Bm p η))).1.proj hy v
    have h4 := (EndBundle.ev_mem_forms (B := mapBundle 𝒜 h) (hℓ := le_rfl) η).1.proj hy v
    exact h3.symm.trans (h2.trans h4)
  · intro p hp ξ hξ hv
    refine evF_ext fun y hy => ?_
    by_cases hyk : y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1)
    · refine ext_good (EndBundle.ev_mem_forms _ (Bm p (Am p ξ))).1 (EndBundle.ev_mem_forms _ ξ).1 y hy fun v hv' => (crdL X.N).injective ?_
      have h1 := vB p hp y hy hyk (Am p ξ) v hv'
      rw [vA p hp y hy hyk ξ (fun v _ => hv y hy hyk v) v hv'] at h1
      obtain ⟨z, hz⟩ := hv y hy hyk v
      refine h1.trans ((congrArg (fun u => B₀ _ (A₀ _ u)) hz).trans (((key p hp y hy hyk).2.2.2.1 z).trans hz.symm))
    · have h1 : evF 0 y ξ = 0 := (X.𝓕.𝔅.necks X.hB).ev_eq_zero mulI_mulI (crdCx X.N) X.hβ (hatPar_mem (mem_hatDom hp.1)) hξ hyk
      rw [h1]
      exact zB p (mem_tgtSet hp.1) _ y hy (zA p (mem_tgtSet hp.1) ξ y hy h1)

end SFT.Filler
