import SFT.Orientation.NearPath
import SFT.Orientation.NearbyMap
import SFT.Orientation.CentreTwist
import SFT.Orientation.CentreNear

/-!
# The comparison along a path: a rotation and a multiplication

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6.

The operator at a point `p` of a chart is compared with the operator at the centre by the maps `Γ_p` on the forms. For one floor without nodes the values of `Γ_p` are the complex linear parts of the projections `T_{u₀(y)} → T_{u_p(y)}`.

* `fibG_eq_cxFull`: without interfaces and nodes the change of the fibres is `cxFull`.
* `CentreSetup.eventually_fibre`: near the centre all forms are values of `A(p)`.
* **`Orientation.DiffCoeff.continuous_secs`**, **`Orientation.DiffCoeff.continuous_forms`**: multiplications by a family of coefficients with a derivative in `t` are continuous in the norm.
* `Orientation.cxMid`: the multiplication which remains after the rotation; `cxNear_cxMid`, `cxMid_aK`.
* **`CentreSetup.fibre_factor`**: the maps on the forms are a rotation, followed by the multiplication `cxMid`.
* **`CentreSetup.fibre_value`**: `(Γ_p η)(y) v = N(u_p(y), u₀(y)) η(y)(χ_v v)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open Fredholm EndSystem EndSystem.EndBundle Orientation SFT.Glue BuildingDisks NodedSurface ChartData Filler SecCoord Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The values of `Γ_p` -/

/-- Without interfaces and nodes the change of the fibres is the completed complex linear part of the projection. -/
theorem fibG_eq_cxFull {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (C : SecCoord X 𝒜 h) [IsEmpty (Pr X.B)] (w u : Fin X.N → ℝ) (χ : Pr X.B → ℝ) (hw : ∃ q : Q, emC X.L q = w) (hu : ∃ q : Q, emC X.L q = u) :
    fibG C w u χ = cxFull 𝒜 (w, u) := by
  obtain ⟨q, rfl⟩ := hw
  obtain ⟨q', rfl⟩ := hu
  refine ContinuousLinearMap.ext fun v => ?_
  rw [cxFull_apply]
  simp only [fibG, fibM, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, one_smul, add_zero]
  change 𝒜.aP (emC X.L q) (cxNear 𝒜 (emC X.L q, emC X.L q') (𝒜.aP (emC X.L q') v)) + ((v - 𝒜.aP (emC X.L q') v) - 𝒜.aP (emC X.L q) (v - 𝒜.aP (emC X.L q') v)) = _
  rw [cxNear_aP, aP_cxNear]

/-! ## 2. Multiplications which are continuous in the norm -/

namespace Orientation

section Norm

variable {X : NodedSurface} {W : EndSystem X} {φ : X.S → OpenPartialHomeomorph X.S ℂ} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}

/-- Operators which become multiplications after embeddings into spaces of maps are continuous in the norm. -/
theorem DiffCoeff.continuous_of_free (hφ : ∀ x ∈ W.pts, X.IsHolChart (φ x) x) {c : ℝ → X.S → F →L[ℝ] G} (hc : DiffCoeff W φ c) {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (I : E₁ →L[ℝ] (W.free.sp F ℓ hℓ) m) (I' : E₂ →L[ℝ] (W.free.sp G ℓ hℓ) m) {K : ℝ} (hK : ∀ v, ‖v‖ ≤ K * ‖I' v‖) {T : ℝ → E₁ →L[ℝ] E₂}
    (hT : ∀ t ζ, ∀ y ∉ W.pts, W.free.ev G hℓ m y (I' (T t ζ)) = c t y (W.free.ev F hℓ m y (I ζ))) : Continuous T := by
  obtain ⟨h1, c', h2, h3⟩ := hc
  choose A hA using fun t => (h1.isCoeff hφ t).exists_op hℓ
  have hAc : Continuous fun t => A t m := StrongCoeff.continuous_mul hφ h2 h3 hℓ m fun t v y _ => hA t m v y
  have e : ∀ t ζ, I' (T t ζ) = A t m (I ζ) := fun t ζ => EndSystem.ev_injective fun y => by
    by_cases hy : y ∈ W.pts
    · rw [free_zero _ hy, free_zero _ hy]
    · rw [hT t ζ y hy, hA]
  refine continuous_iff_continuousAt.2 fun t₀ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h4 : Tendsto (fun t => |K| * (‖A t m - A t₀ m‖ * ‖I‖)) (𝓝 t₀) (𝓝 0) := by
    have := ((tendsto_iff_norm_sub_tendsto_zero.1 (hAc.tendsto t₀)).mul_const ‖I‖).const_mul |K|
    simpa using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ζ => ?_) h4
  calc ‖(T t - T t₀) ζ‖ ≤ |K| * ‖I' ((T t - T t₀) ζ)‖ := (hK _).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _))
    _ = |K| * ‖(A t m - A t₀ m) (I ζ)‖ := by rw [_root_.sub_apply, map_sub, e, e]; rfl
    _ ≤ |K| * (‖A t m - A t₀ m‖ * (‖I‖ * ‖ζ‖)) := by gcongr; exact ((A t m - A t₀ m).le_opNorm _).trans (by gcongr; exact I.le_opNorm ζ)
    _ = _ := by ring

/-- **Multiplications of sections** by a family of coefficients with a derivative in `t` are continuous in the norm. -/
theorem DiffCoeff.continuous_secs (hφ : ∀ x ∈ W.pts, X.IsHolChart (φ x) x) {B : W.EndBundle F} (hB : B.IsMatched) (hD : W.D = ∅) {c : ℝ → X.S → F →L[ℝ] F} (hc : DiffCoeff W φ c)
    {T : ℝ → (sec hB ℓ hℓ) m →L[ℝ] (sec hB ℓ hℓ) m} (hT : ∀ t ζ, ∀ y ∉ W.pts, sev hB hℓ m y (T t ζ) = c t y (sev hB hℓ m y ζ)) : Continuous T := by
  obtain ⟨I, I', hI, hI'⟩ := exists_free (F := F) hℓ hD
  have hinv : ∀ v : (W.sp F ℓ hℓ) m, I' m (I m v) = v := fun v => EndSystem.ev_injective fun y => by rw [hI', hI]
  have hv : ∀ (v : (sec hB ℓ hℓ) m) y, W.free.ev F hℓ m y ((I m ∘L incS hB hℓ m) v) = sev hB hℓ m y v := fun v y => hI m _ y
  refine hc.continuous_of_free hφ (I m ∘L incS hB hℓ m) (I m ∘L incS hB hℓ m) (K := ‖I' m‖) (fun v => ?_) fun t ζ y hy => by rw [hv, hv, hT t ζ y hy]
  have h1 := (I' m).le_opNorm (I m (incS hB hℓ m v))
  rwa [hinv] at h1

/-- **Multiplications of forms** by a family of coefficients with a derivative in `t` are continuous in the norm. -/
theorem DiffCoeff.continuous_forms (hφ : ∀ x ∈ W.pts, X.IsHolChart (φ x) x) (B : W.EndBundle F) {c : ℝ → X.S → F →L[ℝ] F} (hc : DiffCoeff W φ c)
    {T : ℝ → (B.sp ℓ hℓ) m →L[ℝ] (B.sp ℓ hℓ) m} (hT : ∀ t ζ, ∀ y ∉ W.pts, ∀ v, B.ev hℓ m y (T t ζ) v = c t y (B.ev hℓ m y ζ v)) : Continuous T := by
  classical
  obtain ⟨h1, c', h2, h3⟩ := hc
  have he := strongSubst_id hφ
  have hd := strongDiff_id hφ
  have hlin : ∀ y, ∃ L : (F →L[ℝ] F) →L[ℝ] ((W.cov.Idx → F) →L[ℝ] W.cov.Idx → F), ∀ (d : ℝ → X.S → F →L[ℝ] F) t, formCoef B (fun _ y => y) (fun _ _ => ContinuousLinearMap.id ℝ E2) d t y = L (d t y) := fun y =>
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun C => formCoef B (fun _ y => y) (fun _ _ => ContinuousLinearMap.id ℝ E2) (fun _ _ => C) 0 y
        map_add' := fun C C' => by
          simp only [formCoef, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [← ContinuousLinearMap.add_comp, ← ContinuousLinearMap.comp_add]
          congr 2
          simp only [ContinuousLinearMap.add_comp, smul_add]
          abel
        map_smul' := fun r C => by
          simp only [formCoef, Finset.smul_sum, RingHom.id_apply]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          refine ContinuousLinearMap.ext fun u => ?_
          generalize ((W.part a y * EndBundle.cf b y) • EndBundle.lam (W.cov.ch b) y (ContinuousLinearMap.id ℝ E2 (X.ds (W.cov.ch a) y))).re = α
          generalize ((W.part a y * EndBundle.cf b y) • EndBundle.lam (W.cov.ch b) y (ContinuousLinearMap.id ℝ E2 (X.ds (W.cov.ch a) y))).im = β
          simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply, _root_.smul_apply]
          rw [smul_comm α r, smul_comm β r, ← smul_sub, map_smul] }, fun d t => rfl⟩
  have hc' : DiffCoeff W φ (formCoef B (fun _ y => y) (fun _ _ => ContinuousLinearMap.id ℝ E2) c) := by
    refine ⟨strongCoeff_formCoef B he hd h1, _, strongCoeff_formCoef B he hd h2, fun t y hy => ?_⟩
    obtain ⟨L, hL⟩ := hlin y
    simp only [hL]
    exact L.hasFDerivAt.comp_hasDerivAt t (h3 t y hy)
  refine hc'.continuous_of_free hφ (B.tup hℓ m) (B.tup hℓ m) (K := 1) (fun v => (one_mul _).symm.le) fun t ζ y hy => ?_
  rw [formCoef_apply B he c t hy, B.ev_tup]
  exact congrArg _ (ContinuousLinearMap.ext fun v => hT t ζ y hy v)

end Norm

end Orientation

/-! ## 3. The multiplication which remains after the rotation -/

namespace Orientation

section Mid

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)

/-- `N(w, u)⁻¹ N(w, u') N(u, u')⁻¹`, for the triple `(w, u, u')`. -/
def cxMid (z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) := cxInv 𝒜 (z.1, z.2.1) ∘L cxNear 𝒜 (z.1, z.2.2) ∘L cxInv 𝒜 (z.2.1, z.2.2)

theorem contDiff_cxMid : ContDiff ℝ ∞ (cxMid 𝒜) :=
  ((contDiff_cxInv 𝒜).comp (contDiff_fst.prodMk contDiff_snd.fst)).clm_comp (((contDiff_cxNear 𝒜).comp (contDiff_fst.prodMk contDiff_snd.snd)).clm_comp ((contDiff_cxInv 𝒜).comp contDiff_snd))

lemma cxMid_apply (w u u' : ι → ℝ) (v : ℝ × (ι → ℝ)) : cxMid 𝒜 (w, u, u') v = cxInv 𝒜 (w, u) (cxNear 𝒜 (w, u') (cxInv 𝒜 (u, u') v)) := rfl

variable {q₁ q₀ q₂ : Q} (v : ℝ × (ι → ℝ))

/-- **The factorization at a point.** -/
theorem cxMid_cxNear (h : ‖cxFull 𝒜 (Φ q₀, Φ q₂) - 1‖ ≤ 1 / 2) (hv : 𝒜.aP (Φ q₂) v = v) : cxMid 𝒜 (Φ q₁, Φ q₀, Φ q₂) (cxNear 𝒜 (Φ q₀, Φ q₂) v) = cxInv 𝒜 (Φ q₁, Φ q₀) (cxNear 𝒜 (Φ q₁, Φ q₂) v) := by
  rw [cxMid_apply, cxInv_cxNear 𝒜 v h hv]

/-- With `N(w, u)` in front only `N(w, u')` remains. -/
theorem cxNear_cxMid (h : ‖cxFull 𝒜 (Φ q₀, Φ q₂) - 1‖ ≤ 1 / 2) (h' : ‖cxFull 𝒜 (Φ q₁, Φ q₀) - 1‖ ≤ 1 / 2) (hv : 𝒜.aP (Φ q₂) v = v) :
    cxNear 𝒜 (Φ q₁, Φ q₀) (cxMid 𝒜 (Φ q₁, Φ q₀, Φ q₂) (cxNear 𝒜 (Φ q₀, Φ q₂) v)) = cxNear 𝒜 (Φ q₁, Φ q₂) v := by
  rw [cxMid_cxNear 𝒜 v h hv, cxNear_cxInv 𝒜 _ h' (aP_cxNear 𝒜 q₁ q₂ v)]

/-- It commutes with the complex structure of the fibre at `u`. -/
theorem cxMid_aK (h : ‖cxFull 𝒜 (Φ q₀, Φ q₂) - 1‖ ≤ 1 / 2) (h' : ‖cxFull 𝒜 (Φ q₁, Φ q₀) - 1‖ ≤ 1 / 2) : cxMid 𝒜 (Φ q₁, Φ q₀, Φ q₂) (𝒜.aK (Φ q₀) v) = 𝒜.aK (Φ q₀) (cxMid 𝒜 (Φ q₁, Φ q₀, Φ q₂) v) := by
  rw [cxMid_apply, cxMid_apply, cxInv_aK 𝒜 v h, cxNear_aK, cxInv_aK 𝒜 _ h']

end Mid

end Orientation

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx)

/-- **Near the centre every form along the building at the centre is `A(p) k`** for an element `k` of the fibre at `p`. -/
theorem eventually_fibre : ∀ᶠ p in 𝓝 (kcen S.T.i.X S.𝒜 S.h), S.pt p ∈ S.Fc.𝒱 ∧ ∀ (hp : S.pt p ∈ S.T.i.X.O) (η : ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0), S.Fc.B (S.pt p) η ∈ S.T.i.D.model.fib ⟨S.pt p, hp⟩ ∧ S.Fc.A (S.pt p) (S.Fc.B (S.pt p) η) = η := by
  have := S.node; have := S.iface; have := S.top
  have := isEmpty_pr S.top_eq
  filter_upwards [(S.tendsto_pt.mono_right nhdsWithin_le_nhds).eventually S.Fc.nhds, (S.tendsto_pt.mono_right nhdsWithin_le_nhds).eventually S.Fc.eventually_hat_iff] with p h1 h2
  exact ⟨h1, fun hp η => (S.Fc.mem_glued_iff S.T.i.D ⟨hp, h1⟩ η).2 ((h2 hp η).2 fun i => isEmptyElim (pairOf S.T.i.X i))⟩

variable {S} in
/-- **The values of `Γ_p`.** For `p` near the centre `(Γ_p η)(y) v = N(u_p(y), u₀(y)) η(y)(χ_v v)`, with the complex linear part `N` of the projection, and `χ_v j_v = j χ_v`. -/
theorem fibre_value {p : (KSrc S.T.i.X S.𝒜 S.h) 0} {hp : S.pt p ∈ S.T.i.X.O} (hpV : S.pt p ∈ S.Fc.𝒱) (hpF : ∀ η : ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0, S.Fc.B (S.pt p) η ∈ S.T.i.D.model.fib ⟨S.pt p, hp⟩ ∧ S.Fc.A (S.pt p) (S.Fc.B (S.pt p) η) = η)
    (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) {Γ : ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0 ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0} (hΓ : IsFibrePt d Γ)
    (η : ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0) {y : S.T.i.X.Srf.S} (hy : y ∉ (endSystem δ S.T.i.X.hB).pts) (v : E2) :
    (mapBundle S.𝒜 d.h).ev le_rfl 0 y (Γ η) v = cxNear S.𝒜 (emC S.T.i.X.L (uAt hp y), emC S.T.i.X.L (S.T.i.X.B.u y)) (evM S.𝒜 S.h y η (chP S.T.i.X (S.pt p) y v)) := by
  have := S.node; have := S.iface; have := S.top
  have := isEmpty_pr S.top_eq
  have hφ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, RN S.T.i.X.N) S.T.i.X.L.emb := S.T.i.D.proper.contMDiff.mdifferentiable (by simp)
  have hN : S.T.i.X.Srf.nodalPts = ∅ := S.T.i.X.nodalPts_eq_empty
  have hl : ∀ z, IsLow S.T.i.X (S.pt p) z := fun z i => absurd i.2 fun h => by
    exact notMem_empty (i.1.out.1) (hN ▸ ⟨i.1, h, Sym2.out_fst_mem i.1⟩)
  have hym := (hl y).mid hy
  have hyk := mid_subset_kept S.T.i.X.𝓕.𝔅 S.T.i.X.hB (mem_hatDom hp) hym
  have hqw : emC S.T.i.X.L (uAt hp y) = wC S.T.i.X (S.pt p) y := congrArg (crdN S.T.i.X.N) (emb_glueQ (S.T.i.X.𝓕.agrees_parO (S.pt p)) (wAt_mem hp y hy hyk))
  -- the element `k` of the fibre with the coordinates `η`
  have hk : S.Fc.B (S.pt p) η ∈ S.T.i.D.model.fib ⟨S.pt p, hp⟩ := (hpF η).1
  have hA : S.Fc.A (S.pt p) (S.Fc.B (S.pt p) η) = η := (hpF η).2
  let k : S.T.i.X.Fm.levelSub (S.T.i.D.model.fib ⟨S.pt p, hp⟩) 0 := ⟨S.Fc.B (S.pt p) η, by rw [ScBanach.levelSub_zero]; exact hk⟩
  have h1 := hΓ k y hy v
  have h2 := S.Fc.B_core (S.pt p) ⟨hp, hpV⟩ η y hy hyk (funext fun j => isEmptyElim j) (chP S.T.i.X (S.pt p) y v)
  have h3 := S.T.i.D.fibreEquiv_apply ⟨S.pt p, hp⟩ (m₀ := 0) (m := 0) Building.isLevel_zero (Nat.zero_le 1) k hym v
  rw [← h3, ← hqw, fibG_eq_cxFull S.C _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩] at h2
  have h4 := congrArg Prod.fst ((crdL_embC hφ S.𝒜 _ _).symm.trans h2)
  rw [upC_apply, upC_apply] at h4
  have h5 := (S.𝒜.aP_tv _ _).symm.trans h4
  change _ = S.𝒜.aP (emC S.T.i.X.L (uAt hp y)) (cxFull S.𝒜 (emC S.T.i.X.L (uAt hp y), emC S.T.i.X.L (S.T.i.X.B.u y)) _) at h5
  rw [aP_cxFull] at h5
  rw [← h5, ← hA]
  exact h1

variable {S} in
/-- **The factorization of the maps on the forms.** Let `R' ζ (y) = N(u₀(y), u₀(e y)) ζ(e y)(D(y) ·)` be a rotation on the forms along the centre and `M` the multiplication by `cxMid`. Then `Γ_p (M (R' ζ))(y) v = N(u_p(y), u₀(e y)) ζ(e y)(D(y) χ_v v)`: this is the form `ζ`, rotated and
projected to the fibres along `u_p`. -/
theorem fibre_factor {p : (KSrc S.T.i.X S.𝒜 S.h) 0} {hp : S.pt p ∈ S.T.i.X.O} (hpV : S.pt p ∈ S.Fc.𝒱) (hpF : ∀ η : ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0, S.Fc.B (S.pt p) η ∈ S.T.i.D.model.fib ⟨S.pt p, hp⟩ ∧ S.Fc.A (S.pt p) (S.Fc.B (S.pt p) η) = η)
    (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) {Γ : ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0 ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0} (hΓ : IsFibrePt d Γ) {e : S.T.i.X.Srf.S → S.T.i.X.Srf.S} {De : S.T.i.X.Srf.S → E2 →L[ℝ] E2}
    (he : ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, e y ∉ (endSystem δ S.T.i.X.hB).pts) (hn : IsNearMap S.𝒜 (endSystem δ S.T.i.X.hB) (fun y => S.T.i.X.B.u (e y)) S.T.i.X.B.u) (hn' : IsNearMap S.𝒜 (endSystem δ S.T.i.X.hB) S.T.i.X.B.u (uAt hp))
    {R' M : ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0 → ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0}
    (hR : ∀ ζ, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, ∀ v, evM S.𝒜 S.h y (R' ζ) v = cxNear S.𝒜 (emC S.T.i.X.L (S.T.i.X.B.u y), emC S.T.i.X.L (S.T.i.X.B.u (e y))) (evM S.𝒜 S.h (e y) ζ (De y v)))
    (hM : ∀ ζ, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, ∀ v, evM S.𝒜 S.h y (M ζ) v = cxMid S.𝒜 (emC S.T.i.X.L (uAt hp y), emC S.T.i.X.L (S.T.i.X.B.u y), emC S.T.i.X.L (S.T.i.X.B.u (e y))) (evM S.𝒜 S.h y ζ v))
    (ζ : ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0) {y : S.T.i.X.Srf.S} (hy : y ∉ (endSystem δ S.T.i.X.hB).pts) (v : E2) :
    (mapBundle S.𝒜 d.h).ev le_rfl 0 y (Γ (M (R' ζ))) v = cxNear S.𝒜 (emC S.T.i.X.L (uAt hp y), emC S.T.i.X.L (S.T.i.X.B.u (e y))) (evM S.𝒜 S.h (e y) ζ (De y (chP S.T.i.X (S.pt p) y v))) := by
  rw [fibre_value hpV hpF d hΓ _ hy, hM _ y hy, hR _ y hy]
  exact cxNear_cxMid S.𝒜 _ (hn y hy) (hn' y hy) (((mapBundle S.𝒜 S.h).ev_mem_forms ζ).1.proj (he y hy) _)

end CentreSetup

end SFT
