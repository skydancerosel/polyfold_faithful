import SFT.Invariance.UnionKernel

/-!
# The kernel at a union is the fibre product of the kernels at the parts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14.1 and 18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.3.

`α = W₁ ∪ W₂` is a building in two parts with the common part `c`, a marked sphere. In `kernel_union` the kernels at the parts are isomorphic to the tangent space of `Q` by the value of the sphere. Here the kernels at `W₁` and `W₂` can have any dimensions `k₁`, `k₂`; this is needed if the parts are not rigid.

* `surjective_of_fibreProduct`: an operator of the index `k₁ + k₂ - m` whose kernel is embedded in the fibre product of two spaces of the dimensions `k₁`, `k₂` over `ℝᵐ` is onto, and the kernel is the fibre product.
* `kernel_of_restrictions`: the same for an operator which restricts to two operators.
* **`kernel_union_all`**: if the operators at the three parts are onto, the values of the sphere map the kernel at `c` isomorphically and those at `W₁`, `W₂` onto `ℝᵐ`, then the operator at `α` is onto, its kernel has the dimension `k₁ + k₂ - m`, and its values are all of `ℝᵐ`. The building can have nodes. `kernel_union` is the case `k₁ = k₂ = m`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

/-- **An operator whose kernel is embedded in a fibre product**, and whose index is the dimension of the fibre product, is onto, and the kernel is the fibre product. -/
theorem surjective_of_fibreProduct {E F K₁ K₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup K₁] [Module ℝ K₁] [AddCommGroup K₂] [Module ℝ K₂] [FiniteDimensional ℝ K₁] [FiniteDimensional ℝ K₂]
    {S : E →L[ℝ] F} (hS : S.IsFredholm) {k₁ k₂ m : ℕ} (h1 : Module.finrank ℝ K₁ = k₁) (h2 : Module.finrank ℝ K₂ = k₂) (hi : fredholmIndex S + m = k₁ + k₂) (l₁ : K₁ →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (l₂ : K₂ →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (hl : Surjective l₁)
    (r₁ : LinearMap.ker (S : E →ₗ[ℝ] F) →ₗ[ℝ] K₁) (r₂ : LinearMap.ker (S : E →ₗ[ℝ] F) →ₗ[ℝ] K₂) (hr : ∀ t, l₁ (r₁ t) = l₂ (r₂ t)) (hinj : ∀ t, r₁ t = 0 → r₂ t = 0 → t = 0) :
    Surjective S ∧ Module.finrank ℝ (LinearMap.ker (S : E →ₗ[ℝ] F)) + m = k₁ + k₂ ∧ ∀ u₁ u₂, l₁ u₁ = l₂ u₂ → ∃ t, r₁ t = u₁ ∧ r₂ t = u₂ := by
  have f1 : FiniteDimensional ℝ (LinearMap.ker (S : E →ₗ[ℝ] F)) := hS.finite_ker
  have f2 : FiniteDimensional ℝ (F ⧸ LinearMap.range (S : E →ₗ[ℝ] F)) := hS.finite_coker
  let d : K₁ × K₂ →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := l₁.coprod (-l₂)
  have hd : Surjective d := fun u => by
    obtain ⟨v, hv⟩ := hl u
    exact ⟨(v, 0), by simp [d, hv]⟩
  have a1 := LinearMap.finrank_range_add_finrank_ker d
  rw [LinearMap.range_eq_top.2 hd, finrank_top, finrank_euclideanSpace_fin, Module.finrank_prod, h1, h2] at a1
  let ψ : LinearMap.ker (S : E →ₗ[ℝ] F) →ₗ[ℝ] LinearMap.ker d := (r₁.prod r₂).codRestrict _ fun t => by
    rw [LinearMap.mem_ker]; simp [d, hr t]
  have hψ : Injective ψ := (injective_iff_map_eq_zero ψ).2 fun t ht => by
    have h3 := congrArg Subtype.val ht
    exact hinj t (congrArg Prod.fst h3) (congrArg Prod.snd h3)
  have a2 := LinearMap.finrank_le_finrank_of_injective hψ
  have a3 : (Module.finrank ℝ (LinearMap.ker (S : E →ₗ[ℝ] F)) : ℤ) - Module.finrank ℝ (F ⧸ LinearMap.range (S : E →ₗ[ℝ] F)) = fredholmIndex S := rfl
  have a4 : Module.finrank ℝ (F ⧸ LinearMap.range (S : E →ₗ[ℝ] F)) = 0 := by omega
  refine ⟨LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 (Module.finrank_zero_iff.1 a4)), by omega, fun u₁ u₂ hu => ?_⟩
  have h5 : Surjective ψ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).1 hψ
  obtain ⟨t, ht⟩ := h5 ⟨(u₁, u₂), by rw [LinearMap.mem_ker]; simp [d, hu]⟩
  have h6 := congrArg Subtype.val ht
  exact ⟨t, congrArg Prod.fst h6, congrArg Prod.snd h6⟩

/-- **The kernel of an operator which restricts to two operators.** `W` is the space of the variations, `d` and `d₁`, `d₂` give the vectors at the building and at the two parts, and the values `l`, `l₁`, `l₂` in `ℝᵐ` agree. -/
theorem kernel_of_restrictions {W E F E₁ F₁ E₂ F₂ : Type*} [AddCommGroup W] [Module ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup E₂] [Module ℝ E₂] [AddCommGroup F₂] [Module ℝ F₂]
    {S : E →L[ℝ] F} (hS : S.IsFredholm) {S₁ : E₁ →ₗ[ℝ] F₁} {S₂ : E₂ →ₗ[ℝ] F₂} (f1 : FiniteDimensional ℝ (LinearMap.ker S₁)) (f2 : FiniteDimensional ℝ (LinearMap.ker S₂)) {k₁ k₂ m : ℕ} (h1 : Module.finrank ℝ (LinearMap.ker S₁) = k₁) (h2 : Module.finrank ℝ (LinearMap.ker S₂) = k₂)
    (hi : fredholmIndex S + m = k₁ + k₂) (d : W →ₗ[ℝ] E) (d₁ : W →ₗ[ℝ] E₁) (d₂ : W →ₗ[ℝ] E₂) (hd : Surjective d) (r1 : ∀ w, S (d w) = 0 → S₁ (d₁ w) = 0) (r2 : ∀ w, S (d w) = 0 → S₂ (d₂ w) = 0) (hinj : ∀ w, d₁ w = 0 → d₂ w = 0 → d w = 0)
    (l : E →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (l₁ : E₁ →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (l₂ : E₂ →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (v1 : ∀ w, l (d w) = l₁ (d₁ w)) (v2 : ∀ w, l (d w) = l₂ (d₂ w))
    (s1 : ∀ u, ∃ v, S₁ v = 0 ∧ l₁ v = u) (s2 : ∀ u, ∃ v, S₂ v = 0 ∧ l₂ v = u) :
    Surjective S ∧ Module.finrank ℝ (LinearMap.ker (S : E →ₗ[ℝ] F)) + m = k₁ + k₂ ∧ ∀ u, ∃ v, S v = 0 ∧ l v = u := by
  obtain ⟨σ, hσ⟩ := d.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hd)
  have hσ' : ∀ t, d (σ t) = t := fun t => LinearMap.congr_fun hσ t
  let ρ₁ : LinearMap.ker (S : E →ₗ[ℝ] F) →ₗ[ℝ] LinearMap.ker S₁ := (d₁ ∘ₗ σ ∘ₗ Submodule.subtype _).codRestrict _ fun t => r1 (σ t.1) (by rw [hσ']; exact t.2)
  let ρ₂ : LinearMap.ker (S : E →ₗ[ℝ] F) →ₗ[ℝ] LinearMap.ker S₂ := (d₂ ∘ₗ σ ∘ₗ Submodule.subtype _).codRestrict _ fun t => r2 (σ t.1) (by rw [hσ']; exact t.2)
  have w1 : ∀ t, l t.1 = l₁ (ρ₁ t).1 := fun t => by have := v1 (σ t.1); rw [hσ'] at this; exact this
  have w2 : ∀ t, l t.1 = l₂ (ρ₂ t).1 := fun t => by have := v2 (σ t.1); rw [hσ'] at this; exact this
  obtain ⟨k1, k2, k3⟩ := surjective_of_fibreProduct hS h1 h2 hi (l₁ ∘ₗ Submodule.subtype _) (l₂ ∘ₗ Submodule.subtype _) (fun u => let ⟨v, hv, hu⟩ := s1 u; ⟨⟨v, hv⟩, hu⟩) ρ₁ ρ₂ (fun t => (w1 t).symm.trans (w2 t)) fun t h3 h4 => by
    have h5 := hinj (σ t.1) (congrArg Subtype.val h3) (congrArg Subtype.val h4)
    rw [hσ'] at h5
    exact Subtype.ext h5
  refine ⟨k1, k2, fun u => ?_⟩
  obtain ⟨v₁, a1, b1⟩ := s1 u
  obtain ⟨v₂, a2, b2⟩ := s2 u
  obtain ⟨t, ht, -⟩ := k3 ⟨v₁, a1⟩ ⟨v₂, a2⟩ (b1.trans b2.symm)
  exact ⟨t.1, t.2, (w1 t).trans ((congrArg (fun z : LinearMap.ker S₁ => l₁ z.1) ht).trans b1)⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {m : ℕ} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

include hF in
set_option maxHeartbeats 1600000 in
-- the types of the operators in the charts are large
/-- **The kernel at a union with a common marked sphere, for parts of any index.** The operators at the parts `W₁`, `W₂` and at the sphere are onto, the kernel at the sphere is isomorphic to `ℝᵐ` by the value of the sphere, and the values of the kernels at `W₁` and `W₂` are all of `ℝᵐ`. Then the operator at the building is onto, the dimension of its kernel is `k₁ + k₂ - m`, and its values are all of `ℝᵐ`. -/
theorem kernel_union_all (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) (hm : 0 < m)
    {α : Building H 3 (δ.δ 0).δ} (hα : α.IsMarked) (ht : α.data.top = 0) {W₁ W₂ : Set α.dom.S} {h₁ : α.data.IsPart W₁ 0 0} {h₂ : α.data.IsPart W₂ 0 0} {hc : α.data.IsPart (W₁ ∩ W₂) 0 0} (hcov : W₁ ∪ W₂ = univ)
    {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {xb : Fin 3 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Y : Type} {G : Y → ScBanach} {𝔤 : PartGerm R.S.A R.F x xb G} (hg : IsCommonGerm h₁ h₂ hc T Tb 𝔤.toVarGerm)
    (hx : Nonempty (Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x)))) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet) (hdg : Surjective (𝔤.dg hys)) (hinj : ∀ w, 𝔤.dgb hyb 0 w = 0 → 𝔤.dgb hyb 1 w = 0 → 𝔤.dg hys w = 0)
    {L : Op R x} {Lb : ∀ b, Op R (xb b)} (hrel : 𝔤.toVarGerm.Related L Lb) (hL : ∃ S ∈ (𝔤.point hys).linSet R.F, Polyfold.SBLocalization.Reads (𝔤.point hys) L S) (hLb : ∀ b, ∃ S ∈ (𝔤.pointb hyb b).linSet R.F, Polyfold.SBLocalization.Reads (𝔤.pointb hyb b) (Lb b) S)
    (hsur : ∀ b, Surjective (Lb b)) (hdim : Module.finrank ℝ (LinearMap.ker (Lb 2)) = m) (hval : ∀ b, dMark R hΦ '' kerCarrier (Lb b) = univ) :
    Surjective L ∧ Module.finrank ℝ (LinearMap.ker L) + m = Module.finrank ℝ (LinearMap.ker (Lb 0)) + Module.finrank ℝ (LinearMap.ker (Lb 1)) ∧ dMark R hΦ '' kerCarrier L = univ := by
  have hmark := mark_subset_common hg hα hm hΦ (hval 2)
  obtain ⟨S, hS, hrS⟩ := hL
  choose Sb hSb hrSb using hLb
  have hv := isScSmoothMap_markVal (R := R) hΦ
  obtain ⟨l, hl⟩ := exists_clm_imageVec_fiber hv (𝔤.point hys).c.isChart (𝔤.point hys).mem_source
  have hl' : ∀ α : R.S.A.X.PObj.tangentFiber x, l (chartVec (𝔤.point hys).c.isChart α.1) = dMark R hΦ α.1 := fun α => hl α.1 (congrArg (R.S.A.X.PObj.levelVal 1) α.2)
  choose lb hlb using fun b => exists_clm_imageVec_fiber hv (𝔤.pointb hyb b).c.isChart (𝔤.pointb hyb b).mem_source
  have hlb' : ∀ b (α : R.S.A.X.PObj.tangentFiber (xb b)), lb b (chartVec (𝔤.pointb hyb b).c.isChart α.1) = dMark R hΦ α.1 := fun b α => hlb b α.1 (congrArg (R.S.A.X.PObj.levelVal 1) α.2)
  have hval' : ∀ b w, l (𝔤.dg hys w).1 = lb b (𝔤.dgb hyb b w).1 := fun b w => 𝔤.toVarGerm.value_dg hys hyb hv (hg.markVal_eq hmark Φ b) hl (hlb b) w
  have hfin : ∀ b, FiniteDimensional ℝ (LinearMap.ker (Sb b : ↥(𝔤.pointb hyb b).T →ₗ[ℝ] ↥(𝔤.pointb hyb b).K)) := fun b => (ptOpr hF.2 _ (hSb b)).2.finite_ker
  have hr : ∀ b w, S (𝔤.dg hys w) = 0 → Sb b (𝔤.dgb hyb b w) = 0 := hrel.ker_part hys hyb hrS hrSb
  choose κb hκb using fun b => (hrSb b).exists_kerEquiv
  obtain ⟨κ, hκ⟩ := hrS.exists_kerEquiv
  have hlk : ∀ b u, ∃ v, Sb b v = 0 ∧ lb b v.1 = u := fun b u => by
    obtain ⟨_, ⟨β, hβ, rfl⟩, h4⟩ := (hval b).symm ▸ mem_univ u
    exact ⟨(κb b ⟨β, hβ⟩).1, (κb b ⟨β, hβ⟩).2, (congrArg (lb b) (hκb b ⟨β, hβ⟩)).trans ((hlb' b β).trans h4)⟩
  -- the index
  obtain ⟨i, hi⟩ := StrongBundle.exists_isIndexAt (admitsBumpFunctions_rep R) hF.2 hys
  obtain ⟨g1, g2⟩ := (𝔤.point hys).fredholmIndex_of_mem_linSet hF.2 hi hS
  have j0 : HasInd R α (i + 1) := ⟨_, (class_bld T).trans (buildingClass_eq.2 hx).symm, (add_sub_cancel_right i 1).symm ▸ hi⟩
  have j1 := hasInd_of_reads (hF := hF) ((class_bld (Tb 0)).trans (buildingClass_eq.2 hg.iso₁).symm) (hyb 0) ⟨_, hSb 0, hrSb 0⟩ (hsur 0) rfl
  have j2 := hasInd_of_reads (hF := hF) ((class_bld (Tb 1)).trans (buildingClass_eq.2 hg.iso₂).symm) (hyb 1) ⟨_, hSb 1, hrSb 1⟩ (hsur 1) rfl
  have jc : HasInd R (Building.part hc) (m + 1) := hasInd_of_reads (hF := hF) ((class_bld (Tb 2)).trans (buildingClass_eq.2 hg.isoc).symm) (hyb 2) ⟨_, hSb 2, hrSb 2⟩ (hsur 2) hdim
  have hi' : i + m = Module.finrank ℝ (LinearMap.ker (Lb 0)) + Module.finrank ℝ (LinearMap.ker (Lb 1)) := by
    have := hasInd_union hn hR hα ht h₁ h₂ hc hcov hmark j0 j1 j2 jc
    omega
  obtain ⟨k1, k2, k3⟩ := kernel_of_restrictions g1 (S₁ := (Sb 0 : ↥(𝔤.pointb hyb 0).T →ₗ[ℝ] ↥(𝔤.pointb hyb 0).K)) (S₂ := (Sb 1 : ↥(𝔤.pointb hyb 1).T →ₗ[ℝ] ↥(𝔤.pointb hyb 1).K)) (hfin 0) (hfin 1) (κb 0).finrank_eq.symm (κb 1).finrank_eq.symm (by rw [g2]; exact hi')
    (𝔤.dg hys).toLinearMap (𝔤.dgb hyb 0).toLinearMap (𝔤.dgb hyb 1).toLinearMap hdg (hr 0) (hr 1) hinj (l ∘L (𝔤.point hys).T.subtypeL).toLinearMap (lb 0 ∘L (𝔤.pointb hyb 0).T.subtypeL).toLinearMap (lb 1 ∘L (𝔤.pointb hyb 1).T.subtypeL).toLinearMap (hval' 0) (hval' 1) (hlk 0) (hlk 1)
  refine ⟨hrS.surjective_iff.2 k1, by rw [κ.finrank_eq]; exact k2, eq_univ_of_forall fun u => ?_⟩
  obtain ⟨v, h2, h3⟩ := k3 u
  obtain ⟨β, hβ⟩ := κ.surjective ⟨v, h2⟩
  have h4 : v.1 = chartVec (𝔤.point hys).c.isChart β.1.1 := (congrArg (fun w => w.1.1) hβ).symm.trans (hκ β)
  exact ⟨_, ⟨β.1, β.2, rfl⟩, (hl' β.1).symm.trans ((congrArg l h4.symm).trans h3)⟩

end SFT
