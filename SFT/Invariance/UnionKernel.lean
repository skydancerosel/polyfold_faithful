import SFT.Invariance.UnionNodeInjective
import SFT.Invariance.UnionOrder
import SFT.Invariance.SplitSolutions
import SFT.Orientation.UnionBlockSigns

/-!
# The operator at a union is onto if the operators at the parts are

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14.1 and 18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (GAFA 2000), Section 1.8.

* `hasInd_union`: `ind D(W₁) + ind D(W₂) = ind D(α) + ind D(W₁ ∩ W₂)` for parts `W₁ ∪ W₂ = α` with the marked points of the sphere in the common part.
* **`kernel_union`**: at a common germ, if the operators at the parts are onto and the values of the marked sphere map their kernels isomorphically onto `ℝᵐ`, then the same holds for the operator at the building. The kernel is at most `m`-dimensional, since a variation which is `0` on both parts is `0`, and the index is `m`. The building can have nodes.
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

/-- An operator of the index `m` whose kernel is embedded in `ℝᵐ` is onto, and the embedding is an isomorphism. -/
theorem surjective_of_index {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {S : E →L[ℝ] F} (hS : S.IsFredholm) {m : ℕ} (hi : fredholmIndex S = m) (l : E →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (h : ∀ v, S v = 0 → l v = 0 → v = 0) :
    Surjective S ∧ Module.finrank ℝ (LinearMap.ker (S : E →ₗ[ℝ] F)) = m ∧ ∀ u, ∃ v, S v = 0 ∧ l v = u := by
  have h1 : FiniteDimensional ℝ (LinearMap.ker (S : E →ₗ[ℝ] F)) := hS.finite_ker
  have h2 : FiniteDimensional ℝ (F ⧸ LinearMap.range (S : E →ₗ[ℝ] F)) := hS.finite_coker
  let ψ : LinearMap.ker (S : E →ₗ[ℝ] F) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := l ∘ₗ Submodule.subtype _
  have h3 : Injective ψ := (injective_iff_map_eq_zero ψ).2 fun v hv => Subtype.ext (h v.1 v.2 hv)
  have h4 := LinearMap.finrank_le_finrank_of_injective h3
  rw [finrank_euclideanSpace_fin] at h4
  have h5 : (Module.finrank ℝ (LinearMap.ker (S : E →ₗ[ℝ] F)) : ℤ) - Module.finrank ℝ (F ⧸ LinearMap.range (S : E →ₗ[ℝ] F)) = m := hi
  have h6 : Module.finrank ℝ (F ⧸ LinearMap.range (S : E →ₗ[ℝ] F)) = 0 := by omega
  have h7 : Module.finrank ℝ (LinearMap.ker (S : E →ₗ[ℝ] F)) = m := by omega
  refine ⟨LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 (Module.finrank_zero_iff.1 h6)), h7, fun u => ?_⟩
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h7.trans finrank_euclideanSpace_fin.symm)).1 h3 u
  exact ⟨v.1, v.2, hv⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {m : ℕ} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

/-- **The index of a building in two parts** which contain the marked points of the sphere. -/
theorem hasInd_union (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {β : Building H 3 (δ.δ 0).δ} (h : β.IsMarked) (ht : β.data.top = 0) {W₁ W₂ : Set β.dom.S} (h₁ : β.data.IsPart W₁ 0 0) (h₂ : β.data.IsPart W₂ 0 0) (hc : β.data.IsPart (W₁ ∩ W₂) 0 0)
    (hcov : W₁ ∪ W₂ = univ) (hm : β.data.sphereMark ⊆ W₁ ∩ W₂) {i i₁ i₂ k : ℤ} (hi : HasInd R β i) (hi₁ : HasInd R (Building.part h₁) i₁) (hi₂ : HasInd R (Building.part h₂) i₂) (hk : HasInd R (Building.part hc) k) : i₁ + i₂ = i + k := by
  classical
  have hF := (isTameFredholm_rep hn hR).1
  have hl := hi.isLevel hF
  choose ip hip _ using fun c => exists_hasInd hn hR (α := β.piece c) fun m => Building.isLevel_piece (hl m) c
  have h0 : i = ∑ p, ip p := hasInd_pieces hn hR hF (fun x hx => (h.not_isTrivialCyl le_rfl (δ.δ 0).pos ht x hx).elim) hi hip
  rw [h0, hasInd_part hn hR h ht h₁ (hm.trans inter_subset_left) hip hi₁, hasInd_part hn hR h ht h₂ (hm.trans inter_subset_right) hip hi₂, hasInd_part hn hR h ht hc hm hip hk, ← Finset.sum_union_inter, ← Finset.filter_or, ← Finset.filter_and]
  congr 1
  · refine Finset.sum_congr (Finset.filter_true_of_mem fun p _ => ?_) fun _ _ => rfl
    exact hcov.superset (mem_univ (Building.pieceBase p))
  · exact Finset.sum_congr (Finset.ext fun p => by simp only [Finset.mem_filter, mem_inter_iff]) fun _ _ => rfl

set_option maxHeartbeats 1600000 in
-- the operators are read in the charts of the germ
include hF in
/-- **The operator at a union is onto**, and the values of the marked sphere map its kernel isomorphically onto `ℝᵐ`, if this holds at the parts. -/
theorem kernel_union (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) (hm : 0 < m)
    {α : Building H 3 (δ.δ 0).δ} (hα : α.IsMarked) (ht : α.data.top = 0) {W₁ W₂ : Set α.dom.S} {h₁ : α.data.IsPart W₁ 0 0} {h₂ : α.data.IsPart W₂ 0 0} {hc : α.data.IsPart (W₁ ∩ W₂) 0 0} (hcov : W₁ ∪ W₂ = univ)
    {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {xb : Fin 3 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Y : Type} {G : Y → ScBanach} {𝔤 : PartGerm R.S.A R.F x xb G} (hg : IsCommonGerm h₁ h₂ hc T Tb 𝔤.toVarGerm)
    (hx : Nonempty (Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x)))) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet) (hdg : Surjective (𝔤.dg hys)) (hinj : ∀ w, 𝔤.dgb hyb 0 w = 0 → 𝔤.dgb hyb 1 w = 0 → 𝔤.dg hys w = 0)
    {L : Op R x} {Lb : ∀ b, Op R (xb b)} (hrel : 𝔤.toVarGerm.Related L Lb) (hL : ∃ S ∈ (𝔤.point hys).linSet R.F, Polyfold.SBLocalization.Reads (𝔤.point hys) L S) (hLb : ∀ b, ∃ S ∈ (𝔤.pointb hyb b).linSet R.F, Polyfold.SBLocalization.Reads (𝔤.pointb hyb b) (Lb b) S)
    (hsur : ∀ b, Surjective (Lb b)) (hdim : ∀ b, Module.finrank ℝ (LinearMap.ker (Lb b)) = m) (hval : ∀ b, dMark R hΦ '' kerCarrier (Lb b) = univ) :
    Surjective L ∧ Module.finrank ℝ (LinearMap.ker L) = m ∧ dMark R hΦ '' kerCarrier L = univ := by
  have hmark := mark_subset_common hg hα hm hΦ (hval 2)
  obtain ⟨S, hS, hrS⟩ := hL
  choose Sb hSb hrSb using hLb
  have hv := isScSmoothMap_markVal (R := R) hΦ
  obtain ⟨l, hl⟩ := exists_clm_imageVec_fiber hv (𝔤.point hys).c.isChart (𝔤.point hys).mem_source
  have hl' : ∀ α : R.S.A.X.PObj.tangentFiber x, l (chartVec (𝔤.point hys).c.isChart α.1) = dMark R hΦ α.1 := fun α => hl α.1 (congrArg (R.S.A.X.PObj.levelVal 1) α.2)
  choose lb hlb using fun b => exists_clm_imageVec_fiber hv (𝔤.pointb hyb b).c.isChart (𝔤.pointb hyb b).mem_source
  have hval' : ∀ b w, l (𝔤.dg hys w).1 = lb b (𝔤.dgb hyb b w).1 := fun b w => 𝔤.toVarGerm.value_dg hys hyb hv (hg.markVal_eq hmark Φ b) hl (hlb b) w
  have hfin : ∀ b, FiniteDimensional ℝ (Orientation.Ker (ptOpr hF.2 _ (hSb b))) := fun b => (ptOpr hF.2 _ (hSb b)).2.finite_ker
  have hk := fun b => (hrSb b).ker_values (hfin b) (hlb b) (hdim b) (hval b)
  have hr : ∀ b w, S (𝔤.dg hys w) = 0 → Sb b (𝔤.dgb hyb b w) = 0 := hrel.ker_part hys hyb hrS hrSb
  have h1 : ∀ t, S t = 0 → l t.1 = 0 → t = 0 := fun t h2 h3 => by
    obtain ⟨w, rfl⟩ := hdg t
    exact hinj w ((hk 0).2.1 _ (hr 0 w h2) ((hval' 0 w).symm.trans h3)) ((hk 1).2.1 _ (hr 1 w h2) ((hval' 1 w).symm.trans h3))
  -- the index
  obtain ⟨i, hi⟩ := StrongBundle.exists_isIndexAt (admitsBumpFunctions_rep R) hF.2 hys
  obtain ⟨g1, g2⟩ := (𝔤.point hys).fredholmIndex_of_mem_linSet hF.2 hi hS
  have j0 : HasInd R α (i + 1) := ⟨_, (class_bld T).trans (buildingClass_eq.2 hx).symm, (add_sub_cancel_right i 1).symm ▸ hi⟩
  have j1 : HasInd R (Building.part h₁) (m + 1) := hasInd_of_reads (hF := hF) ((class_bld (Tb 0)).trans (buildingClass_eq.2 hg.iso₁).symm) (hyb 0) ⟨_, hSb 0, hrSb 0⟩ (hsur 0) (hdim 0)
  have j2 : HasInd R (Building.part h₂) (m + 1) := hasInd_of_reads (hF := hF) ((class_bld (Tb 1)).trans (buildingClass_eq.2 hg.iso₂).symm) (hyb 1) ⟨_, hSb 1, hrSb 1⟩ (hsur 1) (hdim 1)
  have jc : HasInd R (Building.part hc) (m + 1) := hasInd_of_reads (hF := hF) ((class_bld (Tb 2)).trans (buildingClass_eq.2 hg.isoc).symm) (hyb 2) ⟨_, hSb 2, hrSb 2⟩ (hsur 2) (hdim 2)
  have hi' : i = m := by
    have := hasInd_union hn hR hα ht h₁ h₂ hc hcov hmark j0 j1 j2 jc
    omega
  obtain ⟨k1, k2, k3⟩ := surjective_of_index g1 (g2.trans hi') ((l ∘L (𝔤.point hys).T.subtypeL : ↥(𝔤.point hys).T →L[ℝ] EuclideanSpace ℝ (Fin m)) : ↥(𝔤.point hys).T →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) h1
  obtain ⟨κ, hκ⟩ := hrS.exists_kerEquiv
  refine ⟨hrS.surjective_iff.2 k1, κ.finrank_eq.trans k2, eq_univ_of_forall fun u => ?_⟩
  obtain ⟨v, h2, h3⟩ := k3 u
  obtain ⟨β, hβ⟩ := κ.surjective ⟨v, h2⟩
  have h4 : v.1 = chartVec (𝔤.point hys).c.isChart β.1.1 := (congrArg (fun w => w.1.1) hβ).symm.trans (hκ β)
  exact ⟨_, ⟨β.1, β.2, rfl⟩, (hl' β.1).symm.trans ((congrArg l h4.symm).trans h3)⟩

end SFT
