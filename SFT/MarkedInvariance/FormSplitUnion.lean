import SFT.MarkedInvariance.SolutionSheets
import SFT.MarkedInvariance.FormBlocks
import SFT.MarkedInvariance.FormFloors
import SFT.MarkedInvariance.ShiftInvariance
import SFT.Marked.PartIntegral

/-!
# The form `τ ∧ Ω_w` in the coordinates (value of the sphere, rest), and near a union

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.7, 2.3 and 2.4.

Let `K` be coordinates (value of the sphere, rest) near an object over a building `a ⊔ c` with a marked sphere `c`.

* `valueRep e q₁ η`: the form `3 η` in the chart at `q₁`; `restRep K w`: the form `Ω_w` at the object with the replaced value of the sphere, as a form in the second part.
* **`sphereBlockForm_coords`**: `τ ∧ Ω_w = valueRep ∧ restRep w` on the kernels at the solutions with one floor.
* **`sphereBlockForm_union`**: near a union `a ⊔ β' ⊔ c`, the form `τ ∧ Ω_w` is the sum over the sets `S` of letters of `± valueRep ∧ restRep(w|Sᶜ) ∧ restRep(w|S)`, with the first two factors at `β' ⊔ c` and the last one at `a ⊔ c`.
* **`hasFormSplit`**: both together are `HasFormSplit`.

`HasUnionKernels` is the statement on the operators at the parts which is used: the maps to the parts take kernels into kernels.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ}

/-! ## 1. The values at the solutions -/

section Values

variable (hs : 𝒰 ⊆ markedSet δ) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr)
include hs hz

/-- The value of the sphere at a solution. -/
theorem IsOneSol.exists_value {z : R.S.A.Obj} (hzs : IsOneSol R 𝒰 Λ z) : ∃ (γ : Building H 3 (δ.δ 0).δ) (h : γ.IsMarked) (q : Q), R.g z = buildingClass δ γ ∧ IsSolutionFor 𝒰 Λ γ ∧ γ.data.top = 0 ∧ γ.HasMarkValue q ∧ ∀ x ∈ γ.data.sphereMark, γ.data.a x = γ.sphereLevel h := by
  obtain ⟨γ, h1, h2, h3⟩ := hzs
  have h := mem_markedSet.1 (hs h3.1)
  obtain ⟨c, q, h4, h5⟩ := h.exists_const (hz γ h3)
  refine ⟨γ, h, q, h1, h3, h2, fun x hx => h5 x (mark_subset_sphereSet hx), fun x hx => ?_⟩
  rw [h4 x (mark_subset_sphereSet hx), sphereLevel_eq h fun y hy => h4 y (mem_sphereSet_of_centre h hy)]

variable {e : E ≃L[ℝ] Par k} {q₁ q₀ : Q} {x₀ : R.S.A.X.PObj.Level 1} (K : SphereCoords R 𝒰 Λ e q₁ q₀ x₀)

/-- The values off the sphere are the same after the replacement of the value of the sphere. -/
theorem SphereCoords.blockValues_N (ρ : ℝ → ℝ) {z : R.S.A.Obj} (hzV : z ∈ K.V) (hzs : IsOneSol R 𝒰 Λ z) : blockValues ρ R z = blockValues ρ R (K.N z) := by
  obtain ⟨γ, h, q, h1, h2, h3, h4, h5⟩ := hzs.exists_value hs hz
  have h6 : R.g (K.N z) = buildingClass δ (γ.setSphere h K.qN) := by rw [K.g_N z hzV.1 hzV.2 hzs, h1, setSphereClass_buildingClass h]
  rw [blockValues_eq ρ h1 (h.hasSphere le_rfl (δ.δ 0).pos), blockValues_eq ρ h6 ((h.setSphere K.qN).hasSphere le_rfl (δ.δ 0).pos), h.blockMultiset_setSphere K.qN h5]

/-- The three values on the sphere. -/
theorem SphereCoords.sphereValues_replicate {z : R.S.A.Obj} (hzV : z ∈ K.V) (hzs : IsOneSol R 𝒰 Λ z) : ∃ q ∈ (chartAt E q₁).source, valueChart e q₁ q = (K.F z).1 ∧ sphereValues R z = Multiset.replicate 3 (ULift.up q) := by
  obtain ⟨γ, h, q, h1, h2, h3, h4, -⟩ := hzs.exists_value hs hz
  obtain ⟨h5, h6⟩ := K.value z hzV.1 hzV.2 γ h1 h3 h2 q h4
  have h7 := h.hasSphere le_rfl (δ.δ 0).pos
  refine ⟨q, h5, h6.symm, ?_⟩
  rw [sphereValues_eq h1 h7]
  refine Multiset.eq_replicate.2 ⟨?_, fun b hb => ?_⟩
  · rw [Multiset.card_map, sphereMultiset, Multiset.card_map]
    exact (ncard_eq_toFinset_card _ γ.finite_sphereMark).symm.trans (h7.ncard_sphereMark le_rfl (δ.δ 0).pos)
  · obtain ⟨b', hb', rfl⟩ := Multiset.mem_map.1 hb
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hb'
    have hx' := γ.finite_sphereMark.mem_toFinset.1 hx
    rw [sphereMark_eq_data le_rfl (δ.δ 0).pos] at hx'
    exact congrArg ULift.up (h4 x hx')

end Values

/-! ## 2. The forms in the coordinates -/

section Reps

/-- The chart of `Q` at `q₁`, for the M-polyfold `Q`. -/
def valueMChart (q₁ : Q) : MChart (ULift.{1} Q) := manifoldChart 𝓘(ℝ, E) Homeomorph.ulift.{1} (chartAt E q₁)

theorem isChart_valueMChart (q₁ : Q) : (QPoly E Q).IsChart (valueMChart (E := E) q₁) := isChart_manifoldChart _ (IsManifold.chart_mem_maximalAtlas _)

/-- **The form `3 η` in the chart at `q₁`**, as a form on `ℝᵏ`. -/
def valueRep (e : E ≃L[ℝ] Par k) (q₁ : Q) {m : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q m) (t : Par k) : (Par k) [⋀^Fin m]→ₗ[ℝ] ℝ :=
  (3 : ℝ) • ((exists_chartRep (isChart_valueMChart q₁) (formFamily Homeomorph.ulift.{1} η : FormFam (QPoly E Q) m)).choose (e.symm t)).compLinearMap (e.symm : Par k →ₗ[ℝ] E)

variable {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))

/-- **The form `Ω_w` in the second part of the coordinates.** -/
def SphereCoords.restRep {e : E ≃L[ℝ] Par k} {q₁ q₀ : Q} {x₀ : R.S.A.X.PObj.Level 1} (K : SphereCoords R 𝒰 Λ e q₁ q₀ x₀) (w : List τ) (g : K.G) : K.G [⋀^Fin (wordDeg d w)]→ₗ[ℝ] ℝ :=
  (heightWordForm R hρ Θ β w (K.n g)).compLinearMap (K.Tn g)

end Reps

section Coords

variable (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : 𝒰 ⊆ markedSet δ) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr)
  {e : E ≃L[ℝ] Par k} {q₁ q₀ : Q} {x₀ : R.S.A.X.PObj.Level 1} (K : SphereCoords R 𝒰 Λ e q₁ q₀ x₀)

/-- The derivative of the coordinates as a linear map on a tangent space. -/
def SphereCoords.TL {y : R.S.A.X.PObj.Level 1} (hy : R.S.A.X.PObj.levelVal 1 y ∈ K.V) : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] Par k × K.G :=
  (fderiv ℝ K.h (K.ψ (R.S.A.X.PObj.levelVal 1 y)) : K.ψ.model.E 0 →ₗ[ℝ] Par k × K.G) ∘ₗ fiberCoord K.isChart hy.1

theorem SphereCoords.T_eq {y : R.S.A.X.PObj.Level 1} {α : R.S.A.X.PObj.TangentSpace} (hα : R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.tangentProj α) = R.S.A.X.PObj.levelVal 1 y) :
    K.T α = fderiv ℝ K.h (K.ψ (R.S.A.X.PObj.levelVal 1 y)) (chartVec K.isChart α) := by unfold SphereCoords.T; rw [hα]

theorem SphereCoords.TL_apply {y : R.S.A.X.PObj.Level 1} (hy : R.S.A.X.PObj.levelVal 1 y ∈ K.V) (v : R.S.A.X.PObj.tangentFiber y) : K.TL hy v = K.T v.1 := by
  rw [K.T_eq (congrArg (R.S.A.X.PObj.levelVal 1) (tangentProj_eq_of_mem_fiber v.2))]
  change fderiv ℝ K.h _ (fiberCoord K.isChart hy.1 v) = _
  rw [fiberCoord_apply]; rfl

/-- The coordinates are strictly differentiable along the submanifolds. -/
theorem SphereCoords.strictAlong {N : Set R.S.A.Obj} (hN : R.S.A.X.PObj.IsSmoothSubmanifold N) {y : R.S.A.X.PObj.Level 1} (hy : R.S.A.X.PObj.levelVal 1 y ∈ N) (hyV : R.S.A.X.PObj.levelVal 1 y ∈ K.V) :
    StrictAlong R.S.A.X.PObj N K.F (fun α => fderiv ℝ K.h (K.ψ (R.S.A.X.PObj.levelVal 1 y)) (chartVec K.isChart α)) (R.S.A.X.PObj.levelVal 1 y) :=
  (strictAlong_chart hN hy K.isChart hyV.1).comp hy ((K.contDiffOn.contDiffAt (K.isOpen_O.mem_nhds hyV.2)).hasStrictFDerivAt one_ne_zero)

theorem SphereCoords.isOpen_V : IsOpen K.V := K.ψ.continuousOn_toFun.isOpen_inter_preimage K.ψ.isOpen_source K.isOpen_O

theorem SphereCoords.mem_V : R.S.A.X.PObj.levelVal 1 x₀ ∈ K.V := ⟨K.mem_source, K.mem_O⟩

variable {y : R.S.A.X.PObj.Level 1} (hyV : R.S.A.X.PObj.levelVal 1 y ∈ K.V) (hy : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 y)) {L : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 y}} (hL : L ∈ (linearization R.F (pullΛ R Λ) y).support)
include h hn hR hs hz hy hL

set_option maxHeartbeats 1600000 in
-- the three values are compared in charts of `Q` and of the buildings
/-- **`τ` on the kernels** is the form `3 η` at the value of the sphere. -/
theorem sphereForm_coords (η : ManifoldForm 𝓘(ℝ, E) Q k) : resAlt (LinearMap.ker L) (sphereForm R η y) = resAlt (LinearMap.ker L) ((valueRep e q₁ η (K.F (R.S.A.X.PObj.levelVal 1 y)).1).compLinearMap (LinearMap.fst ℝ (Par k) K.G ∘ₗ K.TL hyV)) := by
  obtain ⟨T⟩ := isFiniteValued_sphereValues R (R.S.A.X.PObj.levelVal 1 y)
  obtain ⟨m, N, hN, hyN, hNW, hred, hNs, hT⟩ := h.exists_solution_sheet hn hR hy (inter_mem (T.isOpen.mem_nhds T.mem) (K.isOpen_V.mem_nhds hyV)) hL
  have hval : ∀ z ∈ N, ∀ j, T.e j z ∈ (valueMChart (E := E) q₁).source ∧ valueMChart (E := E) q₁ (T.e j z) = e.symm (K.F z).1 := fun z hzN j => by
    obtain ⟨q, h1, h2, h3⟩ := K.sphereValues_replicate hs hz (hNW hzN).2 (hNs z hzN)
    have h4 : T.e j z = ULift.up q := Multiset.eq_of_mem_replicate (h3 ▸ (T.values z (hNW hzN).1).symm ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val j))
    rw [h4, ← h2]
    exact ⟨h1, (e.symm_apply_apply _).symm⟩
  have h3 : T.n = 3 := by
    obtain ⟨q, -, -, h3⟩ := K.sphereValues_replicate hs hz hyV hy
    have h4 := congrArg Multiset.card ((T.values _ T.mem).symm.trans h3)
    simpa using h4
  ext v
  change sphereForm R η y (fun i => (v i).1) = valueRep e q₁ η _ fun i => (K.TL hyV (v i).1).1
  rw [sphereForm, sumForm_eq _ _ T y T.mem h3, alt_sum_apply]
  have key : ∀ j, pullOn (T.smooth j) (formFamily Homeomorph.ulift.{1} η) y T.mem (fun i => (v i).1) =
      (exists_chartRep (isChart_valueMChart q₁) (formFamily Homeomorph.ulift.{1} η : FormFam (QPoly E Q) k)).choose (e.symm (K.F (R.S.A.X.PObj.levelVal 1 y)).1) fun i => e.symm (K.TL hyV (v i).1).1 := fun j => by
    have h5 := (exists_chartRep (isChart_valueMChart q₁) (formFamily Homeomorph.ulift.{1} η : FormFam (QPoly E Q) k)).choose_spec
    refine (h5 ((QPoly E Q).levelMk 1 _ ((T.smooth j).mapsTo_levelSet 1 ⟨T.mem, levelVal_mem y⟩)) (hval _ hyN j).1 _).symm.trans ?_
    refine congrArg₂ (fun a b => (exists_chartRep (isChart_valueMChart q₁) (formFamily Homeomorph.ulift.{1} η : FormFam (QPoly E Q) k)).choose a b) (hval _ hyN j).2 (funext fun i => ?_)
    refine (congrArg (chartVec _) (tangentMapOnCLM_apply (T.smooth j) T.mem _ (v i).1)).trans ?_
    have hv := hT (v i).1 (LinearMap.mem_ker.1 (v i).2)
    have h6 := StrictAlong.eq_of_eventuallyEq hN hyN hred (strictAlong_of_isScSmoothOn hN.1 (T.smooth j) hyN T.mem (isChart_valueMChart q₁) (hval _ hyN j).1)
      ((K.strictAlong hN.1 hyN hyV).comp hyN (((e.symm : Par k →L[ℝ] E).comp (ContinuousLinearMap.fst ℝ (Par k) K.G)).hasStrictFDerivAt)) (eventually_of_mem self_mem_nhdsWithin fun z hzN => (hval z hzN j).2) hv
    refine h6.trans ?_
    rw [K.TL_apply, K.T_eq hv.1]; rfl
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, h3, nsmul_eq_mul]
  rfl

variable {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))

/-- **`Ω_w` on the kernels** is a form in the second part of the coordinates. -/
theorem heightWordForm_coords (w : List τ) : resAlt (LinearMap.ker L) (heightWordForm R hρ Θ β w y) = resAlt (LinearMap.ker L) ((K.restRep hρ Θ β w (K.F (R.S.A.X.PObj.levelVal 1 y)).2).compLinearMap (LinearMap.snd ℝ (Par k) K.G ∘ₗ K.TL hyV)) := by
  obtain ⟨m, N, hN, hyN, hNW, hred, hNs, hT⟩ := h.exists_solution_sheet hn hR hy (K.isOpen_V.mem_nhds hyV) hL
  ext v
  refine (wordForm_along (isFiniteValued_blockValues R hρ) (isFiniteValued_blockValues R hρ) K.smooth_N (fun z hzN hzV => K.blockValues_N hs hz ρ hzV (hNs z hzN)) _ w y hyV hN hyN hred (fun i => (v i).1) fun i => hT _ (LinearMap.mem_ker.1 (v i).2)).trans ?_
  refine altFamily_congr (heightWordForm R hρ Θ β w) (level_ext ((levelVal_levelMk _ _ _).trans (K.N_eq _ hyV.1 hyV.2 hy))) _ _ fun i => ?_
  refine (tangentMapOnCLM_apply K.smooth_N hyV _ (v i).1).trans ((K.TN_eq y hyV.1 hyV.2 hy (v i).1).trans ?_)
  change _ = (K.Tn _ (K.TL hyV (v i).1).2).1
  rw [K.TL_apply, K.T_eq (congrArg (R.S.A.X.PObj.levelVal 1) (tangentProj_eq_of_mem_fiber (v i).1.2))]
  rfl

include hyV in
/-- **The form `τ ∧ Ω_w` in the coordinates**, on the kernels at the solutions with one floor. -/
theorem sphereBlockForm_coords (η : ManifoldForm 𝓘(ℝ, E) Q k) (w : List τ) (v : Fin (k + wordDeg d w) → R.S.A.X.PObj.tangentFiber y) (hv : ∀ i, L (v i) = 0) :
    sphereBlockForm R hρ Θ β η w y v = extProd rfl (valueRep e q₁ η) (K.restRep hρ Θ β w) (K.F (R.S.A.X.PObj.levelVal 1 y)) fun i => K.T (v i).1 := by
  have h1 : resAlt (LinearMap.ker L) (sphereBlockForm R hρ Θ β η w y) = resAlt (LinearMap.ker L) ((extProd rfl (valueRep e q₁ η) (K.restRep hρ Θ β w) (K.F (R.S.A.X.PObj.levelVal 1 y))).compLinearMap (K.TL hyV)) := by
    rw [extProd_comp]
    refine (altWedge_compLinearMap _ _ _).trans ?_
    refine (congrArg₂ altWedge (sphereForm_coords h hn hR hs hz K hyV hy hL η) (heightWordForm_coords h hn hR hs hz K hyV hy hL hρ Θ β w)).trans ?_
    exact (altWedge_compLinearMap _ _ _).symm
  refine (congrArg (fun a : LinearMap.ker L [⋀^Fin (k + wordDeg d w)]→ₗ[ℝ] ℝ => a fun i => ⟨v i, LinearMap.mem_ker.2 (hv i)⟩) h1).trans ?_
  exact congrArg (extProd rfl (valueRep e q₁ η) (K.restRep hρ Θ β w) (K.F (R.S.A.X.PObj.levelVal 1 y))) (funext fun i => K.TL_apply hyV (v i))

end Coords

section Nil

variable (hs : 𝒰 ⊆ markedSet δ) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) {e : E ≃L[ℝ] Par k} {q₁ q₀ : Q} {x₀ : R.S.A.X.PObj.Level 1} (K : SphereCoords R 𝒰 Λ e q₁ q₀ x₀)
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))

include hs hz in
/-- **The form of the empty word is `1`** at the solutions whose only marked points are the three points of the sphere. -/
theorem SphereCoords.restRep_nil {a : R.S.A.Obj} (haV : a ∈ K.V) (ha : IsOneSol R 𝒰 Λ a) {γ : Building H 3 (δ.δ 0).δ} (hγ : R.g a = buildingClass δ γ) (h3 : γ.data.mark.ncard = 3) (v : Fin (wordDeg d ([] : List τ)) → K.G) : K.restRep hρ Θ β [] (K.F a).2 v = 1 := by
  have hγm : γ.HasSphere := by
    obtain ⟨γ', h1, -, h2⟩ := ha
    have h4 : buildingClass δ γ ∈ 𝒰 := by rw [← hγ, h1]; exact h2.1
    exact (mem_markedSet.1 (hs h4)).hasSphere le_rfl (δ.δ 0).pos
  have h4 : γ.restMark = ∅ := by
    have h5 : γ.sphereMark = γ.data.mark := eq_of_subset_of_ncard_le γ.sphereMark_subset (by rw [h3, hγm.ncard_sphereMark le_rfl (δ.δ 0).pos]) γ.isBuilding.finite_mark
    rw [Building.restMark, h5, sdiff_self]
  have h6 : blockValues ρ R (R.S.A.X.PObj.levelVal 1 (K.n (K.F a).2)) = 0 := by
    rw [← show K.N a = R.S.A.X.PObj.levelVal 1 (K.n (K.F a).2) from K.N_eq a haV.1 haV.2 ha, ← K.blockValues_N hs hz ρ haV ha, blockValues_eq ρ hγ hγm]
    refine Multiset.card_eq_zero.1 ?_
    rw [Multiset.card_map, Building.blockMultiset, Multiset.card_map]
    exact (ncard_eq_toFinset_card _ γ.finite_restMark).symm.trans (by rw [h4, ncard_empty])
  obtain ⟨T⟩ := isFiniteValued_blockValues (ρ := ρ) R hρ (R.S.A.X.PObj.levelVal 1 (K.n (K.F a).2))
  have h7 : T.n = 0 := by
    have h8 := congrArg Multiset.card ((T.values _ T.mem).symm.trans h6)
    simpa using h8
  have h9 : (Finset.univ : Finset (Fin T.n)) = ∅ := by rw [Finset.univ_eq_empty_iff, h7]; exact Fin.isEmpty
  change heightWordForm R hρ Θ β [] _ _ = 1
  rw [heightWordForm, wordForm_eq _ _ _ T _ T.mem]
  change (if (Finset.univ : Finset (Fin T.n)) = ∅ then altOne else 0) _ = 1
  rw [if_pos h9]; rfl

end Nil

/-! ## 3. Near a union -/

section Union

/-- A product of two forms which are pulled back on a subspace. -/
theorem wedge_eq_extProd {M A B : Type*} [AddCommGroup M] [Module ℝ M] [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] {V : Submodule ℝ M} {p q r : ℕ} (e : p + q = r) {a : M [⋀^Fin p]→ₗ[ℝ] ℝ} {b : M [⋀^Fin q]→ₗ[ℝ] ℝ}
    {a' : A → A [⋀^Fin p]→ₗ[ℝ] ℝ} {b' : B → B [⋀^Fin q]→ₗ[ℝ] ℝ} {z : A × B} {S : M →ₗ[ℝ] A} {T : M →ₗ[ℝ] B} (ha : resAlt V a = resAlt V ((a' z.1).compLinearMap S)) (hb : resAlt V b = resAlt V ((b' z.2).compLinearMap T)) (v : Fin r → M) (hv : ∀ i, v i ∈ V) :
    ((altWedge a b).domDomCongr (finCongr e)) v = extProd e a' b' z fun i => (S (v i), T (v i)) := by
  have h1 : resAlt V ((altWedge a b).domDomCongr (finCongr e)) = resAlt V ((extProd e a' b' z).compLinearMap (S.prod T)) := by
    rw [extProd_comp]
    refine ofAlt_injective _ ?_
    rw [ofAlt_resAlt_wedge, ofAlt_resAlt_wedge, ha, hb]
    rfl
  exact congrArg (fun a : V [⋀^Fin r]→ₗ[ℝ] ℝ => a fun i => ⟨v i, hv i⟩) h1

variable (R 𝒰 Λ) in
/-- **The operators at the parts of a union.** Near an object over a union `W₁ ∪ W₂` the maps to the two parts take solutions with one floor to solutions with one floor, and the kernel of each operator of the linearization into the kernel of an operator at the part. -/
def HasUnionKernels : Prop := ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (W₁ W₂ : Set α.dom.S) (hW : α.IsSplit h W₁ W₂) (_ : IsSolutionFor 𝒰 Λ α) (x : R.S.A.X.PObj.Level 1) (f : UnionCuts R hW x),
  ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), IsOneSol R 𝒰 Λ a → (∀ i, IsOneSol R 𝒰 Λ (f.cutAt i a)) ∧
    ∀ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y = a → ∀ L ∈ (linearization R.F (pullΛ R Λ) y).support, ∀ (i : Fin 2) (y' : R.S.A.X.PObj.Level 1), R.S.A.X.PObj.levelVal 1 y' = f.cutAt i a →
      ∃ L' ∈ (linearization R.F (pullΛ R Λ) y').support, ∀ v : R.S.A.X.PObj.tangentFiber y, L v = 0 → ∀ v' : R.S.A.X.PObj.tangentFiber y', v'.1 = tangentMapOn (f.smooth i) v.1 → L' v' = 0

variable (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : 𝒰 ⊆ markedSet δ) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) (hU : HasUnionKernels R 𝒰 Λ)
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))

include hs in
/-- **The values near a union**: those off the sphere are the values of the two parts, and those on the sphere are the values on each part. -/
theorem values_union {α : Building H 3 (δ.δ 0).δ} {hα : α.IsMarked} {W₁ W₂ : Set α.dom.S} {hW : α.IsSplit hα W₁ W₂} {x : R.S.A.X.PObj.Level 1} (f : UnionCuts R hW x) {z : R.S.A.Obj} (hzs : IsOneSol R 𝒰 Λ z) (hc : ∀ i, IsOneSol R 𝒰 Λ (f.cutAt i z))
    (hp : ∀ γ : Building H 3 (δ.δ 0).δ, R.g z = buildingClass δ γ → IsSolutionFor 𝒰 Λ γ → ∃ (h' : γ.IsMarked) (V₁ V₂ : Set γ.dom.S) (hV : γ.IsSplit h' V₁ V₂), R.g (f.cutAt 0 z) = buildingClass δ (Building.part hV.left) ∧ R.g (f.cutAt 1 z) = buildingClass δ (Building.part hV.right)) :
    blockValues ρ R z = blockValues ρ R (f.cutAt 1 z) + blockValues ρ R (f.cutAt 0 z) ∧ sphereValues R z = sphereValues R (f.cutAt 1 z) := by
  obtain ⟨γ, h1, -, h3⟩ := hzs
  obtain ⟨h', V₁, V₂, hV, p0, p1⟩ := hp γ h1 h3
  have key : ∀ i {γ' : Building H 3 (δ.δ 0).δ}, R.g (f.cutAt i z) = buildingClass δ γ' → γ'.HasSphere := fun i γ' hγ => by
    obtain ⟨γ'', g1, -, g3⟩ := hc i
    have g4 : buildingClass δ γ' ∈ 𝒰 := by rw [← hγ, g1]; exact g3.1
    exact (mem_markedSet.1 (hs g4)).hasSphere le_rfl (δ.δ 0).pos
  have hh := h'.hasSphere le_rfl (δ.δ 0).pos
  obtain ⟨e1, -, e3⟩ := hV.blockMultiset_eq (ρ := ρ) (key 0 p0) (key 1 p1)
  rw [blockValues_eq ρ h1 hh, blockValues_eq ρ p0 (key 0 p0), blockValues_eq ρ p1 (key 1 p1), sphereValues_eq h1 hh, sphereValues_eq p1 (key 1 p1), e1, e3, Multiset.map_add]
  exact ⟨rfl, rfl⟩

include h hn hR hs hz hU in
set_option maxHeartbeats 1600000 in
-- the forms of two systems of coordinates and their pull-backs
/-- **The form `τ ∧ Ω_w` near a union.** -/
theorem sphereBlockForm_union {e : E ≃L[ℝ] Par k} {q₁ q₀ : Q} (η : ManifoldForm 𝓘(ℝ, E) Q k) (α : Building H 3 (δ.δ 0).δ) (hα : α.IsMarked) (W₁ W₂ : Set α.dom.S) (hW : α.IsSplit hα W₁ W₂) (sα : IsSolutionFor 𝒰 Λ α) (x : R.S.A.X.PObj.Level 1) (f : UnionCuts R hW x)
    (K₀ : SphereCoords R 𝒰 Λ e q₁ q₀ (f.xb 0)) (K₁ : SphereCoords R 𝒰 Λ e q₁ q₀ (f.xb 1)) (w : List τ) :
    ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∀ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y = a → IsOneSol R 𝒰 Λ a → ∀ L ∈ (linearization R.F (pullΛ R Λ) y).support, ∀ v : Fin (k + wordDeg d w) → R.S.A.X.PObj.tangentFiber y, (∀ i, L (v i) = 0) →
      sphereBlockForm R hρ Θ β η w y v = ∑ S : Finset (Fin w.length), (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) *
        (if hS : k + wordDeg d (Weyl.restrictWord w Sᶜ) + wordDeg d (Weyl.restrictWord w S) = k + wordDeg d w then
          extProd hS (extProd rfl (valueRep e q₁ η) (K₁.restRep hρ Θ β (Weyl.restrictWord w Sᶜ))) (K₀.restRep hρ Θ β (Weyl.restrictWord w S)) (((K₁.F (f.cutAt 1 a)).1, (K₁.F (f.cutAt 1 a)).2), (K₀.F (f.cutAt 0 a)).2)
            fun i => (K₁.T (tangentMapOn (f.smooth 1) (v i).1), (K₀.T (tangentMapOn (f.smooth 0) (v i).1)).2) else 0) := by
  have hinv : (Building.part (hW.isPart_inter f.top)).inv = sphereInv := by
    refine (BuildingData.inv_restrict (hW.isPart_inter f.top) le_rfl (δ.δ 0).pos).trans ?_
    rw [hW.inter]; exact slab_sphereIdx hα f.top
  have hV0 : ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), f.cutAt 0 a ∈ K₀.V := ((f.smooth 0).continuousOn.continuousAt (f.isOpen_O.mem_nhds f.mem)).eventually (by rw [f.cutAt_x 0]; exact K₀.isOpen_V.mem_nhds K₀.mem_V)
  have hV1 : ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), f.cutAt 1 a ∈ K₁.V := ((f.smooth 1).continuousOn.continuousAt (f.isOpen_O.mem_nhds f.mem)).eventually (by rw [f.cutAt_x 1]; exact K₁.isOpen_V.mem_nhds K₁.mem_V)
  have hall := ((((f.isOpen_O.eventually_mem f.mem).and hV0).and hV1).and (hU α hα W₁ W₂ hW sα x f)).and (f.eventually_parts (𝒰 := 𝒰) (Λ := Λ) (fun γ hγ => mem_markedSet.1 (hs hγ.1)) hinv)
  filter_upwards [hall.eventually_nhds] with a ha y hya hsol L hL v hv
  subst hya
  obtain ⟨⟨⟨⟨hyO, h0V⟩, h1V⟩, hK⟩, -⟩ := ha.self_of_nhds
  obtain ⟨m, N, hN, hyN, hNW, hred, hNs, hT⟩ := h.exists_solution_sheet hn hR hsol ha hL
  have hval : ∀ z ∈ N ∩ f.O, blockValues ρ R z = blockValues ρ R (f.cutAt 1 z) + blockValues ρ R (f.cutAt 0 z) ∧ sphereValues R z = sphereValues R (f.cutAt 1 z) := fun z hzN => by
    obtain ⟨⟨-, g1⟩, g2⟩ := hNW hzN.1
    refine values_union hs f (hNs z hzN.1) (g1 (hNs z hzN.1)).1 fun γ h1 h2 => ?_
    obtain ⟨-, e', h', hV, p0, p1, -⟩ := g2 γ h1 h2
    exact ⟨h', _, _, hV, p0, p1⟩
  obtain ⟨hc, hK⟩ := hK hsol
  let P := R.S.A.X.PObj
  let yb : Fin 2 → P.Level 1 := fun i => P.levelMk 1 _ ((f.smooth i).mapsTo_levelSet 1 ⟨hyO, levelVal_mem y⟩)
  let τb : ∀ i, P.tangentFiber y →ₗ[ℝ] P.tangentFiber (yb i) := fun i => (tangentMapOnCLM (f.smooth i) hyO (levelVal_levelMk _ _ _).symm : P.tangentFiber y →L[ℝ] P.tangentFiber (yb i))
  have hτb : ∀ i v, (τb i v).1 = tangentMapOn (f.smooth i) v.1 := fun i v => tangentMapOnCLM_apply _ _ _ _
  have hker := fun i => hK y rfl L hL i (yb i) rfl
  have hv' : ∀ i, v i ∈ LinearMap.ker L := fun i => LinearMap.mem_ker.2 (hv i)
  have r0 : ∀ w' : List τ, resAlt (LinearMap.ker L) (pullOn (f.smooth 0) (heightWordForm R hρ Θ β w') y hyO) =
      resAlt (LinearMap.ker L) ((K₀.restRep hρ Θ β w' (K₀.F (f.cutAt 0 (P.levelVal 1 y))).2).compLinearMap (LinearMap.snd ℝ (Par k) K₀.G ∘ₗ K₀.TL (y := yb 0) h0V ∘ₗ τb 0)) := fun w' => by
    obtain ⟨L', hL', h2⟩ := hker 0
    have h3 := heightWordForm_coords h hn hR hs hz K₀ (y := yb 0) h0V (hc 0) hL' hρ Θ β w'
    ext u
    exact congrArg (fun a : LinearMap.ker L' [⋀^Fin (wordDeg d w')]→ₗ[ℝ] ℝ => a fun i => ⟨τb 0 (u i).1, LinearMap.mem_ker.2 (h2 _ (LinearMap.mem_ker.1 (u i).2) _ (hτb 0 _))⟩) h3
  have r1 : ∀ w' : List τ, resAlt (LinearMap.ker L) (altWedge (pullOn (f.smooth 1) (sphereForm R η) y hyO) (pullOn (f.smooth 1) (heightWordForm R hρ Θ β w') y hyO)) =
      resAlt (LinearMap.ker L) ((extProd rfl (valueRep e q₁ η) (K₁.restRep hρ Θ β w') (K₁.F (f.cutAt 1 (P.levelVal 1 y)))).compLinearMap (K₁.TL (y := yb 1) h1V ∘ₗ τb 1)) := fun w' => by
    obtain ⟨L', hL', h2⟩ := hker 1
    rw [← pullOn_sphereBlockForm]
    ext u
    refine (sphereBlockForm_coords h hn hR hs hz K₁ (y := yb 1) h1V (hc 1) hL' hρ Θ β η w' (fun i => τb 1 (u i).1) fun i => h2 _ (LinearMap.mem_ker.1 (u i).2) _ (hτb 1 _)).trans ?_
    exact congrArg _ (funext fun i => (K₁.TL_apply (y := yb 1) h1V _).symm)
  have hS : ∀ S : Finset (Fin w.length), k + wordDeg d (Weyl.restrictWord w Sᶜ) + wordDeg d (Weyl.restrictWord w S) = k + wordDeg d w := fun S => (Nat.add_assoc _ _ _).trans (congrArg (k + ·) (wordDeg_restrictWord_add d w S))
  have h1 := sphereForm_eq_along η hN y hyO hyN hred (f.smooth 1) (fun z hz => (hval z hz).2) (LinearMap.ker L) fun v hv => hT v (LinearMap.mem_ker.1 hv)
  have h3 := fun (α : Fin (wordDeg d w) → P.tangentFiber y) (hα : ∀ i, α i ∈ LinearMap.ker L) => wordForm_split_finset (isFiniteValued_blockValues R hρ) (isFiniteValued_blockValues R hρ) (isFiniteValued_blockValues R hρ) (f.smooth 1) (f.smooth 0)
    (fun z hz => (hval z hz).1) (fun i => formFamily Homeomorph.ulift.{1} (heightForm (Θ i) (β i))) w y hyO hN hyN hred α fun i => hT _ (LinearMap.mem_ker.1 (hα i))
  refine (altWedge_sum_left h3 h1 hS v hv').trans (Finset.sum_congr rfl fun S _ => congrArg _ ?_)
  rw [dif_pos (hS S)]
  refine (wedge_eq_extProd (hS S) (a' := extProd rfl (valueRep e q₁ η) (K₁.restRep hρ Θ β (Weyl.restrictWord w Sᶜ))) (b' := K₀.restRep hρ Θ β (Weyl.restrictWord w S)) (z := (K₁.F (f.cutAt 1 (P.levelVal 1 y)), (K₀.F (f.cutAt 0 (P.levelVal 1 y))).2)) (r1 _) (r0 _) v hv').trans ?_
  have q0 : ∀ i, (K₀.TL (y := yb 0) h0V (τb 0 (v i))).2 = (K₀.T (tangentMapOn (f.smooth 0) (v i).1)).2 := fun i => congrArg Prod.snd ((K₀.TL_apply (y := yb 0) h0V _).trans (congrArg K₀.T (hτb 0 _)))
  exact congrArg (extProd (hS S) _ _ _) (funext fun i => Prod.ext ((K₁.TL_apply (y := yb 1) h1V _).trans (congrArg K₁.T (hτb 1 _))) (q0 i))

include h hn hR hs hz hU in
/-- **The forms in the coordinates**, `HasFormSplit`. -/
theorem hasFormSplit (η : ManifoldForm 𝓘(ℝ, E) Q k) (e : E ≃L[ℝ] Par k) : HasFormSplit R 𝒰 Λ hρ Θ β η e := fun q₁ q₀ =>
  ⟨valueRep e q₁ η, fun _ K w => K.restRep hρ Θ β w, fun x₀ K w => by
    filter_upwards [K.isOpen_V.mem_nhds K.mem_V] with a ha y hya hsol L hL v hv
    subst hya
    exact sphereBlockForm_coords h hn hR hs hz K ha hsol hL hρ Θ β η w v hv,
  fun x₀ K a ha hsol γ hγ h3 v => K.restRep_nil hs hz hρ Θ β ha hsol hγ h3 v, fun α hα W₁ W₂ hW sα x f K₀ K₁ w => sphereBlockForm_union h hn hR hs hz hU hρ Θ β η α hα W₁ W₂ hW sα x f K₀ K₁ w⟩

end Union

end SFT
