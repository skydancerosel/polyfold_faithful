import SFT.Invariance.BlockGluing
import SFT.Invariance.KernelSplitting

/-!
# The coordinates at a boundary point joined from a rigid curve and a rigid block

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4.

The index at the joined building is `2 n = 1 + 0 + (2 n - 1)`: the outward direction, the curve, the block. So `PartGerm.exists_splitting_of_index` applies to a germ `IsJoinGerm` with the curve and the block as its two parts.

* `IsPartReady`: what is used of a perturbation at one point: linearization data, the branching of the kernels, general position, and the index. It holds at the solutions for a `ConsistentPerturbation` (`ConsistentPerturbation.isPartReady`) and for a `MarkedPerturbation` (`MarkedPerturbation.isPartReady`);
* `HasFaceBlock`: the coordinates `FaceBlock` exist at `x`, with the outward form;
* **`IsJoinGerm.exists_faceBlock`**: the coordinates at a joined building for two parts of index `k_v`, `k_u`, if the index at `x` is `1 + k_u + k_v`;
* `IsJoinGerm.exists_related`: related operators at the joined building and at the two parts;
* `MarkedPerturbation.isPartReady_upp`, `MarkedPerturbation.isPartReady_low`: the data at a rigid curve and a rigid block; **`MarkedPerturbation.exists_faceBlock_upp`**, **`MarkedPerturbation.exists_faceBlock_low`**: a rigid curve below, or above, a rigid block.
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} {q₀ : Q}

/-- **What is used of a perturbation at one point** `x` over a solution of index `k + 1`: the linearization of `Λ`, the branching of the kernels, general position, `ind(∂̄_J̃, x) = k`, and a positive weight. -/
structure IsPartReady (R : CRRep δ) (Λ : FormSpace δ → ℚ≥0) (k : ℕ) (x : R.S.A.X.PObj.Level 1) : Prop where
  lin : Nonempty (LocalLinData R.S.A (pullΛ R Λ) x)
  ker : Nonempty (KernelBranching R.S.A R.F (pullΛ R Λ) (R.S.A.X.PObj.levelVal 1 x))
  onto : IsReducedOntoAtPt R.F (pullΛ R Λ) x
  index : R.S.A.B.IsIndexAt R.F (R.S.A.X.PObj.levelVal 1 x) k
  pos : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x))

theorem ConsistentPerturbation.isPartReady (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) {α : Building H 3 (δ.δ 0).δ}
    (hα : IsSolutionFor 𝒰 Λ α) {k : ℕ} (hi : HasInd R α (k + 1)) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) : IsPartReady R Λ k x where
  lin := h.nonempty_localLinData (hx ▸ hα.1)
  ker := h.nonempty_kernelBranching hF hft (mem_classPart_of_solution (R := R) hα hx) (pos_of_solution hR hF hα hx)
  onto := h.reducedOnto_of_solution hR hF hα hx
  index := (add_sub_cancel_right (k : ℤ) 1) ▸ h.isIndexAt_of_hasInd hR hF hα hi hx
  pos := pos_of_solution hR hF hα hx

theorem MarkedPerturbation.isPartReady (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {k : ℕ} (hi : HasInd R α (k + 1))
    {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) : IsPartReady R Λ k x := by
  have hF := (isTameFredholm_rep hn hR).1
  have hpos : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x)) := by rw [pullΛ_section hR hF.1.1.1 Λ hx]; exact hα.2
  have h2 : R.S.A.B.IsIndexAt R.F (R.S.A.X.PObj.levelVal 1 x) k := (add_sub_cancel_right (k : ℤ) 1) ▸ h.isIndexAt_of_hasInd hR hF hα hi hx
  have h0 : R.g (R.S.A.X.PObj.levelVal 1 x) ∈ 𝒰 := by rw [hx]; exact hα.1
  have hgp : IsReducedOntoAtPt R.F (pullΛ R Λ) x := by
    obtain ⟨h1, h3⟩ := h.generalPos _ h0 hpos
    rw [show R.S.A.X.PObj.levelMk 1 (R.S.A.X.PObj.levelVal 1 x) h1 = x from R.S.A.X.PObj.levelVal_injective 1 (R.S.A.X.PObj.levelVal_levelMk 1 _ h1)] at h3
    exact h3
  have hK := h.exists_sheets hn hR hα hi hx
  exact ⟨h.nonempty_localLinData h0, ⟨hK.choose⟩, hgp, h2, hpos⟩

section Join

variable {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝒥 : Type} [Fintype 𝒥] {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach}
  {𝔤 : PartGerm R.S.A R.F x xb G} {Λb : 𝒥 → FormSpace δ → ℚ≥0} {bv bu bm : 𝒥}

/-- **The coordinates exist at `x`**: there is a linear form `ρ`, zero exactly on the variations and positive only on vectors which are not inward; a variation which does not move `x` to first order does not move the parts; the operator `L_C` over the trivial cylinders is an isomorphism (`constVec = 0`); and there are coordinates `FaceBlock` for every `h` with `ρ h = 1`. -/
def HasFaceBlock (𝔤 : PartGerm R.S.A R.F x xb G) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet) (honto : 𝔤.Onto) : Prop :=
    ∃ (ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hys v = t) (h0 : ∀ v, 𝔤.dg hys v = 0 → ∀ b, 𝔤.dgb hyb b v = 0), (∃ h, ρ h = 1) ∧
      (∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hys).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1) ∧
      (𝔤.blockData hys hyb honto ρ hρ h0).constVec = ⊥ ∧ ∀ h, ρ h = 1 → Nonempty (FaceBlock (𝔤.blockData hys hyb honto ρ hρ h0) h)

/-- **The coordinates at a joined building.** Let the parts have the indices `k_v`, `k_u ≥ 0` and `x` the index `1 + k_u + k_v`. Then the coordinates exist at `x`. -/
theorem IsJoinGerm.exists_faceBlock (hj : IsJoinGerm hv hu M T 𝔤 Λ Λb bv bu bm) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {kv ku : ℕ} (rx : IsPartReady R Λ (1 + (ku + kv)) x) (rv : IsPartReady R (Λb bv) kv (xb bv)) (ru : IsPartReady R (Λb bu) ku (xb bu))
    (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet) :
    HasFaceBlock 𝔤 hys hyb hj.onto := by
  classical
  have hU : ({bu, bv} : Finset 𝒥) = Finset.univ := Finset.eq_univ_of_forall fun b => by simpa using hj.all b
  let i : 𝒥 → ℕ := fun b => if b = bu then ku else kv
  have iu : i bu = ku := if_pos rfl
  have iv : i bv = kv := if_neg hj.ne.symm
  have hr : ∀ b, IsPartReady R (Λb b) (i b) (xb b) := forall_of_two hj.all (iu.symm ▸ ru) (iv.symm ▸ rv)
  have hs : 1 + ∑ b, i b = 1 + (ku + kv) := by rw [← hU, Finset.sum_pair hj.ne, iu, iv]
  have h0 : ∀ v, 𝔤.dg hys v = 0 → ∀ b, 𝔤.dgb hyb b v = 0 := fun w hw b => Subtype.ext (hj.deriv w (congrArg Subtype.val hw) b)
  obtain ⟨f⟩ := hj.iso
  have hd : R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) = 1 := (degIndex_eq_top (class_bld T)).trans f.top
  obtain ⟨d⟩ := rx.lin
  have hi : R.S.A.B.IsIndexAt R.F (R.S.A.X.PObj.levelVal 1 x) ((1 + ∑ b, i b : ℕ) : ℤ) := by rw [hs]; exact rx.index
  have key := 𝔤.exists_splitting_of_index hys hyb (isTame_rep R) hF (hasScPlusSectionsThrough_rep R) hd hj.supports hj.onto d (fun b => (hr b).lin) rx.ker (fun b => (hr b).ker) (fun b => (hr b).onto) (support_nonempty hF d rx.pos) (i := i) hi (fun b => (hr b).index) h0
  exact key.imp fun ρ r => r.imp fun hρ r => Exists.intro h0 ⟨r.1, fun α t ht => (r.2.1 α t ht).2, r.2.2⟩

/-- **There are related operators of `Lin(∂̄_J̃, x)` and `Lin(∂̄_J̃, x_b)`**: those of a branch of `Λ`. -/
theorem IsJoinGerm.exists_related (hj : IsJoinGerm hv hu M T 𝔤 Λ Λb bv bu bm) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {k kv ku : ℕ} (rx : IsPartReady R Λ k x) (rv : IsPartReady R (Λb bv) kv (xb bv)) (ru : IsPartReady R (Λb bu) ku (xb bu))
    {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} {hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet} (ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hys v = t) (h0 : ∀ v, 𝔤.dg hys v = 0 → ∀ b, 𝔤.dgb hyb b v = 0) :
    ∃ (S : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K) (Sb : ∀ b, ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K), S ∈ (𝔤.point hys).linSet R.F ∧ (∀ b, Sb b ∈ (𝔤.pointb hyb b).linSet R.F) ∧ (𝔤.blockData hys hyb hj.onto ρ hρ h0).Related S (ContinuousLinearMap.piMap Sb) := by
  refine Nonempty.elim rx.lin fun d => ?_
  have h1 : ∀ b, Nonempty (LocalLinData R.S.A (pullΛ R (Λb b)) (xb b)) := forall_of_two hj.all ru.lin rv.lin
  have h2 : ∀ b, Nonempty (KernelBranching R.S.A R.F (pullΛ R (Λb b)) (R.S.A.X.PObj.levelVal 1 (xb b))) := forall_of_two hj.all ru.ker rv.ker
  have h3 := support_nonempty hF d rx.pos
  have h4 := 𝔤.exists_related (Λ := pullΛ R Λ) (Λb := fun b => pullΛ R (Λb b)) hys hyb hF (hasScPlusSectionsThrough_rep R) hj.supports d h1 rx.ker h2 h3 hj.onto ρ hρ h0
  exact h4

namespace MarkedPerturbation

variable (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)

include h hn hR in
/-- What is used of the perturbations, at the three points: a rigid curve below a rigid block. -/
theorem isPartReady_upp (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (hv : v.data.top = 0) (hu : u.data.top = 0) (rv : IsRigid R 𝒰₀ Λ₀ v) (ru : IsRigidBlock R 𝒰 Λ q₀ u) (hj : IsJoinGerm hv hu M T 𝔤 Λ Λb bv bu bm) (hΛv : Λb bv = Λ₀) (hΛu : Λb bu = Λ)
    (hxv : R.g (R.S.A.X.PObj.levelVal 1 (xb bv)) = buildingClass δ v) (hxu : R.g (R.S.A.X.PObj.levelVal 1 (xb bu)) = buildingClass δ u) :
    IsPartReady R Λ (1 + (2 * n - 1 + 0)) x ∧ IsPartReady R (Λb bv) 0 (xb bv) ∧ IsPartReady R (Λb bu) (2 * n - 1) (xb bu) := by
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  have hα := h.isBlockFace_join_upp hn hR hv hu rv ru M
  obtain ⟨f⟩ := hj.iso
  have hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) := (class_bld T).trans (buildingClass_eq.2 ⟨f.symm⟩)
  have e1 : ((1 + (2 * n - 1 + 0) : ℕ) : ℤ) + 1 = 2 * n + 1 := by omega
  have e2 : ((2 * n - 1 : ℕ) : ℤ) + 1 = 2 * n := by omega
  have e3 : ((0 : ℕ) : ℤ) + 1 = 1 := by omega
  have r1 : IsPartReady R Λ (1 + (2 * n - 1 + 0)) x := h.isPartReady hn hR hα.1 (by rw [e1]; exact hα.2.1) hx
  have r2 : IsPartReady R (Λb bv) 0 (xb bv) := by rw [hΛv]; exact h₀.isPartReady hR hF hft rv.1.1 (by rw [e3]; exact rv.1.2) hxv
  have r3 : IsPartReady R (Λb bu) (2 * n - 1) (xb bu) := by rw [hΛu]; exact h.isPartReady hn hR ru.1 (by rw [e2]; exact ru.2.1) hxu
  exact ⟨r1, r2, r3⟩

include h hn hR in
/-- **A rigid curve below a rigid block**: the coordinates at the boundary point. -/
theorem exists_faceBlock_upp (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (hv : v.data.top = 0) (hu : u.data.top = 0) (rv : IsRigid R 𝒰₀ Λ₀ v) (ru : IsRigidBlock R 𝒰 Λ q₀ u) (hj : IsJoinGerm hv hu M T 𝔤 Λ Λb bv bu bm) (hΛv : Λb bv = Λ₀) (hΛu : Λb bu = Λ)
    (hxv : R.g (R.S.A.X.PObj.levelVal 1 (xb bv)) = buildingClass δ v) (hxu : R.g (R.S.A.X.PObj.levelVal 1 (xb bu)) = buildingClass δ u) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet) :
    HasFaceBlock 𝔤 hys hyb hj.onto := by
  obtain ⟨r1, r2, r3⟩ := h.isPartReady_upp hn hR h₀ hv hu rv ru hj hΛv hΛu hxv hxu
  exact hj.exists_faceBlock (isTameFredholm_rep hn hR).1 r1 r2 r3 hys hyb

include h hn hR in
/-- What is used of the perturbations, at the three points: a rigid curve above a rigid block. -/
theorem isPartReady_low (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (hv : v.data.top = 0) (hu : u.data.top = 0) (rv : IsRigidBlock R 𝒰 Λ q₀ v) (ru : IsRigid R 𝒰₁ Λ₁ u) (hj : IsJoinGerm hv hu M T 𝔤 Λ Λb bv bu bm) (hΛv : Λb bv = Λ) (hΛu : Λb bu = Λ₁)
    (hxv : R.g (R.S.A.X.PObj.levelVal 1 (xb bv)) = buildingClass δ v) (hxu : R.g (R.S.A.X.PObj.levelVal 1 (xb bu)) = buildingClass δ u) :
    IsPartReady R Λ (1 + (0 + (2 * n - 1))) x ∧ IsPartReady R (Λb bv) (2 * n - 1) (xb bv) ∧ IsPartReady R (Λb bu) 0 (xb bu) := by
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  have hα := h.isBlockFace_join_low hn hR hv hu ru rv M
  obtain ⟨f⟩ := hj.iso
  have hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) := (class_bld T).trans (buildingClass_eq.2 ⟨f.symm⟩)
  have e1 : ((1 + (0 + (2 * n - 1)) : ℕ) : ℤ) + 1 = 2 * n + 1 := by omega
  have e2 : ((2 * n - 1 : ℕ) : ℤ) + 1 = 2 * n := by omega
  have e3 : ((0 : ℕ) : ℤ) + 1 = 1 := by omega
  have r1 : IsPartReady R Λ (1 + (0 + (2 * n - 1))) x := h.isPartReady hn hR hα.1 (by rw [e1]; exact hα.2.1) hx
  have r2 : IsPartReady R (Λb bv) (2 * n - 1) (xb bv) := by rw [hΛv]; exact h.isPartReady hn hR rv.1 (by rw [e2]; exact rv.2.1) hxv
  have r3 : IsPartReady R (Λb bu) 0 (xb bu) := by rw [hΛu]; exact h₁.isPartReady hR hF hft ru.1.1 (by rw [e3]; exact ru.1.2) hxu
  exact ⟨r1, r2, r3⟩

include h hn hR in
/-- **A rigid curve above a rigid block**: the coordinates at the boundary point. -/
theorem exists_faceBlock_low (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (hv : v.data.top = 0) (hu : u.data.top = 0) (rv : IsRigidBlock R 𝒰 Λ q₀ v) (ru : IsRigid R 𝒰₁ Λ₁ u) (hj : IsJoinGerm hv hu M T 𝔤 Λ Λb bv bu bm) (hΛv : Λb bv = Λ) (hΛu : Λb bu = Λ₁)
    (hxv : R.g (R.S.A.X.PObj.levelVal 1 (xb bv)) = buildingClass δ v) (hxu : R.g (R.S.A.X.PObj.levelVal 1 (xb bu)) = buildingClass δ u) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet) :
    HasFaceBlock 𝔤 hys hyb hj.onto := by
  obtain ⟨r1, r2, r3⟩ := h.isPartReady_low hn hR h₁ hv hu rv ru hj hΛv hΛu hxv hxu
  exact hj.exists_faceBlock (isTameFredholm_rep hn hR).1 r1 r2 r3 hys hyb

end MarkedPerturbation

end Join

end SFT
