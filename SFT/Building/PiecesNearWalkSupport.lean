import SFT.Building.PiecesNearWalkCurve

/-!
# The part of a glued surface off the cores

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, Lectures 3, 7, 8, 11 (gluing at the interfaces, forms which vanish near the ends).

Let `T ⊆ S` be an open set, for example the union of the trivial cylinders of a building `B` on `S`.  The core at the depth `ℓ₀` is the set of the points off `T` which do not lie in the discs `{s > ℓ₀}` at the punctures and nodal points.
Perturbations are forms which vanish off the image of this set in the glued surface.

* `coreSet 𝔅 hB T ℓ₀`: the core.
* `exists_polar_of_rel`: two points which are identified by the gluing lie on a neck, at the depths `s` and `R - s`.
* **`proj_notMem_core`**: the points of `T` and the points at the depth `> ℓ₀` are not identified with points of the core, if on every glued neck their depth is `< R - ℓ₀`.
* `proj_notMem_special`: the points of the necks and of the core, other than the punctures and nodal points of `S`, are no punctures or nodal points of the glued surface.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ}

variable (hB) in
/-- **The core**: the points off `T` which do not lie in the discs `{s > ℓ₀}`. -/
def coreSet (𝔅 : BuildingDisks B) (T : Set (NodedSurface.sigma Y).S) (ℓ₀ : ℝ) : Set (NodedSurface.sigma Y).S :=
  {y | y ∉ T ∧ ∀ x ∈ (endSystem δ hB).pts, y ∉ (𝔅.chart x).symm '' ball 0 (Real.exp (-2 * Real.pi * ℓ₀))}

lemma isClosed_coreSet {𝔅 : BuildingDisks B} {T : Set (NodedSurface.sigma Y).S} (hT : IsOpen T) {ℓ₀ : ℝ} (hℓ : 0 ≤ ℓ₀) : IsClosed (coreSet hB 𝔅 T ℓ₀) := by
  have e : coreSet hB 𝔅 T ℓ₀ = Tᶜ ∩ ⋂ x ∈ (endSystem δ hB).pts, ((𝔅.chart x).symm '' ball 0 (Real.exp (-2 * Real.pi * ℓ₀)))ᶜ := by ext y; simp [coreSet]
  rw [e]
  refine hT.isClosed_compl.inter (isClosed_biInter fun x hx => IsOpen.isClosed_compl ?_)
  have h1 := (𝔅.isHolChart ((mem_pts_iff hB).1 hx)).2
  refine (𝔅.chart x).isOpen_image_symm_of_subset_target isOpen_ball ((ball_subset_closedBall.trans (closedBall_subset_closedBall ?_)).trans h1)
  rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos]

/-- A point at the depth `> ℓ₀` is not in the core. -/
lemma polar_notMem_coreSet {𝔅 : BuildingDisks B} {T : Set (NodedSurface.sigma Y).S} {ℓ₀ : ℝ} {x : (NodedSurface.sigma Y).S} (hx : x ∈ (endSystem δ hB).pts) {p : ℝ × ℝ} (hp : ℓ₀ < p.1) :
    (NodedSurface.sigma Y).polar (𝔅.chart x) p ∉ coreSet hB 𝔅 T ℓ₀ := fun h =>
  h.2 x hx ⟨expPolar p, by rw [mem_ball_zero_iff, norm_expPolar', Real.exp_lt_exp]; nlinarith [Real.pi_pos], rfl⟩

variable {𝔅 : BuildingDisks B} {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB)
include hx

/-- **Two points which are identified by the gluing** lie on a neck. -/
theorem exists_polar_of_rel {y y' : (NodedSurface.sigma Y).S} (h : MultiDisks.Rel 𝔅.𝒟 (gluePar x) y y') : ∃ (j : IfacePair B ⊕ FloorNode B) (b : Bool) (p : ℝ × ℝ), pairGl x j ≠ 0 ∧ 0 < p.1 ∧
    p.1 < glLength (pairGl x j) ∧ y = (NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p ∧
      y' = (NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, !b))) (glLength (pairGl x j) - p.1, glTwist (pairGl x j) - p.2) := by
  obtain ⟨c, y₀, p', q', rfl, rfl, h0, h1, h2, h3⟩ := h
  obtain ⟨j, b, e1, e2⟩ := exists_pair (hB := hB) (mem_nodes_sigma.2 ⟨c, y₀, rfl, rfl⟩ : s((⟨c, y₀.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y₀).1⟩) ∈ _)
  have ha : (gluePar x c).at' y₀ = gluingConst (pairGl x j) := by rw [gluePar_at hx, ← e1, ← e2, glPar_pair]
  have hj : pairGl x j ≠ 0 := fun h4 => h0 (by rw [ha, h4, gluingConst_zero])
  rw [ha, gluingConst_eq hj] at h3
  have hz : (𝔅.𝒟 c).chart y₀ p' ≠ 0 := fun h4 => by
    rw [h4, zero_mul] at h3
    exact GWMemoir.expPolar_ne_zero _ h3.symm
  obtain ⟨p, hp, -⟩ := exists_expPolar_eq hz
  have hw : (𝔅.𝒟 c).chart (partner y₀) q' = expPolar (glLength (pairGl x j) - p.1, glTwist (pairGl x j) - p.2) := by
    refine mul_left_cancel₀ hz ?_
    rw [h3, ← hp, ← GWMemoir.General.expPolar_add]
    congr 1
    exact Prod.ext (by simp) (by simp)
  have k1 := h1.2
  have k2 := h2.2
  rw [← hp, norm_expPolar', Real.exp_lt_one_iff] at k1
  rw [hw, norm_expPolar', Real.exp_lt_one_iff] at k2
  refine ⟨j, b, p, hj, by nlinarith [Real.pi_pos], by simp only at k2; nlinarith [Real.pi_pos], ?_, ?_⟩
  · rw [e1, polar_chart 𝔅 y₀ p hB, hp]
    exact congrArg (Sigma.mk c) (((𝔅.𝒟 c).chart y₀).left_inv h1.1).symm
  · rw [e2, polar_chart 𝔅 (partner y₀) _ hB, ← hw]
    exact congrArg (Sigma.mk c) (((𝔅.𝒟 c).chart (partner y₀)).left_inv h2.1).symm

variable {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))

omit hx in
include hB in
/-- The depth of a point in a disc. -/
lemma polar_inj_pair {j j' : IfacePair B ⊕ FloorNode B} {b b' : Bool} {p p' : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : 0 ≤ p'.1)
    (e : (NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p = (NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j', b'))) p') : (j, b) = (j', b') ∧ p.1 = p'.1 := by
  by_cases h : (j, b) = (j', b')
  · refine ⟨h, ?_⟩
    rw [h] at e
    have ht := (𝔅.isHolChart (pairPt_mem (j', b'))).2
    have h1 := congrArg norm ((𝔅.chart (pairPt (j', b'))).symm.injOn (ht (expPolar_mem_ball hp)) (ht (expPolar_mem_ball hp')) e)
    rw [norm_expPolar', norm_expPolar', Real.exp_eq_exp] at h1
    exact mul_left_cancel₀ (by nlinarith [Real.pi_pos] : -(2 * Real.pi) ≠ 0) (by linarith)
  · exact absurd (e ▸ polar_mem_disc _ hp') (Set.disjoint_left.1 (disc_disjoint 𝔅 hB h) (polar_mem_disc _ hp))

omit hx in
/-- The core lies in the domain of the gluing, if the necks are longer than `ℓ₀`. -/
lemma coreSet_subset_dom (hx : x ∈ glueDom hB) {T : Set (NodedSurface.sigma Y).S} {ℓ₀ : ℝ} (hℓ : 0 ≤ ℓ₀) (hR : ∀ j, pairGl x j ≠ 0 → ℓ₀ < glLength (pairGl x j)) : coreSet hB 𝔅 T ℓ₀ ⊆ MultiDisks.dom 𝔅.𝒟 (gluePar x) := by
  rintro ⟨c, q⟩ hq y₀ h0 hq'
  obtain ⟨j, b, e1, e2⟩ := exists_pair (hB := hB) (mem_nodes_sigma.2 ⟨c, y₀, rfl, rfl⟩ : s((⟨c, y₀.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y₀).1⟩) ∈ _)
  have ha : (gluePar x c).at' y₀ = gluingConst (pairGl x j) := by rw [gluePar_at hx, ← e1, ← e2, glPar_pair]
  have hj : pairGl x j ≠ 0 := fun h4 => h0 (by rw [ha, h4, gluingConst_zero])
  have h1 := hq'.2
  rw [ha, gluingConst_eq hj, norm_expPolar'] at h1
  refine hq.2 (pairPt (j, b)) ((mem_pts_iff hB).2 (pairPt_mem _)) ⟨(𝔅.𝒟 c).chart y₀ q, mem_ball_zero_iff.2 (h1.trans_lt ?_), ?_⟩
  · rw [Real.exp_lt_exp]; have := hR j hj; simp only; nlinarith [Real.pi_pos]
  · have hf : (⟨c, y₀.1⟩ : (NodedSurface.sigma Y).S) ∉ B.neg ∪ B.pos := fun h =>
      Set.disjoint_left.1 hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 y₀.2)
    rw [e1, chart_nodal' y₀ hf, sigmaChart_symm, ((𝔅.𝒟 c).chart y₀).left_inv hq'.1]

/-- **The points off the image of the core.**  Let `y` be a point of `T`, or a point at a depth `> ℓ₀`, whose depth on every glued neck of length `R` is `< R - ℓ₀`.  Then its image is not the image of a point of the core. -/
theorem proj_notMem_core {T : Set (NodedSurface.sigma Y).S} {ℓ₀ : ℝ} (hℓ : 0 ≤ ℓ₀) (hR : ∀ j, pairGl x j ≠ 0 → ℓ₀ < glLength (pairGl x j)) {y : (NodedSurface.sigma Y).S} (hy : y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x))
    (h1 : y ∉ coreSet hB 𝔅 T ℓ₀) (h2 : ∀ j b (p : ℝ × ℝ), pairGl x j ≠ 0 → 0 ≤ p.1 → y = (NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p → p.1 < glLength (pairGl x j) - ℓ₀) :
    MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y ∉ MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' coreSet hB 𝔅 T ℓ₀ := by
  rintro ⟨y', hy', e⟩
  have hd : y' ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) := coreSet_subset_dom hx hℓ hR hy'
  rcases (MultiDisks.proj_eq_iff hk hd hy).1 e with rfl | h3
  · exact h1 hy'
  obtain ⟨j, b, p, hj, hp, hp', e1, e2⟩ := exists_polar_of_rel hx h3.symm
  have h4 := h2 j b p hj hp.le e1
  rw [e2] at hy'
  exact polar_notMem_coreSet (hB := hB) ((mem_pts_iff hB).2 (pairPt_mem _)) (by simp only; linarith) hy'

/-- **The images of the points which are no punctures or nodal points of `S`** are no punctures and no nodal points of the glued surface. -/
theorem proj_notMem_special {a' : (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S → ℝ} {u' : (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S → Q} {y : (NodedSurface.sigma Y).S} (hy : y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x))
    (h : y ∉ (endSystem δ hB).pts) : MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y ∉ ((withAngles δ B 𝔅 hB x.2.2).glue 𝔅.𝒟 (gluePar x) x.1 hk a' u').punct ∧
      MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y ∉ (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).nodalPts := by
  rw [mem_pts_iff hB] at h
  refine ⟨fun h1 => h (.inl ?_), fun h1 => ?_⟩
  · exact ((isShape_withAngles 𝔅 x.2.2).proj_mem_glue_punct hk (admissible_withAngles hx) (𝔅.free_subset_core _) hy).1 h1
  · obtain ⟨z, hz, h0, e⟩ := (MultiDisks.mem_nodalPts_glued hk).1 h1
    rw [← MultiDisks.eq_of_proj_eq hk (MultiDisks.mem_core_of_at hz h0) hy e] at h
    exact h (.inr hz)

end SFT
