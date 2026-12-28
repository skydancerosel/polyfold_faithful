import SFT.Orientation.CurveRelation
import SFT.Orientation.FloorTransit

/-!
# The element of the curves of a floor which describes a given variation is unique

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

`IsRelatedOnPart` relates an element of a floor to the elements over its curves, up to a vector field and a shift.

* **`IsRelatedOnPart.eq`**: at most one element over the curves which satisfies the constraints and the levels is related to a given element of the floor.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} [Fintype W.Γ]

variable (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) {𝒰 : W.Partition Bool} {i : Bool} [∀ i, Fintype (𝒰.sys i).Γ] {D₀ : PunctChoice W J a u} {D' : PunctChoice (𝒰.sys i) J (fun y => a (𝒰.val i y)) fun y => u (𝒰.val i y)} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  {K : Type} [Fintype K] [DecidableEq K] {Z₀ : Set X.S} {Z : Set X.S} {Z' : Set (𝒰.surf i).S} {V₁ V' : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {𝒱₁ : DomainVar X.j Z V₁} {𝒱' : DomainVar (𝒰.surf i).j Z' V'} {𝓁 : FloorLevels W K}
  {𝓁' : FloorLevels (𝒰.sys i) K} {P' : Type} [Fintype P'] {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)] {𝒦' : PointCon 𝓁' ι P' N'}

variable {𝒜 h hℓ m}

set_option maxHeartbeats 1000000 in
/-- **Uniqueness on the curves.** Two elements `w`, `w'` over a part without trivial cylinders, which satisfy the constraints and the levels and are related to the same element `x` of the floor, are equal. -/
theorem IsRelatedOnPart.eq (ho : HasOrbitEnds (𝒰.sys i) J (fun y => a (𝒰.val i y)) fun y => u (𝒰.val i y)) (hfl : ∀ y, 𝓁'.fl y = 𝓁.fl (𝒰.val i y)) (hcyl : 𝓁'.cyl = ∅)
    (hZ' : Z' = 𝒰.val i ⁻¹' Z₀ ∪ range 𝒦'.pt) (hol' : holFields (𝒰.surf i).j Z' = ⊥) (ht' : 𝒦'.IsTransversal Φ (fun y => a (𝒰.val i y)) fun y => u (𝒰.val i y))
    {x : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w w' : V' × Dom ((𝒰.sys i).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) hℓ}
    (e1 : 𝒦'.conV 𝒜 (𝒰.restr_map h i) D' hℓ m V' w = 0) (e2 : 𝒦'.conV 𝒜 (𝒰.restr_map h i) D' hℓ m V' w' = 0) (l1 : 𝓁'.lev m (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) (D'.fields 𝒜 (𝒰.restr_map h i)) hℓ w.2 = 0) (l2 : 𝓁'.lev m (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) (D'.fields 𝒜 (𝒰.restr_map h i)) hℓ w'.2 = 0)
    (h1 : IsRelatedOnPart 𝒜 h 𝒰 i D₀ D' hℓ m Z₀ 𝒱₁ 𝒱' 𝓁 x w) (h2 : IsRelatedOnPart 𝒜 h 𝒰 i D₀ D' hℓ m Z₀ 𝒱₁ 𝒱' 𝓁 x w') : w = w' := by
  obtain ⟨r, η, a1, a2, a3, a4⟩ := h1
  obtain ⟨r', η', b1, b2, b3, b4⟩ := h2
  have hcF : ∀ (s : K → ℝ) y, 𝓁'.cylF ι s y = 0 := fun s y => if_neg fun hy => notMem_empty y (hcyl ▸ hy)
  have r1 : IsRelated 𝒜 (𝒰.restr_map h i) D' D' hℓ m (𝒰.val i ⁻¹' Z₀) 𝒱' 𝒱' 𝓁' w w 0 :=
    ⟨0, isRelatedBy_of_values rfl fun y _ => by rw [map_zero, map_zero, Pi.zero_apply, smul_zero, sub_zero]; exact (add_zero _).symm⟩
  have a3' := IsDbar.smul a1 a3 (-1 : ℂ)
  simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, neg_zero, zero_smul, add_zero] at a3'
  have r2 : IsRelated 𝒜 (𝒰.restr_map h i) D' D' hℓ m (𝒰.val i ⁻¹' Z₀) 𝒱' 𝒱' 𝓁' w w' 0 := by
    refine ⟨r' + (-1 : ℝ) • r, fun y => η' y + (-1 : ℝ) • η y, b1.add (a1.smul _), fun y hy => ?_, ?_, fun y hy => ?_⟩
    · change η' y + (-1 : ℝ) • η y = 0
      rw [b2 y hy, a2 y hy, smul_zero, add_zero]
    · refine (congrArg (IsDbar (𝒰.surf i).j fun y => η' y + (-1 : ℝ) • η y) (funext fun y => ?_)).mp (IsDbar.add b1 (a1.smul _) b3 a3')
      have e3 : ((Complex.I / 2) • (𝒱'.A w.1 - 𝒱'.A w'.1)).val y = ((Complex.I / 2) • 𝒱'.A w.1).val y - ((Complex.I / 2) • 𝒱'.A w'.1).val y := by rw [smul_sub]; rfl
      rw [e3, smul_sub, neg_one_smul, neg_one_smul]
      abel
    · rw [hcF, smul_zero, sub_zero, tanField_part 𝒰 i h 𝒜 _ hy, map_add, map_smul, b4 y hy, a4 y hy]
      change _ = _ + (_ + ((r' + (-1 : ℝ) • r) (𝓁'.fl y), (0 : ι → ℝ)))
      rw [hfl, Pi.add_apply, Pi.smul_apply, show ((r' (𝓁.fl (𝒰.val i y)) + (-1 : ℝ) • r (𝓁.fl (𝒰.val i y)), (0 : ι → ℝ)) : ℝ × (ι → ℝ)) = (r' (𝓁.fl (𝒰.val i y)), 0) + (-1 : ℝ) • (r (𝓁.fl (𝒰.val i y)), 0) from Prod.ext rfl (by simp)]
      rw [neg_one_smul, neg_one_smul]
      abel
  exact IsRelated.eq ho (hcyl ▸ 𝒱'.splitsOff_empty) hZ' hol' ht' e1 e2 l1 l2 r1 r2

end SFT
