import SFT.Orientation.FreePoints
import SFT.Orientation.FloorSurfForm

/-!
# The orientation with free constraints, with the constants at the ends next to the variations

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

At a glued building the constraints at the points on trivial cylinders are added, and `floorOrFree` is the orientation of the operator on the space of the variations, the constants and the sections which satisfy all constraints. For the comparison with the two floors the constants at the ends with `¬ p` stand next to the variations.

* `cutSort`: the same space `{e = 0}` in the new order of the variables.
* **`floorOrFree_sort`**: the orientation in this form, without a sign. **`exists_glue_sort`**: the same after an isomorphism `Θ` of the spaces.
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

/-- If two operators have the same values, an isomorphism `Θ` from the first one can be used for the second one, with the corresponding orientations. -/
theorem Orientation.exists_glue_of_conjOr {X Y F F' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
    {R R' : Polyfold.FredholmOp X F} {S : Polyfold.FredholmOp Y F'} (hr : ∀ x, R'.1 (ContinuousLinearEquiv.refl ℝ X x) = ContinuousLinearEquiv.refl ℝ F (R.1 x)) {o : Orientation.Or R} {o' : Orientation.Or R'}
    (e : Orientation.conjOr (ContinuousLinearEquiv.refl ℝ X) (ContinuousLinearEquiv.refl ℝ F) hr o = o') {Θ : X ≃L[ℝ] Y} {G : F ≃L[ℝ] F'} (hΘ : Orientation.Near Θ G R S) :
    ∃ hΘ' : Orientation.Near Θ G R' S, Orientation.glue hΘ' o' = Orientation.glue hΘ o := by
  obtain rfl : R' = R := Subtype.ext (ContinuousLinearMap.ext hr)
  exact ⟨hΘ, by rw [← e, Orientation.conjOr_refl hr o]⟩

open EndSystem EndSystem.EndBundle Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (ho : HasOrbitEnds W J a u) (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
variable {Z Z' : Set X.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
  (𝒱' : DomainVar X.j Z' V')
  {I : Type} [Fintype I] [DecidableEq I] {𝓁 : FloorLevels W I} {P P' : Type} [Fintype P] [Fintype P'] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)]
  {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)] [∀ p, CompleteSpace (N' p)] (𝒦 : PointCon 𝓁 ι P N) (𝒦' : FreeCon W ι P' N')
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  (p : W.Γ → Prop) [DecidablePred p]

/-- The constraints at all points, in the variables `((v, c_free), (y, c_interface))`. -/
def sortCon : ((V' × ({x // ¬p x} → ℝ × ℝ)) × (((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × ({x // p x} → ℝ × ℝ))) →L[ℝ] ((∀ p, N' p) × (∀ p, N p)) :=
  conFree (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦' ∘L ((endSort 𝒜 h hℓ m p V').symm : _ →L[ℝ] _)

theorem sortCon_sort (w : V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) : sortCon 𝒜 h D₀ hℓ m 𝒦 𝒦' p (endSort 𝒜 h hℓ m p V' w) = conFree (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦' w := comp_symm_apply_self _ _ w

/-- **The space `{e = 0}` in the new order of the variables.** -/
def cutSort (c : ConstraintCut (conFree (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦') X₂) : ConstraintCut (sortCon (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦' p) X₂ := c.regroup (endSort 𝒜 h hℓ m p V') (sortCon_sort 𝒜 h D₀ hℓ m 𝒦 𝒦' p)

theorem incl_cutSort (c : ConstraintCut (conFree (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦') X₂) (x : X₂) : (cutSort 𝒜 h D₀ hℓ m 𝒦 𝒦' p c).incl x = endSort 𝒜 h hℓ m p V' (c.incl x) := rfl

/-- **The orientation with the free constraints in the new order of the variables.** -/
theorem floorOrFree_sort (hW : W.pts ⊆ Z') (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ a u) (c : ConstraintCut (conFree (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦') X₂) (o : Or (floorSec 𝒜 h ho hℓ m)) :
    ∃ hr : ∀ x, ((cutSort 𝒜 h D₀ hℓ m 𝒦 𝒦' p c).op (endVar 𝒜 h ho D₀ hℓ m p 𝒱' hW) (floorExt 𝒜 h ho D₀ hℓ m p)).1 (ContinuousLinearEquiv.refl ℝ X₂ x) = ContinuousLinearEquiv.refl ℝ _ ((c.op (varCol 𝒜 h ho D₀ hℓ m 𝒱' hW) (floorMapOp 𝒜 h ho D₀ hℓ m)).1 x),
      conjOr (ContinuousLinearEquiv.refl ℝ X₂) (ContinuousLinearEquiv.refl ℝ _) hr (floorOrFree 𝒜 h ho D₀ hℓ m 𝒱' 𝒦 𝒦' hW ht ht' c (floorConstOr 𝒜 h ho D₀ hℓ m o)) =
        constrOr (cutSort 𝒜 h D₀ hℓ m 𝒦 𝒦' p c) (endVar 𝒜 h ho D₀ hℓ m p 𝒱' hW) (sumK (vcx 𝒱'.rot_rot) (vcx (partRot_sq ho D₀ fun x => ¬p x))) (sumK (𝒦'.conOr ht') (𝒦.conOr ht)) (extOr (isExt_floorExt 𝒜 h ho D₀ hℓ m p) o (vcx (partRot_sq ho D₀ p))) := by
  have hK : Even (finrank ℝ ({x // p x} → ℝ × ℝ)) := by
    rw [finrank_pi_fintype, Finset.sum_const, finrank_prod, finrank_self]
    exact Even.mul_left (by decide) _
  have hκ : conjOr (endSplit p) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv (endSplit p)) (vcx (constRot_sq ho D₀)) = sumK (vcx (partRot_sq ho D₀ fun x => ¬p x)) (vcx (partRot_sq ho D₀ p)) := by
    rw [sumK_vcx]; exact conjOr_vcx _ _ _ (fun _ => rfl) _
  have hb : ∀ w, plusOp (endVar 𝒜 h ho D₀ hℓ m p 𝒱' hW) (floorExt 𝒜 h ho D₀ hℓ m p) (endSort 𝒜 h hℓ m p V' w) = plusOp (varCol 𝒜 h ho D₀ hℓ m 𝒱' hW) (floorMapOp 𝒜 h ho D₀ hℓ m) w :=
    fun w => sortConst_plusOp (endSplit p) (constCol 𝒜 h ho D₀ hℓ m) (floorMapOp_eq 𝒜 h ho D₀ hℓ m) (floorExt_apply 𝒜 h ho D₀ hℓ m p) w
  have h1 : glue (near_regroup hb) (sumRay (vcx 𝒱'.rot_rot) (floorConstOr 𝒜 h ho D₀ hℓ m o)) = sumRay (sumK (vcx 𝒱'.rot_rot) (vcx (partRot_sq ho D₀ fun x => ¬p x))) (extOr (isExt_floorExt 𝒜 h ho D₀ hℓ m p) o (vcx (partRot_sq ho D₀ p))) := by
    rw [← glue_sortConst (V := V') (endSplit p) (constCol 𝒜 h ho D₀ hℓ m) hK (floorMapOp_eq 𝒜 h ho D₀ hℓ m) (floorExt_apply 𝒜 h ho D₀ hℓ m p) (isExt_floorExt 𝒜 h ho D₀ hℓ m p) (vcx 𝒱'.rot_rot) hκ o]
    exact Orientation.glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _
  exact ⟨c.regroup_op _ (sortCon_sort 𝒜 h D₀ hℓ m 𝒦 𝒦' p) hb, constrOr_regroup c _ (sortCon_sort 𝒜 h D₀ hℓ m 𝒦 𝒦' p) hb _ h1⟩

/-- **The same after an isomorphism `Θ`** which takes the operator with all constraints to another operator, up to a compact operator. -/
theorem exists_glue_sort (hW : W.pts ⊆ Z') (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ a u) (c : ConstraintCut (conFree (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦') X₂) (o : Or (floorSec 𝒜 h ho hℓ m))
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] {S : FredholmOp X₁ ((mapBundle 𝒜 h).sp ℓ hℓ m)} {Θ : X₂ ≃L[ℝ] X₁}
    (hΘ : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ _) (c.op (varCol 𝒜 h ho D₀ hℓ m 𝒱' hW) (floorMapOp 𝒜 h ho D₀ hℓ m)) S) :
    ∃ hΘ' : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ _) ((cutSort 𝒜 h D₀ hℓ m 𝒦 𝒦' p c).op (endVar 𝒜 h ho D₀ hℓ m p 𝒱' hW) (floorExt 𝒜 h ho D₀ hℓ m p)) S,
      glue hΘ' (constrOr (cutSort 𝒜 h D₀ hℓ m 𝒦 𝒦' p c) (endVar 𝒜 h ho D₀ hℓ m p 𝒱' hW) (sumK (vcx 𝒱'.rot_rot) (vcx (partRot_sq ho D₀ fun x => ¬p x))) (sumK (𝒦'.conOr ht') (𝒦.conOr ht)) (extOr (isExt_floorExt 𝒜 h ho D₀ hℓ m p) o (vcx (partRot_sq ho D₀ p)))) =
        glue hΘ (floorOrFree 𝒜 h ho D₀ hℓ m 𝒱' 𝒦 𝒦' hW ht ht' c (floorConstOr 𝒜 h ho D₀ hℓ m o)) := by
  obtain ⟨hr, e⟩ := floorOrFree_sort 𝒜 h ho D₀ hℓ m 𝒱' 𝒦 𝒦' p hW ht ht' c o
  exact Orientation.exists_glue_of_conjOr hr e hΘ

end SFT

