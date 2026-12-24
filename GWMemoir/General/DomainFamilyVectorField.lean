import GWMemoir.General.DomainFamilySolution
import GWMemoir.General.DomainFamilyHolomorphic

/-!
# Vector fields of class `C^{1,1/2}`

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1: tools for Theorems 2.13 and 2.19.  The elements of the Banach space of tuples
`(V_i, DV_i)`, defined as the closure of the smooth fields, are vector fields on the surface: the
components in different discs are readings of one field, which is continuously differentiable, vanishes on
the special points, and has the second components as derivatives.

## Main results

* `DiscAtlas.toVec`: the vector field of an element of the space, and **`DiscAtlas.readV_toVec`**.
* `DiscAtlas.toVec_eq_zero`: it vanishes on `Z`.
* **`DiscAtlas.hasFDerivAt_toVec`**: it is differentiable, with derivative the second component.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface

variable {m : ℕ} {X : NodalSurface m} {k : AlmostComplexStructure E2 X.S} {Z : Set X.S}

namespace DiscAtlas

variable (𝒜 : DiscAtlas k Z)

/-- A disc which contains the point `x`. -/
def idx (x : X.S) : 𝒜.ι := (𝒜.cover x).choose

lemma idx_mem (x : X.S) : x ∈ (𝒜.ψ (𝒜.idx x)).source := (𝒜.cover x).choose_spec.1

lemma idx_lt (x : X.S) : ‖𝒜.ψ (𝒜.idx x) x‖ < 1 := (𝒜.cover x).choose_spec.2

/-- The component `V_i` at a point. -/
def evalV (i : 𝒜.ι) (z : ℂ) : 𝒜.FieldSpace →L[ℝ] ℂ :=
  (HolderSpace.eval z).comp ((ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : 𝒜.ι => HolderSpace ℂ × HolderSpace (ℂ →L[ℝ] ℂ))
      i).comp 𝒜.FieldSpace.subtypeL))

/-- The component `DV_i` at a point. -/
def evalD (i : 𝒜.ι) (z : ℂ) : 𝒜.FieldSpace →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  (HolderSpace.eval z).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : 𝒜.ι => HolderSpace ℂ × HolderSpace (ℂ →L[ℝ] ℂ))
      i).comp 𝒜.FieldSpace.subtypeL))

lemma evalV_apply (i : 𝒜.ι) (z : ℂ) (u : 𝒜.FieldSpace) : 𝒜.evalV i z u = (u.1 i).1.fn z := rfl

lemma evalD_apply (i : 𝒜.ι) (z : ℂ) (u : 𝒜.FieldSpace) : 𝒜.evalD i z u = (u.1 i).2.fn z := rfl

/-- The value at a point of the surface. -/
def vecAt (x : X.S) : 𝒜.FieldSpace →L[ℝ] E2 :=
  (dci (𝒜.ψ (𝒜.idx x)) x).comp (𝒜.evalV (𝒜.idx x) (𝒜.ψ (𝒜.idx x) x))

/-- **The vector field of an element of the space.** -/
def toVec (u : 𝒜.FieldSpace) (x : X.S) : E2 := 𝒜.vecAt x u

lemma toVec_toField (V : gammaSub Z) : 𝒜.toVec (𝒜.toField V) = V.1 := funext fun x => by
  have hx := 𝒜.idx_mem x
  have h1 : 𝒜.evalV (𝒜.idx x) (𝒜.ψ (𝒜.idx x) x) (𝒜.toField V) =
      readV (𝒜.ψ (𝒜.idx x)) V.1 (𝒜.ψ (𝒜.idx x) x) :=
    𝒜.jet_fst V _ (mem_closedBall_zero_iff.2 (𝒜.idx_lt x).le)
  change dci (𝒜.ψ (𝒜.idx x)) x (𝒜.evalV (𝒜.idx x) (𝒜.ψ (𝒜.idx x) x) (𝒜.toField V)) = _
  rw [h1, readV_apply hx]
  exact (𝒜.smooth _).dci_dc hx _

/-- **The components are the readings of the field.** -/
theorem readV_toVec (u : 𝒜.FieldSpace) (i : 𝒜.ι) {z : ℂ} (hz : z ∈ Disc) :
    readV (𝒜.ψ i) (𝒜.toVec u) z = (u.1 i).1.fn z := by
  refine 𝒜.denseRange_toField.induction_on
    (p := fun u => readV (𝒜.ψ i) (𝒜.toVec u) z = (u.1 i).1.fn z) u ?_ fun V => ?_
  · exact isClosed_eq (((dc (𝒜.ψ i) ((𝒜.ψ i).symm z)).comp (𝒜.vecAt ((𝒜.ψ i).symm z))).continuous)
      (𝒜.evalV i z).continuous
  · rw [𝒜.toVec_toField V]
    exact (𝒜.jet_fst V i hz).symm

/-- **The field vanishes on the special points.** -/
theorem toVec_eq_zero (u : 𝒜.FieldSpace) {x : X.S} (hx : x ∈ Z) : 𝒜.toVec u x = 0 := by
  refine 𝒜.denseRange_toField.induction_on (p := fun u => 𝒜.toVec u x = 0) u ?_ fun V => ?_
  · exact isClosed_eq (𝒜.vecAt x).continuous continuous_const
  · rw [𝒜.toVec_toField V]
    exact V.2.2 x hx

/-- **The Taylor estimate.** -/
lemma norm_taylor_le (u : 𝒜.FieldSpace) (i : 𝒜.ι) {z w : ℂ} (hz : z ∈ Disc) (hw : w ∈ Disc) :
    ‖(u.1 i).1.fn w - (u.1 i).1.fn z - (u.1 i).2.fn z (w - z)‖ ≤ ‖u‖ * √‖w - z‖ * ‖w - z‖ := by
  refine 𝒜.denseRange_toField.induction_on (p := fun u : 𝒜.FieldSpace =>
    ‖(u.1 i).1.fn w - (u.1 i).1.fn z - (u.1 i).2.fn z (w - z)‖ ≤ ‖u‖ * √‖w - z‖ * ‖w - z‖) u ?_
    fun V => ?_
  · refine isClosed_le ?_ (by fun_prop)
    exact (((𝒜.evalV i w).continuous.sub (𝒜.evalV i z).continuous).sub
      ((𝒜.evalD i z).continuous.clm_apply continuous_const)).norm
  · have hseg : segment ℝ z w ⊆ Disc := (convex_closedBall (0 : ℂ) 1).segment_subset hz hw
    have h1 : ∀ y ∈ segment ℝ z w, HasFDerivWithinAt (readV (𝒜.ψ i) V.1)
        (((𝒜.toField V).1 i).2.fn y) (segment ℝ z w) y := fun y hy => by
      have h2 := (𝒜.readV_differentiableAt V.2.1 i (hseg hy)).hasFDerivAt.hasFDerivWithinAt
        (s := segment ℝ z w)
      rwa [← 𝒜.jet_snd V i (hseg hy)] at h2
    have h2 : ∀ y ∈ segment ℝ z w, ‖((𝒜.toField V).1 i).2.fn y - ((𝒜.toField V).1 i).2.fn z‖ ≤
        ‖𝒜.toField V‖ * √‖w - z‖ := fun y hy => by
      have h3 := ((𝒜.toField V).1 i).2.holOn.2 y (hseg hy) z hz
      have h4 : ‖((𝒜.toField V).1 i).2‖ ≤ ‖𝒜.toField V‖ :=
        (norm_snd_le _).trans (norm_le_pi_norm (𝒜.toField V).1 i)
      refine h3.trans (mul_le_mul h4 (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (norm_nonneg _))
      exact norm_sub_le_of_mem_segment hy
    have h3 := (convex_segment z w).norm_image_sub_le_of_norm_hasFDerivWithin_le' h1 h2
      (left_mem_segment ℝ z w) (right_mem_segment ℝ z w)
    have e1 : ((𝒜.toField V).1 i).1.fn w = readV (𝒜.ψ i) V.1 w := 𝒜.jet_fst V i hw
    have e2 : ((𝒜.toField V).1 i).1.fn z = readV (𝒜.ψ i) V.1 z := 𝒜.jet_fst V i hz
    rw [e1, e2]
    exact h3

/-- **The field is differentiable** in the open discs, and the derivative is the second component. -/
theorem hasFDerivAt_toVec (u : 𝒜.FieldSpace) (i : 𝒜.ι) {z : ℂ} (hz : ‖z‖ < 1) :
    HasFDerivAt (readV (𝒜.ψ i) (𝒜.toVec u)) ((u.1 i).2.fn z) z := by
  have hz' : z ∈ Disc := mem_closedBall_zero_iff.2 hz.le
  have hn : ∀ᶠ w in 𝓝 z, w ∈ Disc := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw using
      ball_subset_closedBall hw
  have h1 : HasFDerivAt (u.1 i).1.fn ((u.1 i).2.fn z) z := by
    refine hasFDerivAt_iff_isLittleO.2 (Asymptotics.isLittleO_iff.2 fun c hc => ?_)
    have h2 : Tendsto (fun w : ℂ => ‖u‖ * √‖w - z‖) (𝓝 z) (𝓝 0) := by
      have : Continuous fun w : ℂ => ‖u‖ * √‖w - z‖ := by fun_prop
      have h := this.tendsto z
      simpa using h
    filter_upwards [hn, h2.eventually (gt_mem_nhds hc)] with w hw hwc
    exact (𝒜.norm_taylor_le u i hz' hw).trans
      (mul_le_mul_of_nonneg_right hwc.le (norm_nonneg _))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hn] with w hw using 𝒜.readV_toVec u i hw

end DiscAtlas

end GWMemoir.General
