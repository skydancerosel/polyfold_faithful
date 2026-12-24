import GWMemoir.General.GluedLinearTransfer
import GWMemoir.General.GluedLinearPatching
import GWMemoir.General.GluedLocalClasses

/-!
# Cut-off functions on the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3: functions `θ(s)` of the first
polar coordinate at the nodal points of an arbitrary nodal surface, extended by `0` to the surface, as
multiplication operators on the sections and on the forms.

* `HolAtlas.neckPatch`: the patch at a nodal point; `HolAtlas.pt_mem_dom`.
* `NeckTheta θ`: smooth functions with `θ = 0` for `s ≤ 2` and `θ = 1` for `s ≥ 6`;
  `HolAtlas.neckFn θ x`: the function on `S`; `HolAtlas.neckFn_pt`, `HolAtlas.contMDiff_neckFn`.
* `HolAtlas.neckSum`: the sum over the nodal points; **`IsCentre.exists_cutSections`**,
  **`IsCentre.exists_cutForms`**: the multiplication operators.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas P1soHolChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-- **Cut-off functions of the variable `s`**, `0` for `s ≤ 2` and `1` for `s ≥ 6`. -/
structure NeckTheta (θ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ θ
  zero : ∀ s ≤ 2, θ s = 0
  one : ∀ s, 6 ≤ s → θ s = 1

/-- The function `θ(s)` on `ℂ`, `s = -log|z|/2π`. -/
def thetaC (θ : ℝ → ℝ) (z : ℂ) : ℝ := θ (-Real.log ‖z‖ / (2 * π))

lemma thetaC_expPolar (θ : ℝ → ℝ) (p : ℝ × ℝ) : thetaC θ (expPolar p) = θ p.1 := by
  rw [thetaC, norm_expPolar, Real.log_exp]
  congr 1
  field_simp

/-- `θ` on `ℂ`, with the value `1` at `0`. -/
def thetaZ (θ : ℝ → ℝ) (z : ℂ) : ℝ := if z = 0 then 1 else thetaC θ z

lemma thetaZ_expPolar (θ : ℝ → ℝ) (p : ℝ × ℝ) : thetaZ θ (expPolar p) = θ p.1 := by
  rw [thetaZ, if_neg (expPolar_ne_zero p), thetaC_expPolar]

namespace NeckTheta

variable {θ : ℝ → ℝ} (hθ : NeckTheta θ)

include hθ in
lemma thetaZ_near : ∀ᶠ z in 𝓝 (0 : ℂ), thetaZ θ z = 1 := by
  have h1 : Metric.ball (0 : ℂ) (Real.exp (-2 * π * 6)) ∈ 𝓝 0 := Metric.ball_mem_nhds _ (Real.exp_pos _)
  filter_upwards [h1] with z hz
  rw [mem_ball_zero_iff] at hz
  by_cases h0 : z = 0
  · rw [thetaZ, if_pos h0]
  · rw [thetaZ, if_neg h0, thetaC]
    refine hθ.one _ ?_
    have h2 := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 h0)).2 hz
    rw [le_div_iff₀ (by positivity)]
    linarith

include hθ in
lemma contDiff_thetaZ : ContDiff ℝ ∞ (thetaZ θ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h0 : z = 0
  · rw [h0]
    exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq hθ.thetaZ_near
  · have h1 : thetaZ θ =ᶠ[𝓝 z] thetaC θ := by
      filter_upwards [isOpen_ne.mem_nhds h0] with w hw
      rw [thetaZ, if_neg hw]
    refine ContDiffAt.congr_of_eventuallyEq ?_ h1
    have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => -Real.log ‖z‖ / (2 * π)) z :=
      (((contDiffAt_norm ℝ h0).log (norm_ne_zero_iff.2 h0)).neg).div_const _
    exact hθ.smooth.contDiffAt.comp z h2

include hθ in
lemma thetaZ_zero {z : ℂ} (hz : Real.exp (-2 * π * 2) ≤ ‖z‖) : thetaZ θ z = 0 := by
  have h0 : 0 < ‖z‖ := (Real.exp_pos _).trans_le hz
  rw [thetaZ, if_neg (norm_pos_iff.1 h0), thetaC]
  refine hθ.zero _ ?_
  have h2 := (Real.le_log_iff_exp_le h0).2 hz
  rw [div_le_iff₀ (by positivity)]
  linarith

end NeckTheta

namespace HolAtlas

variable (A : HolAtlas (E := E) X u)

/-- **The patch at a nodal point.** -/
def neckPatch (hA : A.IsSeparated) (x : nodalPts X) : Patch E u where
  κ := A.neck x
  hol := A.neck_hol x
  ψ := A.neckQ x
  mem := A.neckQ_mem x
  image := A.neck_image x
  node y hy := ⟨fun h => by
    rw [(A.neck x).injOn hy (A.neck_mem x) (h.trans (A.neck_zero x).symm)]; exact x.2,
    fun h => by rw [show y = x.1 from congrArg Subtype.val (hA x ⟨y, h⟩ hy)]; exact A.neck_zero x⟩

variable {A} {hA : A.IsSeparated} {x : nodalPts X}

lemma pt_neckPatch (p : ℝ × ℝ) : (A.neckPatch hA x).pt p = A.neckPt x p := rfl

lemma mem_dom_neckPatch {p : ℝ × ℝ} (hp : 0 ≤ p.1) : p ∈ (A.neckPatch hA x).dom := A.mem_neck_target hp

variable (A) in
open Classical in
/-- **The function** `θ(s)` on the coordinate disc of `x`, `0` outside. -/
def neckFn (θ : ℝ → ℝ) (x : nodalPts X) (y : X.S) : ℝ :=
  if y ∈ (A.neck x).source ∧ ‖A.neck x y‖ < 1 then thetaZ θ (A.neck x y) else 0

variable {θ : ℝ → ℝ}

/-- The closed disc `{s ≥ 2}`. -/
def farDisc (A : HolAtlas (E := E) X u) (x : nodalPts X) : Set X.S :=
  (A.neck x).symm '' Metric.closedBall 0 (Real.exp (-2 * π * 2))

lemma exp_lt_one' : Real.exp (-2 * π * 2) < 1 := by
  rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]

lemma closedBall_sub : Metric.closedBall 0 (Real.exp (-2 * π * 2)) ⊆ (A.neck x).target :=
  (Metric.closedBall_subset_closedBall exp_lt_one'.le).trans (A.neck_target x)

lemma isCompact_farDisc : IsCompact (farDisc A x) :=
  (isCompact_closedBall _ _).image_of_continuousOn ((A.neck x).continuousOn_symm.mono closedBall_sub)

lemma farDisc_sub : farDisc A x ⊆ (A.neck x).source := by
  rintro _ ⟨z, hz, rfl⟩
  exact (A.neck x).map_target (closedBall_sub hz)

lemma mem_farDisc {y : X.S} : y ∈ farDisc A x ↔
    y ∈ (A.neck x).source ∧ ‖A.neck x y‖ ≤ Real.exp (-2 * π * 2) := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(A.neck x).map_target (closedBall_sub hz), ?_⟩
    rw [(A.neck x).right_inv (closedBall_sub hz)]; exact mem_closedBall_zero_iff.1 hz
  · exact fun h => ⟨_, mem_closedBall_zero_iff.2 h.2, (A.neck x).left_inv h.1⟩

lemma neckFn_off (hθ : NeckTheta θ) {y : X.S} (hy : y ∉ farDisc A x) : A.neckFn θ x y = 0 := by
  rw [neckFn]
  split_ifs with h
  · exact hθ.thetaZ_zero (not_le.1 fun h' => hy (mem_farDisc.2 ⟨h.1, h'⟩)).le
  · rfl

lemma tsupport_neckFn (hθ : NeckTheta θ) : tsupport (A.neckFn θ x) ⊆ farDisc A x :=
  closure_minimal (fun y hy => by by_contra h; exact hy (neckFn_off hθ h)) isCompact_farDisc.isClosed

lemma neckFn_eventually {y : X.S} (hy : y ∈ (A.neck x).source) (h : ‖A.neck x y‖ < 1) :
    A.neckFn θ x =ᶠ[𝓝 y] fun z => thetaZ θ (A.neck x z) := by
  have h1 : ∀ᶠ z in 𝓝 y, ‖A.neck x z‖ < 1 :=
    ((A.neck x).continuousAt hy).norm.eventually_lt_const h
  filter_upwards [(A.neck x).open_source.mem_nhds hy, h1] with z hz hz1
  rw [neckFn, if_pos ⟨hz, hz1⟩]

theorem contMDiff_neckFn (hθ : NeckTheta θ) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (A.neckFn θ x) := by
  refine contMDiff_of_tsupport fun y hy => ?_
  obtain ⟨h1, h2⟩ := mem_farDisc.1 (tsupport_neckFn hθ hy)
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (neckFn_eventually h1 (h2.trans_lt exp_lt_one'))
  exact hθ.contDiff_thetaZ.contMDiff.contMDiffAt.comp y ((A.neck_hol x).smooth y h1)

lemma neckFn_pt {p : ℝ × ℝ} (hp : 0 < p.1) : A.neckFn θ x (A.neckPt x p) = θ p.1 := by
  have h1 := A.mem_neck_target (x := x) hp.le
  have h2 : A.neck x (A.neckPt x p) = expPolar p := (A.neck x).right_inv h1
  have h3 : ‖A.neck x (A.neckPt x p)‖ < 1 := by
    rw [h2, norm_expPolar, Real.exp_lt_one_iff]
    have := mul_pos Real.pi_pos hp
    linarith
  have h4 : A.neckPt x p ∈ (A.neck x).source := (A.neck x).map_target h1
  rw [neckFn, if_pos ⟨h4, h3⟩, h2, thetaZ_expPolar]

lemma neckFn_node (hθ : NeckTheta θ) : ∀ᶠ y in 𝓝 x.1, A.neckFn θ x y = 1 := by
  have h0 := A.neck_zero x
  filter_upwards [neckFn_eventually (θ := θ) (A.neck_mem x) (by rw [h0]; simp),
    ((A.neck x).continuousAt (A.neck_mem x)).eventually (by rw [h0]; exact hθ.thetaZ_near)] with y h1 h2
  rw [h1, h2]

lemma farDisc_disjoint (hD : A.DisjointNecks) {x' : nodalPts X} {y : X.S} (h : y ∈ farDisc A x)
    (h' : y ∈ farDisc A x') : x = x' := by
  have h1 : ∀ {x}, y ∈ farDisc A x → y ∈ A.deep x 0 := fun {_} h => by
    obtain ⟨h1, h2⟩ := mem_farDisc.1 h
    exact mem_deep_zero.2 ⟨h1, h2.trans exp_lt_one'.le⟩
  exact hD.eq_of_mem (h1 h) (h1 h')

variable (A) in
/-- **The function** `∑_x θ(s_x)`. -/
def neckSum (θ : ℝ → ℝ) (y : X.S) : ℝ := ∑ x, A.neckFn θ x y

lemma contMDiff_neckSum (hθ : NeckTheta θ) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (A.neckSum θ) :=
  contMDiff_finsetSum fun x _ => contMDiff_neckFn hθ

lemma neckSum_eq (hθ : NeckTheta θ) (hD : A.DisjointNecks) {y : X.S} (hy : y ∈ A.deep x 0) :
    A.neckSum θ y = A.neckFn θ x y := by
  refine Finset.sum_eq_single x (fun x' _ hne => ?_) fun h => (h (Finset.mem_univ x)).elim
  refine neckFn_off hθ fun h => hne ?_
  obtain ⟨h1, h2⟩ := mem_farDisc.1 h
  exact hD.eq_of_mem (mem_deep_zero.2 ⟨h1, h2.trans exp_lt_one'.le⟩) hy

lemma neckSum_off (hθ : NeckTheta θ) {y : X.S} (hy : ∀ x, y ∉ farDisc A x) : A.neckSum θ y = 0 :=
  Finset.sum_eq_zero fun x _ => neckFn_off hθ (hy x)

end HolAtlas

/-! ## 2. Multiplication operators -/

variable {JJ : ComplexAlong (E := E) u} {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} (h : IsCentre A δ)
  {ρ : X.S → ℝ}

/-- Functions which are constant near the nodal points, with the same value at the two points of a pair. -/
theorem IsCentre.exists_cutSections (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ)
    (h1 : ∀ x ∈ nodalPts X, ∀ᶠ y in 𝓝 x, ρ y = 1) :
    ∃ T : ScOperator h.sections h.sections, ∀ v y, (h.sec (T 0 v) y : E) = ρ y • h.sec v y := by
  let Φ : h.sections 0 →ₗ[ℝ] Section E X :=
    { toFun := fun v y => ρ y • (h.sec v y : E)
      map_add' := fun v w => funext fun y => by rw [map_add]; exact smul_add _ _ _
      map_smul' := fun c v => funext fun y => by rw [map_smul]; exact smul_comm (ρ y) c _ }
  have hm : ∀ v, IsMatchingSection X (Φ v) := fun v x y hxy => by
    change ρ x • (h.sec v x : E) = ρ y • (h.sec v y : E)
    rw [(h1 x ⟨_, hxy, Sym2.mem_mk_left _ _⟩).self_of_nhds, (h1 y ⟨_, hxy, Sym2.mem_mk_right _ _⟩).self_of_nhds,
      one_smul, one_smul]
    exact h.isMatching_sec v x y hxy
  obtain ⟨T, hT⟩ := h.exists_opSections Φ (fun y => (h.continuous_sec y).const_smul _) hm
    fun n v => (h.secClass_toBase v).fun_smul (Nat.le_add_right 3 n) fun y =>
      PtClass.of_smooth (Nat.le_add_right 3 n) (h.nonneg n) (h.lt n) (Eventually.of_forall fun z => hρ z)
  exact ⟨T, fun v y => congrFun (hT v) y⟩

theorem IsCentre.exists_cutForms (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ)
    (h1 : ∀ x ∈ nodalPts X, ∀ᶠ y in 𝓝 x, ρ y = 1) :
    ∃ T : ScOperator (h.forms JJ) (h.forms JJ), ∀ v y, h.form JJ (T 0 v) y = ρ y • h.form JJ v y := by
  let Φ : h.forms JJ 0 →ₗ[ℝ] Form E X :=
    { toFun := fun v y => ρ y • h.form JJ v y
      map_add' := fun v w => funext fun y => by rw [map_add]; exact smul_add _ _ _
      map_smul' := fun c v => funext fun y => by rw [map_smul]; exact smul_comm (ρ y) c _ }
  have hr : ∀ (κ : OpenPartialHomeomorph X.S ℂ) (ψ : OpenPartialHomeomorph Q E) (ξ : Form E X),
      formRead u κ ψ (fun y => ρ y • ξ y) = fun z =>
        (ρ z • ContinuousLinearMap.id ℝ E) (formRead u κ ψ ξ z) := fun κ ψ ξ => funext fun z => by
    simp only [formRead, smul_apply, map_smul, ContinuousLinearMap.id_apply]
  have hs : ∀ y, SmoothNear (fun z => ρ z • ContinuousLinearMap.id ℝ E) y :=
    Patch.smoothNear_smul_id hρ
  have hf : ∀ v, IsForm JJ (Φ v) := fun v => by
    have hv := h.isForm_form v
    refine ⟨fun y hy => (hv.anti y hy).smul _, fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨κ, hκ, hyκ, ψ, hψ, hyψ, h1⟩ := hv.cont y hy
      refine ⟨κ, hκ, hyκ, ψ, hψ, hyψ, ?_⟩
      change ContinuousAt (formRead u κ ψ fun y => ρ y • h.form JJ v y) y
      rw [hr]; exact (hs y).continuousAt.clm_apply h1
    · change ρ y • h.form JJ v y = 0
      rw [hv.node y hy, smul_zero]
  have hcl : ∀ n v, FormClass u (2 + n) (δ n) (Φ ((h.forms JJ).toBase n v)) := fun n v => by
    have hv := h.formClass_toBase v
    refine ⟨fun y hy => ?_, fun y hy => (hv.2 y hy).congr_both (Eventually.of_forall fun _ => rfl) ?_⟩
    · obtain ⟨κ, hκ, hyκ, ψ, hψ, hyψ, h2⟩ := hv.1 y hy
      refine ⟨κ, hκ, hyκ, ψ, hψ, hyψ, ?_⟩
      change SobInvHloc _ (formRead u κ ψ fun y => ρ y • h.form JJ _ y) y
      rw [hr]; exact sobInvHloc_mul (hs y) h2
    · filter_upwards [h1 y hy] with z hz
      change _ = ρ z • h.form JJ _ z
      rw [hz, one_smul]
  obtain ⟨T, hT⟩ := h.exists_opForms Φ (fun y => (h.continuous_form y).const_smul (ρ y)) hf hcl
  exact ⟨T, fun v y => congrFun (hT v) y⟩

end GWMemoir.General
