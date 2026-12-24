import SFT.Orbit.CircleDegree
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.UnitInterval

/-!
# The variation of the angle along a path

The tool for the Maslov index and the Conley–Zehnder index, Fish–Hofer, *Lectures on Polyfolds and Symplectic
Field Theory*, Theorems 18.22 and 18.23.

## Main definitions and results

* `circleVar f = F(1) - F(0)` for a continuous path `f : [0, 1] → S¹ = ℝ/ℤ` and a real lift `F`;
  additive (`circleVar_add`, `circleVar_neg`), and **continuous in parameters** (`continuous_circleVar`).
* `HasDegree.circleVar_eq`: for a loop the variation is the degree.
* `angle z ∈ ℝ/ℤ`: the argument of `z ∈ ℂ`, divided by `2π`; `angle_mul`, `continuousAt_angle`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped unitInterval ComplexConjugate

noncomputable section

namespace SFT

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => UnitAddCircle

/-! ### The variation -/

/-- `f : [0, 1] → S¹` is continuous and its real lifts satisfy `F(1) - F(0) = r`. -/
def HasVar (f : I → S¹) (r : ℝ) : Prop :=
  ∃ F : I → ℝ, Continuous F ∧ (∀ t, (F t : S¹) = f t) ∧ F 1 - F 0 = r

variable {f g : I → S¹} {r s : ℝ}

theorem HasVar.continuous (h : HasVar f r) : Continuous f := by
  obtain ⟨F, hF, h1, -⟩ := h
  have : f = fun t => (F t : S¹) := funext fun t => (h1 t).symm
  rw [this]; exact continuous_coeCircle.comp hF

theorem exists_hasVar (hf : Continuous f) : ∃ r, HasVar f r := by
  obtain ⟨u, hu⟩ := surjective_coeCircle (f 0)
  obtain ⟨F, h1, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).exists_path_lifts (⟨f, hf⟩ : C(I, S¹)) u hu.symm
  exact ⟨F 1 - F 0, F, F.continuous, fun t => congrFun h1 t, rfl⟩

theorem HasVar.unique (h1 : HasVar f r) (h2 : HasVar f s) : r = s := by
  obtain ⟨F, hF, a1, rfl⟩ := h1
  obtain ⟨G, hG, b1, rfl⟩ := h2
  obtain ⟨n, hn⟩ := exists_int_of_coe_eq hF hG fun t => (a1 t).trans (b1 t).symm
  rw [hn, hn]; ring

open Classical in
/-- **The variation** of a continuous path in `S¹` (`0` for other maps). -/
def circleVar (f : I → S¹) : ℝ := if h : ∃ r, HasVar f r then h.choose else 0

theorem HasVar.circleVar_eq (h : HasVar f r) : circleVar f = r := by
  have h1 : ∃ r, HasVar f r := ⟨r, h⟩
  rw [circleVar, dif_pos h1]; exact h1.choose_spec.unique h

theorem hasVar_circleVar (hf : Continuous f) : HasVar f (circleVar f) := by
  obtain ⟨r, h⟩ := exists_hasVar hf
  rwa [h.circleVar_eq]

theorem HasVar.add (h1 : HasVar f r) (h2 : HasVar g s) : HasVar (fun t => f t + g t) (r + s) := by
  obtain ⟨F, hF, a1, rfl⟩ := h1
  obtain ⟨G, hG, b1, rfl⟩ := h2
  exact ⟨fun t => F t + G t, hF.add hG, fun t => by rw [AddCircle.coe_add, a1, b1], by ring⟩

theorem HasVar.neg (h1 : HasVar f r) : HasVar (fun t => -f t) (-r) := by
  obtain ⟨F, hF, a1, rfl⟩ := h1
  exact ⟨fun t => -F t, hF.neg, fun t => by rw [AddCircle.coe_neg, a1], by ring⟩

theorem circleVar_add (hf : Continuous f) (hg : Continuous g) :
    circleVar (fun t => f t + g t) = circleVar f + circleVar g :=
  ((hasVar_circleVar hf).add (hasVar_circleVar hg)).circleVar_eq

theorem circleVar_neg (hf : Continuous f) : circleVar (fun t => -f t) = -circleVar f :=
  (hasVar_circleVar hf).neg.circleVar_eq

theorem circleVar_sub (hf : Continuous f) (hg : Continuous g) :
    circleVar (fun t => f t - g t) = circleVar f - circleVar g := by
  simp_rw [sub_eq_add_neg]
  have h1 : Continuous fun t => -g t := hg.neg
  rw [circleVar_add hf h1, circleVar_neg hg]

theorem circleVar_const (c : S¹) : circleVar (fun _ => c) = 0 := by
  obtain ⟨u, rfl⟩ := surjective_coeCircle c
  exact HasVar.circleVar_eq ⟨fun _ => u, continuous_const, fun _ => rfl, sub_self _⟩

/-- The variation of `t ↦ F(t)`. -/
theorem circleVar_coe {F : I → ℝ} (hF : Continuous F) : circleVar (fun t => (F t : S¹)) = F 1 - F 0 :=
  HasVar.circleVar_eq ⟨F, hF, fun _ => rfl, rfl⟩

/-- The variation is a lift of the difference of the end points. -/
theorem coe_circleVar (hf : Continuous f) : (circleVar f : S¹) = f 1 - f 0 := by
  obtain ⟨F, -, h1, h2⟩ := hasVar_circleVar hf
  rw [← h2, AddCircle.coe_sub, h1, h1]

/-- **The variation is continuous in parameters.** -/
theorem continuous_circleVar {X : Type*} [TopologicalSpace X] {H : X × I → S¹} (hH : Continuous H) :
    Continuous fun x => circleVar fun t => H (x, t) := by
  let H' : C(I × X, S¹) := ⟨fun p => H (p.2, p.1) - H (p.2, 0), by fun_prop⟩
  have h0 : ∀ x, H' (0, x) = (((0 : C(X, ℝ)) x : ℝ) : S¹) := fun x => by
    change H (x, 0) - H (x, 0) = _
    rw [sub_self]; rfl
  let L := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy H' 0 h0
  have h1 : ∀ p, (L p : S¹) = H' p := fun p =>
    congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy_lifts H' 0 h0) p
  have h2 : ∀ x, L (0, x) = 0 := fun x => (AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy_zero H' 0 h0 x
  have h3 : (fun x => circleVar fun t => H (x, t)) = fun x => L (1, x) := funext fun x => by
    have hc : Continuous fun t : I => H (x, t) := by fun_prop
    have h4 : HasVar (fun t => H' (t, x)) (L (1, x)) :=
      ⟨fun t => L (t, x), by fun_prop, fun t => h1 (t, x), by
        change L (1, x) - L (0, x) = _
        rw [h2, sub_zero]⟩
    have h5 := circleVar_sub hc (continuous_const (y := H (x, 0)))
    rw [circleVar_const, sub_zero] at h5
    rw [← h5]; exact h4.circleVar_eq
  rw [h3]; fun_prop

/-- **Homotopy with fixed end points of the angle**: the variation is constant. -/
theorem circleVar_eq_of_homotopy {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {H : X × I → S¹}
    (hH : Continuous H) (h0 : ∀ x y, H (x, 0) = H (y, 0)) (h1 : ∀ x y, H (x, 1) = H (y, 1)) (x y : X) :
    circleVar (fun t => H (x, t)) = circleVar fun t => H (y, t) := by
  have hc := continuous_circleVar hH
  have h2 : ∀ x, Continuous fun t : I => H (x, t) := fun x => by fun_prop
  obtain ⟨n, hn⟩ := @exists_int_of_coe_eq X _ _ ⟨x⟩ _ (fun _ => circleVar fun t => H (y, t)) hc continuous_const
    fun z => by rw [coe_circleVar (h2 z), coe_circleVar (h2 y), h0 z y, h1 z y]
  have h3 := hn y
  have h4 : (n : ℝ) = 0 := by linarith
  rw [hn, h4, add_zero]

/-- Reversal of time. -/
theorem circleVar_symm (hf : Continuous f) : circleVar (fun t => f (unitInterval.symm t)) = -circleVar f := by
  obtain ⟨F, hF, h1, h2⟩ := hasVar_circleVar hf
  refine HasVar.circleVar_eq ⟨fun t => F (unitInterval.symm t), hF.comp unitInterval.continuous_symm,
    fun t => h1 _, ?_⟩
  change F (unitInterval.symm 1) - F (unitInterval.symm 0) = _
  rw [unitInterval.symm_one, unitInterval.symm_zero]; linarith

/-- For a loop the variation is the degree. -/
theorem HasDegree.circleVar_eq {f : S¹ → S¹} {k : ℤ} (h : HasDegree f k) :
    circleVar (fun t : I => f ((t : ℝ) : S¹)) = k := by
  obtain ⟨F, hF, h1, h2⟩ := h
  refine HasVar.circleVar_eq ⟨fun t => F t, hF.comp continuous_subtype_val, fun t => h1 t, ?_⟩
  have h3 := h2 0
  rw [zero_add] at h3
  change F ((1 : I) : ℝ) - F ((0 : I) : ℝ) = k
  rw [Icc.coe_one, Icc.coe_zero, h3]; ring

theorem circleVar_loop {f : S¹ → S¹} (hf : Continuous f) :
    circleVar (fun t : I => f ((t : ℝ) : S¹)) = circleDegree f := by
  obtain ⟨k, hk⟩ := exists_hasDegree hf
  rw [hk.circleVar_eq, hk.circleDegree_eq]

/-! ### The angle of a complex number -/

/-- `arg z / 2π ∈ ℝ/ℤ`. -/
def angle (z : ℂ) : S¹ :=
  AddCircle.equivAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero ((z.arg : Real.Angle) : AddCircle (2 * Real.pi))

theorem angle_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) : angle (z * w) = angle z + angle w := by
  rw [angle, Complex.arg_mul_coe_angle hz hw]; exact map_add _ _ _

theorem continuousAt_angle {z : ℂ} (hz : z ≠ 0) : ContinuousAt angle z :=
  (AddCircle.homeomorphAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero).continuous.continuousAt.comp
    (Complex.continuousAt_arg_coe_angle hz)

theorem angle_eq_coe (z : ℂ) : angle z = ((z.arg / (2 * Real.pi) : ℝ) : S¹) := by
  rw [angle]
  exact (AddCircle.equivAddCircle_apply_mk _ _ _ _ _).trans (by rw [mul_one, div_eq_mul_inv])

theorem angle_conj (z : ℂ) : angle (conj z) = -angle z := by
  rw [angle, Complex.arg_conj_coe_angle]; exact map_neg _ _

theorem angle_ofReal {x : ℝ} (hx : 0 < x) : angle x = 0 := by
  rw [angle_eq_coe, Complex.arg_ofReal_of_nonneg hx.le, zero_div]; rfl

theorem angle_one : angle 1 = 0 := by simpa using angle_ofReal one_pos

/-- `angle (e^{2πiθ}) = θ`. -/
theorem angle_exp (θ : ℝ) : angle (Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)) = θ := by
  have h1 : (((Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)).arg : ℝ) : Real.Angle) = ((2 * Real.pi * θ : ℝ) : Real.Angle) := by
    rw [Complex.arg_exp_mul_I]
    exact Real.Angle.coe_toIocMod _ _
  rw [angle, h1]
  refine (AddCircle.equivAddCircle_apply_mk _ _ _ _ _).trans ?_
  congr 1
  have := Real.pi_pos.ne'
  field_simp

theorem angle_neg_real {x : ℝ} (hx : x < 0) : angle x = ((1 / 2 : ℝ) : S¹) := by
  rw [angle_eq_coe, Complex.arg_ofReal_of_neg hx]
  congr 1
  have := Real.pi_pos.ne'
  field_simp

theorem half_ne_zero_circle : ((1 / 2 : ℝ) : S¹) ≠ 0 := fun h => by
  obtain ⟨n, hn⟩ := (coeCircle_eq_iff (x := (1 / 2 : ℝ)) (y := 0)).1 (by simpa using h)
  have h2 : (n : ℝ) * 2 = 1 := by linarith
  have h3 : n * 2 = 1 := by exact_mod_cast h2
  omega

theorem continuous_angle_comp {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f) (h : ∀ x, f x ≠ 0) :
    Continuous fun x => angle (f x) :=
  continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (f := f) (continuousAt_angle (h x)) hf.continuousAt

end SFT
