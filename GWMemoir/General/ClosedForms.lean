import GWMemoir.NodeQHStokes

/-!
# Closed and exact `2`-forms on the target, and the second de Rham cohomology

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §1.1 and §1.4: a stable map represents a class `A ∈ H₂(Q)`, and `Z_{A,g,m}` is the part
of `Z` of the class `A`.  The class is read here on closed `2`-forms, so this file sets up the forms.
Forms are read in the charts `φ_q = extChartAt q` of `Q`, as in `SymplecticForm`.

## Main definitions and results

* `closedTwoForms E Q`: the vector space of smooth closed `2`-forms on `Q`;
  `SymplecticForm.toClosed`: a symplectic form as an element.
* `formChart λ q`: a `1`-form read in the chart at `q`; `IsSmoothOneForm`, `IsPrimitive λ θ`: `λ` is
  smooth and `dλ = θ`.
* `exactTwoForms E Q`: the subspace of the exact ones; `DeRhamH2 E Q`: the quotient, `H²(Q; ℝ)`.
* **`exists_local_primitive`**: a closed `2`-form read in a ball of a chart agrees on a smaller ball
  with a form on `E` which has a primitive (`AreaPrim`): the Poincaré lemma.
* **`exists_local_primitive_of_exact`**: if `θ = dλ` globally, the primitive on the smaller ball can
  be taken to be `λ` read in the chart.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The chart reading is linear -/

lemma inChart_apply (θ : Q → E →L[ℝ] E →L[ℝ] ℝ) (q : Q) (y a b : E) :
    inChart θ q y a b = θ ((extChartAt 𝓘(ℝ, E) q).symm y)
      (tangentCoordChange 𝓘(ℝ, E) q ((extChartAt 𝓘(ℝ, E) q).symm y)
        ((extChartAt 𝓘(ℝ, E) q).symm y) a)
      (tangentCoordChange 𝓘(ℝ, E) q ((extChartAt 𝓘(ℝ, E) q).symm y)
        ((extChartAt 𝓘(ℝ, E) q).symm y) b) := rfl

lemma inChart_add (θ τ : Q → E →L[ℝ] E →L[ℝ] ℝ) (q : Q) :
    inChart (θ + τ) q = fun y => inChart θ q y + inChart τ q y := by
  funext y; ext a b; rfl

lemma inChart_smul (c : ℝ) (θ : Q → E →L[ℝ] E →L[ℝ] ℝ) (q : Q) :
    inChart (c • θ) q = fun y => c • inChart θ q y := by
  funext y; ext a b; rfl

lemma inChart_zero (q : Q) : inChart (0 : Q → E →L[ℝ] E →L[ℝ] ℝ) q = fun _ => 0 := by
  funext y; ext a b; rfl

/-! ## 2. Closed `2`-forms -/

variable (E Q) in
/-- **The smooth closed `2`-forms on `Q`**: smooth fields of antisymmetric bilinear forms on `TQ`
with `dθ = 0`, the cyclic identity in the charts (as in `SymplecticForm`). -/
def closedTwoForms : Submodule ℝ (Q → E →L[ℝ] E →L[ℝ] ℝ) where
  carrier := {θ | (∀ x v w, θ x v w = -θ x w v) ∧
    (∀ q : Q, ContDiffOn ℝ ∞ (inChart θ q) (extChartAt 𝓘(ℝ, E) q).target) ∧
    ∀ q : Q, ∀ y ∈ (extChartAt 𝓘(ℝ, E) q).target, ∀ a b c : E,
      fderiv ℝ (inChart θ q) y a b c + fderiv ℝ (inChart θ q) y b c a +
        fderiv ℝ (inChart θ q) y c a b = 0}
  zero_mem' := by
    refine ⟨fun x v w => by simp, fun q => ?_, fun q y _ a b c => ?_⟩
    · rw [inChart_zero]; exact contDiffOn_const
    · rw [inChart_zero, fderiv_fun_const]; simp
  add_mem' := by
    rintro θ τ ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨fun x v w => ?_, fun q => ?_, fun q y hy a b c => ?_⟩
    · simp only [Pi.add_apply, _root_.add_apply, h1 x v w, k1 x v w]; ring
    · rw [inChart_add]; exact (h2 q).add (k2 q)
    · have hU := (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) q).mem_nhds hy
      have d1 := ((h2 q).contDiffAt hU).differentiableAt (by simp)
      have d2 := ((k2 q).contDiffAt hU).differentiableAt (by simp)
      rw [inChart_add, fderiv_fun_add d1 d2]
      simp only [_root_.add_apply]
      linear_combination h3 q y hy a b c + k3 q y hy a b c
  smul_mem' := by
    rintro r θ ⟨h1, h2, h3⟩
    refine ⟨fun x v w => ?_, fun q => ?_, fun q y hy a b c => ?_⟩
    · simp only [Pi.smul_apply, _root_.smul_apply, h1 x v w, smul_eq_mul]; ring
    · rw [inChart_smul]; exact (h2 q).const_smul r
    · have hU := (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) q).mem_nhds hy
      have d1 := ((h2 q).contDiffAt hU).differentiableAt (by simp)
      rw [inChart_smul, fderiv_fun_const_smul d1]
      simp only [_root_.smul_apply, smul_eq_mul]
      linear_combination r * h3 q y hy a b c

namespace closedTwoForms

variable (θ : closedTwoForms E Q)

lemma antisymm (x : Q) (v w : E) : θ.1 x v w = -θ.1 x w v := θ.2.1 x v w

lemma self_eq_zero (x : Q) (v : E) : θ.1 x v v = 0 := by linarith [antisymm θ x v v]

lemma smooth (q : Q) : ContDiffOn ℝ ∞ (inChart θ.1 q) (extChartAt 𝓘(ℝ, E) q).target := θ.2.2.1 q

lemma closed (q : Q) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) q).target) (a b c : E) :
    fderiv ℝ (inChart θ.1 q) y a b c + fderiv ℝ (inChart θ.1 q) y b c a +
      fderiv ℝ (inChart θ.1 q) y c a b = 0 := θ.2.2.2 q y hy a b c

end closedTwoForms

/-- A symplectic form as a closed `2`-form. -/
def _root_.GWMemoir.SymplecticForm.toClosed (om : SymplecticForm E Q) : closedTwoForms E Q :=
  ⟨om.form, om.antisymm, om.smooth, om.closed⟩

@[simp] lemma toClosed_coe (om : SymplecticForm E Q) : (om.toClosed : Q → _) = om.form := rfl

/-! ## 3. `1`-forms and exact `2`-forms -/

/-- A field of linear forms on `TQ` read in the chart at `q`. -/
def formChart (lam : Q → E →L[ℝ] ℝ) (q : Q) (y : E) : E →L[ℝ] ℝ :=
  (lam ((extChartAt 𝓘(ℝ, E) q).symm y)).comp
    (tangentCoordChange 𝓘(ℝ, E) q ((extChartAt 𝓘(ℝ, E) q).symm y)
      ((extChartAt 𝓘(ℝ, E) q).symm y))

lemma formChart_add (l k : Q → E →L[ℝ] ℝ) (q : Q) :
    formChart (l + k) q = fun y => formChart l q y + formChart k q y := by
  funext y; ext a; rfl

lemma formChart_smul (c : ℝ) (l : Q → E →L[ℝ] ℝ) (q : Q) :
    formChart (c • l) q = fun y => c • formChart l q y := by
  funext y; ext a; rfl

lemma formChart_zero (q : Q) : formChart (0 : Q → E →L[ℝ] ℝ) q = fun _ => 0 := by
  funext y; ext a; rfl

/-- A smooth `1`-form on `Q`. -/
def IsSmoothOneForm (lam : Q → E →L[ℝ] ℝ) : Prop :=
  ∀ q : Q, ContDiffOn ℝ ∞ (formChart lam q) (extChartAt 𝓘(ℝ, E) q).target

/-- `λ` is a smooth primitive of `θ`: `θ = dλ`, that is `θ(a, b) = Dλ(a) b - Dλ(b) a` in every
chart. -/
def IsPrimitive (lam : Q → E →L[ℝ] ℝ) (θ : Q → E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  IsSmoothOneForm lam ∧ ∀ q : Q, ∀ y ∈ (extChartAt 𝓘(ℝ, E) q).target, ∀ a b : E,
    inChart θ q y a b = fderiv ℝ (formChart lam q) y a b - fderiv ℝ (formChart lam q) y b a

lemma IsPrimitive.differentiableAt {lam : Q → E →L[ℝ] ℝ} {θ : Q → E →L[ℝ] E →L[ℝ] ℝ}
    (h : IsPrimitive lam θ) (q : Q) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    DifferentiableAt ℝ (formChart lam q) y :=
  ((h.1 q).contDiffAt ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) q).mem_nhds hy)).differentiableAt
    (by simp)

lemma isPrimitive_zero : IsPrimitive (0 : Q → E →L[ℝ] ℝ) 0 := by
  refine ⟨fun q => ?_, fun q y _ a b => ?_⟩
  · rw [formChart_zero]; exact contDiffOn_const
  · rw [inChart_zero, formChart_zero, fderiv_fun_const]; simp

lemma IsPrimitive.add {l k : Q → E →L[ℝ] ℝ} {θ τ : Q → E →L[ℝ] E →L[ℝ] ℝ}
    (h : IsPrimitive l θ) (h' : IsPrimitive k τ) : IsPrimitive (l + k) (θ + τ) := by
  refine ⟨fun q => ?_, fun q y hy a b => ?_⟩
  · rw [formChart_add]; exact (h.1 q).add (h'.1 q)
  · rw [inChart_add, formChart_add,
      fderiv_fun_add (h.differentiableAt q hy) (h'.differentiableAt q hy)]
    simp only [_root_.add_apply, h.2 q y hy, h'.2 q y hy]; ring

lemma IsPrimitive.smul {l : Q → E →L[ℝ] ℝ} {θ : Q → E →L[ℝ] E →L[ℝ] ℝ}
    (h : IsPrimitive l θ) (c : ℝ) : IsPrimitive (c • l) (c • θ) := by
  refine ⟨fun q => ?_, fun q y hy a b => ?_⟩
  · rw [formChart_smul]; exact (h.1 q).const_smul c
  · rw [inChart_smul, formChart_smul, fderiv_fun_const_smul (h.differentiableAt q hy)]
    simp only [_root_.smul_apply, h.2 q y hy, smul_eq_mul]; ring

variable (E Q) in
/-- **The exact `2`-forms**, as a subspace of the closed ones. -/
def exactTwoForms : Submodule ℝ (closedTwoForms E Q) where
  carrier := {θ | ∃ lam, IsPrimitive lam θ.1}
  zero_mem' := ⟨0, isPrimitive_zero⟩
  add_mem' := fun ⟨l, hl⟩ ⟨k, hk⟩ => ⟨l + k, hl.add hk⟩
  smul_mem' := fun c _ ⟨l, hl⟩ => ⟨c • l, hl.smul c⟩

lemma mem_exactTwoForms {θ : closedTwoForms E Q} :
    θ ∈ exactTwoForms E Q ↔ ∃ lam, IsPrimitive lam θ.1 := Iff.rfl

variable (E Q) in
/-- **The second de Rham cohomology `H²(Q; ℝ)`.** -/
abbrev DeRhamH2 : Type := closedTwoForms E Q ⧸ exactTwoForms E Q

/-- The class of a closed `2`-form in `H²(Q; ℝ)`. -/
def deRhamClass : closedTwoForms E Q →ₗ[ℝ] DeRhamH2 E Q := (exactTwoForms E Q).mkQ

lemma deRhamClass_eq_iff {θ τ : closedTwoForms E Q} :
    deRhamClass θ = deRhamClass τ ↔ ∃ lam, IsPrimitive lam (θ.1 - τ.1) :=
  Submodule.Quotient.eq _

/-! ## 4. Local primitives -/

section Local

variable {q : Q} {c : E} {R R₁ : ℝ}

/-- Between two radii there is a smooth bump. -/
lemma exists_bump_ball (c : E) {R₁ R : ℝ} (h0 : 0 ≤ R₁) (h1 : R₁ < R) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ y, ‖y - c‖ < R₁ → χ =ᶠ[𝓝 y] fun _ => 1) ∧
      ∃ K ⊆ ball c R, IsClosed K ∧ ∀ y ∉ K, χ y = 0 := by
  have h12 : R₁ < (R₁ + R) / 2 := by linarith
  refine ⟨fun y => nodeQH_bump R₁ ((R₁ + R) / 2) (y - c),
    (nodeQH_contDiff_bump _ _).comp (contDiff_id.sub contDiff_const), fun y hy => ?_,
    closedBall c ((R₁ + R) / 2), closedBall_subset_ball (by linarith), isClosed_closedBall,
    fun y hy => ?_⟩
  · filter_upwards [(isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const))
      continuous_const).mem_nhds hy] with z hz
    exact nodeQH_bump_one h12 h0 (le_of_lt hz)
  · rw [mem_closedBall, not_le, dist_eq_norm] at hy
    exact nodeQH_bump_zero h12 h0 hy.le

/-- **The Poincaré lemma in a chart**: a closed `2`-form read in a ball of the chart `φ_q` agrees on
a smaller concentric ball with a form on `E` which has a `C¹` primitive. -/
theorem exists_local_primitive (θ : closedTwoForms E Q)
    (hR : ball c R ⊆ (extChartAt 𝓘(ℝ, E) q).target) (h0 : 0 ≤ R₁) (h1 : R₁ < R) :
    ∃ A : AreaPrim E, ∀ y, ‖y - c‖ < R₁ → A.om y = inChart θ.1 q y := by
  obtain ⟨χ, hχ, hχ1, K, hK, hKc, hχ0⟩ := exists_bump_ball c h0 h1
  -- the cut-off form, centred at `0`
  set Ω : E → E →L[ℝ] E →L[ℝ] ℝ := fun z => χ (z + c) • inChart θ.1 q (z + c) with hΩdef
  have hΩ' : ContDiff ℝ ∞ fun y => χ y • inChart θ.1 q y :=
    nodeQH_contDiff_smul hKc hK hχ hχ0 fun p hp => (closedTwoForms.smooth θ q).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) q).mem_nhds (hR hp))
  have hΩ : ContDiff ℝ 1 Ω :=
    (hΩ'.comp (contDiff_id.add contDiff_const)).of_le (by simp)
  have hanti : ∀ p a b, Ω p a b = -Ω p b a := fun p a b => by
    simp only [hΩdef, _root_.smul_apply, inChart_apply, smul_eq_mul]
    rw [closedTwoForms.antisymm θ]; ring
  have hcl : ∀ y, ‖y‖ < R₁ → ∀ a b d,
      fderiv ℝ Ω y a b d + fderiv ℝ Ω y b d a + fderiv ℝ Ω y d a b = 0 := by
    intro y hy a b d
    have hy' : ‖y + c - c‖ < R₁ := by rwa [add_sub_cancel_right]
    have he : Ω =ᶠ[𝓝 y] fun z => inChart θ.1 q (z + c) := by
      have : Tendsto (fun z : E => z + c) (𝓝 y) (𝓝 (y + c)) :=
        (continuous_id.add continuous_const).tendsto y
      filter_upwards [this.eventually (hχ1 _ hy')] with z hz
      simp only [hΩdef]; rw [hz, one_smul]
    rw [he.fderiv_eq, fderiv_comp_add_right (f := inChart θ.1 q) c]
    exact closedTwoForms.closed θ q (hR (by rw [mem_ball, dist_eq_norm]; exact hy'.trans h1)) a b d
  refine ⟨{ om := fun y => areaPoincLam' Ω (y - c) - (areaPoincLam' Ω (y - c)).flip
            lam := fun y => areaPoincLam Ω (y - c)
            lam' := fun y => areaPoincLam' Ω (y - c)
            hasDeriv := fun y => ?_
            cont_lam' := (continuous_areaPoincLam' hΩ).comp (continuous_id.sub continuous_const)
            cont_om := ?_
            d_lam := fun y a b => by simp }, fun y hy => ?_⟩
  · have h := (areaPoinc_hasFDerivAt hΩ (y - c)).comp y (hasFDerivAt_sub_const (𝕜 := ℝ) c)
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  · have h := (continuous_areaPoincLam' hΩ).comp
      (continuous_id.sub (continuous_const : Continuous fun _ : E => c))
    exact h.sub ((ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous.comp h)
  · ext a b
    change areaPoincLam' Ω (y - c) a b - areaPoincLam' Ω (y - c) b a = _
    rw [nodeQH_poinc_d hΩ hanti hcl hy]
    simp only [hΩdef, sub_add_cancel]
    rw [(hχ1 y hy).self_of_nhds, one_smul]

/-- **A global primitive read in a chart**: if `θ = dλ` on `Q`, then on a smaller ball of the chart
the forms `θ` and `λ` read in the chart are the form and the primitive of an `AreaPrim` on `E`. -/
theorem exists_local_primitive_of_exact {lam : Q → E →L[ℝ] ℝ} {θ : Q → E →L[ℝ] E →L[ℝ] ℝ}
    (hlam : IsPrimitive lam θ)
    (hR : ball c R ⊆ (extChartAt 𝓘(ℝ, E) q).target) (h0 : 0 ≤ R₁) (h1 : R₁ < R) :
    ∃ A : AreaPrim E, ∀ y, ‖y - c‖ < R₁ →
      A.om y = inChart θ q y ∧ A.lam y = formChart lam q y := by
  obtain ⟨χ, hχ, hχ1, K, hK, hKc, hχ0⟩ := exists_bump_ball c h0 h1
  set L : E → E →L[ℝ] ℝ := fun y => χ y • formChart lam q y with hLdef
  have hL : ContDiff ℝ ∞ L :=
    nodeQH_contDiff_smul hKc hK hχ hχ0 fun p hp => (hlam.1 q).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) q).mem_nhds (hR hp))
  have hc : Continuous (fderiv ℝ L) := hL.continuous_fderiv (by simp)
  refine ⟨{ om := fun y => fderiv ℝ L y - (fderiv ℝ L y).flip
            lam := L
            lam' := fderiv ℝ L
            hasDeriv := fun y => (hL.differentiable (by simp) y).hasFDerivAt
            cont_lam' := hc
            cont_om := hc.sub ((ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous.comp hc)
            d_lam := fun y a b => by simp }, fun y hy => ?_⟩
  have he : L =ᶠ[𝓝 y] formChart lam q := by
    filter_upwards [hχ1 y hy] with z hz
    simp only [hLdef]; rw [hz, one_smul]
  refine ⟨?_, he.self_of_nhds⟩
  ext a b
  change fderiv ℝ L y a b - fderiv ℝ L y b a = _
  rw [he.fderiv_eq, hlam.2 q y (hR (by rw [mem_ball, dist_eq_norm]; exact hy.trans h1))]

end Local

end GWMemoir.General
