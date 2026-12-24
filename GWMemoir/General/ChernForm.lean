import GWMemoir.General.ClosedForms

/-!
# The first Chern form of a family of projections

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §1.3, Theorem 1.11: the number `c₁(A)` in the index formula.

Let `W` be a finite-dimensional real vector space with a complex structure `I`, and `P : Q → End(W)`
a smooth family of complex linear projections.  The image of `P` is a complex vector bundle on `Q`
with the connection `P d`, whose curvature is `P (dP ∧ dP)`; its first Chern form
`(i/2π) tr_ℂ(P dP ∧ dP)` is, with the real trace,
`c(v, w) = (1/4π) tr_ℝ(I P [dP(v), dP(w)])`.

## Main results

* `traceI I`: the functional `x ↦ tr_ℝ(I x)` on `End(W)`; `traceI_comm`.
* `chernField I P`: the form `c`; `inChart_chernField`: its expression in a chart of `Q`.
* **`chernField_mem_closedTwoForms`**: it is a smooth closed `2`-form.
* **`isPrimitive_chernField_sub`**: if `P = b a` and `P' = a b` with `a b a = a`, `b a b = b`, so that
  `a` and `b` are inverse isomorphisms of the two bundles, then
  `c(P') - c(P) = d ((1/4π) tr_ℝ(I b da))`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir.General

/-! ## 1. Two identities for a trace -/

section Algebra

variable {R : Type*} [Ring R] (τ : R →+ ℝ) (hτ : ∀ x y, τ (x * y) = τ (y * x))

include hτ in
/-- For a projection `P` and derivatives `A`, `B`, `C` of `P`, `tr(ABC) = 0`. -/
lemma trace_three_eq_zero {P A B C : R} (hP : P * P = P) (hA : A = A * P + P * A)
    (hB : B = B * P + P * B) (hC : C = C * P + P * C) : τ (A * B * C) = 0 := by
  set S : R := 2 * P - 1 with hS
  have hSS : S * S = 1 := by
    have : S * S = 4 * (P * P) - 4 * P + 1 := by rw [hS]; noncomm_ring
    rw [this, hP]; noncomm_ring
  have anti : ∀ {D : R}, D = D * P + P * D → S * D = -(D * S) := fun {D} hD => by
    have h : S * D + D * S = 2 * (D * P + P * D) - 2 * D := by rw [hS]; noncomm_ring
    rw [← hD, sub_self] at h
    exact eq_neg_of_add_eq_zero_left h
  have h1 : S * (A * B * C) * S = -(A * B * C) := by
    calc S * (A * B * C) * S = (S * A) * B * C * S := by noncomm_ring
      _ = -(A * (S * B) * C * S) := by rw [anti hA]; noncomm_ring
      _ = A * B * (S * C) * S := by rw [anti hB]; noncomm_ring
      _ = -(A * B * C * (S * S)) := by rw [anti hC]; noncomm_ring
      _ = -(A * B * C) := by rw [hSS, mul_one]
  have h2 : τ (S * (A * B * C) * S) = τ (A * B * C) := by
    rw [hτ, ← mul_assoc, hSS, one_mul]
  rw [h1, map_neg] at h2
  linarith

include hτ in
/-- The transgression identity: `a`, `b` with `a b a = a`, `b a b = b` and derivatives in two
directions. -/
lemma trace_transgression {a b a₁ b₁ a₂ b₂ : R} (h1 : a * b * a = a) (h2 : b * a * b = b)
    (d1 : a₁ = a₁ * b * a + a * b₁ * a + a * b * a₁)
    (d1' : b₁ = b₁ * a * b + b * a₁ * b + b * a * b₁)
    (d2 : a₂ = a₂ * b * a + a * b₂ * a + a * b * a₂)
    (d2' : b₂ = b₂ * a * b + b * a₂ * b + b * a * b₂) :
    τ (a * b * ((a₁ * b + a * b₁) * (a₂ * b + a * b₂) - (a₂ * b + a * b₂) * (a₁ * b + a * b₁))) -
      τ (b * a * ((b₁ * a + b * a₁) * (b₂ * a + b * a₂) - (b₂ * a + b * a₂) * (b₁ * a + b * a₁))) =
      τ (b₁ * a₂ - b₂ * a₁) := by
  have h1' : ∀ x, a * (b * (a * x)) = a * x := fun x => by
    rw [← mul_assoc, ← mul_assoc, h1]
  have h2' : ∀ x, b * (a * (b * x)) = b * x := fun x => by
    rw [← mul_assoc, ← mul_assoc, h2]
  have h1'' : a * (b * a) = a := by rw [← mul_assoc, h1]
  have h2'' : b * (a * b) = b := by rw [← mul_assoc, h2]
  -- the expansion of one half
  have exp : ∀ u v u' v' : R,
      τ (b * a * ((v * a + b * u) * (v' * a + b * u'))) =
        τ (a * v * a * v') + τ (b * a * v * a * b * u') + τ (a * b * u * v') +
          τ (b * u * b * u') := by
    intro u v u' v'
    have e : b * a * ((v * a + b * u) * (v' * a + b * u')) =
        b * (a * v * a * v' * a) + b * a * v * a * b * u' + b * (u * v' * a) + b * u * b * u' := by
      simp only [mul_add, add_mul, mul_assoc, h2']
      abel
    have q1 : τ (a * v * a * v' * a * b) = τ (a * v * a * v') := by
      rw [show a * v * a * v' * a * b = (a * v * a * v') * (a * b) by noncomm_ring, hτ]
      simp only [mul_assoc, h1']
    have q2 : τ (u * v' * a * b) = τ (a * b * u * v') := by
      rw [show u * v' * a * b = (u * v') * (a * b) by noncomm_ring, hτ]
      simp only [mul_assoc]
    rw [e, map_add, map_add, map_add, hτ b (a * v * a * v' * a), hτ b (u * v' * a), q1, q2]
  have exp' : ∀ u v u' v' : R,
      τ (a * b * ((u * b + a * v) * (u' * b + a * v'))) =
        τ (b * u * b * u') + τ (a * b * u * b * a * v') + τ (b * a * v * u') +
          τ (a * v * a * v') := by
    intro u v u' v'
    have e : a * b * ((u * b + a * v) * (u' * b + a * v')) =
        a * (b * u * b * u' * b) + a * b * u * b * a * v' + a * (v * u' * b) + a * v * a * v' := by
      simp only [mul_add, add_mul, mul_assoc, h1']
      abel
    have q1 : τ (b * u * b * u' * b * a) = τ (b * u * b * u') := by
      rw [show b * u * b * u' * b * a = (b * u * b * u') * (b * a) by noncomm_ring, hτ]
      simp only [mul_assoc, h2']
    have q2 : τ (v * u' * b * a) = τ (b * a * v * u') := by
      rw [show v * u' * b * a = (v * u') * (b * a) by noncomm_ring, hτ]
      simp only [mul_assoc]
    rw [e, map_add, map_add, map_add, hτ a (b * u * b * u' * b), hτ a (v * u' * b), q1, q2]
  -- the mixed terms are symmetric
  have mix : ∀ {v u' : R}, v = v * a * b + b * u' * b + b * a * v →
      b * a * v * a * b = -(b * u' * b) := by
    intro v u' hv
    have h := congrArg (fun x => b * a * x * (a * b)) hv
    simp only [mul_add, add_mul, mul_assoc, h2', h1', h2''] at h
    have h3 : b * (u' * b) + b * (a * (v * (a * b))) = 0 := by
      have := h
      rw [add_assoc] at this
      exact left_eq_add.1 this
    rw [eq_neg_iff_add_eq_zero, add_comm]
    simpa only [mul_assoc] using h3
  have sw : ∀ {u v v' : R}, u = u * b * a + a * v * a + a * b * u →
      τ (v' * u) = τ (b * a * v' * u) + τ (a * v * a * v') + τ (a * b * u * v') := by
    intro u v v' hu
    have q : τ (v' * (u * b * a)) = τ (b * a * v' * u) := by
      rw [show v' * (u * b * a) = v' * u * (b * a) by noncomm_ring, hτ]
      simp only [mul_assoc]
    conv_lhs => rw [hu]
    rw [mul_add, mul_add, map_add, map_add, q, hτ v' (a * v * a), hτ v' (a * b * u)]
  have c1 : τ (b * a * b₁ * a * b * a₂) = τ (b * a * b₂ * a * b * a₁) := by
    rw [mix d1', mix d2', neg_mul, neg_mul, map_neg, map_neg,
      show b * a₁ * b * a₂ = (b * a₁) * (b * a₂) by noncomm_ring, hτ]
    simp only [mul_assoc]
  have c2 : ∀ u v : R, τ (a * b * u * b * a * v) = τ (b * a * v * a * b * u) := fun u v => by
    rw [show a * b * u * b * a * v = (a * b * u) * (b * a * v) by noncomm_ring, hτ]
    simp only [mul_assoc]
  have c3 : τ (a * b₁ * a * b₂) = τ (a * b₂ * a * b₁) := by
    rw [show a * b₁ * a * b₂ = (a * b₁) * (a * b₂) by noncomm_ring, hτ]
    simp only [mul_assoc]
  have c4 : τ (b * a₁ * b * a₂) = τ (b * a₂ * b * a₁) := by
    rw [show b * a₁ * b * a₂ = (b * a₁) * (b * a₂) by noncomm_ring, hτ]
    simp only [mul_assoc]
  have e1 := exp a₁ b₁ a₂ b₂
  have e2 := exp a₂ b₂ a₁ b₁
  have e1' := exp' a₁ b₁ a₂ b₂
  have e2' := exp' a₂ b₂ a₁ b₁
  have s1 := sw (v' := b₁) d2
  have s2 := sw (v' := b₂) d1
  rw [mul_sub, mul_sub, map_sub, map_sub, map_sub]
  rw [c2] at e1' e2'
  linarith

end Algebra

/-! ## 2. The trace functional and the form -/

section Form

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (I : W →L[ℝ] W)

/-- The functional `x ↦ tr_ℝ(I x)` on `End(W)`. -/
def traceI : (W →L[ℝ] W) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ W).comp
    ((ContinuousLinearMap.coeLM ℝ : (W →L[ℝ] W) →ₗ[ℝ] (W →ₗ[ℝ] W)).comp
      (LinearMap.mulLeft ℝ I)))

lemma traceI_apply (x : W →L[ℝ] W) :
    traceI I x = LinearMap.trace ℝ W ((I.comp x : W →L[ℝ] W) : W →ₗ[ℝ] W) := rfl

variable {I}

/-- `tr(I x y) = tr(I y x)` if `y` commutes with `I`. -/
lemma traceI_comm (x : W →L[ℝ] W) {y : W →L[ℝ] W} (hy : I * y = y * I) :
    traceI I (x * y) = traceI I (y * x) := by
  have h1 : (((I.comp (x * y) : W →L[ℝ] W)) : W →ₗ[ℝ] W) =
      ((I * x : W →L[ℝ] W) : W →ₗ[ℝ] W) * (y : W →ₗ[ℝ] W) := rfl
  have h2 : (((I.comp (y * x) : W →L[ℝ] W)) : W →ₗ[ℝ] W) =
      (y : W →ₗ[ℝ] W) * ((I * x : W →L[ℝ] W) : W →ₗ[ℝ] W) := by
    have : I * (y * x) = y * (I * x) := by rw [← mul_assoc, hy, mul_assoc]
    exact congrArg (fun T : W →L[ℝ] W => (T : W →ₗ[ℝ] W)) this
  rw [traceI_apply, traceI_apply, h1, h2, LinearMap.trace_mul_comm]

variable (I) in
/-- The commutant of `I`. -/
abbrev Commutant : Type := Subring.centralizer ({I} : Set (W →L[ℝ] W))

lemma mem_commutant {x : W →L[ℝ] W} (h : I * x = x * I) :
    x ∈ Subring.centralizer ({I} : Set (W →L[ℝ] W)) :=
  Subring.mem_centralizer_iff.2 fun g hg => by rw [mem_singleton_iff.1 hg]; exact h

variable (I) in
/-- The trace on the commutant of `I`. -/
def commTrace : Commutant I →+ ℝ :=
  (traceI I : (W →L[ℝ] W) →+ ℝ).comp (Subring.subtype _).toAddMonoidHom

lemma commTrace_comm (x y : Commutant I) : commTrace I (x * y) = commTrace I (y * x) :=
  traceI_comm x.1 (Subring.mem_centralizer_iff.1 y.2 I rfl)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (I) in
/-- The bilinear form `(v, w) ↦ (1/4π) tr_ℝ(I p [D(v), D(w)])`. -/
def curvForm (p : W →L[ℝ] W) (D : E →L[ℝ] W →L[ℝ] W) : E →L[ℝ] E →L[ℝ] ℝ :=
  (1 / (4 * Real.pi)) •
    (ContinuousLinearMap.compL ℝ E (W →L[ℝ] W) ℝ
      ((traceI I).comp (ContinuousLinearMap.mul ℝ (W →L[ℝ] W) p))).comp
      ((ContinuousLinearMap.mul ℝ (W →L[ℝ] W)).bilinearComp D D -
        ((ContinuousLinearMap.mul ℝ (W →L[ℝ] W)).bilinearComp D D).flip)

lemma curvForm_apply (p : W →L[ℝ] W) (D : E →L[ℝ] W →L[ℝ] W) (v w : E) :
    curvForm I p D v w = 1 / (4 * Real.pi) * traceI I (p * (D v * D w - D w * D v)) := rfl

/-! ### Derivatives in a chart -/

section Deriv

variable {F G : E → W →L[ℝ] W} {y : E}

lemma fderiv_mul_apply (hF : DifferentiableAt ℝ F y) (hG : DifferentiableAt ℝ G y) (v : E) :
    fderiv ℝ (fun z => F z * G z) y v = fderiv ℝ F y v * G y + F y * fderiv ℝ G y v := by
  rw [fderiv_fun_mul' hF hG, add_comm]
  rfl

lemma fderiv_comm (hF : DifferentiableAt ℝ F y) (h : ∀ᶠ z in 𝓝 y, I * F z = F z * I) (v : E) :
    I * fderiv ℝ F y v = fderiv ℝ F y v * I := by
  have h1 := fderiv_mul_apply (differentiableAt_const I) hF v
  have h2 := fderiv_mul_apply hF (differentiableAt_const I) v
  have he : (fun z => I * F z) =ᶠ[𝓝 y] fun z => F z * I := h
  rw [he.fderiv_eq, h2] at h1
  simpa using h1.symm

lemma fderiv_triple_apply {H : E → W →L[ℝ] W} (hF : DifferentiableAt ℝ F y)
    (hG : DifferentiableAt ℝ G y) (hH : DifferentiableAt ℝ H y) (v : E) :
    fderiv ℝ (fun z => F z * G z * H z) y v =
      fderiv ℝ F y v * G y * H y + F y * fderiv ℝ G y v * H y + F y * G y * fderiv ℝ H y v := by
  have hFG : DifferentiableAt ℝ (fun z => F z * G z) y := hF.mul hG
  rw [fderiv_mul_apply hFG hH, fderiv_mul_apply hF hG, add_mul]

end Deriv

/-! ## 3. The Chern form on a manifold -/

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- The differential of a family of endomorphisms. -/
def dEnd (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Q : Type} [TopologicalSpace Q]
    [ChartedSpace E Q] (P : Q → W →L[ℝ] W) (x : Q) : E →L[ℝ] W →L[ℝ] W :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W →L[ℝ] W) P x

variable (E) (I) in
/-- **The first Chern form** `c(v, w) = (1/4π) tr_ℝ(I P [dP(v), dP(w)])` of the bundle `im P`. -/
def chernField (P : Q → W →L[ℝ] W) (x : Q) : E →L[ℝ] E →L[ℝ] ℝ :=
  curvForm I (P x) (dEnd E P x)

variable (E) in
/-- `P` read in the chart at `q`. -/
def endChart (P : Q → W →L[ℝ] W) (q : Q) (y : E) : W →L[ℝ] W :=
  P ((extChartAt 𝓘(ℝ, E) q).symm y)

variable {P a b : Q → W →L[ℝ] W} {q : Q} {y : E}

lemma contDiffAt_endChart (hP : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W →L[ℝ] W) ∞ P)
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) q).target) : ContDiffAt ℝ ∞ (endChart E P q) y :=
  contMDiffAt_iff_contDiffAt.1 ((hP _).comp y ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hy)))

lemma fderiv_endChart (hP : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W →L[ℝ] W) ∞ P)
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) q).target) (v : E) :
    fderiv ℝ (endChart E P q) y v = dEnd E P ((extChartAt 𝓘(ℝ, E) q).symm y)
      (tangentCoordChange 𝓘(ℝ, E) q ((extChartAt 𝓘(ℝ, E) q).symm y)
        ((extChartAt 𝓘(ℝ, E) q).symm y) v) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q).symm y :=
    ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hy)).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp y ((hP ((extChartAt 𝓘(ℝ, E) q).symm y)).mdifferentiableAt (by simp)) h1
  rw [nodeQH_mfderiv_symm q hy] at h2
  have h3 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W →L[ℝ] W) (P ∘ (extChartAt 𝓘(ℝ, E) q).symm) y =
      fderiv ℝ (endChart E P q) y := mfderiv_eq_fderiv
  rw [h3] at h2
  exact congrArg (fun T : E →L[ℝ] W →L[ℝ] W => T v) h2

/-- **The Chern form in a chart.** -/
lemma inChart_chernField (hP : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W →L[ℝ] W) ∞ P)
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    inChart (chernField I E P) q y =
      curvForm I (endChart E P q y) (fderiv ℝ (endChart E P q) y) := by
  ext v w
  rw [inChart_apply, chernField, curvForm_apply, curvForm_apply, fderiv_endChart hP hy,
    fderiv_endChart hP hy]
  rfl

section Smooth

variable (hP : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W →L[ℝ] W) ∞ P)

include hP in
lemma contDiffAt_fderiv_endChart (hy : y ∈ (extChartAt 𝓘(ℝ, E) q).target) (v : E) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ (endChart E P q) y v) y :=
  ((contDiffAt_endChart hP hy).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- Second derivatives are symmetric. -/
lemma fderiv_fderiv_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiffAt ℝ ∞ f y) (v w : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) y w = fderiv ℝ (fun y => fderiv ℝ f y w) y v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero
  have e : ∀ v w, fderiv ℝ (fun y => fderiv ℝ f y v) y w = fderiv ℝ (fderiv ℝ f) y w v := by
    intro v w
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  rw [e, e]
  exact hf.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)) w v

include hP in
lemma contDiffOn_curv (v w : E) : ContDiffOn ℝ ∞ (fun y => curvForm I (endChart E P q y)
    (fderiv ℝ (endChart E P q) y) v w) (extChartAt 𝓘(ℝ, E) q).target := by
  intro y hy
  have h1 := contDiffAt_endChart hP hy
  have h2 := contDiffAt_fderiv_endChart hP hy v
  have h3 := contDiffAt_fderiv_endChart hP hy w
  simp only [curvForm_apply]
  exact (contDiffAt_const.mul ((traceI I).contDiff.contDiffAt.comp y
    (h1.mul ((h2.mul h3).sub (h3.mul h2))))).contDiffWithinAt

include hP in
/-- **The Chern form of a smooth family of complex projections is a smooth closed `2`-form.** -/
theorem chernField_mem_closedTwoForms (hI : ∀ x, I * P x = P x * I) (hPP : ∀ x, P x * P x = P x) :
    chernField I E P ∈ closedTwoForms E Q := by
  refine ⟨fun x v w => ?_, fun q => ?_, fun q y hy v w u => ?_⟩
  · simp only [chernField, curvForm_apply]
    rw [← mul_neg, ← map_neg, ← mul_neg, neg_sub]
  · refine (contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w =>
      contDiffOn_curv hP v w).congr fun y hy => inChart_chernField hP hy
  · set F := endChart E P q with hF
    have hU := (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) q).mem_nhds hy
    have he : inChart (chernField I E P) q =ᶠ[𝓝 y] fun y => curvForm I (F y) (fderiv ℝ F y) := by
      filter_upwards [hU] with z hz using inChart_chernField hP hz
    have hF1 := contDiffAt_endChart hP hy
    have hFd : DifferentiableAt ℝ F y := hF1.differentiableAt (by simp)
    have hd : ∀ v, DifferentiableAt ℝ (fun y => fderiv ℝ F y v) y := fun v =>
      (contDiffAt_fderiv_endChart hP hy v).differentiableAt (by simp)
    have hC : DifferentiableAt ℝ (fun y => curvForm I (F y) (fderiv ℝ F y)) y :=
      (((contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w =>
        contDiffOn_curv hP v w) y hy).contDiffAt hU).differentiableAt (by simp)
    -- the derivative of a coefficient
    have key : ∀ u v w, fderiv ℝ (inChart (chernField I E P) q) y u v w =
        1 / (4 * Real.pi) * (traceI I (fderiv ℝ F y u * (fderiv ℝ F y v * fderiv ℝ F y w -
          fderiv ℝ F y w * fderiv ℝ F y v)) +
          traceI I (F y * ((fderiv ℝ (fun y => fderiv ℝ F y v) y u * fderiv ℝ F y w +
            fderiv ℝ F y v * fderiv ℝ (fun y => fderiv ℝ F y w) y u) -
            (fderiv ℝ (fun y => fderiv ℝ F y w) y u * fderiv ℝ F y v +
              fderiv ℝ F y w * fderiv ℝ (fun y => fderiv ℝ F y v) y u)))) := by
      intro u v w
      rw [he.fderiv_eq]
      have h1 : fderiv ℝ (fun y => curvForm I (F y) (fderiv ℝ F y) v w) y u =
          fderiv ℝ (fun y => curvForm I (F y) (fderiv ℝ F y)) y u v w := by
        rw [fderiv_clm_apply (hC.clm_apply (differentiableAt_const v)) (differentiableAt_const w),
          fderiv_clm_apply hC (differentiableAt_const v)]
        simp
      rw [← h1]
      simp only [curvForm_apply]
      have h4 : DifferentiableAt ℝ (fun y => fderiv ℝ F y v * fderiv ℝ F y w) y :=
        (hd v).mul (hd w)
      have h5 : DifferentiableAt ℝ (fun y => fderiv ℝ F y w * fderiv ℝ F y v) y :=
        (hd w).mul (hd v)
      have h6 : DifferentiableAt ℝ (fun y => fderiv ℝ F y v * fderiv ℝ F y w -
          fderiv ℝ F y w * fderiv ℝ F y v) y := h4.sub h5
      have h2 : DifferentiableAt ℝ (fun y => F y * (fderiv ℝ F y v * fderiv ℝ F y w -
          fderiv ℝ F y w * fderiv ℝ F y v)) y := hFd.mul h6
      have h3 : HasFDerivAt (fun y => 1 / (4 * Real.pi) * traceI I (F y * (fderiv ℝ F y v *
          fderiv ℝ F y w - fderiv ℝ F y w * fderiv ℝ F y v)))
          ((1 / (4 * Real.pi)) • (traceI I).comp (fderiv ℝ (fun y => F y * (fderiv ℝ F y v *
          fderiv ℝ F y w - fderiv ℝ F y w * fderiv ℝ F y v)) y)) y :=
        ((traceI I).hasFDerivAt.comp y h2.hasFDerivAt).const_mul _
      rw [h3.fderiv]
      simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
      rw [fderiv_mul_apply hFd h6, fderiv_fun_sub h4 h5, _root_.sub_apply,
        fderiv_mul_apply (hd v) (hd w), fderiv_mul_apply (hd w) (hd v), map_add]
    rw [key, key, key, fderiv_fderiv_symm hF1 w v, fderiv_fderiv_symm hF1 u v,
      fderiv_fderiv_symm hF1 u w]
    -- the cubic terms
    have hcomm : ∀ v, I * fderiv ℝ F y v = fderiv ℝ F y v * I :=
      fun v => fderiv_comm hFd (Eventually.of_forall fun z => hI _) v
    have hproj : ∀ v, fderiv ℝ F y v = fderiv ℝ F y v * F y + F y * fderiv ℝ F y v := fun v => by
      have h := fderiv_mul_apply hFd hFd v
      have e : (fun z => F z * F z) = F := funext fun z => hPP _
      rwa [e] at h
    let D : E → Commutant I := fun v => ⟨fderiv ℝ F y v, mem_commutant (hcomm v)⟩
    let p : Commutant I := ⟨F y, mem_commutant (hI _)⟩
    have h0 : ∀ v w u, traceI I (fderiv ℝ F y v * fderiv ℝ F y w * fderiv ℝ F y u) = 0 :=
      fun v w u => trace_three_eq_zero (commTrace I) commTrace_comm (P := p) (A := D v) (B := D w)
        (C := D u) (Subtype.ext (hPP _)) (Subtype.ext (hproj v)) (Subtype.ext (hproj w))
        (Subtype.ext (hproj u))
    have h0' : ∀ v w u, traceI I (fderiv ℝ F y v * (fderiv ℝ F y w * fderiv ℝ F y u -
        fderiv ℝ F y u * fderiv ℝ F y w)) = 0 := fun v w u => by
      rw [mul_sub, map_sub, ← mul_assoc, ← mul_assoc, h0, h0, sub_zero]
    rw [h0', h0', h0', zero_add, zero_add, zero_add, ← mul_add, ← mul_add, ← map_add, ← map_add,
      ← mul_add, ← mul_add]
    have hz : ∀ A B C A' B' C' : W →L[ℝ] W,
        (A * B + C * B') - (B' * C + B * A) + ((B' * C + A' * A) - (A * A' + C * B')) +
          ((A * A' + B * A) - (A' * A + A * B)) = 0 := by intros; abel
    have hsum : ∀ x : W →L[ℝ] W, x = 0 → 1 / (4 * Real.pi) * traceI I (F y * x) = 0 := by
      rintro x rfl; simp
    apply hsum
    abel

end Smooth

/-! ## 4. Independence of the family of projections -/

/-- The `1`-form `(1/4π) tr_ℝ(I b da)`. -/
def transgression (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Q : Type}
    [TopologicalSpace Q] [ChartedSpace E Q] (I : W →L[ℝ] W) (a b : Q → W →L[ℝ] W) (x : Q) :
    E →L[ℝ] ℝ :=
  (1 / (4 * Real.pi)) •
    ((traceI I).comp (ContinuousLinearMap.mul ℝ (W →L[ℝ] W) (b x))).comp (dEnd E a x)

/-- **The difference of the Chern forms of two isomorphic bundles is exact.** -/
theorem isPrimitive_chernField_sub (ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W →L[ℝ] W) ∞ a)
    (hb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W →L[ℝ] W) ∞ b) (hIa : ∀ x, I * a x = a x * I)
    (hIb : ∀ x, I * b x = b x * I) (h1 : ∀ x, a x * b x * a x = a x)
    (h2 : ∀ x, b x * a x * b x = b x) :
    IsPrimitive (transgression E I a b)
      (chernField I E (fun x => a x * b x) - chernField I E fun x => b x * a x) := by
  have hab : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W →L[ℝ] W) ∞ fun x => a x * b x := ha.clm_comp hb
  have hba : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W →L[ℝ] W) ∞ fun x => b x * a x := hb.clm_comp ha
  have hread : ∀ q : Q, ∀ y ∈ (extChartAt 𝓘(ℝ, E) q).target, ∀ v,
      formChart (transgression E I a b) q y v =
        1 / (4 * Real.pi) * traceI I (endChart E b q y * fderiv ℝ (endChart E a q) y v) := by
    intro q y hy v
    rw [fderiv_endChart ha hy]
    rfl
  have hsm : ∀ q : Q, ∀ v, ContDiffOn ℝ ∞ (fun y => 1 / (4 * Real.pi) *
      traceI I (endChart E b q y * fderiv ℝ (endChart E a q) y v))
      (extChartAt 𝓘(ℝ, E) q).target := fun q v y hy =>
    (contDiffAt_const.mul ((traceI I).contDiff.contDiffAt.comp y ((contDiffAt_endChart hb hy).mul
      (contDiffAt_fderiv_endChart ha hy v)))).contDiffWithinAt
  have hs : IsSmoothOneForm (transgression E I a b) := fun q =>
    contDiffOn_clm_apply.2 fun v => (hsm q v).congr fun y hy => hread q y hy v
  refine ⟨hs, fun q y hy v w => ?_⟩
  have hU := (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) q).mem_nhds hy
  set A := endChart E a q with hA
  set B := endChart E b q with hB
  have hAd : DifferentiableAt ℝ A y := (contDiffAt_endChart ha hy).differentiableAt (by simp)
  have hBd : DifferentiableAt ℝ B y := (contDiffAt_endChart hb hy).differentiableAt (by simp)
  have hld : DifferentiableAt ℝ (formChart (transgression E I a b) q) y :=
    ((hs q).contDiffAt hU).differentiableAt (by simp)
  have key : ∀ v w, fderiv ℝ (formChart (transgression E I a b) q) y v w =
      1 / (4 * Real.pi) * (traceI I (fderiv ℝ B y v * fderiv ℝ A y w) +
        traceI I (B y * fderiv ℝ (fun y => fderiv ℝ A y w) y v)) := by
    intro v w
    have e1 : fderiv ℝ (fun y => formChart (transgression E I a b) q y w) y v =
        fderiv ℝ (formChart (transgression E I a b) q) y v w := by
      rw [fderiv_clm_apply hld (differentiableAt_const w)]; simp
    have e2 : (fun y => formChart (transgression E I a b) q y w) =ᶠ[𝓝 y] fun y =>
        1 / (4 * Real.pi) * traceI I (B y * fderiv ℝ A y w) := by
      filter_upwards [hU] with z hz using hread q z hz w
    have hdw : DifferentiableAt ℝ (fun y => fderiv ℝ A y w) y :=
      (contDiffAt_fderiv_endChart ha hy w).differentiableAt (by simp)
    have h3 : HasFDerivAt (fun y => 1 / (4 * Real.pi) * traceI I (B y * fderiv ℝ A y w))
        ((1 / (4 * Real.pi)) • (traceI I).comp (fderiv ℝ (fun y => B y * fderiv ℝ A y w) y)) y :=
      ((traceI I).hasFDerivAt.comp y (hBd.mul hdw).hasFDerivAt).const_mul _
    rw [← e1, e2.fderiv_eq, h3.fderiv]
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    rw [fderiv_mul_apply hBd hdw, map_add]
  have hsub : inChart (chernField I E (fun x => a x * b x) - chernField I E fun x => b x * a x)
      q y v w = inChart (chernField I E fun x => a x * b x) q y v w -
        inChart (chernField I E fun x => b x * a x) q y v w := rfl
  have e3 : ∀ v, fderiv ℝ (endChart E (fun x => a x * b x) q) y v =
      fderiv ℝ A y v * B y + A y * fderiv ℝ B y v := fderiv_mul_apply hAd hBd
  have e4 : ∀ v, fderiv ℝ (endChart E (fun x => b x * a x) q) y v =
      fderiv ℝ B y v * A y + B y * fderiv ℝ A y v := fderiv_mul_apply hBd hAd
  rw [hsub, inChart_chernField hab hy, inChart_chernField hba hy, key, key,
    fderiv_fderiv_symm (contDiffAt_endChart ha hy) v w, curvForm_apply, curvForm_apply, e3, e3, e4,
    e4]
  have cA : ∀ v, I * fderiv ℝ A y v = fderiv ℝ A y v * I :=
    fun v => fderiv_comm hAd (Eventually.of_forall fun z => hIa _) v
  have cB : ∀ v, I * fderiv ℝ B y v = fderiv ℝ B y v * I :=
    fun v => fderiv_comm hBd (Eventually.of_forall fun z => hIb _) v
  have dA : ∀ v, fderiv ℝ A y v = fderiv ℝ A y v * B y * A y + A y * fderiv ℝ B y v * A y +
      A y * B y * fderiv ℝ A y v := fun v => by
    have h := fderiv_triple_apply hAd hBd hAd v
    rwa [show (fun z => A z * B z * A z) = A from funext fun z => h1 _] at h
  have dB : ∀ v, fderiv ℝ B y v = fderiv ℝ B y v * A y * B y + B y * fderiv ℝ A y v * B y +
      B y * A y * fderiv ℝ B y v := fun v => by
    have h := fderiv_triple_apply hBd hAd hBd v
    rwa [show (fun z => B z * A z * B z) = B from funext fun z => h2 _] at h
  have h := trace_transgression (commTrace I) commTrace_comm
    (a := ⟨A y, mem_commutant (hIa _)⟩) (b := ⟨B y, mem_commutant (hIb _)⟩)
    (a₁ := ⟨_, mem_commutant (cA v)⟩) (b₁ := ⟨_, mem_commutant (cB v)⟩)
    (a₂ := ⟨_, mem_commutant (cA w)⟩) (b₂ := ⟨_, mem_commutant (cB w)⟩)
    (Subtype.ext (h1 _)) (Subtype.ext (h2 _)) (Subtype.ext (dA v)) (Subtype.ext (dB v))
    (Subtype.ext (dA w)) (Subtype.ext (dB w))
  have h' : traceI I (A y * B y * ((fderiv ℝ A y v * B y + A y * fderiv ℝ B y v) *
      (fderiv ℝ A y w * B y + A y * fderiv ℝ B y w) - (fderiv ℝ A y w * B y + A y * fderiv ℝ B y w) *
      (fderiv ℝ A y v * B y + A y * fderiv ℝ B y v))) -
      traceI I (B y * A y * ((fderiv ℝ B y v * A y + B y * fderiv ℝ A y v) *
      (fderiv ℝ B y w * A y + B y * fderiv ℝ A y w) - (fderiv ℝ B y w * A y + B y * fderiv ℝ A y w) *
      (fderiv ℝ B y v * A y + B y * fderiv ℝ A y v))) =
      traceI I (fderiv ℝ B y v * fderiv ℝ A y w - fderiv ℝ B y w * fderiv ℝ A y v) := h
  rw [map_sub] at h'
  change 1 / (4 * Real.pi) * traceI I (A y * B y * _) - 1 / (4 * Real.pi) *
    traceI I (B y * A y * _) = _
  rw [← mul_sub, h']
  ring

end Form

end GWMemoir.General
