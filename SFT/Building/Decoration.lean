import SFT.Building.EndClass

/-!
# Decorations, angles and directional limits

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 2.1 and 3.2, *Polyfold and SFT
Notes II* (arXiv 1808.04939), 4.3: a decoration of a point `x` is an oriented real line in the tangent space, here a vector
`v ≠ 0` up to positive factors; an angle at a pair `{x, y}` is a class of pairs of decorations under
`(v, w) ~ (θ ∗ v, (-θ) ∗ w)`.

* `NodedSurface.rot`, `angleClass`, `IsAngle`, `IsDirLimit`: rotation of a tangent vector, the class of a pair, the angles,
  and the limit of a map along the ray through `v`.
* `mfderiv_chart_rot`: `dφ(θ ∗ v) = e^{2πiθ} dφ(v)`.
* **`EndRep.isDirLimit_iff`**: if `dφ(v) ∈ ℝ_{>0} e^{-2πiθ}`, then the limit of `u` along the ray through `v` exists and is
  `γ(ε k θ)`.
* **`EndRep.isDirLimit_rot`**: with `L(v) = γ(ε k θ)` one has `L(θ' ∗ v) = γ(ε k (θ - θ'))`. The sign comes from
  `σ(s, t) = φ⁻¹(e^{-2π(s+it)})`: the ray `t = const` has the direction `e^{-2πit}`.
* **`isDirLimit_match`**: if the matching condition `L(v) = L(w)` holds for one pair `(v, w)` of the class of an angle, `ε = 1` at
  the first and `ε = -1` at the second point and the same orbit at both, then it holds for all pairs of the class.
* `Iso.isDirLimit_iff`, `Iso.image_angleClass`: isomorphisms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

namespace NodedSurface

section Defs

variable (X : NodedSurface)

/-- `θ ∗ v = e^{2πiθ} v`. -/
def rot (x : X.S) (θ : ℝ) (v : E2) : E2 :=
  Real.cos (2 * Real.pi * θ) • v + Real.sin (2 * Real.pi * θ) • X.j.J x v

/-- The class of `(v, w)` under `(v, w) ~ (r θ∗v, r' (-θ)∗w)`, `r, r' > 0`. -/
def angleClass (x y : X.S) (v w : E2) : Set (E2 × E2) :=
  {z | ∃ r r' : ℝ, 0 < r ∧ 0 < r' ∧ ∃ θ : ℝ, z = (r • X.rot x θ v, r' • X.rot y (-θ) w)}

/-- `A` is an angle at the pair `(x, y)`. -/
def IsAngle (x y : X.S) (A : Set (E2 × E2)) : Prop :=
  ∃ v w, v ≠ 0 ∧ w ≠ 0 ∧ A = X.angleClass x y v w

/-- `q` is the limit of `u` at `x` along the ray through `v`. -/
def IsDirLimit {R : Type} [TopologicalSpace R] (u : X.S → R) (x : X.S) (v : E2) (q : R) : Prop :=
  ∃ φ, X.IsHolChart φ x ∧ (∃ r : ℝ, 0 < r ∧ (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ x v) = r) ∧
    Tendsto (fun s : ℝ => u (X.polar φ (s, 0))) atTop (𝓝 q)

end Defs

/-! ## 1. The derivative of a holomorphic chart -/

section Deriv

variable {X : NodedSurface} {x : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ}

/-- The derivative of a chart at a point, as a map to `ℂ`. -/
def dφ (X : NodedSurface) (φ : OpenPartialHomeomorph X.S ℂ) (x : X.S) : E2 →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ x

theorem IsHolChart.dφ_J (hφ : X.IsHolChart φ x) (v : E2) : X.dφ φ x (X.j.J x v) = Complex.I * X.dφ φ x v :=
  (hφ.2.2 x hφ.1).2 v

lemma exp_rot (θ : ℝ) : Complex.exp (2 * Real.pi * θ * Complex.I) =
    Real.cos (2 * Real.pi * θ) + Real.sin (2 * Real.pi * θ) * Complex.I := by
  rw [show (2 * Real.pi * θ * Complex.I : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- `dφ(θ ∗ v) = e^{2πiθ} dφ(v)`. -/
theorem IsHolChart.dφ_rot (hφ : X.IsHolChart φ x) (θ : ℝ) (v : E2) :
    X.dφ φ x (X.rot x θ v) = Complex.exp (2 * Real.pi * θ * Complex.I) * X.dφ φ x v := by
  rw [rot, map_add, map_smul, map_smul, hφ.dφ_J, exp_rot, Complex.real_smul, Complex.real_smul]
  ring

/-- Two charts differ in first order by the factor `(φ ∘ φ'⁻¹)'(0)`. -/
theorem IsHolChart.dφ_change (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x) (v : E2) :
    X.dφ φ x v = deriv (fun w => φ (φ'.symm w)) 0 * X.dφ φ' x v := by
  obtain ⟨hψ, -, -⟩ := hφ.analytic_change hφ'
  have h1 : HasFDerivAt (fun w => φ (φ'.symm w))
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (fun w => φ (φ'.symm w)) 0)).restrictScalars ℝ) (φ' x) := by
    rw [hφ'.2.1]
    exact (hψ.differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ
  have h2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ' x (X.dφ φ' x) := (hφ'.2.2 x hφ'.1).1.hasMFDerivAt
  have h3 := h1.hasMFDerivAt.comp x h2
  have h4 : (fun w => φ (φ'.symm w)) ∘ φ' =ᶠ[𝓝 x] φ := by
    filter_upwards [φ'.open_source.mem_nhds hφ'.1] with y hy
    simp only [comp_apply, φ'.left_inv hy]
  have h5 := (h3.congr_of_eventuallyEq h4.symm).mfderiv
  have h6 : X.dφ φ x v = X.dφ φ' x v • deriv (fun w => φ (φ'.symm w)) 0 :=
    congrArg (fun T : E2 →L[ℝ] ℂ => T v) h5
  rw [h6, smul_eq_mul, mul_comm]

/-- The chart `μ φ`. -/
def mulChart (μ : ℂˣ) (φ : OpenPartialHomeomorph X.S ℂ) : OpenPartialHomeomorph X.S ℂ :=
  φ.transHomeomorph (Homeomorph.mulLeft₀ (μ : ℂ) μ.ne_zero)

theorem IsHolChart.mulChart (hφ : X.IsHolChart φ x) (μ : ℂˣ) :
    X.IsHolChart (mulChart μ φ) x ∧ ∀ v, X.dφ (NodedSurface.mulChart μ φ) x v = μ * X.dφ φ x v := by
  have key : ∀ y ∈ φ.source, HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (NodedSurface.mulChart μ φ) y
      ((ContinuousLinearMap.mul ℝ ℂ (μ : ℂ)).comp (X.dφ φ y)) := fun y hy =>
    (ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.mul ℝ ℂ (μ : ℂ))).hasMFDerivAt.comp y
      (hφ.2.2 y hy).1.hasMFDerivAt
  have hs : (NodedSurface.mulChart μ φ).source = φ.source := rfl
  refine ⟨⟨hφ.1, ?_, fun y hy => ⟨(key y hy).mdifferentiableAt, fun v => ?_⟩⟩, fun v => ?_⟩
  · change (μ : ℂ) * φ x = 0
    rw [hφ.2.1, mul_zero]
  · have e : ∀ w : E2, (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (NodedSurface.mulChart μ φ) y w) = μ * X.dφ φ y w :=
      fun w => congrArg (fun T : E2 →L[ℝ] ℂ => T w) (key y hy).mfderiv
    have h2 : X.dφ φ y (X.j.J y v) = Complex.I * X.dφ φ y v := (hφ.2.2 y hy).2 v
    refine (e _).trans ?_
    rw [h2]
    refine Eq.trans ?_ (congrArg (Complex.I * ·) (e v).symm)
    ring
  · exact congrArg (fun T : E2 →L[ℝ] ℂ => T v) (key x hφ.1).mfderiv

/-- The derivative of a chart is injective. -/
theorem IsHolChart.dφ_injective (hφ : X.IsHolChart φ x) : Injective (X.dφ φ x) := by
  have : Nonempty X.S := ⟨x⟩
  have h1 := hφ.holChart
  have ht := φ.map_source hφ.1
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (φ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (φ x)) :=
    ((h1.smooth_symm _ ht).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := h2.comp x (hφ.2.2 x hφ.1).1.hasMFDerivAt
  have h4 : φ.symm ∘ φ =ᶠ[𝓝 x] id := by
    filter_upwards [φ.open_source.mem_nhds hφ.1] with y hy using φ.left_inv hy
  have h5 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (φ x) : ℂ →L[ℝ] E2).comp (X.dφ φ x) = ContinuousLinearMap.id ℝ E2 :=
    (h3.congr_of_eventuallyEq h4.symm).mfderiv.symm.trans mfderiv_id
  intro v w hvw
  have := congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (φ x) : ℂ →L[ℝ] E2) hvw
  have e : ∀ v, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (φ x) : ℂ →L[ℝ] E2) (X.dφ φ x v) = v := fun v =>
    congrArg (fun T : E2 →L[ℝ] E2 => T v) h5
  rwa [e, e] at this

lemma exp_neg_ne (z : ℂ) : Complex.exp (-2 * Real.pi * z) ≠ 0 := Complex.exp_ne_zero _

/-- Every vector `v ≠ 0` has a direction `e^{-2πiθ}` in a chart. -/
theorem IsHolChart.exists_dir (hφ : X.IsHolChart φ x) {v : E2} (hv : v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ θ : ℝ, X.dφ φ x v = r * Complex.exp (-2 * Real.pi * θ * Complex.I) := by
  have h0 : X.dφ φ x v ≠ 0 := fun h => hv (hφ.dφ_injective (h.trans (map_zero _).symm))
  refine ⟨‖X.dφ φ x v‖, norm_pos_iff.2 h0, -Complex.arg (X.dφ φ x v) / (2 * Real.pi), ?_⟩
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have e : (-2 * Real.pi * ((-Complex.arg (X.dφ φ x v) / (2 * Real.pi) : ℝ) : ℂ) * Complex.I : ℂ) =
      Complex.arg (X.dφ φ x v) * Complex.I := by push_cast; field_simp
  rw [e, Complex.norm_mul_exp_arg_mul_I]

end Deriv

/-! ## 2. Directional limits -/

section Limits

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {X : NodedSurface} {k : ℕ} {δ ε : ℝ} {P : PeriodicOrbit E Q} {a : X.S → ℝ} {u : X.S → Q} {x : X.S}
  {φ φ' : OpenPartialHomeomorph X.S ℂ} {c : ℝ} {γ : EmbeddedLoop E Q}

/-- The limit along the ray `t = 0` in a coordinate in which `v` is a positive real number. -/
theorem EndRep.tendsto_dir (hε : IsEndSign ε) (hk : 3 ≤ k) (hδ : δ < 2 * Real.pi) (hφ : X.IsHolChart φ x)
    (h : X.EndRep k δ ε P a u φ c γ) {v : E2} {r θ : ℝ} (hr : 0 < r)
    (hv : X.dφ φ x v = r * Complex.exp (-2 * Real.pi * θ * Complex.I)) (hφ' : X.IsHolChart φ' x) {r' : ℝ} (hr' : 0 < r')
    (hv' : X.dφ φ' x v = r') :
    Tendsto (fun s : ℝ => u (X.polar φ' (s, 0))) atTop (𝓝 (γ.1 ((ε * P.k * θ : ℝ) : S¹))) := by
  obtain ⟨z, hz, h1⟩ := h.change hε (by omega) h.a_cls.nonneg hδ hφ hφ'
  have h2 := h1.tendsto_u hk 0
  rw [mul_zero, AddCircle.coe_zero, loopRot_apply, zero_add] at h2
  -- `z = Re z + iθ` modulo `i ℤ`
  have h3 := hφ.dφ_change hφ' v
  rw [hv, hv', hz] at h3
  have h4 : expPolar (-Real.log r / (2 * Real.pi), θ) = expPolar (z.re - Real.log r' / (2 * Real.pi), z.im) := by
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have e1 : (r : ℂ) = Complex.exp (Real.log r) := by rw [← Complex.ofReal_exp, Real.exp_log hr]
    have e2 : (r' : ℂ) = Complex.exp (Real.log r') := by rw [← Complex.ofReal_exp, Real.exp_log hr']
    rw [e1, e2, ← Complex.exp_add, ← Complex.exp_add] at h3
    have e3 : z = z.re + z.im * Complex.I := (Complex.re_add_im z).symm
    rw [expPolar, expPolar]
    convert h3 using 2
    · push_cast; field_simp; ring
    · conv_rhs => rw [e3]
      push_cast; field_simp; ring
  obtain ⟨-, n, hn⟩ := expPolar_injOn h4
  simp only at hn
  rw [hn, hε.coe_add]
  exact h2

/-- **The limit of `u` along the ray through `v`**: if `dφ(v) ∈ ℝ_{>0} e^{-2πiθ}` it is `γ(ε k θ)`. -/
theorem EndRep.isDirLimit_iff (hε : IsEndSign ε) (hk : 3 ≤ k) (hδ : δ < 2 * Real.pi) (hφ : X.IsHolChart φ x)
    (h : X.EndRep k δ ε P a u φ c γ) {v : E2} {r θ : ℝ} (hr : 0 < r)
    (hv : X.dφ φ x v = r * Complex.exp (-2 * Real.pi * θ * Complex.I)) {q : Q} :
    X.IsDirLimit u x v q ↔ q = γ.1 ((ε * P.k * θ : ℝ) : S¹) := by
  constructor
  · rintro ⟨φ', hφ', ⟨r', hr', hv'⟩, h1⟩
    exact tendsto_nhds_unique h1 (h.tendsto_dir hε hk hδ hφ hr hv hφ' hr' hv')
  · rintro rfl
    set μ : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * θ * Complex.I)) (Complex.exp_ne_zero _)
    obtain ⟨h1, h2⟩ := hφ.mulChart μ
    have h3 : X.dφ (mulChart μ φ) x v = r := by
      rw [h2, hv]
      change Complex.exp (2 * Real.pi * θ * Complex.I) * _ = _
      rw [mul_left_comm, ← Complex.exp_add,
        show (2 * Real.pi * θ * Complex.I + -2 * Real.pi * θ * Complex.I : ℂ) = 0 by ring, Complex.exp_zero, mul_one]
    exact ⟨_, h1, ⟨r, hr, h3⟩, h.tendsto_dir hε hk hδ hφ hr hv h1 hr h3⟩

/-- **`L(r (θ' ∗ v)) = γ(ε k (θ - θ'))`** if `L(v) = γ(ε k θ)`. -/
theorem EndRep.isDirLimit_rot (hε : IsEndSign ε) (hk : 3 ≤ k) (hδ : δ < 2 * Real.pi) (hφ : X.IsHolChart φ x)
    (h : X.EndRep k δ ε P a u φ c γ) {v : E2} {r θ : ℝ} (hr : 0 < r)
    (hv : X.dφ φ x v = r * Complex.exp (-2 * Real.pi * θ * Complex.I)) {r' : ℝ} (hr' : 0 < r') (θ' : ℝ) {q : Q} :
    X.IsDirLimit u x (r' • X.rot x θ' v) q ↔ q = γ.1 ((ε * P.k * (θ - θ') : ℝ) : S¹) := by
  refine h.isDirLimit_iff hε hk hδ hφ (mul_pos hr' hr) ?_
  rw [map_smul, hφ.dφ_rot, hv, Complex.real_smul, mul_left_comm (Complex.exp _), ← Complex.exp_add]
  push_cast
  rw [mul_assoc (r' : ℂ)]
  have e : (2 * Real.pi * θ' * Complex.I + -2 * Real.pi * θ * Complex.I : ℂ) = -2 * Real.pi * (θ - θ') * Complex.I := by
    ring
  rw [e]

/-- **The matching condition does not depend on the pair of decorations** in the class of the angle. -/
theorem isDirLimit_match (hk : 3 ≤ k) {δ' : ℝ} (hδ : δ < 2 * Real.pi) (hδ' : δ' < 2 * Real.pi) {y : X.S}
    (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' y) {c' : ℝ} {γ' : EmbeddedLoop E Q} (hγ : γ ∈ P.reps)
    (hγ' : γ' ∈ P.reps) (h : X.EndRep k δ 1 P a u φ c γ) (h' : X.EndRep k δ' (-1) P a u φ' c' γ') {v w : E2}
    (hv : v ≠ 0) (hw : w ≠ 0) {q : Q} (h1 : X.IsDirLimit u x v q) (h2 : X.IsDirLimit u y w q) :
    ∀ z ∈ X.angleClass x y v w, ∃ q', X.IsDirLimit u x z.1 q' ∧ X.IsDirLimit u y z.2 q' := by
  rintro z ⟨r, r', hr, hr', θ, rfl⟩
  obtain ⟨r₀, hr₀, θ₀, hv0⟩ := hφ.exists_dir hv
  obtain ⟨r₁, hr₁, θ₁, hw0⟩ := hφ'.exists_dir hw
  have e1 := (h.isDirLimit_iff (Or.inl rfl) hk hδ hφ hr₀ hv0).1 h1
  have e2 := (h'.isDirLimit_iff (Or.inr rfl) hk hδ' hφ' hr₁ hw0).1 h2
  refine ⟨_, (h.isDirLimit_rot (Or.inl rfl) hk hδ hφ hr₀ hv0 hr θ).2 rfl,
    (h'.isDirLimit_rot (Or.inr rfl) hk hδ' hφ' hr₁ hw0 hr' (-θ)).2 ?_⟩
  obtain ⟨b, rfl⟩ := exists_loopRot hγ hγ'
  rw [loopRot_apply] at e2 ⊢
  have e3 := γ.2.inj (e1.symm.trans e2)
  refine congrArg γ.1 ?_
  have e4 : ((1 * P.k * (θ₀ - θ) : ℝ) : S¹) = ((1 * P.k * θ₀ : ℝ) : S¹) - ((P.k * θ : ℝ) : S¹) := by
    rw [← AddCircle.coe_sub]; congr 1; ring
  have e5 : ((-1 * P.k * (θ₁ - -θ) : ℝ) : S¹) = ((-1 * P.k * θ₁ : ℝ) : S¹) - ((P.k * θ : ℝ) : S¹) := by
    rw [← AddCircle.coe_sub]; congr 1; ring
  rw [e4, e5, e3]
  abel

end Limits

/-! ## 3. Isomorphisms -/

section Isos

variable {X Y : NodedSurface} (e : X.Iso Y)

theorem Iso.D_rot (x : X.S) (θ : ℝ) (v : E2) : e.D x (X.rot x θ v) = Y.rot (e.φ x) θ (e.D x v) := by
  rw [rot, rot, map_add, map_smul, map_smul, e.D_J]

/-- Isomorphisms map angles to angles. -/
theorem Iso.image_angleClass (x y : X.S) (v w : E2) :
    Prod.map (e.D x) (e.D y) '' X.angleClass x y v w = Y.angleClass (e.φ x) (e.φ y) (e.D x v) (e.D y w) := by
  ext z
  constructor
  · rintro ⟨_, ⟨r, r', hr, hr', θ, rfl⟩, rfl⟩
    exact ⟨r, r', hr, hr', θ, by simp only [Prod.map_apply, map_smul, e.D_rot]⟩
  · rintro ⟨r, r', hr, hr', θ, rfl⟩
    exact ⟨_, ⟨r, r', hr, hr', θ, rfl⟩, by simp only [Prod.map_apply, map_smul, e.D_rot]⟩

theorem Iso.isAngle_image {x y : X.S} {A : Set (E2 × E2)} (h : X.IsAngle x y A) :
    Y.IsAngle (e.φ x) (e.φ y) (Prod.map (e.D x) (e.D y) '' A) := by
  obtain ⟨v, w, hv, hw, rfl⟩ := h
  exact ⟨e.D x v, e.D y w, fun h0 => hv (e.D_injective x (h0.trans (map_zero _).symm)),
    fun h0 => hw (e.D_injective y (h0.trans (map_zero _).symm)), e.image_angleClass x y v w⟩

/-- Directional limits and isomorphisms. -/
theorem IsDirLimit.comp_iso {R : Type} [TopologicalSpace R] {u : Y.S → R} {x : X.S} {v : E2} {q : R}
    (h : Y.IsDirLimit u (e.φ x) (e.D x v) q) : X.IsDirLimit (fun y => u (e.φ y)) x v q := by
  obtain ⟨φ, hφ, ⟨r, hr, hv⟩, h1⟩ := h
  refine ⟨e.chart φ, hφ.comp_iso e, ⟨r, hr, ?_⟩, ?_⟩
  · exact (congrArg (fun T : E2 →L[ℝ] ℂ => T v) (e.mfderiv_chart (hφ.2.2 _ hφ.1).1)).trans hv
  · simp only [e.φ_polar]; exact h1

end Isos

end NodedSurface

end SFT
