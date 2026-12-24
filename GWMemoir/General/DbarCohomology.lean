import GWMemoir.General.EndomorphismFields
import GWMemoir.General.DiskStructureExists

/-!
# The space `H¹(S, j, M, D)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, pp. 15–16.

For an almost complex structure `k` on `S` and a set `Z` of special points (`Z = M ∪ |D|`):

* `Omega01 k`: the smooth sections `A` of `Hom_ℝ(TS, TS)` with `A k = - k A`, a complex vector space
  with `i · A = k ∘ A`;
* `Gamma0 Z`: the smooth vector fields which vanish on `Z`;
* `IsDbar k ξ A`: `A = ∂̄ξ`, i.e. in every holomorphic chart `A` is the form
  `½ (∂_x f + i ∂_y f)(dx - i dy)` of the reading `f` of `ξ`; `exists_isDbar`, `IsDbar.unique`:
  every smooth `ξ` has a unique `∂̄ξ`;
* **`H1 k Z = Ω^{0,1}(k) / ∂̄ Γ₀(Z)`**;
* **`H1.map`**: the action `g ∗ [r] = [Tg ∘ r ∘ Tg⁻¹]` of a holomorphic diffeomorphism, with
  `H1.map_mk`, `H1.map_refl`, `H1.map_trans`; `H1.equiv`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Complex

noncomputable section

namespace GWMemoir.General

variable {M M' M'' : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
  [TopologicalSpace M'] [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) ∞ M']
  [TopologicalSpace M''] [ChartedSpace E2 M''] [IsManifold 𝓘(ℝ, E2) ∞ M'']

lemma J_J (k : AlmostComplexStructure E2 M) (x : M) (v : E2) : k.J x (k.J x v) = -v :=
  congrArg (fun L : E2 →L[ℝ] E2 => L v) (k.sq x)

/-! ## 1. Complex antilinear fields -/

/-- The complex antilinear smooth fields, as a real vector space. -/
def omega01Sub (k : AlmostComplexStructure E2 M) : Submodule ℝ (M → E2 →L[ℝ] E2) where
  carrier := {A | SmoothField A ∧ ∀ x v, A x (k.J x v) = -k.J x (A x v)}
  zero_mem' := ⟨smoothField_zero, fun x v => by simp⟩
  add_mem' := fun {A B} hA hB => ⟨hA.1.add hB.1, fun x v => by
    change A x (k.J x v) + B x (k.J x v) = -k.J x (A x v + B x v)
    rw [hA.2, hB.2, map_add]; abel⟩
  smul_mem' := fun r A hA => ⟨hA.1.smul r, fun x v => by
    change r • A x (k.J x v) = -k.J x (r • A x v)
    rw [hA.2, map_smul, smul_neg]⟩

/-- **`Ω^{0,1}(S, k)`**: the smooth sections of `Hom_ℝ(TS, TS)` which are complex antilinear. -/
def Omega01 (k : AlmostComplexStructure E2 M) : Type := omega01Sub k

namespace Omega01

variable {k : AlmostComplexStructure E2 M}

instance : AddCommGroup (Omega01 k) := inferInstanceAs (AddCommGroup (omega01Sub k))

/-- The field underlying an element of `Ω^{0,1}`. -/
def val (A : Omega01 k) : M → E2 →L[ℝ] E2 := A.1

lemma smooth (A : Omega01 k) : SmoothField A.val := A.2.1

lemma anti (A : Omega01 k) (x : M) (v : E2) : A.val x (k.J x v) = -k.J x (A.val x v) := A.2.2 x v

@[ext] lemma ext {A B : Omega01 k} (h : ∀ x v, A.val x v = B.val x v) : A = B :=
  Subtype.ext (funext fun x => ContinuousLinearMap.ext (h x))

/-- An antilinear smooth field as an element of `Ω^{0,1}`. -/
def mk (A : M → E2 →L[ℝ] E2) (h : SmoothField A) (h' : ∀ x v, A x (k.J x v) = -k.J x (A x v)) :
    Omega01 k := ⟨A, h, h'⟩

@[simp] lemma val_mk (A : M → E2 →L[ℝ] E2) (h : SmoothField A)
    (h' : ∀ x v, A x (k.J x v) = -k.J x (A x v)) : (mk A h h').val = A := rfl

@[simp] lemma val_add (A B : Omega01 k) (x : M) : (A + B).val x = A.val x + B.val x := rfl

@[simp] lemma val_zero (x : M) : (0 : Omega01 k).val x = 0 := rfl

/-- The scalar `z = r + is` acts by `z · A = r A + s k ∘ A`. -/
instance : SMul ℂ (Omega01 k) where
  smul z A := mk (fun x => z.re • A.val x + z.im • (k.J x).comp (A.val x))
    ((A.smooth.smul _).add (((smoothField_J k).comp A.smooth).smul _)) fun x v => by
      change z.re • A.val x (k.J x v) + z.im • k.J x (A.val x (k.J x v)) =
        -k.J x (z.re • A.val x v + z.im • k.J x (A.val x v))
      rw [A.anti]
      simp only [map_add, map_smul, map_neg, smul_neg]
      abel

lemma smul_apply (z : ℂ) (A : Omega01 k) (x : M) (v : E2) :
    (z • A).val x v = z.re • A.val x v + z.im • k.J x (A.val x v) := rfl

lemma add_apply (A B : Omega01 k) (x : M) (v : E2) :
    (A + B).val x v = A.val x v + B.val x v := rfl

instance : Module ℂ (Omega01 k) where
  one_smul A := by ext1 x v; simp [smul_apply]
  mul_smul z w A := by
    ext1 x v
    simp only [smul_apply, mul_re, mul_im, map_add, map_smul, J_J]
    module
  smul_zero z := by ext1 x v; simp [smul_apply]
  smul_add z A B := by ext1 x v; simp only [smul_apply, add_apply, map_add]; module
  add_smul z w A := by ext1 x v; simp only [smul_apply, add_apply, add_re, add_im]; module
  zero_smul A := by ext1 x v; simp [smul_apply]

lemma I_smul_apply (A : Omega01 k) (x : M) (v : E2) : (I • A).val x v = k.J x (A.val x v) := by
  simp [smul_apply]

end Omega01

/-! ## 2. The Cauchy–Riemann operator -/

/-- **`Γ₀`**: the smooth vector fields which vanish at the points of `Z`. -/
def Gamma0 (Z : Set M) : Set (M → E2) := {ξ | SmoothVectorField ξ ∧ ∀ x ∈ Z, ξ x = 0}

/-- The reading `f(y) = D_yφ(ξ(y))` of a vector field in a chart, as a function on `S`. -/
def readVF (φ : OpenPartialHomeomorph M ℂ) (ξ : M → E2) (y : M) : ℂ := dC φ y (ξ y)

/-- **`A = ∂̄ξ`** (p. 15): in every holomorphic chart `φ`, with `f` the reading of `ξ`,
`Dφ ∘ A = ½ (Df + i Df ∘ k)`, i.e. `½ (∂_x f + i ∂_y f)(dx - i dy)`. -/
def IsDbar (k : AlmostComplexStructure E2 M) (ξ : M → E2) (A : M → E2 →L[ℝ] E2) : Prop :=
  ∀ φ, HolChart k φ → ∀ x ∈ φ.source, ∀ v,
    2 * dC φ x (A x v) = dC (readVF φ ξ) x v + I * dC (readVF φ ξ) x (k.J x v)

section Reading

variable {k : AlmostComplexStructure E2 M} {φ ψ : OpenPartialHomeomorph M ℂ}

lemma contMDiffAt_readVF (h : HolChart k φ) {ξ : M → E2} (hξ : SmoothVectorField ξ) {x₀ : M}
    (hx : x₀ ∈ φ.source) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (readVF φ ξ) x₀ := by
  have h1 := (h.smooth x₀ hx).mfderiv_const (m := ∞) (by simp)
  refine (h1.clm_apply (hξ x₀)).congr_of_eventuallyEq ?_
  have h2 := inTC_clm_apply (F := E2) (F' := ℂ) (f := (id : M → M)) (g := φ) continuousAt_id
    (h.smooth x₀ hx).continuousAt (fun y => dC φ y) ξ
  filter_upwards [h2] with y hy
  refine Eq.trans ?_ hy
  exact (congrArg (fun L : ℂ →L[ℝ] ℂ => L (dC φ y (ξ y)))
    (tangentBundleCore_coordChange_model_space (I := 𝓘(ℝ, ℂ)) (φ y) (φ x₀) (φ y))).symm

lemma mdiffAt_readVF (h : HolChart k φ) {ξ : M → E2} (hξ : SmoothVectorField ξ) {x₀ : M}
    (hx : x₀ ∈ φ.source) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (readVF φ ξ) x₀ :=
  (contMDiffAt_readVF h hξ hx).mdifferentiableAt (by simp)

lemma dC_add {f g : M → ℂ} {x : M} (hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) g x) (v : E2) :
    dC (fun y => f y + g y) x v = dC f x v + dC g x v :=
  congrArg (fun L : E2 →L[ℝ] ℂ => L v) (hf.hasMFDerivAt.add hg.hasMFDerivAt).mfderiv

lemma dC_congr {f g : M → ℂ} {x : M} (h : f =ᶠ[𝓝 x] g) : dC f x = dC g x := h.mfderiv_eq

lemma dC_mul {f g : M → ℂ} {x : M} (hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) g x) (v : E2) :
    dC (fun y => f y * g y) x v = f x * dC g x v + dC f x v * g x := by
  have := (HasMFDerivAt.mul' hf.hasMFDerivAt hg.hasMFDerivAt).mfderiv
  exact (congrArg (fun L : E2 →L[ℝ] ℂ => L v) this)

lemma IsDbar.add {ξ η : M → E2} {A B : M → E2 →L[ℝ] E2} (hξ : SmoothVectorField ξ)
    (hη : SmoothVectorField η) (h : IsDbar k ξ A) (h' : IsDbar k η B) :
    IsDbar k (fun x => ξ x + η x) (fun x => A x + B x) := fun φ hφ x hx v => by
  have e : readVF φ (fun x => ξ x + η x) = fun y => readVF φ ξ y + readVF φ η y :=
    funext fun y => map_add _ _ _
  have a1 := mdiffAt_readVF hφ hξ hx
  have a2 := mdiffAt_readVF hφ hη hx
  rw [e, dC_add a1 a2, dC_add a1 a2, add_apply, map_add, mul_add, h φ hφ x hx,
    h' φ hφ x hx]
  ring

lemma isDbar_zero : IsDbar k (fun _ => 0) (fun _ => 0) := fun φ _ x _ v => by
  have e : readVF φ (fun _ => 0) = fun _ => 0 := funext fun y => map_zero _
  have e2 : dC (fun _ : M => (0 : ℂ)) x = 0 := mfderiv_const
  rw [e, e2]; simp

/-- `∂̄` is complex linear. -/
lemma IsDbar.smul {ξ : M → E2} {A : M → E2 →L[ℝ] E2} (hξ : SmoothVectorField ξ)
    (h : IsDbar k ξ A) (z : ℂ) :
    IsDbar k (fun x => z.re • ξ x + z.im • k.J x (ξ x))
      (fun x => z.re • A x + z.im • (k.J x).comp (A x)) := fun φ hφ x hx v => by
  have key : ∀ y ∈ φ.source, ∀ w, dC φ y (z.re • w + z.im • k.J y w) = z * dC φ y w := by
    intro y hy w
    rw [map_add, map_smul, map_smul, hφ.holo y hy, real_smul, real_smul]
    conv_rhs => rw [← re_add_im z]
    ring
  have e : readVF φ (fun x => z.re • ξ x + z.im • k.J x (ξ x)) =ᶠ[𝓝 x]
      fun y => z * readVF φ ξ y := by
    filter_upwards [φ.open_source.mem_nhds hx] with y hy using key y hy _
  have a1 := mdiffAt_readVF hφ hξ hx
  have e2 : ∀ w, dC (fun y => z * readVF φ ξ y) x w = z * dC (readVF φ ξ) x w := fun w => by
    rw [dC_mul (f := fun _ => z) mdifferentiableAt_const a1]
    have : dC (fun _ : M => z) x = 0 := mfderiv_const
    rw [this]; simp
  rw [dC_congr e, e2, e2]
  have h1 := h φ hφ x hx v
  change 2 * dC φ x (z.re • A x v + z.im • k.J x (A x v)) = _
  rw [key x hx]
  linear_combination z * h1

end Reading

/-- `∂̄ξ` is unique. -/
lemma IsDbar.unique {m : ℕ} {X : NodalSurface m} {k : AlmostComplexStructure E2 X.S} {ξ : X.S → E2}
    {A B : X.S → E2 →L[ℝ] E2} (h : IsDbar k ξ A) (h' : IsDbar k ξ B) : A = B := by
  funext x
  obtain ⟨φ, hφ, hx⟩ := exists_holChart X k x
  refine ContinuousLinearMap.ext fun v => hφ.dC_injective hx ?_
  have := (h φ hφ x hx v).trans (h' φ hφ x hx v).symm
  exact mul_left_cancel₀ two_ne_zero this

/-! ## 3. Existence of `∂̄ξ` -/

section Existence

variable {m : ℕ} {X : NodalSurface m} {k : AlmostComplexStructure E2 X.S}
  {φ ψ : OpenPartialHomeomorph X.S ℂ} {ξ : X.S → E2}

lemma HolChart.toP1so (h : HolChart k φ) : P1soHolChart (withJ X k) φ :=
  ⟨h.smooth, h.smooth_symm, h.holo⟩

/-- The transition `ψ ∘ φ⁻¹` between holomorphic charts is holomorphic. -/
lemma HolChart.transition (hφ : HolChart k φ) (hψ : HolChart k ψ) {x : X.S} (hx : x ∈ φ.source)
    (hx' : x ∈ ψ.source) : DifferentiableAt ℂ (fun z => ψ (φ.symm z)) (φ x) :=
  transition_differentiableAt (X := withJ X k) (Y := withJ X k) hφ.toP1so hψ.toP1so
    (NodalSurface.Iso.refl _) (φ.map_source hx) (by
      change φ.symm (φ x) ∈ ψ.source
      rw [φ.left_inv hx]; exact hx')

/-- The form `½ (Df + i Df ∘ k)` transforms like a vector under a change of the holomorphic
chart. -/
lemma readVF_transition (hφ : HolChart k φ) (hψ : HolChart k ψ) (hξ : SmoothVectorField ξ)
    {x : X.S} (hx : x ∈ φ.source) (hx' : x ∈ ψ.source) (v u : E2)
    (h : 2 * dC φ x u = dC (readVF φ ξ) x v + I * dC (readVF φ ξ) x (k.J x v)) :
    2 * dC ψ x u = dC (readVF ψ ξ) x v + I * dC (readVF ψ ξ) x (k.J x v) := by
  set τ : ℂ → ℂ := fun z => ψ (φ.symm z) with hτ
  have hev : ∀ᶠ y in 𝓝 x, y ∈ φ.source ∧ y ∈ ψ.source := by
    filter_upwards [φ.open_source.mem_nhds hx, ψ.open_source.mem_nhds hx'] with y a b
    exact ⟨a, b⟩
  -- `Dψ = τ'(φ) Dφ`
  have h1 : ∀ y, y ∈ φ.source → y ∈ ψ.source → ∀ w, dC ψ y w = deriv τ (φ y) * dC φ y w := by
    intro y hy hy' w
    have a1 := (hφ.transition hψ hy hy').hasDerivAt
    have a2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ y (dC φ y) :=
      ((hφ.smooth y hy).mdifferentiableAt (by simp)).hasMFDerivAt
    have a3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) τ (φ y)
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv τ (φ y))).restrictScalars ℝ) :=
      (a1.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
    have a4 : (τ ∘ φ) =ᶠ[𝓝 y] ψ := by
      filter_upwards [φ.open_source.mem_nhds hy] with q hq
      change ψ (φ.symm (φ q)) = ψ q
      rw [φ.left_inv hq]
    have a5 := (a3.comp y a2).mfderiv
    rw [a4.mfderiv_eq] at a5
    refine (congrArg (fun L : E2 →L[ℝ] ℂ => L w) a5).trans ?_
    change dC φ y w • deriv τ (φ y) = _
    rw [smul_eq_mul, mul_comm]
  -- the factor is holomorphic
  have hO : ∀ᶠ z in 𝓝 (φ x), DifferentiableAt ℂ τ z := by
    have : ContinuousAt φ.symm (φ x) := φ.continuousAt_symm (φ.map_source hx)
    have h0 : φ.symm (φ x) = x := φ.left_inv hx
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hx),
      this.preimage_mem_nhds (by rw [h0]; exact ψ.open_source.mem_nhds hx')] with z hz hz'
    have := hφ.transition hψ (φ.map_target hz) hz'
    rwa [φ.right_inv hz] at this
  have hd : DifferentiableAt ℂ (deriv τ) (φ x) := by
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hO
    have hT : DifferentiableOn ℂ τ U := fun z hz => (hU z hz).differentiableWithinAt
    exact (hT.deriv hUo).differentiableAt (hUo.mem_nhds hxU)
  set H : X.S → ℂ := fun y => deriv τ (φ y) with hH
  have b2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ x (dC φ x) :=
    ((hφ.smooth x hx).mdifferentiableAt (by simp)).hasMFDerivAt
  have b3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (deriv τ) (φ x)
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (deriv τ) (φ x))).restrictScalars ℝ) :=
    (hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
  have b4 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) H x := (b3.comp x b2).mdifferentiableAt
  have b5 : ∀ w, dC H x w = deriv (deriv τ) (φ x) * dC φ x w := fun w => by
    refine (congrArg (fun L : E2 →L[ℝ] ℂ => L w) (b3.comp x b2).mfderiv).trans ?_
    change dC φ x w • deriv (deriv τ) (φ x) = _
    rw [smul_eq_mul, mul_comm]
  have c1 : readVF ψ ξ =ᶠ[𝓝 x] fun y => H y * readVF φ ξ y := by
    filter_upwards [hev] with y hy using h1 y hy.1 hy.2 _
  have c2 := mdiffAt_readVF hφ hξ hx
  rw [dC_congr c1, dC_mul b4 c2, dC_mul b4 c2, b5, b5, h1 x hx hx', hφ.holo x hx]
  have hI : I * I = -1 := I_mul_I
  linear_combination H x * h - deriv (deriv τ) (φ x) * dC φ x v * readVF φ ξ x * hI

/-- The form `½ Dφ⁻¹ (Df + i Df ∘ k)` in one chart. -/
def dbarIn (k : AlmostComplexStructure E2 X.S) (φ : OpenPartialHomeomorph X.S ℂ) (ξ : X.S → E2)
    (x : X.S) : E2 →L[ℝ] E2 :=
  (dCsymm φ x).comp ((2⁻¹ : ℝ) • (dC (readVF φ ξ) x +
    ((ContinuousLinearMap.mul ℝ ℂ) I).comp ((dC (readVF φ ξ) x).comp (k.J x))))

lemma dbarIn_spec (hφ : HolChart k φ) {x : X.S} (hx : x ∈ φ.source) (v : E2) :
    2 * dC φ x (dbarIn k φ ξ x v) =
      dC (readVF φ ξ) x v + I * dC (readVF φ ξ) x (k.J x v) := by
  change 2 * dC φ x (dCsymm φ x ((2⁻¹ : ℝ) • (dC (readVF φ ξ) x v +
    I * dC (readVF φ ξ) x (k.J x v)))) = _
  rw [hφ.dC_dCsymm hx, real_smul]
  push_cast
  ring

/-- **Every smooth vector field has a `∂̄ξ`.** -/
theorem exists_isDbar (k : AlmostComplexStructure E2 X.S) (hξ : SmoothVectorField ξ) :
    ∃ A : Omega01 k, IsDbar k ξ A.val := by
  choose Φ hΦ hΦx using exists_holChart X k
  set A : X.S → E2 →L[ℝ] E2 := fun x => dbarIn k (Φ x) ξ x with hA
  have hdb : IsDbar k ξ A := fun φ hφ x hx v =>
    readVF_transition (hΦ x) hφ hξ (hΦx x) hx v _ (dbarIn_spec (hΦ x) (hΦx x) v)
  have hanti : ∀ x v, A x (k.J x v) = -k.J x (A x v) := fun x v => by
    refine (hΦ x).dC_injective (hΦx x) (mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_)
    have h1 := hdb _ (hΦ x) x (hΦx x) v
    rw [hdb _ (hΦ x) x (hΦx x), J_J, map_neg, map_neg, (hΦ x).holo x (hΦx x)]
    have hI : I * I = -1 := I_mul_I
    linear_combination I * h1 + dC (readVF (Φ x) ξ) x (k.J x v) * hI
  refine ⟨Omega01.mk A (fun x₀ => ?_) hanti, hdb⟩
  -- smoothness, in the chart at `x₀`
  set φ := Φ x₀ with hφ
  have hφh : HolChart k φ := hΦ x₀
  have hx₀ : x₀ ∈ φ.source := hΦx x₀
  have hev : A =ᶠ[𝓝 x₀] dbarIn k φ ξ := by
    filter_upwards [φ.open_source.mem_nhds hx₀] with x hx
    refine ContinuousLinearMap.ext fun v =>
      hφh.dC_injective hx (mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_)
    rw [hdb φ hφh x hx, dbarIn_spec hφh hx]
  have hf := contMDiffAt_readVF hφh hξ hx₀
  have hc : ContinuousAt φ x₀ := φ.continuousAt hx₀
  -- the derivative of the reading, as a map into `E2 →L ℂ`
  have s1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] ℂ) ∞ (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) id
      φ (dC (readVF φ ξ)) x₀) x₀ := by
    have a1 := hf.mfderiv_const (m := ∞) (by simp)
    refine a1.congr_of_eventuallyEq ?_
    filter_upwards [chart_source_mem_nhds E2 x₀] with x hx
    change _ = inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) id (readVF φ ξ) (dC (readVF φ ξ)) x₀ x
    rw [inTangentCoordinates_eq (f := (id : X.S → X.S)) (g := φ) _ hx (mem_univ _),
      inTangentCoordinates_eq (f := (id : X.S → X.S)) (g := readVF φ ξ) _ hx (mem_univ _),
      tangentBundleCore_coordChange_model_space, tangentBundleCore_coordChange_model_space]
  have s2 := hφh.smooth_symm (φ x₀) (φ.map_source hx₀)
  have s3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ →L[ℝ] E2) ∞ (inTangentCoordinates 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ
      (fun x => φ.symm (φ x)) (dCsymm φ) x₀) x₀ := by
    refine ContMDiffAt.mfderiv (n := ∞) (fun _ => φ.symm) φ ?_ (hφh.smooth x₀ hx₀) (by simp)
    exact ContMDiffAt.comp (x₀, φ x₀) s2 contMDiffAt_snd
  have s4 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ →L[ℝ] E2) ∞ (inTangentCoordinates 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ
      id (dCsymm φ) x₀) x₀ := by
    refine s3.congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hx₀, chart_source_mem_nhds E2 x₀] with x hx hxc
    have e1 : φ.symm (φ x) = x := φ.left_inv hx
    have e2 : φ.symm (φ x₀) = x₀ := φ.left_inv hx₀
    rw [inTangentCoordinates_eq (f := φ) (g := (id : X.S → X.S)) _ (mem_univ _) hxc,
      inTangentCoordinates_eq (f := φ) (g := fun x => φ.symm (φ x)) _ (mem_univ _)
        (by rw [e1, e2]; exact hxc)]
    simp only [e1, e2, id]
  -- the middle factor
  have s5 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] ℂ) ∞ (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) id φ
      (fun x => (2⁻¹ : ℝ) • (dC (readVF φ ξ) x + ((ContinuousLinearMap.mul ℝ ℂ) I).comp
        ((dC (readVF φ ξ) x).comp (k.J x)))) x₀) x₀ := by
    have b1 := s1.clm_comp (k.smooth x₀)
    have b2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ (fun _ : X.S => (ContinuousLinearMap.mul ℝ ℂ) I)
      x₀ := contMDiffAt_const
    have b3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun _ : X.S => (2⁻¹ : ℝ)) x₀ := contMDiffAt_const
    refine (b3.smul (s1.add (b2.clm_comp b1))).congr_of_eventuallyEq ?_
    filter_upwards [chart_source_mem_nhds E2 x₀, inTC_clm_comp (F := E2) (F' := E2) (F'' := ℂ)
      (f := (id : X.S → X.S)) (g := (id : X.S → X.S)) (h := φ) continuousAt_id continuousAt_id hc
      (dC (readVF φ ξ)) k.J] with x hx c1
    have c2 : ∀ B : X.S → E2 →L[ℝ] ℂ, inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) id φ B x₀ x =
        (B x).comp ((tangentBundleCore 𝓘(ℝ, E2) X.S).coordChange (achart E2 x₀) (achart E2 x) x) :=
      fun B => by
        rw [inTangentCoordinates_eq (f := (id : X.S → X.S)) (g := φ) _ hx (mem_univ _),
          tangentBundleCore_coordChange_model_space]
        rfl
    change _ = (2⁻¹ : ℝ) • (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) id φ (dC (readVF φ ξ)) x₀ x +
      ((ContinuousLinearMap.mul ℝ ℂ) I).comp
        ((inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) id φ (dC (readVF φ ξ)) x₀ x).comp
          (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id k.J x₀ x)))
    rw [← c1, c2, c2, c2]
    rfl
  refine (s4.clm_comp s5).congr_of_eventuallyEq ?_
  have hev' : inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id A x₀ =ᶠ[𝓝 x₀]
      inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (dbarIn k φ ξ) x₀ := by
    filter_upwards [hev] with x hx
    simp only [inTangentCoordinates, hx]
  exact hev'.trans (inTC_clm_comp (F := E2) (F' := ℂ) (F'' := E2) (f := (id : X.S → X.S)) (g := φ)
    (h := (id : X.S → X.S)) continuousAt_id hc continuousAt_id _ _)

end Existence

/-! ## 4. The space `H¹` -/

section H1

variable (k : AlmostComplexStructure E2 M) (Z : Set M)

/-- The image of `∂̄ : Γ₀(Z) → Ω^{0,1}`. -/
def imDbar : Submodule ℂ (Omega01 k) where
  carrier := {A | ∃ ξ ∈ Gamma0 Z, IsDbar k ξ A.val}
  zero_mem' := ⟨fun _ => 0, ⟨smoothVectorField_zero, fun _ _ => rfl⟩, isDbar_zero⟩
  add_mem' := by
    rintro A B ⟨ξ, hξ, h⟩ ⟨η, hη, h'⟩
    exact ⟨fun x => ξ x + η x, ⟨hξ.1.add hη.1, fun x hx => by
      simp only [hξ.2 x hx, hη.2 x hx, add_zero]⟩, h.add hξ.1 hη.1 h'⟩
  smul_mem' := by
    rintro z A ⟨ξ, hξ, h⟩
    exact ⟨_, ⟨(hξ.1.smul _).add (((smoothField_J k).apply hξ.1).smul _), fun x hx => by
      simp only [hξ.2 x hx, map_zero, smul_zero, add_zero]⟩, h.smul hξ.1 z⟩

/-- **`H¹(S, k, Z) = Ω^{0,1}(S, k) / ∂̄ Γ₀(Z)`** (p. 15). -/
abbrev H1 : Type := Omega01 k ⧸ imDbar k Z

/-- The class of an antilinear field. -/
def H1.mk (A : Omega01 k) : H1 k Z := (imDbar k Z).mkQ A

end H1

lemma H1.mk_eq_zero {k : AlmostComplexStructure E2 M} {Z : Set M} {A : Omega01 k} :
    H1.mk k Z A = 0 ↔ ∃ ξ ∈ Gamma0 Z, IsDbar k ξ A.val :=
  Submodule.Quotient.mk_eq_zero _

/-! ## 5. The action of holomorphic diffeomorphisms -/

/-- `g : (S, k) → (S', k')` is holomorphic. -/
def IsHolDiffeo (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M' ∞) (k : AlmostComplexStructure E2 M)
    (k' : AlmostComplexStructure E2 M') : Prop :=
  ∀ p, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g p).comp (k.J p) =
    (k'.J (g p)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g p)

section Push

variable {g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M' ∞} {k : AlmostComplexStructure E2 M}
  {k' : AlmostComplexStructure E2 M'}

/-- The derivative of a diffeomorphism. -/
def dg (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M' ∞) (p : M) : E2 →L[ℝ] E2 :=
  mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g p

lemma dg_symm_dg (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M' ∞) (p : M) (v : E2) :
    dg g.symm (g p) (dg g p v) = v := by
  have h := mfderiv_comp p (g.symm.contMDiffAt.mdifferentiableAt (by simp))
    (g.contMDiffAt.mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g p)
  have e : (g.symm ∘ g) = id := funext fun x => g.symm_apply_apply x
  rw [e, mfderiv_id] at h
  exact (congrArg (fun L => L v) h).symm

lemma dg_dg_symm (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M' ∞) (y : M') (v : E2) :
    dg g (g.symm y) (dg g.symm y v) = v := dg_symm_dg g.symm y v

lemma dg_trans (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M' ∞)
    (h : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M' M'' ∞) (p : M) (v : E2) :
    dg (g.trans h) p v = dg h (g p) (dg g p v) :=
  congrArg (fun L => L v) (mfderiv_comp p
    (h.contMDiffAt.mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h (g p))
    (g.contMDiffAt.mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g p))

lemma IsHolDiffeo.apply (hg : IsHolDiffeo g k k') (p : M) (v : E2) :
    dg g p (k.J p v) = k'.J (g p) (dg g p v) := congrArg (fun L => L v) (hg p)

lemma IsHolDiffeo.symm (hg : IsHolDiffeo g k k') : IsHolDiffeo g.symm k' k := fun y => by
  refine ContinuousLinearMap.ext fun v => ?_
  change dg g.symm y (k'.J y v) = k.J (g.symm y) (dg g.symm y v)
  have h1 := hg.apply (g.symm y) (dg g.symm y v)
  rw [dg_dg_symm, g.apply_symm_apply] at h1
  rw [← h1]
  have h2 := dg_symm_dg g (g.symm y) (k.J (g.symm y) (dg g.symm y v))
  rwa [g.apply_symm_apply] at h2

lemma IsHolDiffeo.trans {k'' : AlmostComplexStructure E2 M''}
    {h : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M' M'' ∞} (hg : IsHolDiffeo g k k')
    (hh : IsHolDiffeo h k' k'') : IsHolDiffeo (g.trans h) k k'' := fun p =>
  ContinuousLinearMap.ext fun v => by
    change dg (g.trans h) p (k.J p v) = k''.J (h (g p)) (dg (g.trans h) p v)
    rw [dg_trans, dg_trans, hg.apply, hh.apply]

lemma isHolDiffeo_refl (k : AlmostComplexStructure E2 M) :
    IsHolDiffeo (Diffeomorph.refl 𝓘(ℝ, E2) M ∞) k k := fun p =>
  ContinuousLinearMap.ext fun v => by
    have e : dg (Diffeomorph.refl 𝓘(ℝ, E2) M ∞) p = ContinuousLinearMap.id ℝ E2 := mfderiv_id
    change dg (Diffeomorph.refl 𝓘(ℝ, E2) M ∞) p (k.J p v) =
      k.J p (dg (Diffeomorph.refl 𝓘(ℝ, E2) M ∞) p v)
    rw [e]; rfl

/-- `r ↦ Tg ∘ r ∘ Tg⁻¹` on `Ω^{0,1}`. -/
def Omega01.push (hg : IsHolDiffeo g k k') : Omega01 k →ₗ[ℂ] Omega01 k' where
  toFun A := Omega01.mk (pushField g A.val) (A.smooth.push g) fun y v => by
    change dg g (g.symm y) (A.val (g.symm y) (dg g.symm y (k'.J y v))) =
      -k'.J y (dg g (g.symm y) (A.val (g.symm y) (dg g.symm y v)))
    rw [hg.symm.apply, A.anti, map_neg, hg.apply, g.apply_symm_apply]
  map_add' A B := by
    ext1 y v
    exact map_add (dg g (g.symm y)) _ _
  map_smul' z A := by
    ext1 y v
    change dg g (g.symm y) (z.re • A.val (g.symm y) (dg g.symm y v) +
      z.im • k.J (g.symm y) (A.val (g.symm y) (dg g.symm y v))) =
      z.re • dg g (g.symm y) (A.val (g.symm y) (dg g.symm y v)) +
        z.im • k'.J y (dg g (g.symm y) (A.val (g.symm y) (dg g.symm y v)))
    rw [map_add, map_smul, map_smul, hg.apply, g.apply_symm_apply]

lemma Omega01.push_apply (hg : IsHolDiffeo g k k') (A : Omega01 k) (y : M') (v : E2) :
    (Omega01.push hg A).val y v = dg g (g.symm y) (A.val (g.symm y) (dg g.symm y v)) := rfl

/-- A holomorphic chart composed with a holomorphic diffeomorphism. -/
lemma HolChart.compDiffeo {ψ : OpenPartialHomeomorph M' ℂ} (hψ : HolChart k' ψ)
    (hg : IsHolDiffeo g k k') : HolChart k (g.toHomeomorph.toOpenPartialHomeomorph.trans ψ) where
  smooth y hy := by
    have hy' : g y ∈ ψ.source := by simpa using hy
    exact (hψ.smooth _ hy').comp y g.contMDiffAt
  smooth_symm z hz := by
    have hz' : z ∈ ψ.target := by simpa using hz
    exact ContMDiffAt.comp z (g := g.symm) g.symm.contMDiffAt (hψ.smooth_symm z hz')
  holo y hy v := by
    have hy' : g y ∈ ψ.source := by simpa using hy
    have e : ∀ w, dC (g.toHomeomorph.toOpenPartialHomeomorph.trans ψ) y w =
        dC ψ (g y) (dg g y w) := fun w => congrArg (fun L => L w) (mfderiv_comp y
      ((hψ.smooth _ hy').mdifferentiableAt (by simp))
      (g.contMDiffAt.mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y))
    rw [e, e, hg.apply, hψ.holo _ hy']

/-- `∂̄` commutes with holomorphic diffeomorphisms. -/
lemma IsDbar.push (hg : IsHolDiffeo g k k') {ξ : M → E2} (hξ : SmoothVectorField ξ)
    {A : M → E2 →L[ℝ] E2} (h : IsDbar k ξ A) : IsDbar k' (pushVF g ξ) (pushField g A) := by
  intro ψ hψ y hy v
  set φ := g.toHomeomorph.toOpenPartialHomeomorph.trans ψ with hφ
  have hφh : HolChart k φ := hψ.compDiffeo hg
  have hsrc : ∀ q, q ∈ φ.source ↔ g q ∈ ψ.source := fun q => by simp [hφ]
  have hx : g.symm y ∈ φ.source := (hsrc _).2 (by rwa [g.apply_symm_apply])
  have hgd : ∀ p, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g p := fun p =>
    g.contMDiffAt.mdifferentiableAt (by simp)
  have e : ∀ p ∈ φ.source, ∀ w, dC φ p w = dC ψ (g p) (dg g p w) := fun p hp w =>
    congrArg (fun L => L w) (mfderiv_comp p
      ((hψ.smooth _ ((hsrc p).1 hp)).mdifferentiableAt (by simp)) (hgd p))
  have e1 : readVF φ ξ =ᶠ[𝓝 (g.symm y)] readVF ψ (pushVF g ξ) ∘ g := by
    filter_upwards [φ.open_source.mem_nhds hx] with p hp
    change dC φ p (ξ p) = dC ψ (g p) (dg g (g.symm (g p)) (ξ (g.symm (g p))))
    rw [e p hp, g.symm_apply_apply]
  have hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (readVF ψ (pushVF g ξ)) (g (g.symm y)) := by
    rw [g.apply_symm_apply]; exact mdiffAt_readVF hψ (hξ.push g) hy
  have e2 : ∀ w, dC (readVF φ ξ) (g.symm y) w =
      dC (readVF ψ (pushVF g ξ)) y (dg g (g.symm y) w) := fun w => by
    have a := congrArg (fun L => L w) (mfderiv_comp (g.symm y) hf (hgd _))
    rw [dC_congr e1]
    refine a.trans ?_
    change dC (readVF ψ (pushVF g ξ)) (g (g.symm y)) (dg g (g.symm y) w) = _
    rw [g.apply_symm_apply]
  have h1 := h φ hφh _ hx (dg g.symm y v)
  rw [e _ hx, g.apply_symm_apply, e2, e2, hg.apply, g.apply_symm_apply, dg_dg_symm] at h1
  exact h1

variable {Z : Set M} {Z' : Set M'}

/-- **`g ∗ [r] = [Tg ∘ r ∘ Tg⁻¹]`** (p. 16), for a holomorphic `g : (S, k) → (S', k')` with
`g⁻¹(Z') ⊆ Z`. -/
def H1.map (hg : IsHolDiffeo g k k') (hZ : MapsTo g.symm Z' Z) : H1 k Z →ₗ[ℂ] H1 k' Z' :=
  (imDbar k Z).mapQ (imDbar k' Z') (Omega01.push hg) (by
    rintro A ⟨ξ, hξ, h⟩
    refine ⟨pushVF g ξ, ⟨hξ.1.push g, fun y hy => ?_⟩, h.push hg hξ.1⟩
    change dg g (g.symm y) (ξ (g.symm y)) = 0
    rw [hξ.2 _ (hZ hy), map_zero])

lemma H1.map_mk (hg : IsHolDiffeo g k k') (hZ : MapsTo g.symm Z' Z) (A : Omega01 k) :
    H1.map hg hZ (H1.mk k Z A) = H1.mk k' Z' (Omega01.push hg A) := rfl

lemma H1.map_refl (h : IsHolDiffeo (Diffeomorph.refl 𝓘(ℝ, E2) M ∞) k k)
    (hZ : MapsTo (Diffeomorph.refl 𝓘(ℝ, E2) M ∞).symm Z Z) (a : H1 k Z) :
    H1.map h hZ a = a := by
  obtain ⟨A, rfl⟩ := Submodule.mkQ_surjective _ a
  refine congrArg (H1.mk k Z) (Omega01.ext fun y v => ?_)
  have e : ∀ p, dg (Diffeomorph.refl 𝓘(ℝ, E2) M ∞) p = ContinuousLinearMap.id ℝ E2 :=
    fun _ => mfderiv_id
  change dg (Diffeomorph.refl 𝓘(ℝ, E2) M ∞) y (A.val y
    (dg (Diffeomorph.refl 𝓘(ℝ, E2) M ∞) y v)) = A.val y v
  rw [e]; rfl

lemma H1.map_trans {k'' : AlmostComplexStructure E2 M''} {Z'' : Set M''}
    {h : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M' M'' ∞} (hg : IsHolDiffeo g k k')
    (hh : IsHolDiffeo h k' k'') (hZ : MapsTo g.symm Z' Z) (hZ' : MapsTo h.symm Z'' Z')
    (hgh : IsHolDiffeo (g.trans h) k k'') (hZZ : MapsTo (g.trans h).symm Z'' Z) (a : H1 k Z) :
    H1.map hgh hZZ a = H1.map hh hZ' (H1.map hg hZ a) := by
  obtain ⟨A, rfl⟩ := Submodule.mkQ_surjective _ a
  refine congrArg (H1.mk k'' Z'') (Omega01.ext fun y v => ?_)
  rw [Omega01.push_apply, Omega01.push_apply, Omega01.push_apply, dg_trans]
  have e : (g.trans h).symm = h.symm.trans g.symm := rfl
  rw [e, dg_trans]
  change dg h (g (g.symm (h.symm y))) _ = _
  rw [g.apply_symm_apply]
  rfl

/-- The isomorphism of `H¹` induced by a holomorphic diffeomorphism with `g(Z) = Z'`. -/
def H1.equiv (hg : IsHolDiffeo g k k') (hZ : MapsTo g Z Z') (hZ' : MapsTo g.symm Z' Z) :
    H1 k Z ≃ₗ[ℂ] H1 k' Z' :=
  LinearEquiv.ofLinearMap (H1.map hg hZ') (H1.map hg.symm hZ)
    (LinearMap.ext fun a => by
      obtain ⟨A, rfl⟩ := Submodule.mkQ_surjective _ a
      refine congrArg (H1.mk k' Z') (Omega01.ext fun y v => ?_)
      change dg g (g.symm y) (dg g.symm (g (g.symm y)) (A.val (g (g.symm y))
        (dg g (g.symm y) (dg g.symm y v)))) = A.val y v
      rw [g.apply_symm_apply, dg_dg_symm, dg_dg_symm])
    (LinearMap.ext fun a => by
      obtain ⟨A, rfl⟩ := Submodule.mkQ_surjective _ a
      refine congrArg (H1.mk k Z) (Omega01.ext fun y v => ?_)
      change dg g.symm (g y) (dg g (g.symm (g y)) (A.val (g.symm (g y))
        (dg g.symm (g y) (dg g y v)))) = A.val y v
      rw [g.symm_apply_apply, dg_symm_dg, dg_symm_dg])

end Push

end GWMemoir.General
