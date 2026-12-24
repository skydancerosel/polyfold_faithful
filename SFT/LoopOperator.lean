import SFT.LoopDerivative
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# The operator `-J₀ (d/dt - B(t))` on `L²(S¹, F)`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Lemma 18.14 (3) and the discussion of the
spectrum after Remark 18.20, for an arbitrary loop `B : S¹ → L(F)` of linear maps for which `J₀ B(t)` is
symmetric.

## Main definitions

* `ComplexStr F`: a complex structure `J₀` on `F` which is skew for the inner product.
* **`loopOp J B`**: the unbounded operator `h ↦ -J₀ (h' - B h)` in `L²(S¹, F)` with domain
  `H¹(S¹, F)`.
* `specSet L`: the spectrum, the `μ ∈ ℝ` for which `L - μ : D(L) → L²` is not bijective.

## Main results

* `loopOp_symm`: symmetry; **`isSelfAdjoint_loopOp`**.
* **`exists_compact_resolvent`**: for `μ ∉ σ(L)` the inverse of `L - μ` is a compact operator.
* `mem_specSet_iff`: `σ(L)` consists of eigenvalues, with smooth eigenfunctions
  `u' = (B + μ J₀) u`.
* **`finite_specSet`**: `σ(L) ∩ [-a, a]` is finite.
* **`exists_gap`**: if `0 ∉ σ(L)` there is `δ > 0` with `σ(L) ∩ [-δ, δ] = ∅`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Module
open scoped RealInnerProductSpace ENNReal

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable (F) in
/-- A complex structure on `F`, skew for the inner product (equivalently, isometric). -/
structure ComplexStr where
  /-- the map `J₀` -/
  J : F →L[ℝ] F
  sq : ∀ v, J (J v) = -v
  skew : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫

/-! ### Multiplication by a loop of linear maps -/

section Mul

/-- `h ↦ B h`, `(B h)(t) = B(t) h(t)`, on `L²(S¹, F)`. -/
def mulOp (B : C(S¹, F →L[ℝ] F)) : L2 F →L[ℝ] L2 F :=
  (ContinuousLinearMap.id ℝ (F →L[ℝ] F)).holderL volume ∞ 2 2
    (ContinuousMap.toLp ∞ (volume : Measure S¹) ℝ B)

theorem coeFn_mulOp (B : C(S¹, F →L[ℝ] F)) (h : L2 F) :
    (mulOp B h : S¹ → F) =ᵐ[volume] fun x => B x (h x) := by
  have h1 := (ContinuousLinearMap.id ℝ (F →L[ℝ] F)).coeFn_holder (r := 2)
    (ContinuousMap.toLp ∞ (volume : Measure S¹) ℝ B) h
  filter_upwards [h1, ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℝ) (volume : Measure S¹) B] with x h2 h3
  refine h2.trans ?_
  rw [h3]; rfl

/-- `(B u)(t) = B(t) u(t)` for continuous `u`. -/
def mulC (B : C(S¹, F →L[ℝ] F)) (u : C(S¹, F)) : C(S¹, F) :=
  ⟨fun x => B x (u x), B.continuous.clm_apply u.continuous⟩

theorem mulOp_toL2 (B : C(S¹, F →L[ℝ] F)) (u : C(S¹, F)) :
    mulOp B (toL2 F u) = toL2 F (mulC B u) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulOp B (toL2 F u), coeFn_toL2 u, coeFn_toL2 (mulC B u)] with x h1 h2 h3
  rw [h1, h2, h3]; rfl

theorem mulOp_add (B C : C(S¹, F →L[ℝ] F)) : mulOp (B + C) = mulOp B + mulOp C := by
  ext1 h
  refine Lp.ext ?_
  filter_upwards [coeFn_mulOp (B + C) h, coeFn_mulOp B h, coeFn_mulOp C h,
    Lp.coeFn_add (mulOp B h) (mulOp C h)] with x h1 h2 h3 h4
  rw [h1]
  refine Eq.trans ?_ h4.symm
  rw [Pi.add_apply, h2, h3]; rfl

theorem mulOp_smul (c : ℝ) (B : C(S¹, F →L[ℝ] F)) : mulOp (c • B) = c • mulOp B := by
  ext1 h
  refine Lp.ext ?_
  filter_upwards [coeFn_mulOp (c • B) h, coeFn_mulOp B h, Lp.coeFn_smul c (mulOp B h)]
    with x h1 h2 h3
  rw [h1]
  refine Eq.trans ?_ h3.symm
  rw [Pi.smul_apply, h2]; rfl

/-- The product of multiplication operators. -/
theorem mulOp_comp (B C : C(S¹, F →L[ℝ] F)) (h : L2 F) :
    mulOp B (mulOp C h) = mulOp ⟨fun x => (B x).comp (C x), B.continuous.clm_comp C.continuous⟩ h := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulOp B (mulOp C h), coeFn_mulOp C h, coeFn_mulOp
    ⟨fun x => (B x).comp (C x), B.continuous.clm_comp C.continuous⟩ h] with x h1 h2 h3
  rw [h1, h2, h3]; rfl

theorem mulOp_eq_of {B : C(S¹, F →L[ℝ] F)} (hB : ∀ x v, B x v = v) (h : L2 F) : mulOp B h = h := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulOp B h] with x h1
  rw [h1, hB]

/-- Pointwise identities pass to `L²`. -/
theorem inner_mulOp {B C : C(S¹, F →L[ℝ] F)} (hBC : ∀ x u v, ⟪B x u, v⟫ = ⟪u, C x v⟫) (h k : L2 F) :
    ⟪mulOp B h, k⟫ = ⟪h, mulOp C k⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulOp B h, coeFn_mulOp C k] with x h1 h2
  rw [h1, h2, hBC]

/-- The constant loop. -/
def constLoop (A : F →L[ℝ] F) : C(S¹, F →L[ℝ] F) := ContinuousMap.const _ A

end Mul

/-! ### The operator -/

variable (J : ComplexStr F) (B : C(S¹, F →L[ℝ] F))

/-- `h ↦ J₀ h` on `L²(S¹, F)`. -/
def ComplexStr.op : L2 F →L[ℝ] L2 F := mulOp (constLoop J.J)

theorem ComplexStr.op_op (h : L2 F) : J.op (J.op h) = -h := by
  have h1 : J.op (J.op h) = mulOp (constLoop (-ContinuousLinearMap.id ℝ F)) h := by
    rw [ComplexStr.op, mulOp_comp]
    congr 2
    ext x v; exact J.sq v
  rw [h1]
  have h2 : constLoop (-ContinuousLinearMap.id ℝ F) =
      (-1 : ℝ) • constLoop (ContinuousLinearMap.id ℝ F) := by
    ext x v; change -v = (-1 : ℝ) • v; rw [neg_one_smul]
  rw [h2, mulOp_smul, _root_.smul_apply, mulOp_eq_of (B := constLoop (ContinuousLinearMap.id ℝ F))
    fun _ _ => rfl, neg_one_smul]

theorem ComplexStr.inner_op (h k : L2 F) : ⟪J.op h, k⟫ = -⟪h, J.op k⟫ := by
  have h1 : ⟪J.op h, k⟫ = ⟪h, mulOp (constLoop (-J.J)) k⟫ :=
    inner_mulOp (fun x u v => by
      change ⟪J.J u, v⟫ = ⟪u, -J.J v⟫
      rw [J.skew, inner_neg_right]) h k
  have h2 : constLoop (-J.J) = (-1 : ℝ) • constLoop J.J := by
    ext x v; change -J.J v = (-1 : ℝ) • J.J v; rw [neg_one_smul]
  rw [h1, h2, mulOp_smul, _root_.smul_apply, neg_one_smul, inner_neg_right]; rfl

/-- **The operator `h ↦ -J₀ (h' - B h)`** in `L²(S¹, F)` with domain `H¹(S¹, F)`
(Lemma 18.14 (3), formula (43)). -/
def loopOp : L2 F →ₗ.[ℝ] L2 F where
  domain := H1 F
  toFun := -(J.op.toLinearMap.comp (derivH1 - (mulOp B).toLinearMap.comp (H1 F).subtype))

theorem loopOp_apply (h : (loopOp J B).domain) :
    loopOp J B h = -J.op (derivH1 h - mulOp B (h : L2 F)) := rfl

variable {J B}

/-- `J₀ B(t)` is symmetric for every `t` (Lemma 18.14 (2)). -/
def IsSymmLoop (J : ComplexStr F) (B : C(S¹, F →L[ℝ] F)) : Prop :=
  ∀ x u v, ⟪J.J (B x u), v⟫ = ⟪u, J.J (B x v)⟫

/-- **The operator is symmetric.** -/
theorem loopOp_symm (hB : IsSymmLoop J B) (h k : (loopOp J B).domain) :
    ⟪loopOp J B h, (k : L2 F)⟫ = ⟪(h : L2 F), loopOp J B k⟫ := by
  obtain ⟨u, hu, hu'⟩ := H1.exists_rep h
  obtain ⟨v, hv, hv'⟩ := H1.exists_rep k
  -- `J₀ v` has derivative `J₀ v'`
  have hJv : IsDeriv (mulC (constLoop J.J) v) (J.op (derivH1 k)) := isDeriv_iff.2 fun s t hst ht => by
    have h1 := isDeriv_iff.1 hv' s t hst ht
    have h2 : primL hst ht (J.op (derivH1 k)) = J.J (primL hst ht (derivH1 k)) := by
      rw [primL_apply, primL_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _
        ((derivH1 k).intervalIntegrable s t)]
      refine intervalIntegral.integral_congr_ae ?_
      have h3 := ae_comp_coe (p := fun x => (J.op (derivH1 k) : S¹ → F) x = J.J (derivH1 k x))
        (coeFn_mulOp (constLoop J.J) (derivH1 k))
      filter_upwards [h3] with r hr _
      exact hr
    rw [h2, ← h1, map_sub]; rfl
  have h1 := hu'.inner_add hJv
  rw [← mulOp_toL2, hv, hu] at h1
  change ⟪derivH1 h, J.op (k : L2 F)⟫ + ⟪(h : L2 F), J.op (derivH1 k)⟫ = 0 at h1
  have h2 : ⟪J.op (mulOp B (h : L2 F)), (k : L2 F)⟫ = ⟪(h : L2 F), J.op (mulOp B (k : L2 F))⟫ := by
    rw [ComplexStr.op, mulOp_comp, mulOp_comp]
    exact inner_mulOp (fun x u v => hB x u v) _ _
  rw [loopOp_apply, loopOp_apply, inner_neg_left, inner_neg_right, map_sub, map_sub, inner_sub_left,
    inner_sub_right, h2, J.inner_op]
  linarith

/-! ### The equation `(L - μ) h = f` -/

/-- **The spectrum** (over `ℝ`): the `μ` for which `L - μ : D(L) → X` is not bijective. -/
def specSet {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (L : X →ₗ.[ℝ] X) : Set ℝ :=
  {μ | ¬ Bijective fun h : L.domain => L h - μ • (h : X)}

/-- `h ↦ solveOp ((1 + B + μ J₀) h)`. -/
def pertOp (J : ComplexStr F) (B : C(S¹, F →L[ℝ] F)) (μ : ℝ) : L2 F →L[ℝ] L2 F :=
  ((toL2 F).comp solveOp).comp (ContinuousLinearMap.id ℝ (L2 F) + mulOp B + μ • J.op)

theorem isCompactOperator_pertOp (μ : ℝ) : IsCompactOperator (pertOp J B μ) :=
  (isCompactOperator_solveOp.clm_comp (toL2 F)).comp_clm _

/-- `(L - μ) h = f` if and only if `h = pertOp h + solveOp (J₀ f)`. -/
theorem loopOp_sub_eq_iff {μ : ℝ} {h : (loopOp J B).domain} {f : L2 F} :
    loopOp J B h - μ • (h : L2 F) = f ↔
      derivH1 h = mulOp B (h : L2 F) + μ • J.op (h : L2 F) + J.op f := by
  rw [loopOp_apply]
  constructor
  · intro h1
    have h2 := congrArg J.op h1
    rw [map_sub, map_neg, J.op_op, map_smul] at h2
    rw [← h2]; abel
  · intro h1
    rw [h1]
    have : mulOp B (h : L2 F) + μ • J.op (h : L2 F) + J.op f - mulOp B (h : L2 F) =
        μ • J.op (h : L2 F) + J.op f := by abel
    rw [this, map_add, map_smul, J.op_op, J.op_op, smul_neg]; abel

theorem eq_pertOp_of {μ : ℝ} {h : (loopOp J B).domain} {f : L2 F}
    (h1 : loopOp J B h - μ • (h : L2 F) = f) :
    (h : L2 F) = pertOp J B μ h + toL2 F (solveOp (J.op f)) := by
  obtain ⟨u, hu, hu'⟩ := H1.exists_rep h
  have h2 := solveOp_of_isDeriv hu'
  rw [loopOp_sub_eq_iff.1 h1, hu] at h2
  change _ = toL2 F (solveOp ((h : L2 F) + mulOp B (h : L2 F) + μ • J.op (h : L2 F))) + _
  rw [← map_add, ← map_add]
  have h3 : (h : L2 F) + mulOp B (h : L2 F) + μ • J.op (h : L2 F) + J.op f =
      mulOp B (h : L2 F) + μ • J.op (h : L2 F) + J.op f + (h : L2 F) := by abel
  rw [h3, h2, hu]

/-- A solution of the integral equation lies in the domain and solves `(L - μ) h = f`. -/
theorem of_eq_pertOp {μ : ℝ} {h f : L2 F}
    (h1 : h = pertOp J B μ h + toL2 F (solveOp (J.op f))) :
    ∃ hh : h ∈ (loopOp J B).domain, loopOp J B ⟨h, hh⟩ - μ • h = f := by
  set u := solveOp ((h + mulOp B h + μ • J.op h) + J.op f) with hu
  have h2 : h = toL2 F u := by
    rw [hu, map_add, map_add]; exact h1
  have h3 := isDeriv_solveOp ((h + mulOp B h + μ • J.op h) + J.op f)
  rw [← hu, ← h2] at h3
  have hh : h ∈ (loopOp J B).domain := ⟨u, _, h3, h2.symm⟩
  refine ⟨hh, loopOp_sub_eq_iff.2 ?_⟩
  refine (derivH1_eq h3 (k := ⟨h, hh⟩) h2).trans ?_
  change _ = mulOp B h + μ • J.op h + J.op f
  abel

/-- If `L - μ` is injective, `1 - pertOp` is invertible. -/
theorem isUnit_of_injective {μ : ℝ}
    (hinj : ∀ h : (loopOp J B).domain, loopOp J B h - μ • (h : L2 F) = 0 → h = 0) :
    IsUnit (1 - pertOp J B μ) := by
  have h1 := ((isCompactOperator_pertOp (J := J) (B := B) μ).hasEigenvalue_or_mem_resolventSet
    one_ne_zero).resolve_left fun hev => by
      obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
      have hv1 : pertOp J B μ v = (1 : ℝ) • v := hv.apply_eq_smul
      rw [one_smul] at hv1
      obtain ⟨hh, h2⟩ := of_eq_pertOp (J := J) (B := B) (μ := μ) (h := v) (f := 0) (by
        rw [map_zero, map_zero, map_zero, add_zero, hv1])
      exact hv.2 (congrArg Subtype.val (hinj ⟨v, hh⟩ h2))
  have h2 := spectrum.mem_resolventSet_iff.1 h1
  rwa [map_one] at h2

theorem injective_of_not_mem_specSet {μ : ℝ} (hμ : μ ∉ specSet (loopOp J B))
    (h : (loopOp J B).domain) (h0 : loopOp J B h - μ • (h : L2 F) = 0) : h = 0 := by
  refine (not_not.1 hμ).1 ?_
  change _ = loopOp J B 0 - μ • ((0 : (loopOp J B).domain) : L2 F)
  rw [LinearPMap.map_zero]
  simpa using h0

/-- **Fredholm alternative**: `μ ∈ σ(L)` if and only if `μ` is an eigenvalue. -/
theorem mem_specSet_iff_eigen {μ : ℝ} : μ ∈ specSet (loopOp J B) ↔
    ∃ h : (loopOp J B).domain, h ≠ 0 ∧ loopOp J B h = μ • (h : L2 F) := by
  constructor
  · intro hμ
    by_contra hne
    push Not at hne
    refine hμ ?_
    have hinj : ∀ h : (loopOp J B).domain, loopOp J B h - μ • (h : L2 F) = 0 → h = 0 := fun h h0 => by
      by_contra h1; exact hne h h1 (sub_eq_zero.1 h0)
    refine ⟨fun h k hhk => sub_eq_zero.1 (hinj _ ?_), fun f => ?_⟩
    · have h1 : loopOp J B h - μ • (h : L2 F) = loopOp J B k - μ • (k : L2 F) := hhk
      rw [LinearPMap.map_sub, Submodule.coe_sub, smul_sub,
        ← sub_eq_zero.2 h1]; abel
    · obtain ⟨U, hU⟩ := isUnit_of_injective hinj
      have h1 : (1 - pertOp J B μ) ((U⁻¹ : (L2 F →L[ℝ] L2 F)ˣ).1 (toL2 F (solveOp (J.op f)))) =
          toL2 F (solveOp (J.op f)) := by
        rw [← hU]
        exact congrArg (fun A : L2 F →L[ℝ] L2 F => A (toL2 F (solveOp (J.op f)))) U.mul_inv
      rw [_root_.sub_apply, one_apply_eq_self, sub_eq_iff_eq_add] at h1
      obtain ⟨hh, h2⟩ := of_eq_pertOp (h1.trans (add_comm _ _))
      exact ⟨⟨_, hh⟩, h2⟩
  · rintro ⟨h, h0, h1⟩ hμ
    exact h0 (injective_of_not_mem_specSet (fun hc => hc hμ) h (sub_eq_zero.2 h1))

/-- **For `μ ∉ σ(L)` the resolvent `(L - μ)⁻¹` is a compact operator** (Lemma 18.14 (3)). -/
theorem exists_compact_resolvent {μ : ℝ} (hμ : μ ∉ specSet (loopOp J B)) :
    ∃ R : L2 F →L[ℝ] L2 F, IsCompactOperator R ∧
      (∀ f, ∃ hf : R f ∈ (loopOp J B).domain, loopOp J B ⟨R f, hf⟩ - μ • R f = f) ∧
      ∀ h : (loopOp J B).domain, R (loopOp J B h - μ • (h : L2 F)) = h := by
  have hinj := injective_of_not_mem_specSet hμ
  obtain ⟨U, hU⟩ := isUnit_of_injective hinj
  let R : L2 F →L[ℝ] L2 F := (U⁻¹ : (L2 F →L[ℝ] L2 F)ˣ).1.comp (((toL2 F).comp solveOp).comp J.op)
  have hR : ∀ f, ∃ hf : R f ∈ (loopOp J B).domain, loopOp J B ⟨R f, hf⟩ - μ • R f = f := fun f => by
    have h1 : (1 - pertOp J B μ) (R f) = toL2 F (solveOp (J.op f)) := by
      rw [← hU]
      exact congrArg (fun A : L2 F →L[ℝ] L2 F => A (toL2 F (solveOp (J.op f)))) U.mul_inv
    rw [_root_.sub_apply, one_apply_eq_self, sub_eq_iff_eq_add] at h1
    exact of_eq_pertOp (h1.trans (add_comm _ _))
  refine ⟨R, ?_, hR, fun h => ?_⟩
  · exact ((isCompactOperator_solveOp.clm_comp (toL2 F)).comp_clm J.op).clm_comp
      (U⁻¹ : (L2 F →L[ℝ] L2 F)ˣ).1
  · obtain ⟨hf, h1⟩ := hR (loopOp J B h - μ • (h : L2 F))
    have h2 := (not_not.1 hμ).1 (a₁ := ⟨_, hf⟩) (a₂ := h) h1
    exact congrArg Subtype.val h2

/-! ### Discreteness of the spectrum -/

/-- Eigenvectors for different eigenvalues are orthogonal. -/
theorem inner_eq_zero_of_eigen (hB : IsSymmLoop J B) {μ ν : ℝ} (hμν : μ ≠ ν)
    {h k : (loopOp J B).domain} (hh : loopOp J B h = μ • (h : L2 F))
    (hk : loopOp J B k = ν • (k : L2 F)) : ⟪(h : L2 F), (k : L2 F)⟫ = 0 := by
  have h1 := loopOp_symm hB h k
  rw [hh, hk, real_inner_smul_left, real_inner_smul_right] at h1
  have : (μ - ν) * ⟪(h : L2 F), (k : L2 F)⟫ = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hμν)

/-- **`σ(L) ∩ [-a, a]` is finite.** -/
theorem finite_specSet (hB : IsSymmLoop J B) (a : ℝ) :
    (specSet (loopOp J B) ∩ Icc (-a) a).Finite := by
  -- a normalized eigenvector for each point
  have hex : ∀ μ : ↥(specSet (loopOp J B) ∩ Icc (-a) a), ∃ v : (loopOp J B).domain,
      ‖(v : L2 F)‖ = 1 ∧ loopOp J B v = (μ : ℝ) • (v : L2 F) := fun μ => by
    obtain ⟨h, h0, h1⟩ := mem_specSet_iff_eigen.1 μ.2.1
    have hn : ‖(h : L2 F)‖ ≠ 0 := norm_ne_zero_iff.2 fun h' => h0 (Subtype.ext h')
    refine ⟨‖(h : L2 F)‖⁻¹ • h, ?_, ?_⟩
    · rw [Submodule.coe_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · rw [LinearPMap.map_smul, h1, Submodule.coe_smul, smul_comm]
  choose v hv1 hv2 using hex
  -- they lie in a compact set
  obtain ⟨K, hK, hKb⟩ := (isCompactOperator_solveOp.clm_comp (toL2 F)).image_closedBall_subset_compact
    (f := ((toL2 F).comp (solveOp (F := F))).toLinearMap) (1 + ‖mulOp B‖ + |a| * ‖J.op‖)
  have hvK : ∀ μ, (v μ : L2 F) ∈ K := fun μ => by
    refine hKb ⟨(v μ : L2 F) + mulOp B (v μ : L2 F) + (μ : ℝ) • J.op (v μ : L2 F), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      have hμa : |(μ : ℝ)| ≤ |a| := (abs_le.2 μ.2.2).trans (le_abs_self a)
      have h1 := (mulOp B).le_opNorm (v μ : L2 F)
      have h2 := J.op.le_opNorm (v μ : L2 F)
      rw [hv1, mul_one] at h1 h2
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (hv1 μ).le h1)) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hμa h2 (norm_nonneg _) (abs_nonneg _)
    · have h1 := eq_pertOp_of (f := 0) (sub_eq_zero.2 (hv2 μ))
      rw [map_zero, map_zero, map_zero, add_zero] at h1
      exact h1.symm
  -- they are separated
  have hsep : ∀ μ ν, μ ≠ ν → 1 ≤ dist (v μ : L2 F) (v ν : L2 F) := fun μ ν hμν => by
    have h1 := inner_eq_zero_of_eigen hB (fun h => hμν (Subtype.ext h)) (hv2 μ) (hv2 ν)
    have h2 := norm_sub_sq_real (v μ : L2 F) (v ν : L2 F)
    rw [h1, hv1, hv1] at h2
    rw [dist_eq_norm]
    nlinarith [norm_nonneg ((v μ : L2 F) - (v ν : L2 F))]
  obtain ⟨t, -, htf, htK⟩ := hK.finite_cover_balls (e := 1 / 2) (by norm_num)
  have hc : ∀ μ, ∃ c ∈ t, dist (v μ : L2 F) c < 1 / 2 := fun μ => by
    obtain ⟨c, hc, hcμ⟩ := mem_iUnion₂.1 (htK (hvK μ)); exact ⟨c, hc, hcμ⟩
  choose c hct hcd using hc
  have hcinj : Injective c := fun μ ν hμν => by
    by_contra hne
    have h1 := hsep μ ν hne
    have h2 := dist_triangle_right (v μ : L2 F) (v ν : L2 F) (c μ)
    have h3 := hcd μ
    have h4 := hcd ν
    rw [← hμν] at h4
    linarith
  have : Finite ↥(specSet (loopOp J B) ∩ Icc (-a) a) :=
    @Finite.of_injective _ _ htf.to_subtype (fun μ => (⟨c μ, hct μ⟩ : t)) fun μ ν h =>
      hcinj (congrArg Subtype.val h)
  exact Set.toFinite _

/-- There are real numbers outside the spectrum; arbitrarily close to `0`. -/
theorem exists_not_mem_specSet (hB : IsSymmLoop J B) : ∃ μ, μ ∉ specSet (loopOp J B) := by
  by_contra h
  push Not at h
  have h1 := finite_specSet hB 1
  rw [show specSet (loopOp J B) = univ from eq_univ_of_forall h, univ_inter] at h1
  exact (Icc_infinite (by norm_num : (-1 : ℝ) < 1)) h1

/-- **The operator `-J₀(d/dt - B)` with domain `H¹` is self-adjoint in `L²`** (Lemma 18.14 (3)). -/
theorem isSelfAdjoint_loopOp (hB : IsSymmLoop J B) : IsSelfAdjoint (loopOp J B) := by
  obtain ⟨μ, hμ⟩ := exists_not_mem_specSet hB
  have hbij := not_not.1 hμ
  -- the domain is dense
  have hd : Dense ((loopOp J B).domain : Set (L2 F)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro f hf
    obtain ⟨u, hu⟩ := hbij.2 f
    have h1 : ∀ v : (loopOp J B).domain, ⟪(u : L2 F), loopOp J B v - μ • (v : L2 F)⟫ = 0 := fun v => by
      rw [inner_sub_right, real_inner_smul_right, ← loopOp_symm hB, ← real_inner_smul_left,
        ← inner_sub_left]
      rw [show loopOp J B u - μ • (u : L2 F) = f from hu, real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 hf v v.2
    obtain ⟨w, hw⟩ := hbij.2 (u : L2 F)
    have h2 := h1 w
    rw [show loopOp J B w - μ • (w : L2 F) = u from hw, inner_self_eq_zero] at h2
    rw [← hu]
    have h3 : u = 0 := Subtype.ext h2
    change loopOp J B u - μ • (u : L2 F) = 0
    rw [h3, LinearPMap.map_zero]; simp
  rw [LinearPMap.isSelfAdjoint_def]
  have hle : loopOp J B ≤ LinearPMap.adjoint (loopOp J B) :=
    LinearPMap.IsFormalAdjoint.le_adjoint hd fun x y => loopOp_symm hB x y
  refine le_antisymm ?_ hle
  have hdom : (LinearPMap.adjoint (loopOp J B)).domain ≤ (loopOp J B).domain := fun y hy => by
    let y' : (LinearPMap.adjoint (loopOp J B)).domain := ⟨y, hy⟩
    obtain ⟨z, hz⟩ := hbij.2 (LinearPMap.adjoint (loopOp J B) y' - μ • y)
    obtain ⟨x, hx⟩ := hbij.2 (y - z)
    have h1 := LinearPMap.adjoint_isFormalAdjoint hd y' x
    have h2 := loopOp_symm hB z x
    have h3 : ⟪y - (z : L2 F), loopOp J B x - μ • (x : L2 F)⟫ = 0 := by
      have h4 : ⟪loopOp J B z - μ • (z : L2 F), (x : L2 F)⟫ =
          ⟪LinearPMap.adjoint (loopOp J B) y' - μ • y, (x : L2 F)⟫ := by
        rw [show loopOp J B z - μ • (z : L2 F) = _ from hz]
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, h1, h2] at h4
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right]
      change ⟪(z : L2 F), loopOp J B x⟫ - μ * _ = ⟪y, loopOp J B x⟫ - μ * _ at h4
      linarith
    rw [show loopOp J B x - μ • (x : L2 F) = y - z from hx, inner_self_eq_zero, sub_eq_zero] at h3
    rw [h3]; exact z.2
  refine ⟨hdom, fun x y hxy => ?_⟩
  have h1 : (x : L2 F) ∈ (loopOp J B).domain := hdom x.2
  have h2 := hle.2 (x := y) (y := x) hxy.symm
  exact h2.symm

/-! ### The gap around `0` -/

/-- **Spectral gap**: if `0 ∉ σ(L)` there is `δ > 0` with `σ(L) ∩ [-δ, δ] = ∅`; `δ` can be taken
smaller than any given positive number. -/
theorem exists_gap (hB : IsSymmLoop J B) (h0 : (0 : ℝ) ∉ specSet (loopOp J B)) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) : ∃ δ, 0 < δ ∧ δ < δ₀ ∧ specSet (loopOp J B) ∩ Icc (-δ) δ = ∅ := by
  have hfin := finite_specSet hB 1
  have hopen : (specSet (loopOp J B) ∩ Icc (-1) 1)ᶜ ∈ 𝓝 (0 : ℝ) :=
    hfin.isClosed.isOpen_compl.mem_nhds fun h => h0 h.1
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hopen
  refine ⟨min (min (ε / 2) 1) (δ₀ / 2), by positivity,
    (min_le_right _ _).trans_lt (by linarith), ?_⟩
  refine eq_empty_of_forall_notMem fun μ hμ => ?_
  have h1 : min (min (ε / 2) 1) (δ₀ / 2) ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : min (min (ε / 2) 1) (δ₀ / 2) ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  refine hball (a := μ) ?_ ⟨hμ.1, by linarith [hμ.2.1], by linarith [hμ.2.2]⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith [hμ.2.1, hμ.2.2]

/-- The spectrum is closed. -/
theorem isClosed_specSet (hB : IsSymmLoop J B) : IsClosed (specSet (loopOp J B)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hfin := finite_specSet hB (|x| + 1)
  have hopen : (specSet (loopOp J B) ∩ Icc (-(|x| + 1)) (|x| + 1))ᶜ ∈ 𝓝 x :=
    hfin.isClosed.isOpen_compl.mem_nhds fun h => hx h.1
  have h1 : Icc (-(|x| + 1)) (|x| + 1) ∈ 𝓝 x :=
    Icc_mem_nhds (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])
  filter_upwards [hopen, h1] with y hy hy1 hy2
  exact hy ⟨hy2, hy1⟩

/-- **The eigenfunctions**: `μ ∈ σ(L)` if and only if `u' = (B + μ J₀) u` has a solution `u ≠ 0` on
`S¹`. -/
theorem mem_specSet_iff {μ : ℝ} : μ ∈ specSet (loopOp J B) ↔ ∃ u : C(S¹, F), u ≠ 0 ∧
    ∀ t : ℝ, HasDerivAt (fun t : ℝ => u (t : S¹)) (B t (u (t : S¹)) + μ • J.J (u (t : S¹))) t := by
  have key : ∀ u : C(S¹, F), mulOp B (toL2 F u) + μ • J.op (toL2 F u) =
      toL2 F (mulC B u + μ • mulC (constLoop J.J) u) := fun u => by
    rw [ComplexStr.op, mulOp_toL2, mulOp_toL2, map_add, map_smul]
  rw [mem_specSet_iff_eigen]
  constructor
  · rintro ⟨h, h0, h1⟩
    obtain ⟨u, hu, hu'⟩ := H1.exists_rep h
    have h2 := loopOp_sub_eq_iff.1 (sub_eq_zero.2 h1)
    rw [map_zero, add_zero, ← hu, key] at h2
    rw [h2] at hu'
    refine ⟨u, fun h3 => h0 (Subtype.ext ?_), fun t => isDeriv_toL2_iff.1 hu' t⟩
    rw [← hu, h3, map_zero]; rfl
  · rintro ⟨u, h0, h1⟩
    have h2 : IsDeriv u (toL2 F (mulC B u + μ • mulC (constLoop J.J) u)) :=
      isDeriv_toL2_iff.2 fun t => h1 t
    refine ⟨⟨toL2 F u, h2.mem_H1⟩, fun h3 => h0 (toL2_injective ?_), ?_⟩
    · rw [map_zero]; exact congrArg Subtype.val h3
    · refine sub_eq_zero.1 (loopOp_sub_eq_iff.2 ?_)
      rw [map_zero, add_zero]
      exact (derivH1_eq h2 rfl).trans (key u).symm

end SFT
