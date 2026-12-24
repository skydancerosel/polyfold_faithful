import SFT.LoopOperator
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# The operator `A = -J d/dt - S(t)` on `L²(S¹, V)`: eigenbasis and gap

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Lemma 18.14 (3), Definition 18.15 and the discussion
after Remark 18.20; *Polyfold and SFT Notes II*, Theorem G.4, where this operator is called `L_A`.

`V` is a finite-dimensional real inner product space, `J` a complex structure on `V` which is skew for the inner
product, and `S : S¹ → L(V)` a continuous loop of symmetric maps; `S¹ = ℝ/ℤ`.  The operator is `loopOp J B` of
`SFT.LoopOperator` with `B = J S`; there it is shown to be self-adjoint with compact resolvent.

## Main definitions

* **`asymOp J S`**: `h ↦ -J h' - S h` with domain `H¹(S¹, V)`.
* `EigenBasis J S`: a Hilbert basis of `L²(S¹, V)` of eigenvectors `e_i`, `A e_i = λ_i e_i`, given by continuous
  loops which satisfy the equation at every point, with `|λ_i| → ∞`.

## Main results

* `isSelfAdjoint_asymOp`, `exists_compact_resolvent_asymOp`.
* **`exists_eigenBasis`**: an eigenbasis exists; `EigenBasis.mem_specSet_iff`: the `λ_i` are the spectrum;
  `EigenBasis.countable`; **`IsEigenLoop.contDiff`**: for smooth `S` the eigenfunctions are smooth.
* `EigenBasis.inner_asymOp`: `⟨e_i, A h⟩ = λ_i ⟨e_i, h⟩`.
* **`EigenBasis.gap`**, **`gap_loop`**: if `c ≤ |λ|` for all `λ ∈ σ(A)`, then `c ‖h‖ ≤ ‖A h‖`, and
  `c² ∫₀¹ |w|² ≤ ∫₀¹ |J w' + S w|²` for periodic `C¹` maps `w`.
* `exists_pos_gap`: such a `c > 0` exists when `0 ∉ σ(A)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Module
open scoped RealInnerProductSpace ENNReal ContDiff

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

universe v

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The operator -/

/-- `S(t)` is symmetric for every `t`. -/
def IsSymm (S : C(S¹, V →L[ℝ] V)) : Prop := ∀ x u v, ⟪S x u, v⟫ = ⟪u, S x v⟫

/-- The loop `t ↦ J S(t)`. -/
def jLoop (J : ComplexStr V) (S : C(S¹, V →L[ℝ] V)) : C(S¹, V →L[ℝ] V) :=
  ⟨fun x => J.J.comp (S x), continuous_const.clm_comp S.continuous⟩

/-- **`A = -J d/dt - S(t)`** in `L²(S¹, V)` with domain `H¹(S¹, V)`. -/
def asymOp (J : ComplexStr V) (S : C(S¹, V →L[ℝ] V)) : L2 V →ₗ.[ℝ] L2 V := loopOp J (jLoop J S)

variable {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}

theorem asymOp_apply (h : (asymOp J S).domain) :
    asymOp J S h = -J.op (derivH1 h) - mulOp S (h : L2 V) := by
  have h1 : J.op (mulOp (jLoop J S) (h : L2 V)) = -mulOp S (h : L2 V) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_mulOp (constLoop J.J) (mulOp (jLoop J S) (h : L2 V)),
      coeFn_mulOp (jLoop J S) (h : L2 V), coeFn_mulOp S (h : L2 V),
      Lp.coeFn_neg (mulOp S (h : L2 V))] with x h1 h2 h3 h4
    rw [ComplexStr.op, h1, h2, h4, Pi.neg_apply, h3]
    exact J.sq _
  refine (loopOp_apply J (jLoop J S) h).trans ?_
  rw [map_sub, h1]; abel

theorem isSymmLoop_jLoop (hS : IsSymm S) : IsSymmLoop J (jLoop J S) := fun x u v => by
  change ⟪J.J (J.J (S x u)), v⟫ = ⟪u, J.J (J.J (S x v))⟫
  rw [J.sq, J.sq, inner_neg_left, inner_neg_right, hS]

/-- **`A` is self-adjoint.** -/
theorem isSelfAdjoint_asymOp (hS : IsSymm S) : IsSelfAdjoint (asymOp J S) :=
  isSelfAdjoint_loopOp (isSymmLoop_jLoop hS)

/-- **`A` has compact resolvent.** -/
theorem exists_compact_resolvent_asymOp {μ : ℝ} (hμ : μ ∉ specSet (asymOp J S)) :
    ∃ R : L2 V →L[ℝ] L2 V, IsCompactOperator R ∧
      (∀ f, ∃ hf : R f ∈ (asymOp J S).domain, asymOp J S ⟨R f, hf⟩ - μ • R f = f) ∧
      ∀ h : (asymOp J S).domain, R (asymOp J S h - μ • (h : L2 V)) = h :=
  exists_compact_resolvent hμ

theorem asymOp_symm (hS : IsSymm S) (h k : (asymOp J S).domain) :
    ⟪asymOp J S h, (k : L2 V)⟫ = ⟪(h : L2 V), asymOp J S k⟫ := loopOp_symm (isSymmLoop_jLoop hS) h k

/-! ### Continuous eigenfunctions -/

/-- The classical equation `J u' + S u = -λ u`, that is `u' = J (S + λ) u`. -/
def IsEigenLoop (J : ComplexStr V) (S : C(S¹, V →L[ℝ] V)) (lam : ℝ) (u : C(S¹, V)) : Prop :=
  ∀ t : ℝ, HasDerivAt (fun t : ℝ => u (t : S¹)) (J.J (S t (u (t : S¹)) + lam • u (t : S¹))) t

theorem exists_isEigenLoop {lam : ℝ} {h : (asymOp J S).domain}
    (hh : asymOp J S h = lam • (h : L2 V)) :
    ∃ u : C(S¹, V), toL2 V u = h ∧ IsEigenLoop J S lam u := by
  obtain ⟨u, hu, hu'⟩ := H1.exists_rep h
  have h2 : derivH1 h = mulOp (jLoop J S) (h : L2 V) + lam • J.op (h : L2 V) + J.op 0 :=
    loopOp_sub_eq_iff.1 (sub_eq_zero.2 hh)
  have key : mulOp (jLoop J S) (toL2 V u) + lam • J.op (toL2 V u) =
      toL2 V (mulC (jLoop J S) u + lam • mulC (constLoop J.J) u) := by
    rw [ComplexStr.op, mulOp_toL2, mulOp_toL2, map_add, map_smul]
  rw [map_zero, add_zero, ← hu, key] at h2
  rw [h2] at hu'
  refine ⟨u, hu, fun t => (isDeriv_toL2_iff.1 hu' t).congr_deriv ?_⟩
  rw [map_add, map_smul]; rfl

/-- **Eigenfunctions are smooth** when `S` is smooth. -/
theorem IsEigenLoop.contDiff {lam : ℝ} {u : C(S¹, V)} (hu : IsEigenLoop J S lam u)
    (hS : ContDiff ℝ ∞ fun t : ℝ => S (t : S¹)) : ContDiff ℝ ∞ fun t : ℝ => u (t : S¹) := by
  have hd : deriv (fun t : ℝ => u (t : S¹)) =
      fun t : ℝ => J.J (S t (u (t : S¹)) + lam • u (t : S¹)) := funext fun t => (hu t).deriv
  have hdiff : Differentiable ℝ fun t : ℝ => u (t : S¹) := fun t => (hu t).differentiableAt
  refine contDiff_infty.2 fun n => ?_
  induction n with
  | zero => exact contDiff_zero.2 hdiff.continuous
  | succ n ih =>
    have h1 : ContDiff ℝ ((n : ℕ∞ω) + 1) fun t : ℝ => u (t : S¹) := by
      rw [contDiff_succ_iff_deriv]
      refine ⟨hdiff, fun h => absurd h (by simp), ?_⟩
      rw [hd]
      exact J.J.contDiff.comp (((hS.of_le (mod_cast le_top)).clm_apply ih).add (contDiff_const.smul ih))
    exact_mod_cast h1

/-! ### The eigenbasis -/

/-- **A Hilbert basis of `L²(S¹, V)` consisting of eigenvectors of `A`**, given by continuous loops. -/
structure EigenBasis (J : ComplexStr V) (S : C(S¹, V →L[ℝ] V)) where
  /-- the index set -/
  ι : Type v
  /-- the basis -/
  b : HilbertBasis ι ℝ (L2 V)
  /-- the eigenvalues -/
  lam : ι → ℝ
  /-- the eigenfunctions -/
  e : ι → C(S¹, V)
  toL2_e : ∀ i, toL2 V (e i) = b i
  eigen : ∀ i, IsEigenLoop J S (lam i) (e i)
  tendsto : Tendsto (fun i => |lam i|) cofinite atTop

/-- An orthonormal family of eigenvectors of a compact operator: only finitely many eigenvalues have modulus
`≥ ε`. -/
theorem finite_eigenvalue_ge {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {R : X →L[ℝ] X}
    (hR : IsCompactOperator R) {ι : Type*} {v : ι → X} (hv : Orthonormal ℝ v) {ν : ι → ℝ}
    (h : ∀ i, R (v i) = ν i • v i) {ε : ℝ} (hε : 0 < ε) : {i | ε ≤ |ν i|}.Finite := by
  by_contra hinf
  let g : ℕ ↪ {i | ε ≤ |ν i|} := (Set.not_finite.1 hinf : Set.Infinite _).natEmbedding
  obtain ⟨K, hK, hK'⟩ := hR.image_closedBall_subset_compact (f := R.toLinearMap) 1
  obtain ⟨y, -, φ, hφ, hy⟩ := hK.tendsto_subseq (x := fun n => R (v (g n)))
    fun n => hK' ⟨v (g n), by simp [hv.1], rfl⟩
  have hc := hy.cauchySeq
  rw [Metric.cauchySeq_iff'] at hc
  obtain ⟨N, hN⟩ := hc ε hε
  have h1 := hN (N + 1) (Nat.le_succ N)
  set i := (g (φ (N + 1)) : ι)
  set j := (g (φ N) : ι)
  have hij : i ≠ j := fun hh => by
    have := hφ.injective (g.injective (Subtype.ext hh)); omega
  have h2 : ‖R (v i) - R (v j)‖ ^ 2 = ν i ^ 2 + ν j ^ 2 := by
    rw [h, h, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, hv.2 hij, norm_smul,
      norm_smul, hv.1, hv.1]
    simp
  have h3 : ε ≤ |ν i| := (g (φ (N + 1))).2
  have h4 : ‖R (v i) - R (v j)‖ < ε := by rw [← dist_eq_norm]; exact h1
  have h5 : ε ^ 2 ≤ ν i ^ 2 := by rw [← sq_abs (ν i)]; exact pow_le_pow_left₀ hε.le h3 2
  have h6 : ‖R (v i) - R (v j)‖ ^ 2 < ε ^ 2 := pow_lt_pow_left₀ h4 (norm_nonneg _) two_ne_zero
  nlinarith [sq_nonneg (ν j)]

/-- **There is an eigenbasis** (spectral theorem for the compact resolvent). -/
theorem exists_eigenBasis (J : ComplexStr V) {S : C(S¹, V →L[ℝ] V)} (hS : IsSymm S) :
    Nonempty (EigenBasis J S) := by
  obtain ⟨μ, hμ⟩ := exists_not_mem_specSet (isSymmLoop_jLoop (J := J) hS)
  change μ ∉ specSet (asymOp J S) at hμ
  obtain ⟨R, hRc, hR1, hR2⟩ := exists_compact_resolvent_asymOp hμ
  -- the resolvent is symmetric and injective
  have hsymm : (R : L2 V →ₗ[ℝ] L2 V).IsSymmetric := fun f g => by
    obtain ⟨hf, ef⟩ := hR1 f
    obtain ⟨hg, eg⟩ := hR1 g
    have h1 := asymOp_symm hS ⟨R f, hf⟩ ⟨R g, hg⟩
    change ⟪asymOp J S ⟨R f, hf⟩, R g⟫ = ⟪R f, asymOp J S ⟨R g, hg⟩⟫ at h1
    change ⟪R f, g⟫ = ⟪f, R g⟫
    have h2 : ⟪R f, g⟫ = ⟪R f, asymOp J S ⟨R g, hg⟩ - μ • R g⟫ := by rw [eg]
    have h3 : ⟪f, R g⟫ = ⟪asymOp J S ⟨R f, hf⟩ - μ • R f, R g⟫ := by rw [ef]
    rw [h2, h3, inner_sub_right, inner_sub_left, h1, real_inner_smul_left, real_inner_smul_right]
  have hinj : ∀ f, R f = 0 → f = 0 := fun f h0 => by
    obtain ⟨hf, ef⟩ := hR1 f
    have : (⟨R f, hf⟩ : (asymOp J S).domain) = 0 := Subtype.ext h0
    rw [← ef, this, LinearPMap.map_zero, h0, smul_zero, sub_zero]
  -- Hilbert bases of the eigenspaces
  let E : ℝ → Submodule ℝ (L2 V) := fun ν => End.eigenspace (R : End ℝ (L2 V)) ν
  have hEc : ∀ ν, IsClosed (E ν : Set (L2 V)) := fun ν => by
    have : (E ν : Set (L2 V)) = {f | R f = ν • f} := by
      ext f; exact End.mem_eigenspace_iff
    rw [this]
    exact isClosed_eq R.continuous (continuous_const_smul ν)
  have : ∀ ν, CompleteSpace (E ν) := fun ν => (hEc ν).completeSpace_coe
  choose w bw hbw using fun ν => exists_hilbertBasis ℝ (E ν)
  let v : (Σ ν : ℝ, w ν) → L2 V := fun p => ((p.2 : E p.1) : L2 V)
  have hv : Orthonormal ℝ v := by
    have h1 := (hsymm.orthogonalFamily_eigenspaces).orthonormal_sigma_orthonormal
      (v_family := fun ν => (bw ν : w ν → E ν)) fun ν => (bw ν).orthonormal
    convert h1 using 1
    funext p
    change ((p.2 : E p.1) : L2 V) = ((bw p.1 p.2 : E p.1) : L2 V)
    rw [hbw]
  have hspan : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff, ← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hRc hsymm]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx ⊢
    -- `x` is orthogonal to every eigenspace
    have h1 : ∀ ν, ∀ y : E ν, ⟪(y : L2 V), x⟫ = 0 := fun ν y => by
      have hd := (bw ν).dense_span
      have hcl : IsClosed {y : E ν | ⟪(y : L2 V), x⟫ = 0} :=
        isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const
      have hsub : ((Submodule.span ℝ (Set.range (bw ν))).topologicalClosure : Set (E ν)) ⊆
          {y : E ν | ⟪(y : L2 V), x⟫ = 0} := by
        refine closure_minimal (fun y hy => ?_) hcl
        change ⟪(y : L2 V), x⟫ = 0
        refine hx _ ?_
        have : Submodule.span ℝ (Set.range (bw ν)) ≤
            (Submodule.span ℝ (Set.range v)).comap (E ν).subtype := by
          rw [Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          refine Submodule.subset_span ⟨⟨ν, k⟩, ?_⟩
          change ((k : E ν) : L2 V) = ((bw ν k : E ν) : L2 V)
          rw [hbw]
        exact this hy
      exact hsub (by rw [hd]; trivial)
    intro y hy
    refine Submodule.iSup_induction (p := E) (motive := fun y => ⟪y, x⟫ = 0) hy
      (fun ν y hy => h1 ν ⟨y, hy⟩) (inner_zero_left _) fun y z hy hz => by
        rw [inner_add_left, hy, hz, add_zero]
  -- the eigenvalues
  have hvR : ∀ p, R (v p) = p.1 • v p := fun p => End.mem_eigenspace_iff.1 (p.2 : E p.1).2
  have hν : ∀ p : (Σ ν : ℝ, w ν), p.1 ≠ 0 := fun p h0 => by
    have h1 := hvR p
    rw [h0, zero_smul] at h1
    have h2 := hv.1 p
    rw [hinj _ h1, norm_zero] at h2
    exact zero_ne_one h2
  have hdom : ∀ p, ∃ hh : v p ∈ (asymOp J S).domain,
      asymOp J S ⟨v p, hh⟩ = (μ + p.1⁻¹) • v p := fun p => by
    obtain ⟨hf, ef⟩ := hR1 (p.1⁻¹ • v p)
    have h1 : R (p.1⁻¹ • v p) = v p := by rw [map_smul, hvR, smul_smul, inv_mul_cancel₀ (hν p), one_smul]
    have hh : v p ∈ (asymOp J S).domain := by rw [← h1]; exact hf
    refine ⟨hh, ?_⟩
    have h2 : (⟨R (p.1⁻¹ • v p), hf⟩ : (asymOp J S).domain) = ⟨v p, hh⟩ := Subtype.ext h1
    rw [h2, h1, sub_eq_iff_eq_add] at ef
    rw [ef, add_smul, add_comm]
  choose hh hA using hdom
  choose e he1 he2 using fun p => exists_isEigenLoop (h := ⟨v p, hh p⟩) (hA p)
  refine ⟨⟨_, HilbertBasis.mkOfOrthogonalEqBot hv hspan, fun p => μ + p.1⁻¹, e, fun p => ?_, he2, ?_⟩⟩
  · rw [HilbertBasis.coe_mkOfOrthogonalEqBot]; exact he1 p
  · refine tendsto_atTop.2 fun C => ?_
    have h1 := finite_eigenvalue_ge hRc hv hvR (ε := (|C| + |μ| + 1)⁻¹) (by positivity)
    refine (Set.Finite.subset h1 fun p hp => ?_ :
      ({p : Σ ν : ℝ, w ν | C ≤ |μ + p.1⁻¹|}ᶜ).Finite)
    have h2 : |μ + p.1⁻¹| < C := not_le.1 hp
    have h3 : |p.1⁻¹| ≤ |C| + |μ| + 1 := by
      have h4 : |p.1⁻¹| ≤ |μ + p.1⁻¹| + |μ| := by
        have := abs_sub (μ + p.1⁻¹) μ
        rwa [add_sub_cancel_left] at this
      linarith [le_abs_self C]
    change (|C| + |μ| + 1)⁻¹ ≤ |p.1|
    rw [abs_inv] at h3
    exact inv_le_of_inv_le₀ (abs_pos.2 (hν p)) h3

namespace EigenBasis

variable (B : EigenBasis J S)

/-- `e_i`, as an element of the domain of `A`. -/
theorem isDeriv_e (i : B.ι) : IsDeriv (B.e i)
    (toL2 V (mulC (jLoop J S) (B.e i) + B.lam i • mulC (constLoop J.J) (B.e i))) :=
  isDeriv_toL2_iff.2 fun t => (B.eigen i t).congr_deriv (by rw [map_add, map_smul]; rfl)

theorem mem_domain (i : B.ι) : B.b i ∈ (asymOp J S).domain := by
  rw [← B.toL2_e]; exact (B.isDeriv_e i).mem_H1

/-- `A e_i = λ_i e_i`. -/
theorem asymOp_b (i : B.ι) : asymOp J S ⟨B.b i, B.mem_domain i⟩ = B.lam i • B.b i := by
  refine sub_eq_zero.1 (loopOp_sub_eq_iff.2 ?_)
  rw [map_zero, add_zero]
  refine (derivH1_eq (B.isDeriv_e i) (B.toL2_e i).symm).trans ?_
  change _ = mulOp (jLoop J S) (B.b i) + B.lam i • J.op (B.b i)
  rw [← B.toL2_e, ComplexStr.op, mulOp_toL2, mulOp_toL2, map_add, map_smul]

/-- **`⟨e_i, A h⟩ = λ_i ⟨e_i, h⟩`.** -/
theorem inner_asymOp (hS : IsSymm S) (i : B.ι) (h : (asymOp J S).domain) :
    ⟪B.b i, asymOp J S h⟫ = B.lam i * ⟪B.b i, (h : L2 V)⟫ := by
  have h1 := asymOp_symm hS ⟨B.b i, B.mem_domain i⟩ h
  rw [B.asymOp_b, real_inner_smul_left] at h1
  exact h1.symm

/-- The index set is countable. -/
theorem countable : Countable B.ι := by
  have h1 : (univ : Set B.ι) = ⋃ n : ℕ, {i | ¬ (n : ℝ) ≤ |B.lam i|} := by
    refine (eq_univ_of_forall fun i => mem_iUnion.2 ?_).symm
    obtain ⟨n, hn⟩ := exists_nat_gt |B.lam i|
    exact ⟨n, not_le.2 hn⟩
  rw [← Set.countable_univ_iff, h1]
  exact countable_iUnion fun n => (Filter.eventually_cofinite.1
    (B.tendsto.eventually_ge_atTop (n : ℝ))).countable

/-- **The `λ_i` are the spectrum of `A`.** -/
theorem mem_specSet_iff (hS : IsSymm S) {μ : ℝ} : μ ∈ specSet (asymOp J S) ↔ ∃ i, B.lam i = μ := by
  constructor
  · intro hμ
    obtain ⟨h, h0, h1⟩ := mem_specSet_iff_eigen.1 hμ
    by_contra hne
    push Not at hne
    refine h0 (Subtype.ext ?_)
    have h2 : ∀ i, ⟪B.b i, (h : L2 V)⟫ = 0 := fun i => by
      have h3 := B.inner_asymOp hS i h
      rw [show asymOp J S h = μ • (h : L2 V) from h1, real_inner_smul_right] at h3
      have h4 : (B.lam i - μ) * ⟪B.b i, (h : L2 V)⟫ = 0 := by linarith
      exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 (hne i))
    have h5 := B.b.hasSum_repr (h : L2 V)
    simp only [HilbertBasis.repr_apply_apply, h2, zero_smul] at h5
    exact h5.unique hasSum_zero
  · rintro ⟨i, rfl⟩
    refine mem_specSet_iff_eigen.2 ⟨⟨B.b i, B.mem_domain i⟩, fun h => ?_, B.asymOp_b i⟩
    have h1 := B.b.orthonormal.1 i
    rw [show B.b i = 0 from congrArg Subtype.val h, norm_zero] at h1
    exact zero_ne_one h1

/-- **The gap**: `c ‖h‖ ≤ ‖A h‖` if `c ≤ |λ_i|` for all `i`. -/
theorem gap (hS : IsSymm S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, c ≤ |B.lam i|) (k : (asymOp J S).domain) :
    c ^ 2 * ‖(k : L2 V)‖ ^ 2 ≤ ‖asymOp J S k‖ ^ 2 := by
  have h1 := (B.b.hasSum_inner_mul_inner (k : L2 V) k).mul_left (c ^ 2)
  have h2 := B.b.hasSum_inner_mul_inner (asymOp J S k) (asymOp J S k)
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  refine hasSum_le (fun i => ?_) h1 h2
  rw [real_inner_comm (B.b i) (k : L2 V), real_inner_comm (B.b i) (asymOp J S k), B.inner_asymOp hS]
  have h3 : c ^ 2 ≤ B.lam i ^ 2 := by rw [← sq_abs (B.lam i)]; exact pow_le_pow_left₀ hc (h i) 2
  nlinarith [mul_self_nonneg ⟪B.b i, (k : L2 V)⟫, mul_le_mul_of_nonneg_right h3
    (mul_self_nonneg ⟪B.b i, (k : L2 V)⟫)]

end EigenBasis

/-- **The gap for periodic maps**: `c² ∫₀¹ |w|² ≤ ∫₀¹ |J w' + S w|²` if `c ≤ |λ|` for all `λ ∈ σ(A)`. -/
theorem gap_loop (hS : IsSymm S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ μ ∈ specSet (asymOp J S), c ≤ |μ|)
    {w w' : ℝ → V} (hw : ∀ t, HasDerivAt w (w' t) t) (hc' : Continuous w') (hp : Periodic w 1) :
    c ^ 2 * ∫ t in (0 : ℝ)..1, ‖w t‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..1, ‖J.J (w' t) + S (t : S¹) (w t)‖ ^ 2 := by
  obtain ⟨B⟩ := exists_eigenBasis J hS
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun t => (hw t).continuousAt
  have hp' : Periodic w' 1 := fun t => by
    have h1 := (hw (t + 1)).comp_add_const t 1
    have h2 : (fun t => w (t + 1)) = w := funext hp
    rw [h2] at h1
    exact h1.unique (hw t)
  let u : C(S¹, V) := ⟨hp.lift, continuous_coinduced_dom.2 hwc⟩
  let u' : C(S¹, V) := ⟨hp'.lift, continuous_coinduced_dom.2 hc'⟩
  have hu : ∀ t : ℝ, u (t : S¹) = w t := fun t => hp.lift_coe t
  have hu' : ∀ t : ℝ, u' (t : S¹) = w' t := fun t => hp'.lift_coe t
  have hd : IsDeriv u (toL2 V u') := isDeriv_toL2_iff.2 fun t => by
    simp only [hu, hu']; exact hw t
  let k : (asymOp J S).domain := ⟨toL2 V u, hd.mem_H1⟩
  have h1 := B.gap hS hc (fun i => h _ ((B.mem_specSet_iff hS).2 ⟨i, rfl⟩)) k
  have h2 : asymOp J S k = -toL2 V (mulC (constLoop J.J) u' + mulC S u) := by
    rw [asymOp_apply, derivH1_eq hd (k := k) rfl, ComplexStr.op, mulOp_toL2]
    change _ - mulOp S (toL2 V u) = _
    rw [mulOp_toL2, map_add]; abel
  rw [h2, norm_neg, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at h1
  change c ^ 2 * ⟪toL2 V u, toL2 V u⟫ ≤ _ at h1
  rw [inner_toL2, inner_toL2] at h1
  simp only [real_inner_self_eq_norm_sq, hu] at h1
  refine h1.trans (le_of_eq (intervalIntegral.integral_congr fun t _ => ?_))
  change ‖J.J (u' (t : S¹)) + S (t : S¹) (u (t : S¹))‖ ^ 2 = _
  rw [hu, hu']

/-- **A gap exists** when `0 ∉ σ(A)`. -/
theorem exists_pos_gap (hS : IsSymm S) (h0 : (0 : ℝ) ∉ specSet (asymOp J S)) :
    ∃ c, 0 < c ∧ ∀ μ ∈ specSet (asymOp J S), c ≤ |μ| := by
  obtain ⟨δ, hδ, -, h1⟩ := exists_gap (isSymmLoop_jLoop (J := J) hS) h0 one_pos
  refine ⟨δ, hδ, fun μ hμ => ?_⟩
  by_contra h2
  have h3 := abs_lt.1 (not_le.1 h2)
  have h4 : μ ∈ specSet (loopOp J (jLoop J S)) ∩ Icc (-δ) δ := ⟨hμ, h3.1.le, h3.2.le⟩
  rw [h1] at h4
  exact h4

end SFT.Fredholm
