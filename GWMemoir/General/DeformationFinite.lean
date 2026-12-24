import GWMemoir.General.DeformationLocal
import GWMemoir.General.DeformationRigid

/-!
# `H¹` is finite-dimensional

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, p. 15: `∂̄ : Γ₀(α) → Ω^{0,1}(α)` is an injective Fredholm operator.

The proof uses the smooth sections and their uniform norms only.  From the compactness theorem
`DiscAtlas.exists_limit` and the injectivity of `∂̄`:

* the a priori estimate `|V| + |e| ≤ C |∂̄V + s(e)|` for a finite-dimensional space `s(E)` of forms which
  meets the image of `∂̄` in `0`;
* the image of `Γ₀` is closed for the uniform norm.

With a partition of unity and the local solutions of `∂̄X = σ` every form `σ` is, modulo the image, equal to
`-Kσ`, `K` a compact operator; so the unit ball of the quotient `H¹` is precompact, and by the theorem of
F. Riesz `H¹` is finite-dimensional.

## Main results

* `DiscAtlas.formNorm`, `DiscAtlas.fieldNorm`: the uniform norms.
* **`DiscAtlas.exists_apriori`**: the a priori estimate.
* **`DiscAtlas.isClosed_imDbar`**: the image is closed.
* **`DiscAtlas.finiteDimensional_H1`**, **`finiteDimensional_H1`**: `H¹` is finite-dimensional.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Complex Metric

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m} {k : AlmostComplexStructure E2 X.S}

lemma isDbar_real_smul {V : X.S → E2} {A : Omega01 k} (hV : SmoothVectorField V)
    (h : IsDbar k V A.val) (r : ℝ) : IsDbar k (fun x => r • V x) ((r : ℂ) • A).val := by
  have h1 := h.smul hV (r : ℂ)
  have e : (fun x => (r : ℂ).re • V x + (r : ℂ).im • k.J x (V x)) = fun x => r • V x := by
    funext x; simp
  rw [e] at h1
  exact h1

namespace DiscAtlas

variable {Z : Set X.S} (𝒜 : DiscAtlas k Z)

/-! ## 1. The uniform norms -/

/-- The closed unit disc. -/
abbrev UDisc : Type := closedBall (0 : ℂ) 1

instance : CompactSpace UDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)

lemma readE_eq_conjL (A : Omega01 k) (i : 𝒜.ι) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    readE (𝒜.ψ i) A.val z = conjL (coeff (𝒜.ψ i) A.val z) :=
  ContinuousLinearMap.ext fun w => readE_antilinear (𝒜.hol i) A (𝒜.mem_target hz) w

lemma bddE_iff (A : Omega01 k) (b : ℝ) :
    𝒜.BddE A.val b ↔ ∀ i, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖coeff (𝒜.ψ i) A.val z‖ ≤ b :=
  forall_congr' fun i => forall_congr' fun z => forall_congr' fun hz =>
    ⟨(norm_coeff_le _ _ _).trans, fun h => by
      rw [𝒜.readE_eq_conjL A i (hz.trans one_le_two)]; exact (norm_conjL_le _).trans h⟩

lemma coeff_smul (A : Omega01 k) (c : ℂ) (i : 𝒜.ι) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    coeff (𝒜.ψ i) (c • A).val z = c * coeff (𝒜.ψ i) A.val z := by
  have hx := (𝒜.ψ i).map_target (𝒜.mem_target (i := i) hz)
  set x := (𝒜.ψ i).symm z
  set v := A.val x (dci (𝒜.ψ i) x 1)
  change dc (𝒜.ψ i) x (c.re • v + c.im • k.J x v) = c * dc (𝒜.ψ i) x v
  have h1 : dc (𝒜.ψ i) x (k.J x v) = I * dc (𝒜.ψ i) x v := (𝒜.hol i).holo x hx v
  rw [map_add, map_smul, map_smul, h1, real_smul, real_smul]
  conv_rhs => rw [← re_add_im c]
  ring

/-- The coefficients of a form in the discs of the atlas. -/
def formMap : Omega01 k →ₗ[ℂ] (𝒜.ι → C(UDisc, ℂ)) where
  toFun A i := ⟨fun z => coeff (𝒜.ψ i) A.val z, by
    refine ((contDiffOn_coeff (𝒜.smooth i) A.smooth).continuousOn.comp_continuous
      continuous_subtype_val fun z => 𝒜.mem_target ?_)
    exact (mem_closedBall_zero_iff.1 z.2).trans one_le_two⟩
  map_add' A B := by
    funext i; ext z
    exact map_add (dc (𝒜.ψ i) ((𝒜.ψ i).symm z)) _ _
  map_smul' c A := by
    funext i; ext z
    exact 𝒜.coeff_smul A c i ((mem_closedBall_zero_iff.1 z.2).trans one_le_two)

lemma formMap_injective : Injective 𝒜.formMap := by
  refine (injective_iff_map_eq_zero 𝒜.formMap).2 fun A hA => Omega01.ext fun x v => ?_
  obtain ⟨i, hi, hx⟩ := 𝒜.cover x
  have h1 := congrArg (fun F : 𝒜.ι → C(UDisc, ℂ) =>
    F i ⟨𝒜.ψ i x, mem_closedBall_zero_iff.2 hx.le⟩) hA
  change coeff (𝒜.ψ i) A.val (𝒜.ψ i x) = 0 at h1
  rw [val_eq_ext (𝒜.hol i) A hi (s := fun _ => 0) h1.symm, extE_on _ hi]
  simp only [ContinuousLinearMap.comp_apply, conjL_apply, zero_mul, map_zero]
  rfl

/-- **The uniform norm on the forms**, for an atlas. -/
abbrev formNorm : NormedAddCommGroup (Omega01 k) :=
  NormedAddCommGroup.induced _ _ 𝒜.formMap 𝒜.formMap_injective

/-- The norm is complex homogeneous. -/
abbrev formNormedSpace : letI := 𝒜.formNorm; NormedSpace ℂ (Omega01 k) :=
  letI := 𝒜.formNorm
  NormedSpace.induced ℂ _ _ 𝒜.formMap

lemma formNorm_le {A : Omega01 k} {b : ℝ} (hb : 0 ≤ b) :
    𝒜.formNorm.norm A ≤ b ↔ 𝒜.BddE A.val b := by
  rw [𝒜.bddE_iff]
  change ‖𝒜.formMap A‖ ≤ b ↔ _
  rw [pi_norm_le_iff_of_nonneg hb]
  refine forall_congr' fun i => ?_
  rw [ContinuousMap.norm_le _ hb]
  exact ⟨fun h z hz => h ⟨z, mem_closedBall_zero_iff.2 hz⟩,
    fun h z => h z (mem_closedBall_zero_iff.1 z.2)⟩

variable (X) in
/-- The smooth vector fields. -/
def fields : Submodule ℝ (X.S → E2) where
  carrier := {V | SmoothVectorField V}
  zero_mem' := smoothVectorField_zero
  add_mem' h h' := h.add h'
  smul_mem' r _ h := h.smul r

/-- The readings of a vector field in the discs of the atlas. -/
def fieldMap : fields X →ₗ[ℝ] (𝒜.ι → C(UDisc, ℂ)) where
  toFun V i := ⟨fun z => readV (𝒜.ψ i) V.1 z, by
    have hV : SmoothVectorField V.1 := V.2
    refine ((hV.contDiffOn (𝒜.smooth i)).continuousOn.comp_continuous
      continuous_subtype_val fun z => 𝒜.mem_target ?_)
    exact (mem_closedBall_zero_iff.1 z.2).trans one_le_two⟩
  map_add' V W := by
    funext i; ext z
    exact map_add (dc (𝒜.ψ i) ((𝒜.ψ i).symm z)) _ _
  map_smul' r V := by
    funext i; ext z
    exact map_smul (dc (𝒜.ψ i) ((𝒜.ψ i).symm z)) r _

lemma fieldMap_injective : Injective 𝒜.fieldMap := by
  refine (injective_iff_map_eq_zero 𝒜.fieldMap).2 fun V hV => Subtype.ext (funext fun x => ?_)
  obtain ⟨i, hi, hx⟩ := 𝒜.cover x
  have h1 := congrArg (fun F : 𝒜.ι → C(UDisc, ℂ) =>
    F i ⟨𝒜.ψ i x, mem_closedBall_zero_iff.2 hx.le⟩) hV
  change readV (𝒜.ψ i) V.1 (𝒜.ψ i x) = 0 at h1
  rw [readV_apply hi] at h1
  rw [← (𝒜.smooth i).dci_dc hi (V.1 x), h1, map_zero]
  rfl

/-- **The uniform norm on the smooth vector fields.** -/
abbrev fieldNorm : NormedAddCommGroup (fields X) :=
  NormedAddCommGroup.induced _ _ 𝒜.fieldMap 𝒜.fieldMap_injective

/-- The norm is homogeneous. -/
abbrev fieldNormedSpace : letI := 𝒜.fieldNorm; NormedSpace ℝ (fields X) :=
  letI := 𝒜.fieldNorm
  NormedSpace.induced ℝ _ _ 𝒜.fieldMap

lemma fieldNorm_le {V : fields X} {b : ℝ} (hb : 0 ≤ b) :
    𝒜.fieldNorm.norm V ≤ b ↔ 𝒜.BddV V.1 b := by
  change ‖𝒜.fieldMap V‖ ≤ b ↔ _
  rw [pi_norm_le_iff_of_nonneg hb]
  refine forall_congr' fun i => ?_
  rw [ContinuousMap.norm_le _ hb]
  exact ⟨fun h z hz => h ⟨z, mem_closedBall_zero_iff.2 hz⟩,
    fun h z => h z (mem_closedBall_zero_iff.1 z.2)⟩

/-- Uniform limits of fields which vanish on `Z` vanish on `Z`. -/
lemma limit_zero {V : ℕ → X.S → E2} {W : X.S → E2} {x : X.S} (hV : ∀ n, V n x = 0)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, 𝒜.BddV (fun x => V n x - W x) ε) : W x = 0 := by
  obtain ⟨i, hi, hx⟩ := 𝒜.cover x
  have h1 : dc (𝒜.ψ i) x (W x) = 0 := by
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨n, hn⟩ := (h ε hε).exists
    have h2 := hn i _ hx.le
    rw [readV_apply hi, hV, zero_sub, map_neg, norm_neg] at h2
    rwa [zero_add]
  rw [← (𝒜.smooth i).dci_dc hi (W x), h1, map_zero]

/-! ## 2. The a priori estimate -/

/-- **The a priori estimate** `|V| + |e| ≤ C |∂̄V + s(e)|` for `V ∈ Γ₀` and `e` in a finite-dimensional
space `E`, if `∂̄` is injective on `Γ₀` and `s(e)` is in the image of `∂̄` only for `e = 0`. -/
theorem exists_apriori (hker : ∀ V ∈ Gamma0 Z, IsDbar k V (0 : Omega01 k).val → V = 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (s : E →+ Omega01 k) (hsr : ∀ (r : ℝ) e, s (r • e) = (r : ℂ) • s e)
    (hs : ∀ e, s e ∈ imDbar k Z → e = 0) :
    ∃ C, 0 ≤ C ∧ ∀ V ∈ Gamma0 Z, ∀ A : Omega01 k, IsDbar k V A.val → ∀ e b, 0 ≤ b →
      𝒜.BddE (A + s e).val b → 𝒜.BddV V (C * b) ∧ ‖e‖ ≤ C * b := by
  let _ := 𝒜.formNorm
  let _ := 𝒜.formNormedSpace
  let _ := 𝒜.fieldNorm
  let _ := 𝒜.fieldNormedSpace
  by_contra hcon
  push Not at hcon
  choose V hV A hA e b hb0 hb hbad using fun n : ℕ => hcon n (Nat.cast_nonneg n)
  let v : ℕ → fields X := fun n => ⟨V n, (hV n).1⟩
  set N : ℕ → ℝ := fun n => max ‖v n‖ ‖e n‖ with hN
  have hNb : ∀ n, n * b n < N n := fun n => by
    by_contra h
    have h1 := max_le_iff.1 (not_lt.1 h)
    exact absurd h1.2 (not_le.2 (hbad n ((𝒜.fieldNorm_le (by have := hb0 n; positivity)).1 h1.1)))
  have hNp : ∀ n, 0 < N n := fun n =>
    lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg n) (hb0 n)) (hNb n)
  set r : ℕ → ℝ := fun n => (N n)⁻¹ with hr
  have hrp : ∀ n, 0 < r n := fun n => inv_pos.2 (hNp n)
  -- the normalized sequence
  have he1 : ∀ n, ‖r n • e n‖ ≤ 1 := fun n => by
    rw [norm_smul, Real.norm_of_nonneg (hrp n).le, hr]
    exact (inv_mul_le_one₀ (hNp n)).2 (le_max_right _ _)
  have hv1 : ∀ n, ‖r n • v n‖ ≤ 1 := fun n => by
    rw [norm_smul, Real.norm_of_nonneg (hrp n).le, hr]
    exact (inv_mul_le_one₀ (hNp n)).2 (le_max_left _ _)
  have hmax : ∀ n, max ‖r n • v n‖ ‖r n • e n‖ = 1 := fun n => by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hrp n).le, ← mul_max_of_nonneg _ _ (hrp n).le]
    exact inv_mul_cancel₀ (hNp n).ne'
  have hsum : ∀ n, ‖(r n : ℂ) • A n + s (r n • e n)‖ ≤ r n * b n := fun n => by
    rw [hsr, ← smul_add, norm_smul, norm_real, Real.norm_of_nonneg (hrp n).le]
    exact mul_le_mul_of_nonneg_left ((𝒜.formNorm_le (hb0 n)).2 (hb n)) (hrp n).le
  have hrb : ∀ ε > 0, ∀ᶠ n in atTop, r n * b n ≤ ε := fun ε hε => by
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt ε⁻¹
    filter_upwards [eventually_ge_atTop (n₀ + 1)] with n hn
    have h1 : ε⁻¹ < n := hn₀.trans (by exact_mod_cast hn)
    have h2 : (0 : ℝ) < n := (inv_pos.2 hε).trans h1
    have h3 : r n * b n * n < 1 := by
      have := mul_lt_mul_of_pos_left (hNb n) (hrp n)
      rw [show r n * N n = 1 from inv_mul_cancel₀ (hNp n).ne'] at this
      linarith
    have h4 : 1 < ε * n := by
      have := mul_lt_mul_of_pos_left h1 hε
      rwa [mul_inv_cancel₀ hε.ne'] at this
    exact le_of_lt (lt_of_mul_lt_mul_right (h3.trans h4) h2.le)
  -- a limit of the `e`-components
  obtain ⟨e₀, -, φ, hφ, he₀⟩ := (isCompact_closedBall (0 : E) 1).tendsto_subseq
    (x := fun n => r n • e n) fun n => mem_closedBall_zero_iff.2 (he1 n)
  let sR : E →ₗ[ℝ] Omega01 k :=
    { toFun := s, map_add' := s.map_add
      map_smul' := fun t e => (hsr t e).trans (RCLike.real_smul_eq_coe_smul (K := ℂ) t (s e)).symm }
  have hsc : Continuous s := by
    have : IsTopologicalAddGroup (Omega01 k) := inferInstance
    have h1 : ContinuousSMul ℝ (Omega01 k) := by
      let _ : NormedSpace ℝ (Omega01 k) := NormedSpace.restrictScalars ℝ ℂ _
      infer_instance
    exact LinearMap.continuous_of_finiteDimensional sR
  have hAlim : Tendsto (fun n => (r (φ n) : ℂ) • A (φ n)) atTop (𝓝 (-s e₀)) := by
    have h1 : Tendsto (fun n => (r (φ n) : ℂ) • A (φ n) + s (r (φ n) • e (φ n))) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hφ.tendsto_atTop.eventually (hrb (ε / 2) (half_pos hε))] with n hn
      rw [dist_zero_right]
      exact ((hsum _).trans hn).trans_lt (half_lt_self hε)
    have h2 := h1.sub ((hsc.tendsto e₀).comp he₀)
    rw [zero_sub] at h2
    exact h2.congr fun n => add_sub_cancel_right _ _
  -- a limit of the fields
  have hVs : ∀ n, SmoothVectorField (fun x => r (φ n) • V (φ n) x) := fun n => (hV _).1.smul _
  obtain ⟨φ', hφ', W, hWs, hWd, hW⟩ := 𝒜.exists_limit (V := fun n x => r (φ n) • V (φ n) x)
    (A := fun n => (r (φ n) : ℂ) • A (φ n)) (B := -s e₀) (C := 1) hVs
    (fun n => isDbar_real_smul (hV _).1 (hA _) _)
    (fun n => (𝒜.fieldNorm_le (V := r (φ n) • v (φ n)) zero_le_one).1 (hv1 _))
    (fun ε hε => by
      filter_upwards [Metric.tendsto_nhds.1 hAlim ε hε] with n hn
      rw [dist_eq_norm] at hn
      exact (𝒜.formNorm_le hε.le).1 hn.le)
  have hWZ : W ∈ Gamma0 Z := ⟨hWs, fun x hx => 𝒜.limit_zero
    (V := fun n x => r (φ (φ' n)) • V (φ (φ' n)) x) (fun n => by
      rw [(hV _).2 x hx, smul_zero]) hW⟩
  have he0 : e₀ = 0 := hs e₀ (by
    rw [← neg_neg (s e₀)]
    exact Submodule.neg_mem _ ⟨W, hWZ, hWd⟩)
  have hW0 : W = 0 := hker W hWZ (by rw [he0, map_zero, neg_zero] at hWd; exact hWd)
  -- the contradiction
  have h1 := hW (1 / 2) (by norm_num)
  have h2 := (hφ'.tendsto_atTop.eventually (Metric.tendsto_nhds.1 he₀ (1 / 2) (by norm_num)))
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  rw [he0, dist_zero_right] at hn2
  have hn3 : ‖r (φ (φ' n)) • v (φ (φ' n))‖ ≤ 1 / 2 := by
    refine (𝒜.fieldNorm_le (by norm_num)).2 ?_
    have e : (fun x => r (φ (φ' n)) • V (φ (φ' n)) x - W x) =
        (r (φ (φ' n)) • v (φ (φ' n)) : fields X).1 := by
      funext x
      rw [hW0]
      exact sub_zero _
    rwa [e] at hn1
  have h3 := hmax (φ (φ' n))
  have h4 : max ‖r (φ (φ' n)) • v (φ (φ' n))‖ ‖r (φ (φ' n)) • e (φ (φ' n))‖ ≤ 1 / 2 :=
    max_le hn3 hn2.le
  rw [h3] at h4
  norm_num at h4

/-! ## 3. The image is closed -/

/-- **The image of `Γ₀` is closed for the uniform norm.** -/
theorem isClosed_imDbar (hker : ∀ V ∈ Gamma0 Z, IsDbar k V (0 : Omega01 k).val → V = 0) :
    letI := 𝒜.formNorm; IsClosed (imDbar k Z : Set (Omega01 k)) := by
  let _ := 𝒜.formNorm
  let _ := 𝒜.formNormedSpace
  obtain ⟨C, hC, hap⟩ := 𝒜.exists_apriori hker (E := PUnit.{1}) 0
    (fun r e => (smul_zero _).symm) fun e _ => Subsingleton.elim _ _
  refine IsSeqClosed.isClosed fun A B hA hlim => ?_
  choose V hV hVA using hA
  obtain ⟨R, hR⟩ := (hlim.norm.bddAbove_range)
  have hR' : ∀ n, ‖A n‖ ≤ max R 0 := fun n => (hR (mem_range_self n)).trans (le_max_left _ _)
  obtain ⟨φ, hφ, W, hWs, hWd, hW⟩ := 𝒜.exists_limit (V := V) (A := A) (B := B)
    (C := C * max R 0) (fun n => (hV n).1) hVA
    (fun n => (hap (V n) (hV n) (A n) (hVA n) 0 (max R 0) (le_max_right _ _) (by
      rw [map_zero, add_zero]
      exact (𝒜.formNorm_le (le_max_right _ _)).1 (hR' n))).1)
    (fun ε hε => by
      filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with n hn
      rw [dist_eq_norm] at hn
      exact (𝒜.formNorm_le hε.le).1 hn.le)
  exact ⟨W, ⟨hWs, fun x hx => 𝒜.limit_zero (V := fun n => V (φ n))
    (fun n => (hV _).2 x hx) hW⟩, hWd⟩

/-! ## 4. The parametrix -/

/-- **The uniform norm of a form given in a chart.** -/
theorem exists_ext_bound {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart k φ)
    (ht : closedBall 0 2 ⊆ φ.target) : ∃ C, 0 ≤ C ∧ ∀ (s : ℂ → ℂ) (B : ℝ),
      (∀ z, 2 < ‖z‖ → s z = 0) → (∀ z, ‖s z‖ ≤ B) → 𝒜.BddE (extE φ s) (C * B) := by
  choose c hc0 hc using fun i => exists_compare (𝒜.smooth i) hφ.smoothChart
    (isCompact_closedBall (0 : ℂ) 1) (isCompact_closedBall (0 : ℂ) 2)
    ((closedBall_subset_closedBall one_le_two).trans (𝒜.target i)) ht
  refine ⟨∑ i, c i, Finset.sum_nonneg fun i _ => hc0 i, fun s B hs0 hsB i z hz => ?_⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (hsB 0)
  have hle : c i ≤ ∑ i, c i := Finset.single_le_sum (fun i _ => hc0 i) (Finset.mem_univ i)
  have hzt := 𝒜.mem_target (i := i) (hz.trans one_le_two)
  have hzero : extE φ s ((𝒜.ψ i).symm z) = 0 → ‖readE (𝒜.ψ i) (extE φ s) z‖ ≤ (∑ i, c i) * B := by
    intro h
    have : readE (𝒜.ψ i) (extE φ s) z = 0 := by
      ext1 w
      rw [readE, h]
      exact map_zero (dc (𝒜.ψ i) ((𝒜.ψ i).symm z))
    rw [this, norm_zero]
    exact mul_nonneg ((hc0 i).trans hle) hB
  by_cases hx : (𝒜.ψ i).symm z ∈ φ.source
  · by_cases hx2 : ‖φ ((𝒜.ψ i).symm z)‖ ≤ 2
    · have h1 := (hc i _ ((𝒜.ψ i).map_target hzt) (by
        rw [(𝒜.ψ i).right_inv hzt]; exact mem_closedBall_zero_iff.2 hz) hx
        (mem_closedBall_zero_iff.2 hx2)).2 (extE φ s)
      rw [(𝒜.ψ i).right_inv hzt, readE_extE hφ.smoothChart s (φ.map_source hx)] at h1
      exact h1.trans (mul_le_mul hle ((norm_conjL_le _).trans (hsB _)) (norm_nonneg _)
        ((hc0 i).trans hle))
    · refine hzero ?_
      rw [extE_on s hx, hs0 _ (not_le.1 hx2)]
      ext1 v
      simp only [ContinuousLinearMap.comp_apply, conjL_apply, zero_mul, map_zero]
      rfl
  · exact hzero (extE_off s hx)

lemma sum_val {ι : Type*} (s : Finset ι) (S : ι → Omega01 k) (x : X.S) :
    (∑ z ∈ s, S z).val x = ∑ z ∈ s, (S z).val x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

lemma extE_add {φ : OpenPartialHomeomorph X.S ℂ} (s t : ℂ → ℂ) (x : X.S) :
    extE φ (fun z => s z + t z) x = extE φ s x + extE φ t x := by
  by_cases hx : x ∈ φ.source
  · rw [extE_on _ hx, extE_on _ hx, extE_on _ hx]
    ext1 v
    simp only [ContinuousLinearMap.comp_apply, conjL_apply, _root_.add_apply, add_mul, map_add]
  · rw [extE_off _ hx, extE_off _ hx, extE_off _ hx, add_zero]

lemma extE_sub {φ : OpenPartialHomeomorph X.S ℂ} (s t : ℂ → ℂ) (x : X.S) :
    extE φ (fun z => s z - t z) x = extE φ s x - extE φ t x := by
  rw [eq_sub_iff_add_eq, ← extE_add]
  simp only [sub_add_cancel]

/-- The remainder `(∂β/∂\bar z) T₀g` of the local solution, as a form on the surface. -/
def remForm {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart k φ) (ht : closedBall 0 2 ⊆ φ.target)
    (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g) (h0 : ∀ z, 2 < ‖z‖ → g z = 0) : Omega01 k :=
  extForm hφ ht (fun z => bumpBar z * cauchy0 g z) (contDiff_bumpBar.mul (contDiff_cauchy0 hg h0))
    fun z hz => by rw [bumpBar_eq_zero' hz, zero_mul]

lemma remForm_val {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart k φ)
    (ht : closedBall 0 2 ⊆ φ.target) (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g)
    (h0 : ∀ z, 2 < ‖z‖ → g z = 0) :
    (remForm hφ ht g hg h0).val = extE φ (fun z => bumpBar z * cauchy0 g z) := rfl

lemma solveForm_val {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart k φ)
    (ht : closedBall 0 2 ⊆ φ.target) (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g)
    (h0 : ∀ z, 2 < ‖z‖ → g z = 0) (x : X.S) : (solveForm hφ ht g hg h0).val x =
      extE φ (cutDisc g) x + (remForm hφ ht g hg h0).val x :=
  extE_add (cutDisc g) (fun z => bumpBar z * cauchy0 g z) x

/-- **The parametrix**: there are operators `K_i σ`, given in the `i`-th disc by the coefficient
`(∂β/∂\bar z) T₀(g_i σ)`, with `g_i σ` smooth, supported in the disc and bounded by `σ`, such that
`σ + ∑ K_i σ` is in the image of `Γ₀`. -/
theorem exists_parametrix : ∃ (g : 𝒜.ι → Omega01 k → ℂ → ℂ) (C : ℝ), 0 ≤ C ∧
    ∃ (hg : ∀ i σ, ContDiff ℝ ∞ (g i σ)) (h0 : ∀ i σ z, 2 < ‖z‖ → g i σ z = 0),
      (∀ i σ b, 𝒜.BddE σ.val b → ∀ z, ‖g i σ z‖ ≤ C * b) ∧
      ∀ σ, σ + ∑ i, remForm (𝒜.hol i) (𝒜.target i) (g i σ) (hg i σ) (h0 i σ) ∈ imDbar k Z := by
  classical
  obtain ⟨C, hC, -, hCE⟩ := 𝒜.exists_bound_two
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E2) (isClosed_univ (X := X.S))
    (fun i => (𝒜.ψ i).source ∩ 𝒜.ψ i ⁻¹' ball 0 1)
    (fun i => (𝒜.ψ i).isOpen_inter_preimage isOpen_ball)
    (fun x _ => by
      obtain ⟨i, hi, hx⟩ := 𝒜.cover x
      exact mem_iUnion.2 ⟨i, hi, mem_ball_zero_iff.2 hx⟩)
  have hρ0 : ∀ i x, ¬ (x ∈ (𝒜.ψ i).source ∧ ‖𝒜.ψ i x‖ < 1) → ρ i x = 0 := fun i x hx => by
    by_contra h
    have h1 := hρ i (subset_tsupport _ h)
    exact hx ⟨h1.1, mem_ball_zero_iff.1 h1.2⟩
  let g₀ : 𝒜.ι → Omega01 k → ℂ → ℂ := fun i σ z =>
    (ρ i ((𝒜.ψ i).symm z) : ℂ) * coeff (𝒜.ψ i) σ.val z
  have hg₀ : ∀ i σ, ContDiffOn ℝ ∞ (g₀ i σ) (𝒜.ψ i).target := fun i σ => by
    refine ContDiffOn.mul (fun z hz => ?_) (contDiffOn_coeff (𝒜.smooth i) σ.smooth)
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z => ρ i ((𝒜.ψ i).symm z)) z :=
      ContMDiffAt.comp z (ρ i).contMDiff.contMDiffAt ((𝒜.hol i).smooth_symm z hz)
    exact (ofRealCLM.contDiff.contDiffAt.comp z
      (contMDiffAt_iff_contDiffAt.1 h1)).contDiffWithinAt
  have hg : ∀ i σ, ContDiff ℝ ∞ (cutDisc (g₀ i σ)) := fun i σ =>
    contDiff_cutDisc (𝒜.ψ i).open_target (hg₀ i σ) (𝒜.target i)
  have h0 : ∀ i σ z, 2 < ‖z‖ → cutDisc (g₀ i σ) z = 0 := fun i σ z hz => cutDisc_eq_zero _ hz.le
  refine ⟨fun i σ => cutDisc (g₀ i σ), C, hC, hg, h0, fun i σ b hb z => ?_, fun σ => ?_⟩
  · by_cases hz : ‖z‖ ≤ 2
    · refine (norm_cutDisc_le _ _).trans ?_
      rw [norm_mul, norm_real, Real.norm_of_nonneg (ρ.nonneg i _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ρ.le_one i _)).trans
        ((norm_coeff_le _ _ _).trans (hCE _ _ hb i z hz))
    · refine (congrArg norm (h0 i σ z (not_le.1 hz))).le.trans ?_
      rw [norm_zero]
      by_cases hι : 𝒜.ι → False
      · exact (hι i).elim
      · exact mul_nonneg hC ((norm_nonneg _).trans (hb i 0 (by simp)))
  · have key : σ + ∑ i, remForm (𝒜.hol i) (𝒜.target i) _ (hg i σ) (h0 i σ) =
        ∑ i, solveForm (𝒜.hol i) (𝒜.target i) _ (hg i σ) (h0 i σ) := by
      refine Omega01.ext fun x v => ?_
      have h1 : σ.val x = ∑ i, extE (𝒜.ψ i) (cutDisc (cutDisc (g₀ i σ))) x := by
        have h2 : ∀ i, extE (𝒜.ψ i) (cutDisc (cutDisc (g₀ i σ))) x = ρ i x • σ.val x := by
          intro i
          by_cases hx : x ∈ (𝒜.ψ i).source ∧ ‖𝒜.ψ i x‖ < 1
          · rw [val_eq_ext (𝒜.hol i) σ hx.1 (s := coeff (𝒜.ψ i) σ.val) rfl, extE_on _ hx.1,
              extE_on _ hx.1, cutDisc_eq _ (by linarith [hx.2]), cutDisc_eq _ (by linarith [hx.2])]
            ext1 w
            simp only [ContinuousLinearMap.comp_apply, conjL_apply, _root_.smul_apply, g₀,
              (𝒜.ψ i).left_inv hx.1]
            rw [← map_smul, real_smul, mul_assoc]
          · rw [hρ0 i x hx, zero_smul]
            by_cases hxs : x ∈ (𝒜.ψ i).source
            · have h3 : cutDisc (cutDisc (g₀ i σ)) (𝒜.ψ i x) = 0 := by
                simp only [cutDisc, g₀, (𝒜.ψ i).left_inv hxs, hρ0 i x hx, ofReal_zero, zero_mul,
                  smul_zero]
              rw [extE_on _ hxs, h3]
              ext1 w
              simp only [ContinuousLinearMap.comp_apply, conjL_apply, zero_mul, map_zero]
              rfl
            · exact extE_off _ hxs
        rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_smul,
          ← finsum_eq_sum_of_fintype, ρ.sum_eq_one (mem_univ x), one_smul]
      rw [Omega01.add_apply, sum_val, sum_val]
      rw [← _root_.add_apply]
      refine congrArg (fun L : E2 →L[ℝ] E2 => L v) ?_
      conv_lhs => rw [h1]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (solveForm_val _ _ _ _ _ x).symm
    rw [key]
    exact Submodule.sum_mem _ fun i _ => solveForm_mem (𝒜.hol i) (𝒜.target i) (hg i σ) (h0 i σ)
      (𝒜.special i)

/-! ## 5. Finiteness -/

include 𝒜 in
/-- **`H¹` is finite-dimensional** if `∂̄` is injective on `Γ₀`. -/
theorem finiteDimensional_H1 (hker : ∀ V ∈ Gamma0 Z, IsDbar k V (0 : Omega01 k).val → V = 0) :
    FiniteDimensional ℂ (H1 k Z) := by
  let _ := 𝒜.formNorm
  let _ := 𝒜.formNormedSpace
  have hcl : IsClosed (imDbar k Z : Set (Omega01 k)) := 𝒜.isClosed_imDbar hker
  by_contra hinf
  obtain ⟨R, f, hR, hf, hfd⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := ℂ) (E := H1 k Z) hinf
  -- representatives
  have hrep : ∀ n, ∃ σ : Omega01 k, H1.mk k Z σ = f n ∧ ‖σ‖ < R + 1 := fun n => by
    obtain ⟨σ, h1, h2⟩ := Submodule.Quotient.norm_mk_lt (S := imDbar k Z) (f n) one_pos
    exact ⟨σ, h1, h2.trans_le (add_le_add_left (hf n) 1)⟩
  choose σ hσ hσR using hrep
  obtain ⟨g, C, hC, hg, h0, hgb, hpar⟩ := 𝒜.exists_parametrix
  obtain ⟨C₃, hC₃, hT⟩ := exists_cauchyT_holder
  obtain ⟨Cb, hCb, hbump⟩ := exists_bumpBar_bound
  choose c hc0 hc using fun i => 𝒜.exists_ext_bound (𝒜.hol i) (𝒜.target i)
  have hu := fun n i => hT _ (hg i (σ n)).continuous (h0 i (σ n)) (C * (R + 1))
    (hgb i (σ n) (R + 1) ((𝒜.formNorm_le (by linarith)).1 (hσR n).le))
  obtain ⟨φ, hφ, w, -, hw⟩ := exists_uniform_subseq (fun n i => cauchyT nodeKS_J (g i (σ n)))
    (C₃ * (C * (R + 1))) (fun n i => (hu n i).1) (fun n i => (hu n i).2)
  -- two members with close remainders
  set D := (∑ i, c i) * (Cb * 4) with hD
  have hD0 : 0 ≤ D := mul_nonneg (Finset.sum_nonneg fun i _ => hc0 i) (by positivity)
  set ε := 1 / (2 * (D + 1)) with hε
  have hεp : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hw ε hεp)
  have hne : φ N ≠ φ (N + 1) := (hφ (Nat.lt_succ_self N)).ne
  set S : ℕ → 𝒜.ι → Omega01 k := fun n i => remForm (𝒜.hol i) (𝒜.target i) (g i (σ n))
    (hg i (σ n)) (h0 i (σ n)) with hS
  have hSd : ∀ i, ‖S (φ N) i - S (φ (N + 1)) i‖ ≤ c i * (Cb * (4 * ε)) := fun i => by
    refine (𝒜.formNorm_le (mul_nonneg (hc0 i) (by positivity))).2 ?_
    have e : (S (φ N) i - S (φ (N + 1)) i).val = extE (𝒜.ψ i) (fun z =>
        bumpBar z * cauchy0 (g i (σ (φ N))) z - bumpBar z * cauchy0 (g i (σ (φ (N + 1)))) z) :=
      funext fun x => (extE_sub (fun z => bumpBar z * cauchy0 (g i (σ (φ N))) z)
        (fun z => bumpBar z * cauchy0 (g i (σ (φ (N + 1)))) z) x).symm
    rw [e]
    refine hc i _ _ (fun z hz => by rw [bumpBar_eq_zero' hz, zero_mul, zero_mul, sub_zero])
      fun z => ?_
    by_cases hz : ‖z‖ ≤ 2
    · rw [← mul_sub, norm_mul]
      refine mul_le_mul (hbump z) ?_ (norm_nonneg _) hCb
      have a1 := hN N le_rfl i z (mem_closedBall_zero_iff.2 hz)
      have a2 := hN (N + 1) (Nat.le_succ N) i z (mem_closedBall_zero_iff.2 hz)
      have a3 := hN N le_rfl i 0 (by simp)
      have a4 := hN (N + 1) (Nat.le_succ N) i 0 (by simp)
      rw [show cauchy0 (g i (σ (φ N))) z - cauchy0 (g i (σ (φ (N + 1)))) z =
        (cauchyT nodeKS_J (g i (σ (φ N))) z - w i z) -
          (cauchyT nodeKS_J (g i (σ (φ (N + 1)))) z - w i z) -
        ((cauchyT nodeKS_J (g i (σ (φ N))) 0 - w i 0) -
          (cauchyT nodeKS_J (g i (σ (φ (N + 1)))) 0 - w i 0)) by
        simp only [cauchy0]; ring]
      refine (norm_sub_le _ _).trans ?_
      have b1 := norm_sub_le (cauchyT nodeKS_J (g i (σ (φ N))) z - w i z)
        (cauchyT nodeKS_J (g i (σ (φ (N + 1)))) z - w i z)
      have b2 := norm_sub_le (cauchyT nodeKS_J (g i (σ (φ N))) 0 - w i 0)
        (cauchyT nodeKS_J (g i (σ (φ (N + 1)))) 0 - w i 0)
      linarith
    · rw [bumpBar_eq_zero' (not_le.1 hz), zero_mul, zero_mul, sub_zero, norm_zero]
      positivity
  have hsumd : ‖∑ i, S (φ N) i - ∑ i, S (φ (N + 1)) i‖ < 1 := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum fun i _ => hSd i).trans_lt ?_)
    rw [← Finset.sum_mul, show (∑ i, c i) * (Cb * (4 * ε)) = D * ε by rw [hD]; ring, hε,
      mul_one_div, div_lt_one (by positivity)]
    linarith
  -- the contradiction
  have hcls : ∀ n, H1.mk k Z (∑ i, S n i) = -f n := fun n => by
    have h1 : H1.mk k Z (σ n + ∑ i, S n i) = 0 := H1.mk_eq_zero.2 (hpar (σ n))
    have h2 : H1.mk k Z (σ n + ∑ i, S n i) = H1.mk k Z (σ n) + H1.mk k Z (∑ i, S n i) :=
      map_add (imDbar k Z).mkQ _ _
    rw [h2, hσ] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have h1 := hfd hne
  have h2 : f (φ N) - f (φ (N + 1)) =
      -H1.mk k Z (∑ i, S (φ N) i - ∑ i, S (φ (N + 1)) i) := by
    have h3 : H1.mk k Z (∑ i, S (φ N) i - ∑ i, S (φ (N + 1)) i) =
        H1.mk k Z (∑ i, S (φ N) i) - H1.mk k Z (∑ i, S (φ (N + 1)) i) :=
      map_sub (imDbar k Z).mkQ _ _
    rw [h3, hcls, hcls]; abel
  have h4 : ‖H1.mk k Z (∑ i, S (φ N) i - ∑ i, S (φ (N + 1)) i)‖ ≤
      ‖∑ i, S (φ N) i - ∑ i, S (φ (N + 1)) i‖ := Submodule.Quotient.norm_mk_le _ _
  have h5 : 1 ≤ ‖f (φ N) - f (φ (N + 1))‖ := h1
  rw [h2, norm_neg] at h5
  linarith

end DiscAtlas

/-- **`H¹(S, k, M, D)` is finite-dimensional**, for every complex structure `k` on a surface with stable
components (p. 15). -/
theorem finiteDimensional_H1 {P : Set X.S} (hPf : P.Finite) (hst : HasStableComponents X P)
    (k : AlmostComplexStructure E2 X.S) : FiniteDimensional ℂ (H1 k (P ∪ nodalPts X)) := by
  obtain ⟨𝒜⟩ := exists_discAtlas k (hPf.union (finite_nodalPts X))
  exact 𝒜.finiteDimensional_H1 fun V hV h => gamma0_isDbar_injective hPf hst k hV h

end GWMemoir.General
