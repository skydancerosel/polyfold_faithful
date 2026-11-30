import GWMemoir.SaQFredJVATrans
import GWMemoir.GlueCut

/-!
# Prop 4.12 (2) jointly in `a`: the translated multipliers are `C^∞` in the translation

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (2) (p. 107)
and its proof (pp. 168–169); the cut-offs `β_a(s) = β(s - R/2)` of (2.2) (p. 45).

The cut-off gluing multiplies the neck blocks by translates `χ(s - c)` of given functions
(`β_R = β(· - R/2)`, `1 - β_R`, `β_{R+4}`).  Unlike the translation of the blocks themselves,
the translation of a multiplier is smooth in operator norm on each level.

* `saQJVA_CBdd χ`: `χ` smooth with every derivative bounded on `ℝ`; closed under translation
  (`saQJVA_CBdd.shift`) and derivative (`saQJVA_CBdd.deriv`); `F ∘ β` is in the class for every
  cut-off `β` and smooth `F` (`saQJVA_cbdd_Fβ`).
* `saQJVA_mulT hχ k hδ c = [u ↦ χ(s - c) u]` on `H^{k,δ}(ℝ × S¹)`.
* `saQJVA_norm_mulT_rem_le`: the Taylor remainder of `c ↦ saQJVA_mulT c` in operator norm is
  at most `multK k M · N_k · h²`, with `M` a bound of the derivatives of `χ` up to order `k + 2`
  and `multK` the constant of the multiplier bound `Neck.norm_mulHL_le`.
* **`saQJVA_hasDerivAt_mulT`**: `d/dc [χ(· - c) ·] = -[χ'(· - c) ·]` in operator norm, and
  **`saQJVA_contDiff_mulT`**: `c ↦ [χ(· - c) ·]` is `C^∞` into `L(H^{k,δ}, H^{k,δ})`.
* `saQJVA_contDiff_mulβ`: for the cut-offs, `R ↦ [F(β_R) ·]` and `R ↦ [F(β_{R+4}) ·]` are `C^∞`
  on every level.
* `saQJVA_mulSc`: the family as sc-operators on `H^{ℓ+m,δ_m}(ℝ × S¹)` (commuting with the
  level inclusions), and **`saQJVA_mul_isScSmooth`**: `(c, u) ↦ χ(s - c) u` is sc-smooth on
  `ℝ ⊕ H^{ℓ+m,δ_m}(ℝ × S¹)`, with no loss of level.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory Asymptotics
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (Zs famMap famDom ofValSc δ_nonneg mulHL val_mulHL val_mulHL_eq multK
  IsCutoff βa multβ toBase_famMap levelMap_famMap)

noncomputable section

namespace GWMemoir

/-! ## 1. Smooth functions with all derivatives bounded -/

/-- `χ` is smooth and every derivative of `χ` is bounded on `ℝ`. -/
structure saQJVA_CBdd (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  bdd : ∀ i : ℕ, ∃ C, ∀ s, |iteratedDeriv i χ s| ≤ C

namespace saQJVA_CBdd

variable {χ : ℝ → ℝ}

lemma bound_le (h : saQJVA_CBdd χ) (k : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ i ≤ k, ∀ s, |iteratedDeriv i χ s| ≤ M := by
  induction k with
  | zero =>
    obtain ⟨C, hC⟩ := h.bdd 0
    refine ⟨max C 0, le_max_right _ _, fun i hi s => ?_⟩
    obtain rfl : i = 0 := by omega
    exact (hC s).trans (le_max_left _ _)
  | succ k ih =>
    obtain ⟨M, hM0, hM⟩ := ih
    obtain ⟨C, hC⟩ := h.bdd (k + 1)
    refine ⟨max M C, le_max_of_le_left hM0, fun i hi s => ?_⟩
    rcases Nat.lt_or_ge i (k + 1) with h' | h'
    · exact (hM i (by omega) s).trans (le_max_left _ _)
    · obtain rfl : i = k + 1 := by omega
      exact (hC s).trans (le_max_right _ _)

lemma mult (h : saQJVA_CBdd χ) (k : ℕ) : Mult k χ :=
  ⟨h.smooth, let ⟨M, _, hM⟩ := h.bound_le k; ⟨M, hM⟩⟩

lemma shift (h : saQJVA_CBdd χ) (c : ℝ) : saQJVA_CBdd fun s => χ (s - c) where
  smooth := h.smooth.comp (contDiff_id.sub contDiff_const)
  bdd i := by
    obtain ⟨C, hC⟩ := h.bdd i
    exact ⟨C, fun s => by rw [iteratedDeriv_comp_sub_const]; exact hC _⟩

lemma deriv (h : saQJVA_CBdd χ) : saQJVA_CBdd (deriv χ) where
  smooth := (contDiff_infty_iff_deriv.1 h.smooth).2
  bdd i := by
    obtain ⟨C, hC⟩ := h.bdd (i + 1)
    exact ⟨C, fun s => by rw [← iteratedDeriv_succ']; exact hC s⟩

end saQJVA_CBdd

/-- **The cut-offs are in the class**: `F ∘ β` for a cut-off `β` and a smooth `F`. -/
theorem saQJVA_cbdd_Fβ {β F : ℝ → ℝ} (hβ : IsCutoff β) (hF : ContDiff ℝ ∞ F) :
    saQJVA_CBdd fun s => F (β s) := by
  have e : (fun s => F (βa β 0 s)) = fun s => F (β s) := by
    funext s; simp [βa]
  refine ⟨hF.comp hβ.smooth, fun i => ?_⟩
  obtain ⟨C, hC⟩ := (multβ hβ 0 hF i).bdd
  rw [e] at hC
  exact ⟨C, hC i le_rfl⟩

/-! ## 2. A second-order Taylor bound -/

/-- `|f(y + h) - f(y) - h f'(y)| ≤ M h²` when `|f''| ≤ M`. -/
lemma saQJVA_taylor {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {M : ℝ}
    (hM : ∀ t, |deriv (deriv f) t| ≤ M) (y h : ℝ) :
    |f (y + h) - f y - h * deriv f y| ≤ M * h ^ 2 := by
  have hf1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hd1 : Differentiable ℝ (deriv f) := hf1.differentiable (by simp)
  have hlip : ∀ a b, |deriv f a - deriv f b| ≤ M * |a - b| := fun a b => by
    have := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ => hd1 x)
      (fun x _ => (hM x : ‖deriv (deriv f) x‖ ≤ M)) (mem_univ b) (mem_univ a)
    simpa [Real.norm_eq_abs] using this
  set φ : ℝ → ℝ := fun t => f (y + t) - t * deriv f y
  have hφ : ∀ t, HasDerivAt φ (deriv f (y + t) - deriv f y) t := fun t =>
    ((hd (y + t)).hasDerivAt.comp_const_add y t).sub (hasDerivAt_mul_const (deriv f y))
  have hb : ∀ t ∈ uIcc 0 h, ‖deriv φ t‖ ≤ M * |h| := fun t ht => by
    rw [(hφ t).deriv, Real.norm_eq_abs]
    refine (hlip _ _).trans ?_
    have h1 : |t - 0| ≤ |h - 0| := abs_sub_left_of_mem_uIcc ht
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    rw [sub_zero, sub_zero] at h1
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left h1 hM0
  have := (convex_uIcc 0 h).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hφ t).differentiableAt) hb left_mem_uIcc right_mem_uIcc
  have e : φ h - φ 0 = f (y + h) - f y - h * deriv f y := by
    simp only [φ, add_zero, zero_mul, sub_zero]; ring
  rw [e, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at this
  calc _ ≤ M * |h| * |h| := this
    _ = M * h ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-! ## 3. The translated multipliers -/

section Ops

variable {χ : ℝ → ℝ} (hχ : saQJVA_CBdd χ) (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)

/-- **`u ↦ χ(s - c) u`** on `H^{k,δ}(ℝ × S¹)`. -/
def saQJVA_mulT (c : ℝ) : H k hδ →L[ℝ] H k hδ :=
  mulHL (fun s => χ (s - c)) ((hχ.shift c).mult k)

/-- The remainder `χ(s - c - h) - χ(s - c) + h χ'(s - c)`. -/
def saQJVA_rem (c h s : ℝ) : ℝ := χ (s - (c + h)) - χ (s - c) + h * deriv χ (s - c)

include hχ in
lemma saQJVA_contDiff_rem (c h : ℝ) : ContDiff ℝ ∞ (saQJVA_rem (χ := χ) c h) :=
  ((hχ.shift (c + h)).smooth.sub (hχ.shift c).smooth).add
    (contDiff_const.mul (hχ.deriv.shift c).smooth)

include hχ in
lemma saQJVA_iteratedDeriv_rem (c h : ℝ) (i : ℕ) (s : ℝ) :
    iteratedDeriv i (saQJVA_rem (χ := χ) c h) s =
      iteratedDeriv i χ (s - (c + h)) - iteratedDeriv i χ (s - c) +
        h * iteratedDeriv (i + 1) χ (s - c) := by
  have h1 : ContDiffAt ℝ i (fun s => χ (s - (c + h))) s :=
    ((hχ.shift (c + h)).smooth.of_le (by exact_mod_cast le_top)).contDiffAt
  have h2 : ContDiffAt ℝ i (fun s => χ (s - c)) s :=
    ((hχ.shift c).smooth.of_le (by exact_mod_cast le_top)).contDiffAt
  have h3 : ContDiffAt ℝ i (fun s => deriv χ (s - c)) s :=
    ((hχ.deriv.shift c).smooth.of_le (by exact_mod_cast le_top)).contDiffAt
  have e : saQJVA_rem (χ := χ) c h =
      fun s => (χ (s - (c + h)) - χ (s - c)) + h * deriv χ (s - c) := rfl
  rw [e, iteratedDeriv_fun_add (h1.sub h2) (contDiffAt_const.mul h3),
    iteratedDeriv_fun_sub h1 h2, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_sub_const, iteratedDeriv_comp_sub_const,
    iteratedDeriv_comp_sub_const, iteratedDeriv_succ']

include hχ in
lemma saQJVA_rem_bound {M : ℝ} (hM : ∀ i ≤ k + 2, ∀ s, |iteratedDeriv i χ s| ≤ M) (c h : ℝ) :
    ∀ i ≤ k, ∀ s, |iteratedDeriv i (saQJVA_rem (χ := χ) c h) s| ≤ M * h ^ 2 := by
  intro i hi s
  rw [saQJVA_iteratedDeriv_rem hχ c h i s]
  have hf : ContDiff ℝ ∞ (iteratedDeriv i χ) := contDiff_iteratedDeriv hχ.smooth i
  have h2 : ∀ t, |deriv (deriv (iteratedDeriv i χ)) t| ≤ M := fun t => by
    rw [← iteratedDeriv_succ, ← iteratedDeriv_succ]
    exact hM (i + 1 + 1) (by omega) t
  have := saQJVA_taylor hf h2 (s - c) (-h)
  rw [← iteratedDeriv_succ] at this
  have e : s - c + -h = s - (c + h) := by ring
  rw [e] at this
  calc _ = |iteratedDeriv i χ (s - (c + h)) - iteratedDeriv i χ (s - c) -
        -h * iteratedDeriv (i + 1) χ (s - c)| := by ring_nf
    _ ≤ M * (-h) ^ 2 := this
    _ = M * h ^ 2 := by ring

include hχ in
lemma saQJVA_mult_rem (c h : ℝ) : Mult k (saQJVA_rem (χ := χ) c h) := by
  obtain ⟨M, -, hM⟩ := hχ.bound_le (k + 2)
  exact ⟨saQJVA_contDiff_rem hχ c h, ⟨M * h ^ 2, saQJVA_rem_bound hχ k hM c h⟩⟩

/-- The remainder operator is multiplication by the remainder function. -/
lemma saQJVA_mulT_rem (c h : ℝ) (u : H k hδ) :
    saQJVA_mulT hχ k hδ (c + h) u - saQJVA_mulT hχ k hδ c u -
        h • (-(saQJVA_mulT hχ.deriv k hδ c u)) =
      mulHL (saQJVA_rem c h) (saQJVA_mult_rem hχ k c h) u := by
  apply valCLM_injective
  apply Lp.ext
  simp only [map_sub, map_smul, map_neg]
  filter_upwards [Lp.coeFn_sub (valCLM k hδ (saQJVA_mulT hχ k hδ (c + h) u) -
      valCLM k hδ (saQJVA_mulT hχ k hδ c u))
      (h • -valCLM k hδ (saQJVA_mulT hχ.deriv k hδ c u)),
    Lp.coeFn_sub (valCLM k hδ (saQJVA_mulT hχ k hδ (c + h) u))
      (valCLM k hδ (saQJVA_mulT hχ k hδ c u)),
    Lp.coeFn_smul h (-valCLM k hδ (saQJVA_mulT hχ.deriv k hδ c u)),
    Lp.coeFn_neg (valCLM k hδ (saQJVA_mulT hχ.deriv k hδ c u)),
    val_mulHL _ ((hχ.shift (c + h)).mult k) u, val_mulHL _ ((hχ.shift c).mult k) u,
    val_mulHL _ ((hχ.deriv.shift c).mult k) u,
    val_mulHL _ (saQJVA_mult_rem hχ k c h) u] with x e1 e2 e3 e4 e5 e6 e7 e8
  rw [e1, Pi.sub_apply, e2, Pi.sub_apply, e3, Pi.smul_apply, e4, Pi.neg_apply]
  rw [e8]
  change (valCLM k hδ (mulHL _ ((hχ.shift (c + h)).mult k) u) : ℝ × ℝ → ℝ) x -
      (valCLM k hδ (mulHL _ ((hχ.shift c).mult k) u) : ℝ × ℝ → ℝ) x -
      h • -(valCLM k hδ (mulHL _ ((hχ.deriv.shift c).mult k) u) : ℝ × ℝ → ℝ) x = _
  rw [e5, e6, e7, saQJVA_rem, smul_eq_mul]
  ring

/-- **The Taylor remainder in operator norm**: with `M` a bound of `|χ^{(i)}|`, `i ≤ k + 2`,
`‖χ(· - c - h) - χ(· - c) + h χ'(· - c)‖_{L(H^{k,δ})} ≤ multK k M · N_k · h²`. -/
theorem saQJVA_norm_mulT_rem_le {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i ≤ k + 2, ∀ s, |iteratedDeriv i χ s| ≤ M) (c h : ℝ) :
    ‖saQJVA_mulT hχ k hδ (c + h) - saQJVA_mulT hχ k hδ c -
        h • (-(saQJVA_mulT hχ.deriv k hδ c))‖ ≤
      multK k M * Fintype.card (CylinderSobolev.idx k) * h ^ 2 := by
  have hK : 0 ≤ multK k M * Fintype.card (CylinderSobolev.idx k) * h ^ 2 :=
    mul_nonneg (mul_nonneg (Neck.multK_nonneg k hM0) (Nat.cast_nonneg _)) (sq_nonneg h)
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun u => ?_
  have e : (saQJVA_mulT hχ k hδ (c + h) - saQJVA_mulT hχ k hδ c -
      h • (-(saQJVA_mulT hχ.deriv k hδ c))) u =
      mulHL (saQJVA_rem c h) (saQJVA_mult_rem hχ k c h) u := by
    rw [← saQJVA_mulT_rem]; rfl
  rw [e]
  refine (Neck.norm_mulHL_le _ (mul_nonneg hM0 (sq_nonneg h))
    (saQJVA_rem_bound hχ k hM c h) u).trans (le_of_eq ?_)
  simp only [multK]; ring

/-- **`d/dc [χ(· - c) ·] = -[χ'(· - c) ·]`** in the operator norm of `L(H^{k,δ}, H^{k,δ})`. -/
theorem saQJVA_hasDerivAt_mulT (c : ℝ) :
    HasDerivAt (saQJVA_mulT hχ k hδ) (-(saQJVA_mulT hχ.deriv k hδ c)) c := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  obtain ⟨M, hM0, hM⟩ := hχ.bound_le (k + 2)
  refine (IsBigO.of_bound (multK k M * Fintype.card (CylinderSobolev.idx k))
    (Eventually.of_forall fun h => ?_)).trans_isLittleO (isLittleO_pow_id one_lt_two)
  rw [norm_pow, Real.norm_eq_abs, sq_abs]
  exact saQJVA_norm_mulT_rem_le hχ k hδ hM0 hM c h

lemma saQJVA_deriv_mulT :
    deriv (saQJVA_mulT hχ k hδ) = fun c => -(saQJVA_mulT hχ.deriv k hδ c) :=
  funext fun c => (saQJVA_hasDerivAt_mulT hχ k hδ c).deriv

lemma saQJVA_differentiable_mulT : Differentiable ℝ (saQJVA_mulT hχ k hδ) :=
  fun c => (saQJVA_hasDerivAt_mulT hχ k hδ c).differentiableAt

end Ops

/-- **`c ↦ [u ↦ χ(s - c) u]` is `C^∞`** from `ℝ` into `L(H^{k,δ}, H^{k,δ})` (operator norm). -/
theorem saQJVA_contDiff_mulT (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ {χ : ℝ → ℝ} (hχ : saQJVA_CBdd χ), ContDiff ℝ ∞ (saQJVA_mulT hχ k hδ) := by
  intro χ hχ
  rw [contDiff_infty]
  intro n
  induction n generalizing χ with
  | zero => exact contDiff_zero.2 (saQJVA_differentiable_mulT hχ k hδ).continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨saQJVA_differentiable_mulT hχ k hδ, fun h => absurd h (by simp), ?_⟩
    rw [saQJVA_deriv_mulT]
    exact (ih hχ.deriv).neg

/-! ## 4. The cut-offs `F(β_R)` -/

section Cutoff

variable {β F : ℝ → ℝ} (hβ : IsCutoff β) (hF : ContDiff ℝ ∞ F) (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)

/-- `F(β_R) = (F ∘ β)(· - R/2)`. -/
lemma saQJVA_mulβ_eq (R : ℝ) :
    (mulHL (fun s => F (βa β R s)) (multβ hβ R hF k) : H k hδ →L[ℝ] H k hδ) =
      saQJVA_mulT (saQJVA_cbdd_Fβ hβ hF) k hδ (R / 2) := rfl

/-- **`R ↦ [F(β_R) ·]` is `C^∞`** into `L(H^{k,δ}, H^{k,δ})`, for every cut-off `β` and smooth
`F`; its derivative is `-½ [(F ∘ β)'(· - R/2) ·]` (`saQJVA_hasDerivAt_mulT`). -/
theorem saQJVA_contDiff_mulβ :
    ContDiff ℝ ∞ fun R =>
      (mulHL (fun s => F (βa β R s)) (multβ hβ R hF k) : H k hδ →L[ℝ] H k hδ) :=
  (saQJVA_contDiff_mulT k hδ (saQJVA_cbdd_Fβ hβ hF)).comp (contDiff_id.div_const 2)

/-- The same for `β_{R+4}`. -/
theorem saQJVA_contDiff_mulβ4 :
    ContDiff ℝ ∞ fun R =>
      (mulHL (fun s => F (βa β (R + 4) s)) (multβ hβ (R + 4) hF k) : H k hδ →L[ℝ] H k hδ) :=
  (saQJVA_contDiff_mulβ hβ hF k hδ).comp (contDiff_id.add contDiff_const)

end Cutoff

/-! ## 5. On the scale -/

section Scale

variable {χ : ℝ → ℝ} (hχ : saQJVA_CBdd χ) (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- `u ↦ χ(s - c) u` as an sc-operator on `H^{ℓ+m,δ_m}(ℝ × S¹)`: the level maps commute with
the inclusions. -/
def saQJVA_mulSc (c : ℝ) : ScOperator (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) :=
  ofValSc (fun m => saQJVA_mulT hχ (ℓ + m) (δ_nonneg δ h0 hmono m) c)
    fun _ _ _ h => val_mulHL_eq _ _ _ _ _ h

lemma saQJVA_mulSc_apply (c : ℝ) (m : ℕ) (u : (Zs δ h0 hmono ℓ) m) :
    saQJVA_mulSc hχ ℓ δ h0 hmono c m u = mulHL (fun s => χ (s - c)) ((hχ.shift c).mult _) u :=
  rfl

/-- **`(c, u) ↦ χ(s - c) u` is sc-smooth** on `ℝ ⊕ H^{ℓ+m,δ_m}(ℝ × S¹)`: on every level it is
`C^∞` (`saQJVA_contDiff_mulT`), and it commutes with the inclusions. -/
theorem saQJVA_mul_isScSmooth :
    IsScSmooth (univ : Set (((ScBanach.const ℝ).prod (Zs δ h0 hmono ℓ)) 0))
      (famMap (saQJVA_mulSc hχ ℓ δ h0 hmono)) := by
  refine IsScSmooth.of_contDiffOn_levels (isScDomain_univ _)
    (fun m x _ => ⟨_, toBase_famMap _ m x⟩) fun m => ?_
  have e : levelMap (famMap (saQJVA_mulSc hχ ℓ δ h0 hmono)) m =
      fun x => saQJVA_mulSc hχ ℓ δ h0 hmono x.1 m x.2 :=
    funext (levelMap_famMap _ m)
  rw [e]
  exact (((saQJVA_contDiff_mulT (ℓ + m) (δ_nonneg δ h0 hmono m) hχ).comp
    contDiff_fst).clm_apply contDiff_snd).contDiffOn

end Scale

end GWMemoir
