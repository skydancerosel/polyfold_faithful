import SFT.Building.PiecesNearNeck
import SFT.Building.TransitionPunctures

/-!
# The tails of convergent remainders

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, (2.4), (2.5) (gluing with `β`); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*
(arXiv 1808.07147), Lectures 7, 8 and Section 17. The argument is ours.

If trivial cylinders are inserted into a long neck or at a puncture, the remainder on the long neck is read again from the ends of the new, shorter necks. No equation is used, only the convergence
`h_i → h` of the remainders in the weighted space `H^{3,δ₀}` on the half-cylinder.

* `BddCuts χ`: a family of smooth functions on `ℝ` whose derivatives up to order `3` have a common bound; products, translates and reflections.
* **`tendsto_mul_shift`**: let `w_i → w` in `H^{k,d}(ℝ × S¹)`, and let on the supports of `χ_i` the distance `|s - R_i|` tend to `∞` and be at least `|s| - A`. Then `χ_i(s) w_i(s - R_i, t - ϑ_i) → 0` in `H^{k,d}`.
* On half-cylinders, for `h_i → h` and `R_i → ∞`: **`exists_tail_forward`**: `h_i(R_i + s, ϑ_i + t) → 0`; **`exists_tail_back`**: `χ_i(s) h_i(R_i - s, ϑ_i - t) → 0`, if `χ_i = 0` for `s ≥ R_i/2 + A`;
  **`exists_tail_cut`**: `χ_i h_i → h`, if `χ_i = 1` for `s ≤ T_i`, `T_i → ∞`.
* **`exists_subneck_tail`**, **`exists_subneck_first`**: the remainder `β h^x + (1 - β) h^y` of a neck of length `R_i`, read on `[L_i, L_i + ℓ_i]`, `ℓ_i → ∞`, and cut off in the middle of this part. If `L_i → ∞` it tends to `0`, if `L_i = 0` it tends to the
  limit of `h^x`. The other end of the part is the same statement with `h^x`, `h^y` exchanged (`glRem_rev`).
* `exists_tendsto_neg`: the change of the direction, for convergent families.
* **`exists_ifaceVal_of_cut`**: if the two halves of the remainder of a neck converge in the weighted space, the neck has coordinates `(r_i, P_i, h_i)` of our charts which converge.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold ENNReal
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit

noncomputable section

namespace SFT

variable {ι : Type*} {l : Filter ι}

/-! ## 1. Bounded families of cut-off functions -/

/-- **Smooth functions `χ_i` on `ℝ` whose derivatives up to order `3` have a common bound.** -/
structure BddCuts (χ : ι → ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (χ i)
  bdd : ∃ C, 0 ≤ C ∧ ∀ i, ∀ j ≤ 3, ∀ s, |iteratedDeriv j (χ i) s| ≤ C

namespace BddCuts

variable {χ ψ : ι → ℝ → ℝ}

theorem mult (h : BddCuts χ) (i : ι) : Mult 3 (χ i) := ⟨h.smooth i, let ⟨C, _, hC⟩ := h.bdd; ⟨C, hC i⟩⟩

/-- One function, translated by `R_i`. -/
theorem comp_sub {f : ℝ → ℝ} (hf : Mult 3 f) (R : ι → ℝ) : BddCuts fun i s => f (s - R i) := by
  obtain ⟨C, hC⟩ := hf.bdd
  refine ⟨fun i => hf.smooth.comp (contDiff_id.sub contDiff_const), |C|, abs_nonneg _, fun i j hj s => ?_⟩
  rw [iteratedDeriv_comp_sub_const]
  exact (hC j hj _).trans (le_abs_self C)

/-- One function, reflected and translated by `R_i`. -/
theorem comp_rev {f : ℝ → ℝ} (hf : Mult 3 f) (R : ι → ℝ) : BddCuts fun i s => f (R i - s) := by
  obtain ⟨C, hC⟩ := hf.bdd
  refine ⟨fun i => hf.smooth.comp (contDiff_const.sub contDiff_id), |C|, abs_nonneg _, fun i j hj s => ?_⟩
  rw [iteratedDeriv_comp_const_sub]
  simp only [smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact (hC j hj _).trans (le_abs_self C)

theorem const {f : ℝ → ℝ} (hf : Mult 3 f) : BddCuts fun _ : ι => f := by
  simpa using comp_sub (ι := ι) hf fun _ => 0

theorem mul (h : BddCuts χ) (h' : BddCuts ψ) : BddCuts fun i s => χ i s * ψ i s := by
  obtain ⟨C, hC0, hC⟩ := h.bdd
  obtain ⟨D, hD0, hD⟩ := h'.bdd
  refine ⟨fun i => (h.smooth i).mul (h'.smooth i), 8 * (C * D), by positivity, fun i j hj s => ?_⟩
  have h1 := norm_iteratedFDeriv_mul_le (n := j) (N := ∞) (h.smooth i) (h'.smooth i) s (by exact_mod_cast le_top)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h1
  refine h1.trans ?_
  calc _ ≤ ∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) * (C * D) := Finset.sum_le_sum fun m hm => by
        have hm' := Finset.mem_range_succ_iff.1 hm
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hC i m (by omega) s) (hD i _ (by omega) s) (abs_nonneg _) hC0) (Nat.cast_nonneg _)
    _ = 2 ^ j * (C * D) := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; rfl
    _ ≤ 8 * (C * D) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (2 : ℝ) ^ j ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hj
          _ = 8 := by norm_num

theorem one_sub (h : BddCuts χ) : BddCuts fun i s => 1 - χ i s := by
  obtain ⟨C, hC0, hC⟩ := h.bdd
  refine ⟨fun i => contDiff_const.sub (h.smooth i), 1 + C, by positivity, fun i j hj s => ?_⟩
  rcases j with _ | j
  · have := hC i 0 (by omega) s
    simp only [iteratedDeriv_zero] at this ⊢
    exact (abs_sub _ _).trans (by rw [abs_one]; linarith)
  · rw [iteratedDeriv_succ', show deriv (fun s => 1 - χ i s) = fun s => -deriv (χ i) s from funext fun s => deriv_const_sub _, iteratedDeriv_fun_neg, abs_neg, ← iteratedDeriv_succ']
    exact (hC i _ hj s).trans (by linarith)

end BddCuts

/-- The cut-off function of `s`, `0` for `s ≤ -1` and `1` for `s ≥ 0`. -/
def leftCut (s : ℝ) : ℝ := Real.smoothTransition (s + 1)

lemma leftCut_one {s : ℝ} (hs : 0 ≤ s) : leftCut s = 1 := Real.smoothTransition.one_of_one_le (by linarith)

lemma leftCut_zero {s : ℝ} (hs : s ≤ -1) : leftCut s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

/-- A smooth function which is constant for `s ≤ a` and for `s ≥ b` is a multiplier. -/
theorem mult_of_const {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a b c d : ℝ} (ha : ∀ s ≤ a, f s = c) (hb : ∀ s, b ≤ s → f s = d) (m : ℕ) : Mult m f := by
  have hs : ∀ s, s ∉ Icc a b → deriv f s = 0 := fun s hs => by
    rcases lt_or_ge s a with h | h
    · rw [((show f =ᶠ[𝓝 s] fun _ => c by filter_upwards [Iio_mem_nhds h] with x hx using ha x (le_of_lt hx))).deriv_eq, deriv_const]
    · have h' : b < s := not_le.1 fun h' => hs ⟨h, h'⟩
      rw [((show f =ᶠ[𝓝 s] fun _ => d by filter_upwards [Ioi_mem_nhds h'] with x hx using hb x (le_of_lt hx))).deriv_eq, deriv_const]
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := min a b) (b := max a b)).exists_bound_of_continuousOn hf.continuous.continuousOn
  refine mult_of_deriv hf (C := max K (max |c| |d|)) (fun s => ?_) (HasCompactSupport.intro isCompact_Icc fun s h => hs s h) m
  rcases lt_or_ge s (min a b) with h | h
  · rw [ha s (h.le.trans (min_le_left _ _))]; exact (le_max_left _ _).trans (le_max_right _ _)
  rcases lt_or_ge (max a b) s with h' | h'
  · rw [hb s ((le_max_right _ _).trans h'.le)]; exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (hK s ⟨h, h'⟩).trans (le_max_left _ _)

lemma mult_leftCut (m : ℕ) : Mult m leftCut :=
  mult_of_const (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)) (a := -1) (b := 0) (fun _ => leftCut_zero) (fun _ => leftCut_one) m

/-! ## 2. The estimate on the cylinder -/

/-- **The uniform estimate**: if `|s| ≤ |s - R| + A` on the support of `χ`, then `‖χ(s) u(s - R, t - ϑ)‖ ≤ K ‖u‖` with a constant which depends only on `A`, the bounds of the derivatives of `χ`, and the space. -/
theorem norm_mul_shift_le {k : ℕ} {d : ℝ} {hd : 0 ≤ d} {C A : ℝ} (hC0 : 0 ≤ C) {χ : ℝ → ℝ} (hχ : Mult k χ) (hC : ∀ j ≤ k, ∀ s, |iteratedDeriv j χ s| ≤ C) {R : ℝ} (ϑ : ℝ)
    (h : ∀ s, χ s ≠ 0 → |s| ≤ |s - R| + A) (u : H k hd) : ‖mulHL χ hχ (shH R ϑ u)‖ ≤ multK k (C * Real.exp (d * A)) * Fintype.card (idx k) * ‖u‖ := by
  have hsupp : ∀ j, ∀ s, iteratedDeriv j χ s ≠ 0 → |s| ≤ |s - R| + A := fun j s hs => by
    have h1 : s ∈ tsupport χ := by
      by_contra h1
      have h2 : χ =ᶠ[𝓝 s] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 h1
      exact hs (by rw [h2.iteratedDeriv_eq]; simp)
    have h2 : IsClosed {s : ℝ | |s| ≤ |s - R| + A} := isClosed_le continuous_abs (by fun_prop)
    exact closure_minimal (fun s hs => h s hs) h2 h1
  have h1 := guSum_mulHL («ω» := fun s => guE d (s - R)) (ω' := guE d) (measurable_guE_sub d R) hχ (M := C * Real.exp (d * A)) (by positivity)
    (multHyp hC0 (Real.exp_pos _).le hC (fun s => (guE_pos _ s).le) fun j _ s => by
      by_cases h0 : iteratedDeriv j χ s = 0
      · exact Or.inl h0
      · refine Or.inr ?_
        unfold guE
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith [hsupp j s h0])) (shH R ϑ u)
  have h2 := guSum_shH («ω» := guE d) (ω' := fun s => guE d (s - R)) (measurable_guE d) (c := R) (fun s => le_rfl) ϑ u
  have h3 := (ofReal_norm_le_guSum _).trans (h1.trans (mul_le_mul_right (h2.trans (guSum_guE_le u)) _))
  have hK : 0 ≤ multK k (C * Real.exp (d * A)) := multK_nonneg k (by positivity)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hK, ← mul_assoc] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3

/-- **Tails tend to `0`.** Let `w_i → w` in `H^{k,d}(ℝ × S¹)`. If on the supports of the cut-off functions `χ_i` the distance `|s - R_i|` is at least `|s| - A` and tends to `∞`, then `χ_i(s) w_i(s - R_i, t - ϑ_i) → 0` in `H^{k,d}`. -/
theorem tendsto_mul_shift {k : ℕ} (hk : 2 ≤ k) {d : ℝ} {hd : 0 ≤ d} {w : ι → H k hd} {w₀ : H k hd} (hw : Tendsto w l (𝓝 w₀)) {χ : ι → ℝ → ℝ} (hχ : ∀ i, Mult k (χ i)) {C A : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i, ∀ j ≤ k, ∀ s, |iteratedDeriv j (χ i) s| ≤ C) {R ϑ : ι → ℝ} (h1 : ∀ᶠ i in l, ∀ s, χ i s ≠ 0 → |s| ≤ |s - R i| + A) (h2 : ∀ T, ∀ᶠ i in l, ∀ s, χ i s ≠ 0 → T ≤ |s - R i|) :
    Tendsto (fun i => mulHL (χ i) (hχ i) (shH (R i) (ϑ i) (w i))) l (𝓝 0) := by
  set K : ℝ := multK k (C * Real.exp (d * A)) * Fintype.card (idx k) with hK
  have hK0 : 0 ≤ K := mul_nonneg (multK_nonneg k (by positivity)) (Nat.cast_nonneg _)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨_, ⟨φ, hφ, rfl⟩, hd1⟩ := Metric.mem_closure_iff.1 (dense_test k hd w₀) (ε / (2 * (K + 1))) (by positivity)
  obtain ⟨S, hS⟩ := hφ.bddSupp
  filter_upwards [h1, h2 (S + 1), Metric.tendsto_nhds.1 hw (ε / (2 * (K + 1))) (by positivity)] with i a1 a2 a3
  have e0 : mulHL (χ i) (hχ i) (shH (R i) (ϑ i) (toH k hd hφ)) = 0 := by
    refine H_ext_repC hk fun p => ?_
    rw [repC_mulHL, repC_shH', ← AddCircle.coe_sub, repC_toH]
    have e1 : repC hk (0 : H k hd) = 0 := by have := repC_smul hk 0 (0 : H k hd); rwa [zero_smul, zero_smul] at this
    rw [e1]
    by_cases h0 : χ i p.1 = 0
    · simp only [h0, zero_mul]; rfl
    · simp only [hS _ _ ((lt_add_one S).trans_le (a2 _ h0)), mul_zero]; rfl
  have e1 : mulHL (χ i) (hχ i) (shH (R i) (ϑ i) (w i)) = mulHL (χ i) (hχ i) (shH (R i) (ϑ i) (w i - toH k hd hφ)) := by rw [map_sub, map_sub, e0, sub_zero]
  rw [dist_zero_right, e1]
  have h3 := norm_mul_shift_le hC0 (hχ i) (hC i) (ϑ i) a1 (w i - toH k hd hφ)
  have h4 : ‖w i - toH k hd hφ‖ < ε / (K + 1) := by
    rw [← dist_eq_norm]
    refine (dist_triangle _ w₀ _).trans_lt ?_
    have : ε / (K + 1) = ε / (2 * (K + 1)) + ε / (2 * (K + 1)) := by field_simp; ring
    rw [this]
    exact add_lt_add a3 hd1
  calc _ ≤ K * ‖w i - toH k hd hφ‖ := h3
    _ ≤ (K + 1) * ‖w i - toH k hd hφ‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left h4 (by linarith)
    _ = ε := by field_simp

/-! ## 3. The tails on half-cylinders -/

section Half

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma crd_halfP_upP (u : Option (Fin N) → H (3 + 0) (δ_nonneg δ h0 hmono 0)) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (c : Option (Fin N)) :
    crd c (halfP (h0 := h0) (hmono := hmono) (fun c => qPo 3 δ h0 hmono 0 (u c)) (upP p)) = repC (two_le_three_add 0) (u c) (p.1, ((p.2 : ℝ) : S1)) := by
  rw [crd_halfP_mk, show ((upP p).1.1, (upP p).2) = (p.1, ((p.2 : ℝ) : S1)) from Prod.ext (max_eq_left hp) rfl]

lemma crd_halfN_dnP (u : Option (Fin N) → H (3 + 0) (δ_nonneg δ h0 hmono 0)) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (c : Option (Fin N)) :
    crd c (halfN (h0 := h0) (hmono := hmono) (fun c => qNo 3 δ h0 hmono 0 (u c)) (dnP p)) = repC (two_le_three_add 0) (u c) (-p.1, -((p.2 : ℝ) : S1)) := by
  rw [crd_halfN_mk, show ((dnP p).1.1, (dnP p).2) = (-p.1, -((p.2 : ℝ) : S1)) from Prod.ext (by change -(max p.1 0) = -p.1; rw [max_eq_left hp]) (AddCircle.coe_neg _)]

/-- Convergent families at a positive end have convergent representatives. -/
lemma exists_lifts {h : ι → (posSc N δ h0 hmono) 0} {h₀ : (posSc N δ h0 hmono) 0} (hh : Tendsto h l (𝓝 h₀)) :
    ∃ (u : ι → Option (Fin N) → H (3 + 0) (δ_nonneg δ h0 hmono 0)) (u₀ : Option (Fin N) → H (3 + 0) (δ_nonneg δ h0 hmono 0)), (∀ c, Tendsto (fun i => u i c) l (𝓝 (u₀ c))) ∧
      (∀ i, h i = fun c => qPo 3 δ h0 hmono 0 (u i c)) ∧ h₀ = fun c => qPo 3 δ h0 hmono 0 (u₀ c) := by
  choose u u₀ h1 h2 h3 using fun c => exists_tendsto_lift (qPo 3 δ h0 hmono 0) (Submodule.mkQ_surjective _) (tendsto_pi_nhds.1 hh c)
  exact ⟨fun i c => u c i, u₀, h1, fun i => funext fun c => (h2 c i).symm, funext fun c => (h3 c).symm⟩

lemma tendsto_mkP {u : ι → Option (Fin N) → H (3 + 0) (δ_nonneg δ h0 hmono 0)} {u₀ : Option (Fin N) → H (3 + 0) (δ_nonneg δ h0 hmono 0)} (hu : ∀ c, Tendsto (fun i => u i c) l (𝓝 (u₀ c))) :
    Tendsto (fun i => (fun c => qPo 3 δ h0 hmono 0 (u i c) : (posSc N δ h0 hmono) 0)) l (𝓝 fun c => qPo 3 δ h0 hmono 0 (u₀ c)) :=
  tendsto_pi_nhds.2 fun c => ((qPo 3 δ h0 hmono 0).continuous.tendsto _).comp (hu c)

lemma tendsto_mkP_zero {u : ι → Option (Fin N) → H (3 + 0) (δ_nonneg δ h0 hmono 0)} (hu : ∀ c, Tendsto (fun i => u i c) l (𝓝 0)) :
    Tendsto (fun i => (fun c => qPo 3 δ h0 hmono 0 (u i c) : (posSc N δ h0 hmono) 0)) l (𝓝 0) :=
  tendsto_pi_nhds.2 fun c => by
    have h := ((qPo 3 δ h0 hmono 0).continuous.tendsto _).comp (hu c)
    rwa [map_zero] at h

/-- **The tail, read from a point `R_i → ∞` on.** -/
theorem exists_tail_forward {χ : ι → ℝ → ℝ} (hχ : BddCuts χ) {h : ι → (posSc N δ h0 hmono) 0} {h₀ : (posSc N δ h0 hmono) 0} (hh : Tendsto h l (𝓝 h₀)) {R : ι → ℝ} (ϑ : ι → ℝ) (hR : Tendsto R l atTop) :
    ∃ g : ι → (posSc N δ h0 hmono) 0, Tendsto g l (𝓝 0) ∧ ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → halfP (g i) (upP p) = χ i p.1 • halfP (h i) (upP (R i + p.1, ϑ i + p.2)) := by
  obtain ⟨u, u₀, h1, h2, h3⟩ := exists_lifts hh
  have hc := (BddCuts.const (ι := ι) (mult_leftCut 3)).mul hχ
  obtain ⟨C, hC0, hC⟩ := hc.bdd
  refine ⟨fun i c => qPo 3 δ h0 hmono 0 (mulHL _ (hc.mult i) (shH (-R i) (-ϑ i) (u i c))), ?_, ?_⟩
  · refine tendsto_mkP_zero fun c => tendsto_mul_shift (two_le_three_add 0) (h1 c) hc.mult hC0 hC (A := 2) ?_ fun T => ?_
    · filter_upwards [hR.eventually_ge_atTop 0] with i hi s hs
      have : -1 < s := not_le.1 fun h => hs (by simp only [leftCut_zero h, zero_mul])
      have h4 := le_abs_self (s - -R i)
      exact abs_le.2 ⟨by linarith [abs_nonneg (s - -R i)], by linarith⟩
    · filter_upwards [hR.eventually_ge_atTop (T + 1)] with i hi s hs
      have : -1 < s := not_le.1 fun h => hs (by simp only [leftCut_zero h, zero_mul])
      exact le_trans (by linarith) (le_abs_self (s - -R i))
  · filter_upwards [hR.eventually_ge_atTop 0] with i hi p hp
    refine crd_ext fun c => ?_
    rw [crd_halfP_upP _ hp, crd_smul, h2 i, crd_halfP_upP _ (show 0 ≤ (R i + p.1, ϑ i + p.2).1 from add_nonneg hi hp), repC_mulHL, repC_shH', leftCut_one hp, one_mul, ← AddCircle.coe_sub]
    simp only [sub_neg_eq_add, add_comm]

/-- **The tail, read backwards from a point `R_i → ∞`**, up to beyond the middle. -/
theorem exists_tail_back {χ : ι → ℝ → ℝ} (hχ : BddCuts χ) {h : ι → (posSc N δ h0 hmono) 0} {h₀ : (posSc N δ h0 hmono) 0} (hh : Tendsto h l (𝓝 h₀)) {R : ι → ℝ} (ϑ : ι → ℝ) (hR : Tendsto R l atTop)
    {A : ℝ} (hA : ∀ᶠ i in l, ∀ s, R i / 2 + A ≤ s → χ i s = 0) :
    ∃ g : ι → (posSc N δ h0 hmono) 0, Tendsto g l (𝓝 0) ∧ ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → halfP (g i) (upP p) = χ i p.1 • halfP (h i) (upP (R i - p.1, ϑ i - p.2)) := by
  obtain ⟨u, u₀, h1, h2, h3⟩ := exists_lifts hh
  have hc := (BddCuts.const (ι := ι) (mult_leftCut 3)).mul hχ
  obtain ⟨C, hC0, hC⟩ := hc.bdd
  have hs1 : ∀ᶠ i in l, ∀ s, leftCut s * χ i s ≠ 0 → -1 < s ∧ s < R i / 2 + A := by
    filter_upwards [hA] with i hi s hs
    exact ⟨not_le.1 fun h => hs (by rw [leftCut_zero h, zero_mul]), not_le.1 fun h => hs (by rw [hi s h, mul_zero])⟩
  refine ⟨fun i c => qPo 3 δ h0 hmono 0 (mulHL _ (hc.mult i) (shH (R i) (ϑ i) (Neck.reflH 0 0 (u i c)))), ?_, ?_⟩
  · refine tendsto_mkP_zero fun c => tendsto_mul_shift (two_le_three_add 0) (((Neck.reflH 0 0).continuous.tendsto _).comp (h1 c)) hc.mult hC0 hC (A := 2 + 2 * |A|) ?_ fun T => ?_
    · filter_upwards [hs1] with i h4 s hs
      obtain ⟨h5, h6⟩ := h4 s hs
      have h7 := neg_abs_le (s - R i)
      have h8 := le_abs_self A
      exact abs_le.2 ⟨by linarith [abs_nonneg (s - R i), abs_nonneg A], by linarith⟩
    · filter_upwards [hs1, hR.eventually_ge_atTop (2 * (T + A))] with i h4 h5 s hs
      have h6 := (h4 s hs).2
      have h7 := neg_abs_le (s - R i)
      linarith
  · filter_upwards [hA, hR.eventually_ge_atTop (2 * A)] with i h4 h5 p hp
    refine crd_ext fun c => ?_
    rw [crd_halfP_upP _ hp, crd_smul, h2 i, repC_mulHL, leftCut_one hp, one_mul]
    by_cases h6 : χ i p.1 = 0
    · rw [h6, zero_mul, zero_mul]
    have h7 : 0 ≤ (R i - p.1, ϑ i - p.2).1 := by
      have := not_le.1 fun h => h6 (h4 p.1 h)
      change 0 ≤ R i - p.1
      linarith
    rw [crd_halfP_upP _ h7, repC_shH', repC_reflH, neg_sub, neg_sub, ← AddCircle.coe_sub]

/-- **A cut-off far away does not change the limit.** -/
theorem exists_tail_cut {χ : ι → ℝ → ℝ} (hχ : BddCuts χ) {h : ι → (posSc N δ h0 hmono) 0} {h₀ : (posSc N δ h0 hmono) 0} (hh : Tendsto h l (𝓝 h₀)) {T : ι → ℝ} (hT : Tendsto T l atTop)
    (h1T : ∀ᶠ i in l, ∀ s ≤ T i, χ i s = 1) :
    ∃ g : ι → (posSc N δ h0 hmono) 0, Tendsto g l (𝓝 h₀) ∧ ∀ i, ∀ p : ℝ × ℝ, 0 ≤ p.1 → halfP (g i) (upP p) = χ i p.1 • halfP (h i) (upP p) := by
  obtain ⟨u, u₀, h1, h2, h3⟩ := exists_lifts hh
  have hc := hχ.one_sub
  obtain ⟨C, hC0, hC⟩ := hc.bdd
  refine ⟨fun i c => qPo 3 δ h0 hmono 0 (mulHL _ (hχ.mult i) (u i c)), ?_, fun i p hp => ?_⟩
  · rw [h3]
    refine tendsto_mkP fun c => ?_
    have h4 : Tendsto (fun i => mulHL _ (hc.mult i) (shH 0 0 (u i c))) l (𝓝 0) := by
      refine tendsto_mul_shift (two_le_three_add 0) (h1 c) hc.mult hC0 hC (A := 0) (R := fun _ => 0) (ϑ := fun _ => 0) (.of_forall fun i s _ => by simp) fun S => ?_
      filter_upwards [h1T, hT.eventually_ge_atTop S] with i h5 h6 s hs
      have h7 := not_le.1 fun h => hs (by rw [h5 s h, sub_self])
      rw [sub_zero]
      exact (h6.trans h7.le).trans (le_abs_self s)
    have h5 := (h1 c).sub h4
    rw [sub_zero] at h5
    refine h5.congr fun i => H_ext_repC (two_le_three_add 0) fun p => ?_
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (mulHL _ _ _), repC_add, repC_smul, Pi.add_apply, Pi.smul_apply, repC_mulHL, repC_mulHL, repC_shH', sub_zero, AddCircle.coe_zero, sub_zero, smul_eq_mul]
    ring
  · refine crd_ext fun c => ?_
    rw [crd_halfP_upP _ hp, crd_smul, h2 i, crd_halfP_upP _ hp, repC_mulHL]

/-- **The change of the direction**: a convergent family at a positive end as a family at a negative end. -/
theorem exists_tendsto_neg {h : ι → (posSc N δ h0 hmono) 0} {h₀ : (posSc N δ h0 hmono) 0} (hh : Tendsto h l (𝓝 h₀)) :
    ∃ (g : ι → (negSc N δ h0 hmono) 0) (g₀ : (negSc N δ h0 hmono) 0), Tendsto g l (𝓝 g₀) ∧ (∀ i, ∀ p : ℝ × ℝ, 0 ≤ p.1 → halfN (g i) (dnP p) = halfP (h i) (upP p)) ∧
      ∀ p : ℝ × ℝ, 0 ≤ p.1 → halfN g₀ (dnP p) = halfP h₀ (upP p) := by
  obtain ⟨u, u₀, h1, h2, h3⟩ := exists_lifts hh
  have key : ∀ (u : Option (Fin N) → H (3 + 0) (δ_nonneg δ h0 hmono 0)) (p : ℝ × ℝ), 0 ≤ p.1 → halfN (h0 := h0) (hmono := hmono) (fun c => qNo 3 δ h0 hmono 0 (Neck.reflH 0 0 (u c))) (dnP p) =
      halfP (h0 := h0) (hmono := hmono) (fun c => qPo 3 δ h0 hmono 0 (u c)) (upP p) := fun u p hp => crd_ext fun c => by
    rw [crd_halfN_dnP _ hp, crd_halfP_upP _ hp, repC_reflH, neg_neg, neg_neg]
  refine ⟨fun i c => qNo 3 δ h0 hmono 0 (Neck.reflH 0 0 (u i c)), fun c => qNo 3 δ h0 hmono 0 (Neck.reflH 0 0 (u₀ c)), ?_, fun i p hp => ?_, fun p hp => ?_⟩
  · exact tendsto_pi_nhds.2 fun c => ((qNo 3 δ h0 hmono 0).continuous.tendsto _).comp (((Neck.reflH 0 0).continuous.tendsto _).comp (h1 c))
  · rw [h2 i]; exact key _ p hp
  · rw [h3]; exact key _ p hp

/-! ### The remainder of a long neck on a part of the neck -/

/-- **The glued remainder** of a neck of length `R` and angle `ϑ`: `β(s - R/2) h^x(s, t) + β(R/2 - s) h^y(R - s, ϑ - t)`, both parts in the coordinates of their ends. -/
def glRem (β : ℝ → ℝ) (R ϑ : ℝ) (hx hy : (posSc N δ h0 hmono) 0) (q : ℝ × ℝ) : Tgt N :=
  β (q.1 - R / 2) • halfP hx (upP q) + β (R / 2 - q.1) • halfP hy (upP (R - q.1, ϑ - q.2))

/-- From the other end the two parts are exchanged. -/
theorem glRem_rev (β : ℝ → ℝ) (R ϑ : ℝ) (hx hy : (posSc N δ h0 hmono) 0) (q : ℝ × ℝ) : glRem β R ϑ hx hy (R - q.1, ϑ - q.2) = glRem β R ϑ hy hx q := by
  simp only [glRem, sub_sub_cancel]
  rw [add_comm]
  congr 3 <;> ring

/-- The remainder cut off in the middle, without distinction of cases. -/
theorem halfCut_of_pos {β : ℝ → ℝ} (hβ : IsCutoff β) {b : Prop} (hb : b) (R : ℝ) (f : ℝ × ℝ → Tgt N) (p : ℝ × ℝ) : halfCut β b R f p = splitCut β (p.1 - R / 2) • f p := by
  rw [halfCut, if_pos hb]
  split_ifs with h
  · rfl
  · rw [splitCut_zero hβ (by linarith), zero_smul]

lemma mult_splitCut {β : ℝ → ℝ} (hβ : IsCutoff β) (m : ℕ) : Mult m (splitCut β) :=
  mult_of_const (contDiff_splitCut hβ) (a := -1) (b := 1) (fun _ => splitCut_one hβ) (fun _ => splitCut_zero hβ) m

lemma mult_cutoff {β : ℝ → ℝ} (hβ : IsCutoff β) (m : ℕ) : Mult m β :=
  mult_of_const hβ.smooth (a := -1) (b := 1) hβ.one_of_le (fun _ => hβ.zero_of_ge) m

section Subneck

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {hx hy : ι → (posSc N δ h0 hmono) 0} {hx₀ hy₀ : (posSc N δ h0 hmono) 0} (tx : Tendsto hx l (𝓝 hx₀)) (ty : Tendsto hy l (𝓝 hy₀)) {R L ℓ : ι → ℝ} (ϑ a : ι → ℝ)
  (h0L : ∀ᶠ i in l, 0 ≤ L i) (hle : ∀ᶠ i in l, L i + ℓ i ≤ R i) (hℓ : Tendsto ℓ l atTop)
include hβ ty h0L hle hℓ

/-- The part of the other end tends to `0`. -/
lemma exists_subneck_other : ∃ g : ι → (posSc N δ h0 hmono) 0, Tendsto g l (𝓝 0) ∧ ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
    halfP (g i) (upP p) = (splitCut β (p.1 - ℓ i / 2) * β (R i / 2 - L i - p.1)) • halfP (hy i) (upP (R i - L i - p.1, ϑ i - a i - p.2)) := by
  refine exists_tail_back (χ := fun i s => splitCut β (s - ℓ i / 2) * β (R i / 2 - L i - s)) ((BddCuts.comp_sub (mult_splitCut hβ 3) _).mul (BddCuts.comp_rev (mult_cutoff hβ 3) _)) ty (R := fun i => R i - L i)
    (fun i => ϑ i - a i) (tendsto_atTop_mono' l (hle.mono fun i hi => by linarith) hℓ) (A := 1) ?_
  filter_upwards [hle] with i hi s hs
  rw [splitCut_zero hβ (by linarith), zero_mul]

include tx

/-- **A part of a long neck, far from the end**: the remainder tends to `0` in the weighted space of this part. -/
theorem exists_subneck_tail (hL : Tendsto L l atTop) : ∃ g : ι → (posSc N δ h0 hmono) 0, Tendsto g l (𝓝 0) ∧ ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
    halfP (g i) (upP p) = splitCut β (p.1 - ℓ i / 2) • glRem β (R i) (ϑ i) (hx i) (hy i) (L i + p.1, a i + p.2) := by
  obtain ⟨g₁, h1, h2⟩ := exists_tail_forward (χ := fun i s => splitCut β (s - ℓ i / 2) * β (s - (R i / 2 - L i))) ((BddCuts.comp_sub (mult_splitCut hβ 3) _).mul (BddCuts.comp_sub (mult_cutoff hβ 3) _)) tx a hL
  obtain ⟨g₂, h3, h4⟩ := exists_subneck_other hβ ty ϑ a h0L hle hℓ
  refine ⟨fun i => g₁ i + g₂ i, by simpa using h1.add h3, ?_⟩
  filter_upwards [h2, h4] with i h5 h6 p hp
  rw [halfP_add, h5 p hp, h6 p hp, glRem, smul_add, smul_smul, smul_smul]
  congr 3
  · rw [show p.1 - (R i / 2 - L i) = L i + p.1 - R i / 2 by ring]
  · rw [show R i / 2 - L i - p.1 = R i / 2 - (L i + p.1) by ring]
  · exact congrArg upP (Prod.ext (by change R i - L i - p.1 = R i - (L i + p.1); ring) (by change ϑ i - a i - p.2 = ϑ i - (a i + p.2); ring))

/-- **The first part of a long neck**: the remainder tends to the limit of the remainder at this end. -/
theorem exists_subneck_first (hL : ∀ᶠ i in l, L i = 0) (ha : ∀ᶠ i in l, a i = 0) : ∃ g : ι → (posSc N δ h0 hmono) 0, Tendsto g l (𝓝 hx₀) ∧ ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
    halfP (g i) (upP p) = splitCut β (p.1 - ℓ i / 2) • glRem β (R i) (ϑ i) (hx i) (hy i) (L i + p.1, a i + p.2) := by
  obtain ⟨g₁, h1, h2⟩ := exists_tail_cut (χ := fun i s => splitCut β (s - ℓ i / 2) * β (s - (R i / 2 - L i))) ((BddCuts.comp_sub (mult_splitCut hβ 3) _).mul (BddCuts.comp_sub (mult_cutoff hβ 3) _)) tx
    (T := fun i => ℓ i / 2 + -1) (tendsto_atTop_add_const_right _ _ (hℓ.atTop_div_const two_pos)) (by
      filter_upwards [hle, hL] with i h3 h4 s hs
      rw [splitCut_one hβ (by linarith), hβ.one_of_le _ (by linarith), one_mul])
  obtain ⟨g₂, h3, h4⟩ := exists_subneck_other hβ ty ϑ a h0L hle hℓ
  refine ⟨fun i => g₁ i + g₂ i, by simpa using h1.add h3, ?_⟩
  filter_upwards [h4, hL, ha] with i h6 h7 h8 p hp
  rw [halfP_add, h2 i p hp, h6 p hp, glRem, smul_add, smul_smul, smul_smul]
  congr 3
  · rw [show p.1 - (R i / 2 - L i) = L i + p.1 - R i / 2 by ring]
  · rw [h7, h8, zero_add, zero_add]
  · rw [show R i / 2 - L i - p.1 = R i / 2 - (L i + p.1) by ring]
  · exact congrArg upP (Prod.ext (by change R i - L i - p.1 = R i - (L i + p.1); ring) (by change ϑ i - a i - p.2 = ϑ i - (a i + p.2); ring))

end Subneck

end Half

/-! ## 4. The two halves of a neck -/

/-- **Coordinates of a neck from its two halves.** The parameters `r_i ≥ 0` tend to `0`, and `P_i → P₀`. If the remainders at the two ends, cut off in the middle of the neck, converge in `H^{3,δ₀}` to the two parts of `h₀`, then the maps have the coordinates `(r_i, P_i, h_i)` of
our charts, and `h_i → h₀`. -/
theorem exists_ifaceVal_of_cut {N : ℕ} {β : ℝ → ℝ} (hβ : IsCutoff β) {o : WOrbitRN N} {γ₀ : S1 → RN N} {r : ι → ℝ} {P : ι → W4} {P₀ : W4} {vx vy : ι → ℂ → Tgt N}
    {h₀ : (WeightedOrbit.sc o) 0} (hr0 : ∀ᶠ i in l, 0 ≤ r i) (hr : Tendsto r l (𝓝 0)) (hP : Tendsto P l (𝓝 P₀))
    (rev : ∀ᶠ i in l, 0 < r i → ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < glLength (parGl o.T (r i, P i)) →
      vx i (expPolar p) = tShift (expProfile (r i)) (vy i (expPolar (glLength (parGl o.T (r i, P i)) - p.1, glTwist (parGl o.T (r i, P i)) - p.2))))
    {hx : ι → (posSc N o.δ o.δ_pos.le o.δ_mono) 0} (hx1 : Tendsto hx l (𝓝 fun c => (h₀ c).1))
    (hx2 : ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → halfP (hx i) (upP p) = halfCut β (0 < r i) (glLength (parGl o.T (r i, P i))) (lowRem γ₀ o (P i) (vx i)) p)
    {hy : ι → (negSc N o.δ o.δ_pos.le o.δ_mono) 0} (hy1 : Tendsto hy l (𝓝 fun c => (h₀ c).2))
    (hy2 : ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → halfN (hy i) (dnP p) = halfCut β (0 < r i) (glLength (parGl o.T (r i, P i))) (upRem γ₀ o (P i) (vy i)) p) :
    ∃ h : ι → (WeightedOrbit.sc o) 0, Tendsto h l (𝓝 h₀) ∧ ∀ᶠ i in l, IsIfaceVal β o γ₀ (r i) (P i) (h i) (vx i) (vy i) := by
  set R : ι → ℝ := fun i => glLength (parGl o.T (r i, P i)) with hR
  have hlong := fun ℓ => eventually_neck (l := l) o hr hP ℓ
  let h : ι → (WeightedOrbit.sc o) 0 := fun i c => (hx i c, hy i c)
  refine ⟨h, tendsto_pi_nhds.2 fun c => (tendsto_pi_nhds.1 hx1 c).prodMk_nhds (tendsto_pi_nhds.1 hy1 c), ?_⟩
  filter_upwards [hx2, hy2, hr0, rev, hlong 4] with i ex ey h1 h2 h3
  have exP : ∀ p : ℝ × ℝ, 0 ≤ p.1 → valP (h i) (upP p) = halfCut β (0 < r i) (R i) (lowRem γ₀ o (P i) (vx i)) p := ex
  have eyN : ∀ p : ℝ × ℝ, 0 ≤ p.1 → valN (h i) (dnP p) = halfCut β (0 < r i) (R i) (upRem γ₀ o (P i) (vy i)) p := ey
  refine ⟨fun h4 p hp => ?_, fun h4 p hp hp' => ?_, h2⟩
  · have h5 : ¬0 < r i := by rw [h4]; exact lt_irrefl _
    rw [ifX, ifY, exP p hp, eyN p hp, halfCut, halfCut, if_neg h5, if_neg h5, lowRem, upRem, add_sub_cancel, add_sub_cancel]
    exact ⟨rfl, rfl⟩
  · have h5 := h3.2 h4
    change 4 < R i at h5
    change p.1 < R i at hp'
    set q : ℝ × ℝ := (R i - p.1, glTwist (parGl o.T (r i, P i)) - p.2) with hq
    have hq0 : 0 ≤ q.1 := by simp only [hq]; linarith
    set x := p.1 - R i / 2 with hx'
    have hqx : q.1 - R i / 2 = -x := by simp only [hq, hx']; ring
    set F := lowRem γ₀ o (P i) (vx i) p with hF
    have a1 : β x • valP (h i) (upP p) = (β x * splitCut β x) • F := by
      rw [exP p hp, halfCut, if_pos h4]
      split_ifs with h6
      · rw [smul_smul]
      · rw [hβ.zero_of_ge (by simp only [hx']; linarith), zero_smul, zero_mul, zero_smul]
    have b0 : ∀ w : Tgt N, tShift (expProfile (r i)) (stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) (P i).2.1 ((P i).2.2.1 + o.k * (P i).2.2.2) q + w) = stdEnd (loopR γ₀) o.T o.k (P i).1 (P i).2.2.1 p + w :=
      fun w => low_of_up h4 h3.1 rfl rfl
    have a2 : β (-x) • tShift (expProfile (r i)) (ifY o γ₀ (P i) (h i) q) = β (-x) • stdEnd (loopR γ₀) o.T o.k (P i).1 (P i).2.2.1 p + (β (-x) * splitCut β (-x)) • F := by
      rw [ifY, b0, eyN q hq0, halfCut, if_pos h4, smul_add]
      congr 1
      split_ifs with h6
      · rw [hqx, smul_smul]
        rcases eq_or_lt_of_le hp with h7 | h7
        · rw [hβ.zero_of_ge (s := -x) (by simp only [hx']; linarith), zero_mul, zero_smul, zero_smul]
        · congr 1
          have h8 : vx i (expPolar p) = stdEnd (loopR γ₀) o.T o.k (P i).1 (P i).2.2.1 p + upRem γ₀ o (P i) (vy i) q := low_of_up h4 h3.1 (h2 h4 p h7 hp') (by rw [upRem, add_sub_cancel])
          rw [hF, lowRem, h8, add_sub_cancel_left]
      · rw [hβ.zero_of_ge (s := -x) (by rw [← hqx]; linarith), zero_smul, zero_mul, zero_smul]
    change vx i (expPolar p) = β x • ifX o γ₀ (P i) (h i) p + β (-x) • tShift (expProfile (r i)) (ifY o γ₀ (P i) (h i) q)
    rw [a2, ifX, smul_add, a1]
    have a3 : vx i (expPolar p) = stdEnd (loopR γ₀) o.T o.k (P i).1 (P i).2.2.1 p + F := by rw [hF, lowRem, add_sub_cancel]
    rw [a3]
    have s1 := hβ.symm x
    have s2 := splitCut_sum hβ x
    generalize stdEnd (loopR γ₀) o.T o.k (P i).1 (P i).2.2.1 p = Z
    calc Z + F = (β (-x) + β x) • Z + (β x * splitCut β x + β (-x) * splitCut β (-x)) • F := by rw [s1, s2, one_smul, one_smul]
      _ = _ := by module


end SFT
