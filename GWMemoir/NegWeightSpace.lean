import GWMemoir.NeckNegFull

/-!
# The spaces `H^{k,-δ}` with growth `e^{δ|s - c|}` on `ℝ × S¹`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 109 and Proposition 4.16
(p. 110): `H^{3+m,-δ_m}(Z_a^*, ℝ^{2n})` consists of the maps `u` on `ℝ × S¹` whose partial
derivatives up to order `3 + m`, weighted by `e^{-δ_m |s - R/2|}`, belong to `L²(ℝ × S¹)`, with

  `‖u‖*² = ∑_{|α| ≤ 3+m} ∫_{ℝ × S¹} |D^α u|² e^{-2δ_m |s - R/2|} ds dt`.

Here the centre `R/2` is a real parameter `c`, and the space `H^{k,-δ}_c` (`NegW k δ c`) is

* `negW_sub k δ c`: the tuples `(w_p)_{p}`, `p = (a,b)`, `a + b ≤ k`, in `L²` such that
  `u = e^{δ|s - c|} w_{(0,0)}` has the weak derivatives `∂_s^a ∂_t^b u = e^{δ|s-c|} w_p`
  (`negW_U`); so `w_p = e^{-δ|s - c|} D^p u`, and the norm induced from `(L²)^{idx k}` is the
  Memoir's norm (`negW_norm_sq_integral`);
* `negW_mk`: every `u` with weak derivatives `g_p`, `e^{-δ|s-c|} g_p ∈ L²`, is an element, with
  underlying function `u` and derivatives `g_p` (`negW_U_mk`);
* `negW_eq_of_zero`: an element is determined by its underlying function (weak derivatives of
  locally integrable functions are unique, `negW_hwd_unique`);
* `negW_shift r`: the translation `u ↦ u(s - r, t)`, `H^{k,-δ}_c → H^{k,-δ}_{c+r}`, a linear
  isometry (`norm_negW_shift`) with inverse `negW_shift (-r)` (`negW_shift_shift`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Real
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.NeckNeg

noncomputable section

namespace GWMemoir.NegWeight

/-! ## 1. The weights `e^{∓δ|s - c|}` -/

/-- `e^{-δ|s - c|}`. -/
def negW_wt (δ c : ℝ) (x : ℝ × ℝ) : ℝ := Real.exp (-(δ * |x.1 - c|))

/-- `e^{δ|s - c|}`. -/
def negW_iwt (δ c : ℝ) (x : ℝ × ℝ) : ℝ := Real.exp (δ * |x.1 - c|)

variable {δ c : ℝ}

lemma negW_wt_pos (δ c : ℝ) (x : ℝ × ℝ) : 0 < negW_wt δ c x := Real.exp_pos _

lemma negW_iwt_pos (δ c : ℝ) (x : ℝ × ℝ) : 0 < negW_iwt δ c x := Real.exp_pos _

lemma continuous_negW_wt (δ c : ℝ) : Continuous (negW_wt δ c) := by unfold negW_wt; fun_prop

lemma continuous_negW_iwt (δ c : ℝ) : Continuous (negW_iwt δ c) := by unfold negW_iwt; fun_prop

lemma negW_wt_mul_iwt (δ c : ℝ) (x : ℝ × ℝ) : negW_wt δ c x * negW_iwt δ c x = 1 := by
  rw [negW_wt, negW_iwt, ← Real.exp_add]; simp

/-- The function `u = e^{δ|s - c|} f` represented by `f ∈ L²`. -/
def negW_U (δ c : ℝ) (f : Lp ℝ 2 cyl) : ℝ × ℝ → ℝ := fun x => negW_iwt δ c x * f x

lemma aesm_negW_U (f : Lp ℝ 2 cyl) : AEStronglyMeasurable (negW_U δ c f) cyl :=
  (continuous_negW_iwt δ c).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)

lemma negW_wt_U (f : Lp ℝ 2 cyl) (x : ℝ × ℝ) : negW_wt δ c x * negW_U δ c f x = f x := by
  rw [negW_U, ← mul_assoc, negW_wt_mul_iwt, one_mul]

/-- `e^{δ|s - c|} φ ∈ L²` for a test function `φ`. -/
lemma negW_memLp_iwt_test {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    MemLp (fun x => negW_iwt δ c x * φ x) 2 cyl := by
  obtain ⟨R, hR⟩ := hφ.bddSupp
  refine (hφ.memLp 2).of_le_mul (c := Real.exp (|δ| * (|R| + |c|)))
    ((continuous_negW_iwt δ c).aestronglyMeasurable.mul (hφ.memLp 2).1) (ae_of_all _ fun x => ?_)
  obtain ⟨s, t⟩ := x
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (negW_iwt_pos δ c _)]
  by_cases hs : R < |s|
  · simp [hR s t hs]
  · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [negW_iwt]
    apply Real.exp_le_exp.2
    replace hs := not_lt.1 hs
    have h1 : |s - c| ≤ |R| + |c| :=
      (abs_sub s c).trans (add_le_add (hs.trans (le_abs_self R)) le_rfl)
    calc δ * |s - c| ≤ |δ| * |s - c| := mul_le_mul_of_nonneg_right (le_abs_self δ) (abs_nonneg _)
      _ ≤ |δ| * (|R| + |c|) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- `e^{δ|s - c|} f` is locally integrable. -/
lemma negW_locL (f : Lp ℝ 2 cyl) : LocL (negW_U δ c f) := fun φ hφ => by
  have := (Lp.memLp f).integrable_mul (negW_memLp_iwt_test (δ := δ) (c := c) hφ)
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only [Pi.mul_apply, negW_U]; ring

/-! ## 2. The bounds `|ψ^{(i)}(s)| ≤ M e^{-δ|s|}` for every real `δ` -/

/-- `negPsi_deriv_bound` without a sign condition on `δ`: for `ψ = e^{-δ h}`,
`|ψ^{(i)}(s)| ≤ M e^{-δ|s|}`. With `-δ` in place of `δ` it bounds the derivatives of `e^{δ h}`. -/
theorem negW_psi_bound {β : ℝ → ℝ} (hβ : IsCutoff β) (δ : ℝ) (i : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ s, |iteratedDeriv i (negPsi δ β) s| ≤ M * Real.exp (-δ * |s|) := by
  have hc := (contDiff_negPsi (δ := δ) hβ).continuous_iteratedDeriv i (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  set Kp := Real.exp (-(δ * (negH β 1 - 1)))
  set Km := Real.exp (-(δ * (negH β (-1) - 1)))
  refine ⟨Kp * |δ| ^ i + Km * |δ| ^ i + max B 0 * Real.exp |δ|, by positivity, fun s => ?_⟩
  have hE : 0 ≤ Real.exp (-δ * |s|) := (Real.exp_pos _).le
  have hKp : 0 ≤ Kp * |δ| ^ i := by positivity
  have hKm : 0 ≤ Km * |δ| ^ i := by positivity
  rcases lt_or_ge 1 s with h1 | h1
  · have hev : negPsi δ β =ᶠ[𝓝 s] Kp • fun y => Real.exp (-δ * y) := by
      filter_upwards [Ioi_mem_nhds h1] with y hy
      rw [negPsi_of_ge hβ (le_of_lt hy)]; rfl
    rw [(hev.iteratedDeriv i).eq_of_nhds, iteratedDeriv_const_smul_field,
      iteratedDeriv_exp_const_mul, smul_eq_mul, abs_of_pos (by linarith : (0 : ℝ) < s)]
    have : |Kp * ((-δ) ^ i * Real.exp (-δ * s))| = Kp * |δ| ^ i * Real.exp (-δ * s) := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.exp_pos _)]; ring
    rw [this]
    have h3 : 0 ≤ (Km * |δ| ^ i + max B 0 * Real.exp |δ|) * Real.exp (-δ * s) := by positivity
    linear_combination h3
  rcases lt_or_ge s (-1) with h2 | h2
  · have hev : negPsi δ β =ᶠ[𝓝 s] Km • fun y => Real.exp (δ * y) := by
      filter_upwards [Iio_mem_nhds h2] with y hy
      rw [negPsi_of_le hβ (le_of_lt hy)]; rfl
    rw [(hev.iteratedDeriv i).eq_of_nhds, iteratedDeriv_const_smul_field,
      iteratedDeriv_exp_const_mul, smul_eq_mul, abs_of_neg (by linarith : s < 0)]
    have : |Km * (δ ^ i * Real.exp (δ * s))| = Km * |δ| ^ i * Real.exp (-δ * -s) := by
      rw [show -δ * -s = δ * s by ring, abs_mul, abs_mul, abs_pow,
        abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]; ring
    rw [this]
    have h3 : 0 ≤ (Kp * |δ| ^ i + max B 0 * Real.exp |δ|) * Real.exp (-δ * -s) := by positivity
    linear_combination h3
  · have hs : s ∈ Icc (-1 : ℝ) 1 := ⟨h2, h1⟩
    have hb := hB s hs
    rw [Real.norm_eq_abs] at hb
    have hs1 : |s| ≤ 1 := abs_le.2 ⟨h2, h1⟩
    have : 1 ≤ Real.exp |δ| * Real.exp (-δ * |s|) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have e1 := mul_le_mul_of_nonneg_right (le_abs_self δ) (abs_nonneg s)
      have e2 := mul_le_mul_of_nonneg_left hs1 (abs_nonneg δ)
      nlinarith
    have hB0 : |iteratedDeriv i (negPsi δ β) s| ≤
        max B 0 * Real.exp |δ| * Real.exp (-δ * |s|) := by
      calc _ ≤ max B 0 := hb.trans (le_max_left _ _)
        _ = max B 0 * 1 := (mul_one _).symm
        _ ≤ max B 0 * (Real.exp |δ| * Real.exp (-δ * |s|)) :=
            mul_le_mul_of_nonneg_left this (le_max_right _ _)
        _ = _ := by ring
    linear_combination hB0 + mul_nonneg hKp hE + mul_nonneg hKm hE

/-! ## 3. The space `H^{k,-δ}_c` -/

/-- The ambient product `(L²)^{idx k}`, one factor for each `∂_s^a ∂_t^b`, `a + b ≤ k`. -/
abbrev negW_Amb (k : ℕ) := PiLp 2 (fun _ : CylinderSobolev.idx k => Lp ℝ 2 cyl)

/-- **`H^{k,-δ}_c(ℝ × S¹)`** as a subspace of `(L²)^{idx k}`: the tuples `w = (w_p)_p` such that
`u = e^{δ|s - c|} w_{(0,0)}` has the weak derivatives `∂_s^a ∂_t^b u = e^{δ|s-c|} w_{(a,b)}`.
Then `w_p = e^{-δ|s-c|} D^p u ∈ L²`, and the norm of `(L²)^{idx k}` is
`(∑_{|p| ≤ k} ∫ |D^p u|² e^{-2δ|s-c|})^{1/2}`. -/
def negW_sub (k : ℕ) (δ c : ℝ) : Submodule ℝ (negW_Amb k) where
  carrier := {w | ∀ p : CylinderSobolev.idx k,
    HasWeakDeriv p.1.1 p.1.2 (negW_U δ c (w (idx0 k))) (negW_U δ c (w p))}
  add_mem' := by
    intro w w' hw hw' p
    have e : ∀ q, negW_U δ c ((w + w') q) =ᵐ[cyl]
        fun x => negW_U δ c (w q) x + negW_U δ c (w' q) x := fun q => by
      filter_upwards [Lp.coeFn_add (w q) (w' q)] with x hx
      simp only [negW_U, PiLp.add_apply, hx, Pi.add_apply]; ring
    exact ((hw p).add' (hw' p) (negW_locL _) (negW_locL _) (negW_locL _)
      (negW_locL _)).congr_ae (e _).symm (e _).symm
  zero_mem' := by
    intro p
    have e : ∀ q, negW_U δ c ((0 : negW_Amb k) q) =ᵐ[cyl] fun _ => 0 := fun q => by
      filter_upwards [Lp.coeFn_zero ℝ 2 cyl] with x hx
      simp only [negW_U, PiLp.zero_apply, hx, Pi.zero_apply, mul_zero]
    have h0 : HasWeakDeriv p.1.1 p.1.2 (fun _ : ℝ × ℝ => (0 : ℝ)) (fun _ => 0) :=
      fun φ _ => by simp
    exact h0.congr_ae (e _).symm (e _).symm
  smul_mem' := by
    intro r w hw p
    have e : ∀ q, negW_U δ c ((r • w) q) =ᵐ[cyl] fun x => r * negW_U δ c (w q) x := fun q => by
      filter_upwards [Lp.coeFn_smul r (w q)] with x hx
      simp only [negW_U, PiLp.smul_apply, hx, Pi.smul_apply, smul_eq_mul]; ring
    exact ((hw p).const_mul r).congr_ae (e _).symm (e _).symm

/-- **`H^{k,-δ}_c(ℝ × S¹)`**, the Memoir's `H^{k,-δ}` with the weight centred at `c`. -/
abbrev NegW (k : ℕ) (δ c : ℝ) := ↥(negW_sub k δ c)

variable {k : ℕ}

/-- The underlying function `u` of an element. -/
def negW_fun (u : NegW k δ c) : ℝ × ℝ → ℝ := negW_U δ c ((u : negW_Amb k) (idx0 k))

/-- The weak derivative `D^p u` of an element. -/
def negW_D (u : NegW k δ c) (p : CylinderSobolev.idx k) : ℝ × ℝ → ℝ :=
  negW_U δ c ((u : negW_Amb k) p)

lemma negW_hasWeakDeriv (u : NegW k δ c) (p : CylinderSobolev.idx k) :
    HasWeakDeriv p.1.1 p.1.2 (negW_fun u) (negW_D u p) := u.2 p

lemma negW_memLp_D (u : NegW k δ c) (p : CylinderSobolev.idx k) :
    MemLp (fun x => negW_wt δ c x * negW_D u p x) 2 cyl :=
  (Lp.memLp ((u : negW_Amb k) p)).ae_eq (ae_of_all _ fun x => (negW_wt_U _ x).symm)

lemma norm_sq_negW (u : NegW k δ c) :
    ‖u‖ ^ 2 = ∑ p : CylinderSobolev.idx k, ‖(u : negW_Amb k) p‖ ^ 2 := by
  rw [Submodule.coe_norm, PiLp.norm_sq_eq_of_L2]

lemma norm_sq_Lp_eq_integral (f : Lp ℝ 2 cyl) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂cyl := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [sq]

/-- **The norm is the Memoir's norm**:
`‖u‖² = ∑_{|p| ≤ k} ∫_{ℝ × S¹} |D^p u|² e^{-2δ|s - c|}`. -/
theorem negW_norm_sq_integral (u : NegW k δ c) :
    ‖u‖ ^ 2 = ∑ p : CylinderSobolev.idx k,
      ∫ x, |negW_D u p x| ^ 2 * Real.exp (-2 * δ * |x.1 - c|) ∂cyl := by
  rw [norm_sq_negW]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [norm_sq_Lp_eq_integral]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have e := negW_wt_U (δ := δ) (c := c) ((u : negW_Amb k) p) x
  dsimp only
  rw [sq_abs, negW_D, ← e, negW_wt, mul_pow, ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * -(δ * |x.1 - c|) = -2 * δ * |x.1 - c| by push_cast; ring]
  ring

/-- **Every `u` of the Memoir's space is an element**: given `g_p` (`p ∈ idx k`) with
`g_p = ∂_s^a ∂_t^b g_{(0,0)}` weakly and `e^{-δ|s - c|} g_p ∈ L²`. -/
def negW_mk (g : CylinderSobolev.idx k → ℝ × ℝ → ℝ)
    (hd : ∀ p : CylinderSobolev.idx k, HasWeakDeriv p.1.1 p.1.2 (g (idx0 k)) (g p))
    (hm : ∀ p, MemLp (fun x => negW_wt δ c x * g p x) 2 cyl) : NegW k δ c :=
  ⟨WithLp.toLp 2 fun p => (hm p).toLp _, fun p => by
    have e : ∀ q, negW_U δ c ((WithLp.toLp 2 fun p => (hm p).toLp _ : negW_Amb k) q) =ᵐ[cyl]
        g q := fun q => by
      filter_upwards [(hm q).coeFn_toLp] with x hx
      simp only [negW_U, hx]
      rw [← mul_assoc, mul_comm (negW_iwt δ c x), negW_wt_mul_iwt, one_mul]
    exact (hd p).congr_ae (e _).symm (e _).symm⟩

lemma negW_D_mk (g : CylinderSobolev.idx k → ℝ × ℝ → ℝ)
    (hd : ∀ p : CylinderSobolev.idx k, HasWeakDeriv p.1.1 p.1.2 (g (idx0 k)) (g p))
    (hm : ∀ p, MemLp (fun x => negW_wt δ c x * g p x) 2 cyl) (p : CylinderSobolev.idx k) :
    negW_D (negW_mk g hd hm) p =ᵐ[cyl] g p := by
  filter_upwards [(hm p).coeFn_toLp] with x hx
  simp only [negW_D, negW_mk, negW_U, PiLp.toLp_apply, hx]
  rw [← mul_assoc, mul_comm (negW_iwt δ c x), negW_wt_mul_iwt, one_mul]

lemma negW_fun_mk (g : CylinderSobolev.idx k → ℝ × ℝ → ℝ)
    (hd : ∀ p : CylinderSobolev.idx k, HasWeakDeriv p.1.1 p.1.2 (g (idx0 k)) (g p))
    (hm : ∀ p, MemLp (fun x => negW_wt δ c x * g p x) 2 cyl) :
    negW_fun (negW_mk g hd hm) =ᵐ[cyl] g (idx0 k) :=
  negW_D_mk g hd hm (idx0 k)

/-! ## 4. Uniqueness -/

/-- **Weak derivatives in `e^{δ|s-c|} L²` are unique.** -/
theorem negW_hwd_unique {a b : ℕ} {u : ℝ × ℝ → ℝ} {f f' : Lp ℝ 2 cyl}
    (h : HasWeakDeriv a b u (negW_U δ c f)) (h' : HasWeakDeriv a b u (negW_U δ c f')) :
    f = f' := by
  obtain ⟨M, hM0, hM⟩ := negW_psi_bound isCutoff_stdCutoff δ 0
  set θ : ℝ → ℝ := fun s => negPsi δ stdCutoff (s - c)
  have hθ : ContDiff ℝ ∞ θ := (contDiff_negPsi isCutoff_stdCutoff).comp (by fun_prop)
  have hθpos : ∀ s, 0 < θ s := fun s => negPsi_pos _
  have hθb : ∀ x : ℝ × ℝ, |θ x.1 * negW_iwt δ c x| ≤ M := fun x => by
    have := hM (x.1 - c)
    rw [iteratedDeriv_zero] at this
    rw [abs_mul, abs_of_pos (negW_iwt_pos δ c x), negW_iwt]
    calc |θ x.1| * Real.exp (δ * |x.1 - c|)
        ≤ M * Real.exp (-δ * |x.1 - c|) * Real.exp (δ * |x.1 - c|) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = M := by rw [mul_assoc, ← Real.exp_add]; simp
  set d : ℝ × ℝ → ℝ := fun x => θ x.1 * (negW_U δ c f x - negW_U δ c f' x)
  have hd : MemLp d 2 cyl := by
    have := memLp_mul ((hθ.continuous.comp continuous_fst).aestronglyMeasurable.mul
      (continuous_negW_iwt δ c).aestronglyMeasurable) hθb ((Lp.memLp f).sub (Lp.memLp f'))
    refine this.ae_eq (ae_of_all _ fun x => ?_)
    simp only [d, negW_U, Pi.sub_apply, Pi.mul_apply, Function.comp]; ring
  have hint : ∀ φ, IsTest φ → ∫ x, d x * φ x ∂cyl = 0 := by
    intro φ hφ
    have hψ : IsTest fun x => θ x.1 * φ x := hφ.mul_s hθ
    have e1 := h _ hψ
    have e2 := h' _ hψ
    have hne : ((-1 : ℝ) ^ (a + b)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have e3 : ∫ x, negW_U δ c f x * (θ x.1 * φ x) ∂cyl =
        ∫ x, negW_U δ c f' x * (θ x.1 * φ x) ∂cyl := by
      apply mul_left_cancel₀ hne; rw [← e1, ← e2]
    have e4 : (fun x => d x * φ x) = fun x =>
        negW_U δ c f x * (θ x.1 * φ x) - negW_U δ c f' x * (θ x.1 * φ x) := by
      funext x; simp only [d]; ring
    rw [e4, integral_sub (negW_locL f _ hψ) (negW_locL f' _ hψ), e3, sub_self]
  have hz := ae_eq_zero_of_forall_test hd hint
  apply Lp.ext
  filter_upwards [hz] with x hx
  simp only [d, Pi.zero_apply, negW_U] at hx
  rcases mul_eq_zero.1 hx with h0 | h0
  · exact absurd h0 (hθpos _).ne'
  · have := mul_left_cancel₀ (negW_iwt_pos δ c x).ne' (sub_eq_zero.1 h0)
    exact this

/-- **An element of `H^{k,-δ}_c` is determined by its underlying function.** -/
theorem negW_eq_of_zero {u v : NegW k δ c}
    (h : (u : negW_Amb k) (idx0 k) = (v : negW_Amb k) (idx0 k)) : u = v := by
  apply Subtype.ext
  ext1 p
  have hu := negW_hasWeakDeriv u p
  have hv := negW_hasWeakDeriv v p
  simp only [negW_fun, negW_D, h] at hu hv
  exact negW_hwd_unique hu hv

/-- An element is determined by its underlying function up to null sets. -/
theorem negW_eq_of_fun {u v : NegW k δ c} (h : negW_fun u =ᵐ[cyl] negW_fun v) : u = v := by
  apply negW_eq_of_zero
  apply Lp.ext
  filter_upwards [h] with x hx
  have := congrArg (fun y => negW_wt δ c x * y) hx
  simpa only [negW_fun, negW_wt_U] using this

/-! ## 5. The translation `u ↦ u(s - r, t)` -/

lemma negW_U_shLp {c' : ℝ} (r : ℝ) (hc : c' = c + r) (f : Lp ℝ 2 cyl) :
    negW_U δ c' (shLp r 0 f) =ᵐ[cyl] fun x => negW_U δ c f (Neck.shT r 0 x) := by
  filter_upwards [coeFn_shLp r 0 f] with x hx
  simp only [negW_U, hx, negW_iwt, Neck.shT]
  rw [show x.1 - r - c = x.1 - c' by rw [hc]; ring]

/-- The translation on `(L²)^{idx k}`, componentwise. -/
def negW_shAmb (k : ℕ) (r : ℝ) : negW_Amb k →L[ℝ] negW_Amb k :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : CylinderSobolev.idx k => Lp ℝ 2 cyl)).symm
    |>.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun p =>
      (shLp r 0).comp (PiLp.proj 2 (fun _ : CylinderSobolev.idx k => Lp ℝ 2 cyl) p))

lemma negW_shAmb_apply (r : ℝ) (w : negW_Amb k) (p : CylinderSobolev.idx k) :
    negW_shAmb k r w p = shLp r 0 (w p) := rfl

lemma negW_shAmb_mem {c' : ℝ} (r : ℝ) (hc : c' = c + r) (u : NegW k δ c) :
    negW_shAmb k r (u : negW_Amb k) ∈ negW_sub k δ c' := fun p => by
  have h := (negW_hasWeakDeriv u p).comp_shT (aesm_negW_U _) (aesm_negW_U _) r 0
  exact h.congr_ae (negW_U_shLp r hc _).symm (negW_U_shLp r hc _).symm

/-- **The translation `u ↦ u(s - r, t)` : `H^{k,-δ}_c → H^{k,-δ}_{c'}`, `c' = c + r`.** -/
def negW_shift {c' : ℝ} (r : ℝ) (hc : c' = c + r) : NegW k δ c →L[ℝ] NegW k δ c' :=
  ((negW_shAmb k r).comp (negW_sub k δ c).subtypeL).codRestrict (negW_sub k δ c')
    (negW_shAmb_mem r hc)

lemma negW_shift_apply {c' : ℝ} (r : ℝ) (hc : c' = c + r) (u : NegW k δ c)
    (p : CylinderSobolev.idx k) :
    (negW_shift r hc u : negW_Amb k) p = shLp r 0 ((u : negW_Amb k) p) := rfl

/-- The translated element has the underlying function `u(s - r, t)`. -/
lemma negW_fun_shift {c' : ℝ} (r : ℝ) (hc : c' = c + r) (u : NegW k δ c) :
    negW_fun (negW_shift r hc u) =ᵐ[cyl] fun x => negW_fun u (Neck.shT r 0 x) :=
  negW_U_shLp r hc _

lemma negW_D_shift {c' : ℝ} (r : ℝ) (hc : c' = c + r) (u : NegW k δ c)
    (p : CylinderSobolev.idx k) :
    negW_D (negW_shift r hc u) p =ᵐ[cyl] fun x => negW_D u p (Neck.shT r 0 x) :=
  negW_U_shLp r hc _

lemma norm_shLp (r : ℝ) (f : Lp ℝ 2 cyl) : ‖shLp r 0 f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (measurePreserving_shT r 0)

/-- **The translation is an isometry.** -/
theorem norm_negW_shift {c' : ℝ} (r : ℝ) (hc : c' = c + r) (u : NegW k δ c) :
    ‖negW_shift r hc u‖ = ‖u‖ := by
  have h : ‖negW_shift r hc u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_negW, norm_sq_negW]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [negW_shift_apply, norm_shLp]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- **The inverse translation.** -/
theorem negW_shift_shift {c' : ℝ} (r : ℝ) (hc : c' = c + r) (hc' : c = c' + -r)
    (u : NegW k δ c) : negW_shift (-r) hc' (negW_shift r hc u) = u := by
  apply Subtype.ext
  ext1 p
  rw [negW_shift_apply, negW_shift_apply]
  have := shLp_shLp r 0 ((u : negW_Amb k) p)
  rwa [neg_zero] at this

end GWMemoir.NegWeight
