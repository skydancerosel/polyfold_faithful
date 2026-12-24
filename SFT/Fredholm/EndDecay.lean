import SFT.Fredholm.MiddleLoop

/-!
# Coefficients which decay at both ends of `ℝ × S¹`, applied to maps with asymptotic constants

On the infinite cylinder `C_a` which is left over by the gluing (HWZ, *Applications of Polyfold Theory I*, §4.3) the maps have
antipodal asymptotic constants, and they do not lie in `L²`.  A term `N^t ∂_t + N⁰` maps them to `H^{k,δ}` if the coefficients decay
like `e^{-ρ|s|}` with `ρ > δ`.

* `IsEndDecaying ρ N`: `|D^α N| ≤ C_α e^{-ρ|s|}`; `ExpLe k ε ρ N`: the same with one constant `ε` for the order `≤ k`.
* `IsEndDecaying.smoothW`: such a function lies in all `H^{k,δ}`, `δ < ρ`.
* `antiP Mt M0`: `κ ↦ (N^t ∂_t + N⁰)((1 - 2β) κ)`, `ker A → H^{k,δ}` (**`val_antiP`**), and
  **`exists_norm_antiP_le`**: its norm is at most `C ε`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg GWMemoir.NegWeight

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

/-! ### Exponential decay at the ends -/

/-- `|D^α N| ≤ ε e^{-ρ|s|}` for all orders `≤ k`. -/
def ExpLe (k : ℕ) (ε ρ : ℝ) (N : ℝ × ℝ → ℝ) : Prop :=
  ∀ a b, a + b ≤ k → ∀ x, |pD a b N x| ≤ ε * Real.exp (-ρ * |x.1|)

/-- Smooth, periodic in `t`, and all derivatives decay like `e^{-ρ|s|}`. -/
structure IsEndDecaying (ρ : ℝ) (N : ℝ × ℝ → ℝ) : Prop where
  smPer : SmPer N
  bound : ∀ a b, ∃ C, ∀ x, |pD a b N x| ≤ C * Real.exp (-ρ * |x.1|)

variable {ρ ε : ℝ} {N A : ℝ × ℝ → ℝ} {β : ℝ → ℝ}

theorem ExpLe.nonneg {k : ℕ} (h : ExpLe k ε ρ N) : 0 ≤ ε := by
  have h1 := (abs_nonneg _).trans (h 0 0 (by omega) (0, 0))
  simpa using h1

theorem ExpLe.mono {k : ℕ} {ε' : ℝ} (h : ExpLe k ε ρ N) (hε : ε ≤ ε') : ExpLe k ε' ρ N := fun a b hab x =>
  (h a b hab x).trans (mul_le_mul_of_nonneg_right hε (Real.exp_pos _).le)

theorem IsEndDecaying.exists_expLe (h : IsEndDecaying ρ N) (k : ℕ) : ∃ C, ExpLe k C ρ N := by
  choose C hC using h.bound
  refine ⟨∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1), |C p.1 p.2|, fun a b hab x => ?_⟩
  refine (hC a b x).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (Real.exp_pos _).le)
  exact Finset.single_le_sum (f := fun p : ℕ × ℕ => |C p.1 p.2|) (fun _ _ => abs_nonneg _)
    (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩ :
      (a, b) ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1))

/-- A bounded coefficient times a decaying one. -/
theorem IsCoef.mul_end (hA : IsCoef A) (hN : IsEndDecaying ρ N) : IsEndDecaying ρ fun x => A x * N x where
  smPer := ⟨hA.smPer.1.mul hN.smPer.1, fun s t => by simp only [hA.smPer.2, hN.smPer.2]⟩
  bound a b := by
    obtain ⟨M, hM⟩ := hA.exists_ckLe (a + b)
    obtain ⟨C, hC⟩ := hN.exists_expLe (a + b)
    refine ⟨2 ^ (a + b) * M * C, fun x => ?_⟩
    have := hC.nonneg
    refine (pD_mul_le (a + b) hA.smPer.1 hN.smPer.1 x hM.nonneg (Q := C * Real.exp (-ρ * |x.1|)) (by positivity)
      (fun a b h => hM a b h x) (fun a b h => hC a b h x) a b le_rfl).trans (le_of_eq (by ring))

/-- **Decay `e^{-ρ|s|}` gives the weight `e^{δ|s|}`** for `δ < ρ`. -/
theorem IsEndDecaying.smoothW {δ : ℝ} (hN : IsEndDecaying ρ N) (hδ : δ < ρ) : SmoothW δ N where
  smPer := hN.smPer
  memLp a b := by
    obtain ⟨C, hC⟩ := hN.bound a b
    refine ((memLp_wt_neg (sub_pos.2 hδ)).const_mul C).of_le
      (((continuous_wt δ).mul (hN.smPer.pDer a b).1.continuous).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    have hC0 : 0 ≤ C := by
      have h1 := (abs_nonneg _).trans (hC (0, 0)); simpa using h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (wt_pos _ _),
      abs_of_nonneg (mul_nonneg hC0 (wt_pos _ _).le)]
    refine (mul_le_mul_of_nonneg_left (hC x) (wt_pos _ _).le).trans (le_of_eq ?_)
    simp only [wt]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring

theorem isEndDecaying_negPsi (hβ : IsCutoff β) (hρ : 0 ≤ ρ) : IsEndDecaying ρ fun x : ℝ × ℝ => negPsi ρ β x.1 where
  smPer := ⟨(contDiff_negPsi hβ).comp contDiff_fst, fun _ _ => rfl⟩
  bound a b := by
    obtain ⟨M, hM0, hM⟩ := negPsi_deriv_bound hβ hρ a
    refine ⟨M, fun x => ?_⟩
    rw [pD_fun_s (contDiff_negPsi hβ)]
    split_ifs
    · exact hM x.1
    · rw [abs_zero]; positivity

/-! ### The growing weight -/

theorem abs_negH_le (hβ : IsCutoff β) (s : ℝ) : |negH β s| ≤ |s| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun τ => 1 - 2 * β τ) (a := 0) (b := s) (C := 1)
    fun τ _ => by
      have := hβ.mem τ
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]
  rw [one_mul, sub_zero, Real.norm_eq_abs] at h
  exact h

/-- `f` with `∂_s f = A f`, `∂_t f = 0`: all derivatives are bounded by `f`. -/
theorem exists_rel_bound {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hA : IsCoef A) (h1 : ∀ x, Ds f x = A x * f x)
    (h2 : ∀ x, Dt f x = 0) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ a b, a + b ≤ k → ∀ x, |pD a b f x| ≤ C * |f x| := by
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun a b hab x => ?_⟩
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    rw [one_mul]; exact le_rfl
  | succ k ih =>
    obtain ⟨C, hC, h⟩ := ih
    obtain ⟨M, hM⟩ := hA.exists_ckLe k
    have hM0 := hM.nonneg
    refine ⟨C + 2 ^ k * M * C, by positivity, fun a b hab x => ?_⟩
    have p1 : 0 ≤ C * |f x| := by positivity
    have p2 : 0 ≤ 2 ^ k * M * C * |f x| := by positivity
    rw [add_mul]
    rcases a with _ | a
    · rcases b with _ | b
      · exact (h 0 0 (by omega) x).trans (le_add_of_nonneg_right p2)
      · have e : pD 0 b (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := iterate_zero_fun Dt Dt_zero_fun b
        rw [pD_succ_t, show Dt f = fun _ => 0 from funext h2, e, abs_zero]
        exact add_nonneg p1 p2
    · rw [pD_succ_s hf, show Ds f = fun x => A x * f x from funext h1]
      refine (pD_mul_le k hA.smPer.1 hf x hM0 (Q := C * |f x|) p1 (fun a b h => hM a b h x) (fun a b hh => h a b hh x) a b
        (by omega)).trans ?_
      rw [show 2 ^ k * M * (C * |f x|) = 2 ^ k * M * C * |f x| by ring]
      exact le_add_of_nonneg_left p1

theorem isCoef_negA (hβ : IsCutoff β) (δ : ℝ) : IsCoef fun x : ℝ × ℝ => negA δ β x.1 := by
  have h1 := (IsCoef.const 1).add ((IsCoef.const (-2)).mul (isCoef_of_s (mult_cut hβ)))
  have h2 := (IsCoef.const δ).mul h1
  have e : (fun x : ℝ × ℝ => negA δ β x.1) = fun x => δ * (1 + -2 * β x.1) := by funext x; simp only [negA]; ring
  rw [e]; exact h2

/-- `e^{ρ h(s)}`, `h(s) ~ |s|`, times a coefficient. -/
def upC (ρ : ℝ) (β : ℝ → ℝ) (N : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := negPsi (-ρ) β x.1 * N x

theorem exists_up_bound (hβ : IsCutoff β) (hρ : 0 ≤ ρ) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ a b, a + b ≤ k → ∀ x : ℝ × ℝ,
    |pD a b (fun x : ℝ × ℝ => negPsi (-ρ) β x.1) x| ≤ C * Real.exp (ρ * |x.1|) := by
  have hd := contDiff_negPsi (δ := -ρ) hβ
  have hA := isCoef_negA hβ ρ
  obtain ⟨C, hC, h⟩ := exists_rel_bound (f := fun x : ℝ × ℝ => negPsi (-ρ) β x.1) (hd.comp contDiff_fst) hA
    (fun x => by
      rw [congrFun (Ds_fun_s (hd.differentiable (by simp))) x, deriv_negPsi hβ]
      simp only [negA]; ring)
    (fun x => congrFun (Dt_fun_s (hd.differentiable (by simp))) x) k
  refine ⟨C, hC, fun a b hab x => (h a b hab x).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  rw [abs_of_pos (negPsi_pos _), negPsi]
  refine Real.exp_le_exp.2 ?_
  have := (le_abs_self _).trans (abs_negH_le hβ x.1)
  nlinarith

theorem exists_upC_ckLe (hβ : IsCutoff β) (hρ : 0 ≤ ρ) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ {N : ℝ × ℝ → ℝ} {ε : ℝ},
    ContDiff ℝ ∞ N → ExpLe k ε ρ N → CkLe k (C * ε) (upC ρ β N) := by
  obtain ⟨C, hC, h⟩ := exists_up_bound hβ hρ k
  refine ⟨2 ^ k * C, by positivity, fun {N ε} hN hE a b hab x => ?_⟩
  have := hE.nonneg
  refine (pD_mul_le k ((contDiff_negPsi hβ).comp contDiff_fst) hN x (P := C * Real.exp (ρ * |x.1|))
    (Q := ε * Real.exp (-ρ * |x.1|)) (by positivity) (by positivity) (fun a b hh => h a b hh x)
    (fun a b hh => hE a b hh x) a b hab).trans (le_of_eq ?_)
  have e : Real.exp (ρ * |x.1|) * Real.exp (-ρ * |x.1|) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (2 ^ k * C * ε) * e

theorem IsEndDecaying.isCoef_upC (hN : IsEndDecaying ρ N) (hβ : IsCutoff β) (hρ : 0 ≤ ρ) : IsCoef (upC ρ β N) where
  smPer := ⟨((contDiff_negPsi hβ).comp contDiff_fst).mul hN.smPer.1, fun s t => by simp only [upC, hN.smPer.2]⟩
  bdd a b := by
    obtain ⟨C, -, h⟩ := exists_upC_ckLe hβ hρ (a + b)
    obtain ⟨C', h'⟩ := hN.exists_expLe (a + b)
    exact ⟨_, h hN.smPer.1 h' a b le_rfl⟩

theorem IsEndDecaying.isCoef (hN : IsEndDecaying ρ N) (hρ : 0 ≤ ρ) : IsCoef N where
  smPer := hN.smPer
  bdd a b := by
    obtain ⟨C, hC⟩ := hN.exists_expLe (a + b)
    refine ⟨C, fun x => (hC a b le_rfl x).trans (mul_le_of_le_one_right hC.nonneg (Real.exp_le_one_iff.2 ?_))⟩
    nlinarith [abs_nonneg x.1]

theorem ExpLe.ckLe {k : ℕ} (h : ExpLe k ε ρ N) (hρ : 0 ≤ ρ) : CkLe k ε N := fun a b hab x =>
  (h a b hab x).trans (mul_le_of_le_one_right h.nonneg (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg x.1])))

/-! ### The antipodal constants -/

universe v

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}

variable (b ρ β) in
/-- `(1 - 2β(s)) e^{-ρ h(s)} κ(t)`. -/
def antiFun (κ : C(S¹, V)) (j : Fin n) (x : ℝ × ℝ) : ℝ := kFun b κ j x * (negA 1 β x.1 * negPsi ρ β x.1)

theorem isEndDecaying_antiFun (hs : IsLoopSmooth S) (hβ : IsCutoff β) (hρ : 0 ≤ ρ) {κ : C(S¹, V)}
    (hκ : κ ∈ kerLoops J S) (j : Fin n) : IsEndDecaying ρ (antiFun ρ β b κ j) :=
  (isCoef_kFun hs hκ j).mul_end ((isCoef_negA hβ 1).mul_end (isEndDecaying_negPsi hβ hρ))

theorem mkH_ext {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} {f : ℝ × ℝ → ℝ} (hf : SmoothW δ f) {u : H k hδ}
    (hu : valCLM k hδ u =ᵐ[cyl] f) : mkH k hδ hf = u :=
  H.ext_ae ((val_mkH (k := k) (hδ := hδ) hf).trans hu.symm)

variable (b J) in
/-- `κ ↦ (1 - 2β) e^{-ρ h} κ`, `ker A → H^{k,δ}`, `δ < ρ`. -/
def antiL (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hs : IsLoopSmooth S) (hβ : IsCutoff β) (hρ : δ < ρ) :
    kerLoops J S →ₗ[ℝ] (Fin n → H k hδ) where
  toFun κ j := mkH k hδ ((isEndDecaying_antiFun (b := b) hs hβ (hδ.trans hρ.le) κ.2 j).smoothW hρ)
  map_add' κ κ' := funext fun j => mkH_ext _ (by
    rw [Pi.add_apply, map_add]
    filter_upwards [Lp.coeFn_add (valCLM k hδ (mkH k hδ ((isEndDecaying_antiFun (b := b) hs hβ (hδ.trans hρ.le) κ.2 j).smoothW hρ)))
      (valCLM k hδ (mkH k hδ ((isEndDecaying_antiFun (b := b) hs hβ (hδ.trans hρ.le) κ'.2 j).smoothW hρ))),
      val_mkH (k := k) (hδ := hδ) ((isEndDecaying_antiFun (b := b) hs hβ (hδ.trans hρ.le) κ.2 j).smoothW hρ),
      val_mkH (k := k) (hδ := hδ) ((isEndDecaying_antiFun (b := b) hs hβ (hδ.trans hρ.le) κ'.2 j).smoothW hρ)]
      with x h1 h2 h3
    refine h1.trans ((congrArg₂ (· + ·) h2 h3).trans ?_)
    simp only [antiFun, kFun, Submodule.coe_add, ContinuousMap.add_apply, inner_add_right]; ring)
  map_smul' c κ := funext fun j => mkH_ext _ (by
    rw [RingHom.id_apply, Pi.smul_apply, map_smul]
    filter_upwards [Lp.coeFn_smul c (valCLM k hδ (mkH k hδ ((isEndDecaying_antiFun (b := b) hs hβ (hδ.trans hρ.le) κ.2 j).smoothW hρ))),
      val_mkH (k := k) (hδ := hδ) ((isEndDecaying_antiFun (b := b) hs hβ (hδ.trans hρ.le) κ.2 j).smoothW hρ)] with x h1 h2
    refine h1.trans ((congrArg (c * ·) h2).trans ?_)
    simp only [antiFun, kFun, Submodule.coe_smul, ContinuousMap.smul_apply, real_inner_smul_right]; ring)

variable (b J) in
/-- **`κ ↦ (N^t ∂_t + N⁰)((1 - 2β) κ)`**, `ker A → H^{k,δ}`, for coefficients which decay like `e^{-ρ|s|}`. -/
def antiP (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) (hρ : δ < ρ)
    {Mt M0 : Fin n → Fin n → ℝ × ℝ → ℝ} (ht : ∀ i j, IsEndDecaying ρ (Mt i j)) (h0 : ∀ i j, IsEndDecaying ρ (M0 i j)) :
    kerLoops J S →L[ℝ] (Fin n → H k hδ) :=
  haveI := finiteDimensional_kerLoops (J := J) hS
  (pOp hδ k (fun i j => upC ρ β (Mt i j)) (fun i j => upC ρ β (M0 i j))
    (fun i j => (ht i j).isCoef_upC hβ (hδ.trans hρ.le)) (fun i j => (h0 i j).isCoef_upC hβ (hδ.trans hρ.le))).comp
    (LinearMap.toContinuousLinearMap (antiL b J (k + 1) hδ hs hβ hρ))

section Anti

variable {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} {Mt M0 : Fin n → Fin n → ℝ × ℝ → ℝ}
  {ht : ∀ i j, IsEndDecaying ρ (Mt i j)} {h0 : ∀ i j, IsEndDecaying ρ (M0 i j)}

theorem antiL_apply (hs : IsLoopSmooth S) (hβ : IsCutoff β) (hρ : δ < ρ) (κ : kerLoops J S) (j : Fin n) :
    antiL b J k hδ hs hβ hρ κ j =
      mkH k hδ ((isEndDecaying_antiFun (b := b) hs hβ (hδ.trans hρ.le) κ.2 j).smoothW hρ) := rfl

theorem lowH_mkH {f : ℝ × ℝ → ℝ} (hf : SmoothW δ f) : lowH k hδ (mkH (k + 1) hδ hf) = mkH k hδ hf := rfl

theorem antiP_apply (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) (hρ : δ < ρ) (κ : kerLoops J S) :
    antiP b J k hδ hS hs hβ hρ ht h0 κ = pOp hδ k (fun i j => upC ρ β (Mt i j)) (fun i j => upC ρ β (M0 i j))
      (fun i j => (ht i j).isCoef_upC hβ (hδ.trans hρ.le)) (fun i j => (h0 i j).isCoef_upC hβ (hδ.trans hρ.le))
      (antiL b J (k + 1) hδ hs hβ hρ κ) := rfl

/-- **The function of `antiP κ`** is `N^t ∂_t φ + N⁰ φ` with `φ = (1 - 2β(s)) κ(t)`. -/
theorem val_antiP (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) (hρ : δ < ρ) (κ : kerLoops J S) (i : Fin n) :
    valCLM k hδ (antiP b J k hδ hS hs hβ hρ ht h0 κ i) =ᵐ[cyl] fun x =>
      ∑ j, (Mt i j x * ((1 - 2 * β x.1) * Dt (kFun b κ j) x) + M0 i j x * ((1 - 2 * β x.1) * kFun b κ j x)) := by
  have hρ0 := hδ.trans hρ.le
  have hW : ∀ j, SmoothW δ (antiFun ρ β b κ j) := fun j => (isEndDecaying_antiFun (b := b) hs hβ hρ0 κ.2 j).smoothW hρ
  have e : antiP b J k hδ hS hs hβ hρ ht h0 κ i = ∑ j,
      (mulF k hδ (upC ρ β (Mt i j)) ((ht i j).isCoef_upC hβ hρ0) (mkH k hδ (hW j).dt) +
        mulF k hδ (upC ρ β (M0 i j)) ((h0 i j).isCoef_upC hβ hρ0) (mkH k hδ (hW j))) := by
    rw [antiP_apply, pOp_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [antiL_apply, dtH_mkH, lowH_mkH]
  rw [e, map_sum]
  have e2 := coeFn_sumLp Finset.univ fun j => valCLM k hδ
    (mulF k hδ (upC ρ β (Mt i j)) ((ht i j).isCoef_upC hβ hρ0) (mkH k hδ (hW j).dt) +
        mulF k hδ (upC ρ β (M0 i j)) ((h0 i j).isCoef_upC hβ hρ0) (mkH k hδ (hW j)))
  filter_upwards [e2, ae_all_iff.2 fun j => val_mulF ((ht i j).isCoef_upC hβ hρ0) (mkH k hδ (hW j).dt),
    ae_all_iff.2 fun j => val_mulF ((h0 i j).isCoef_upC hβ hρ0) (mkH k hδ (hW j)),
    ae_all_iff.2 fun j => val_mkH (k := k) (hδ := hδ) (hW j).dt, ae_all_iff.2 fun j => val_mkH (k := k) (hδ := hδ) (hW j),
    ae_all_iff.2 fun j => Lp.coeFn_add (valCLM k hδ (mulF k hδ (upC ρ β (Mt i j)) ((ht i j).isCoef_upC hβ hρ0) (mkH k hδ (hW j).dt)))
      (valCLM k hδ (mulF k hδ (upC ρ β (M0 i j)) ((h0 i j).isCoef_upC hβ hρ0) (mkH k hδ (hW j))))]
    with x a1 a2 a3 a4 a5 a6
  rw [a1]
  refine Finset.sum_congr rfl fun j _ => ?_
  have a4' : valCLM k hδ (mkH k hδ (hW j).dt) x = Dt (antiFun ρ β b κ j) x := a4 j
  have a5' : valCLM k hδ (mkH k hδ (hW j)) x = antiFun ρ β b κ j x := a5 j
  rw [map_add, a6 j, Pi.add_apply, a2 j, a3 j, a4', a5']
  have hk := (isCoef_kFun (b := b) hs κ.2 j).smPer.1
  have hψ := (((isCoef_negA hβ 1).mul_end (isEndDecaying_negPsi hβ hρ0))).smPer.1
  have d1 : Dt (antiFun ρ β b κ j) x = Dt (kFun b κ j) x * (negA 1 β x.1 * negPsi ρ β x.1) := by
    have h1 := Dt_mul (hk.differentiable (by simp)) (hψ.differentiable (by simp)) x
    have h2 : Dt (fun x : ℝ × ℝ => negA 1 β x.1 * negPsi ρ β x.1) x = 0 :=
      congrFun (Dt_fun_s (χ := fun s => negA 1 β s * negPsi ρ β s)
        (((contDiff_negA hβ).mul (contDiff_negPsi hβ)).differentiable (by simp))) x
    rw [h2, mul_zero, add_zero] at h1
    exact h1
  rw [d1]
  have e3 : negPsi (-ρ) β x.1 * negPsi ρ β x.1 = 1 := by rw [negPsi, negPsi, ← Real.exp_add]; simp
  simp only [upC, antiFun, negA, one_mul]
  linear_combination ((1 - 2 * β x.1) * (Mt i j x * Dt (kFun b κ j) x + M0 i j x * kFun b κ j x)) * e3

variable (b J k) in
/-- **`antiP` is small if the coefficients are small.** -/
theorem exists_norm_antiP_le (hδ : 0 ≤ δ) (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) (hρ : δ < ρ) :
    ∃ C, 0 ≤ C ∧ ∀ {ε : ℝ} {Mt M0 : Fin n → Fin n → ℝ × ℝ → ℝ} (ht : ∀ i j, IsEndDecaying ρ (Mt i j))
      (h0 : ∀ i j, IsEndDecaying ρ (M0 i j)), 0 ≤ ε → (∀ i j, ExpLe k ε ρ (Mt i j)) → (∀ i j, ExpLe k ε ρ (M0 i j)) →
      ‖antiP b J k hδ hS hs hβ hρ ht h0‖ ≤ C * ε := by
  have := finiteDimensional_kerLoops (J := J) hS
  obtain ⟨C, hC, h⟩ := exists_upC_ckLe hβ (hδ.trans hρ.le) k
  set Λ := LinearMap.toContinuousLinearMap (antiL b J (k + 1) hδ hs hβ hρ)
  refine ⟨2 * n * 4 ^ k * C * ‖Λ‖, by positivity, fun {ε Mt M0} ht h0 hε h1 h2 => ?_⟩
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (norm_pOp_le (M := C * ε) (by positivity)
    (fun i j => h (ht i j).smPer.1 (h1 i j)) fun i j => h (h0 i j).smPer.1 (h2 i j)) (norm_nonneg _)).trans
    (le_of_eq (by ring))

end Anti

end SFT.Fredholm
