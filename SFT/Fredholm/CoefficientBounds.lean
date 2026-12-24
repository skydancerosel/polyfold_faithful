import SFT.Fredholm.CylinderOperator

/-!
# Bounds for coefficients: small coefficients on long necks give small operators

Preparation for the estimates on long necks near a periodic orbit (Fish–Hofer, *Lectures on Polyfolds and Symplectic Field
Theory*, Theorem 11.3; HWZ, *Applications of Polyfold Theory I*, §4.3, for nodes).  Near a neck `[0, R] × S¹` the linearized
operator is `∂_s + J ∂_t + S(t)` plus terms `N^t ∂_t + N⁰` whose coefficients decay like `e^{-ρ min(s, R - s)}`.

* `CkLe k M A`: all derivatives of `A` of order `≤ k` are bounded by `M`; `CkLe.mul`: products.
* **`norm_mulF_le`**: `‖A u‖_{H^{k,δ}} ≤ 4^k M ‖u‖_{H^{k,δ}}` if `CkLe k M A`.
* `pOp Nt N0`: the operator `N^t ∂_t + N⁰ : H^{k+1,δ} → H^{k,δ}`; **`norm_pOp_le`**.
* `IsNeckDecaying ρ R N`: a family `N_i` on the necks `[0, R_i] × S¹` with `|D^α N_i| ≤ C_α e^{-ρ min(s, R_i - s)}`, the constants
  independent of `i`; `neckCut`: the cut-off function of `[s₀, R - s₀]`; **`IsNeckDecaying.small`**: after the cut-off the
  coefficients are as small as one likes, in every `C^k`, uniformly in `i`, if `s₀` is large.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg

noncomputable section

namespace SFT.Fredholm

/-! ### Derivatives up to order `k` -/

/-- All derivatives of `A` of order `≤ k` are bounded by `M`. -/
def CkLe (k : ℕ) (M : ℝ) (A : ℝ × ℝ → ℝ) : Prop := ∀ a b, a + b ≤ k → ∀ x, |pD a b A x| ≤ M

/-- **Products**, at a point: `|D^α(A B)(x)| ≤ 2^k P Q`. -/
theorem pD_mul_le : ∀ (k : ℕ) {A B : ℝ × ℝ → ℝ} (_ : ContDiff ℝ ∞ A) (_ : ContDiff ℝ ∞ B) (x : ℝ × ℝ) {P Q : ℝ}
    (_ : 0 ≤ P) (_ : 0 ≤ Q) (_ : ∀ a b, a + b ≤ k → |pD a b A x| ≤ P)
    (_ : ∀ a b, a + b ≤ k → |pD a b B x| ≤ Q) (a b : ℕ), a + b ≤ k →
    |pD a b (fun y => A y * B y) x| ≤ 2 ^ k * P * Q := by
  intro k
  induction k with
  | zero =>
    intro A B _ _ x P Q hP hQ h1 h2 a b hab
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    have e1 : |A x| ≤ P := h1 0 0 le_rfl
    have e2 : |B x| ≤ Q := h2 0 0 le_rfl
    change |A x * B x| ≤ _
    rw [abs_mul, pow_zero, one_mul]
    exact mul_le_mul e1 e2 (abs_nonneg _) hP
  | succ k ih =>
    intro A B hA hB x P Q hP hQ h1 h2 a b hab
    have hds : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (Ds f) := fun h =>
      (h.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have hdt : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (Dt f) := fun h =>
      (h.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have key : ∀ {A' B' : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ A' → ContDiff ℝ ∞ B' →
        (∀ a b, a + b ≤ k → |pD a b A' x| ≤ P) → (∀ a b, a + b ≤ k → |pD a b B' x| ≤ Q) → ∀ a b, a + b ≤ k →
        |pD a b (fun y => A' y * B y + A y * B' y) x| ≤ 2 ^ (k + 1) * P * Q :=
      fun hA' hB' h1' h2' a b hab => by
        rw [show pD a b (fun y => _ * B y + A y * _) x = _ from
          congrFun (pD_add_fun (hA'.mul hB) (hA.mul hB') a b) x]
        refine (abs_add_le _ _).trans ?_
        have e1 := ih hA' hB x hP hQ h1' (fun a b h => h2 a b (by omega)) a b hab
        have e2 := ih hA hB' x hP hQ (fun a b h => h1 a b (by omega)) h2' a b hab
        rw [pow_succ]; linarith
    have low : ∀ a b, a + b ≤ k → |pD a b (fun y => A y * B y) x| ≤ 2 ^ (k + 1) * P * Q := fun a b h => by
      refine (ih hA hB x hP hQ (fun a b h => h1 a b (by omega)) (fun a b h => h2 a b (by omega)) a b h).trans ?_
      have : 0 ≤ 2 ^ k * P * Q := by positivity
      rw [pow_succ]; linarith
    rcases a with _ | a
    · rcases b with _ | b
      · exact low 0 0 (by omega)
      · have e : Dt (fun y => A y * B y) = fun y => Dt A y * B y + A y * Dt B y := funext fun y =>
          Dt_mul (hA.differentiable (by simp)) (hB.differentiable (by simp)) y
        rw [pD_succ_t, e]
        exact key (hdt hA) (hdt hB) (fun a b h => by rw [← pD_succ_t]; exact h1 _ _ (by omega))
          (fun a b h => by rw [← pD_succ_t]; exact h2 _ _ (by omega)) 0 b (by omega)
    · have e : Ds (fun y => A y * B y) = fun y => Ds A y * B y + A y * Ds B y := funext fun y =>
        Ds_mul (hA.differentiable (by simp)) (hB.differentiable (by simp)) y
      rw [pD_succ_s (hA.mul hB), e]
      exact key (hds hA) (hds hB) (fun a b h => by rw [← pD_succ_s hA]; exact h1 _ _ (by omega))
        (fun a b h => by rw [← pD_succ_s hB]; exact h2 _ _ (by omega)) a b (by omega)

namespace CkLe

variable {k : ℕ} {M M' : ℝ} {A B : ℝ × ℝ → ℝ}

theorem nonneg (h : CkLe k M A) : 0 ≤ M := (abs_nonneg _).trans (h 0 0 (by omega) (0, 0))

theorem mono (h : CkLe k M A) (hM : M ≤ M') : CkLe k M' A := fun a b hab x => (h a b hab x).trans hM

theorem mono_left {l : ℕ} (h : CkLe k M A) (hl : l ≤ k) : CkLe l M A := fun a b hab x => h a b (hab.trans hl) x

theorem mul (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (h : CkLe k M A) (h' : CkLe k M' B) :
    CkLe k (2 ^ k * M * M') fun x => A x * B x := fun a b hab x =>
  pD_mul_le k hA hB x h.nonneg h'.nonneg (fun a b h1 => h a b h1 x) (fun a b h1 => h' a b h1 x) a b hab

theorem ds (hA : ContDiff ℝ ∞ A) (h : CkLe (k + 1) M A) : CkLe k M (Ds A) := fun a b hab x => by
  rw [← pD_succ_s hA]; exact h _ _ (by omega) x

theorem dt (h : CkLe (k + 1) M A) : CkLe k M (Dt A) := fun a b hab x => by
  rw [← pD_succ_t]; exact h _ _ (by omega) x

end CkLe

theorem IsCoef.exists_ckLe {A : ℝ × ℝ → ℝ} (hA : IsCoef A) (k : ℕ) : ∃ M, CkLe k M A := by
  choose C hC using hA.bdd
  refine ⟨∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1), |C p.1 p.2|, fun a b hab x => ?_⟩
  refine (hC a b x).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun p : ℕ × ℕ => |C p.1 p.2|) (fun _ _ => abs_nonneg _)
    (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩ :
      (a, b) ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1))

theorem IsCoef.mul {A B : ℝ × ℝ → ℝ} (hA : IsCoef A) (hB : IsCoef B) : IsCoef fun x => A x * B x where
  smPer := ⟨hA.smPer.1.mul hB.smPer.1, fun s t => by simp only [hA.smPer.2, hB.smPer.2]⟩
  bdd a b := by
    obtain ⟨M, hM⟩ := hA.exists_ckLe (a + b)
    obtain ⟨M', hM'⟩ := hB.exists_ckLe (a + b)
    exact ⟨_, hM.mul hA.smPer.1 hB.smPer.1 hM' a b le_rfl⟩

/-! ### The norm of a multiplication operator -/

variable {δ : ℝ} {hδ : 0 ≤ δ}

theorem norm_wdv_mulF {k : ℕ} {A : ℝ × ℝ → ℝ} (hA : IsCoef A) {M : ℝ} (hM : 0 ≤ M) (h : ∀ x, |A x| ≤ M)
    (u : H k hδ) : ‖wdv (H.toSub (mulF k hδ A hA u)) (idx0 k)‖ ≤ M * ‖u‖ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_wdv_le u (idx0 k)) hM)
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_wdv (H.toSub (mulF k hδ A hA u)) (idx0 k), coeFn_wdv (H.toSub u) (idx0 k),
    dv_idx0 (H.toSub (mulF k hδ A hA u)), dv_idx0 (H.toSub u), val_mulF hA u] with x h1 h2 h3 h4 h5
  have h6 : (H.toSub (mulF k hδ A hA u) : Lp ℝ 2 cyl) x = A x * (H.toSub u : Lp ℝ 2 cyl) x := h5
  rw [h1, h2, h3, h4, h6, Real.norm_eq_abs, Real.norm_eq_abs, mul_left_comm, abs_mul]
  exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)

/-- **`‖A u‖ ≤ 4^k M ‖u‖`** on `H^{k,δ}(ℝ × S¹)`, if the derivatives of `A` of order `≤ k` are bounded by `M`. -/
theorem norm_mulF_le : ∀ (k : ℕ) {A : ℝ × ℝ → ℝ} (hA : IsCoef A) {M : ℝ} (_ : CkLe k M A) (u : H k hδ),
    ‖mulF k hδ A hA u‖ ≤ 4 ^ k * M * ‖u‖
  | 0, A, hA, M, h, u => by
    have h1 := norm_wdv_mulF hA h.nonneg (h 0 0 le_rfl) u
    have h2 := norm_sq_H0 (mulF 0 hδ A hA u)
    rw [pow_zero, one_mul]
    rwa [(pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2]
  | k + 1, A, hA, M, h, u => by
    have hM := h.nonneg
    have h0 := norm_wdv_mulF hA hM (h 0 0 (by omega)) u
    have h1 := norm_sq_le_split (mulF (k + 1) hδ A hA u)
    have hk := h.mono_left (Nat.le_succ k)
    have c0 : (0 : ℝ) ≤ 4 ^ k * M := by positivity
    have key : ∀ {B : ℝ × ℝ → ℝ} (hB : IsCoef B) (_ : CkLe k M B) (v : H k hδ) (_ : ‖v‖ ≤ ‖u‖),
        ‖mulF k hδ A hA v + mulF k hδ B hB (lowH k hδ u)‖ ≤ 2 * (4 ^ k * M * ‖u‖) := fun hB hB' v hv => by
      refine (norm_add_le _ _).trans ?_
      have e1 := (norm_mulF_le k hA hk v).trans (mul_le_mul_of_nonneg_left hv c0)
      have e2 := (norm_mulF_le k hB hB' (lowH k hδ u)).trans (mul_le_mul_of_nonneg_left (norm_lowH_le u) c0)
      linarith
    have h2 := key hA.ds (h.ds hA.smPer.1) _ (norm_dsH_le u)
    have h3 := key hA.dt h.dt _ (norm_dtH_le u)
    rw [dsH_mulF, dtH_mulF] at h1
    set N := 4 ^ k * M * ‖u‖ with hN
    have hN0 : 0 ≤ N := by positivity
    have h4 : M * ‖u‖ ≤ N := by
      rw [hN, mul_assoc]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    refine le_of_sq_le_sq (h1.trans ?_) (by positivity)
    have q1 := pow_le_pow_left₀ (norm_nonneg _) (h0.trans h4) 2
    have q2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have q3 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    have e : 4 ^ (k + 1) * M * ‖u‖ = 4 * N := by rw [hN, pow_succ]; ring
    rw [e]
    nlinarith [sq_nonneg N]

/-! ### The operators `N^t ∂_t + N⁰` -/

variable {n : ℕ}

variable (hδ) in
/-- **`N^t ∂_t + N⁰ : H^{k+1,δ} → H^{k,δ}`**, for matrices of coefficients. -/
def pOp (k : ℕ) (Nt N0 : Fin n → Fin n → ℝ × ℝ → ℝ) (ht : IsCoefMat Nt) (h0 : IsCoefMat N0) :
    (Fin n → H (k + 1) hδ) →L[ℝ] (Fin n → H k hδ) :=
  ContinuousLinearMap.pi fun i => ∑ l,
    ((mulF k hδ (Nt i l) (ht i l)).comp ((dtH k hδ).comp (ContinuousLinearMap.proj l)) +
      (mulF k hδ (N0 i l) (h0 i l)).comp ((lowH k hδ).comp (ContinuousLinearMap.proj l)))

variable {k : ℕ} {Nt N0 : Fin n → Fin n → ℝ × ℝ → ℝ} {ht : IsCoefMat Nt} {h0 : IsCoefMat N0}

theorem pOp_apply (v : Fin n → H (k + 1) hδ) (i : Fin n) : pOp hδ k Nt N0 ht h0 v i =
    ∑ l, (mulF k hδ (Nt i l) (ht i l) (dtH k hδ (v l)) + mulF k hδ (N0 i l) (h0 i l) (lowH k hδ (v l))) := by
  simp [pOp]

/-- **Small coefficients give small operators.** -/
theorem norm_pOp_le {M : ℝ} (hM : 0 ≤ M) (h1 : ∀ i l, CkLe k M (Nt i l)) (h2 : ∀ i l, CkLe k M (N0 i l)) :
    ‖pOp hδ k Nt N0 ht h0‖ ≤ 2 * n * 4 ^ k * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [pOp_apply]
  have c0 : (0 : ℝ) ≤ 4 ^ k * M := by positivity
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => 2 * (4 ^ k * M * ‖v‖)) fun l _ => ?_).trans ?_)
  · refine (norm_add_le _ _).trans ?_
    have e1 := (norm_mulF_le k (ht i l) (h1 i l) (dtH k hδ (v l))).trans
      (mul_le_mul_of_nonneg_left ((norm_dtH_le (v l)).trans (norm_le_pi_norm v l)) c0)
    have e2 := (norm_mulF_le k (h0 i l) (h2 i l) (lowH k hδ (v l))).trans
      (mul_le_mul_of_nonneg_left ((norm_lowH_le (v l)).trans (norm_le_pi_norm v l)) c0)
    linarith
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)

/-- `N^t ∂_t + N⁰` and the inclusions of the levels. -/
theorem lowH_pOp (v : Fin n → H (k + 1 + 1) hδ) (i : Fin n) : lowH k hδ (pOp hδ (k + 1) Nt N0 ht h0 v i) =
    pOp hδ k Nt N0 ht h0 (fun l => lowH (k + 1) hδ (v l)) i := by
  simp only [pOp_apply, map_sum, map_add, lowH_mulF, lowH_dtH]

/-! ### Coefficients on long necks -/

section Neck

variable {ι : Type*} {ρ : ℝ} {R : ι → ℝ} {N : ι → ℝ × ℝ → ℝ} {β : ℝ → ℝ}

/-- **Coefficients which decay from the ends of the necks** `[0, R_i] × S¹`, with constants independent of `i`:
`|D^α N_i(s,t)| ≤ C_α e^{-ρ min(s, R_i - s)}`.  Nothing is assumed outside the necks. -/
structure IsNeckDecaying (ρ : ℝ) (R : ι → ℝ) (N : ι → ℝ × ℝ → ℝ) : Prop where
  smPer : ∀ i, SmPer (N i)
  bound : ∀ a b, ∃ C, ∀ i x, x.1 ∈ Icc 0 (R i) → |pD a b (N i) x| ≤ C * Real.exp (-ρ * min x.1 (R i - x.1))

/-- **The cut-off function** of the part `[s₀, R - s₀]` of the neck. -/
def neckCut (β : ℝ → ℝ) (s₀ R s : ℝ) : ℝ := β (s₀ - s) * β (s - (R - s₀))

theorem neckCut_eq_one (hβ : IsCutoff β) {s₀ R s : ℝ} (h1 : s₀ + 1 ≤ s) (h2 : s ≤ R - s₀ - 1) :
    neckCut β s₀ R s = 1 := by
  rw [neckCut, hβ.one_of_le _ (by linarith), hβ.one_of_le _ (by linarith), one_mul]

theorem isCoef_neckCut (hβ : IsCutoff β) (s₀ R : ℝ) (k : ℕ) {M : ℝ}
    (hM : ∀ i ≤ k, ∀ s, |iteratedDeriv i β s| ≤ M) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => neckCut β s₀ R x.1) ∧ CkLe k (2 ^ k * M * M) fun x => neckCut β s₀ R x.1 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by omega) 0)
  have c1 : ContDiff ℝ ∞ fun s => β (s₀ - s) := hβ.smooth.comp (contDiff_const.sub contDiff_id)
  have c2 : ContDiff ℝ ∞ fun s => β (s - (R - s₀)) := hβ.smooth.comp (contDiff_id.sub contDiff_const)
  have b1 : CkLe k M fun x : ℝ × ℝ => β (s₀ - x.1) := fun a b hab x => by
    rw [pD_fun_s c1]
    split_ifs with hb
    · rw [iteratedDeriv_comp_const_sub]
      beta_reduce
      rw [smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hM a (by omega) _
    · simpa using hM0
  have b2 : CkLe k M fun x : ℝ × ℝ => β (x.1 - (R - s₀)) := fun a b hab x => by
    rw [pD_fun_s c2]
    split_ifs with hb
    · rw [iteratedDeriv_comp_sub_const]
      exact hM a (by omega) _
    · simpa using hM0
  have d1 := c1.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have d2 := c2.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  exact ⟨d1.mul d2, b1.mul d1 d2 b2⟩

theorem pD_neckCut_mul_zero (hβ : IsCutoff β) {s₀ R : ℝ} (A : ℝ × ℝ → ℝ) {x : ℝ × ℝ}
    (hx : x.1 ∉ Icc (s₀ - 1) (R - s₀ + 1)) (a b : ℕ) : pD a b (fun y => neckCut β s₀ R y.1 * A y) x = 0 := by
  have ho : IsOpen {y : ℝ × ℝ | y.1 ∉ Icc (s₀ - 1) (R - s₀ + 1)} := (isClosed_Icc.preimage continuous_fst).isOpen_compl
  have hz : ∀ y ∈ {y : ℝ × ℝ | y.1 ∉ Icc (s₀ - 1) (R - s₀ + 1)}, neckCut β s₀ R y.1 * A y = 0 := fun y hy => by
    rcases lt_or_ge y.1 (s₀ - 1) with h | h
    · rw [neckCut, hβ.zero_of_ge (by linarith), zero_mul, zero_mul]
    · have : R - s₀ + 1 < y.1 := not_le.1 fun h' => hy ⟨h, h'⟩
      rw [neckCut, hβ.zero_of_ge (s := y.1 - (R - s₀)) (by linarith), mul_zero, zero_mul]
  -- both derivatives keep the vanishing on an open set
  have hD : ∀ {f : ℝ × ℝ → ℝ} (v : ℝ × ℝ), (∀ y ∈ {y : ℝ × ℝ | y.1 ∉ Icc (s₀ - 1) (R - s₀ + 1)}, f y = 0) →
      ∀ y ∈ {y : ℝ × ℝ | y.1 ∉ Icc (s₀ - 1) (R - s₀ + 1)}, fderiv ℝ f y v = 0 := fun {f} v hf y hy => by
    have : f =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by filter_upwards [ho.mem_nhds hy] with z hz using hf z hz
    rw [this.fderiv_eq]; simp
  have hit : ∀ (v : ℝ × ℝ) (f : ℝ × ℝ → ℝ), (∀ y ∈ {y : ℝ × ℝ | y.1 ∉ Icc (s₀ - 1) (R - s₀ + 1)}, f y = 0) →
      ∀ j : ℕ, ∀ y ∈ {y : ℝ × ℝ | y.1 ∉ Icc (s₀ - 1) (R - s₀ + 1)},
        (fun g : ℝ × ℝ → ℝ => fun z => fderiv ℝ g z v)^[j] f y = 0 := fun v f hf j => by
    induction j with
    | zero => exact hf
    | succ j ih => rw [Function.iterate_succ_apply']; exact hD v ih
  exact hit (1, 0) _ (hit (0, 1) _ hz b) a x hx

/-- After the cut-off the coefficients are coefficients on the whole cylinder. -/
theorem IsNeckDecaying.isCoef (hN : IsNeckDecaying ρ R N) (hρ : 0 ≤ ρ) (hβ : IsCutoff β) {s₀ : ℝ} (hs : 1 ≤ s₀)
    (i : ι) : IsCoef fun x => neckCut β s₀ (R i) x.1 * N i x := by
  refine ⟨⟨(isCoef_neckCut hβ s₀ (R i) 0 (mult_cut hβ 0).bdd.choose_spec).1.mul (hN.smPer i).1, fun s t => by
    simp only [(hN.smPer i).2]⟩, fun a b => ?_⟩
  obtain ⟨M, hM⟩ := (mult_cut hβ (a + b)).bdd
  have hc := isCoef_neckCut hβ s₀ (R i) (a + b) hM
  choose C hC using hN.bound
  set Q := ∑ p ∈ Finset.range (a + b + 1) ×ˢ Finset.range (a + b + 1), |C p.1 p.2|
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2 ^ (a + b) * (2 ^ (a + b) * M * M) * Q, fun x => ?_⟩
  by_cases hx : x.1 ∈ Icc (s₀ - 1) (R i - s₀ + 1)
  · refine pD_mul_le (a + b) hc.1 (hN.smPer i).1 x hc.2.nonneg hQ (fun a b h => hc.2 a b h x) (fun a' b' h => ?_)
      a b le_rfl
    have hx' : x.1 ∈ Icc 0 (R i) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine (hC a' b' i x hx').trans (((mul_le_of_le_one_right (abs_nonneg _) ?_)).trans
      (Finset.single_le_sum (f := fun p : ℕ × ℕ => |C p.1 p.2|) (fun _ _ => abs_nonneg _)
        (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩ :
          (a', b') ∈ Finset.range (a + b + 1) ×ˢ Finset.range (a + b + 1))) |> (mul_le_mul_of_nonneg_right
            (le_abs_self _) (Real.exp_pos _).le).trans)
    have := le_min hx'.1 (sub_nonneg.2 hx'.2)
    exact Real.exp_le_one_iff.2 (by nlinarith)
  · rw [pD_neckCut_mul_zero hβ (N i) hx, abs_zero]
    have := hc.2.nonneg
    positivity

/-- **Cut off far from the ends of the necks, the coefficients are small** in every `C^k`, uniformly in the family: the
bound is `C e^{-ρ s₀}`. -/
theorem IsNeckDecaying.exists_ckLe (hN : IsNeckDecaying ρ R N) (hρ : 0 ≤ ρ) (hβ : IsCutoff β) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ s₀, 1 ≤ s₀ → ∀ i,
      CkLe k (C * Real.exp (-ρ * s₀)) fun x => neckCut β s₀ (R i) x.1 * N i x := by
  obtain ⟨M, hM⟩ := (mult_cut hβ k).bdd
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by omega) 0)
  choose C hC using hN.bound
  set Q := ∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1), |C p.1 p.2|
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2 ^ k * (2 ^ k * M * M) * (Q * Real.exp ρ), by positivity, fun s₀ hs i a b hab x => ?_⟩
  have hc := isCoef_neckCut hβ s₀ (R i) k hM
  by_cases hx : x.1 ∈ Icc (s₀ - 1) (R i - s₀ + 1)
  · refine (pD_mul_le k hc.1 (hN.smPer i).1 x hc.2.nonneg (Q := Q * Real.exp ρ * Real.exp (-ρ * s₀)) (by positivity)
      (fun a b h => hc.2 a b h x) (fun a' b' h => ?_) a b hab).trans (le_of_eq (by ring))
    have hx' : x.1 ∈ Icc 0 (R i) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine (hC a' b' i x hx').trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun p : ℕ × ℕ => |C p.1 p.2|)
      (fun _ _ => abs_nonneg _) (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩ :
          (a', b') ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1)))) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hQ
    have : s₀ - 1 ≤ min x.1 (R i - x.1) := le_min hx.1 (by linarith [hx.2])
    nlinarith
  · rw [pD_neckCut_mul_zero hβ (N i) hx, abs_zero]; positivity

/-- **Smallness**: for every `ε > 0` there is `s₁` such that for all `s₀ ≥ s₁` and all `i` the derivatives of order
`≤ k` of the coefficients, cut off at `s₀`, are bounded by `ε`. -/
theorem IsNeckDecaying.small (hN : IsNeckDecaying ρ R N) (hρ : 0 < ρ) (hβ : IsCutoff β) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₁, 1 ≤ s₁ ∧ ∀ s₀, s₁ ≤ s₀ → ∀ i, CkLe k ε fun x => neckCut β s₀ (R i) x.1 * N i x := by
  obtain ⟨C, hC, h⟩ := hN.exists_ckLe hρ.le hβ k
  have ht : Tendsto (fun s => C * Real.exp (-ρ * s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -ρ * s) atTop atBot := tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hρ)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  exact ⟨max 1 s₁, le_max_left _ _, fun s₀ hs i =>
    (h s₀ ((le_max_left _ _).trans hs) i).mono (hs₁ s₀ ((le_max_right _ _).trans hs)).le⟩

/-- **A decaying family which does not vanish**: `N_i = e^{-ρ s} cos(2π t)` on necks of any lengths. -/
theorem isNeckDecaying_example (hρ : 0 ≤ ρ) (R : ι → ℝ) :
    IsNeckDecaying ρ R fun _ x => Real.exp (-ρ * x.1) * Real.cos (2 * Real.pi * x.2) := by
  have c1 : ContDiff ℝ ∞ fun s : ℝ => Real.exp (-ρ * s) := by fun_prop
  have c2 : ContDiff ℝ ∞ fun t : ℝ => Real.cos (2 * Real.pi * t) := by fun_prop
  have hp : Periodic (fun t : ℝ => Real.cos (2 * Real.pi * t)) 1 := fun t => by
    simp only; rw [mul_add, mul_one, Real.cos_add_two_pi]
  have h2 := isCoef_of_t c2 hp
  have d1 := c1.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  refine ⟨fun i => ⟨d1.mul h2.smPer.1, fun s t => by simp only [hp t]⟩, fun a b => ?_⟩
  obtain ⟨M, hM⟩ := h2.exists_ckLe (a + b)
  have hM0 := hM.nonneg
  set P := ∑ j ∈ Finset.range (a + b + 1), ρ ^ j
  have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨2 ^ (a + b) * P * M, fun i x hx => ?_⟩
  refine (pD_mul_le (a + b) d1 h2.smPer.1 x (P := P * Real.exp (-ρ * x.1)) (by positivity) hM0 (fun a' b' h => ?_)
    (fun a' b' h => hM a' b' h x) a b le_rfl).trans ?_
  · change |pD a' b' (fun y : ℝ × ℝ => (fun s => Real.exp (-ρ * s)) y.1) x| ≤ _
    rw [pD_fun_s c1]
    split_ifs with hb
    · rw [iteratedDeriv_exp_const_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg hρ, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun j => ρ ^ j) (fun _ _ => by positivity)
        (Finset.mem_range.2 (by omega))) (Real.exp_pos _).le
    · rw [abs_zero]; positivity
  · have h3 : Real.exp (-ρ * x.1) ≤ Real.exp (-ρ * min x.1 (R i - x.1)) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_left x.1 (R i - x.1)])
    calc _ = 2 ^ (a + b) * P * M * Real.exp (-ρ * x.1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

end Neck

end SFT.Fredholm
