import GWMemoir.SobolevAlgebra

/-!
# Sobolev embedding and products in `H^{k,δ}(ℝ × S¹)` (Memoir §5.6, Theorem 5.7, pp. 164–165)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §5.6.  The disc blocks and the
neck blocks of `GWMemoir.SectionSpaces` are the spaces `H^{k,δ}(ℝ × S¹)`; the estimates of
`GWMemoir.SobolevAlgebra` for test functions pass to them by density (`dense_test`).

* `exists_unif_limit`: if test functions `φₙ → u` in `H^{k,δ}`, then for `a + b ≤ k - 2` the
  derivatives `∂^{(a,b)} φₙ` converge uniformly on `ℝ²` to a continuous representative of the weak
  derivative, with `(e^{δ|s|} g)² ≤ C ‖u‖²_{k,δ}`.
* **`sobolev_embedding`** (`H^{k,δ} ⊂ C^{k-2}`): every `u ∈ H^{k,δ}` has continuous representatives
  `g a b` of its weak derivatives of order `≤ k - 2`, bounded by `e^{-δ|s|} · C ‖u‖_{k,δ}`, and for
  order `≤ k - 3` the function `g a b` is differentiable with partial derivatives `g (a+1) b` and
  `g a (b+1)`.
* **`exists_mul`** (Theorem 5.7, p. 164): for `m ≥ 3`, `2 ≤ k ≤ m`, `δ, σ ≥ 0`, the product of
  `u ∈ H^{m,δ}` and `v ∈ H^{k,σ}` lies in `H^{k,δ+σ}`, with
  `‖u v‖_{k,δ+σ} ≤ C ‖u‖_{m,δ} ‖v‖_{k,σ}`.  `mulH` is this product and `mulL` the continuous
  bilinear map.  For `m = k ≥ 3` and equal weights this is the Banach algebra property
  (`mulSelf`, `norm_mulSelf_le`).
* `memoir_theorem_5_7` (the main estimate, `0 ≤ σ ≤ δ`, product in `H^{k,δ}`),
  `memoir_theorem_5_7_one` (a factor `c + r` with an asymptotic constant `c`, case (1)) and
  `memoir_theorem_5_7_two` (case (2)).  The memoir works on `ℝ⁺ × S¹` with the weight `e^{δs}`;
  the neck blocks of `GWMemoir.SectionSpaces` are cut off and placed on `ℝ × S¹` with the weight
  `e^{δ|s|}`, so the statements are made there.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory Finset
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.SobAlg

variable {δ σ : ℝ}

/-! ## 1. Test functions in `H^{k,δ}` -/

lemma isTest_sub {φ ψ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) :
    IsTest (fun x => φ x - ψ x) := by
  have := hφ.add (hψ.const_mul (-1))
  convert this using 1
  funext x; simp only [Pi.add_apply]; ring

lemma isTest_mul {φ ψ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) :
    IsTest (fun x => φ x * ψ x) := hψ.mul_smPer hφ.smPer

lemma val_toH_ae {k : ℕ} (hδ : 0 ≤ δ) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    (H.val (toH k hδ hφ) : ℝ × ℝ → ℝ) =ᵐ[cyl] φ := (hφ.memLp 2).coeFn_toLp

lemma toH_eq_add {k : ℕ} (hδ : 0 ≤ δ) {f g h : ℝ × ℝ → ℝ} (hf : IsTest f) (hg : IsTest g)
    (hh : IsTest h) (e : ∀ x, f x = g x + h x) :
    toH k hδ hf = toH k hδ hg + toH k hδ hh := by
  apply valCLM_injective
  rw [map_add]
  refine Lp.ext ?_
  filter_upwards [val_toH_ae (k := k) hδ hf, val_toH_ae (k := k) hδ hg, val_toH_ae (k := k) hδ hh,
    Lp.coeFn_add (valCLM k hδ (toH k hδ hg)) (valCLM k hδ (toH k hδ hh))] with x h1 h2 h3 h4
  rw [h4, Pi.add_apply]
  change H.val (toH k hδ hf) x = H.val (toH k hδ hg) x + H.val (toH k hδ hh) x
  rw [h1, h2, h3, e x]

lemma toH_sub_eq {k : ℕ} (hδ : 0 ≤ δ) {φ ψ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) :
    toH k hδ (isTest_sub hφ hψ) = toH k hδ hφ - toH k hδ hψ :=
  eq_sub_of_add_eq (toH_eq_add hδ hφ (isTest_sub hφ hψ) hψ fun x => by ring).symm

lemma Dv_sub {F G : ℝ × ℝ → ℝ} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (v : ℝ × ℝ) : Dv v (fun x => F x - G x) = fun x => Dv v F x - Dv v G x := by
  funext x
  change fderiv ℝ (F - G) x v = _
  rw [((hF x).hasFDerivAt.sub (hG x).hasFDerivAt).fderiv]
  rfl

lemma iterate_Dv_sub {F G : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (v : ℝ × ℝ) : ∀ n, (Dv v)^[n] (fun x => F x - G x) =
      fun x => (Dv v)^[n] F x - (Dv v)^[n] G x
  | 0 => rfl
  | n + 1 => by
    rw [iterate_succ_Dv, iterate_Dv_sub hF hG v n,
      Dv_sub ((contDiff_iterate_Dv hF v n).differentiable (by simp))
        ((contDiff_iterate_Dv hG v n).differentiable (by simp))]
    simp only [iterate_succ_Dv]

lemma pD_sub {F G : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (a b : ℕ) :
    pD a b (fun x => F x - G x) = fun x => pD a b F x - pD a b G x := by
  change (Dv (1, 0))^[a] ((Dv (0, 1))^[b] (fun x => F x - G x)) = _
  rw [iterate_Dv_sub hF hG, iterate_Dv_sub (contDiff_iterate_Dv hF _ b)
    (contDiff_iterate_Dv hG _ b)]
  rfl

lemma Cprod_nonneg (k : ℕ) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) : 0 ≤ Cprod k δ σ :=
  mul_nonneg (KL_nonneg k) (mul_nonneg (add_nonneg (Csup_nonneg hδ) (Csup_nonneg hσ))
    (Nat.cast_nonneg _))

/-- The product estimate for test functions, in norms. -/
theorem norm_toH_mul_le {m k : ℕ} (hm : 3 ≤ m) (hkm : k ≤ m) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ)
    {φ ψ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) :
    ‖toH k (add_nonneg hδ hσ) (isTest_mul hφ hψ)‖ ≤
      Real.sqrt (Cprod k δ σ) * ‖toH m hδ hφ‖ * ‖toH k hσ hψ‖ := by
  have h := Nsq_mul_le_prod hm hkm hδ hσ hφ hψ
  rw [← norm_sq_toH k (add_nonneg hδ hσ) (isTest_mul hφ hψ), ← norm_sq_toH m hδ hφ,
    ← norm_sq_toH k hσ hψ] at h
  have e : Cprod k δ σ * ‖toH m hδ hφ‖ ^ 2 * ‖toH k hσ hψ‖ ^ 2 =
      (Real.sqrt (Cprod k δ σ) * ‖toH m hδ hφ‖ * ‖toH k hσ hψ‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Cprod_nonneg k hδ hσ)]
  rw [e] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

/-! ## 2. Uniform limits and the Sobolev embedding -/

/-- A sequence of test functions converging to `u`. -/
lemma exists_test_seq {k : ℕ} (hδ : 0 ≤ δ) (u : H k hδ) :
    ∃ φ : ℕ → ℝ × ℝ → ℝ, ∃ hφ : ∀ n, IsTest (φ n),
      Tendsto (fun n => toH k hδ (hφ n)) atTop (𝓝 u) := by
  have hu : u ∈ closure {w : H k hδ | ∃ φ, ∃ hφ : IsTest φ, w = toH k hδ hφ} := by
    rw [(dense_test k hδ).closure_eq]; exact mem_univ u
  obtain ⟨x, hxS, hx⟩ := mem_closure_iff_seq_limit.1 hu
  choose φ hφ hxφ using hxS
  exact ⟨φ, hφ, by simpa [← hxφ] using hx⟩

lemma dvCLM_toH_ae {k : ℕ} (hδ : 0 ≤ δ) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (p : idx k) :
    (dvCLM k hδ p (toH k hδ hφ) : ℝ × ℝ → ℝ) =ᵐ[cyl] pD p.1.1 p.1.2 φ := by
  have hg : HasWeakDeriv p.1.1 p.1.2 ((H.toSub (toH k hδ hφ) : Hsub k hδ) : Lp ℝ 2 cyl)
      (pD p.1.1 p.1.2 φ) :=
    (hφ.smPer.hasWeakDeriv _ _).congr_ae (hφ.memLp 2).coeFn_toLp.symm (ae_eq_refl _)
  exact (coeFn_dvCLM p _).trans (dv_unique _ p hg ((hφ.pD _ _).memLp 2))

/-- **Uniform limits of derivatives**: if test functions `φₙ → u` in `H^{k,δ}` and
`a + b ≤ k - 2`, then `∂^{(a,b)} φₙ` converges uniformly to a continuous representative `g` of the
weak derivative `∂^{(a,b)} u`, and `(e^{δ|s|} g)² ≤ C ‖u‖²`. -/
theorem exists_unif_limit {k a b : ℕ} (hab : a + b + 2 ≤ k) (hδ : 0 ≤ δ)
    {φ : ℕ → ℝ × ℝ → ℝ} (hφ : ∀ n, IsTest (φ n)) {u : H k hδ}
    (h : Tendsto (fun n => toH k hδ (hφ n)) atTop (𝓝 u)) :
    ∃ g : ℝ × ℝ → ℝ, Continuous g ∧ TendstoUniformly (fun n => pD a b (φ n)) g atTop ∧
      dv (H.toSub u) ⟨(a, b), mem_idx.2 (by omega)⟩ =ᵐ[cyl] g ∧
      ∀ x, (wt δ x * g x) ^ 2 ≤ Csup δ * (idx 2).card * ‖u‖ ^ 2 := by
  set K := Csup δ * (idx 2).card with hK
  have hK0 : 0 ≤ K := mul_nonneg (Csup_nonneg hδ) (Nat.cast_nonneg _)
  have hdiff : ∀ n l x, |pD a b (φ n) x - pD a b (φ l) x| ≤
      Real.sqrt K * ‖toH k hδ (hφ n) - toH k hδ (hφ l)‖ := by
    intro n l x
    have hT := isTest_sub (hφ n) (hφ l)
    have h1 := wt_pD_sq_le hT hδ hab x
    rw [← norm_sq_toH k hδ hT, toH_sub_eq hδ (hφ n) (hφ l), pD_sub (hφ n).smooth (hφ l).smooth] at h1
    have h2 : |pD a b (φ n) x - pD a b (φ l) x| ≤ |wt δ x * (pD a b (φ n) x - pD a b (φ l) x)| := by
      rw [abs_mul, abs_of_pos (wt_pos _ _)]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_wt hδ x)
    refine h2.trans ?_
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_sq (norm_nonneg
      (toH k hδ (hφ n) - toH k hδ (hφ l))), ← Real.sqrt_mul hK0]
    exact Real.sqrt_le_sqrt h1
  have hU : UniformCauchySeqOn (fun n => pD a b (φ n)) atTop univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 h.cauchySeq (ε / (Real.sqrt K + 1))
      (by positivity)
    refine ⟨N, fun n hn l hl x _ => ?_⟩
    rw [Real.dist_eq]
    have h3 := hN n hn l hl
    rw [dist_eq_norm] at h3
    have hs := Real.sqrt_nonneg K
    calc |pD a b (φ n) x - pD a b (φ l) x|
        ≤ Real.sqrt K * ‖toH k hδ (hφ n) - toH k hδ (hφ l)‖ := hdiff n l x
      _ ≤ Real.sqrt K * (ε / (Real.sqrt K + 1)) := by gcongr
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hU.cauchySeq (mem_univ x))
  have hunif : TendstoUniformly (fun n => pD a b (φ n)) g atTop := by
    rw [← tendstoUniformlyOn_univ]
    exact hU.tendstoUniformlyOn_of_tendsto fun x _ => hg x
  have hcont : Continuous g :=
    hunif.continuous (Frequently.of_forall fun n => ((hφ n).pD a b).smooth.continuous)
  set p : idx k := ⟨(a, b), mem_idx.2 (by omega)⟩
  refine ⟨g, hcont, hunif, ?_, fun x => ?_⟩
  · have hL := ae_eq_of_tendsto_Lp (((dvCLM k hδ p).continuous.tendsto u).comp h)
      (F := fun n => pD a b (φ n)) (fun n => dvCLM_toH_ae hδ (hφ n) p) (ae_of_all _ hg)
    exact (coeFn_dvCLM p u).symm.trans hL
  · have h1 : Tendsto (fun n => (wt δ x * pD a b (φ n) x) ^ 2) atTop (𝓝 ((wt δ x * g x) ^ 2)) :=
      ((hg x).const_mul _).pow 2
    have h2 : Tendsto (fun n => K * ‖toH k hδ (hφ n)‖ ^ 2) atTop (𝓝 (K * ‖u‖ ^ 2)) :=
      (h.norm.pow 2).const_mul K
    refine le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n => ?_)
    show (wt δ x * pD a b (φ n) x) ^ 2 ≤ K * ‖toH k hδ (hφ n)‖ ^ 2
    rw [norm_sq_toH]
    exact wt_pD_sq_le (hφ n) hδ hab x

lemma Ds_pD (φ : ℝ × ℝ → ℝ) (a b : ℕ) : Ds (pD a b φ) = pD (a + 1) b φ := by
  simp only [pD]; rw [Function.iterate_succ_apply']

lemma Dt_pD {φ : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ φ) (a b : ℕ) :
    Dt (pD a b φ) = pD a (b + 1) φ := by
  have := pD_pD h a b 0 1
  rw [zero_add, add_comm 1 b] at this
  rw [← this]; rfl

lemma fderiv_apply_sum {g : ℝ × ℝ → ℝ} (y w : ℝ × ℝ) :
    fderiv ℝ g y w = w.1 * Ds g y + w.2 * Dt g y := by
  have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rfl

lemma hasFDerivAt_test {φ : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ φ) (y : ℝ × ℝ) :
    HasFDerivAt φ (Ds φ y • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Dt φ y • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
  have hd := (h.differentiable (by simp) y).hasFDerivAt
  have e : Ds φ y • ContinuousLinearMap.fst ℝ ℝ ℝ + Dt φ y • ContinuousLinearMap.snd ℝ ℝ ℝ =
      fderiv ℝ φ y :=
    ContinuousLinearMap.ext fun v => by rw [fderiv_apply_sum]; simp; ring
  rw [e]; exact hd

/-- **Sobolev embedding `H^{k,δ}(ℝ × S¹) ⊂ C^{k-2}`, with a bound.**  Every `u ∈ H^{k,δ}` has
continuous representatives `g a b` of its weak derivatives `∂_s^a ∂_t^b u`, `a + b ≤ k - 2`, with
`(e^{δ|s|} g a b)² ≤ C_δ ‖u‖²_{k,δ}`; for `a + b ≤ k - 3`, `g a b` is differentiable with partial
derivatives `g (a+1) b` and `g a (b+1)`. -/
theorem sobolev_embedding {k : ℕ} (hδ : 0 ≤ δ) (u : H k hδ) :
    ∃ g : ℕ → ℕ → ℝ × ℝ → ℝ,
      (∀ a b (h : a + b + 2 ≤ k), Continuous (g a b) ∧
        dv (H.toSub u) ⟨(a, b), mem_idx.2 (by omega)⟩ =ᵐ[cyl] g a b ∧
        ∀ x, (wt δ x * g a b x) ^ 2 ≤ Csup δ * (idx 2).card * ‖u‖ ^ 2) ∧
      ∀ a b, a + b + 3 ≤ k → ∀ x, HasFDerivAt (g a b)
        (g (a + 1) b x • ContinuousLinearMap.fst ℝ ℝ ℝ +
          g a (b + 1) x • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  obtain ⟨φ, hφ, hlim⟩ := exists_test_seq hδ u
  choose! g hgc hgu hgd hgb using fun a b (h : a + b + 2 ≤ k) => exists_unif_limit h hδ hφ hlim
  refine ⟨g, fun a b h => ⟨hgc a b h, hgd a b h, hgb a b h⟩, fun a b h x => ?_⟩
  have hs := hgu (a + 1) b (by omega)
  have ht := hgu a (b + 1) (by omega)
  refine hasFDerivAt_of_tendstoUniformly (f := fun n => pD a b (φ n))
    (g' := fun y => g (a + 1) b y • ContinuousLinearMap.fst ℝ ℝ ℝ +
      g a (b + 1) y • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (f' := fun n y => Ds (pD a b (φ n)) y • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Dt (pD a b (φ n)) y • ContinuousLinearMap.snd ℝ ℝ ℝ) ?_
    (fun n y => hasFDerivAt_test ((hφ n).pD a b).smooth y)
    (fun y => (hgu a b (by omega)).tendsto_at y) x
  simp only [Ds_pD, Dt_pD (hφ _).smooth]
  rw [Metric.tendstoUniformly_iff] at hs ht ⊢
  intro ε hε
  filter_upwards [hs (ε / 2) (by positivity), ht (ε / 2) (by positivity)] with n h1 h2 y
  have e : (g (a + 1) b y • ContinuousLinearMap.fst ℝ ℝ ℝ +
      g a (b + 1) y • ContinuousLinearMap.snd ℝ ℝ ℝ) -
      (pD (a + 1) b (φ n) y • ContinuousLinearMap.fst ℝ ℝ ℝ +
        pD a (b + 1) (φ n) y • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      (g (a + 1) b y - pD (a + 1) b (φ n) y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (g a (b + 1) y - pD a (b + 1) (φ n) y) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    rw [sub_smul, sub_smul]; abel
  rw [dist_eq_norm, e]
  have h1' := h1 y
  have h2' := h2 y
  rw [Real.dist_eq] at h1' h2'
  calc ‖(g (a + 1) b y - pD (a + 1) b (φ n) y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (g a (b + 1) y - pD a (b + 1) (φ n) y) • ContinuousLinearMap.snd ℝ ℝ ℝ‖
      ≤ ‖(g (a + 1) b y - pD (a + 1) b (φ n) y) • ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
        ‖(g a (b + 1) y - pD a (b + 1) (φ n) y) • ContinuousLinearMap.snd ℝ ℝ ℝ‖ :=
        norm_add_le _ _
    _ ≤ |g (a + 1) b y - pD (a + 1) b (φ n) y| * 1 + |g a (b + 1) y - pD a (b + 1) (φ n) y| * 1 := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        gcongr
        · exact ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
        · exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
    _ < ε := by linarith

/-- The `C⁰` case: `u ∈ H^{2,δ}` has a continuous representative `g` with
`(e^{δ|s|} g)² ≤ C_δ ‖u‖²_{2,δ}` (the weighted form of `exists_continuous_rep`). -/
theorem exists_continuous_rep_wt {k : ℕ} (hk : 2 ≤ k) (hδ : 0 ≤ δ) (u : H k hδ) :
    ∃ g : ℝ × ℝ → ℝ, Continuous g ∧ (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] g ∧
      ∀ x, (wt δ x * g x) ^ 2 ≤ Csup δ * (idx 2).card * ‖u‖ ^ 2 := by
  obtain ⟨φ, hφ, hlim⟩ := exists_test_seq hδ u
  obtain ⟨g, hg, -, hd, hb⟩ := exists_unif_limit (a := 0) (b := 0) (by omega) hδ hφ hlim
  exact ⟨g, hg, (dv_idx0 (H.toSub u)).symm.trans hd, hb⟩

/-! ## 3. Products -/

lemma cauchySeq_of_dist_le {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {P : ℕ → X} {a : ℕ → Y} {b : ℕ → Z} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ n l, dist (P n) (P l) ≤ K * dist (a n) (a l) + K * dist (b n) (b l))
    (ha : CauchySeq a) (hb : CauchySeq b) : CauchySeq P := by
  rw [Metric.cauchySeq_iff] at ha hb ⊢
  intro ε hε
  obtain ⟨N1, h1⟩ := ha (ε / (2 * K + 2)) (by positivity)
  obtain ⟨N2, h2⟩ := hb (ε / (2 * K + 2)) (by positivity)
  refine ⟨max N1 N2, fun n hn l hl => ?_⟩
  have e1 := h1 n (le_of_max_le_left hn) l (le_of_max_le_left hl)
  have e2 := h2 n (le_of_max_le_right hn) l (le_of_max_le_right hl)
  calc dist (P n) (P l) ≤ K * dist (a n) (a l) + K * dist (b n) (b l) := h n l
    _ ≤ K * (ε / (2 * K + 2)) + K * (ε / (2 * K + 2)) := by gcongr
    _ < ε := by
        have e : K * (ε / (2 * K + 2)) + K * (ε / (2 * K + 2)) = ε * (2 * K) / (2 * K + 2) := by
          ring
        rw [e, div_lt_iff₀ (by positivity)]; nlinarith

lemma exists_norm_bound {X : Type*} [NormedAddCommGroup X] {a : ℕ → X} {x : X}
    (h : Tendsto a atTop (𝓝 x)) : ∃ A, 0 ≤ A ∧ ∀ n, ‖a n‖ ≤ A := by
  obtain ⟨A, hA⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ h)
  exact ⟨max A 0, le_max_right _ _, fun n => (hA _ (mem_range_self n)).trans (le_max_left _ _)⟩

/-- **The product `H^{m,δ} · H^{k,σ} ⊂ H^{k,δ+σ}`** (Theorem 5.7, p. 164): for `m ≥ 3`,
`2 ≤ k ≤ m` and `δ, σ ≥ 0`, the pointwise product of `u ∈ H^{m,δ}` and `v ∈ H^{k,σ}` lies in
`H^{k,δ+σ}`, with `‖u v‖_{k,δ+σ} ≤ C ‖u‖_{m,δ} ‖v‖_{k,σ}`. -/
theorem exists_mul {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) (hδ : 0 ≤ δ)
    (hσ : 0 ≤ σ) (u : H m hδ) (v : H k hσ) : ∃ w : H k (add_nonneg hδ hσ),
      (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] (fun x => H.val u x * H.val v x) ∧
      ‖w‖ ≤ Real.sqrt (Cprod k δ σ) * ‖u‖ * ‖v‖ := by
  obtain ⟨φ, hφ, hu⟩ := exists_test_seq hδ u
  obtain ⟨ψ, hψ, hv⟩ := exists_test_seq hσ v
  set C := Real.sqrt (Cprod k δ σ)
  have hC := Real.sqrt_nonneg (Cprod k δ σ)
  set P : ℕ → H k (add_nonneg hδ hσ) := fun n => toH k _ (isTest_mul (hφ n) (hψ n)) with hPdef
  obtain ⟨A, hA0, hA⟩ := exists_norm_bound hu
  obtain ⟨B, hB0, hB⟩ := exists_norm_bound hv
  have hdist : ∀ n l, dist (P n) (P l) ≤ (C * (A + B)) * dist (toH m hδ (hφ n)) (toH m hδ (hφ l)) +
      (C * (A + B)) * dist (toH k hσ (hψ n)) (toH k hσ (hψ l)) := by
    intro n l
    have hT1 := isTest_mul (isTest_sub (hφ n) (hφ l)) (hψ n)
    have hT2 := isTest_mul (hφ l) (isTest_sub (hψ n) (hψ l))
    have e : P n - P l = toH k (add_nonneg hδ hσ) hT1 + toH k (add_nonneg hδ hσ) hT2 := by
      rw [hPdef, ← toH_sub_eq]
      exact toH_eq_add _ _ hT1 hT2 fun x => by ring
    rw [dist_eq_norm, e, dist_eq_norm, dist_eq_norm]
    have b1 := norm_toH_mul_le hm hkm hδ hσ (isTest_sub (hφ n) (hφ l)) (hψ n)
    have b2 := norm_toH_mul_le hm hkm hδ hσ (hφ l) (isTest_sub (hψ n) (hψ l))
    rw [toH_sub_eq hδ (hφ n) (hφ l)] at b1
    rw [toH_sub_eq hσ (hψ n) (hψ l)] at b2
    have hAn := hA l
    have hBn := hB n
    have hd1 := norm_nonneg (toH m hδ (hφ n) - toH m hδ (hφ l))
    have hd2 := norm_nonneg (toH k hσ (hψ n) - toH k hσ (hψ l))
    calc ‖toH k (add_nonneg hδ hσ) hT1 + toH k (add_nonneg hδ hσ) hT2‖
        ≤ ‖toH k (add_nonneg hδ hσ) hT1‖ + ‖toH k (add_nonneg hδ hσ) hT2‖ := norm_add_le _ _
      _ ≤ C * ‖toH m hδ (hφ n) - toH m hδ (hφ l)‖ * ‖toH k hσ (hψ n)‖ +
          C * ‖toH m hδ (hφ l)‖ * ‖toH k hσ (hψ n) - toH k hσ (hψ l)‖ := add_le_add b1 b2
      _ ≤ C * (A + B) * ‖toH m hδ (hφ n) - toH m hδ (hφ l)‖ +
          C * (A + B) * ‖toH k hσ (hψ n) - toH k hσ (hψ l)‖ := by
          have i1 : ‖toH k hσ (hψ n)‖ ≤ A + B := by linarith
          have i2 : ‖toH m hδ (hφ l)‖ ≤ A + B := by linarith
          nlinarith [mul_nonneg hC hd1, mul_nonneg hC hd2,
            mul_le_mul_of_nonneg_left i1 (mul_nonneg hC hd1),
            mul_le_mul_of_nonneg_left i2 (mul_nonneg hC hd2)]
  have hP : CauchySeq P := cauchySeq_of_dist_le (mul_nonneg hC (add_nonneg hA0 hB0)) hdist
    hu.cauchySeq hv.cauchySeq
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hP
  refine ⟨w, ?_, ?_⟩
  · obtain ⟨gu, -, hgu, hdu, -⟩ := exists_unif_limit (a := 0) (b := 0) (by omega) hδ hφ hu
    obtain ⟨gv, -, hgv, hdv, -⟩ := exists_unif_limit (a := 0) (b := 0) (by omega) hσ hψ hv
    have hL := ae_eq_of_tendsto_Lp (((valCLM k (add_nonneg hδ hσ)).continuous.tendsto w).comp hw)
      (F := fun n x => φ n x * ψ n x)
      (fun n => val_toH_ae (k := k) (add_nonneg hδ hσ) (isTest_mul (hφ n) (hψ n)))
      (ae_of_all _ fun x => (hgu.tendsto_at x).mul (hgv.tendsto_at x))
    have hu' : (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] gu := (dv_idx0 (H.toSub u)).symm.trans hdu
    have hv' : (H.val v : ℝ × ℝ → ℝ) =ᵐ[cyl] gv := (dv_idx0 (H.toSub v)).symm.trans hdv
    filter_upwards [hL, hu', hv'] with x h1 h2 h3
    rw [show H.val w x = (valCLM k (add_nonneg hδ hσ) w : ℝ × ℝ → ℝ) x from rfl, h1, h2, h3]
  · refine le_of_tendsto_of_tendsto hw.norm ((hu.norm.const_mul C).mul hv.norm)
      (Eventually.of_forall fun n => ?_)
    exact norm_toH_mul_le hm hkm hδ hσ (hφ n) (hψ n)

/-- The product `H^{m,δ} × H^{k,σ} → H^{k,δ+σ}` (`m ≥ 3`, `2 ≤ k ≤ m`). -/
def mulH {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ)
    (u : H m hδ) (v : H k hσ) : H k (add_nonneg hδ hσ) :=
  (exists_mul hm hk hkm hδ hσ u v).choose

section MulH

variable {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ)

lemma val_mulH (u : H m hδ) (v : H k hσ) :
    (H.val (mulH hm hk hkm hδ hσ u v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => H.val u x * H.val v x :=
  (exists_mul hm hk hkm hδ hσ u v).choose_spec.1

lemma norm_mulH_le (u : H m hδ) (v : H k hσ) :
    ‖mulH hm hk hkm hδ hσ u v‖ ≤ Real.sqrt (Cprod k δ σ) * ‖u‖ * ‖v‖ :=
  (exists_mul hm hk hkm hδ hσ u v).choose_spec.2

lemma eq_mulH {u : H m hδ} {v : H k hσ} {w : H k (add_nonneg hδ hσ)}
    (hw : (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => H.val u x * H.val v x) :
    w = mulH hm hk hkm hδ hσ u v :=
  valCLM_injective (Lp.ext (hw.trans (val_mulH hm hk hkm hδ hσ u v).symm))

lemma mulH_add_left (u u' : H m hδ) (v : H k hσ) :
    mulH hm hk hkm hδ hσ (u + u') v = mulH hm hk hkm hδ hσ u v + mulH hm hk hkm hδ hσ u' v := by
  refine (eq_mulH hm hk hkm hδ hσ ?_).symm
  filter_upwards [val_add_ae (mulH hm hk hkm hδ hσ u v) (mulH hm hk hkm hδ hσ u' v),
    val_mulH hm hk hkm hδ hσ u v, val_mulH hm hk hkm hδ hσ u' v, val_add_ae u u'] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]; ring

lemma mulH_add_right (u : H m hδ) (v v' : H k hσ) :
    mulH hm hk hkm hδ hσ u (v + v') = mulH hm hk hkm hδ hσ u v + mulH hm hk hkm hδ hσ u v' := by
  refine (eq_mulH hm hk hkm hδ hσ ?_).symm
  filter_upwards [val_add_ae (mulH hm hk hkm hδ hσ u v) (mulH hm hk hkm hδ hσ u v'),
    val_mulH hm hk hkm hδ hσ u v, val_mulH hm hk hkm hδ hσ u v', val_add_ae v v'] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]; ring

lemma mulH_smul_left (c : ℝ) (u : H m hδ) (v : H k hσ) :
    mulH hm hk hkm hδ hσ (c • u) v = c • mulH hm hk hkm hδ hσ u v := by
  refine (eq_mulH hm hk hkm hδ hσ ?_).symm
  filter_upwards [val_smul_ae c (mulH hm hk hkm hδ hσ u v), val_mulH hm hk hkm hδ hσ u v,
    val_smul_ae c u] with x h1 h2 h3
  rw [h1, h2, h3, smul_eq_mul, smul_eq_mul]; ring

lemma mulH_smul_right (c : ℝ) (u : H m hδ) (v : H k hσ) :
    mulH hm hk hkm hδ hσ u (c • v) = c • mulH hm hk hkm hδ hσ u v := by
  refine (eq_mulH hm hk hkm hδ hσ ?_).symm
  filter_upwards [val_smul_ae c (mulH hm hk hkm hδ hσ u v), val_mulH hm hk hkm hδ hσ u v,
    val_smul_ae c v] with x h1 h2 h3
  rw [h1, h2, h3, smul_eq_mul, smul_eq_mul]; ring

/-- **The product as a continuous bilinear map** `H^{m,δ} × H^{k,σ} → H^{k,δ+σ}`. -/
def mulL : H m hδ →L[ℝ] H k hσ →L[ℝ] H k (add_nonneg hδ hσ) :=
  (LinearMap.mk₂ ℝ (mulH hm hk hkm hδ hσ) (mulH_add_left hm hk hkm hδ hσ)
    (mulH_smul_left hm hk hkm hδ hσ) (mulH_add_right hm hk hkm hδ hσ)
    (mulH_smul_right hm hk hkm hδ hσ)).mkContinuous₂ (Real.sqrt (Cprod k δ σ))
    (norm_mulH_le hm hk hkm hδ hσ)

lemma mulL_apply (u : H m hδ) (v : H k hσ) :
    mulL hm hk hkm hδ hσ u v = mulH hm hk hkm hδ hσ u v := rfl

end MulH

/-- **The Banach algebra property** of `H^{k,δ}(ℝ × S¹)`, `k ≥ 3`, `δ ≥ 0`: the product of
`u, v ∈ H^{k,δ}`. -/
def mulSelf {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ) (u v : H k hδ) : H k hδ :=
  inclH hδ (add_nonneg hδ hδ) le_rfl (le_add_of_nonneg_right hδ)
    (mulH hk (by omega) le_rfl hδ hδ u v)

lemma val_mulSelf {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ) (u v : H k hδ) :
    (H.val (mulSelf hk hδ u v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => H.val u x * H.val v x :=
  val_mulH hk (by omega) le_rfl hδ hδ u v

/-- `‖u v‖_{k,δ} ≤ C ‖u‖_{k,δ} ‖v‖_{k,δ}`. -/
theorem norm_mulSelf_le {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ) (u v : H k hδ) :
    ‖mulSelf hk hδ u v‖ ≤ Real.sqrt (Cprod k δ δ) * ‖u‖ * ‖v‖ :=
  (norm_inclL_le hδ (add_nonneg hδ hδ) le_rfl (le_add_of_nonneg_right hδ) _).trans
    (norm_mulH_le hk (by omega) le_rfl hδ hδ u v)

/-! ## 4. Theorem 5.7 in the memoir's form -/

/-- **Theorem 5.7** (main estimate): for `m ≥ 3`, `2 ≤ k ≤ m` and `δ, σ ≥ 0`, there is `C` with
`‖f g‖_{k,δ} ≤ C ‖f‖_{m,δ} ‖g‖_{k,σ}` for `f ∈ H^{m,δ}`, `g ∈ H^{k,σ}`.  The memoir assumes
`σ ≤ δ`; the estimate holds for every `σ ≥ 0`, with the product even in `H^{k,δ+σ}`. -/
theorem memoir_theorem_5_7 {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) (hδ : 0 ≤ δ)
    (hσ : 0 ≤ σ) : ∃ C, ∀ (f : H m hδ) (g : H k hσ), ∃ w : H k hδ,
      (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] (fun x => H.val f x * H.val g x) ∧ ‖w‖ ≤ C * ‖f‖ * ‖g‖ :=
  ⟨Real.sqrt (Cprod k δ σ), fun f g =>
    ⟨inclH hδ (add_nonneg hδ hσ) le_rfl (le_add_of_nonneg_right hσ) (mulH hm hk hkm hδ hσ f g),
      val_mulH hm hk hkm hδ hσ f g,
      (norm_inclL_le hδ (add_nonneg hδ hσ) le_rfl (le_add_of_nonneg_right hσ) _).trans
        (norm_mulH_le hm hk hkm hδ hσ f g)⟩⟩

/-- A factor with an asymptotic constant: `f = c + r`, `r ∈ H^{m,ρ}`, times `g ∈ H^{k,δ}`, lies in
`H^{k,δ}` with `‖f g‖_{k,δ} ≤ C (|c| + ‖r‖_{m,ρ}) ‖g‖_{k,δ}`. -/
theorem exists_mul_const {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) : ∃ C, ∀ (c : ℝ) (r : H m hρ) (g : H k hδ), ∃ w : H k hδ,
      (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] (fun x => (c + H.val r x) * H.val g x) ∧
      ‖w‖ ≤ C * (|c| + ‖r‖) * ‖g‖ := by
  refine ⟨max 1 (Real.sqrt (Cprod k ρ δ)), fun c r g => ?_⟩
  have hle : δ ≤ ρ + δ := le_add_of_nonneg_left hρ
  set w := c • g + inclH hδ (add_nonneg hρ hδ) le_rfl hle (mulH hm hk hkm hρ hδ r g)
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [val_add_ae (c • g) (inclH hδ (add_nonneg hρ hδ) le_rfl hle
      (mulH hm hk hkm hρ hδ r g)), val_smul_ae c g, val_mulH hm hk hkm hρ hδ r g] with x h1 h2 h3
    rw [h1, h2]
    change c • H.val g x + H.val (mulH hm hk hkm hρ hδ r g) x = _
    rw [h3, smul_eq_mul]; ring
  · have h1 : ‖c • g‖ ≤ |c| * ‖g‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h2 := (norm_inclL_le hδ (add_nonneg hρ hδ) le_rfl hle _).trans
      (norm_mulH_le hm hk hkm hρ hδ r g)
    have hM1 : 1 ≤ max 1 (Real.sqrt (Cprod k ρ δ)) := le_max_left _ _
    have hM2 : Real.sqrt (Cprod k ρ δ) ≤ max 1 (Real.sqrt (Cprod k ρ δ)) := le_max_right _ _
    have hg := norm_nonneg g
    have hr := norm_nonneg r
    have hc := abs_nonneg c
    calc ‖w‖ ≤ ‖c • g‖ + ‖inclH hδ (add_nonneg hρ hδ) le_rfl hle (mulH hm hk hkm hρ hδ r g)‖ :=
          norm_add_le _ _
      _ ≤ |c| * ‖g‖ + Real.sqrt (Cprod k ρ δ) * ‖r‖ * ‖g‖ := add_le_add h1 h2
      _ ≤ max 1 (Real.sqrt (Cprod k ρ δ)) * (|c| + ‖r‖) * ‖g‖ := by
          nlinarith [mul_nonneg hc hg, mul_nonneg hr hg]

/-- **Theorem 5.7 (1)**: `m ≥ 3`, `2 ≤ k ≤ m`, `δ ≥ 0`, `f = c + r ∈ H_c^{m,δ}`, `g ∈ H^{k,δ}`. -/
theorem memoir_theorem_5_7_one {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) (hδ : 0 ≤ δ) :
    ∃ C, ∀ (c : ℝ) (r : H m hδ) (g : H k hδ), ∃ w : H k hδ,
      (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] (fun x => (c + H.val r x) * H.val g x) ∧
      ‖w‖ ≤ C * (|c| + ‖r‖) * ‖g‖ :=
  exists_mul_const hm hk hkm hδ hδ

/-- **Theorem 5.7 (2)**: `k ≥ 3`, `0 ≤ σ`, `f = c + r ∈ H_c^{k,σ}`, `g ∈ H^{k,δ}`.  The memoir
assumes `δ > σ`; the estimate holds for all `δ, σ ≥ 0`. -/
theorem memoir_theorem_5_7_two {k : ℕ} (hk : 3 ≤ k) (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) :
    ∃ C, ∀ (c : ℝ) (r : H k hσ) (g : H k hδ), ∃ w : H k hδ,
      (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] (fun x => (c + H.val r x) * H.val g x) ∧
      ‖w‖ ≤ C * (|c| + ‖r‖) * ‖g‖ :=
  exists_mul_const hk (by omega) le_rfl hσ hδ

end GWMemoir.SobAlg
