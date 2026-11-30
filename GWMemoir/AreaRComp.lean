import GWMemoir.AreaRMeas

/-!
# Changes of variables of the half-cylinder on `H^{k,δ}(ℝ × S¹)`

For a change of variables `Φ` of the half-cylinder `H = {s ≥ s₁}` (`AreaR.Chg`: smooth,
`Φ(s, t + 1) = Φ(s, t) + (0, 1)`, injective on `H` with `|det DΦ| ≥ c > 0`, all derivatives of
order `≥ 1` bounded on `H`, `|(Φ x)₁ - x₁| ≤ M` on `H`) and a smooth `1`-periodic cut-off `a`
supported in `H` with bounded derivatives:

* **`AreaR.Chg.memH_comp`**: if `F` is `1`-periodic in `t`, in `L²` and of class `H^{k,δ}`
  (`δ ≥ 0`), then `a · (F ∘ Φ)` is of class `H^{k,δ}`.
* `AreaR.Chg.memH_comp_fst`: the same for a cut-off `a(s, t) = χ(s)`.

The proof is that of `GWMemoir.ChartChange`, with the half-plane in place of a compact set.  For a
test function `φ`, `a · (φ ∘ Φ)` is smooth and periodic, so its classical derivatives are weak
derivatives (`SmPer.hasWeakDeriv`); the chain and Leibniz rules write them as finite sums of terms
`b · ((∂^β φ) ∘ Φ)` with `b` smooth, supported in `H`, with bounded derivatives (`GoodR`).  On
`L²` each term is the bounded operator `f ↦ b · (f ∘ red ∘ Φ)` of `GWMemoir.AreaRMeas`; the
weight passes through it because `e^{δ|s|} ≤ e^{δ M} e^{δ|(Φ x)₁|}` on `H` (`wq`).  The identity
of weak derivatives is closed in `u`, so it extends from the test functions (`dense_test`) to all
of `H^{k,δ}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.ChartChange (Term ev step terms Good pD_ev L0 dvAt coeFn_dvAt dvAt_toH contDiff_ev
  contDiff_dir tsupport_dir_subset)

noncomputable section

namespace GWMemoir

namespace AreaR

/-! ## 1. Bounded derivatives -/

/-- All derivatives of `b` are bounded on `S`. -/
def BD (S : Set (ℝ × ℝ)) (b : ℝ × ℝ → ℝ) : Prop :=
  ∀ m : ℕ, ∃ C, ∀ x ∈ S, ‖iteratedFDeriv ℝ m b x‖ ≤ C

lemma bd_clm_fderiv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {S : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → G} (hf : ContDiff ℝ ∞ f) (L : ((ℝ × ℝ) →L[ℝ] G) →L[ℝ] ℝ)
    (h : ∀ m : ℕ, ∃ C, ∀ x ∈ S, ‖iteratedFDeriv ℝ (m + 1) f x‖ ≤ C) :
    BD S fun x => L (fderiv ℝ f x) := by
  intro m
  obtain ⟨C, hC⟩ := h m
  refine ⟨‖L‖ * C, fun x hx => ?_⟩
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) le_rfl
  have e : (fun x => L (fderiv ℝ f x)) = L ∘ fderiv ℝ f := rfl
  rw [e, L.iteratedFDeriv_comp_left hd.contDiffAt (mod_cast le_top)]
  refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _)

lemma BD.mul {S : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hbf : BD S f) (hbg : BD S g) : BD S fun x => f x * g x := by
  intro m
  choose Cf hCf using hbf
  choose Cg hCg using hbg
  refine ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * max (Cf i) 0 * max (Cg (m - i)) 0,
    fun x hx => (norm_iteratedFDeriv_mul_le hf hg x (mod_cast le_top)).trans
      (Finset.sum_le_sum fun i _ => ?_)⟩
  have h1 : ‖iteratedFDeriv ℝ i f x‖ ≤ max (Cf i) 0 := (hCf i x hx).trans (le_max_left _ _)
  have h2 : ‖iteratedFDeriv ℝ (m - i) g x‖ ≤ max (Cg (m - i)) 0 :=
    (hCg _ x hx).trans (le_max_left _ _)
  have h0 : (0 : ℝ) ≤ m.choose i := Nat.cast_nonneg _
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 h0) h2 (norm_nonneg _)
    (mul_nonneg h0 (le_max_right _ _))

lemma bd_dir {S : Set (ℝ × ℝ)} {b : ℝ × ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hB : BD S b)
    (w : ℝ × ℝ) : BD S fun x => fderiv ℝ b x w :=
  bd_clm_fderiv hb (ContinuousLinearMap.apply ℝ ℝ w) fun m => hB (m + 1)

/-- A function of `s` alone with bounded derivatives. -/
lemma bd_comp_fst {S : Set (ℝ × ℝ)} {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hb : ∀ m : ℕ, ∃ C, ∀ s, |iteratedDeriv m χ s| ≤ C) : BD S fun x => χ x.1 := by
  intro m
  obtain ⟨C, hC⟩ := hb m
  refine ⟨C, fun x _ => ?_⟩
  have e : (fun x : ℝ × ℝ => χ x.1) = χ ∘ (ContinuousLinearMap.fst ℝ ℝ ℝ) := rfl
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hχ x (mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _i : Fin m, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ =>
      ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
  have h1 : ‖iteratedFDeriv ℝ m χ x.1‖ ≤ C := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]; exact hC _
  calc _ ≤ ‖iteratedFDeriv ℝ m χ x.1‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ ≤ C := by rw [mul_one]; exact h1

namespace Chg

variable {D : Chg}

/-! ## 2. The terms of the chain rule -/

lemma bd_dΦ (D : Chg) (L : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ℝ) :
    BD D.Hs fun x => L (fderiv ℝ D.Φ x) :=
  bd_clm_fderiv D.smooth L fun m => by
    obtain ⟨C, hC⟩ := D.bdd (m + 1) (by omega)
    exact ⟨C, fun x hx => hC x hx⟩

lemma bd_dΦ1 (D : Chg) (w : ℝ × ℝ) : BD D.Hs fun x => (fderiv ℝ D.Φ x w).1 :=
  bd_dΦ D ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) w))

lemma bd_dΦ2 (D : Chg) (w : ℝ × ℝ) : BD D.Hs fun x => (fderiv ℝ D.Φ x w).2 :=
  bd_dΦ D ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) w))

/-- The coefficients are smooth, supported in `H`, with bounded derivatives on `H`; the orders
are `≤ r`. -/
def GoodR (D : Chg) (r : ℕ) (L : List Term) : Prop :=
  ∀ T ∈ L, ContDiff ℝ ∞ T.1 ∧ tsupport T.1 ⊆ D.Hs ∧ BD D.Hs T.1 ∧ T.2.1 + T.2.2 ≤ r

lemma GoodR.step (w : ℝ × ℝ) :
    ∀ {r : ℕ} {L : List Term}, GoodR D r L → GoodR D (r + 1) (step D.Φ w L)
  | _, [], _ => fun T hT => by simp [GWMemoir.ChartChange.step] at hT
  | r, T :: L, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h T (List.mem_cons_self ..)
    have hL := GoodR.step w (fun T' hT' => h T' (List.mem_cons_of_mem _ hT'))
    have hψw : ContDiff ℝ ∞ fun x => fderiv ℝ D.Φ x w :=
      (D.smooth.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have hψ1 : ContDiff ℝ ∞ fun x => (fderiv ℝ D.Φ x w).1 := contDiff_fst.comp hψw
    have hψ2 : ContDiff ℝ ∞ fun x => (fderiv ℝ D.Φ x w).2 := contDiff_snd.comp hψw
    intro T' hT'
    simp only [GWMemoir.ChartChange.step, List.mem_cons] at hT'
    rcases hT' with rfl | rfl | rfl | hT'
    · exact ⟨contDiff_dir h1 w, (tsupport_dir_subset _ w).trans h2, bd_dir h1 h3 w,
        by simp only; omega⟩
    · exact ⟨h1.mul hψ1, (tsupport_mul_subset_left).trans h2, h3.mul h1 hψ1 (bd_dΦ1 D w),
        by simp only; omega⟩
    · exact ⟨h1.mul hψ2, (tsupport_mul_subset_left).trans h2, h3.mul h1 hψ2 (bd_dΦ2 D w),
        by simp only; omega⟩
    · exact hL T' hT'

lemma GoodR.mono {r r' : ℕ} {L : List Term} (h : GoodR D r L) (hr : r ≤ r') : GoodR D r' L :=
  fun T hT => ⟨(h T hT).1, (h T hT).2.1, (h T hT).2.2.1, (h T hT).2.2.2.trans hr⟩

lemma GoodR.good {r : ℕ} {L : List Term} (h : GoodR D r L) : Good D.Hs r L :=
  fun T hT => ⟨(h T hT).1, (h T hT).2.1, (h T hT).2.2.2⟩

lemma goodR_terms {r : ℕ} {L : List Term} (h : GoodR D r L) (i j : ℕ) :
    GoodR D (r + (i + j)) (terms D.Φ L i j) := by
  have ht : ∀ j, GoodR D (r + j) ((step D.Φ (0, 1))^[j] L) := by
    intro j
    induction j with
    | zero => exact h
    | succ j ih => rw [Function.iterate_succ_apply']; exact ih.step _
  have hs : ∀ i, GoodR D (r + j + i) ((step D.Φ (1, 0))^[i] ((step D.Φ (0, 1))^[j] L)) := by
    intro i
    induction i with
    | zero => exact ht j
    | succ i ih => rw [Function.iterate_succ_apply']; exact ih.step _
  exact (hs i).mono (by omega)

/-- The coefficients of good terms are continuous, bounded and supported in `H`. -/
lemma GoodR.cb {k r : ℕ} {L : List Term} (h : GoodR D r L) (hr : r ≤ k) :
    ∀ T ∈ L, D.CB T.1 ∧ T.2.1 + T.2.2 ≤ k := fun T hT => by
  obtain ⟨h1, h2, h3, h4⟩ := h T hT
  obtain ⟨C, hC⟩ := h3 0
  refine ⟨⟨h1.continuous, h2, max C 0, le_max_right _ _, fun x => ?_⟩, h4.trans hr⟩
  by_cases hx : x ∈ D.Hs
  · have := hC x hx
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · rw [eq_zero_off h2 hx, abs_zero]; exact le_max_right _ _

/-! ## 3. The weights -/

variable (D) in
/-- `b(x) e^{δ|x₁|} / e^{δ|(Φ x)₁|}`. -/
def wq (δ : ℝ) (b : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := b x * (wt δ x / wt δ (D.Φ x))

lemma wt_ψ (δ : ℝ) (x : ℝ × ℝ) : wt δ (D.ψ x) = wt δ (D.Φ x) := rfl

/-- On `H`, `e^{δ|s|} ≤ e^{δ M} e^{δ|(Φ x)₁|}`, so the weighted coefficients are bounded. -/
lemma cb_wq {δ : ℝ} (hδ : 0 ≤ δ) {b : ℝ × ℝ → ℝ} (hb : D.CB b) : D.CB (D.wq δ b) := by
  obtain ⟨hbc, hbs, B, hB0, hB⟩ := hb
  have hq : ∀ x, 0 < wt δ x / wt δ (D.Φ x) := fun x => div_pos (wt_pos _ _) (wt_pos _ _)
  refine ⟨hbc.mul ((continuous_wt δ).div ((continuous_wt δ).comp D.continuous_Φ)
    fun x => (wt_pos δ _).ne'), (tsupport_mul_subset_left).trans hbs, B * Real.exp (δ * D.M),
    by positivity, fun x => ?_⟩
  by_cases hx : x ∈ D.Hs
  · rw [wq, abs_mul, abs_of_pos (hq x)]
    refine mul_le_mul (hB x) ?_ (hq x).le hB0
    rw [div_le_iff₀ (wt_pos _ _), wt, wt, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := D.sShift x hx
    have h2 := abs_sub_abs_le_abs_sub x.1 (D.Φ x).1
    rw [abs_sub_comm x.1 (D.Φ x).1] at h2
    have h3 : |x.1| ≤ D.M + |(D.Φ x).1| := by linarith
    have := mul_le_mul_of_nonneg_left h3 hδ
    linarith
  · rw [wq, eq_zero_off hbs hx, zero_mul, abs_zero]; positivity

/-! ## 4. Sums of terms on `H^{k,δ}` -/

variable {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

variable (k hδ) in
/-- `u ↦ e^{δ|s|} ∂_s^i ∂_t^j u` on `H^{k,δ}`, and `0` if `i + j > k`. -/
def wdvAt (i j : ℕ) : H k hδ →L[ℝ] Lp ℝ 2 cyl :=
  if h : i + j ≤ k then wdvCLM k hδ ⟨(i, j), mem_idx.2 h⟩ else 0

lemma coeFn_wdvAt {i j : ℕ} (h : i + j ≤ k) (u : H k hδ) :
    wdvAt k hδ i j u =ᵐ[cyl] fun x => wt δ x * dvAt k hδ i j u x := by
  rw [wdvAt, dif_pos h]
  filter_upwards [coeFn_wdv (H.toSub u) ⟨(i, j), mem_idx.2 h⟩, coeFn_dvAt h u] with x h1 h2
  change wdv (H.toSub u) _ x = _
  rw [h1, h2]

variable (D k hδ) in
/-- The terms `b · ((∂^{(i,j)} u) ∘ red ∘ Φ)` summed, on `H^{k,δ}`. -/
def evR : List Term → H k hδ →L[ℝ] Lp ℝ 2 cyl
  | [] => 0
  | T :: L => (D.compMul T.1).comp (dvAt k hδ T.2.1 T.2.2) + evR L

variable (D k hδ) in
/-- The same terms, weighted by `e^{δ|s|}`. -/
def evW : List Term → H k hδ →L[ℝ] Lp ℝ 2 cyl
  | [] => 0
  | T :: L => (D.compMul (D.wq δ T.1)).comp (wdvAt k hδ T.2.1 T.2.2) + evW L

lemma evR_toH {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    ∀ {L : List Term}, (∀ T ∈ L, D.CB T.1 ∧ T.2.1 + T.2.2 ≤ k) →
      evR D k hδ L (toH k hδ hφ) =ᵐ[cyl] ev D.Φ L φ
  | [], _ => by
    change ((0 : H k hδ →L[ℝ] Lp ℝ 2 cyl) (toH k hδ hφ) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun _ => 0
    rw [_root_.zero_apply]; exact Lp.coeFn_zero ℝ 2 cyl
  | T :: L, h => by
    obtain ⟨h1, h3⟩ := h T (List.mem_cons_self ..)
    have ih := evR_toH hφ (L := L) fun T' hT' => h T' (List.mem_cons_of_mem _ hT')
    simp only [evR, ev]
    filter_upwards [Lp.coeFn_add (D.compMul T.1 (dvAt k hδ T.2.1 T.2.2 (toH k hδ hφ)))
      (evR D k hδ L (toH k hδ hφ)),
      coeFn_compMul h1 (dvAt k hδ T.2.1 T.2.2 (toH k hδ hφ)),
      comp_congr h1.2.1 (dvAt_toH (hδ := hδ) h3 hφ), ih] with x e1 e2 e3 e4
    rw [_root_.add_apply, ContinuousLinearMap.comp_apply, e1, Pi.add_apply, e2, e3, e4,
      D.per_comp_ψ (isPer_test (hφ.pD _ _))]

lemma evW_eq : ∀ {L : List Term}, (∀ T ∈ L, D.CB T.1 ∧ T.2.1 + T.2.2 ≤ k) → ∀ u : H k hδ,
    evW D k hδ L u =ᵐ[cyl] fun x => wt δ x * evR D k hδ L u x
  | [], _, u => by
    simp only [evW, evR]
    filter_upwards [Lp.coeFn_zero ℝ 2 cyl] with x hx
    rw [_root_.zero_apply, hx]; simp
  | T :: L, h, u => by
    obtain ⟨h1, h3⟩ := h T (List.mem_cons_self ..)
    have ih := evW_eq (L := L) (fun T' hT' => h T' (List.mem_cons_of_mem _ hT')) u
    have hw := cb_wq hδ h1
    simp only [evW, evR]
    filter_upwards [Lp.coeFn_add (D.compMul (D.wq δ T.1) (wdvAt k hδ T.2.1 T.2.2 u))
      (evW D k hδ L u), Lp.coeFn_add (D.compMul T.1 (dvAt k hδ T.2.1 T.2.2 u)) (evR D k hδ L u),
      coeFn_compMul hw (wdvAt k hδ T.2.1 T.2.2 u), coeFn_compMul h1 (dvAt k hδ T.2.1 T.2.2 u),
      comp_congr hw.2.1 (coeFn_wdvAt h3 u), ih] with x e1 e2 e3 e4 e5 e6
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply] at e1 e2 ⊢
    rw [e1, e2, Pi.add_apply, Pi.add_apply, e3, e4, e5, e6, wt_ψ]
    have := wt_pos δ (D.Φ x)
    simp only [wq]
    field_simp

/-! ## 5. The weak derivatives -/

variable {a : ℝ × ℝ → ℝ}

lemma goodR_L0 (ha : ContDiff ℝ ∞ a) (haS : tsupport a ⊆ D.Hs) (haB : BD D.Hs a) :
    GoodR D 0 (L0 a) := by
  intro T hT
  simp only [L0, List.mem_singleton] at hT
  subst hT
  exact ⟨ha, haS, haB, le_rfl⟩

lemma smPer_ev_L0 (ha : ContDiff ℝ ∞ a) (hap : IsPer a) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    SmPer (ev D.Φ (L0 a) φ) := by
  refine ⟨contDiff_ev D.smooth hφ.smooth fun T hT => ?_, fun s t => ?_⟩
  · simp only [L0, List.mem_singleton] at hT
    subst hT; exact ha
  · simp only [L0, ev]
    rw [hap s t, D.equiv s t]
    have hp := isPer_test (hφ.pD 0 0) (D.Φ (s, t)).1 (D.Φ (s, t)).2
    have e : D.Φ (s, t) + (0, 1) = ((D.Φ (s, t)).1, (D.Φ (s, t)).2 + 1) := by ext <;> simp
    rw [e, hp]

/-- **The weak derivatives of `a · (u ∘ red ∘ Φ)`**, for every `u ∈ H^{k,δ}` and `i + j ≤ k`. -/
theorem hasWeakDeriv_evR (ha : ContDiff ℝ ∞ a) (haS : tsupport a ⊆ D.Hs) (haB : BD D.Hs a)
    (hap : IsPer a) {i j : ℕ} (hij : i + j ≤ k) (u : H k hδ) :
    HasWeakDeriv i j (evR D k hδ (L0 a) u) (evR D k hδ (terms D.Φ (L0 a) i j) u) := by
  have h0 := goodR_L0 (D := D) ha haS haB
  have hG := goodR_terms h0 i j
  rw [zero_add] at hG
  set S := {u : H k hδ | HasWeakDeriv i j (evR D k hδ (L0 a) u)
    (evR D k hδ (terms D.Φ (L0 a) i j) u)}
  have hS : IsClosed S := by
    have e : S = ⋂ θ : {θ : ℝ × ℝ → ℝ // IsTest θ}, {u : H k hδ |
        pairing (pD i j θ.1) ((θ.2.pD i j).memLp 2) (evR D k hδ (L0 a) u) =
          (-1) ^ (i + j) * pairing θ.1 (θ.2.memLp 2) (evR D k hδ (terms D.Φ (L0 a) i j) u)} := by
      ext u
      simp only [S, mem_ofPred_eq, mem_iInter, pairing_apply, HasWeakDeriv, Subtype.forall]
    rw [e]
    exact isClosed_iInter fun θ => isClosed_eq (by fun_prop) (by fun_prop)
  have hT : {u : H k hδ | ∃ φ, ∃ hφ : IsTest φ, u = toH k hδ hφ} ⊆ S := by
    rintro _ ⟨φ, hφ, rfl⟩
    have hw := (smPer_ev_L0 (D := D) ha hap hφ).hasWeakDeriv i j
    rw [pD_ev D.smooth hφ.smooth h0.good] at hw
    exact hw.congr_ae (evR_toH hφ (h0.cb (Nat.zero_le k))).symm (evR_toH hφ (hG.cb hij)).symm
  have := closure_minimal hT hS
  rw [(dense_test k hδ).closure_eq] at this
  exact this (mem_univ u)

lemma memH_evR (ha : ContDiff ℝ ∞ a) (haS : tsupport a ⊆ D.Hs) (haB : BD D.Hs a)
    (hap : IsPer a) (u : H k hδ) : MemH k δ (evR D k hδ (L0 a) u) := fun i j hij => by
  have hG := goodR_terms (goodR_L0 (D := D) ha haS haB) i j
  rw [zero_add] at hG
  exact ⟨_, hasWeakDeriv_evR ha haS haB hap hij u,
    (Lp.memLp (evW D k hδ (terms D.Φ (L0 a) i j) u)).ae_eq (evW_eq (hG.cb hij) u)⟩

lemma evR_L0 (u : H k hδ) : evR D k hδ (L0 a) u = D.compMul a (H.toSub u : Lp ℝ 2 cyl) := by
  have e : evR D k hδ (L0 a) u = D.compMul a (dvAt k hδ 0 0 u) + 0 := rfl
  rw [e, add_zero, dvAt, dif_pos (Nat.zero_le k)]
  congr 1
  exact (val_eq_dvCLM u).symm

/-! ## 6. The class `H^{k,δ}` is preserved -/

lemma memH_congr' {u v : ℝ × ℝ → ℝ} (h : MemH k δ u) (huv : u =ᵐ[cyl] v) : MemH k δ v :=
  fun a b hab => let ⟨g, hg, hw⟩ := h a b hab; ⟨g, hg.congr_ae huv (ae_eq_refl _), hw⟩

lemma mem_Hsub_toLp' (hδ : 0 ≤ δ) {F : ℝ × ℝ → ℝ} (hF : MemLp F 2 cyl) (h : MemH k δ F) :
    hF.toLp F ∈ Hsub k hδ := memH_congr' h hF.coeFn_toLp.symm

/-- **A change of variables of the half-cylinder preserves `H^{k,δ}`**: for `F` periodic, in
`L²` and of class `H^{k,δ}`, and a smooth periodic cut-off `a` supported in `{s ≥ s₁}` with
bounded derivatives, `a · (F ∘ Φ)` is of class `H^{k,δ}`. -/
theorem memH_comp (ha : ContDiff ℝ ∞ a) (haS : tsupport a ⊆ D.Hs) (haB : BD D.Hs a)
    (hap : IsPer a) (hδ : 0 ≤ δ) {F : ℝ × ℝ → ℝ} (hFL : MemLp F 2 cyl) (hFp : IsPer F)
    (hF : MemH k δ F) : MemH k δ fun x => a x * F (D.Φ x) := by
  set u : H k hδ := Hsub.toH ⟨hFL.toLp F, mem_Hsub_toLp' hδ hFL hF⟩
  have hcb := (goodR_L0 (D := D) ha haS haB).cb (Nat.zero_le k) _ (List.mem_singleton_self _)
  refine memH_congr' (memH_evR ha haS haB hap u) ?_
  rw [evR_L0]
  change (D.compMul a (hFL.toLp F) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
  filter_upwards [coeFn_compMul hcb.1 (hFL.toLp F), comp_congr haS hFL.coeFn_toLp] with x e1 e2
  rw [e1, e2, D.per_comp_ψ hFp]

/-- The same for a cut-off `χ(s)` vanishing for `s < s₁`, with bounded derivatives. -/
theorem memH_comp_fst {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχb : ∀ m : ℕ, ∃ C, ∀ s, |iteratedDeriv m χ s| ≤ C) (hχ0 : ∀ s < D.s₁, χ s = 0)
    (hδ : 0 ≤ δ) {F : ℝ × ℝ → ℝ} (hFL : MemLp F 2 cyl) (hFp : IsPer F) (hF : MemH k δ F) :
    MemH k δ fun x => χ x.1 * F (D.Φ x) := by
  have hS : tsupport (fun x : ℝ × ℝ => χ x.1) ⊆ D.Hs :=
    closure_minimal (fun x hx => by
      by_contra h
      exact hx (hχ0 x.1 (lt_of_not_ge h))) D.isClosed_Hs
  exact memH_comp (hχ.comp contDiff_fst) hS (bd_comp_fst hχ hχb) (fun _ _ => rfl) hδ hFL hFp hF

end Chg

end AreaR

end GWMemoir
