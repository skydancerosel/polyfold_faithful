import GWMemoir.Comp51Base

/-!
# Theorem 5.1, part 2: `u ↦ b · (u ∘ ψ̄)` on `H^{k,δ}(ℝ × S¹)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.1, proof of
Theorem 5.1, (5.11)–(5.20) (p. 140–141): the composition `u ↦ u ∘ φ` is well defined and bounded
on every level, `|u ∘ φ|_m ≤ C |u|_m` (5.20).

For `ψ` with the conditions `c51_Cond` (a lift of an injective map of the cylinder with
`|det Dψ| ≥ c` and `|ψ₁ - s| ≤ M`), and a smooth `1`-periodic coefficient `b` such that all the
coefficients of the chain-rule terms of `∂^α (b · (φ ∘ ψ))` are bounded (`c51_Ok b ψ`; for
`ψ = id + d + r` this is (5.14), all derivatives of `r` bounded), the operator
`u ↦ b · (u ∘ ψ̄)` is bounded on `H^{k,δ}(ℝ × S¹)` for every `k` and `δ ≥ 0`
(`c51_opH`).

**The argument.**  For a test function `φ`, `b · (φ ∘ ψ)` is smooth and `1`-periodic in `t`, so
its classical derivatives are its weak derivatives; by the chain and Leibniz rules
(`GWMemoir.ChartChange.pD_ev`, used with `K = univ`) `∂^α (b · (φ ∘ ψ))` is the sum of the terms
`b' · ((∂^β φ) ∘ ψ)`, `|β| ≤ |α|`, (5.12).  The identity of weak derivatives is closed in the
argument, so it extends from the test functions to all of `H^{k,δ}`.  The weighted derivatives are
`e^{δ|s|} b' · ((∂^β u) ∘ ψ̄) = (b' · ρ) · ((e^{δ|s|} ∂^β u) ∘ ψ̄)` with
`ρ = e^{δ|s|} / e^{δ|ψ₁|} ≤ e^{δ M}` (5.16a), and the change of variables `c51_map_le` (5.15)
bounds them by `‖u‖_{k,δ}`.

* `c51_hasWeakDeriv`, `c51_opH`, `c51_val_opH`, `c51_coeFn_opH`, `c51_inclH_opH`;
* `c51_norm_opH_le`: the explicit bound by the number of terms, a common bound of the
  coefficients, `e^{δ M}` and `κ(c)`;
* `c51_opSc`: the sc-operator on the scale `H^{ℓ+m,δ_m}(ℝ × S¹)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.ChartChange (Term ev step terms Good good_terms pD_ev L0 dvAt coeFn_dvAt dvAt_toH
  contDiff_ev smooth_of_good)

noncomputable section

namespace GWMemoir.Comp51

/-! ## 1. Test functions and `ψ̄` -/

lemma isTest_w {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (y : ℝ × ℝ) : φ (c51_w y) = φ y := by
  obtain ⟨k, hk⟩ := rot0_eq y.2
  have hp : Function.Periodic (fun t => φ (y.1, t)) 1 := fun t => hφ.periodic y.1 t
  have := hp.int_mul k y.2
  simp only [mul_one] at this
  simp only [c51_w, hk]
  exact this

lemma c51_good_univ {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : ContDiff ℝ ∞ ψ) {b : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (i j : ℕ) : Good univ (i + j) (terms ψ (L0 b) i j) := by
  have h0 : Good univ 0 (L0 b) := by
    intro T hT
    simp only [L0, List.mem_singleton] at hT
    subst hT
    exact ⟨hb, subset_univ _, le_rfl⟩
  have := good_terms hψ h0 i j
  rwa [zero_add] at this

/-- The product `b · (φ ∘ ψ)` is smooth and periodic. -/
lemma c51_smPer_ev {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : ContDiff ℝ ∞ ψ) (hper : c51_Per ψ)
    {b : ℝ × ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hbp : ∀ s t, b (s, t + 1) = b (s, t))
    {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) : SmPer (ev ψ (L0 b) φ) where
  smooth := contDiff_ev hψ hφ.smooth (smooth_of_good (c51_good_univ hψ hb 0 0))
  periodic s t := by
    simp only [L0, ev, pD_zero, add_zero]
    rw [hbp, hper s t]
    congr 1
    have := hφ.periodic (ψ (s, t)).1 (ψ (s, t)).2
    simpa [Prod.add_def] using this

/-! ## 2. Sums of terms on `H^{k,δ}` -/

variable (ψ : ℝ × ℝ → ℝ × ℝ)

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

lemma norm_wdvAt_le (i j : ℕ) (u : H k hδ) : ‖wdvAt k hδ i j u‖ ≤ ‖u‖ := by
  unfold wdvAt
  split_ifs with h
  · exact norm_wdv_le u _
  · simp

variable (k hδ) in
/-- The terms `b · ((∂^{(i,j)} u) ∘ ψ̄)` summed, on `H^{k,δ}`. -/
def c51_evL : List Term → H k hδ →L[ℝ] Lp ℝ 2 cyl
  | [] => 0
  | T :: L => (c51_compMul ψ T.1).comp (dvAt k hδ T.2.1 T.2.2) + c51_evL L

variable (k hδ) in
/-- The weighted terms `(b · ρ) · ((e^{δ|s|} ∂^{(i,j)} u) ∘ ψ̄)` summed. -/
def c51_evW : List Term → H k hδ →L[ℝ] Lp ℝ 2 cyl
  | [] => 0
  | T :: L => (c51_compMul ψ (fun x => T.1 x * c51_wtRatio δ ψ x)).comp
      (wdvAt k hδ T.2.1 T.2.2) + c51_evW L

/-- The terms have continuous bounded coefficients of order `≤ k`. -/
def c51_TOk (k : ℕ) (L : List Term) : Prop :=
  ∀ T ∈ L, c51_CB T.1 ∧ T.2.1 + T.2.2 ≤ k

variable {ψ}

lemma c51_evL_toH {c M : ℝ} (hψ : c51_Cond ψ c M) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    ∀ {L : List Term}, c51_TOk k L → c51_evL ψ k hδ L (toH k hδ hφ) =ᵐ[cyl] ev ψ L φ
  | [], _ => by
    change ((0 : H k hδ →L[ℝ] Lp ℝ 2 cyl) (toH k hδ hφ) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun _ => 0
    rw [_root_.zero_apply]; exact Lp.coeFn_zero ℝ 2 cyl
  | T :: L, h => by
    obtain ⟨⟨h1, B, hB⟩, h3⟩ := h T (List.mem_cons_self ..)
    have ih := c51_evL_toH hψ hφ (L := L) fun T' hT' => h T' (List.mem_cons_of_mem _ hT')
    simp only [c51_evL, ev]
    filter_upwards [Lp.coeFn_add (c51_compMul ψ T.1 (dvAt k hδ T.2.1 T.2.2 (toH k hδ hφ)))
      (c51_evL ψ k hδ L (toH k hδ hφ)),
      coeFn_c51_compMul ⟨⟨c, M, hψ⟩, h1, B, hB⟩ (dvAt k hδ T.2.1 T.2.2 (toH k hδ hφ)),
      c51_comp_congr hψ T.1 (dvAt_toH (hδ := hδ) h3 hφ), ih] with x e1 e2 e3 e4
    rw [_root_.add_apply, ContinuousLinearMap.comp_apply, e1, Pi.add_apply, e2, e3, e4]
    simp only [c51_bar, isTest_w (hφ.pD _ _)]

/-- **The weighted terms are the weight times the terms.** -/
lemma c51_evW_eq {c M : ℝ} (hψ : c51_Cond ψ c M) (u : H k hδ) :
    ∀ {L : List Term}, c51_TOk k L →
      c51_evW ψ k hδ L u =ᵐ[cyl] fun x => wt δ x * c51_evL ψ k hδ L u x
  | [], _ => by
    simp only [c51_evW, c51_evL]
    filter_upwards [Lp.coeFn_zero ℝ 2 cyl] with x hx
    rw [_root_.zero_apply, hx]; simp
  | T :: L, h => by
    obtain ⟨⟨h1, B, hB⟩, h3⟩ := h T (List.mem_cons_self ..)
    have ih := c51_evW_eq hψ u (L := L) fun T' hT' => h T' (List.mem_cons_of_mem _ hT')
    have hρ := continuous_c51_wtRatio δ hψ.smooth.continuous
    have hok : c51_MOk ψ (fun x => T.1 x * c51_wtRatio δ ψ x) :=
      ⟨⟨c, M, hψ⟩, h1.mul hρ, B * Real.exp (δ * M), fun x => by
        rw [abs_mul]
        exact mul_le_mul (hB x) (c51_wtRatio_le hδ hψ.disp x) (abs_nonneg _)
          ((abs_nonneg _).trans (hB x))⟩
    simp only [c51_evW, c51_evL]
    filter_upwards [Lp.coeFn_add (c51_compMul ψ (fun x => T.1 x * c51_wtRatio δ ψ x)
        (wdvAt k hδ T.2.1 T.2.2 u)) (c51_evW ψ k hδ L u),
      Lp.coeFn_add (c51_compMul ψ T.1 (dvAt k hδ T.2.1 T.2.2 u)) (c51_evL ψ k hδ L u),
      coeFn_c51_compMul hok (wdvAt k hδ T.2.1 T.2.2 u),
      coeFn_c51_compMul ⟨⟨c, M, hψ⟩, h1, B, hB⟩ (dvAt k hδ T.2.1 T.2.2 u),
      c51_comp_ae hψ (coeFn_wdvAt (hδ := hδ) h3 u), ih] with x e1 e2 e3 e4 e5 e6
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply] at e1 e2 ⊢
    rw [e1, e2, Pi.add_apply, Pi.add_apply, e3, e4, e5, e6, ← c51_wtRatio_mul δ ψ x]
    ring

/-! ## 3. The weak derivatives -/

/-- **The conditions on `(b, ψ)`**: `ψ` as in `c51_Cond`, `b` smooth and `1`-periodic, and all the
coefficients of the chain-rule terms of `b · (φ ∘ ψ)` bounded. -/
def c51_Ok (b : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → ℝ × ℝ) : Prop :=
  (∃ c M, c51_Cond ψ c M) ∧ ContDiff ℝ ∞ b ∧ (∀ s t, b (s, t + 1) = b (s, t)) ∧
    ∀ i j, ∀ T ∈ terms ψ (L0 b) i j, ∃ B, ∀ x, |T.1 x| ≤ B

lemma c51_Ok.tok {b : ℝ × ℝ → ℝ} (h : c51_Ok b ψ) {i j : ℕ} (hij : i + j ≤ k) :
    c51_TOk k (terms ψ (L0 b) i j) := fun T hT =>
  ⟨⟨((c51_good_univ h.1.choose_spec.choose_spec.smooth h.2.1 i j) T hT).1.continuous,
    h.2.2.2 i j T hT⟩, ((c51_good_univ h.1.choose_spec.choose_spec.smooth h.2.1 i j) T hT).2.2.trans
      hij⟩

lemma c51_Ok.tok0 {b : ℝ × ℝ → ℝ} (h : c51_Ok b ψ) : c51_TOk k (L0 b) :=
  h.tok (i := 0) (j := 0) (Nat.zero_le k)

/-- **The weak derivatives of `b · (u ∘ ψ̄)`**: `∂^{(i,j)}` is the sum of the terms
`terms ψ (L0 b) i j` applied to `u`, for every `u ∈ H^{k,δ}` and `i + j ≤ k`. -/
theorem c51_hasWeakDeriv {b : ℝ × ℝ → ℝ} (h : c51_Ok b ψ) {i j : ℕ} (hij : i + j ≤ k)
    (u : H k hδ) :
    HasWeakDeriv i j (c51_evL ψ k hδ (L0 b) u) (c51_evL ψ k hδ (terms ψ (L0 b) i j) u) := by
  obtain ⟨⟨c, M, hψ⟩, hb, hbp, -⟩ := id h
  set S := {u : H k hδ | HasWeakDeriv i j (c51_evL ψ k hδ (L0 b) u)
    (c51_evL ψ k hδ (terms ψ (L0 b) i j) u)}
  have hS : IsClosed S := by
    have e : S = ⋂ θ : {θ : ℝ × ℝ → ℝ // IsTest θ}, {u : H k hδ |
        pairing (pD i j θ.1) ((θ.2.pD i j).memLp 2) (c51_evL ψ k hδ (L0 b) u) =
          (-1) ^ (i + j) * pairing θ.1 (θ.2.memLp 2)
            (c51_evL ψ k hδ (terms ψ (L0 b) i j) u)} := by
      ext u
      simp only [S, mem_ofPred_eq, mem_iInter, pairing_apply, HasWeakDeriv, Subtype.forall]
    rw [e]
    exact isClosed_iInter fun θ => isClosed_eq (by fun_prop) (by fun_prop)
  have hT : {u : H k hδ | ∃ φ, ∃ hφ : IsTest φ, u = toH k hδ hφ} ⊆ S := by
    rintro _ ⟨φ, hφ, rfl⟩
    have hw := (c51_smPer_ev hψ.smooth hψ.per hb hbp hφ).hasWeakDeriv i j
    rw [pD_ev (L := L0 b) hψ.smooth hφ.smooth (c51_good_univ hψ.smooth hb 0 0)] at hw
    exact hw.congr_ae (c51_evL_toH hψ hφ (h.tok0)).symm (c51_evL_toH hψ hφ (h.tok hij)).symm
  have := closure_minimal hT hS
  rw [(dense_test k hδ).closure_eq] at this
  exact this (mem_univ u)

lemma c51_memH {b : ℝ × ℝ → ℝ} (h : c51_Ok b ψ) (u : H k hδ) :
    c51_evL ψ k hδ (L0 b) u ∈ Hsub k hδ := fun i j hij =>
  ⟨_, c51_hasWeakDeriv h hij u,
    (Lp.memLp (c51_evW ψ k hδ (terms ψ (L0 b) i j) u)).ae_eq
      (c51_evW_eq h.1.choose_spec.choose_spec u (h.tok hij))⟩

lemma c51_wdv_evL {b : ℝ × ℝ → ℝ} (h : c51_Ok b ψ) (u : H k hδ) (p : CylinderSobolev.idx k) :
    wdv (⟨c51_evL ψ k hδ (L0 b) u, c51_memH h u⟩ : Hsub k hδ) p =
      c51_evW ψ k hδ (terms ψ (L0 b) p.1.1 p.1.2) u := by
  refine Lp.ext ?_
  have hd := dv_unique (⟨c51_evL ψ k hδ (L0 b) u, c51_memH h u⟩ : Hsub k hδ) p
    (c51_hasWeakDeriv h (mem_idx.1 p.2) u) (Lp.memLp _)
  filter_upwards [coeFn_wdv (⟨c51_evL ψ k hδ (L0 b) u, c51_memH h u⟩ : Hsub k hδ) p, hd,
    c51_evW_eq h.1.choose_spec.choose_spec u (h.tok (mem_idx.1 p.2))] with x h1 h2 h3
  rw [h1, h2, h3]

/-! ## 4. The operator -/

variable (ψ k hδ) in
open Classical in
/-- **`u ↦ b · (u ∘ ψ̄)` on `H^{k,δ}(ℝ × S¹)`**, and `0` if the conditions do not hold. -/
def c51_opH (b : ℝ × ℝ → ℝ) : H k hδ →L[ℝ] H k hδ :=
  if h : c51_Ok b ψ then
    LinearMap.mkContinuousOfExistsBound
      { toFun := fun u => (⟨c51_evL ψ k hδ (L0 b) u, c51_memH h u⟩ : Hsub k hδ)
        map_add' := fun u v => Subtype.ext (map_add (c51_evL ψ k hδ (L0 b)) u v)
        map_smul' := fun c u => Subtype.ext (map_smul (c51_evL ψ k hδ (L0 b)) c u) }
      ⟨∑ p : CylinderSobolev.idx k, ‖c51_evW ψ k hδ (terms ψ (L0 b) p.1.1 p.1.2)‖, fun u => by
        refine (norm_H_le_sum (hδ := hδ) _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun p _ => ?_
        change ‖wdv (⟨c51_evL ψ k hδ (L0 b) u, c51_memH h u⟩ : Hsub k hδ) p‖ ≤ _
        rw [c51_wdv_evL h u p]
        exact ContinuousLinearMap.le_opNorm _ _⟩
  else 0

lemma c51_evL_L0 (b : ℝ × ℝ → ℝ) (u : H k hδ) :
    c51_evL ψ k hδ (L0 b) u = c51_compMul ψ b (H.val u) := by
  have e : c51_evL ψ k hδ (L0 b) u = c51_compMul ψ b (dvAt k hδ 0 0 u) + 0 := rfl
  rw [e, add_zero, dvAt, dif_pos (Nat.zero_le k)]
  congr 1
  exact (val_eq_dvCLM u).symm

lemma c51_opH_of {b : ℝ × ℝ → ℝ} (h : c51_Ok b ψ) (u : H k hδ) :
    H.val (c51_opH ψ k hδ b u) = c51_evL ψ k hδ (L0 b) u := by
  rw [c51_opH, dif_pos h]; rfl

/-- The operator on the underlying `L²` classes. -/
theorem c51_val_opH {b : ℝ × ℝ → ℝ} (h : c51_Ok b ψ) (u : H k hδ) :
    H.val (c51_opH ψ k hδ b u) = c51_compMul ψ b (H.val u) := by
  rw [c51_opH_of h, c51_evL_L0]

theorem c51_coeFn_opH {b : ℝ × ℝ → ℝ} (h : c51_Ok b ψ) (u : H k hδ) :
    (valCLM k hδ (c51_opH ψ k hδ b u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => b x * valCLM k hδ u (c51_bar ψ x) := by
  change (H.val (c51_opH ψ k hδ b u) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
  rw [c51_val_opH h]
  have hb := h.tok0 (k := k) (T := (b, 0, 0)) (List.mem_singleton_self _)
  exact coeFn_c51_compMul ⟨h.1, hb.1⟩ _

lemma c51_opH_not {b : ℝ × ℝ → ℝ} (h : ¬ c51_Ok b ψ) : c51_opH ψ k hδ b = 0 := by
  rw [c51_opH, dif_neg h]

/-- The value of the operator depends only on the value of `u`. -/
lemma c51_val_opH_congr (b : ℝ × ℝ → ℝ) {k k' : ℕ} {d₁ d₂ : ℝ} {hd₁ : 0 ≤ d₁}
    {hd₂ : 0 ≤ d₂} (u : H k hd₁) (u' : H k' hd₂) (h : valCLM k hd₁ u = valCLM k' hd₂ u') :
    valCLM k hd₁ (c51_opH ψ k hd₁ b u) = valCLM k' hd₂ (c51_opH ψ k' hd₂ b u') := by
  by_cases hok : c51_Ok b ψ
  · change H.val (c51_opH ψ k hd₁ b u) = H.val (c51_opH ψ k' hd₂ b u')
    rw [c51_val_opH hok, c51_val_opH hok]
    exact congrArg _ h
  · rw [c51_opH_not hok, c51_opH_not hok]
    simp only [_root_.zero_apply, map_zero]

/-- The operators on different levels agree on the inclusions. -/
theorem c51_inclH_opH (b : ℝ × ℝ → ℝ) {k k' : ℕ} {d d₁ : ℝ} {hd : 0 ≤ d} {hd₁ : 0 ≤ d₁}
    (hk : k ≤ k') (hdd : d ≤ d₁) (u : H k' hd₁) :
    inclH hd hd₁ hk hdd (c51_opH ψ k' hd₁ b u) = c51_opH ψ k hd b (inclH hd hd₁ hk hdd u) := by
  apply valCLM_injective
  rw [valCLM_inclH]
  exact c51_val_opH_congr b _ _ (valCLM_inclH hd hd₁ hk hdd u).symm

/-- On a test function, `b · (φ ∘ ψ̄)` is represented by `x ↦ b(x) φ(ψ(x))`. -/
lemma c51_coeFn_opH_toH {b : ℝ × ℝ → ℝ} (h : c51_Ok b ψ) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    (valCLM k hδ (c51_opH ψ k hδ b (toH k hδ hφ)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => b x * φ (ψ x) := by
  change (H.val (c51_opH ψ k hδ b (toH k hδ hφ)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
  rw [c51_opH_of h]
  filter_upwards [c51_evL_toH h.1.choose_spec.choose_spec hφ (h.tok0 (k := k))] with x hx
  rw [hx]
  show b x * pD 0 0 φ (ψ x) + 0 = b x * φ (ψ x)
  rw [add_zero]; rfl

/-- The same for any `u` whose value is the test function `φ`. -/
lemma c51_coeFn_opH_of_val {b : ℝ × ℝ → ℝ} (h : c51_Ok b ψ) (u : H k hδ) {φ : ℝ × ℝ → ℝ}
    (hφ : IsTest φ) (hu : valCLM k hδ u = (hφ.memLp 2).toLp φ) :
    (valCLM k hδ (c51_opH ψ k hδ b u) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => b x * φ (ψ x) := by
  rw [c51_val_opH_congr b u (toH k hδ hφ) hu]
  exact c51_coeFn_opH_toH h hφ

/-- The weighted derivatives of `b · (φ ∘ ψ̄)` for a test function `φ`. -/
lemma c51_wdv_opH_toH {b : ℝ × ℝ → ℝ} (h : c51_Ok b ψ) (α : CylinderSobolev.idx k) {φ : ℝ × ℝ → ℝ}
    (hφ : IsTest φ) :
    (wdvCLM k hδ α (c51_opH ψ k hδ b (toH k hδ hφ)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => wt δ x * ev ψ (terms ψ (L0 b) α.1.1 α.1.2) φ x := by
  have e : wdvCLM k hδ α (c51_opH ψ k hδ b (toH k hδ hφ)) =
      wdv (⟨c51_evL ψ k hδ (L0 b) (toH k hδ hφ), c51_memH h _⟩ : Hsub k hδ) α := by
    rw [c51_opH, dif_pos h]; rfl
  rw [e, c51_wdv_evL h _ α]
  have ht := h.tok (k := k) (mem_idx.1 α.2)
  filter_upwards [c51_evW_eq h.1.choose_spec.choose_spec (toH k hδ hφ) ht,
    c51_evL_toH h.1.choose_spec.choose_spec hφ ht] with x e1 e2
  rw [e1, e2]

/-! ## 5. The explicit bound -/

/-- The bound of a sum of weighted terms. -/
theorem c51_norm_evW_le {c M : ℝ} (hψ : c51_Cond ψ c M) {B : ℝ} (hB0 : 0 ≤ B) (u : H k hδ) :
    ∀ {L : List Term}, (∀ T ∈ L, Continuous T.1) → (∀ T ∈ L, ∀ x, |T.1 x| ≤ B) →
      ‖c51_evW ψ k hδ L u‖ ≤ L.length * (B * Real.exp (δ * M)) * κ c * ‖u‖
  | [], _, _ => by simp [c51_evW]
  | T :: L, hc, hB => by
    have ih := c51_norm_evW_le hψ hB0 u (L := L) (fun T' hT' => hc T' (List.mem_cons_of_mem _ hT'))
      fun T' hT' => hB T' (List.mem_cons_of_mem _ hT')
    simp only [c51_evW, _root_.add_apply, ContinuousLinearMap.comp_apply, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    refine (norm_add_le _ _).trans ?_
    have hB' : ∀ x, |T.1 x * c51_wtRatio δ ψ x| ≤ B * Real.exp (δ * M) := fun x => by
      rw [abs_mul]
      exact mul_le_mul (hB T (List.mem_cons_self ..) x) (c51_wtRatio_le hδ hψ.disp x)
        (abs_nonneg _) hB0
    have h3 : ‖c51_compMul ψ (fun x => T.1 x * c51_wtRatio δ ψ x) (wdvAt k hδ T.2.1 T.2.2 u)‖ ≤
        B * Real.exp (δ * M) * κ c * ‖wdvAt k hδ T.2.1 T.2.2 u‖ :=
      c51_norm_compMul_le hψ ((hc T (List.mem_cons_self ..)).mul
      (continuous_c51_wtRatio δ hψ.smooth.continuous)) (by positivity) hB'
      (wdvAt k hδ T.2.1 T.2.2 u)
    have h4 := norm_wdvAt_le (hδ := hδ) T.2.1 T.2.2 u
    have h5 : B * Real.exp (δ * M) * κ c * ‖wdvAt k hδ T.2.1 T.2.2 u‖ ≤
        B * Real.exp (δ * M) * κ c * ‖u‖ :=
      mul_le_mul_of_nonneg_left h4 (by have := κ_nonneg c; positivity)
    nlinarith

/-- **The explicit bound of `u ↦ b · (u ∘ ψ̄)` on `H^{k,δ}`** (5.20): if every coefficient of the
chain-rule terms is bounded by `B` and every list of terms has length `≤ N`, then
`‖b · (u ∘ ψ̄)‖_{k,δ} ≤ #idx(k) · N · B e^{δ M} · κ(c) · ‖u‖_{k,δ}`. -/
theorem c51_norm_opH_le {b : ℝ × ℝ → ℝ} (h : c51_Ok b ψ) {c M : ℝ} (hψ : c51_Cond ψ c M)
    {B : ℝ} (hB0 : 0 ≤ B) {N : ℕ}
    (hB : ∀ p : CylinderSobolev.idx k, ∀ T ∈ terms ψ (L0 b) p.1.1 p.1.2, ∀ x, |T.1 x| ≤ B)
    (hN : ∀ p : CylinderSobolev.idx k, (terms ψ (L0 b) p.1.1 p.1.2).length ≤ N) (u : H k hδ) :
    ‖c51_opH ψ k hδ b u‖ ≤
      (Fintype.card (CylinderSobolev.idx k)) * N * (B * Real.exp (δ * M)) * κ c * ‖u‖ := by
  refine (norm_H_le_sum (hδ := hδ) _).trans ?_
  have hterm : ∀ p : CylinderSobolev.idx k, ‖wdv (H.toSub (c51_opH ψ k hδ b u)) p‖ ≤
      N * (B * Real.exp (δ * M)) * κ c * ‖u‖ := by
    intro p
    have e : wdv (H.toSub (c51_opH ψ k hδ b u)) p =
        wdv (⟨c51_evL ψ k hδ (L0 b) u, c51_memH h u⟩ : Hsub k hδ) p := by
      rw [c51_opH, dif_pos h]; rfl
    rw [e, c51_wdv_evL h u p]
    refine (c51_norm_evW_le hψ hB0 u (fun T hT =>
      ((c51_good_univ hψ.smooth h.2.1 _ _) T hT).1.continuous) (hB p)).trans ?_
    have hl : ((terms ψ (L0 b) p.1.1 p.1.2).length : ℝ) ≤ N := by exact_mod_cast hN p
    have := mul_nonneg (mul_nonneg (by positivity : 0 ≤ B * Real.exp (δ * M)) (κ_nonneg c))
      (norm_nonneg u)
    nlinarith
  calc ∑ p : CylinderSobolev.idx k, ‖wdv (H.toSub (c51_opH ψ k hδ b u)) p‖
      ≤ ∑ _p : CylinderSobolev.idx k, N * (B * Real.exp (δ * M)) * κ c * ‖u‖ :=
        Finset.sum_le_sum fun p _ => hterm p
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-! ## 6. The sc-operator -/

variable (ℓ : ℕ) (δs : ℕ → ℝ) (h0 : 0 ≤ δs 0) (hmono : StrictMono δs)

open GWMemoir.Neck (δ_nonneg Zs)

variable (ψ) in
/-- **The sc-operator `u ↦ b · (u ∘ ψ̄)`** on `E_m = H^{ℓ+m,δ_m}(ℝ × S¹)`. -/
def c51_opSc (b : ℝ × ℝ → ℝ) : ScOperator (Zs δs h0 hmono ℓ) (Zs δs h0 hmono ℓ) where
  lvl m := c51_opH ψ (ℓ + m) (δ_nonneg δs h0 hmono m) b
  incl_comm m x := c51_inclH_opH b (Nat.le_succ (ℓ + m)) (hmono (Nat.lt_succ_self m)).le x

lemma c51_opSc_apply (b : ℝ × ℝ → ℝ) (m : ℕ) (x : (Zs δs h0 hmono ℓ) m) :
    c51_opSc ψ ℓ δs h0 hmono b m x = c51_opH ψ (ℓ + m) (δ_nonneg δs h0 hmono m) b x := rfl

end GWMemoir.Comp51
