import GWMemoir.P1Inp12

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the zeros at `D₁₂₃` reached by the charts
`T_j`, and parameter regions covering a compact set of cross-ratios

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the charts at
`D₁₂₃`), Theorem 1.12 (p. 9) and Remark 4.10, for genus `0`, three marked points, `Q = ℙ¹`.

`GWMemoir.p1inu_T_local` reaches the node values `q` near `c₂` by holomorphic objects of a chart
`T_j` at the centre `c`.  As for the ghost-bubble charts, the neighbourhood depends only on the
tree chart `C`, on `c` and on the radius `r`: it is the set `p1inuUT C c r` of the `q` whose
parameter `w = p1intHit c (c₀, q)` has `‖w‖ < mmRad`, `‖Φ(w, 0)‖ < r` and `M_c(P₂(w)) = q`.
The chart `T_j` takes every cross-ratio of its region `Λ_j`; for a compact set `K` of
cross-ratios off `{0, 1}` there are finitely many regions `Λ_k = B(κ_k, ε_k)`, each inside some
`Λ_{λ_k}`, whose union contains `K`.

## Main results

* `p1inuUT`, **`p1inuUT_mem_nhds`**; `p1inu_T_of_mem`: a zero with the values `(q, q, q)` in the
  normal form `P1ClsTNF λ κ` for every `q ∈ p1inuUT D.CT c_j r_j`, `κ ∈ Λ_j`;
* `P1InuTCov D K`: every `q ∈ S²` and every `κ ∈ K` are reached by some chart `T_j`;
  **`p1inu_exT_cov`**: the existence condition `exT` of `GWMemoir.P1InsNodal` for `κ ∈ K`;
* `P1InuKReg`: finitely many regions `(λ_k, Λ_k, κ_k)` as asked by the charts at `D₁₂₃`
  (`Λ_k ⊆ Λ_{λ_k}` open, `κ_k ∈ Λ_k`, `‖κ - κ_k‖ < 1` on `Λ_k`);
  **`p1inu_exists_kReg`**: such regions covering any compact `K` with `0, 1 ∉ K`;
  `p1inu_kRegion_compact`, `p1inu_kRegion_ne`: the region `P1cptKRegion ρ` is such a `K`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The node values reached at a centre -/

/-- **The node values reached at the centre `c` with radius `r`** on the tree chart `C`: the
parameter `w = p1intHit c (c₀, q)` has `‖w‖ < mmRad`, `‖Φ(w, 0)‖ < r` and `M_c(P₂(w)) = q`. -/
def p1inuUT (C : NTChart sphTree2 ntCentre2) (c : p1Conf3) (r : ℝ) : Set S2 :=
  {q | ‖p1intHit c (p1Pt c 0, q)‖ < mmRad C p1inuFamT ∧
    ‖p1inuZT C (p1intHit c (p1Pt c 0, q))‖ < r ∧
    p1Mob c (p1intP2 (p1intHit c (p1Pt c 0, q))) = q}

/-- **`p1inuUT C c r` is a neighbourhood of `c₂`** for `r > 0`. -/
theorem p1inuUT_mem_nhds (C : NTChart sphTree2 ntCentre2) (c : p1Conf3) {r : ℝ} (hr : 0 < r) :
    p1inuUT C c r ∈ 𝓝 (p1Pt c 2) := by
  have hf : Tendsto (fun q : S2 => ((p1Pt c 0, q) : S2 × S2)) (𝓝 (p1Pt c 2))
      (𝓝 (p1Pt c 0, p1Pt c 2)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have h1 : ∀ᶠ w in 𝓝 (0 : Fin 4 → ℝ), ‖w‖ < mmRad C p1inuFamT :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const
      (by rw [norm_zero]; exact mmRad_pos C p1inuFamT)
  have h2 : ∀ᶠ w in 𝓝 (0 : Fin 4 → ℝ), ‖p1inuZT C w‖ < r :=
    (continuous_norm.comp (continuous_p1inuZT C)).continuousAt.eventually_lt
      continuousAt_const (by simp only [Function.comp_apply, p1inuZT_zero, norm_zero]; exact hr)
  filter_upwards [hf.eventually ((tendsto_p1intHit c).eventually (h1.and h2)),
    hf.eventually (p1intHit_spec c)] with q ⟨hw, hz⟩ ⟨_, e2⟩
  exact ⟨hw, hz, e2⟩

/-! ## 2. The zeros at the node values reached -/

section Zero

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "LB" => p1clsLab (hTF := p1g2TF D) (hLF := p1g2LF D) (p1gbLabel D) (CV)
local notation "EVc" => p1cmEv (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)

/-- **Every node value of `p1inuUT D.CT c_j r_j` and every `κ ∈ Λ_j` are reached**: a zero with
the values `(q, q, q)` whose label is in the normal form `P1ClsTNF λ κ` at some `b` with
`b₂ = q`, for every `λ` with `κ ∈ Λ_λ`. -/
theorem p1inu_T_of_mem (j : Fin nT) {q : S2} (hq : q ∈ p1inuUT D.CT (D.cT j) (D.rT j))
    {κ : ℂ} (hκ : κ ∈ D.ΛT j) (l : ℂ) (hl : P1TripLam l κ) :
    ∃ x ∈ ZS, EVc x = (q, q, q) ∧ ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsTNF (LB x) l κ hl b := by
  obtain ⟨hw, hz, e2⟩ := hq
  obtain ⟨hx, hnf⟩ := p1inu_T_obj D In h322 N hT k' δ' j hκ hw hz
  have hb : p1Pt (p1intQ (D.cT j) (p1inuPT (p1intHit (D.cT j) (p1Pt (D.cT j) 0, q)))) 2 = q := by
    rw [p1intQ_pt, p1inuPT_pt2]; exact e2
  exact ⟨_, hx, (p1cls_TNF_ev hnf).trans (by rw [hb]), _, hb, P1ClsTNF.rescale hnf hl⟩

/-- **The charts at `D₁₂₃` reach every node value and every cross-ratio of `K`.** -/
def P1InuTCov (K : Set ℂ) : Prop :=
  ∀ q : S2, ∀ κ ∈ K, ∃ j : Fin nT, κ ∈ D.ΛT j ∧ q ∈ p1inuUT D.CT (D.cT j) (D.rT j)

/-- **`exT` for the cross-ratios of `K`**: under `P1InuTCov D K`, for `κ ∈ K` there is a zero
with the values `(q, q, q)` and an object of its class in the normal form `P1ClsTNF λ κ` at some
`b` with `b₂ = q`. -/
theorem p1inu_exT_cov {K : Set ℂ} (hK : P1InuTCov D K) (i j : Fin 3) (l : ℂ) (q : S2) (κ : ℂ)
    (hz : P1cmTDom i j l (q, 0, κ)) (hκ : κ ∈ K) :
    ∃ x ∈ ZS, EVc x = (q, q, q) ∧ ∃ y : (SA).Obj, (SA).X.π y = (SA).X.π x ∧
      ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsTNF (LB y) l κ hz.2.2 b := by
  obtain ⟨j', hj', hq⟩ := hK q κ hκ
  obtain ⟨x, hx, hev, b, hb, hn⟩ := p1inu_T_of_mem D In h322 N hT k' δ' j' hq hj' l hz.2.2
  exact ⟨x, hx, hev, x, rfl, b, hb, hn⟩

end Zero

/-! ## 3. Parameter regions covering a compact set of cross-ratios -/

/-- **Regions of cross-ratios for charts at `D₁₂₃`**: scales `λ_k`, open regions `Λ_k ⊆ Λ_{λ_k}`
with centres `κ_k ∈ Λ_k` and `‖κ - κ_k‖ < 1` on `Λ_k`. -/
structure P1InuKReg (n : ℕ) where
  l : Fin n → ℂ
  Λ : Fin n → Set ℂ
  κ : Fin n → ℂ
  hΛ : ∀ k, Λ k ⊆ {κ' | P1TripLam (l k) κ'}
  ho : ∀ k, IsOpen (Λ k)
  hκ : ∀ k, κ k ∈ Λ k
  h1 : ∀ k, ∀ κ' ∈ Λ k, ‖κ' - κ k‖ < 1

/-- The scale `λ = 1 + 2/|κ₀|` and radius `ε = min(1/2, |κ₀|/2, |κ₀ - 1|/2)` at `κ₀`. -/
def p1inuKEps (κ₀ : ℂ) : ℝ := min (1 / 2) (min (‖κ₀‖ / 2) (‖κ₀ - 1‖ / 2))

lemma p1inuKEps_pos {κ₀ : ℂ} (h0 : κ₀ ≠ 0) (h1 : κ₀ ≠ 1) : 0 < p1inuKEps κ₀ :=
  lt_min (by norm_num) (lt_min (by positivity) (by
    have : 0 < ‖κ₀ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
    positivity))

/-- The scale `λ = 1 + 2/|κ₀|`. -/
def p1inuKLam (κ₀ : ℂ) : ℂ := ((1 + 2 / ‖κ₀‖ : ℝ) : ℂ)

lemma p1inu_exp_lt_one : Real.exp (-2 * Real.pi) < 1 := p1tco_exp_neg_two_pi_lt_one

/-- **The ball `B(κ₀, ε(κ₀))` lies in `Λ_λ`**, `λ = 1 + 2/|κ₀|`, for `κ₀ ≠ 0`. -/
theorem p1inu_ball_lam {κ₀ : ℂ} (h0 : κ₀ ≠ 0) :
    ball κ₀ (p1inuKEps κ₀) ⊆ {κ | P1TripLam (p1inuKLam κ₀) κ} := by
  intro κ hκ
  have hn0 : 0 < ‖κ₀‖ := norm_pos_iff.2 h0
  have hd : ‖κ - κ₀‖ < p1inuKEps κ₀ := by rw [← dist_eq_norm]; exact hκ
  have hd2 : ‖κ - κ₀‖ < ‖κ₀‖ / 2 := hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hd3 : ‖κ - κ₀‖ < ‖κ₀ - 1‖ / 2 :=
    hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hk : ‖κ₀‖ / 2 < ‖κ‖ := by
    have := norm_sub_norm_le κ₀ κ
    rw [norm_sub_rev] at this
    linarith [norm_sub_rev κ κ₀]
  have hk1 : 0 < ‖κ - 1‖ := by
    have := norm_sub_norm_le (κ₀ - 1) (κ - 1)
    have e : κ₀ - 1 - (κ - 1) = -(κ - κ₀) := by ring
    rw [e, norm_neg] at this
    linarith [norm_nonneg (κ₀ - 1)]
  have hl : ‖p1inuKLam κ₀‖ = 1 + 2 / ‖κ₀‖ := by
    rw [p1inuKLam, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have he := p1inu_exp_lt_one
  refine ⟨fun e => ?_, fun e => ?_, ?_, ?_⟩
  · rw [e, norm_zero] at hk; linarith
  · rw [e, sub_self, norm_zero] at hk1; exact lt_irrefl _ hk1
  · rw [hl]; have : 0 ≤ 2 / ‖κ₀‖ := by positivity
    linarith
  · rw [norm_mul, hl]
    have h2 : 1 ≤ (1 + 2 / ‖κ₀‖) * ‖κ‖ := by
      have : 2 / ‖κ₀‖ * ‖κ‖ ≥ 1 := by
        rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hn0]; linarith
      nlinarith [norm_nonneg κ]
    linarith

/-- **Finitely many regions cover a compact set of cross-ratios off `{0, 1}`.** -/
theorem p1inu_exists_kReg {K : Set ℂ} (hK : IsCompact K) (h0 : (0 : ℂ) ∉ K) (h1 : (1 : ℂ) ∉ K) :
    ∃ (n : ℕ) (R : P1InuKReg n), K ⊆ ⋃ k, R.Λ k := by
  classical
  have hne : ∀ κ : K, (κ : ℂ) ≠ 0 ∧ (κ : ℂ) ≠ 1 := fun κ =>
    ⟨fun e => h0 (e ▸ κ.2), fun e => h1 (e ▸ κ.2)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun κ : K => ball (κ : ℂ) (p1inuKEps κ))
    (fun _ => isOpen_ball) fun κ hκ => mem_iUnion.2 ⟨⟨κ, hκ⟩, mem_ball_self
      (p1inuKEps_pos (hne ⟨κ, hκ⟩).1 (hne ⟨κ, hκ⟩).2)⟩
  set f : Fin t.card → K := fun k => (t.equivFin.symm k).1 with hf
  refine ⟨t.card, {
    l := fun k => p1inuKLam (f k)
    Λ := fun k => ball (f k : ℂ) (p1inuKEps (f k))
    κ := fun k => f k
    hΛ := fun k => p1inu_ball_lam (hne (f k)).1
    ho := fun _ => isOpen_ball
    hκ := fun k => mem_ball_self (p1inuKEps_pos (hne (f k)).1 (hne (f k)).2)
    h1 := fun k κ' hκ' => by
      have : dist κ' (f k) < p1inuKEps (f k) := hκ'
      rw [dist_eq_norm] at this
      exact this.trans_le ((min_le_left _ _).trans (by norm_num)) }, fun κ hκ => ?_⟩
  obtain ⟨κ₀, hκ₀, hb⟩ := mem_iUnion₂.1 (ht hκ)
  refine mem_iUnion.2 ⟨t.equivFin ⟨κ₀, hκ₀⟩, ?_⟩
  change κ ∈ ball ((t.equivFin.symm (t.equivFin ⟨κ₀, hκ₀⟩)).1 : ℂ)
    (p1inuKEps (t.equivFin.symm (t.equivFin ⟨κ₀, hκ₀⟩)).1)
  rw [Equiv.symm_apply_apply]
  exact hb

/-- **The region `P1cptKRegion ρ` is compact.** -/
theorem p1inu_kRegion_compact (ρ : ℝ) : IsCompact {κ : ℂ | P1cptKRegion ρ κ} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const (continuous_norm.comp (continuous_sub_right (1 : ℂ)))))
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := ρ⁻¹)).subset fun κ hκ => ?_
    rw [mem_closedBall, dist_zero_right]
    exact hκ.2.1

/-- **`0, 1 ∉ P1cptKRegion ρ`** for `ρ > 0`. -/
theorem p1inu_kRegion_ne {ρ : ℝ} (hρ : 0 < ρ) :
    (0 : ℂ) ∉ {κ : ℂ | P1cptKRegion ρ κ} ∧ (1 : ℂ) ∉ {κ : ℂ | P1cptKRegion ρ κ} := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.1; rw [norm_zero] at this; linarith
  · have := h.2.2; rw [sub_self, norm_zero] at this; linarith

end GWMemoir
