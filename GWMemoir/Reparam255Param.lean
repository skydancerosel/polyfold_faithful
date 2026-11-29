import GWMemoir.Reparam255Base

/-!
# Theorem 2.55, part 2: the chain-rule terms of a family `ψ_p`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.55, p. 56.

For a family `ψ_p = Ψ(p, ·)` and coefficients `b_p = b(p, ·)`, jointly smooth in `(p, x)`, the
terms of `∂^{(i,j)}(b_p · (φ ∘ ψ_p))` produced by the chain rule of `GWMemoir.ChartChange` have
coefficients which are again jointly smooth in `(p, x)`.  This file records them as lists of
functions on `P × ℝ²`:

* `rp255_spec p`: a parametrized term at the parameter `p`;
* `rp255_pstep`, `rp255_pterms`, `rp255_pwtL`: the parametrized versions of `step`, `terms`,
  `wtL`, with `rp255_map_spec_pterms : (pterms Ψ L i j).map (spec p) = terms ψ_p (L.map (spec p)) i j`;
* `rp255_PGood`: jointly smooth coefficients vanishing for `x ∉ K` (`rp255_PGood.pstep`);
* `rp255_PCont.exists_bound`: a bound of all coefficients, uniform for `p` in a compact set;
* `rp255_pev`: the sum of the terms applied to `φ`, as a function of `(p, x)`;
* `rp255_norm_le_of_small`: an `L²` function bounded by `η` and vanishing off `K` has norm
  `≤ η (cyl K)^{1/2}`, and `rp255_eventually_L2_small` the uniform continuity in `p`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.Reparam255

open GWMemoir.ChartChange

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-! ## 1. Parametrized terms -/

/-- A term `(b, i, j)` whose coefficient depends on a parameter: `b : P × ℝ² → ℝ`. -/
abbrev PTerm (P : Type) := (P × (ℝ × ℝ) → ℝ) × ℕ × ℕ

/-- The term at the parameter `p`. -/
def rp255_spec (p : P) (T : PTerm P) : Term := (fun x => T.1 (p, x), T.2)

/-- The parametrized version of `ChartChange.step`. -/
def rp255_pstep (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (w : ℝ × ℝ) : List (PTerm P) → List (PTerm P)
  | [] => []
  | T :: L => (fun z => fderiv ℝ (fun y => T.1 (z.1, y)) z.2 w, T.2.1, T.2.2) ::
      (fun z => T.1 z * (fderiv ℝ (fun y => Ψ (z.1, y)) z.2 w).1, T.2.1 + 1, T.2.2) ::
      (fun z => T.1 z * (fderiv ℝ (fun y => Ψ (z.1, y)) z.2 w).2, T.2.1, T.2.2 + 1) ::
      rp255_pstep Ψ w L

lemma rp255_map_spec_pstep (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (w : ℝ × ℝ) (p : P) :
    ∀ L : List (PTerm P), (rp255_pstep Ψ w L).map (rp255_spec p) =
      step (fun y => Ψ (p, y)) w (L.map (rp255_spec p))
  | [] => rfl
  | T :: L => by
    simp only [rp255_pstep, List.map_cons, step, rp255_map_spec_pstep Ψ w p L]
    rfl

/-- The parametrized version of `ChartChange.terms`. -/
def rp255_pterms (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (L : List (PTerm P)) (i j : ℕ) : List (PTerm P) :=
  (rp255_pstep Ψ (1, 0))^[i] ((rp255_pstep Ψ (0, 1))^[j] L)

lemma rp255_map_spec_iterate (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (w : ℝ × ℝ) (p : P) :
    ∀ (n : ℕ) (L : List (PTerm P)), ((rp255_pstep Ψ w)^[n] L).map (rp255_spec p) =
      (step (fun y => Ψ (p, y)) w)^[n] (L.map (rp255_spec p))
  | 0, _ => rfl
  | n + 1, L => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', rp255_map_spec_pstep,
      rp255_map_spec_iterate Ψ w p n L]

theorem rp255_map_spec_pterms (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (p : P) (L : List (PTerm P))
    (i j : ℕ) : (rp255_pterms Ψ L i j).map (rp255_spec p) =
      terms (fun y => Ψ (p, y)) (L.map (rp255_spec p)) i j := by
  simp only [rp255_pterms, terms]
  rw [rp255_map_spec_iterate, rp255_map_spec_iterate]

/-- The single parametrized term `(b, 0, 0)`. -/
def rp255_pL0 (b : P × (ℝ × ℝ) → ℝ) : List (PTerm P) := [(b, 0, 0)]

lemma rp255_map_spec_pL0 (b : P × (ℝ × ℝ) → ℝ) (p : P) :
    (rp255_pL0 b).map (rp255_spec p) = L0 (fun x => b (p, x)) := rfl

/-- The parametrized version of `ChartChange.wtL`. -/
def rp255_pwtL (δ' : ℝ) (L : List (PTerm P)) : List (PTerm P) :=
  L.map fun T => (fun z => wt δ' z.2 * T.1 z, T.2)

lemma rp255_map_spec_pwtL (δ' : ℝ) (p : P) (L : List (PTerm P)) :
    (rp255_pwtL δ' L).map (rp255_spec p) = wtL δ' (L.map (rp255_spec p)) := by
  simp only [rp255_pwtL, wtL, List.map_map]
  rfl

lemma rp255_length_pstep (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (w : ℝ × ℝ) :
    ∀ L : List (PTerm P), (rp255_pstep Ψ w L).length = 3 * L.length
  | [] => rfl
  | T :: L => by
    simp only [rp255_pstep, List.length_cons, rp255_length_pstep Ψ w L]; ring

/-! ## 2. Joint smoothness of the coefficients -/

/-- Jointly smooth coefficients vanishing for `x ∉ K`. -/
def rp255_PGood (K : Set (ℝ × ℝ)) (L : List (PTerm P)) : Prop :=
  ∀ T ∈ L, ContDiff ℝ ∞ T.1 ∧ ∀ z : P × (ℝ × ℝ), z.2 ∉ K → T.1 z = 0

/-- Jointly continuous coefficients vanishing for `x ∉ K`. -/
def rp255_PCont (K : Set (ℝ × ℝ)) (L : List (PTerm P)) : Prop :=
  ∀ T ∈ L, Continuous T.1 ∧ ∀ z : P × (ℝ × ℝ), z.2 ∉ K → T.1 z = 0

lemma rp255_PGood.pcont {K : Set (ℝ × ℝ)} {L : List (PTerm P)} (h : rp255_PGood K L) :
    rp255_PCont K L := fun T hT => ⟨(h T hT).1.continuous, (h T hT).2⟩

/-- `(z, w) ↦ ∂_y F(z.1, y)|_{y = z.2} w` is smooth for `F` smooth. -/
lemma rp255_contDiff_fderiv_snd {F : P × (ℝ × ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (w : ℝ × ℝ) :
    ContDiff ℝ ∞ fun z : P × (ℝ × ℝ) => fderiv ℝ (fun y => F (z.1, y)) z.2 w := by
  have h1 : ContDiff ℝ ∞ (Function.uncurry fun (z : P × (ℝ × ℝ)) (y : ℝ × ℝ) => F (z.1, y)) :=
    hF.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact (h1.fderiv contDiff_snd le_rfl).clm_apply contDiff_const

lemma rp255_contDiff_fderiv_snd_vec {F : P × (ℝ × ℝ) → ℝ × ℝ} (hF : ContDiff ℝ ∞ F)
    (w : ℝ × ℝ) :
    ContDiff ℝ ∞ fun z : P × (ℝ × ℝ) => fderiv ℝ (fun y => F (z.1, y)) z.2 w := by
  have h1 : ContDiff ℝ ∞ (Function.uncurry fun (z : P × (ℝ × ℝ)) (y : ℝ × ℝ) => F (z.1, y)) :=
    hF.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact (h1.fderiv contDiff_snd le_rfl).clm_apply contDiff_const

/-- The derivative in `x` of a function vanishing for `x ∉ K`, `K` closed, vanishes there. -/
lemma rp255_fderiv_snd_eq_zero {K : Set (ℝ × ℝ)} (hK : IsClosed K) {F : P × (ℝ × ℝ) → ℝ}
    (hF : ∀ z : P × (ℝ × ℝ), z.2 ∉ K → F z = 0) {z : P × (ℝ × ℝ)} (hz : z.2 ∉ K) :
    fderiv ℝ (fun y => F (z.1, y)) z.2 = 0 := by
  have h : (fun y => F (z.1, y)) =ᶠ[𝓝 z.2] fun _ => (0 : ℝ) := by
    filter_upwards [hK.isOpen_compl.mem_nhds hz] with y hy
    exact hF (z.1, y) hy
  rw [h.fderiv_eq]; simp

lemma rp255_PGood.pstep {K : Set (ℝ × ℝ)} (hK : IsClosed K) {Ψ : P × (ℝ × ℝ) → ℝ × ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (w : ℝ × ℝ) :
    ∀ {L : List (PTerm P)}, rp255_PGood K L → rp255_PGood K (rp255_pstep Ψ w L)
  | [], _ => fun T hT => by simp [rp255_pstep] at hT
  | T :: L, h => by
    obtain ⟨h1, h2⟩ := h T (List.mem_cons_self ..)
    have hL := rp255_PGood.pstep hK hΨ w (fun T' hT' => h T' (List.mem_cons_of_mem _ hT'))
    have hΨw := rp255_contDiff_fderiv_snd_vec hΨ w
    intro T' hT'
    simp only [rp255_pstep, List.mem_cons] at hT'
    rcases hT' with rfl | rfl | rfl | hT'
    · refine ⟨rp255_contDiff_fderiv_snd h1 w, fun z hz => ?_⟩
      simp only
      rw [rp255_fderiv_snd_eq_zero hK h2 hz]; rfl
    · exact ⟨h1.mul (contDiff_fst.comp hΨw), fun z hz => by simp only; rw [h2 z hz, zero_mul]⟩
    · exact ⟨h1.mul (contDiff_snd.comp hΨw), fun z hz => by simp only; rw [h2 z hz, zero_mul]⟩
    · exact hL T' hT'

lemma rp255_PGood.iterate {K : Set (ℝ × ℝ)} (hK : IsClosed K) {Ψ : P × (ℝ × ℝ) → ℝ × ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (w : ℝ × ℝ) :
    ∀ (n : ℕ) {L : List (PTerm P)}, rp255_PGood K L →
      rp255_PGood K ((rp255_pstep Ψ w)^[n] L)
  | 0, _, h => h
  | n + 1, _, h => by
    rw [Function.iterate_succ_apply']; exact (rp255_PGood.iterate hK hΨ w n h).pstep hK hΨ w

theorem rp255_PGood.pterms {K : Set (ℝ × ℝ)} (hK : IsClosed K) {Ψ : P × (ℝ × ℝ) → ℝ × ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) {L : List (PTerm P)} (h : rp255_PGood K L) (i j : ℕ) :
    rp255_PGood K (rp255_pterms Ψ L i j) :=
  rp255_PGood.iterate hK hΨ _ i (rp255_PGood.iterate hK hΨ _ j h)

lemma rp255_PGood.pL0 {K : Set (ℝ × ℝ)} {b : P × (ℝ × ℝ) → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbK : ∀ z : P × (ℝ × ℝ), z.2 ∉ K → b z = 0) : rp255_PGood K (rp255_pL0 b) := by
  intro T hT
  simp only [rp255_pL0, List.mem_singleton] at hT
  subst hT; exact ⟨hb, hbK⟩

lemma rp255_PCont.pwtL {K : Set (ℝ × ℝ)} {L : List (PTerm P)} (h : rp255_PCont K L)
    (δ' : ℝ) : rp255_PCont K (rp255_pwtL δ' L) := by
  intro T hT
  obtain ⟨T₀, hT₀, rfl⟩ := List.mem_map.1 hT
  exact ⟨((continuous_wt δ').comp continuous_snd).mul (h T₀ hT₀).1,
    fun z hz => by simp only; rw [(h T₀ hT₀).2 z hz, mul_zero]⟩

/-- **A uniform bound of the coefficients** for `p` in a compact set `S`. -/
theorem rp255_PCont.exists_bound {K : Set (ℝ × ℝ)} (hK : IsCompact K) {S : Set P}
    (hS : IsCompact S) : ∀ {L : List (PTerm P)}, rp255_PCont K L →
      ∃ B, 0 ≤ B ∧ ∀ T ∈ L, ∀ p ∈ S, ∀ x, |T.1 (p, x)| ≤ B
  | [], _ => ⟨0, le_rfl, fun T hT => by simp at hT⟩
  | T :: L, h => by
    obtain ⟨B₀, hB₀, hB⟩ := rp255_PCont.exists_bound hK hS
      (fun T' hT' => h T' (List.mem_cons_of_mem _ hT'))
    obtain ⟨h1, h2⟩ := h T (List.mem_cons_self ..)
    obtain ⟨B₁, hB₁⟩ := (hS.prod hK).exists_bound_of_continuousOn h1.continuousOn
    refine ⟨max B₀ (max B₁ 0), le_max_of_le_right (le_max_right _ _), fun T' hT' p hp x => ?_⟩
    rcases List.mem_cons.1 hT' with rfl | hT'
    · by_cases hx : x ∈ K
      · have := hB₁ (p, x) ⟨hp, hx⟩
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_of_le_right (le_max_left _ _))
      · rw [h2 (p, x) hx, abs_zero]
        exact le_max_of_le_right (le_max_right _ _)
    · exact (hB T' hT' p hp x).trans (le_max_left _ _)

/-! ## 3. The terms applied to a smooth function -/

/-- `∑_{(b,i,j) ∈ L} b(z) · (∂^{(i,j)} φ)(Ψ z)`. -/
def rp255_pev (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) : List (PTerm P) → (ℝ × ℝ → ℝ) → P × (ℝ × ℝ) → ℝ
  | [], _ => fun _ => 0
  | T :: L, φ => fun z => T.1 z * pD T.2.1 T.2.2 φ (Ψ z) + rp255_pev Ψ L φ z

lemma rp255_ev_map_spec (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (φ : ℝ × ℝ → ℝ) (p : P) :
    ∀ (L : List (PTerm P)) (x : ℝ × ℝ),
      ev (fun y => Ψ (p, y)) (L.map (rp255_spec p)) φ x = rp255_pev Ψ L φ (p, x)
  | [], _ => rfl
  | T :: L, x => by
    simp only [List.map_cons, ev, rp255_pev, rp255_ev_map_spec Ψ φ p L x]; rfl

lemma rp255_continuous_pev {Ψ : P × (ℝ × ℝ) → ℝ × ℝ} (hΨ : Continuous Ψ) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : ∀ {L : List (PTerm P)}, (∀ T ∈ L, Continuous T.1) →
      Continuous (rp255_pev Ψ L φ)
  | [], _ => continuous_const
  | T :: _, h => ((h T (List.mem_cons_self ..)).mul ((contDiff_pD hφ _ _).continuous.comp hΨ)).add
      (rp255_continuous_pev hΨ hφ fun T' hT' => h T' (List.mem_cons_of_mem _ hT'))

lemma rp255_pev_eq_zero {K : Set (ℝ × ℝ)} {Ψ : P × (ℝ × ℝ) → ℝ × ℝ} {φ : ℝ × ℝ → ℝ}
    {z : P × (ℝ × ℝ)} (hz : z.2 ∉ K) : ∀ {L : List (PTerm P)},
      (∀ T ∈ L, ∀ z : P × (ℝ × ℝ), z.2 ∉ K → T.1 z = 0) → rp255_pev Ψ L φ z = 0
  | [], _ => rfl
  | T :: _, h => by
    simp only [rp255_pev]
    rw [h T (List.mem_cons_self ..) z hz, zero_mul, zero_add,
      rp255_pev_eq_zero hz fun T' hT' => h T' (List.mem_cons_of_mem _ hT')]

/-! ## 4. `L²` norms of functions supported in `K` -/

lemma rp255_cyl_lt_top {K : Set (ℝ × ℝ)} (hK : IsCompact K) : cyl K < ⊤ :=
  (cyl_le_vol K).trans_lt hK.measure_lt_top

/-- `(cyl K)^{1/2}` as a real number. -/
def rp255_cK (K : Set (ℝ × ℝ)) : ℝ := (cyl K ^ (1 / (2 : ℝ≥0∞)).toReal).toReal

lemma rp255_cK_nonneg (K : Set (ℝ × ℝ)) : 0 ≤ rp255_cK K := ENNReal.toReal_nonneg

/-- An `L²` function bounded by `η` and vanishing off `K` has norm `≤ η (cyl K)^{1/2}`. -/
theorem rp255_norm_le_of_small {K : Set (ℝ × ℝ)} (hK : IsCompact K) {η : ℝ} (hη : 0 ≤ η)
    {f : Lp ℝ 2 cyl} {g : ℝ × ℝ → ℝ} (hfg : f =ᵐ[cyl] g) (hg : ∀ x, |g x| ≤ η)
    (hgK : ∀ x ∉ K, g x = 0) : ‖f‖ ≤ η * rp255_cK K := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have h1 : eLpNorm g 2 cyl ≤ eLpNorm (K.indicator fun _ => η) 2 cyl := by
    refine eLpNorm_mono fun x => ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hη]
      exact hg x
    · rw [hgK x hx, indicator_of_notMem hx]
  rw [eLpNorm_indicator_const hKm (by norm_num) (by norm_num)] at h1
  have hne : ‖η‖ₑ * cyl K ^ (1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top enorm_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (rp255_cyl_lt_top hK).ne)
  rw [Lp.norm_def, eLpNorm_congr_ae hfg]
  refine (ENNReal.toReal_mono hne h1).trans_eq ?_
  rw [ENNReal.toReal_mul, rp255_cK, toReal_enorm, Real.norm_eq_abs, abs_of_nonneg hη]
  congr 2
  norm_num

/-- **Uniform continuity in the parameter**: for `G` continuous on `P × ℝ²` and vanishing for
`x ∉ K`, `sup_x |G(p, x) - G(p₀, x)| → 0` as `p → p₀`. -/
theorem rp255_eventually_unif {K : Set (ℝ × ℝ)} (hK : IsCompact K) {G : P × (ℝ × ℝ) → ℝ}
    (hG : Continuous G) (hGK : ∀ z : P × (ℝ × ℝ), z.2 ∉ K → G z = 0) (p₀ : P) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ p in 𝓝 p₀, ∀ x, |G (p, x) - G (p₀, x)| ≤ ε := by
  have h : ∀ x ∈ K, ∀ᶠ z : P × (ℝ × ℝ) in 𝓝 (p₀, x), |G (z.1, z.2) - G (p₀, z.2)| < ε := by
    intro x _
    have hc : Continuous fun z : P × (ℝ × ℝ) => G (z.1, z.2) - G (p₀, z.2) :=
      hG.sub (hG.comp (continuous_const.prodMk continuous_snd))
    have := hc.continuousAt (x := (p₀, x))
    have h0 : G ((p₀, x).1, (p₀, x).2) - G (p₀, (p₀, x).2) = 0 := by simp
    rw [ContinuousAt, h0] at this
    filter_upwards [this (Metric.ball_mem_nhds 0 hε)] with z hz
    rwa [mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hz
  filter_upwards [hK.eventually_forall_of_forall_eventually
    (P := fun p y => |G (p, y) - G (p₀, y)| < ε) h] with p hp x
  by_cases hx : x ∈ K
  · exact (hp x hx).le
  · rw [hGK (p, x) hx, hGK (p₀, x) hx, sub_zero, abs_zero]; exact hε.le

end GWMemoir.Reparam255
