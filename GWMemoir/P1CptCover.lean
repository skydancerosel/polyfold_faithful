import GWMemoir.P1CptInv
import GWMemoir.P1NodeDom

/-!
# Holomorphic families toward compactness: the case split of `(S²)³`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: the
solution set is compact), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`; the analogue of `t4zc_end_cases` for the
values `p = (p₀, p₁, p₂)` of a solution at its three marked points.

* **`p1cpt_end_cases_metric`**: for `0 < ε ≤ δ` every `p` has all pairwise distances `≥ ε`
  (the smooth chart), or one pair `p_i, p_j` (the ghost labels of a stratum `s`,
  `p1NGhost s`) closer than `ε` with the third value at distance `≥ δ` from it (a chart `N_s`),
  or all pairwise distances `< 2δ` (the charts at `D₁₂₃` and the corners).
* **`p1cpt_N_cover`**: for `δ, r > 0` there is `ε > 0` such that every configuration
  `(p_k, p_i, p_j)` with `d(p_i, p_j) < ε` and `d(p_k, p_i) ≥ δ` lies in the domain
  `P1cptNGood s₀` of the inversion on `N_s` with `|a| < r`, for one of the three anchors
  `s₀ ∈ {e₀, e₁, e₂}` (compactness of `{(k, q, q) : d(k, q) ≥ δ}`, `p1cpt_N_nhds`).  So the
  ghost-bubble charts reach down to `d(p_k, p_i) = δ`, for every `δ > 0`.
* **`p1cpt_end_cases`**: the two combined.
* **`p1cpt_T_cover`**: for `r > 0`, `λ ≠ 0` there is `ε > 0` such that every `p` with all
  pairwise distances `< ε` and `p₀, p₂ ≠ p₁` lies in the domain `P1cptTGood (e_i, e_j) λ` of
  the inversion on `T_λ`, with `|a| < r`, for anchors `i ≠ j` (compactness of the diagonal).
* **`p1cpt_kappa_cases`**, `p1cpt_kappa_region_compact`, `p1cpt_kappa_region_lam`: the ghost
  cross-ratio `κ` lies in the compact region `ρ ≤ |κ| ≤ ρ⁻¹`, `|κ - 1| ≥ ρ` of `ℂ \ {0, 1}`
  (contained in `Λ₁` for `ρ > e^{-2π}`), or near one of the three ends `0`, `∞`, `1`, where the
  corner charts are used.

The passage from the ends of `κ` to the domain `P1cptCGood` of the corner charts (smallness of
`c₂ = w/c₁`) is not formalized here.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Topology Metric

noncomputable section

namespace GWMemoir

/-! ## 1. Anchors -/

/-- **An anchor off two points**: one of `e₀, e₁, e₂` differs from both `k` and `q`. -/
theorem p1cpt_anchor_exists (k q : S2) : ∃ i : Fin 3, pt i ≠ k ∧ pt i ≠ q := by
  by_contra h
  push Not at h
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have hne : ∀ {i j : Fin 3}, i ≠ j → pt i ≠ pt j := fun hij e => hij (pt_injective e)
  by_cases a0 : pt 0 = k
  · by_cases a1 : pt 1 = k
    · exact hne (by decide : (0 : Fin 3) ≠ 1) (a0.trans a1.symm)
    · have b1 := h1 a1
      by_cases a2 : pt 2 = k
      · exact hne (by decide : (0 : Fin 3) ≠ 2) (a0.trans a2.symm)
      · exact hne (by decide : (1 : Fin 3) ≠ 2) (b1.trans (h2 a2).symm)
  · have b0 := h0 a0
    by_cases a1 : pt 1 = k
    · by_cases a2 : pt 2 = k
      · exact hne (by decide : (1 : Fin 3) ≠ 2) (a1.trans a2.symm)
      · exact hne (by decide : (0 : Fin 3) ≠ 2) (b0.trans (h2 a2).symm)
    · exact hne (by decide : (0 : Fin 3) ≠ 1) (b0.trans (h1 a1).symm)

/-- **Two anchors off a point**: two distinct `e_i, e_j` differ from `q`. -/
theorem p1cpt_anchor2_exists (q : S2) : ∃ i j : Fin 3, i ≠ j ∧ pt i ≠ q ∧ pt j ≠ q := by
  by_cases h0 : pt 0 = q
  · refine ⟨1, 2, by decide, fun e => ?_, fun e => ?_⟩
    · exact absurd (pt_injective (e.trans h0.symm)) (by decide)
    · exact absurd (pt_injective (e.trans h0.symm)) (by decide)
  · by_cases h1 : pt 1 = q
    · refine ⟨0, 2, by decide, h0, fun e => ?_⟩
      exact absurd (pt_injective (e.trans h1.symm)) (by decide)
    · exact ⟨0, 1, by decide, h0, h1⟩

/-! ## 2. The metric case split -/

/-- The three values as a vector. -/
def p1cptV (p : S2 × S2 × S2) : Fin 3 → S2 := ![p.1, p.2.1, p.2.2]

/-- The configuration `(p_k, p_i, p_j)` of the stratum `s`: the value at the main label
`p1NMain s` and at the ghost labels `p1NGhost s 0`, `p1NGhost s 1`. -/
def p1cptNP (s : Fin 3) (p : S2 × S2 × S2) : S2 × S2 × S2 :=
  (p1cptV p (p1NMain s), p1cptV p (p1NGhost s 0), p1cptV p (p1NGhost s 1))

lemma p1cpt_stratum_of_pair {i j : Fin 3} (hij : i ≠ j) :
    ∃ s : Fin 3, (p1NGhost s 0 = i ∧ p1NGhost s 1 = j) ∨ (p1NGhost s 0 = j ∧ p1NGhost s 1 = i) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact ⟨0, by decide⟩
    | exact ⟨1, by decide⟩
    | exact ⟨2, by decide⟩

/-- Every pairwise distance of `p` is at most `d(p_k, p_i) + d(p_i, p_j)` for the configuration
`(p_k, p_i, p_j)` of a stratum. -/
lemma p1cpt_NP_dist (s : Fin 3) (p : S2 × S2 × S2) (i j : Fin 3) :
    dist (p1cptV p i) (p1cptV p j) ≤
      dist (p1cptNP s p).1 (p1cptNP s p).2.1 + dist (p1cptNP s p).2.1 (p1cptNP s p).2.2 := by
  have t1 := dist_triangle p.1 p.2.1 p.2.2
  have t2 := dist_triangle p.1 p.2.2 p.2.1
  have t3 := dist_triangle p.2.1 p.1 p.2.2
  have t4 := dist_triangle p.2.1 p.2.2 p.1
  have t5 := dist_triangle p.2.2 p.1 p.2.1
  have t6 := dist_triangle p.2.2 p.2.1 p.1
  have c1 := dist_comm p.1 p.2.1
  have c2 := dist_comm p.1 p.2.2
  have c3 := dist_comm p.2.1 p.2.2
  have n1 := dist_nonneg (x := p.1) (y := p.2.1)
  have n2 := dist_nonneg (x := p.1) (y := p.2.2)
  have n3 := dist_nonneg (x := p.2.1) (y := p.2.2)
  fin_cases s <;> fin_cases i <;> fin_cases j <;>
    simp [p1cptNP, p1cptV, p1NMain, p1NGhost] <;> linarith

/-- **The metric case split** (`p1cpt_end_cases_metric`): for `0 < ε ≤ δ`, every `p ∈ (S²)³`
has all pairwise distances `≥ ε`, or for a stratum `s` the two ghost values are closer than `ε`
and the main value is at distance `≥ δ` from the first, or all pairwise distances are `< 2δ`. -/
theorem p1cpt_end_cases_metric {δ ε : ℝ} (hεδ : ε ≤ δ) (p : S2 × S2 × S2) :
    (∀ i j : Fin 3, i ≠ j → ε ≤ dist (p1cptV p i) (p1cptV p j)) ∨
      (∃ s : Fin 3, dist (p1cptNP s p).2.1 (p1cptNP s p).2.2 < ε ∧
        δ ≤ dist (p1cptNP s p).1 (p1cptNP s p).2.1) ∨
      (∀ i j : Fin 3, dist (p1cptV p i) (p1cptV p j) < 2 * δ) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨i, j, hij, hd⟩, hN, ⟨i', j', hfar⟩⟩ := hcon
  obtain ⟨s, hs⟩ := p1cpt_stratum_of_pair hij
  have hg : dist (p1cptNP s p).2.1 (p1cptNP s p).2.2 < ε := by
    change dist (p1cptV p (p1NGhost s 0)) (p1cptV p (p1NGhost s 1)) < ε
    rcases hs with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · rw [e0, e1]; exact hd
    · rw [e0, e1, dist_comm]; exact hd
  have hm := hN s hg
  have := p1cpt_NP_dist s p i' j'
  linarith

/-! ## 3. The ghost-bubble charts cover the region of one close pair -/

/-- **`p1cpt_N_cover`**: for `δ, r > 0` there is `ε > 0` such that every `(p_k, p_i, p_j)` with
`d(p_i, p_j) < ε` and `d(p_k, p_i) ≥ δ` is in `P1cptNGood (e_m)` with `|a| < r` for some
anchor `m`. -/
theorem p1cpt_N_cover {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    ∃ ε > 0, ∀ p : S2 × S2 × S2, dist p.2.1 p.2.2 < ε → δ ≤ dist p.1 p.2.1 →
      ∃ m : Fin 3, P1cptNGood (pt m) p ∧ ‖p1cptNA (pt m) p‖ < r := by
  set K : Set (S2 × S2 × S2) := {p | p.2.2 = p.2.1 ∧ δ ≤ dist p.1 p.2.1}
  have hKc : IsClosed K :=
    (isClosed_eq (continuous_snd.comp continuous_snd) (continuous_fst.comp continuous_snd)).inter
      (isClosed_le continuous_const (continuous_fst.dist (continuous_fst.comp continuous_snd)))
  set W : Set (S2 × S2 × S2) :=
    ⋃ m : Fin 3, {p | P1cptNGood (pt m) p ∧ ‖p1cptNA (pt m) p‖ < r}
  have hWo : IsOpen W := isOpen_iUnion fun m => by
    have hO := (p1cpt_N_continuousOn_A (pt m)).isOpen_inter_preimage (p1cpt_N_isOpen (pt m))
      (isOpen_ball (x := (0 : ℂ)) (ε := r))
    convert hO using 1
    exact Set.ext fun p => ⟨fun h => ⟨h.1, mem_ball_zero_iff.2 h.2⟩,
      fun h => ⟨h.1, mem_ball_zero_iff.1 h.2⟩⟩
  have hKW : K ⊆ W := by
    rintro ⟨k, q, q'⟩ ⟨hq, hk⟩
    change q' = q at hq
    subst hq
    change δ ≤ dist k q' at hk
    have hkq : k ≠ q' := fun e => by rw [e, dist_self] at hk; linarith
    obtain ⟨m, hm1, hm2⟩ := p1cpt_anchor_exists k q'
    have hC : (k, pt m, q') ∈ p1Conf3 := ⟨Ne.symm hm1, hkq, hm2⟩
    exact mem_iUnion.2 ⟨m, (p1cpt_N_nhds hC hr).2⟩
  obtain ⟨ε, hε, hth⟩ := hKc.isCompact.exists_thickening_subset_open hWo hKW
  refine ⟨ε, hε, fun p hp hpk => ?_⟩
  have hpK : ((p.1, p.2.1, p.2.1) : S2 × S2 × S2) ∈ K := ⟨rfl, hpk⟩
  have hd : dist p (p.1, p.2.1, p.2.1) < ε := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, dist_comm]
    simpa using hp
  have := hth (Metric.mem_thickening_iff.2 ⟨_, hpK, hd⟩)
  exact mem_iUnion.1 this

/-- **`p1cpt_end_cases`**: for `δ, r > 0` there is `0 < ε ≤ δ` such that every `p ∈ (S²)³` has
all pairwise distances `≥ ε` (the smooth chart), or, for a stratum `s`, its configuration
`p1cptNP s p` lies in the domain of the inversion on `N_s` with `|a| < r` for one of the
anchors `e_m`, or all pairwise distances are `< 2δ`. -/
theorem p1cpt_end_cases {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    ∃ ε > 0, ε ≤ δ ∧ ∀ p : S2 × S2 × S2,
      (∀ i j : Fin 3, i ≠ j → ε ≤ dist (p1cptV p i) (p1cptV p j)) ∨
      (∃ s m : Fin 3, P1cptNGood (pt m) (p1cptNP s p) ∧ ‖p1cptNA (pt m) (p1cptNP s p)‖ < r) ∨
      (∀ i j : Fin 3, dist (p1cptV p i) (p1cptV p j) < 2 * δ) := by
  obtain ⟨ε, hε, hcov⟩ := p1cpt_N_cover hδ hr
  refine ⟨min ε δ, lt_min hε hδ, min_le_right _ _, fun p => ?_⟩
  rcases p1cpt_end_cases_metric (min_le_right ε δ) p with h | ⟨s, h1, h2⟩ | h
  · exact Or.inl h
  · obtain ⟨m, hm⟩ := hcov _ (h1.trans_le (min_le_left _ _)) h2
    exact Or.inr (Or.inl ⟨s, m, hm⟩)
  · exact Or.inr (Or.inr h)

/-! ## 4. The charts at `D₁₂₃` cover a neighbourhood of the small diagonal -/

lemma p1cpt_isOpen_ne_neg (s : S2 × S2) {f : S2 × S2 × S2 → S2} (hf : Continuous f) :
    IsOpen {p : S2 × S2 × S2 | p1cptTx s p ∈ p1Conf3 ∧ f p ≠ p1cfMob (p1cptTx s p) (-pt 2)} := by
  refine isOpen_iff_forall_mem_open.2 fun p hp => ?_
  have hx : IsOpen {p : S2 × S2 × S2 | p1cptTx s p ∈ p1Conf3} :=
    p1Conf3.isOpen.preimage (p1cpt_T_continuous_x s)
  have hcont : ContinuousAt (fun p' => p1cfMob (p1cptTx s p') (-pt 2)) p :=
    ContinuousAt.comp (g := fun q : (S2 × S2 × S2) × S2 => p1cfMob q.1 q.2)
      (f := fun p' => ((p1cptTx s p', -pt 2) : (S2 × S2 × S2) × S2))
      (p1cf_continuousAt_mob hp.1 _)
      ((p1cpt_T_continuous_x s).prodMk continuous_const).continuousAt
  have hev := p1cpt_eventually_ne hf.continuousAt hcont hp.2
  obtain ⟨U, hU, hUo, hpU⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem (hx.mem_nhds hp.1) hev)
  exact ⟨U, fun p' hp' => hU hp', hUo, hpU⟩

/-- The open set where the inversion on `T_λ` applies except for the conditions `p₀, p₂ ≠ p₁`,
with `|a| < r`. -/
def P1cptTPre (s : S2 × S2) (l : ℂ) (r : ℝ) (p : S2 × S2 × S2) : Prop :=
  (p1cptTx s p ∈ p1Conf3 ∧ p.1 ≠ p1cfMob (p1cptTx s p) (-pt 2)) ∧
    (p1cptTx s p ∈ p1Conf3 ∧ p.2.2 ≠ p1cfMob (p1cptTx s p) (-pt 2)) ∧
    ‖p1cptTc s l p‖ < nodeDef212_r0 ∧ ‖nodeDef212_ccInv (p1cptTc s l p)‖ < r

lemma p1cpt_T_pre_isOpen (s : S2 × S2) (l : ℂ) (r : ℝ) :
    IsOpen {p : S2 × S2 × S2 | P1cptTPre s l r p} := by
  have hA := (p1cpt_isOpen_ne_neg s continuous_fst).inter
    (p1cpt_isOpen_ne_neg s (continuous_snd.comp continuous_snd))
  have hcont : ContinuousOn (p1cptTc s l)
      ({p : S2 × S2 × S2 | p1cptTx s p ∈ p1Conf3 ∧ p.1 ≠ p1cfMob (p1cptTx s p) (-pt 2)} ∩
        {p | p1cptTx s p ∈ p1Conf3 ∧ p.2.2 ≠ p1cfMob (p1cptTx s p) (-pt 2)}) := fun p hp =>
    (continuousAt_const.mul
      (p1cpt_T_continuousAt_u hp.1.1 continuous_fst hp.1.2)).continuousWithinAt
  have hB : IsOpen {w : ℂ | ‖w‖ < nodeDef212_r0 ∧ ‖nodeDef212_ccInv w‖ < r} := by
    have := p1cpt_continuousOn_ccInv.isOpen_inter_preimage isOpen_ball
      (isOpen_ball (x := (0 : ℂ)) (ε := r))
    convert this using 1
    exact Set.ext fun w => ⟨fun h => ⟨mem_ball_zero_iff.2 h.1, mem_ball_zero_iff.2 h.2⟩,
      fun h => ⟨mem_ball_zero_iff.1 h.1, mem_ball_zero_iff.1 h.2⟩⟩
  have hC := hcont.isOpen_inter_preimage hA hB
  convert hC using 1
  exact Set.ext fun p => ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

/-- At a point `(q, q, q)` of the diagonal with anchors `s, s' ≠ q` distinct, the conditions
hold with `c = 0`, `a = 0`. -/
lemma p1cpt_T_pre_diag {s : S2 × S2} (l : ℂ) {r : ℝ} (hr : 0 < r) {q : S2}
    (hx : (s.1, s.2, q) ∈ p1Conf3) : P1cptTPre s l r (q, q, q) := by
  have hx' : p1cptTx s (q, q, q) ∈ p1Conf3 := hx
  have hn : q ≠ p1cfMob (p1cptTx s (q, q, q)) (-pt 2) := by
    intro e
    have h2 := (p1cpt_mob_pt _ hx').2.2
    exact pt_ne_neg 2 (p1cpt_mob_injective hx' (h2.trans e))
  have hc : p1cptTc s l (q, q, q) = 0 := by
    have h2 := (p1cpt_mob_pt _ hx').2.2
    have : p1cfMobInv (p1cptTx s (q, q, q)) q = pt 2 := by
      rw [← p1cpt_mobInv_eq hx' (pt 2), h2]; rfl
    rw [p1cptTc, p1cptTu, this, p1cf_chi_pt2, mul_zero]
  refine ⟨⟨hx', hn⟩, ⟨hx', hn⟩, ?_, ?_⟩
  · rw [hc, norm_zero]; exact nodeDef212_r0_pos
  · rw [hc, p1cpt_ccInv_zero, norm_zero]; exact hr

/-- **`p1cpt_T_cover`**: for `r > 0` and `λ` there is `ε > 0` such that every `p` with all
pairwise distances `< ε` and `p₀ ≠ p₁`, `p₂ ≠ p₁` lies in the domain `P1cptTGood (e_i, e_j) λ`
of the inversion on `T_λ` with `|a| < r`, for anchors `i ≠ j`. -/
theorem p1cpt_T_cover (l : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ p : S2 × S2 × S2, dist p.1 p.2.1 < ε → dist p.1 p.2.2 < ε →
      p.1 ≠ p.2.1 → p.2.2 ≠ p.2.1 →
      ∃ i j : Fin 3, i ≠ j ∧ P1cptTGood (pt i, pt j) l p ∧ ‖p1cptTA (pt i, pt j) l p‖ < r := by
  set K : Set (S2 × S2 × S2) := {p | p.2.1 = p.1 ∧ p.2.2 = p.1}
  have hKc : IsClosed K :=
    (isClosed_eq (continuous_fst.comp continuous_snd) continuous_fst).inter
      (isClosed_eq (continuous_snd.comp continuous_snd) continuous_fst)
  set W : Set (S2 × S2 × S2) :=
    ⋃ ij : {ij : Fin 3 × Fin 3 // ij.1 ≠ ij.2}, {p | P1cptTPre (pt ij.1.1, pt ij.1.2) l r p}
  have hWo : IsOpen W := isOpen_iUnion fun ij => p1cpt_T_pre_isOpen _ l r
  have hKW : K ⊆ W := by
    intro p ⟨h1, h2⟩
    have hp : p = (p.1, p.1, p.1) := Prod.ext rfl (Prod.ext h1 h2)
    rw [hp]
    obtain ⟨i, j, hij, hi, hj⟩ := p1cpt_anchor2_exists p.1
    have hx : ((pt i, pt j).1, (pt i, pt j).2, p.1) ∈ p1Conf3 :=
      ⟨fun e => hij (pt_injective e), hi, hj⟩
    exact mem_iUnion.2 ⟨⟨(i, j), hij⟩, p1cpt_T_pre_diag l hr hx⟩
  obtain ⟨ε, hε, hth⟩ := hKc.isCompact.exists_thickening_subset_open hWo hKW
  refine ⟨ε, hε, fun p h1 h2 h10 h21 => ?_⟩
  have hpK : ((p.1, p.1, p.1) : S2 × S2 × S2) ∈ K := ⟨rfl, rfl⟩
  have hd : dist p (p.1, p.1, p.1) < ε := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_comm p.2.1, dist_comm p.2.2]
    simp only [max_lt_iff]
    exact ⟨hε, h1, h2⟩
  obtain ⟨⟨⟨i, j⟩, hij⟩, hp⟩ := mem_iUnion.1 (hth (Metric.mem_thickening_iff.2 ⟨_, hpK, hd⟩))
  obtain ⟨⟨hx, hn1⟩, ⟨-, hn2⟩, hc, ha⟩ := hp
  exact ⟨i, j, hij, ⟨hx, h10, h21, hn1, hn2, hc⟩, ha⟩

/-! ## 5. The ghost cross-ratio: the region of `T` and the three ends -/

/-- **The `κ` case split** (`p1cpt_kappa_cases`): `κ` lies in the region
`ρ ≤ |κ| ≤ ρ⁻¹`, `|κ - 1| ≥ ρ`, or near `0`, near `∞`, or near `1`. -/
theorem p1cpt_kappa_cases (ρ : ℝ) (κ : ℂ) :
    (ρ ≤ ‖κ‖ ∧ ‖κ‖ ≤ ρ⁻¹ ∧ ρ ≤ ‖κ - 1‖) ∨ ‖κ‖ < ρ ∨ ρ⁻¹ < ‖κ‖ ∨ ‖κ - 1‖ < ρ := by
  by_cases h1 : ‖κ‖ < ρ
  · exact Or.inr (Or.inl h1)
  by_cases h2 : ρ⁻¹ < ‖κ‖
  · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : ‖κ - 1‖ < ρ
  · exact Or.inr (Or.inr (Or.inr h3))
  exact Or.inl ⟨not_lt.1 h1, not_lt.1 h2, not_lt.1 h3⟩

/-- **The region of `T` is compact.** -/
theorem p1cpt_kappa_region_compact (ρ : ℝ) :
    IsCompact {κ : ℂ | ρ ≤ ‖κ‖ ∧ ‖κ‖ ≤ ρ⁻¹ ∧ ρ ≤ ‖κ - 1‖} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := ρ⁻¹)).subset fun κ hκ => ?_
    rw [mem_closedBall_zero_iff]; exact hκ.2.1

/-- **The region lies in `Λ₁`** for `ρ > e^{-2π}`: the chart `T_1` takes every `κ` of it. -/
theorem p1cpt_kappa_region_lam {ρ : ℝ} (hρ : Real.exp (-2 * Real.pi) < ρ) {κ : ℂ}
    (hκ : ρ ≤ ‖κ‖ ∧ ‖κ‖ ≤ ρ⁻¹ ∧ ρ ≤ ‖κ - 1‖) : P1TripLam 1 κ := by
  have hρ0 : 0 < ρ := (Real.exp_pos _).trans hρ
  refine p1tco_lam_one (fun e => ?_) (hρ.trans_le hκ.1)
  have := hκ.2.2; rw [e, sub_self, norm_zero] at this; linarith

/-- **Witness**: for `ρ = 1/2`, `κ = -1` lies in the region. -/
theorem p1cpt_kappa_region_witness :
    (1 / 2 : ℝ) ≤ ‖(-1 : ℂ)‖ ∧ ‖(-1 : ℂ)‖ ≤ (1 / 2 : ℝ)⁻¹ ∧ (1 / 2 : ℝ) ≤ ‖(-1 : ℂ) - 1‖ := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [show (-1 : ℂ) - 1 = -2 by ring, norm_neg]; norm_num

end GWMemoir
