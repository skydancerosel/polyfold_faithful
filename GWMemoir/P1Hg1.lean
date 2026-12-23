import GWMemoir.P1Hf6
import GWMemoir.P1TripOne

/-!
# The charts at a twisted triple point: Möbius maps with one fixed point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and
Proposition 3.12, for a main sphere of degree one which carries only the node `e₂`, and a ghost
sphere with the node and the three marked points `χ⁻¹(l), -e₂, χ⁻¹(lκ)`.  The main sphere has two
slice points `e₀`, `e₁`.

* `p1hgU A a y = M_{C_a(y)}(y)`: the twist of the glued sphere applied to the identity; the
  glued maps of the chart are close to it.  `p1hg_U_far`, `p1hg_U_node`: its limits for `a → 0`,
  at a point away from the node, and at the node, where it is the value of the centre on the ghost
  sphere at the limit of the partner points `Θ_a(y)`.
* **`p1hg_exists_sep0`**: a Möbius map with `m(e₂) = e₂` which almost preserves a map `v` of area
  `∫ ω` moves `e₀` and `e₁` little.
* **`p1hg_exists_sep`**: the same for the glued maps `p1hgU A a`, `p1hgU A a'` and a Möbius map
  which
  carries the three marked points `e₂, χ⁻¹(c/l), χ⁻¹(c/(lκ))` of one glued sphere to those of
  another; the coordinates `κ`, `κ'` vary in a closed disc.
* **`p1hg_exists_sig`**: a slice point `q` is determined by the value of the map, for small sections
  which vanish at `q`.
* `p1hg_exists_lam`: every `κ ∉ {0, 1}` is the centre of a closed disc in some `Λ_l`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "𝕊" => p1jcSph jStd

/-! ## 1. Möbius maps with the fixed point `e₂` -/

section Lim

variable {v : S2 → S2} (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v)
  (hA : (𝕊).area omS2 v (pt 0) = p1soA) {l : Ultrafilter ℕ}

include hv hA in
/-- **A sequence of Möbius maps with `m(e₂) = e₂` along which `v` is preserved in the limit does not
move `e₀` or `e₁` by a fixed amount.**  The hypothesis `hd` treats the sequences which converge to
`e₂` away from `e₂`. -/
theorem p1hg_no_seq {ε : ℝ} (hε : 0 < ε) {m : ℕ → HolAutS2} (hm2 : ∀ n, (m n).φ (pt 2) = pt 2)
    (hm : ∀ n, ε < dist ((m n).φ (pt 0)) (pt 0) ∨ ε < dist ((m n).φ (pt 1)) (pt 1))
    (key : ∀ (y : ℕ → S2) (z w : S2), Tendsto y l (𝓝 z) → z ≠ pt 2 →
      Tendsto (fun n => (m n).φ (y n)) l (𝓝 w) → w ≠ pt 2 → v w = v z)
    (hd : (∀ z, z ≠ pt 2 → Tendsto (fun n => (m n).φ z) l (𝓝 (pt 2))) →
      ∃ c, ∀ z, z ≠ pt 2 → v z = c) : False := by
  have hcst : ∀ c, ¬ ∀ z, z ≠ pt 2 → v z = c := fun c h =>
    p1hf_not_const hA c fun z =>
      p1pq_const_of hv.continuous {pt 2} (fun z hz => h z (by simpa using hz)) z
  have h2 : Tendsto (fun n => (m n).φ (pt 2)) l (𝓝 (pt 2)) := by
    simp only [hm2]; exact tendsto_const_nhds
  rcases p1pq_dich l m with ⟨φ, hφ⟩ | ⟨a, b, hab⟩
  · have f2 : φ.φ (pt 2) = pt 2 := tendsto_nhds_unique (hφ _ _ tendsto_const_nhds) h2
    have hid := p1hf_mob_id hv hA φ (fun y => by
      by_cases hy : y = pt 2
      · rw [hy, f2]
      · exact key _ y _ tendsto_const_nhds hy (hφ _ _ tendsto_const_nhds) fun e =>
          hy (p1prop_aut_injective φ (e.trans f2.symm))) f2
    have e1 : ∀ p : S2, ∀ᶠ n in (l : Filter ℕ), dist ((m n).φ p) p < ε := fun p => by
      have h3 : Tendsto (fun n => dist ((m n).φ p) p) l (𝓝 (dist (φ.φ p) p)) :=
        (hφ _ _ tendsto_const_nhds).dist tendsto_const_nhds
      rw [hid, dist_self] at h3
      exact h3.eventually (gt_mem_nhds hε)
    obtain ⟨n, h3, h4⟩ := ((e1 (pt 0)).and (e1 (pt 1))).exists
    rcases hm n with h | h
    · exact absurd h3 (not_lt.2 h.le)
    · exact absurd h4 (not_lt.2 h.le)
  · by_cases ha : a = pt 2
    · subst ha
      by_cases hb : b = pt 2
      · subst hb
        obtain ⟨c, hc⟩ := hd fun z hz => hab _ _ tendsto_const_nhds hz
        exact hcst c hc
      · exact hcst (v b) fun z hz =>
          (key _ z _ tendsto_const_nhds hz (hab _ _ tendsto_const_nhds hz) hb).symm
    · have hb : b = pt 2 := tendsto_nhds_unique (hab _ _ tendsto_const_nhds (Ne.symm ha)) h2
      subst hb
      have hs := hab.symm
      refine hcst (v a) fun z hz => ?_
      have h3 : Tendsto (fun n => (m n).ψ z) l (𝓝 a) := hs _ _ tendsto_const_nhds hz
      refine key _ _ z h3 ha ?_ hz
      simp only [HolAutS2.right]
      exact tendsto_const_nhds

include hv hA in
/-- **Separation on the nodal domain**: a Möbius map with `m(e₂) = e₂` which moves `e₀` or `e₁` by
more than `ε` changes `v` by at least `2τ` at some point. -/
theorem p1hg_exists_sep0 {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ m : HolAutS2, m.φ (pt 2) = pt 2 →
      (ε < dist (m.φ (pt 0)) (pt 0) ∨ ε < dist (m.φ (pt 1)) (pt 1)) →
      ∃ z, 2 * τ ≤ dist (v (m.φ z)) (v z) := by
  by_contra hcon
  push Not at hcon
  choose m hm2 hm hd using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have key : ∀ (y : ℕ → S2) (z w : S2), Tendsto y l (𝓝 z) →
      Tendsto (fun n => (m n).φ (y n)) l (𝓝 w) → v w = v z := by
    intro y z w hy hw
    have e2 : Tendsto (fun n => dist (v ((m n).φ (y n))) (v (y n))) l (𝓝 (dist (v w) (v z))) :=
      ((hv.continuous.tendsto w).comp hw).dist ((hv.continuous.tendsto z).comp hy)
    have e3 : dist (v w) (v z) ≤ 2 * 0 :=
      le_of_tendsto_of_tendsto e2 (ht.const_mul 2) (Eventually.of_forall fun n => (hd n _).le)
    exact dist_le_zero.1 (by simpa using e3)
  exact p1hg_no_seq hv hA hε hm2 hm (fun y z w hy _ hw _ => key y z w hy hw) fun h =>
    ⟨v (pt 2), fun z hz => (key _ z _ tendsto_const_nhds (h z hz)).symm⟩

end Lim

/-! ## 2. The twist of the glued sphere applied to the identity -/

section Glued

/-- **The twist of the glued sphere applied to the identity.** -/
def p1hgU (A : P1hdTw twoSpheres) (a : ℂ) (y : S2) : S2 := p1Mob (p1hfC A a y) y

lemma p1hg_theta_theta (a : ℂ) (y : S2) : p1cgTheta a (p1cgTheta a y) = y :=
  (p1cgTheta_Sc a (gwIso_R y)).trans (gwIso_R_R y)

lemma p1hg_theta_neg (a : ℂ) : p1cgTheta a (-pt 2) = pt 2 := by
  rw [← p1cgTheta_pt2 a, p1hg_theta_theta]

variable {A : P1hdTw twoSpheres} {l : Ultrafilter ℕ} {a : ℕ → ℂ}

lemma p1hg_V_cont_inl (A : P1hdTw twoSpheres) : Continuous fun y : S2 => p1hfV A (Sum.inl y) :=
  (p1hfV_smooth A).continuous.comp continuous_inl

lemma p1hg_V_cont_inr (A : P1hdTw twoSpheres) : Continuous fun y : S2 => p1hfV A (Sum.inr y) :=
  (p1hfV_smooth A).continuous.comp continuous_inr

/-- Partner points of a sequence which stays away from the node tend to the node. -/
lemma p1hg_theta_tendsto (ha0 : ∀ n, a n ≠ 0) (ha : Tendsto a l (𝓝 0)) {z : S2} (hz : z ≠ pt 2) :
    Tendsto (fun n => p1cgTheta (a n) z) l (𝓝 (pt 2)) := by
  by_cases hz' : z = -pt 2
  · subst hz'
    simp only [p1hg_theta_neg]
    exact tendsto_const_nhds
  · have h0 : nodeU_chart z ≠ 0 := fun h => hz ((nodeSa_chi_eq_zero_iff hz').1 h)
    have h1 := p1pq_chi_symm_tendsto ((p1hf_c_tendsto ha0 ha).div_const (nodeU_chart z))
    rw [zero_div, nodeSa_chi_symm_zero] at h1
    exact h1.congr fun n => (p1cgTheta_of (a n) hz' h0).symm

/-- **Away from the node the limit is the centre on the main sphere.** -/
theorem p1hg_U_far (ha0 : ∀ n, a n ≠ 0) (ha : Tendsto a l (𝓝 0)) {y : ℕ → S2} {z : S2}
    (hy : Tendsto y l (𝓝 z)) (hz : z ≠ pt 2) :
    Tendsto (fun n => p1hgU A (a n) (y n)) l (𝓝 (p1hfV A (Sum.inl z))) := by
  obtain ⟨c, hc, h⟩ := p1hf_far_nhds hz
  have hc0 : Tendsto (fun n => ‖nodeSa_c (a n)‖) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.1 (p1hf_c_tendsto ha0 ha)
  refine (((p1hg_V_cont_inl A).tendsto z).comp hy).congr' ?_
  filter_upwards [hy.eventually h, hc0.eventually (gt_mem_nhds (show 0 < c ^ 2 by positivity))]
    with n h1 h2
  have e : p1hfC A (a n) (y n) = A.c (Sum.inl (y n)) :=
    if_pos (h1.imp id fun h3 => h2.le.trans (pow_le_pow_left₀ hc.le h3 2))
  change p1hfV A (Sum.inl (y n)) = p1Mob _ _
  rw [e]; rfl

/-- A continuous family of Möbius maps along convergent sequences. -/
lemma p1hg_mob_tendsto {c : S2 → p1Conf3} (hc : Continuous c) {x y : ℕ → S2} {x₀ y₀ : S2}
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun n => p1Mob (c (x n)) (y n)) l (𝓝 (p1Mob (c x₀) y₀)) := by
  have h0 : Continuous (fun q : p1Conf3 × S2 => p1Mob q.1 q.2) := contMDiff_p1Mob.continuous
  have h2 : Tendsto (fun n => c (x n)) l (𝓝 (c x₀)) := (hc.tendsto x₀).comp hx
  have h3 := (h0.tendsto (c x₀, y₀)).comp (h2.prodMk_nhds hy)
  exact h3

/-- **At the node the limit is the centre on the ghost sphere** at the limit of the partner
points. -/
theorem p1hg_U_node {y : ℕ → S2} {w : S2} (hy : Tendsto y l (𝓝 (pt 2)))
    (hw : Tendsto (fun n => p1cgTheta (a n) (y n)) l (𝓝 w)) :
    Tendsto (fun n => p1hgU A (a n) (y n)) l (𝓝 (p1hfV A (Sum.inr w))) := by
  have hne : ∀ᶠ n in (l : Filter ℕ), y n ≠ -pt 2 :=
    hy.eventually (isOpen_ne.mem_nhds nodeSa_pt2_ne_neg)
  have hχ : Tendsto (fun n => nodeU_chart (y n)) l (𝓝 0) := by
    have h1 : ContinuousAt nodeU_chart (pt 2 : S2) :=
      nodeU_chart.continuousAt ((nodeSa_mem_chi_source_iff _).2 nodeSa_pt2_ne_neg)
    have h2 := h1.tendsto.comp hy
    rwa [(nodeSa_chi_eq_zero_iff nodeSa_pt2_ne_neg).2 rfl] at h2
  rcases Ultrafilter.em l (fun n => ‖nodeSa_c (a n)‖ ≤ ‖nodeU_chart (y n)‖ ^ 2) with h | h
  · have hw2 : w = pt 2 := by
      have h1 : Tendsto (fun n => nodeU_chart (p1cgTheta (a n) (y n))) l (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.1 hχ)
        filter_upwards [h, hne] with n h1 h2
        have hc0 : 0 < ‖nodeSa_c (a n)‖ := norm_pos_iff.2 (nodeSa_c_ne_zero _)
        have hpos : 0 < ‖nodeU_chart (y n)‖ := by
          refine lt_of_le_of_ne (norm_nonneg _) fun h' => ?_
          rw [← h'] at h1; norm_num at h1; exact absurd h1 (nodeSa_c_ne_zero _)
        rw [p1hf_norm_theta (norm_pos_iff.1 hpos) h2, div_le_iff₀ hpos]
        nlinarith
      have h2 := p1pq_chi_symm_tendsto h1
      rw [nodeSa_chi_symm_zero] at h2
      refine tendsto_nhds_unique hw (h2.congr' ?_)
      filter_upwards [h, hne] with n h1 h2
      refine nodeSa_chi_symm_chi (p1hf_theta_ne (fun h' => ?_) h2)
      rw [h', norm_zero] at h1; norm_num at h1; exact absurd h1 (nodeSa_c_ne_zero _)
    subst hw2
    have h1 := p1hg_mob_tendsto (p1hf_smooth_inl A).continuous hy hy
    have e : p1hfV A (Sum.inr (pt 2)) = p1hfV A (Sum.inl (pt 2)) :=
      (A.act_node p1hf_node_mem (u := p1NFold) rfl).symm
    rw [e]
    refine h1.congr' ?_
    filter_upwards [h] with n h1
    exact congrArg (fun q => p1Mob q (y n)) (if_pos (Or.inr h1)).symm
  · refine (p1hg_mob_tendsto (p1hf_smooth_inr A).continuous hw hy).congr' ?_
    filter_upwards [h, hne] with n h1 h2
    exact congrArg (fun q => p1Mob q (y n)) (if_neg (not_or.2 ⟨h2, h1⟩)).symm

/-- **Separation on the glued domains**: a Möbius map with `m(e₂) = e₂` which carries the marked
points `χ⁻¹(c/l)`, `χ⁻¹(c/(lκ))` of one glued sphere to those of another and moves `e₀` or `e₁` by
more than `ε` changes the glued centre by at least `2τ` at some point, if both gluing parameters are
small. -/ theorem p1hg_exists_sep
    (hA : (𝕊).area omS2 (fun z : S2 => p1hfV A (Sum.inl z)) (pt 0) = p1soA) {lam κ₀ : ℂ} {t : ℝ}
    (hlam : ∀ κ ∈ closedBall κ₀ t, P1TripLam lam κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ a a' : ℂ, a ≠ 0 → ‖a‖ < τ → a' ≠ 0 → ‖a'‖ < τ →
      ∀ κ ∈ closedBall κ₀ t, ∀ κ' ∈ closedBall κ₀ t, ∀ m : HolAutS2, m.φ (pt 2) = pt 2 →
      m.φ (nodeU_chart.symm (nodeSa_c a / lam)) = nodeU_chart.symm (nodeSa_c a' / lam) →
      m.φ (nodeU_chart.symm (nodeSa_c a / (lam * κ))) =
        nodeU_chart.symm (nodeSa_c a' / (lam * κ')) →
      (ε < dist (m.φ (pt 0)) (pt 0) ∨ ε < dist (m.φ (pt 1)) (pt 1)) →
      ∃ z, 2 * τ ≤ dist (p1hgU A a' (m.φ z)) (p1hgU A a z) := by
  by_contra hcon
  push Not at hcon
  choose a a' ha0 ha ha0' ha' κ hκ κ' hκ' m hm2 e1 e2 hm hd using fun n : ℕ =>
    hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have hat : Tendsto a l (𝓝 0) := squeeze_zero_norm (fun n => (ha n).le) ht
  have hat' : Tendsto a' l (𝓝 0) := squeeze_zero_norm (fun n => (ha' n).le) ht
  have hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun z : S2 => p1hfV A (Sum.inl z) := fun z =>
    contMDiffAt_inl_iff.1 (p1hfV_smooth A (Sum.inl z))
  -- equal limits
  have key : ∀ (y : ℕ → S2) {p q : S2}, Tendsto (fun n => p1hgU A (a n) (y n)) l (𝓝 p) →
      Tendsto (fun n => p1hgU A (a' n) ((m n).φ (y n))) l (𝓝 q) → q = p := fun y p q hp hq => by
    have e3 : dist q p ≤ 2 * 0 := le_of_tendsto_of_tendsto (hq.dist hp) (ht.const_mul 2)
      (Eventually.of_forall fun n => (hd n _).le)
    exact dist_le_zero.1 (by simpa using e3)
  refine p1hg_no_seq hv hA hε (l := l) hm2 hm (fun y z w hy hz hw hw2 =>
    key y (p1hg_U_far ha0 hat hy hz) (p1hg_U_far ha0' hat' hw hw2)) fun hdeg => ?_
  -- the maps of the ghost sphere
  obtain ⟨κ₁, hκ₁, hl1⟩ := p1pq_lim_of_mem (l := l) (isCompact_closedBall κ₀ t) hκ
  obtain ⟨κ₂, hκ₂, hl2⟩ := p1pq_lim_of_mem (l := l) (isCompact_closedBall κ₀ t) hκ'
  have hl0 : lam ≠ 0 := p1tco_lam_ne_zero (hlam _ hκ₁)
  let g : ℕ → HolAutS2 := fun n =>
    p1MAutComp (p1pqThAut (a n)) (p1MAutComp (m n) (p1pqThAut (a' n)))
  have hg : ∀ n y, (g n).φ y = p1cgTheta (a' n) ((m n).φ (p1cgTheta (a n) y)) := fun n y => rfl
  have hinj : ∀ {κ : ℂ}, P1TripLam lam κ → Injective (![-pt 2, nodeU_chart.symm lam,
      nodeU_chart.symm (lam * κ)] : Fin 3 → S2) := fun h =>
    p1so_inj3 (nodeSa_chi_symm_ne _).symm (nodeSa_chi_symm_ne _).symm
      (p1td_ghost_ne hl0 h.2.1)
  have hdd : ∀ (b : ℂ) {w : ℂ}, w ≠ 0 →
      p1cgTheta b (nodeU_chart.symm (nodeSa_c b / w)) = nodeU_chart.symm w := fun b w hw => by
    rw [← p1cgTheta_chi b hw, p1hg_theta_theta]
  obtain ⟨φ, hφ, -⟩ := p1pq_cv_three (Φ := g) (l := l)
    (x := fun n => ![-pt 2, nodeU_chart.symm lam, nodeU_chart.symm (lam * κ n)])
    (hinj (hlam _ hκ₁)) (hinj (hlam _ hκ₂))
    (fun i => by
      fin_cases i
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact p1pq_chi_symm_tendsto (hl1.const_mul lam))
    (fun i => by
      fin_cases i
      · refine tendsto_const_nhds.congr fun n => ?_
        change (-pt 2 : S2) = (g n).φ (-pt 2)
        rw [hg, p1hg_theta_neg, hm2, p1cgTheta_pt2]
      · refine tendsto_const_nhds.congr fun n => ?_
        change nodeU_chart.symm lam = (g n).φ (nodeU_chart.symm lam)
        rw [hg, p1cgTheta_chi _ hl0, e1, hdd _ hl0]
      · refine (p1pq_chi_symm_tendsto (hl2.const_mul lam)).congr fun n => ?_
        change nodeU_chart.symm (lam * κ' n) = (g n).φ (nodeU_chart.symm (lam * κ n))
        rw [hg, p1cgTheta_chi _ (mul_ne_zero hl0 (hlam _ (hκ n)).1), e2,
          hdd _ (mul_ne_zero hl0 (hlam _ (hκ' n)).1)])
  refine ⟨p1hfV A (Sum.inr (φ.φ (pt 2))), fun z hz => ?_⟩
  refine (key (fun _ => z) (p1hg_U_far ha0 hat tendsto_const_nhds hz)
    (p1hg_U_node (hdeg z hz) ?_)).symm
  refine (hφ _ _ (p1hg_theta_tendsto ha0 hat hz)).congr fun n => ?_
  rw [hg, p1hg_theta_theta]

end Glued

/-! ## 3. The modulus -/

/-- **Every `κ ∉ {0, 1}` is the centre of a closed disc in some `Λ_l`.** -/
theorem p1hg_exists_lam {κ : ℂ} (h0 : κ ≠ 0) (h1 : κ ≠ 1) :
    ∃ (l : ℂ) (t : ℝ), 0 < t ∧ ∀ κ' ∈ closedBall κ t, P1TripLam l κ' := by
  have hκp : 0 < ‖κ‖ := norm_pos_iff.2 h0
  set t : ℝ := 1 + ‖κ‖⁻¹ with ht
  have htp : 0 < t := by positivity
  have hln : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos htp]
  have hexp : Real.exp (-2 * Real.pi) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have hL : P1TripLam (t : ℂ) κ := by
    refine ⟨h0, h1, ?_, ?_⟩
    · rw [hln]; have : 0 < ‖κ‖⁻¹ := by positivity
      linarith
    · rw [norm_mul, hln, ht, add_mul, one_mul, inv_mul_cancel₀ hκp.ne']; linarith
  obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.1 (p1tco_isOpen_lam_slice (t : ℂ)) κ hL
  exact ⟨t, e / 2, half_pos he, fun κ' hκ' =>
    hb (closedBall_subset_ball (half_lt_self he) hκ')⟩

/-! ## 4. The value at a slice point -/

section Sig

local notation "ψm" => extChartAt 𝓘(ℝ, E2) (-(pt 2 : S2))

variable {T : P1hdTw twoSpheres} {q : S2} (hq : q ≠ pt 2)

include hq in
/-- The derivative of `p ↦ V(ψ⁻¹p)` at a point where `dV` is injective is injective. -/
lemma p1hg_diag_inj
    (hinj : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z)) q)) :
    ∃ L : E2 →L[ℝ] E3, HasFDerivAt (fun p : E2 => p1hfFc T (p, p)) L (ψm q) ∧ Injective L := by
  set x₁ : E2 := ψm q with hx₁
  have hx1 : (ψm).symm x₁ = q := p1ngA_symm_psi hq
  have hd : DifferentiableAt ℝ (fun p : E2 => p1hfFc T (p, p)) x₁ :=
    (((p1hfFc_smooth T).comp (contDiff_id.prodMk contDiff_id)).differentiable (by simp)) x₁
  refine ⟨_, hd.hasFDerivAt, ?_⟩
  have hv : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z)) q :=
    (contMDiffAt_inl_iff.1 (p1hfV_smooth T (Sum.inl q))).mdifferentiableAt (by simp)
  have hψ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm).symm x₁ :=
    (p1ngA_contMDiffAt_symm x₁).mdifferentiableAt (by simp)
  have hψ' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm) q :=
    (p1ngA_contMDiffAt_psi hq).mdifferentiableAt (by simp)
  have hco : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3)
      (p1hfV T (Sum.inl q)) :=
    ((contMDiff_coe_sphere (n := 2) (m := ∞)) _).mdifferentiableAt (by simp)
  have i1 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm).symm x₁) := by
    have hψ1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm) ((ψm).symm x₁) := by rw [hx1]; exact hψ'
    have e := mfderiv_comp x₁ hψ1 hψ
    have e' : (ψm) ∘ (ψm).symm = (id : E2 → E2) := funext p1ngA_psi_symm
    rw [e', mfderiv_id] at e
    intro a b hab
    have h1 := congrArg (fun L : E2 →L[ℝ] E2 => L a) e
    have h2 := congrArg (fun L : E2 →L[ℝ] E2 => L b) e
    exact h1.trans ((congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm) ((ψm).symm x₁)) hab).trans h2.symm)
  have hv1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z))
      ((ψm).symm x₁) := by rw [hx1]; exact hv
  have hco1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3)
      (((fun z : S2 => p1hfV T (Sum.inl z)) ∘ (ψm).symm) x₁) := by
    change MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3)
      (p1hfV T (Sum.inl ((ψm).symm x₁)))
    rw [hx1]; exact hco
  have i2 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z))
      ((ψm).symm x₁)) := by rw [hx1]; exact hinj
  have e1 := mfderiv_comp x₁ hv1 hψ
  have e2 := mfderiv_comp x₁ hco1 (hv1.comp x₁ hψ)
  have e3 : (Subtype.val : S2 → E3) ∘ ((fun z : S2 => p1hfV T (Sum.inl z)) ∘ (ψm).symm) =
      fun p : E2 => p1hfFc T (p, p) := rfl
  rw [e3, mfderiv_eq_fderiv] at e2
  intro a b hab
  have h1 := congrArg (fun L : E2 →L[ℝ] E3 => L a) e2
  have h2 := congrArg (fun L : E2 →L[ℝ] E3 => L b) e2
  have h3 := (h1.symm.trans hab).trans h2
  have h4 := mfderiv_coe_sphere_injective (n := 2) _ h3
  have h5 := congrArg (fun L : E2 →L[ℝ] E2 => L a) e1
  have h6 := congrArg (fun L : E2 →L[ℝ] E2 => L b) e1
  exact i1 (i2 ((h5.symm.trans h4).trans h6))

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

include hq in
/-- **A slice point is determined by the value**: for small sections `η` with `η(q) = 0` the map
`y ↦ M_{T(y)}(exp_{u₀}(η)(y))` takes the value `V(q)` near `q` only at `q`. -/
theorem p1hg_exists_sig (hq2 : ‖ψm q‖ ≤ 2) (hs0 : ∀ j, 0 ≤ A.s0 j)
    (hinj : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z)) q)) :
    ∃ ε > 0, ∃ r > 0, ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r →
      p1NEta hA δ h0 hmono hD x (Sum.inl q) = 0 → ∀ z : S2, dist z q ≤ ε →
      p1hfMap0 T (p1NEta hA δ h0 hmono hD x) (Sum.inl z) = p1hfV T (Sum.inl q) → z = q := by
  obtain ⟨L, hL, hLi⟩ := p1hg_diag_inj hq hinj
  set x₁ : E2 := ψm q with hx₁
  have hx1 : (ψm).symm x₁ = q := p1ngA_symm_psi hq
  obtain ⟨c, hc, hlow⟩ := p1hf_lower hL hLi
  obtain ⟨K, U, hU, hLip⟩ := ((p1hfFc_smooth T).contDiffAt (x := (x₁, x₁))).of_le
    (show (1 : WithTop ℕ∞) ≤ ∞ by simp) |>.exists_lipschitzOnWith
  obtain ⟨t, ht, htU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨t', ht', hlow'⟩ := Metric.eventually_nhds_iff.1 hlow
  have hK0 : (0 : ℝ) ≤ K := K.2
  set ε₁ : ℝ := min 1 (c / (2 * (K + 1))) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min one_pos (by positivity)
  have hKε : K * ε₁ < c := by
    have h1 : ε₁ ≤ c / (2 * (K + 1)) := min_le_right _ _
    have h2 : K * ε₁ ≤ K * (c / (2 * (K + 1))) := mul_le_mul_of_nonneg_left h1 hK0
    have h3 : K * (c / (2 * (K + 1))) < c := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  obtain ⟨r, hr, hfar⟩ := p1np_exists_far4 hA δ h0 hmono hs0 hε₁0
  have hcψ : ContinuousAt (ψm) q := (p1ngA_contMDiffAt_psi hq).continuousAt
  have hnb : ∀ᶠ z in 𝓝 q, dist (ψm z) x₁ < min (min (t / 2) t') 1 ∧ z ≠ pt 2 :=
    (hcψ.eventually (ball_mem_nhds _ (lt_min (lt_min (half_pos ht) ht') one_pos))).and
      (isOpen_ne.mem_nhds hq)
  obtain ⟨ε, hε, hεz⟩ := Metric.eventually_nhds_iff.1 hnb
  refine ⟨ε / 2, half_pos hε, r, hr, fun x hx hσ z hz hval => ?_⟩
  obtain ⟨hzd, hz2⟩ := hεz (hz.trans_lt (by linarith))
  obtain ⟨hcs, -, hrep, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  have hf := hfar _ x.1 hcs hrep hx
  set η := p1NEta hA δ h0 hmono hD x with hη
  set W : S2 → S2 := fun y : S2 => p1NPre p1NLoc η (Sum.inl y) with hW
  have hW1 : W q = q := p1nsg_pre_of_zero p1NLoc hσ
  set p : E2 := ψm z with hp
  have hpz : (ψm).symm p = z := p1ngA_symm_psi hz2
  have hd1 : ‖p - x₁‖ < min (min (t / 2) t') 1 := by rw [← dist_eq_norm]; exact hzd
  have hd2 := hd1.trans_le (min_le_right _ _)
  have hd3 := hd1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hd4 := hd1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hps : p ∈ closedBall (0 : E2) 4 := by
    rw [mem_closedBall_zero_iff]
    have := norm_le_norm_add_norm_sub' p x₁
    linarith
  have hx₁s : x₁ ∈ closedBall (0 : E2) 4 := by rw [mem_closedBall_zero_iff]; linarith
  have hV1 : p1ngV W x₁ = x₁ := by
    change ψm (W ((ψm).symm x₁)) = _
    rw [hx1, hW1]
  have hder : ∀ y ∈ closedBall (0 : E2) 4,
      HasFDerivWithinAt (fun y => p1ngV W y - y)
        (fderiv ℝ (p1ngV W) y - ContinuousLinearMap.id ℝ E2) (closedBall (0 : E2) 4) y :=
    fun y hy => (((hf y (mem_closedBall_zero_iff.1 hy)).2.2.1.hasFDerivAt).sub
      (hasFDerivAt_id y)).hasFDerivWithinAt
  have hbd : ∀ y ∈ closedBall (0 : E2) 4,
      ‖fderiv ℝ (p1ngV W) y - ContinuousLinearMap.id ℝ E2‖ ≤ ε₁ :=
    fun y hy => (hf y (mem_closedBall_zero_iff.1 hy)).2.2.2.le
  have hVL := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd
    (convex_closedBall (0 : E2) 4) hx₁s hps
  simp only [hV1, sub_self, sub_zero] at hVL
  have hWz : (ψm).symm (p1ngV W p) = W z := by
    change (ψm).symm (ψm (W ((ψm).symm p))) = _
    rw [hpz]
    refine p1ngA_symm_psi ?_
    have := (hf p (mem_closedBall_zero_iff.1 hps)).1
    rw [hpz] at this
    exact this
  have hF1 : p1hfFc T (p, p1ngV W p) = p1hfFc T (x₁, x₁) := by
    change (p1Mob (T.c (Sum.inl ((ψm).symm p))) ((ψm).symm (p1ngV W p)) : E3) =
      (p1Mob (T.c (Sum.inl ((ψm).symm x₁))) ((ψm).symm x₁) : E3)
    rw [hWz, hpz, hx1]
    exact congrArg Subtype.val hval
  have hε₁1 : ε₁ ≤ 1 := min_le_left _ _
  have hm1 : (p, p) ∈ U := htU (by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm]
    exact ⟨by linarith, by linarith⟩)
  have hm2 : (p, p1ngV W p) ∈ U := htU (by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    refine ⟨by linarith, ?_⟩
    have h1 : p1ngV W p - x₁ = (p1ngV W p - p) + (p - x₁) := by abel
    change ‖p1ngV W p - x₁‖ < t
    rw [h1]
    have h2 := norm_add_le (p1ngV W p - p) (p - x₁)
    nlinarith [norm_nonneg (p - x₁)])
  have h1 := hlow' (show dist p x₁ < t' by rw [dist_eq_norm]; exact hd4)
  have h2 := hLip.dist_le_mul _ hm1 _ hm2
  rw [hF1, dist_eq_norm, Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _),
    norm_sub_rev p] at h2
  have h3 : c * ‖p - x₁‖ ≤ K * ε₁ * ‖p - x₁‖ := by
    refine (h1.trans h2).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hVL hK0
  have h4 : ‖p - x₁‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖p - x₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    exact absurd (le_of_mul_le_mul_right h3 hpos) (not_le.2 hKε)
  have h5 : p = x₁ := sub_eq_zero.1 (norm_eq_zero.1 h4)
  rw [← hpz, h5, hx1]

/-- `‖ψ(e₀)‖ ≤ 2` in the chart `ψ` at `-e₂`. -/
lemma p1hg_norm_psi_pt0 : ‖ψm (pt 0 : S2)‖ ≤ 2 := by
  have h1 := p1ngA_norm_mul pt0_ne_pt2 (pt_ne_neg 0)
  have h2 := p1nsg_pt_pt0.2.2
  nlinarith [norm_nonneg (ψm (pt 0 : S2))]

end Sig

end GWMemoir
