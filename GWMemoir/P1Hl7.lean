import GWMemoir.P1Hl4
import GWMemoir.P1Hh4
import GWMemoir.P1Prop30

/-!
# The limits of the twisted glued maps on the chain of three spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 and Theorem 3.22 (p. 84),
for the maps `y ↦ M_{C₁₁(y)}(⊕_{a₂}⊕_{a₁} u(y))` of `GWMemoir.P1Hh1`, with one cut of the twist in
each neck.

* `p1hlTree`, `p1hlTwT1`, `p1hlTwT2`: a limit with components of maps `G_n` and families `C_n` which
  converge on the components and on the necks give the limit of `y ↦ M_{C_n(y)}(G_n(y))`;
* `p1hl_C11_neg`, `p1hl_C11_mid`, `p1hl_C11_end`, `p1hl_C11_fixed`: the limits of the families
  `C₁₁`;
* **`p1hl_cor_00`**, **`p1hl_cor_10`**, **`p1hl_cor_01`**, **`p1hl_cor_11`**: the limits of the
  twisted maps for `(a₁, a₂) → (0, 0)`, `(a, 0)`, `(0, b)`, `(a, b)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

variable {l : Ultrafilter ℕ}

/-! ## 1. Twists of limits with components -/

section Tw

variable {V : Type} {G : ℕ → S2 → S2} {w : ℕ → Fin 3 → S2}

open Classical in
/-- **The limit of `y ↦ M_{C_n(y)}(G_n(y))`** from the limit of `G_n`, for families `C_n` which
converge on the components and on the necks. -/
def p1hlTree (P : P1pqTree l V G w) (C : ℕ → S2 → p1Conf3) (CV : V → S2 → p1Conf3)
    (hCV : ∀ v, Continuous (CV v)) (FC : Finset p1Conf3)
    (hC : ∀ v (y : ℕ → S2) (z : S2), Tendsto (fun n => (P.c v n).φ (y n)) l (𝓝 z) → z ∉ P.N v →
      Tendsto (fun n => C n (y n)) l (𝓝 (CV v z)))
    (hN : ∀ y : ℕ → S2, (∀ v, ∃ z ∈ P.N v, Tendsto (fun n => (P.c v n).φ (y n)) l (𝓝 z)) →
      ∃ p ∈ FC, Tendsto (fun n => C n (y n)) l (𝓝 p)) :
    P1pqTree l V (fun n y => p1Mob (C n y) (G n y)) w where
  c := P.c
  N := P.N
  F := (FC ×ˢ P.F).image fun q => p1Mob q.1 q.2
  u := fun v z => p1Mob (CV v z) (P.u v z)
  cont := fun v => by
    have h : Continuous ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
        fun z => ((CV v z, P.u v z) : p1Conf3 × S2)) :=
      contMDiff_p1Mob.continuous.comp ((hCV v).prodMk (P.cont v))
    exact h
  conv := fun v y z hy hz => p1hl_mob_tendsto (hC v y z hy hz) (P.conv v y z hy hz)
  neck := fun y h => by
    obtain ⟨p, hp, h1⟩ := hN y h
    obtain ⟨f, hf, h2⟩ := P.neck y h
    exact ⟨p1Mob p f, Finset.mem_image.2 ⟨(p, f), Finset.mem_product.2 ⟨hp, hf⟩, rfl⟩,
      p1hl_mob_tendsto h1 h2⟩
  lim := P.lim
  marks := P.marks
  A := P.A
  nd := P.nd
  sep := P.sep

variable (C : ℕ → S2 → p1Conf3)

/-- **The twist of a limit with two components.** -/
def p1hlTwT1 (P : P1pqT1 l G w) (CV : Bool → S2 → p1Conf3) (hCV : ∀ v, Continuous (CV v))
    (FC : Finset p1Conf3)
    (hC : ∀ v (y : ℕ → S2) (z : S2), Tendsto (fun n => (P.P.c v n).φ (y n)) l (𝓝 z) →
      z ∉ P.P.N v → Tendsto (fun n => C n (y n)) l (𝓝 (CV v z)))
    (hN : ∀ y : ℕ → S2, (∀ v, ∃ z ∈ P.P.N v, Tendsto (fun n => (P.P.c v n).φ (y n)) l (𝓝 z)) →
      ∃ p ∈ FC, Tendsto (fun n => C n (y n)) l (𝓝 p))
    (hne : ∃ z z', p1Mob (CV false z) (P.P.u false z) ≠ p1Mob (CV false z') (P.P.u false z')) :
    P1pqT1 l (fun n y => p1Mob (C n y) (G n y)) w where
  P := p1hlTree P.P C CV hCV FC hC hN
  hA := P.hA
  hN := P.hN
  hnd := P.hnd
  inj := P.inj
  side := P.side
  ne := hne

/-- **The twist of a limit with three components.** -/
def p1hlTwT2 (P : P1pqT2 l G w) (CV : Fin 3 → S2 → p1Conf3) (hCV : ∀ v, Continuous (CV v))
    (FC : Finset p1Conf3)
    (hC : ∀ v (y : ℕ → S2) (z : S2), Tendsto (fun n => (P.P.c v n).φ (y n)) l (𝓝 z) →
      z ∉ P.P.N v → Tendsto (fun n => C n (y n)) l (𝓝 (CV v z)))
    (hN : ∀ y : ℕ → S2, (∀ v, ∃ z ∈ P.P.N v, Tendsto (fun n => (P.P.c v n).φ (y n)) l (𝓝 z)) →
      ∃ p ∈ FC, Tendsto (fun n => C n (y n)) l (𝓝 p))
    (hne : ∃ z z', p1Mob (CV 0 z) (P.P.u 0 z) ≠ p1Mob (CV 0 z') (P.P.u 0 z')) :
    P1pqT2 l (fun n y => p1Mob (C n y) (G n y)) w where
  P := p1hlTree P.P C CV hCV FC hC hN
  nC := P.nC
  s := P.s
  hA := P.hA
  hN0 := P.hN0
  hN1 := P.hN1
  hN2 := P.hN2
  hnd2 := P.hnd2
  hAC := P.hAC
  lim0 := P.lim0
  lim1s := P.lim1s
  lim1 := P.lim1
  lim2s := P.lim2s
  inj := P.inj
  ne := hne

end Tw

/-! ## 2. The families over `a₁, a₂ ≠ 0` -/

section Fam

variable {A : P1hdTw chain3.X} {ρ : ℝ} (hT : P1hhFlat A ρ) {a₁ a₂ : ℕ → ℂ}
  (ha0₁ : ∀ n, a₁ n ≠ 0) (hh₁ : ∀ n, ‖a₁ n‖ < 1 / 2)
  (hth₁ : ∀ n, Real.exp (-Real.pi * glLength (a₁ n)) ≤ ρ)
  (ha0₂ : ∀ n, a₂ n ≠ 0) (hh₂ : ∀ n, ‖a₂ n‖ < 1 / 2)
  (hth₂ : ∀ n, Real.exp (-Real.pi * glLength (a₂ n)) ≤ ρ)

include hT ha0₁ hh₁ hth₁ ha0₂ hh₂ hth₂ in
/-- Near `-e₂` the family is the one of the first neck. -/
lemma p1hl_C11_neg {y : ℕ → S2} (hy : Tendsto y l (𝓝 (-pt 2))) :
    ∀ᶠ n in (l : Filter ℕ), p1hhC11 A (a₁ n) (a₂ n) (y n) =
      p1hfC (p1hhT1 A) (a₁ n) (p1cgSc (a₁ n) (y n)) := by
  filter_upwards [hy.eventually ((p1hf_isOpen_far (1 / ρ)).mem_nhds (Or.inl rfl))] with n hn
  refine p1hhC11_main hT (hth₁ n) (p1hf_norm_c_lt_one (ha0₁ n) (hh₁ n)).le (hth₂ n)
    (hn.imp id fun h => le_trans ?_ (le_of_lt h))
  exact div_le_div_of_nonneg_right (p1hf_norm_c_lt_one (ha0₂ n) (hh₂ n)).le hT.pos.le

include hT ha0₁ hh₁ hth₁ ha0₂ hth₂ in
/-- For `a₂ → 0`, away from `e₂` the family is the one of the first neck. -/
lemma p1hl_C11_mid (ha₂ : Tendsto a₂ l (𝓝 0)) {y : ℕ → S2} {z : S2} (hy : Tendsto y l (𝓝 z))
    (hz : z ≠ pt 2) :
    ∀ᶠ n in (l : Filter ℕ), p1hhC11 A (a₁ n) (a₂ n) (y n) =
      p1hfC (p1hhT1 A) (a₁ n) (p1cgSc (a₁ n) (y n)) := by
  obtain ⟨r, hr, h⟩ := p1pq_nhds_far hz
  have h1 : Tendsto (fun n => ‖nodeSa_c (a₂ n)‖ / ρ) l (𝓝 0) := by
    simpa using (p1pq_c_zero ha0₂ ha₂).div_const ρ
  filter_upwards [hy.eventually h, h1.eventually (gt_mem_nhds hr)] with n hn hn'
  exact p1hhC11_main hT (hth₁ n) (p1hf_norm_c_lt_one (ha0₁ n) (hh₁ n)).le (hth₂ n)
    (hn.imp id fun h' => hn'.le.trans h')

include hT ha0₁ hh₁ hth₁ in
/-- Near `e₂` the family is the one of the last sphere. -/
lemma p1hl_C11_end {y : ℕ → S2} {z : S2} (hy : Tendsto y l (𝓝 z)) (hz : z ≠ -pt 2)
    (hz' : ‖nodeU_chart z‖ < ρ) :
    ∀ᶠ n in (l : Filter ℕ), p1hhC11 A (a₁ n) (a₂ n) (y n) =
      p1hhCmp A 2 (p1cgTheta (a₂ n) (y n)) := by
  filter_upwards [hy.eventually (p1pq_nhds_near hz hz')] with n hn
  exact p1hhC11_end hT (hth₁ n) (p1hf_norm_c_lt_one (ha0₁ n) (hh₁ n)).le hn.1 hn.2.le

omit hT in
lemma p1hl_cmp_tendsto (A : P1hdTw chain3.X) (v : Fin (chain3.k + 1)) {y : ℕ → S2} {z : S2}
    (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun n => p1hhCmp A v (y n)) l (𝓝 (p1hhCmp A v z)) :=
  ((p1hhCmp_smooth A v).continuous.tendsto z).comp hy

include hT ha0₁ hh₁ hth₁ in
/-- **On the last sphere** the families converge to the one of the last sphere, also at its node. -/
lemma p1hl_C11_last (hy2 : pt 2 ≠ (-pt 2 : S2)) {y : ℕ → S2} {z : S2}
    (hy : Tendsto y l (𝓝 (pt 2))) (hz : Tendsto (fun n => p1cgTheta (a₂ n) (y n)) l (𝓝 z)) :
    Tendsto (fun n => p1hhC11 A (a₁ n) (a₂ n) (y n)) l (𝓝 (p1hhCmp A 2 z)) :=
  (p1hl_cmp_tendsto A 2 hz).congr' ((p1hl_C11_end hT ha0₁ hh₁ hth₁ hy hy2
    (by rw [p1pq_chi_pt2, norm_zero]; exact hT.pos)).mono fun _ h => h.symm)

omit hT in
/-- `Θ_{a_n}(y_n) → z ≠ e₂` implies `y_n → e₂`. -/
lemma p1hl_Theta_sep' {a : ℕ → ℂ} (ha0 : ∀ n, a n ≠ 0) (ha : Tendsto a l (𝓝 0)) {y : ℕ → S2}
    {z : S2} (hy : Tendsto (fun n => p1cgTheta (a n) (y n)) l (𝓝 z)) (hz : z ≠ pt 2) :
    Tendsto y l (𝓝 (pt 2)) := by
  have h : Tendsto (fun n => p1cgSc (a n) (gwIso_R (y n))) l (𝓝 z) := hy
  exact (p1pq_Sc_sep ha0 ha h hz).congr fun n => gwIso_R_R _

omit hT in
/-- `R(y_n) → e₂` implies `y_n → -e₂`. -/
lemma p1hl_R_neg {y : ℕ → S2} (hy : Tendsto (fun n => gwIso_R (y n)) l (𝓝 (pt 2))) :
    Tendsto y l (𝓝 (-pt 2)) := by
  have := p1pq_R_tendsto.1 hy
  rwa [gwIso_R_pt2] at this

include hT ha0₁ hh₁ hth₁ ha0₂ hh₂ hth₂ in
/-- **On the main sphere**, for `a₁ → 0`. -/
lemma p1hl_C11_A (ha₁ : Tendsto a₁ l (𝓝 0)) {y : ℕ → S2} {z : S2}
    (hy : Tendsto (fun n => p1cgSc (a₁ n) (y n)) l (𝓝 z)) (hz : z ≠ pt 2) :
    Tendsto (fun n => p1hhC11 A (a₁ n) (a₂ n) (y n)) l (𝓝 (p1hhCmp A 0 z)) :=
  (p1hl_C_main hT.fst ha0₁ hth₁ ha₁ hy hz).congr'
    ((p1hl_C11_neg hT ha0₁ hh₁ hth₁ ha0₂ hh₂ hth₂
      (p1hl_R_neg (p1pq_Sc_sep ha0₁ ha₁ hy hz))).mono fun _ h => h.symm)

include hT ha0₁ hh₁ hth₁ ha0₂ hh₂ hth₂ in
/-- **On the first neck.** -/
lemma p1hl_C11_AB {y : ℕ → S2}
    (hy : Tendsto (fun n => p1cgSc (a₁ n) (y n)) l (𝓝 (pt 2)))
    (hy' : Tendsto (fun n => gwIso_R (y n)) l (𝓝 (pt 2))) :
    Tendsto (fun n => p1hhC11 A (a₁ n) (a₂ n) (y n)) l (𝓝 (p1hhCmp A 0 (pt 2))) :=
  (p1hl_C_neck hT.fst hy (hy'.congr fun n => (p1cgTheta_Sc (a₁ n) (y n)).symm)).congr'
    ((p1hl_C11_neg hT ha0₁ hh₁ hth₁ ha0₂ hh₂ hth₂ (p1hl_R_neg hy')).mono fun _ h => h.symm)

include hT ha0₁ hh₁ hth₁ ha0₂ hth₂ in
/-- **On the middle sphere**, for `a₁, a₂ → 0`. -/
lemma p1hl_C11_B (ha₁ : Tendsto a₁ l (𝓝 0)) (ha₂ : Tendsto a₂ l (𝓝 0)) {y : ℕ → S2} {z : S2}
    (hy : Tendsto (fun n => gwIso_R (y n)) l (𝓝 z)) (hz : z ≠ pt 2) (hz' : z ≠ -pt 2) :
    Tendsto (fun n => p1hhC11 A (a₁ n) (a₂ n) (y n)) l (𝓝 (p1hhCmp A 1 z)) := by
  have hy' : gwIso_R z ≠ pt 2 := fun h => hz' (by rw [← gwIso_R_R z, h, gwIso_R_pt2])
  exact (p1hl_C_ghost hT.fst ha0₁ hth₁ ha₁
    (hy.congr fun n => (p1cgTheta_Sc (a₁ n) (y n)).symm) hz).congr'
    ((p1hl_C11_mid hT ha0₁ hh₁ hth₁ ha0₂ hth₂ ha₂ (p1pq_R_tendsto.1 hy) hy').mono
      fun _ h => h.symm)

include hT ha0₁ hh₁ hth₁ ha0₂ hth₂ in
/-- **Away from the second node**, for `a₁ → a ≠ 0`, `a₂ → 0`. -/
lemma p1hl_C11_10 {a : ℂ} (ha : a ≠ 0) (hth : Real.exp (-Real.pi * glLength a) ≤ ρ)
    (ha₁ : Tendsto a₁ l (𝓝 a)) (ha₂ : Tendsto a₂ l (𝓝 0)) {y : ℕ → S2} {z : S2}
    (hy : Tendsto y l (𝓝 z)) (hz : z ≠ pt 2) :
    Tendsto (fun n => p1hhC11 A (a₁ n) (a₂ n) (y n)) l (𝓝 (p1hhC10 A a (Sum.inl z))) :=
  (p1hl_C_fixed hT.fst ha0₁ hth₁ ha hth ha₁ _ _ (p1pq_Sc_tendsto ha ha₁ ha0₁ hy)).congr'
    ((p1hl_C11_mid hT ha0₁ hh₁ hth₁ ha0₂ hth₂ ha₂ hy hz).mono fun _ h => h.symm)

include hT ha0₁ ha0₂ hth₂ in
/-- **On the sphere with the second neck**, for `a₁ → 0`, `a₂ → b ≠ 0`. -/
lemma p1hl_C11_01 {b : ℂ} (hb : b ≠ 0) (hth : Real.exp (-Real.pi * glLength b) ≤ ρ)
    (ha₁ : Tendsto a₁ l (𝓝 0)) (ha₂ : Tendsto a₂ l (𝓝 b)) {y : ℕ → S2} {z : S2}
    (hy : Tendsto (fun n => gwIso_R (y n)) l (𝓝 z)) (hz : z ≠ pt 2) :
    Tendsto (fun n => p1hhC11 A (a₁ n) (a₂ n) (y n)) l (𝓝 (p1hhC01 A b (Sum.inr z))) := by
  have hy1 := p1pq_R_tendsto.1 hy
  have hz1 : gwIso_R z ≠ -pt 2 := fun h => hz (by rw [← gwIso_R_R z, h, gwIso_R_neg_pt2])
  refine (p1hl_C_fixed hT.snd ha0₂ hth₂ hb hth ha₂ _ _ hy1).congr' ?_
  have h1 : Tendsto (fun n => ‖nodeSa_c (a₁ n)‖ * (‖nodeU_chart (gwIso_R z)‖ + 1)) l (𝓝 0) := by
    simpa using (p1pq_c_zero ha0₁ ha₁).mul_const (‖nodeU_chart (gwIso_R z)‖ + 1)
  filter_upwards [hy1.eventually (p1pq_nhds_near hz1 (lt_add_one _)),
    h1.eventually (gt_mem_nhds hT.pos)] with n hn hn'
  unfold p1hhC11
  rw [p1hfC]
  by_cases hc : y n = -pt 2 ∨ ‖nodeSa_c (a₂ n)‖ ≤ ‖nodeU_chart (y n)‖ ^ 2
  · rw [if_pos hc, if_pos hc]
    refine (p1hhC10_near hT hn.1 (le_trans ?_ hn'.le)).symm
    exact mul_le_mul_of_nonneg_left hn.2.le (norm_nonneg _)
  · rw [if_neg hc, if_neg hc]; rfl

include hT ha0₁ hh₁ hth₁ ha0₂ hth₂ in
/-- **`C₁₁` is continuous in the gluing parameters** at `a, b ≠ 0`. -/
theorem p1hl_C11_fixed {a b : ℂ} (ha : a ≠ 0) (hah : ‖a‖ < 1 / 2)
    (hth : Real.exp (-Real.pi * glLength a) ≤ ρ) (hb : b ≠ 0)
    (hth' : Real.exp (-Real.pi * glLength b) ≤ ρ) (ha₁ : Tendsto a₁ l (𝓝 a))
    (ha₂ : Tendsto a₂ l (𝓝 b)) : P1pqU l (fun n => p1hhC11 A (a₁ n) (a₂ n)) (p1hhC11 A a b) := by
  intro y z hy
  have hc := (p1pq_c_tendsto hb ha₂ ha0₂).norm.div_const ρ
  have h1a := (p1hf_norm_c_lt_one ha hah).le
  by_cases h : z = -pt 2 ∨ ‖nodeSa_c b‖ / ρ < ‖nodeU_chart z‖
  · rw [p1hhC11_main hT hth h1a hth' (h.imp id le_of_lt)]
    refine (p1hl_C_fixed hT.fst ha0₁ hth₁ ha hth ha₁ _ _
      (p1pq_Sc_tendsto ha ha₁ ha0₁ hy)).congr' ?_
    obtain ⟨r, hr1, hr2⟩ : ∃ r, ‖nodeSa_c b‖ / ρ < r ∧ (z = -pt 2 ∨ r < ‖nodeU_chart z‖) := by
      rcases h with h | h
      · exact ⟨_, lt_add_one _, Or.inl h⟩
      · obtain ⟨r, h1, h2⟩ := exists_between h
        exact ⟨r, h1, Or.inr h2⟩
    filter_upwards [hy.eventually ((p1hf_isOpen_far r).mem_nhds hr2),
      hc.eventually (gt_mem_nhds hr1)] with n hn hn'
    exact (p1hhC11_main hT (hth₁ n) (p1hf_norm_c_lt_one (ha0₁ n) (hh₁ n)).le (hth₂ n)
      (hn.imp id fun h' => (hn'.trans h').le)).symm
  · have hz : z ≠ -pt 2 := fun e => h (Or.inl e)
    have h' : ‖nodeU_chart z‖ < ρ :=
      (not_lt.1 fun e => h (Or.inr e)).trans_lt (p1hf_c_div_lt hth')
    rw [p1hhC11_end hT hth h1a hz h'.le]
    exact (p1hl_cmp_tendsto A 2 (p1pq_Theta_tendsto hb ha₂ ha0₂ hy)).congr'
      ((p1hl_C11_end hT ha0₁ hh₁ hth₁ hy hz h').mono fun _ h => h.symm)

end Fam

/-! ## 3. The marked points -/

/-- **The marked points of the corner domains** for a labelling `τ` with `τ s = 2`: `s` lies on the
middle ghost, the two others on the last one. -/
lemma p1hl_labC (τ : Equiv.Perm (Fin 3)) {s : Fin 3} (hs : τ s = 2) :
    ((∀ c₁ c₂, p1cdW c₁ c₂ (p1cdLab τ s) = pt 0) ∧
      chain3.X.marked (p1cdLab τ s) = NTSph.comp chain3.k 1 (pt 0) ∧
      (∀ c, p1cdZ10 c (p1cdLab τ s) = Sum.inl (pt 0)) ∧
      ∀ c, p1cdZ01 c (p1cdLab τ s) = Sum.inr (pt 0)) ∧
    ∀ i, i ≠ s → ∃ e : ℂ, e ≠ 0 ∧
      (∀ c₁ c₂, p1cdW c₁ c₂ (p1cdLab τ i) = nodeU_chart.symm (e * c₂)) ∧
      chain3.X.marked (p1cdLab τ i) = NTSph.comp chain3.k 2 (nodeU_chart.symm e⁻¹) ∧
      (∀ c, p1cdZ10 c (p1cdLab τ i) = Sum.inr (nodeU_chart.symm e⁻¹)) ∧
      ∀ c, p1cdZ01 c (p1cdLab τ i) = Sum.inr (nodeU_chart.symm (e * c)⁻¹) := by
  constructor
  · have h := (p1pq_labC 2).1
    have e : p1cdLab τ s = p1cdLab (p1cdTau 2) 2 := by
      rw [p1cdLab_apply, p1cdLab_apply, hs, p1cdTau_self]
    rwa [← e] at h
  · intro i hi
    have h2 : τ i ≠ 2 := fun h => hi (τ.injective (h.trans hs.symm))
    have e : p1cdLab τ i = p1cdLab (p1cdTau 2) (τ i) := by
      rw [p1cdLab_apply, p1cdLab_apply, p1cdTau, Equiv.swap_self, Equiv.refl_apply]
    rw [e]
    exact (p1pq_labC 2).2 (τ i) h2

/-! ## 4. The limits -/

section Cor

variable {A : P1hdTw chain3.X} {ρ : ℝ} (hT : P1hhFlat A ρ) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {a₁ a₂ : ℕ → ℂ}
  (ha0₁ : ∀ n, a₁ n ≠ 0) (hh₁ : ∀ n, ‖a₁ n‖ < 1 / 2)
  (hth₁ : ∀ n, Real.exp (-Real.pi * glLength (a₁ n)) ≤ ρ)
  (ha0₂ : ∀ n, a₂ n ≠ 0) (hh₂ : ∀ n, ‖a₂ n‖ < 1 / 2)
  (hth₂ : ∀ n, Real.exp (-Real.pi * glLength (a₂ n)) ≤ ρ)
  {u : ℕ → chain3.X.S → S2} {u₀ : chain3.X.S → S2} (hu : P1pqU l u u₀) (huc : Continuous u₀)
  (hm₁ : p1cgCmp u₀ 0 (pt 2) = p1cgCmp u₀ 1 (pt 2))
  (hm₂ : p1cgCmp u₀ 1 (-pt 2) = p1cgCmp u₀ 2 (pt 2)) (hav : P1cgAvoid (1 / 2) u₀)
  (hA0 : p1cgCmp u₀ 0 (pt 0) = pt 0) (hA1 : p1cgCmp u₀ 0 (pt 1) = pt 1)
  (τ : Equiv.Perm (Fin 3)) {d : ℝ} {α : StableMap omS2 3 3 d}

/-- The maps of the sequence. -/
abbrev p1hlCorU (A : P1hdTw chain3.X) (β : ℝ → ℝ) (a₁ a₂ : ℕ → ℂ) (u : ℕ → chain3.X.S → S2)
    (n : ℕ) : S2 → S2 := p1hhMap11 A β (a₁ n) (a₂ n) (u n)

/-- The marked points of the sequence. -/
abbrev p1hlCorW (τ : Equiv.Perm (Fin 3)) (a₁ a₂ : ℕ → ℂ) (n : ℕ) : Fin 3 → S2 :=
  p1cdW (nodeSa_c (a₁ n)) (nodeSa_c (a₂ n)) ∘ p1cdLab τ

lemma p1hl_pt01 : (pt 0 : S2) ≠ pt 1 := fun h => absurd (pt_injective h) (by decide)

include hT hβ ha0₁ hh₁ hth₁ ha0₂ hh₂ hth₂ hu huc hm₁ hm₂ hav hA0 hA1 in
/-- **The limit for `a₁, a₂ → 0`** is the twisted map on the chain. -/
theorem p1hl_cor_00 (h₁ : Tendsto a₁ l (𝓝 0)) (h₂ : Tendsto a₂ l (𝓝 0))
    (hne : ∃ z z', A.act u₀ (NTSph.comp chain3.k 0 z) ≠ A.act u₀ (NTSph.comp chain3.k 0 z'))
    (hd : α.dom = chain3Dom τ) (hα : HEq α.u (A.act u₀)) :
    P1pqNod l (p1hlCorU A β a₁ a₂ u) (p1hlCorW τ a₁ a₂) α := by
  obtain ⟨s, hs2⟩ : ∃ s, τ s = 2 := ⟨τ.symm 2, τ.apply_symm_apply 2⟩
  obtain ⟨⟨hs, hs00, -, -⟩, hi⟩ := p1hl_labC τ hs2
  choose! e he0 hW h00 h10 h01 using hi
  have hc1 := p1pq_c_zero' ha0₁ h₁
  have hc2 := p1pq_c_zero' ha0₂ h₂
  have hwi : ∀ i, i ≠ s → ∀ n, p1hlCorW τ a₁ a₂ n i =
      nodeU_chart.symm (e i * nodeSa_c (a₂ n)) := fun i hi n => hW i hi _ _
  have hws : ∀ n, p1hlCorW τ a₁ a₂ n s = nodeU_chart.symm 1 := fun n =>
    (hs _ _).trans p1cd_pt0_eq
  have hinj : Injective fun i => if i = s then pt 2 else nodeU_chart.symm (e i)⁻¹ := by
    intro i i' h
    dsimp only at h
    split_ifs at h with h1 h2 h2
    · rw [h1, h2]
    · exact absurd h.symm (p1cd_chi_symm_ne_pt2 (inv_ne_zero (he0 i' h2)))
    · exact absurd h (p1cd_chi_symm_ne_pt2 (inv_ne_zero (he0 i h1)))
    · have h3 := (h00 i h1).trans ((congrArg _ h).trans (h00 i' h2).symm)
      exact (p1cdLab τ).injective (chain3.X.marked.injective h3)
  have hmB : ∀ i, i ≠ s → Tendsto (fun n => gwIso_R (p1hlCorW τ a₁ a₂ n i)) l (𝓝 (-pt 2)) := by
    intro i hi
    rw [p1pq_R_tendsto, gwIso_R_neg_pt2]
    simp only [hwi i hi]
    have := p1pq_chi_symm_tendsto (hc2.const_mul (e i))
    rwa [mul_zero, nodeSa_chi_symm_zero] at this
  let P : P1pqT2 l (fun n => p1cgGl11 (u n) β (a₁ n) (a₂ n)) (p1hlCorW τ a₁ a₂) :=
    p1pqT2Of hβ ha0₁ ha0₂ hh₂ h₁ hu huc hm₁ hm₂ (fun z => hav.ghost 1 (by decide) z)
      (fun z => hav.ghost 2 (by decide) z) (g := id) continuous_id (fun _ => p1pqIdAut)
      (fun _ _ => rfl) ⟨pt 0, pt 1, by rw [hA0, hA1]; exact p1hl_pt01⟩ h₂ s (pt 0)
      ⟨p1cd_pt02, by rw [p1cd_pt0_eq]; exact nodeSa_chi_symm_ne _⟩
      (fun i => if i = s then pt 2 else nodeU_chart.symm (e i)⁻¹) hinj (if_pos rfl)
      (fun i => by
        change Tendsto (fun n => p1cgSc (a₁ n) (p1hlCorW τ a₁ a₂ n i)) l (𝓝 (pt 2))
        by_cases hi : i = s
        · subst hi
          simp only [hws, p1cgSc_chi]
          have := p1pq_chi_symm_tendsto (hc1.mul_const (1 : ℂ))
          rwa [zero_mul, nodeSa_chi_symm_zero] at this
        · simp only [hwi i hi, p1cgSc_chi]
          have := p1pq_chi_symm_tendsto (hc1.mul (hc2.const_mul (e i)))
          rwa [zero_mul, nodeSa_chi_symm_zero] at this)
      (by
        change Tendsto (fun n => gwIso_R (p1hlCorW τ a₁ a₂ n s)) l (𝓝 (pt 0))
        refine tendsto_const_nhds.congr fun n => ?_
        rw [hws, p1cg_R_chi one_ne_zero, inv_one, ← p1cd_pt0_eq])
      hmB
      (fun i => by
        change Tendsto (fun n => p1cgTheta (a₂ n) (p1hlCorW τ a₁ a₂ n i)) l _
        by_cases hi : i = s
        · subst hi
          rw [if_pos rfl]
          simp only [hws, p1cgTheta_chi _ one_ne_zero, div_one]
          have := p1pq_chi_symm_tendsto hc2
          rwa [nodeSa_chi_symm_zero] at this
        · rw [if_neg hi]
          refine tendsto_const_nhds.congr fun n => ?_
          rw [hwi i hi, p1cgTheta_chi _ (mul_ne_zero (he0 i hi) (nodeSa_c_ne_zero _)),
            div_mul_cancel_right₀ (nodeSa_c_ne_zero _)])
  let Q : P1pqT2 l (p1hlCorU A β a₁ a₂ u) (p1hlCorW τ a₁ a₂) :=
    p1hlTwT2 (fun n => p1hhC11 A (a₁ n) (a₂ n)) P (fun v => p1hhCmp A v)
      (fun v => (p1hhCmp_smooth A v).continuous)
      ({p1hhCmp A 0 (pt 2), p1hhCmp A 2 (pt 2)} : Set p1Conf3).toFinite.toFinset
      (by
        intro v y z hy hz
        fin_cases v
        · replace hy : Tendsto (fun n => p1cgSc (a₁ n) (y n)) l (𝓝 z) := hy
          replace hz : z ∉ ({pt 2} : Finset S2) := hz
          exact p1hl_C11_A hT ha0₁ hh₁ hth₁ ha0₂ hh₂ hth₂ h₁ hy (by simpa using hz)
        · replace hy : Tendsto (fun n => gwIso_R (y n)) l (𝓝 z) := hy
          replace hz : z ∉ ({pt 2, -pt 2} : Finset S2) := hz
          have hz' : z ≠ pt 2 ∧ z ≠ -pt 2 := by simpa using hz
          exact p1hl_C11_B hT ha0₁ hh₁ hth₁ ha0₂ hth₂ h₁ h₂ hy hz'.1 hz'.2
        · replace hy : Tendsto (fun n => p1cgTheta (a₂ n) (y n)) l (𝓝 z) := hy
          replace hz : z ∉ ({pt 2} : Finset S2) := hz
          exact p1hl_C11_last hT ha0₁ hh₁ hth₁ (pt_ne_neg 2)
            (p1hl_Theta_sep' ha0₂ h₂ hy (by simpa using hz)) hy)
      (by
        intro y h
        obtain ⟨z, hz, hyA⟩ := h 0
        obtain ⟨z', hz', hyB⟩ := h 1
        obtain ⟨z'', hz'', hyC⟩ := h 2
        replace hyA : Tendsto (fun n => p1cgSc (a₁ n) (y n)) l (𝓝 z) := hyA
        replace hyB : Tendsto (fun n => gwIso_R (y n)) l (𝓝 z') := hyB
        replace hyC : Tendsto (fun n => p1cgTheta (a₂ n) (y n)) l (𝓝 z'') := hyC
        replace hz : z ∈ ({pt 2} : Finset S2) := hz
        replace hz' : z' ∈ ({pt 2, -pt 2} : Finset S2) := hz'
        replace hz'' : z'' ∈ ({pt 2} : Finset S2) := hz''
        obtain rfl : z = pt 2 := by simpa using hz
        obtain rfl : z'' = pt 2 := by simpa using hz''
        have hz1 : z' = pt 2 ∨ z' = -pt 2 := by simpa using hz'
        rcases hz1 with rfl | rfl
        · exact ⟨_, by simp, p1hl_C11_AB hT ha0₁ hh₁ hth₁ ha0₂ hh₂ hth₂ hyA hyB⟩
        · have hy' := p1pq_R_tendsto.1 hyB
          rw [gwIso_R_neg_pt2] at hy'
          exact ⟨_, by simp, p1hl_C11_last hT ha0₁ hh₁ hth₁ (pt_ne_neg 2) hy' hyC⟩)
      hne
  refine Or.inr ⟨Q, ⟨fun i => chain3.X.marked (p1cdLab τ i),
    chain3.X.marked.injective.comp (p1cdLab τ).injective,
    fun i => chain3.X.marked_not_nodal _, A.act u₀, hd, hα, fun i x => rfl, ?_,
    fun i hi => ?_⟩, rfl, rfl⟩
  · refine hs00.trans (congrArg _ ?_)
    exact (if_pos rfl).symm
  · refine (h00 i hi).trans (congrArg _ ?_)
    exact (if_neg hi).symm

include hβ ha0₁ hu hav in
/-- **The maps of type `10` converge** for `a₁ⁿ → a ≠ 0`. -/
lemma p1hl_cor_conv10 {a : ℂ} (ha : a ≠ 0) (hah : ‖a‖ < 1 / 2) (h₁ : Tendsto a₁ l (𝓝 a)) :
    P1pqU l (fun n => p1cgGl10 (u n) β (a₁ n)) (p1cgGl10 u₀ β a) := by
  refine p1pq_sum_conv ?_ fun y z hy => p1pq_cmp_tendsto hu 2 hy
  have hW : P1pqU l (fun n => p1cgW1 (u n)) (p1cgW1 u₀) :=
    p1pq_sum_conv (fun y z hy => p1pq_cmp_tendsto hu 0 hy) fun y z hy => p1pq_cmp_tendsto hu 1 hy
  have hG := p1pq_gl_fixed hβ ha h₁ ha0₁ hW (p1pq_small_half ha hah)
    (fun y hy h => hav.main y hy h) (fun z => hav.ghost 1 (by decide) z)
  exact fun y z hy => hG _ _ (p1pq_Sc_tendsto ha h₁ ha0₁ hy)

include hT hβ ha0₁ hh₁ hth₁ ha0₂ hth₂ hu huc hm₂ hav hA0 hA1 in
/-- **The limit for `a₁ → a ≠ 0`, `a₂ → 0`** is the twisted map of type `10`. -/
theorem p1hl_cor_10 {a : ℂ} (ha : a ≠ 0) (hah : ‖a‖ < 1 / 2)
    (hth : Real.exp (-Real.pi * glLength a) ≤ ρ) (h₁ : Tendsto a₁ l (𝓝 a))
    (h₂ : Tendsto a₂ l (𝓝 0))
    (hne : ∃ z z', p1hhMap10 A β a u₀ (Sum.inl z) ≠ p1hhMap10 A β a u₀ (Sum.inl z'))
    (hd : α.dom = p1CDom10F τ a ha hah) (hα : HEq α.u (p1hhMap10 A β a u₀)) :
    P1pqNod l (p1hlCorU A β a₁ a₂ u) (p1hlCorW τ a₁ a₂) α := by
  obtain ⟨s, hs2⟩ : ∃ s, τ s = 2 := ⟨τ.symm 2, τ.apply_symm_apply 2⟩
  obtain ⟨⟨hs, -, hs10, -⟩, hi⟩ := p1hl_labC τ hs2
  choose! e he0 hW h00 h10 h01 using hi
  have hc2 := p1pq_c_zero' ha0₂ h₂
  have hwi : ∀ i, i ≠ s → ∀ n, p1hlCorW τ a₁ a₂ n i =
      nodeU_chart.symm (e i * nodeSa_c (a₂ n)) := fun i hi n => hW i hi _ _
  have hws : ∀ n, p1hlCorW τ a₁ a₂ n s = nodeU_chart.symm 1 := fun n =>
    (hs _ _).trans p1cd_pt0_eq
  set lA : Fin 3 → S2 := fun i => if i = s then pt 0 else pt 2 with hlA
  set lG : Fin 3 → S2 := fun i => if i = s then pt 2 else nodeU_chart.symm (e i)⁻¹ with hlG
  have hinj : Injective lG := by
    intro i i' h
    simp only [hlG] at h
    split_ifs at h with h1 h2 h2
    · rw [h1, h2]
    · exact absurd h.symm (p1cd_chi_symm_ne_pt2 (inv_ne_zero (he0 i' h2)))
    · exact absurd h (p1cd_chi_symm_ne_pt2 (inv_ne_zero (he0 i h1)))
    · have h3 := (h00 i h1).trans ((congrArg _ h).trans (h00 i' h2).symm)
      exact (p1cdLab τ).injective (chain3.X.marked.injective h3)
  have hside : ∀ i, (lA i = pt 2 ∧ lG i ≠ pt 2) ∨ (lA i ≠ pt 2 ∧ lG i = pt 2) := by
    intro i
    by_cases hi : i = s
    · right; simp only [hlA, hlG, if_pos hi]; exact ⟨p1cd_pt02, trivial⟩
    · left; simp only [hlA, hlG, if_neg hi]
      exact ⟨trivial, p1cd_chi_symm_ne_pt2 (inv_ne_zero (he0 i hi))⟩
  have hne0 : ∃ z z', id (p1cgGl10 u₀ β a (Sum.inl z)) ≠ id (p1cgGl10 u₀ β a (Sum.inl z')) := by
    have key : ∀ x : ℂ, ‖x‖ = 1 → p1cgGl10 u₀ β a (Sum.inl (nodeU_chart.symm (x / nodeSa_c a))) =
        p1cgCmp u₀ 0 (nodeU_chart.symm x) := fun x hx => by
      have e : p1cgSc a (nodeU_chart.symm (x / nodeSa_c a)) = nodeU_chart.symm x := by
        rw [p1cgSc_chi, mul_div_cancel₀ _ (nodeSa_c_ne_zero _)]
      rw [p1cg10_far _ hβ a (Or.inr ?_), e]
      rw [e, nodeSa_chi_chi_symm, hx]
      exact (p1cg_exp_lt_one ha hah).le
    refine ⟨nodeU_chart.symm (1 / nodeSa_c a), nodeU_chart.symm (Complex.I / nodeSa_c a), ?_⟩
    rw [key 1 norm_one, key Complex.I Complex.norm_I, ← p1cd_pt0_eq, ← p1cd_pt1_eq,
      hA0, hA1]
    exact p1hl_pt01
  let P : P1pqT1 l (fun n => p1cgGl11 (u n) β (a₁ n) (a₂ n)) (p1hlCorW τ a₁ a₂) :=
    p1pqT1Of hβ ha0₂ h₂ (p1hl_cor_conv10 hβ ha0₁ hu hav ha hah h₁)
      (p1cg10_continuous huc hβ hav (p1pq_small_half ha hah))
      (p1cg10_matching _ hβ a (hav.ghost 1 (by decide) _) hm₂)
      (fun z => hav.ghost 2 (by decide) z) (g := id) continuous_id
      (fun _ => p1pqIdAut) (fun _ _ => rfl) lA lG
      (fun i => by
        change Tendsto (fun n => p1hlCorW τ a₁ a₂ n i) l _
        by_cases hi : i = s
        · simp only [hlA, hi, if_true, hws, ← p1cd_pt0_eq]; exact tendsto_const_nhds
        · simp only [hlA, if_neg hi, hwi i hi]
          have := p1pq_chi_symm_tendsto (hc2.const_mul (e i))
          rwa [mul_zero, nodeSa_chi_symm_zero] at this)
      (fun i => by
        change Tendsto (fun n => p1cgTheta (a₂ n) (p1hlCorW τ a₁ a₂ n i)) l _
        by_cases hi : i = s
        · simp only [hlG, hi, if_true, hws, p1cgTheta_chi _ one_ne_zero, div_one]
          have := p1pq_chi_symm_tendsto hc2
          rwa [nodeSa_chi_symm_zero] at this
        · simp only [hlG, if_neg hi]
          refine tendsto_const_nhds.congr fun n => ?_
          rw [hwi i hi, p1cgTheta_chi _ (mul_ne_zero (he0 i hi) (nodeSa_c_ne_zero _)),
            div_mul_cancel_right₀ (nodeSa_c_ne_zero _)])
      hinj hside hne0
  let Q : P1pqT1 l (p1hlCorU A β a₁ a₂ u) (p1hlCorW τ a₁ a₂) :=
    p1hlTwT1 (fun n => p1hhC11 A (a₁ n) (a₂ n)) P
      (fun v => if v then p1hhCmp A 2 else fun z => p1hhC10 A a (Sum.inl z))
      (by
        rintro (_ | _)
        · exact ((p1hhT10 hT hth).smooth.continuous).comp continuous_inl
        · exact (p1hhCmp_smooth A 2).continuous)
      {p1hhCmp A 2 (pt 2)}
      (by
        rintro (_ | _) y z hy hz
        · replace hy : Tendsto y l (𝓝 z) := hy
          replace hz : z ∉ ({pt 2} : Finset S2) := hz
          exact p1hl_C11_10 hT ha0₁ hh₁ hth₁ ha0₂ hth₂ ha hth h₁ h₂ hy (by simpa using hz)
        · replace hy : Tendsto (fun n => p1cgTheta (a₂ n) (y n)) l (𝓝 z) := hy
          replace hz : z ∉ ({pt 2} : Finset S2) := hz
          exact p1hl_C11_last hT ha0₁ hh₁ hth₁ (pt_ne_neg 2)
            (p1hl_Theta_sep' ha0₂ h₂ hy (by simpa using hz)) hy)
      (by
        intro y h
        obtain ⟨z, hz, hyA⟩ := h false
        obtain ⟨z', hz', hyB⟩ := h true
        replace hyA : Tendsto y l (𝓝 z) := hyA
        replace hyB : Tendsto (fun n => p1cgTheta (a₂ n) (y n)) l (𝓝 z') := hyB
        replace hz : z ∈ ({pt 2} : Finset S2) := hz
        replace hz' : z' ∈ ({pt 2} : Finset S2) := hz'
        obtain rfl : z = pt 2 := by simpa using hz
        obtain rfl : z' = pt 2 := by simpa using hz'
        exact ⟨_, Finset.mem_singleton_self _,
          p1hl_C11_last hT ha0₁ hh₁ hth₁ (pt_ne_neg 2) hyA hyB⟩)
      hne
  have hadm := p1cdAdm10 (p1cdPar_c ha hah)
  refine Or.inl ⟨Q, fun i => p1cdZ10 (nodeSa_c a) (p1cdLab τ i),
    hadm.inj.comp (p1cdLab τ).injective, fun i => hadm.not_nodal _, hd,
    hα.trans (heq_of_eq ?_), fun i => ?_⟩
  · funext x
    rcases x with x | x <;> rfl
  · change (lA i = pt 2 ∧ _ = Sum.inr (lG i)) ∨ (lG i = pt 2 ∧ _ = Sum.inl (lA i))
    by_cases hi : i = s
    · right; simp only [hlA, hlG, if_pos hi]
      exact ⟨trivial, by rw [hi]; exact hs10 _⟩
    · left; simp only [hlA, hlG, if_neg hi]
      exact ⟨trivial, h10 i hi _⟩

include hT hβ ha0₁ hh₁ hth₁ ha0₂ hh₂ hth₂ hu huc hm₁ hav hA0 hA1 in
/-- **The limit for `a₁ → 0`, `a₂ → b ≠ 0`** is the twisted map of type `01`. -/
theorem p1hl_cor_01 {b : ℂ} (hb : b ≠ 0) (hbh : ‖b‖ < 1 / 2)
    (hth : Real.exp (-Real.pi * glLength b) ≤ ρ) (h₁ : Tendsto a₁ l (𝓝 0))
    (h₂ : Tendsto a₂ l (𝓝 b))
    (hne : ∃ z z', p1hhMap01 A β b u₀ (Sum.inl z) ≠ p1hhMap01 A β b u₀ (Sum.inl z'))
    (hd : α.dom = p1CDom01F τ b hb hbh) (hα : HEq α.u (p1hhMap01 A β b u₀)) :
    P1pqNod l (p1hlCorU A β a₁ a₂ u) (p1hlCorW τ a₁ a₂) α := by
  obtain ⟨s, hs2⟩ : ∃ s, τ s = 2 := ⟨τ.symm 2, τ.apply_symm_apply 2⟩
  obtain ⟨⟨hs, -, -, hs01⟩, hi⟩ := p1hl_labC τ hs2
  choose! e he0 hW h00 h10 h01 using hi
  have hc1 := p1pq_c_zero' ha0₁ h₁
  have hc2 := p1pq_c_tendsto hb h₂ ha0₂
  have hca := nodeSa_c_ne_zero b
  have hwi : ∀ i, i ≠ s → ∀ n, p1hlCorW τ a₁ a₂ n i =
      nodeU_chart.symm (e i * nodeSa_c (a₂ n)) := fun i hi n => hW i hi _ _
  have hws : ∀ n, p1hlCorW τ a₁ a₂ n s = nodeU_chart.symm 1 := fun n =>
    (hs _ _).trans p1cd_pt0_eq
  set lG : Fin 3 → S2 := fun i => if i = s then pt 0 else
    nodeU_chart.symm (e i * nodeSa_c b)⁻¹ with hlG
  have hadm := p1cdAdm01 (p1cdPar_c hb hbh)
  have hZ : ∀ i, p1cdZ01 (nodeSa_c b) (p1cdLab τ i) = Sum.inr (lG i) := by
    intro i
    by_cases hi : i = s
    · simp only [hlG, if_pos hi]; rw [hi]; exact hs01 _
    · simp only [hlG, if_neg hi]; exact h01 i hi _
  have hinj : Injective lG := fun i i' h =>
    (p1cdLab τ).injective (hadm.inj ((hZ i).trans ((congrArg _ h).trans (hZ i').symm)))
  have hGne : ∀ i, lG i ≠ pt 2 := fun i => by
    by_cases hi : i = s
    · simp only [hlG, if_pos hi]; exact p1cd_pt02
    · simp only [hlG, if_neg hi]
      exact p1cd_chi_symm_ne_pt2 (inv_ne_zero (mul_ne_zero (he0 i hi) hca))
  let P : P1pqT1 l (fun n => p1cgGl11 (u n) β (a₁ n) (a₂ n)) (p1hlCorW τ a₁ a₂) :=
    p1pqT01Of hβ ha0₁ ha0₂ hh₂ h₁ hu huc hm₁
      (fun z => hav.ghost 1 (by decide) z) (fun z => hav.ghost 2 (by decide) z)
      (g := id) continuous_id (fun _ => p1pqIdAut) (fun _ _ => rfl)
      ⟨pt 0, pt 1, by rw [hA0, hA1]; exact p1hl_pt01⟩ hb hbh h₂ (fun _ => pt 2) lG
      (fun i => by
        change Tendsto (fun n => p1cgSc (a₁ n) (p1hlCorW τ a₁ a₂ n i)) l (𝓝 (pt 2))
        by_cases hi : i = s
        · subst hi
          simp only [hws, p1cgSc_chi]
          have := p1pq_chi_symm_tendsto (hc1.mul_const (1 : ℂ))
          rwa [zero_mul, nodeSa_chi_symm_zero] at this
        · simp only [hwi i hi, p1cgSc_chi]
          have := p1pq_chi_symm_tendsto (hc1.mul (hc2.const_mul (e i)))
          rwa [zero_mul, nodeSa_chi_symm_zero] at this)
      (fun i => by
        change Tendsto (fun n => gwIso_R (p1hlCorW τ a₁ a₂ n i)) l (𝓝 (lG i))
        by_cases hi : i = s
        · simp only [hlG, if_pos hi]
          refine tendsto_const_nhds.congr fun n => ?_
          rw [hi, hws, p1cg_R_chi one_ne_zero, inv_one, ← p1cd_pt0_eq]
        · simp only [hlG, if_neg hi]
          refine (p1pq_chi_symm_tendsto ((hc2.const_mul (e i)).inv₀
            (mul_ne_zero (he0 i hi) hca))).congr fun n => ?_
          rw [hwi i hi, p1cg_R_chi (mul_ne_zero (he0 i hi) (nodeSa_c_ne_zero _))])
      hinj (fun i => Or.inl ⟨rfl, hGne i⟩)
  let Q : P1pqT1 l (p1hlCorU A β a₁ a₂ u) (p1hlCorW τ a₁ a₂) :=
    p1hlTwT1 (fun n => p1hhC11 A (a₁ n) (a₂ n)) P
      (fun v => if v then fun z => p1hhC01 A b (Sum.inr z) else p1hhCmp A 0)
      (by
        rintro (_ | _)
        · exact (p1hhCmp_smooth A 0).continuous
        · exact ((p1hhT01 hT hth).smooth.continuous).comp continuous_inr)
      {p1hhCmp A 0 (pt 2)}
      (by
        rintro (_ | _) y z hy hz
        · replace hy : Tendsto (fun n => p1cgSc (a₁ n) (y n)) l (𝓝 z) := hy
          replace hz : z ∉ ({pt 2} : Finset S2) := hz
          exact p1hl_C11_A hT ha0₁ hh₁ hth₁ ha0₂ hh₂ hth₂ h₁ hy (by simpa using hz)
        · replace hy : Tendsto (fun n => gwIso_R (y n)) l (𝓝 z) := hy
          replace hz : z ∉ ({pt 2} : Finset S2) := hz
          exact p1hl_C11_01 hT ha0₁ ha0₂ hth₂ hb hth h₁ h₂ hy (by simpa using hz))
      (by
        intro y h
        obtain ⟨z, hz, hyA⟩ := h false
        obtain ⟨z', hz', hyB⟩ := h true
        replace hyA : Tendsto (fun n => p1cgSc (a₁ n) (y n)) l (𝓝 z) := hyA
        replace hyB : Tendsto (fun n => gwIso_R (y n)) l (𝓝 z') := hyB
        replace hz : z ∈ ({pt 2} : Finset S2) := hz
        replace hz' : z' ∈ ({pt 2} : Finset S2) := hz'
        obtain rfl : z = pt 2 := by simpa using hz
        obtain rfl : z' = pt 2 := by simpa using hz'
        exact ⟨_, Finset.mem_singleton_self _,
          p1hl_C11_AB hT ha0₁ hh₁ hth₁ ha0₂ hh₂ hth₂ hyA hyB⟩)
      hne
  refine Or.inl ⟨Q, fun i => p1cdZ01 (nodeSa_c b) (p1cdLab τ i),
    hadm.inj.comp (p1cdLab τ).injective, fun i => hadm.not_nodal _, hd,
    hα.trans (heq_of_eq ?_), fun i => Or.inl ⟨rfl, hZ i⟩⟩
  funext x
  rcases x with x | x <;> rfl

include hT hβ ha0₁ hh₁ hth₁ ha0₂ hth₂ hu huc hav in
/-- **The limit for `a₁ → a ≠ 0`, `a₂ → b ≠ 0`** is the twisted map of type `11`. -/
theorem p1hl_cor_11 {a b : ℂ} (ha : a ≠ 0) (hah : ‖a‖ < 1 / 2)
    (hth : Real.exp (-Real.pi * glLength a) ≤ ρ) (hb : b ≠ 0) (hbh : ‖b‖ < 1 / 2)
    (hth' : Real.exp (-Real.pi * glLength b) ≤ ρ) (h₁ : Tendsto a₁ l (𝓝 a))
    (h₂ : Tendsto a₂ l (𝓝 b))
    (hα : P1pqRead α (p1hhMap11 A β a b u₀) (p1cdW (nodeSa_c a) (nodeSa_c b) ∘ p1cdLab τ)) :
    P1hlOne l (p1hlCorU A β a₁ a₂ u) (p1hlCorW τ a₁ a₂) α := by
  have hin : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ < 1 → p1cgGl10 u₀ β a (Sum.inl y) ≠ -pt 2 :=
    fun y hy h => by
      rw [p1cg10_inner _ hβ ha hah hy h.le (hav.ghost 1 (by decide) _)]
      exact hav.ghost 1 (by decide) _
  have hconv := p1pq_gl_fixed hβ hb h₂ ha0₂ (p1hl_cor_conv10 hβ ha0₁ hu hav ha hah h₁)
    (p1cg_exp_lt_one hb hbh) hin (fun z => hav.ghost 2 (by decide) z)
  have hC := p1hl_C11_fixed hT ha0₁ hh₁ hth₁ ha0₂ hth₂ ha hah hth hb hth' h₁ h₂
  have hcont : Continuous (p1hhMap11 A β a b u₀) := by
    have h1 : Continuous ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
        fun y => ((p1hhC11 A a b y, p1cgGl11 u₀ β a b y) : p1Conf3 × S2)) :=
      contMDiff_p1Mob.continuous.comp
        ((p1hhC11_smooth hT hth (p1hf_norm_c_lt_one ha hah).le hth').continuous.prodMk
          (p1cg11_continuous huc hβ ha hah hb hbh hav (p1pq_small_half ha hah)))
    exact h1
  refine ⟨p1pqT0OfU (fun _ => p1pqIdAut) (V := p1hlCorU A β a₁ a₂ u)
    (v := p1hhMap11 A β a b u₀) (fun _ _ => rfl)
    (fun y z hy => p1hl_mob_tendsto (hC y z hy) (hconv y z hy)) hcont
    (p1cdW (nodeSa_c a) (nodeSa_c b) ∘ p1cdLab τ) (fun i => ?_)
    ((p1cdW_injective (p1cdPar_c ha hah) (p1cdPar_c hb hbh)).comp (p1cdLab τ).injective), hα⟩
  change Tendsto (fun n => p1hlCorW τ a₁ a₂ n i) l _
  obtain ⟨s, hs2⟩ : ∃ s, τ s = 2 := ⟨τ.symm 2, τ.apply_symm_apply 2⟩
  obtain ⟨⟨hs, -⟩, hi⟩ := p1hl_labC τ hs2
  by_cases h : i = s
  · subst h
    simp only [comp_apply, hs]; exact tendsto_const_nhds
  · obtain ⟨e, -, hW, -⟩ := hi i h
    simp only [comp_apply, hW]
    exact p1pq_chi_symm_tendsto ((p1pq_c_tendsto hb h₂ ha0₂).const_mul e)

end Cor

end GWMemoir
