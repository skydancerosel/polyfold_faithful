import GWMemoir.P1Hl2
import GWMemoir.P1Hl3

/-!
# Limits of the twisted glued maps at one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (p. 84), for the
maps `y ↦ M_{C_a(y)}(⊕_a exp_{u₀}(η)(y))` of the charts at the twisted centres with one node
(`GWMemoir.P1Hf1`, `GWMemoir.P1Hf3`).

* `p1hl_C_main`, `p1hl_C_ghost`, `p1hl_C_neck`: the twists `C_{a_n}` for `a_n → 0`, on the two sides
  of the node and on the neck;
* `p1hl_C_fixed`: `C_{a_n} → C_a` continuously for `a_n → a ≠ 0`;
* **`p1hl_tw_zero`**: for `a_n → 0` and `η_n ⇀ η` the glued maps with their marked points have the
  nodal limit `(S² ⊔ S², z, M_A ∘ exp_{u₀}(η))`;
* **`p1hl_tw_ne`**: for `a_n → a ≠ 0` and `η_n ⇀ η` they have the glued map of `(a, η)` as limit
  with one component.

The marked points may move with `n`, as in `GWMemoir.P1Prop27`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

variable {l : Ultrafilter ℕ}

/-! ## 1. The twists -/

section Twist

variable {A : P1hdTw twoSpheres} {ρ : ℝ} (hA : P1hfFlat A ρ) {a : ℕ → ℂ} (ha0 : ∀ n, a n ≠ 0)
  (hth : ∀ n, Real.exp (-Real.pi * glLength (a n)) ≤ ρ)

lemma p1hl_A_inl (A : P1hdTw twoSpheres) {y : ℕ → S2} {z : S2} (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun n => A.c (Sum.inl (y n) : S22)) l (𝓝 (A.c (Sum.inl z : S22))) :=
  ((p1hf_smooth_inl A).continuous.tendsto z).comp hy

lemma p1hl_A_inr (A : P1hdTw twoSpheres) {y : ℕ → S2} {z : S2} (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun n => A.c (Sum.inr (y n) : S22)) l (𝓝 (A.c (Sum.inr z : S22))) :=
  ((p1hf_smooth_inr A).continuous.tendsto z).comp hy

include hA in
lemma p1hl_A_pt2 : A.c (Sum.inr (pt 2)) = A.c (Sum.inl (pt 2)) :=
  hA.ghost (pt 2) (pt_ne_neg 2) (by rw [p1pq_chi_pt2, norm_zero]; exact hA.pos.le)

include hA ha0 hth in
/-- The twists on the first side of the node. -/
lemma p1hl_C_main (ha : Tendsto a l (𝓝 0)) {y : ℕ → S2} {z : S2} (hy : Tendsto y l (𝓝 z))
    (hz : z ≠ pt 2) :
    Tendsto (fun n => p1hfC A (a n) (y n)) l (𝓝 (A.c (Sum.inl z))) := by
  obtain ⟨r, hr, h⟩ := p1pq_nhds_far hz
  refine (p1hl_A_inl A hy).congr' ?_
  have h1 : Tendsto (fun n => ‖nodeSa_c (a n)‖ / ρ) l (𝓝 0) := by
    simpa using (p1pq_c_zero ha0 ha).div_const ρ
  filter_upwards [hy.eventually h, h1.eventually (gt_mem_nhds hr)] with n hn hn'
  exact (p1hfC_main hA (hth n) (hn.imp id fun h' => hn'.le.trans h')).symm

include hA ha0 hth in
/-- The twists on the second side of the node. -/
lemma p1hl_C_ghost (ha : Tendsto a l (𝓝 0)) {y : ℕ → S2} {z : S2}
    (hy : Tendsto (fun n => p1cgTheta (a n) (y n)) l (𝓝 z)) (hz : z ≠ pt 2) :
    Tendsto (fun n => p1hfC A (a n) (y n)) l (𝓝 (A.c (Sum.inr z))) := by
  refine (p1hl_A_inr A hy).congr' ?_
  filter_upwards [p1pq_inner_small ha0 ha hy hz] with n hn
  refine (p1hfC_ghost hA hn.1 (hn.2.trans (le_trans ?_ (hth n)))).symm
  exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

include hA in
/-- The twists on the neck. -/
lemma p1hl_C_neck {y : ℕ → S2} (hy : Tendsto y l (𝓝 (pt 2)))
    (hy' : Tendsto (fun n => p1cgTheta (a n) (y n)) l (𝓝 (pt 2))) :
    Tendsto (fun n => p1hfC A (a n) (y n)) l (𝓝 (A.c (Sum.inl (pt 2)))) := by
  rw [← p1hl_A_pt2 hA]
  refine (p1hl_A_inr A hy').congr' ?_
  have h := p1pq_nhds_near (z := pt 2) (pt_ne_neg 2) (r := ρ)
    (by rw [p1pq_chi_pt2, norm_zero]; exact hA.pos)
  filter_upwards [hy.eventually h] with n hn
  exact (p1hfC_ghost hA hn.1 hn.2.le).symm

include hA ha0 hth in
/-- **`C_{a_n} → C_a` continuously for `a_n → a ≠ 0`.** -/
theorem p1hl_C_fixed {a₀ : ℂ} (ha₀ : a₀ ≠ 0) (hth₀ : Real.exp (-Real.pi * glLength a₀) ≤ ρ)
    (ha : Tendsto a l (𝓝 a₀)) : P1pqU l (fun n => p1hfC A (a n)) (p1hfC A a₀) := by
  intro y z hy
  have hc := (p1pq_c_tendsto ha₀ ha ha0).norm.div_const ρ
  by_cases h : z = -pt 2 ∨ ‖nodeSa_c a₀‖ / ρ < ‖nodeU_chart z‖
  · rw [p1hfC_main hA hth₀ (h.imp id le_of_lt)]
    refine (p1hl_A_inl A hy).congr' ?_
    obtain ⟨r, hr1, hr2⟩ : ∃ r, ‖nodeSa_c a₀‖ / ρ < r ∧ (z = -pt 2 ∨ r < ‖nodeU_chart z‖) := by
      rcases h with h | h
      · exact ⟨_, lt_add_one _, Or.inl h⟩
      · obtain ⟨r, h1, h2⟩ := exists_between h
        exact ⟨r, h1, Or.inr h2⟩
    filter_upwards [hy.eventually ((p1hf_isOpen_far r).mem_nhds hr2),
      hc.eventually (gt_mem_nhds hr1)] with n hn hn'
    exact (p1hfC_main hA (hth n) (hn.imp id fun h' => (hn'.trans h').le)).symm
  · have hz : z ≠ -pt 2 := fun e => h (Or.inl e)
    have h' : ‖nodeU_chart z‖ < ρ :=
      (not_lt.1 fun e => h (Or.inr e)).trans_lt (p1hf_c_div_lt hth₀)
    rw [p1hfC_ghost hA hz h'.le]
    refine (p1hl_A_inr A (p1pq_Theta_tendsto ha₀ ha ha0 hy)).congr' ?_
    filter_upwards [hy.eventually (p1pq_nhds_near hz h')] with n hn
    exact (p1hfC_ghost hA hn.1 hn.2.le).symm

/-- Convergence of the values of a jointly continuous map. -/
lemma p1hl_tendsto_two {X P : Type*} [TopologicalSpace X] [TopologicalSpace P] {f : P → X → X}
    (h : Continuous fun q : P × X => f q.1 q.2) {F : Filter ℕ} {c : ℕ → P} {c₀ : P} {x : ℕ → X}
    {x₀ : X} (hc : Tendsto c F (𝓝 c₀)) (hx : Tendsto x F (𝓝 x₀)) :
    Tendsto (fun n => f (c n) (x n)) F (𝓝 (f c₀ x₀)) :=
  (h.tendsto (c₀, x₀)).comp (hc.prodMk_nhds hx)

/-- `M_{c_n}(x_n) → M_c(x)`. -/
lemma p1hl_mob_tendsto {c : ℕ → p1Conf3} {c₀ : p1Conf3} {x : ℕ → S2} {x₀ : S2}
    (hc : Tendsto c l (𝓝 c₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun n => p1Mob (c n) (x n)) l (𝓝 (p1Mob c₀ x₀)) := by
  have h1 : Continuous fun q : p1Conf3 × S2 => p1Mob q.1 q.2 := contMDiff_p1Mob.continuous
  exact p1hl_tendsto_two h1 hc hx

end Twist

/-! ## 2. The marked points -/

section Marks

variable {a : ℕ → ℂ} (ha0 : ∀ n, a n ≠ 0) (hah : ∀ n, ‖a n‖ < 1 / 2)
  {z : ℕ → Fin 3 → S22} (hc : ∀ n i, P1nmInCore (z n i)) {z₀ : Fin 3 → S22}
  (hz : P1pqMarks l z z₀)

include hz in
/-- The marked points in the coordinate of the first sphere. -/
lemma p1hl_mk_main (ha : Tendsto a l (𝓝 0)) (i : Fin 3) :
    Tendsto (fun n => (p1pqMinv (ha0 n) (hah n)).φ (nodeSaMarkM (a n) (z n) (hc n) i)) l
      (𝓝 (Sum.elim id (fun _ => pt 2) (z₀ i))) := by
  simp only [p1pqMinv_mark]
  rcases hz i with ⟨y, y₀, hy₀, hy, e₀, e⟩ | ⟨y, y₀, hy₀, hy, e₀, e⟩
  · simp only [e, e₀]; exact hy
  · simp only [e, e₀]
    refine (p1pq_Theta_sep ha0 ha hy hy₀).congr' ?_
    filter_upwards [hy.eventually (isOpen_ne.mem_nhds hy₀)] with n hn
    exact (p1pqMk_inr _ hn).symm

include hz in
/-- The marked points in the coordinate of the second sphere. -/
lemma p1hl_mk_ghost (ha : Tendsto a l (𝓝 0)) (i : Fin 3) :
    Tendsto (fun n => p1cgTheta (a n) ((p1pqMinv (ha0 n) (hah n)).φ
      (nodeSaMarkM (a n) (z n) (hc n) i))) l (𝓝 (Sum.elim (fun _ => pt 2) id (z₀ i))) := by
  simp only [p1pqMinv_mark]
  rcases hz i with ⟨y, y₀, hy₀, hy, e₀, e⟩ | ⟨y, y₀, hy₀, hy, e₀, e⟩
  · simp only [e, e₀]; exact p1pq_Theta_sep ha0 ha hy hy₀
  · simp only [e, e₀]
    refine hy.congr fun n => ?_
    have := p1pq_core_disc (hc n i)
    rw [e n] at this
    exact (p1cgTheta_core2 (a n) this).symm

include hz in
/-- The marked points for `a_n → a ≠ 0`. -/
lemma p1hl_mk_fixed {a₀ : ℂ} (ha₀ : a₀ ≠ 0) (ha : Tendsto a l (𝓝 a₀)) (i : Fin 3) :
    Tendsto (fun n => (p1pqMinv (ha0 n) (hah n)).φ (nodeSaMarkM (a n) (z n) (hc n) i)) l
      (𝓝 (p1pqMk a₀ (z₀ i))) := by
  simp only [p1pqMinv_mark]
  rcases hz i with ⟨y, y₀, hy₀, hy, e₀, e⟩ | ⟨y, y₀, hy₀, hy, e₀, e⟩
  · simp only [e, e₀]; exact hy
  · simp only [e, e₀]
    rw [p1pqMk_inr _ hy₀]
    refine (p1pq_Theta_tendsto ha₀ ha ha0 hy).congr' ?_
    filter_upwards [hy.eventually (isOpen_ne.mem_nhds hy₀)] with n hn
    exact (p1pqMk_inr _ hn).symm

end Marks

/-! ## 3. The limits of the maps -/

section One

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {r : ℝ}
  (hR : P1NFRad hA δ h0 hmono hD p1Std r) {T : P1hdTw twoSpheres} {ρ : ℝ} (hT : P1hfFlat T ρ)
  {a : ℕ → ℂ} (ha0 : ∀ n, a n ≠ 0) (hah : ∀ n, ‖a n‖ < 1 / 2)
  (hth : ∀ n, Real.exp (-Real.pi * glLength (a n)) ≤ ρ)
  {v : ℕ → (p1NEuSc hA δ h0 hmono hD) 0} {w : (p1NEuSc hA δ h0 hmono hD) 0} {r' : ℝ}
  (hv : ∀ n, ‖v n‖ ≤ r') (hvw : P1pqWk l v w) (hw : ‖w‖ < r)
  {z : ℕ → Fin 3 → S22} (hc : ∀ n i, P1nmInCore (z n i)) {z₀ : Fin 3 → S22}
  (hz₀ : Injective z₀) (hz : P1pqMarks l z z₀)

local notation "ηη" => p1NEta hA δ h0 hmono hD

local notation "W₀" => p1NPre p1NLoc (p1NEta hA δ h0 hmono hD w)

/-- The sequence of the glued maps on the spheres `S_{a_n}`. -/
abbrev p1hlTwU (T : P1hdTw twoSpheres) (β : ℝ → ℝ) (a : ℕ → ℂ)
    (v : ℕ → (p1NEuSc hA δ h0 hmono hD) 0) (n : ℕ) : S2 → S2 :=
  p1hfMapSa T β (a n) (p1NEta hA δ h0 hmono hD (v n))

lemma p1hl_twU (n : ℕ) (y : S2) : p1hlTwU T β a v n y =
    p1hfGl T β (a n) (p1NPre p1NLoc (ηη (v n))) ((p1pqMinv (ha0 n) (hah n)).φ y) := by
  rw [p1pqMinv_φ]; rfl

include hδ0 hβ hR hT ha0 hah hth hv hvw hw hz₀ hz in
/-- **The limit for `a_n → 0`** is the nodal object `(S² ⊔ S², z, M_A ∘ exp_{u₀}(η))`. -/
theorem p1hl_tw_zero {d : ℝ} (ha : Tendsto a l (𝓝 0)) (hone : ∀ i j y y', z₀ i = Sum.inl y →
    z₀ j = Sum.inl y' → i = j)
    (hne : ∃ y y', p1hfMap0 T (ηη w) (Sum.inl y) ≠ p1hfMap0 T (ηη w) (Sum.inl y'))
    {α : StableMap omS2 3 3 d} {hn} (hα : α.dom = twoSpheres.setMarked z₀ hz₀ hn)
    (hu : HEq α.u (p1hfMap0 T (ηη w))) :
    P1pqNod l (p1hlTwU T β a v) (fun n => nodeSaMarkM (a n) (z n) (hc n)) α := by
  set lA : Fin 3 → S2 := fun i => Sum.elim id (fun _ => pt 2) (z₀ i) with hlA
  set lG : Fin 3 → S2 := fun i => Sum.elim (fun _ => pt 2) id (z₀ i) with hlG
  have hadm := hR.glu w hw
  have hWm := p1NPre_matching p1NLoc (p1NEta_spec hA δ h0 hmono hD w).2.1
  have hWc : Continuous W₀ := p1pq_pre_continuous hR hw
  have hWg : ∀ y, W₀ (Sum.inr y) ≠ -pt 2 := fun y => p1pq_pre_ghost y hadm
  have hW := p1pq_pre_conv hδ0 hv hvw
  have hside : ∀ i, (lA i = pt 2 ∧ lG i ≠ pt 2) ∨ (lA i ≠ pt 2 ∧ lG i = pt 2) := by
    intro i
    rcases hz i with ⟨y, y₀, hy₀, -, e₀, -⟩ | ⟨y, y₀, hy₀, -, e₀, -⟩
    · right; simp only [hlA, hlG, e₀]; exact ⟨hy₀, rfl⟩
    · left; simp only [hlA, hlG, e₀]; exact ⟨rfl, hy₀⟩
  have hinj : Injective lG := by
    intro i j hij
    rcases hz i with ⟨y, y₀, hy₀, -, e₀, -⟩ | ⟨y, y₀, hy₀, -, e₀, -⟩ <;>
    rcases hz j with ⟨y', y₀', hy₀', -, e₀', -⟩ | ⟨y', y₀', hy₀', -, e₀', -⟩
    · exact hone i j _ _ e₀ e₀'
    · simp only [hlG, e₀, e₀'] at hij; exact absurd hij.symm hy₀'
    · simp only [hlG, e₀, e₀'] at hij; exact absurd hij hy₀
    · simp only [hlG, e₀, e₀'] at hij
      exact hz₀ (by rw [e₀, e₀']; exact congrArg _ hij)
  have hact : Continuous (p1hfMap0 T (ηη w)) := T.act_continuous hWc
  refine Or.inl ⟨p1pqT1OfU (fun n => p1pqMinv (ha0 n) (hah n))
    (fun n => p1MAutComp (p1pqMinv (ha0 n) (hah n)) (p1pqThAut (a n)))
    (uA := fun y => p1hfMap0 T (ηη w) (Sum.inl y)) (uG := fun y => p1hfMap0 T (ηη w) (Sum.inr y))
    (ν := p1hfMap0 T (ηη w) (Sum.inl (pt 2)))
    (hact.comp continuous_inl) (hact.comp continuous_inr)
    (fun y x hy hx => ?_) (fun y x hy hx => ?_) (fun y hy hy' => ?_)
    (fun y x hy hx => p1pq_Theta_sep ha0 ha hy hx) lA lG
    (p1hl_mk_main ha0 hah hc hz ha) (p1hl_mk_ghost ha0 hah hc hz ha) hinj hside hne,
    z₀, hz₀, hn, hα, hu.trans (heq_of_eq ?_), fun i => ?_⟩
  · simp only [p1hl_twU ha0 hah]
    refine p1hl_mob_tendsto (p1hl_C_main hT ha0 hth ha hy hx) ?_
    exact (hW _ _ ((continuous_inl.tendsto x).comp hy)).congr'
      ((p1pq_gl_far hβ ha0 ha _ hy hx).mono fun n hn => hn.symm)
  · simp only [p1hl_twU ha0 hah]
    have h1 := hW _ _ ((continuous_inr.tendsto x).comp hy)
    refine p1hl_mob_tendsto (p1hl_C_ghost hT ha0 hth ha hy hx) (h1.congr' ?_)
    exact (p1pq_gl_inner hβ ha0 ha _ hy hx
      (h1.eventually (isOpen_ne.mem_nhds (hWg x)))).mono fun n hn => hn.symm
  · simp only [p1hl_twU ha0 hah]
    have h1 := hW _ _ ((continuous_inl.tendsto (pt 2)).comp hy)
    have h2 := hW _ _ ((continuous_inr.tendsto (pt 2)).comp hy')
    rw [← hWm] at h2
    refine p1hl_mob_tendsto (p1hl_C_neck hT hy hy') ?_
    exact p1pq_gl_neck hβ (a := a) _ (by rw [hWm]; exact hWg _)
      (hy.eventually (isOpen_ne.mem_nhds (pt_ne_neg 2))) h1 h2
  · funext x
    rcases x with x | x <;> rfl
  · change (lA i = pt 2 ∧ z₀ i = Sum.inr (lG i)) ∨ (lG i = pt 2 ∧ z₀ i = Sum.inl (lA i))
    rcases hz i with ⟨y, y₀, hy₀, -, e₀, -⟩ | ⟨y, y₀, hy₀, -, e₀, -⟩
    · right; simp only [hlA, hlG, e₀]; exact ⟨rfl, rfl⟩
    · left; simp only [hlA, hlG, e₀]; exact ⟨rfl, rfl⟩

include hδ0 hβ hR hT ha0 hah hth hv hvw hw hz₀ hz in
/-- **The limit for `a_n → a ≠ 0`** is the glued map of `(a, η)` on `S_a`. -/
theorem p1hl_tw_ne {d : ℝ} {a₀ : ℂ} (ha₀ : a₀ ≠ 0) (hah₀ : ‖a₀‖ < 1 / 2)
    (hth₀ : Real.exp (-Real.pi * glLength a₀) ≤ ρ) (ha : Tendsto a l (𝓝 a₀))
    (hc₀ : ∀ i, P1nmInCore (z₀ i)) {α : StableMap omS2 3 3 d}
    (hα : P1pqRead α (p1hfMapSa T β a₀ (ηη w)) (nodeSaMarkM a₀ z₀ hc₀)) :
    P1hlOne l (p1hlTwU T β a v) (fun n => nodeSaMarkM (a n) (z n) (hc n)) α := by
  have hadm := hR.glu w hw
  have hsm := p1ng_small_of p1nf_small ha₀ hah₀
  have hW₀c : Continuous W₀ := p1pq_pre_continuous hR hw
  have hgl : Continuous (p1NGl β a₀ W₀) :=
    p1cg_continuous_gl hβ a₀ hW₀c (r := 1 / 2) (by linarith)
      (fun y hy h => p1pq_pre_main hy h) (fun y => p1pq_pre_ghost y hadm)
  have hconv := p1pq_gl_fixed hβ ha₀ ha ha0 (p1pq_pre_conv hδ0 hv hvw) (r := 1 / 2) (by linarith)
    (fun y hy h => p1pq_pre_main hy h) (fun y => p1pq_pre_ghost y hadm)
  have hC := p1hl_C_fixed hT ha0 hth ha₀ hth₀ ha
  set M := p1pqMinv ha₀ hah₀ with hM
  have hlim : ∀ i, M.ψ (p1pqMk a₀ (z₀ i)) = nodeSaMarkM a₀ z₀ hc₀ i := fun i => by
    rw [← p1pqMinv_mark ha₀ hah₀ hc₀ i]; exact M.left _
  have hU : ∀ n y, p1hlTwU T β a v n y = p1hfGl T β (a n) (p1NPre p1NLoc (ηη (v n)))
      (M.φ ((p1MAutComp (p1pqMinv (ha0 n) (hah n)) M.symm).φ y)) := fun n y => by
    rw [p1hl_twU ha0 hah]
    exact congrArg _ (M.right _).symm
  have hv₀ : p1hfMapSa T β a₀ (ηη w) = fun y => p1hfGl T β a₀ W₀ (M.φ y) := funext fun y => by
    rw [hM, p1pqMinv_φ]; rfl
  have hgc : Continuous (p1hfGl T β a₀ W₀) := by
    have h1 : Continuous ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
        fun y => ((p1hfC T a₀ y, p1NGl β a₀ W₀ y) : p1Conf3 × S2)) :=
      contMDiff_p1Mob.continuous.comp ((p1hfC_smooth hT hth₀).continuous.prodMk hgl)
    exact h1
  refine ⟨p1pqT0OfU (fun n => p1MAutComp (p1pqMinv (ha0 n) (hah n)) M.symm)
    (V := fun n y => p1hfGl T β (a n) (p1NPre p1NLoc (ηη (v n))) (M.φ y))
    (v := fun y => p1hfGl T β a₀ W₀ (M.φ y)) hU (fun y x hy => ?_)
    (hgc.comp M.smooth_φ.continuous) (nodeSaMarkM a₀ z₀ hc₀) (fun i => ?_) ?_, ?_⟩
  · have h1 := (M.smooth_φ.continuous.tendsto x).comp hy
    exact p1hl_mob_tendsto (hC _ _ h1) (hconv _ _ h1)
  · rw [← hlim i]
    exact (M.smooth_ψ.continuous.tendsto _).comp (p1hl_mk_fixed ha0 hah hc hz ha₀ ha i)
  · obtain ⟨hi, -⟩ := hα
    exact hi
  · rw [hv₀] at hα
    exact hα

end One

end GWMemoir
