import SFT.Building.StraightenSplitChain

/-!
# The necks of two gluings of the same surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

A surface `T` is glued from pieces at pairs of ends (`IsEndGluing`). Around every end `e` there are thin connected open sets `V_i(e)`, `i ≤ 4`, in `T`, disjoint from each other, and the gluing map carries the circle of radius `t_i` around `e` into `V_i(e)`. Then the sets `V_i(e)` determine which ends are glued with each other.

* `Necks`: the regions of a gluing at the ends, up to the circle in `V₃(e)`, and connected sets which join `V₁(e)` to `V₁(s(e))`. Here `s(e)` is the end which is glued with `e`, and `s(e) = e` if nothing is glued at `e`.
* **`Necks.s_eq`**, `Necks.sub`: two gluings with the same sets `V₁`, `V₃` have the same pairs, and the connected sets of the one lie in the regions of the other.
* `NeckData`: coordinates `j_e` around the ends, independent of the gluing, with a bounded ratio to the coordinates of the gluing; **`NeckData.shell`**: `V_i(e)` lies in the image of the shell `t_{i-1} < |ζ| < t_{i+1}`.
* **`NeckData.necks`**: the regions exist.
-/

set_option autoImplicit false

open Set Filter Topology Metric Function

noncomputable section

namespace SFT

variable {S T E 𝓔 : Type}

/-! ## 1. Regions -/

/-- **The regions of a gluing at the ends.** -/
structure Necks [TopologicalSpace T] (V₁ V₃ : 𝓔 → Set T) where
  /-- the end which is glued with `e`, or `e` itself -/
  s : 𝓔 → 𝓔
  B : 𝓔 → Set T
  M : 𝓔 → Set T
  isOpen_B : ∀ e, IsOpen (B e)
  closure_B : ∀ e, closure (B e) ⊆ B e ∪ ⋃ e', V₃ e'
  sub_B : ∀ e, V₁ e ⊆ B e
  mem_B : ∀ e e', (V₁ e' ∩ B e).Nonempty → e' = e ∨ e' = s e
  conn_M : ∀ e, IsPreconnected (M e)
  off_M : ∀ e e', Disjoint (M e) (V₃ e')
  meets : ∀ e, (V₁ e ∩ M e).Nonempty
  meets_s : ∀ e, (V₁ (s e) ∩ M e).Nonempty

namespace Necks

variable [TopologicalSpace T] {V₁ V₃ : 𝓔 → Set T}

/-- A connected set which avoids the sets `V₃` and meets a region lies in it. -/
theorem subset_of_conn (N : Necks V₁ V₃) {e : 𝓔} {M : Set T} (hM : IsPreconnected M) (h : (M ∩ N.B e).Nonempty) (hV : ∀ e', Disjoint M (V₃ e')) : M ⊆ N.B e := by
  refine hM.subset_of_closure_inter_subset (N.isOpen_B e) h ?_
  rintro x ⟨h1, h2⟩
  rcases N.closure_B e h1 with h3 | h3
  · exact h3
  · obtain ⟨e', h4⟩ := mem_iUnion.1 h3
    exact (disjoint_left.1 (hV e') h2 h4).elim

/-- **The connected sets of one gluing lie in the regions of the other.** -/
theorem sub (N N' : Necks V₁ V₃) (e : 𝓔) : N'.M e ⊆ N.B e := by
  obtain ⟨x, h1, h2⟩ := N'.meets e
  exact N.subset_of_conn (N'.conn_M e) ⟨x, h2, N.sub_B e h1⟩ (N'.off_M e)

theorem s_or (N N' : Necks V₁ V₃) (e : 𝓔) : N'.s e = e ∨ N'.s e = N.s e := by
  obtain ⟨x, h1, h2⟩ := N'.meets_s e
  exact N.mem_B e _ ⟨x, h1, N.sub N' e h2⟩

/-- **Two gluings with the same sets `V₁`, `V₃` have the same pairs.** -/
theorem s_eq (N N' : Necks V₁ V₃) (e : 𝓔) : N'.s e = N.s e := by
  rcases N.s_or N' e with h | h
  · rcases N'.s_or N e with h' | h'
    · rw [h, h']
    · exact h'.symm
  · exact h

end Necks

/-! ## 2. The data of a gluing -/

/-- **A gluing with coordinates `j_e` around the ends.** The ends are indexed by `ε : 𝓔 → E`; `k_e` is the inverse of the coordinate `h_e` of the gluing; `|h_e|` and `κ |ζ|` have a ratio between `1/2` and `2`. The radii are `t₀ 5^i`. -/
structure NeckData [TopologicalSpace S] [TopologicalSpace T] (𝔇 : EndDiscs S E) (𝔓 : EndPairs E) (r : ℝ) (Θ : S → T) (R : Set T) (ε : 𝓔 → E) (j k : 𝓔 → ℂ → S) (κ t₀ : ℝ) : Prop where
  glue : IsEndGluing r univ 𝔇 𝔓 Θ R
  r_pos : 0 < r
  κ_pos : 1 ≤ κ
  t_pos : 0 < t₀
  /-- the discs up to the radius `t₅` lie in the discs of the gluing, and `r` is small -/
  small : 4 * κ * (t₀ * 5 ^ 5) ≤ 1
  r_lt : 2 * r < κ * t₀
  ε_inj : Injective ε
  ε_onto : ∀ x ∈ 𝔓.A, ∃ e, ε e = x
  disj : ∀ e e' p, p ∈ 𝔇.D (ε e) → p ∈ 𝔇.D (ε e') → e = e'
  isOpen_D : ∀ e, IsOpen (𝔇.D (ε e))
  cont_h : ∀ e, ContinuousOn (𝔇.h (ε e)) (𝔇.D (ε e))
  k_mem : ∀ e w, ‖w‖ < 1 → k e w ∈ 𝔇.D (ε e) ∧ 𝔇.h (ε e) (k e w) = w
  k_onto : ∀ e, ∀ p ∈ 𝔇.D (ε e), ∃ w, ‖w‖ < 1 ∧ k e w = p
  k_cont : ∀ e, ContinuousOn (k e) (ball 0 1)
  j_cont : ∀ e, ContinuousOn (j e) (ball 0 1)
  j_inj : ∀ e, InjOn (j e) (ball 0 1)
  j_open : ∀ e, ∀ U ⊆ ball (0 : ℂ) 1, IsOpen U → IsOpen (j e '' U)
  zero : ∀ e, k e 0 = j e 0
  ratio : ∀ e w, ‖w‖ < 1 → ∃ ζ : ℂ, ‖ζ‖ < 1 ∧ k e w = j e ζ ∧ κ * ‖ζ‖ ≤ 2 * ‖w‖ ∧ ‖w‖ ≤ 2 * κ * ‖ζ‖
  cont : ContinuousOn Θ (𝔓.dom 𝔇 r univ)
  isOpen_dom : IsOpen (𝔓.dom 𝔇 r univ)
  isOpen_map : ∀ U ⊆ 𝔓.dom 𝔇 r univ, IsOpen U → IsOpen (Θ '' U)

/-- **Thin connected sets around the images of the circles** `|ζ| = t₀ 5^i`, `i ≤ 4`. -/
structure IsThin [TopologicalSpace T] (V : ℕ → 𝓔 → Set T) (Θ : S → T) (j : 𝓔 → ℂ → S) (t₀ : ℝ) : Prop where
  conn : ∀ i ≤ 4, ∀ e, IsPreconnected (V i e)
  disj : ∀ i ≤ 4, ∀ i' ≤ 4, ∀ e e', (V i e ∩ V i' e').Nonempty → i = i' ∧ e = e'
  circle : ∀ i ≤ 4, ∀ e, ∀ ζ : ℂ, ‖ζ‖ = t₀ * 5 ^ i → Θ (j e ζ) ∈ V i e

namespace NeckData

variable [TopologicalSpace S] [TopologicalSpace T] {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {r : ℝ} {Θ : S → T} {R : Set T} {ε : 𝓔 → E} {j k : 𝓔 → ℂ → S} {κ t₀ : ℝ}
  (N : NeckData 𝔇 𝔓 r Θ R ε j k κ t₀)

section Radii

include N

theorem κ0 : 0 < κ := one_pos.trans_le N.κ_pos

theorem rad_pos (i : ℕ) : 0 < t₀ * 5 ^ i := mul_pos N.t_pos (by positivity)

omit N in
theorem rad_le (ht : 0 < t₀) {i i' : ℕ} (h : i ≤ i') : t₀ * 5 ^ i ≤ t₀ * 5 ^ i' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) ht.le

theorem κrad_le {i : ℕ} (h : i ≤ 5) : 4 * κ * (t₀ * 5 ^ i) ≤ 1 :=
  (mul_le_mul_of_nonneg_left (rad_le N.t_pos h) (by linarith [N.κ0])).trans N.small

theorem rad_lt_one {i : ℕ} (h : i ≤ 5) : t₀ * 5 ^ i < 1 := by
  have h1 := N.κrad_le h
  have h2 := N.rad_pos i
  nlinarith [N.κ_pos]

theorem r_lt_one : r < 1 := by
  have h1 := N.κrad_le (i := 0) (by norm_num)
  have h2 := N.r_lt
  norm_num at h1
  linarith

/-- **The small discs around the ends lie in the discs of the gluing.** -/
theorem exists_w [T2Space S] (e : 𝓔) {ζ : ℂ} (hζ : 4 * κ * ‖ζ‖ < 1) : ∃ w : ℂ, ‖w‖ < 1 ∧ k e w = j e ζ ∧ κ * ‖ζ‖ ≤ 2 * ‖w‖ ∧ ‖w‖ ≤ 2 * κ * ‖ζ‖ := by
  have hκ := N.κ0
  set ρ : ℝ := 1 / (4 * κ) with hρ
  have h4 : 0 < 4 * κ := by linarith
  have hb : ∀ ζ : ℂ, ζ ∈ ball (0 : ℂ) ρ ↔ 4 * κ * ‖ζ‖ < 1 := fun ζ => by rw [mem_ball_zero_iff, hρ, lt_div_iff₀ h4, mul_comm]
  have hρ1 : ball (0 : ℂ) ρ ⊆ ball 0 1 := ball_subset_ball (by rw [hρ, div_le_one h4]; linarith [N.κ_pos])
  have key : ∀ ζ ∈ ball (0 : ℂ) ρ, ∀ w : ℂ, ‖w‖ < 1 → k e w = j e ζ → κ * ‖ζ‖ ≤ 2 * ‖w‖ ∧ ‖w‖ ≤ 2 * κ * ‖ζ‖ := fun ζ hζ w hw h => by
    obtain ⟨ζ', h1, h2, h3, h4⟩ := N.ratio e w hw
    obtain rfl := N.j_inj e (mem_ball_zero_iff.2 h1) (hρ1 hζ) (h2.symm.trans h)
    exact ⟨h3, h4⟩
  have hc : IsClosed (k e '' closedBall 0 (1 / 2)) := ((isCompact_closedBall _ _).image_of_continuousOn ((N.k_cont e).mono (closedBall_subset_ball (by norm_num)))).isClosed
  have hj := (N.j_cont e).mono hρ1
  have hu : IsOpen (ball (0 : ℂ) ρ ∩ j e ⁻¹' 𝔇.D (ε e)) := hj.isOpen_inter_preimage isOpen_ball (N.isOpen_D e)
  have hv : IsOpen (ball (0 : ℂ) ρ ∩ j e ⁻¹' (k e '' closedBall 0 (1 / 2))ᶜ) := hj.isOpen_inter_preimage isOpen_ball hc.isOpen_compl
  have half : ∀ ζ ∈ ball (0 : ℂ) ρ, j e ζ ∈ 𝔇.D (ε e) → j e ζ ∈ k e '' closedBall 0 (1 / 2) := fun ζ hζ h => by
    obtain ⟨w, h1, h2⟩ := N.k_onto e _ h
    refine ⟨w, mem_closedBall_zero_iff.2 ?_, h2⟩
    have h3 := (key ζ hζ w h1 h2).2
    have h5 := (hb ζ).1 hζ
    linarith
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := (hb 0).2 (by simp)
  have hsub : ball (0 : ℂ) ρ ⊆ ball (0 : ℂ) ρ ∩ j e ⁻¹' 𝔇.D (ε e) := by
    refine (convex_ball (0 : ℂ) ρ).isPreconnected.subset_left_of_subset_union hu hv ?_ ?_ ⟨0, h0, h0, ?_⟩
    · rw [disjoint_left]
      rintro ζ ⟨h1, h2⟩ ⟨-, h3⟩
      exact h3 (half ζ h1 h2)
    · intro ζ hζ
      by_cases h : j e ζ ∈ 𝔇.D (ε e)
      · exact Or.inl ⟨hζ, h⟩
      · refine Or.inr ⟨hζ, fun ⟨w, h1, h2⟩ => h ?_⟩
        rw [← h2]
        exact (N.k_mem e w ((mem_closedBall_zero_iff.1 h1).trans_lt (by norm_num))).1
    · have h1 : j e 0 ∈ 𝔇.D (ε e) := by rw [← N.zero e]; exact (N.k_mem e 0 (by simp)).1
      exact h1
  have hζ' := (hb ζ).2 hζ
  obtain ⟨w, h1, h2⟩ := N.k_onto e _ (hsub hζ').2
  exact ⟨w, h1, h2, key ζ hζ' w h1 h2⟩

/-- The same for the coordinate `h_e`. -/
theorem coord [T2Space S] (e : 𝓔) {ζ : ℂ} (hζ : 4 * κ * ‖ζ‖ < 1) : j e ζ ∈ 𝔇.D (ε e) ∧ κ * ‖ζ‖ ≤ 2 * ‖𝔇.h (ε e) (j e ζ)‖ ∧ ‖𝔇.h (ε e) (j e ζ)‖ ≤ 2 * κ * ‖ζ‖ := by
  obtain ⟨w, h1, h2, h3, h4⟩ := N.exists_w e hζ
  obtain ⟨h5, h6⟩ := N.k_mem e w h1
  rw [← h2, h6]
  exact ⟨h5, h3, h4⟩

theorem four_lt {ζ : ℂ} {i : ℕ} (hi : i ≤ 4) (h : ‖ζ‖ ≤ t₀ * 5 ^ i) : 4 * κ * ‖ζ‖ < 1 := by
  have h1 := N.κrad_le (i := i + 1) (by omega)
  have h2 := N.rad_pos i
  have h3 := N.κ0
  rw [pow_succ] at h1
  have h4 : κ * ‖ζ‖ ≤ κ * (t₀ * 5 ^ i) := mul_le_mul_of_nonneg_left h h3.le
  have h5 : 0 < κ * (t₀ * 5 ^ i) := by positivity
  nlinarith

end Radii

/-! ## 3. The pairs -/

open Classical in
/-- **The end which is glued with `e`**, or `e` itself if nothing is glued at `e`. -/
def partner (N : NeckData 𝔇 𝔓 r Θ R ε j k κ t₀) (e : 𝓔) : 𝓔 := if h : ε e ∈ 𝔓.A ∧ 𝔓.c (ε e) ≠ 0 then (N.ε_onto _ (N.glue.pairs.mem _ h.1)).choose else e

include N

theorem ε_partner {e : 𝓔} (h : ε e ∈ 𝔓.A ∧ 𝔓.c (ε e) ≠ 0) : ε (N.partner e) = 𝔓.σ (ε e) := by
  rw [partner, dif_pos h]; exact (N.ε_onto _ (N.glue.pairs.mem _ h.1)).choose_spec

theorem partner_of_not {e : 𝓔} (h : ¬ (ε e ∈ 𝔓.A ∧ 𝔓.c (ε e) ≠ 0)) : N.partner e = e := dif_neg h

theorem partner_eq_iff {e : 𝓔} : N.partner e = e ↔ ¬ (ε e ∈ 𝔓.A ∧ 𝔓.c (ε e) ≠ 0) := by
  refine ⟨fun h h' => ?_, N.partner_of_not⟩
  have h1 := N.ε_partner h'
  rw [h] at h1
  exact N.glue.pairs.ne _ h'.1 h1.symm

theorem open_partner {e : 𝓔} (h : ε e ∈ 𝔓.A ∧ 𝔓.c (ε e) ≠ 0) : ε (N.partner e) ∈ 𝔓.A ∧ 𝔓.c (ε (N.partner e)) ≠ 0 := by
  rw [N.ε_partner h, N.glue.pairs.c_σ _ h.1]
  exact ⟨N.glue.pairs.mem _ h.1, h.2⟩

theorem partner_partner (e : 𝓔) : N.partner (N.partner e) = e := by
  by_cases h : ε e ∈ 𝔓.A ∧ 𝔓.c (ε e) ≠ 0
  · refine N.ε_inj ?_
    rw [N.ε_partner (N.open_partner h), N.ε_partner h, N.glue.pairs.invol _ h.1]
  · rw [N.partner_of_not h, N.partner_of_not h]

/-- **The points which are identified.** -/
theorem eq_or {p q : S} (hp : p ∈ 𝔓.dom 𝔇 r univ) (hq : q ∈ 𝔓.dom 𝔇 r univ) (h : Θ p = Θ q) :
    p = q ∨ ∃ e, (ε e ∈ 𝔓.A ∧ 𝔓.c (ε e) ≠ 0) ∧ p ∈ 𝔇.D (ε e) ∧ q ∈ 𝔇.D (ε (N.partner e)) ∧ ‖𝔇.h (ε e) p‖ < r ∧ ‖𝔇.h (ε (N.partner e)) q‖ < r ∧ 𝔇.h (ε e) p * 𝔇.h (ε (N.partner e)) q = 𝔓.c (ε e) := by
  rcases (N.glue.eq_iff p hp q hq).1 h with h1 | ⟨x, hx, h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩
  · exact Or.inl h1
  · obtain ⟨e, rfl⟩ := N.ε_onto x hx
    exact Or.inr ⟨e, ⟨hx, h1⟩, h2, by rwa [N.ε_partner ⟨hx, h1⟩], h3, by rwa [N.ε_partner ⟨hx, h1⟩], by rwa [N.ε_partner ⟨hx, h1⟩]⟩

/-! ## 4. The shells -/

variable [T2Space S]

/-- The points of the discs outside the inner circle belong to the domain, and all points if nothing is glued. -/
theorem mem_dom {e : 𝓔} {ζ : ℂ} (h : ‖ζ‖ ≤ t₀ * 5 ^ 4) (h0 : (ε e ∈ 𝔓.A ∧ 𝔓.c (ε e) ≠ 0) → t₀ ≤ ‖ζ‖) : j e ζ ∈ 𝔓.dom 𝔇 r univ := by
  refine ⟨mem_univ _, fun x hx hc hp => ?_⟩
  obtain ⟨e', rfl⟩ := N.ε_onto x hx
  obtain ⟨h1, h2, -⟩ := N.coord e (N.four_lt le_rfl h)
  obtain rfl := N.disj _ _ _ h1 hp
  have h3 := N.glue.pairs.c_lt _ hx
  have h4 := h0 ⟨hx, hc⟩
  have h5 := N.r_lt
  have h6 : κ * t₀ ≤ κ * ‖ζ‖ := mul_le_mul_of_nonneg_left h4 N.κ0.le
  have h7 : r < ‖𝔇.h (ε e) (j e ζ)‖ := by linarith
  nlinarith [N.r_pos]

theorem coord_gt {e : 𝓔} {ζ : ℂ} (h : ‖ζ‖ ≤ t₀ * 5 ^ 4) (h0 : t₀ ≤ ‖ζ‖) : r < ‖𝔇.h (ε e) (j e ζ)‖ := by
  obtain ⟨-, h2, -⟩ := N.coord e (N.four_lt le_rfl h)
  have h6 : κ * t₀ ≤ κ * ‖ζ‖ := mul_le_mul_of_nonneg_left h0 N.κ0.le
  linarith [N.r_lt]

/-- A point outside the inner circle is not identified with another point. -/
theorem eq_of_shell {e : 𝓔} {ζ : ℂ} (h : ‖ζ‖ ≤ t₀ * 5 ^ 4) (h0 : t₀ ≤ ‖ζ‖) {p : S} (hp : p ∈ 𝔓.dom 𝔇 r univ) (hΘ : Θ p = Θ (j e ζ)) : p = j e ζ := by
  rcases N.eq_or (N.mem_dom h fun _ => h0) hp hΘ.symm with h1 | ⟨e', -, h2, -, h3, -⟩
  · exact h1.symm
  · obtain rfl := N.disj _ _ _ (N.coord e (N.four_lt le_rfl h)).1 h2
    exact absurd h3 (N.coord_gt h h0).le.not_gt

variable [T2Space T] {V : ℕ → 𝓔 → Set T} (hV : IsThin V Θ j t₀)
include hV

/-- **`V_i(e)` lies in the image of the shell** `t_{i-1} < |ζ| < t_{i+1}`. -/
theorem shell {i : ℕ} (hi : i + 2 ≤ 4) (e : 𝓔) : ∀ x ∈ V (i + 1) e, ∃ ζ : ℂ, t₀ * 5 ^ i < ‖ζ‖ ∧ ‖ζ‖ < t₀ * 5 ^ (i + 2) ∧ Θ (j e ζ) = x := by
  have ht := N.t_pos
  have r1 : t₀ * 5 ^ (i + 2) ≤ t₀ * 5 ^ 4 := rad_le ht hi
  have r0 : t₀ ≤ t₀ * 5 ^ i := by simpa using rad_le ht (Nat.zero_le i)
  have hb : ∀ ζ : ℂ, ‖ζ‖ ≤ t₀ * 5 ^ 4 → ζ ∈ ball (0 : ℂ) 1 := fun ζ h => mem_ball_zero_iff.2 (h.trans_lt (N.rad_lt_one (by norm_num)))
  have hd : ∀ ζ : ℂ, t₀ * 5 ^ i ≤ ‖ζ‖ → ‖ζ‖ ≤ t₀ * 5 ^ (i + 2) → j e ζ ∈ 𝔓.dom 𝔇 r univ := fun ζ h1 h2 => N.mem_dom (h2.trans r1) fun _ => r0.trans h1
  set A : Set ℂ := {ζ | t₀ * 5 ^ i < ‖ζ‖ ∧ ‖ζ‖ < t₀ * 5 ^ (i + 2)} with hA
  set C : Set ℂ := {ζ | t₀ * 5 ^ i ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ t₀ * 5 ^ (i + 2)} with hC
  have hAo : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hCc : IsCompact C := (isCompact_closedBall (0 : ℂ) (t₀ * 5 ^ (i + 2))).of_isClosed_subset ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun ζ h => mem_closedBall_zero_iff.2 h.2
  have hAC : A ⊆ C := fun ζ h => ⟨h.1.le, h.2.le⟩
  have hu : IsOpen (Θ '' (j e '' A)) := N.isOpen_map _ (by rintro _ ⟨ζ, h, rfl⟩; exact hd ζ h.1.le h.2.le) (N.j_open e A (fun ζ h => hb ζ (h.2.le.trans r1)) hAo)
  have hc : IsClosed (Θ '' (j e '' C)) := ((hCc.image_of_continuousOn ((N.j_cont e).mono fun ζ h => hb ζ (h.2.trans r1))).image_of_continuousOn (N.cont.mono (by rintro _ ⟨ζ, h, rfl⟩; exact hd ζ h.1 h.2))).isClosed
  have hsub : V (i + 1) e ⊆ Θ '' (j e '' A) := by
    refine (hV.conn (i + 1) (by omega) e).subset_of_closure_inter_subset hu ?_ ?_
    · have h1 : ‖((t₀ * 5 ^ (i + 1) : ℝ) : ℂ)‖ = t₀ * 5 ^ (i + 1) := by rw [Complex.norm_real, Real.norm_of_nonneg (N.rad_pos _).le]
      refine ⟨_, hV.circle (i + 1) (by omega) e _ h1, mem_image_of_mem _ (mem_image_of_mem _ ⟨?_, ?_⟩)⟩
      · rw [h1]; exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num) (by omega)) ht
      · rw [h1]; exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num) (by omega)) ht
    · rintro x ⟨h1, h2⟩
      obtain ⟨_, ⟨ζ, h3, rfl⟩, rfl⟩ := closure_minimal (image_mono (image_mono hAC)) hc h1
      rcases h3.1.eq_or_lt with h4 | h4
      · have := (hV.disj i (by omega) (i + 1) (by omega) e e ⟨_, hV.circle i (by omega) e ζ h4.symm, h2⟩).1
        omega
      rcases h3.2.eq_or_lt with h5 | h5
      · have := (hV.disj (i + 2) hi (i + 1) (by omega) e e ⟨_, hV.circle (i + 2) hi e ζ h5, h2⟩).1
        omega
      exact ⟨_, ⟨ζ, ⟨h4, h5⟩, rfl⟩, rfl⟩
  intro x hx
  obtain ⟨_, ⟨ζ, h, rfl⟩, h'⟩ := hsub hx
  exact ⟨ζ, h.1, h.2, h'⟩

/-! ## 5. The regions exist -/

omit [T2Space S] [T2Space T] hV in
theorem c_lt {e : 𝓔} (h : ε e ∈ 𝔓.A) : √‖𝔓.c (ε e)‖ < r := by
  rw [Real.sqrt_lt' N.r_pos]; exact N.glue.pairs.c_lt _ h

/-- A part of the disc of the gluing at `e`. -/
def ann (_ : NeckData 𝔇 𝔓 r Θ R ε j k κ t₀) (e : 𝓔) : Set ℂ := {w | ‖w‖ < 2.2 * κ * (t₀ * 5 ^ 1) ∧ ((ε e ∈ 𝔓.A ∧ 𝔓.c (ε e) ≠ 0) → √‖𝔓.c (ε e)‖ ≤ ‖w‖)}

omit [T2Space S] [T2Space T] hV in
theorem ann_lt {e : 𝓔} {w : ℂ} (h : w ∈ N.ann e) : ‖w‖ < 1 := by
  have h1 := N.κrad_le (i := 1) (by norm_num)
  have h2 := h.1
  have h3 := mul_pos N.κ0 (N.rad_pos 1)
  nlinarith

omit [T2Space S] [T2Space T] hV in
theorem isPreconnected_ann (e : 𝓔) : IsPreconnected (N.ann e) := by
  by_cases h : ε e ∈ 𝔓.A ∧ 𝔓.c (ε e) ≠ 0
  · have e1 : N.ann e = (fun z : ℝ × ℝ => (z.1 : ℂ) * Complex.exp (z.2 * Complex.I)) '' (Ico (√‖𝔓.c (ε e)‖) (2.2 * κ * (t₀ * 5 ^ 1)) ×ˢ univ) := by
      ext w
      constructor
      · intro hw
        exact ⟨(‖w‖, w.arg), ⟨⟨hw.2 h, hw.1⟩, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I w⟩
      · rintro ⟨⟨a, b⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
        have h3 : ‖(a : ℂ) * Complex.exp (b * Complex.I)‖ = a := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ((Real.sqrt_nonneg _).trans h1)]
        exact ⟨by rw [h3]; exact h2, fun _ => by rw [h3]; exact h1⟩
    rw [e1]
    exact ((convex_Ico _ _).prod convex_univ).isPreconnected.image _ (by fun_prop)
  · have e1 : N.ann e = ball 0 (2.2 * κ * (t₀ * 5 ^ 1)) := by
      ext w
      rw [mem_ball_zero_iff]
      exact ⟨fun h => h.1, fun h1 => ⟨h1, fun h2 => absurd h2 h⟩⟩
    rw [e1]; exact (convex_ball _ _).isPreconnected

omit [T2Space S] [T2Space T] hV in
theorem ann_dom {e : 𝓔} {w : ℂ} (h : w ∈ N.ann e) : k e w ∈ 𝔓.dom 𝔇 r univ := by
  refine ⟨mem_univ _, fun x hx hc hp => ?_⟩
  obtain ⟨e', rfl⟩ := N.ε_onto x hx
  obtain ⟨h1, h2⟩ := N.k_mem e w (N.ann_lt h)
  obtain rfl := N.disj _ _ _ h1 hp
  rw [h2]
  have h3 := h.2 ⟨hx, hc⟩
  have h4 := N.c_lt hx
  have h5 : 0 < √‖𝔓.c (ε e)‖ := Real.sqrt_pos.2 (norm_pos_iff.2 hc)
  have h6 := Real.mul_self_sqrt (norm_nonneg (𝔓.c (ε e)))
  nlinarith

omit [T2Space S] [T2Space T] hV in
theorem isPreconnected_ann_image (e : 𝓔) : IsPreconnected (Θ '' (k e '' N.ann e)) :=
  ((N.isPreconnected_ann e).image _ ((N.k_cont e).mono fun _ h => mem_ball_zero_iff.2 (N.ann_lt h))).image _ (N.cont.mono (by rintro _ ⟨w, h, rfl⟩; exact N.ann_dom h))

/-- The part of the disc does not meet `V₃`. -/
theorem ann_off {e e' : 𝓔} : Disjoint (Θ '' (k e '' N.ann e)) (V 3 e') := by
  rw [disjoint_left]
  rintro _ ⟨_, ⟨w, h, rfl⟩, rfl⟩ h1
  obtain ⟨ζ, h2, h3, h4⟩ := N.shell hV (i := 2) le_rfl e' _ h1
  have h5 : t₀ ≤ t₀ * 5 ^ 2 := by simpa using rad_le N.t_pos (Nat.zero_le 2)
  have h6 := N.eq_of_shell h3.le (h5.trans h2.le) (N.ann_dom h) h4.symm
  have h7 := N.coord e' (N.four_lt le_rfl h3.le)
  obtain rfl := N.disj _ _ _ (N.k_mem e w (N.ann_lt h)).1 (h6 ▸ h7.1)
  have h8 := h7.2.1
  rw [← h6, (N.k_mem e w (N.ann_lt h)).2] at h8
  have h9 := h.1
  have h10 : κ * (t₀ * 5 ^ 2) < κ * ‖ζ‖ := mul_lt_mul_of_pos_left h2 N.κ0
  have h11 := mul_pos N.κ0 N.t_pos
  norm_num at h9 h10
  nlinarith

omit [T2Space T] hV in
/-- The circle of radius `t₁` lies in this part. -/
theorem circle_ann (e : 𝓔) {ζ : ℂ} (h : ‖ζ‖ = t₀ * 5 ^ 1) : j e ζ ∈ k e '' N.ann e := by
  obtain ⟨w, h1, h2, h3, h4⟩ := N.exists_w e (N.four_lt (i := 1) (by norm_num) h.le)
  have h5 := mul_pos N.κ0 N.t_pos
  refine ⟨w, ⟨?_, fun h6 => ?_⟩, h2⟩
  · rw [h] at h4; norm_num at h4 ⊢; nlinarith
  · have h7 := N.c_lt h6.1
    have h8 := N.r_lt
    rw [h] at h3; norm_num at h3
    nlinarith

omit [T2Space S] [T2Space T] hV in
theorem ann_partner (e : 𝓔) : IsPreconnected (Θ '' (k e '' N.ann e) ∪ Θ '' (k (N.partner e) '' N.ann (N.partner e))) := by
  by_cases h : ε e ∈ 𝔓.A ∧ 𝔓.c (ε e) ≠ 0
  · set c := 𝔓.c (ε e) with hc
    have h0 : 0 < √‖c‖ := Real.sqrt_pos.2 (norm_pos_iff.2 h.2)
    have h1 := N.c_lt h.1
    have h2 : ‖((√‖c‖ : ℝ) : ℂ)‖ = √‖c‖ := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]
    have h3 : ‖c / ((√‖c‖ : ℝ) : ℂ)‖ = √‖c‖ := by rw [norm_div, h2, Real.div_sqrt]
    have h4 : c = 𝔓.c (ε (N.partner e)) := by rw [N.ε_partner h, N.glue.pairs.c_σ _ h.1]
    have h5 : √‖c‖ < 2.2 * κ * (t₀ * 5 ^ 1) := by
      have := N.r_lt
      have := mul_pos N.κ0 N.t_pos
      norm_num; nlinarith
    have a1 : ((√‖c‖ : ℝ) : ℂ) ∈ N.ann e := ⟨by rw [h2]; exact h5, fun _ => h2.ge⟩
    have a2 : c / ((√‖c‖ : ℝ) : ℂ) ∈ N.ann (N.partner e) := ⟨by rw [h3]; exact h5, fun _ => by rw [h3, h4]⟩
    refine (N.isPreconnected_ann_image e).union (Θ (k e ((√‖c‖ : ℝ) : ℂ))) (mem_image_of_mem _ (mem_image_of_mem _ a1)) ?_ (N.isPreconnected_ann_image _)
    refine ⟨_, mem_image_of_mem _ a2, ((N.glue.eq_iff _ (N.ann_dom a1) _ (N.ann_dom a2)).2 (Or.inr ⟨ε e, h.1, h.2, ?_, ?_, ?_⟩)).symm⟩
    · obtain ⟨b1, b2⟩ := N.k_mem e _ (N.ann_lt a1)
      exact ⟨b1, by rw [b2, h2]; exact h1⟩
    · obtain ⟨b1, b2⟩ := N.k_mem _ _ (N.ann_lt a2)
      rw [← N.ε_partner h]
      exact ⟨b1, by rw [b2, h3]; exact h1⟩
    · rw [← N.ε_partner h, (N.k_mem e _ (N.ann_lt a1)).2, (N.k_mem _ _ (N.ann_lt a2)).2]
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h0.ne')
  · rw [N.partner_of_not h, union_self]; exact N.isPreconnected_ann_image e

omit [T2Space S] [T2Space T] hV in
/-- The points of the region at `e`. -/
def reg (N : NeckData 𝔇 𝔓 r Θ R ε j k κ t₀) (e : 𝓔) : Set S := {p | p ∈ 𝔓.dom 𝔇 r univ ∧ ∃ e', (e' = e ∨ e' = N.partner e) ∧ ∃ ζ : ℂ, ‖ζ‖ < t₀ * 5 ^ 3 ∧ p = j e' ζ}

omit [T2Space S] [T2Space T] hV in
theorem isOpen_reg (e : 𝓔) : IsOpen (N.reg e) := by
  have e1 : N.reg e = 𝔓.dom 𝔇 r univ ∩ (j e '' ball 0 (t₀ * 5 ^ 3) ∪ j (N.partner e) '' ball 0 (t₀ * 5 ^ 3)) := by
    ext p
    constructor
    · rintro ⟨h, e', rfl | rfl, ζ, h1, rfl⟩
      · exact ⟨h, Or.inl ⟨ζ, mem_ball_zero_iff.2 h1, rfl⟩⟩
      · exact ⟨h, Or.inr ⟨ζ, mem_ball_zero_iff.2 h1, rfl⟩⟩
    · rintro ⟨h, ⟨ζ, h1, rfl⟩ | ⟨ζ, h1, rfl⟩⟩
      · exact ⟨h, e, Or.inl rfl, ζ, mem_ball_zero_iff.1 h1, rfl⟩
      · exact ⟨h, _, Or.inr rfl, ζ, mem_ball_zero_iff.1 h1, rfl⟩
  have h1 : ball (0 : ℂ) (t₀ * 5 ^ 3) ⊆ ball 0 1 := ball_subset_ball (N.rad_lt_one (by norm_num)).le
  rw [e1]
  exact N.isOpen_dom.inter ((N.j_open _ _ h1 isOpen_ball).union (N.j_open _ _ h1 isOpen_ball))

/-- The closed set which contains the part at `e` of the region. -/
def cl (_ : NeckData 𝔇 𝔓 r Θ R ε j k κ t₀) (e : 𝓔) : Set ℂ := {ζ | ‖ζ‖ ≤ t₀ * 5 ^ 3 ∧ ((ε e ∈ 𝔓.A ∧ 𝔓.c (ε e) ≠ 0) → √‖𝔓.c (ε e)‖ ≤ ‖𝔇.h (ε e) (j e ζ)‖)}

omit [T2Space T] hV in
theorem cl_dom {e : 𝓔} {ζ : ℂ} (h : ζ ∈ N.cl e) : j e ζ ∈ 𝔓.dom 𝔇 r univ := by
  refine ⟨mem_univ _, fun x hx hc hp => ?_⟩
  obtain ⟨e', rfl⟩ := N.ε_onto x hx
  obtain ⟨h1, -⟩ := N.coord e (N.four_lt (i := 3) (by norm_num) h.1)
  obtain rfl := N.disj _ _ _ h1 hp
  have h3 := h.2 ⟨hx, hc⟩
  have h4 := N.c_lt hx
  have h5 : 0 < √‖𝔓.c (ε e)‖ := Real.sqrt_pos.2 (norm_pos_iff.2 hc)
  have h6 := Real.mul_self_sqrt (norm_nonneg (𝔓.c (ε e)))
  nlinarith

omit hV in
theorem isClosed_cl (e : 𝓔) : IsClosed (Θ '' (j e '' N.cl e)) := by
  have h1 : closedBall (0 : ℂ) (t₀ * 5 ^ 3) ⊆ ball 0 1 := closedBall_subset_ball (N.rad_lt_one (by norm_num))
  have h2 : ContinuousOn (fun ζ => ‖𝔇.h (ε e) (j e ζ)‖) (closedBall 0 (t₀ * 5 ^ 3)) :=
    ((N.cont_h e).comp ((N.j_cont e).mono h1) fun ζ hζ => (N.coord e (N.four_lt (i := 3) (by norm_num) (mem_closedBall_zero_iff.1 hζ))).1).norm
  have h3 : IsCompact (N.cl e) := by
    by_cases h : ε e ∈ 𝔓.A ∧ 𝔓.c (ε e) ≠ 0
    · have e1 : N.cl e = closedBall 0 (t₀ * 5 ^ 3) ∩ (fun ζ => ‖𝔇.h (ε e) (j e ζ)‖) ⁻¹' Ici (√‖𝔓.c (ε e)‖) := by
        ext ζ
        rw [mem_inter_iff, mem_closedBall_zero_iff]
        exact ⟨fun h' => ⟨h'.1, h'.2 h⟩, fun h' => ⟨h'.1, fun _ => h'.2⟩⟩
      rw [e1]
      exact (isCompact_closedBall _ _).of_isClosed_subset (h2.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici) inter_subset_left
    · have e1 : N.cl e = closedBall 0 (t₀ * 5 ^ 3) := by
        ext ζ
        rw [mem_closedBall_zero_iff]
        exact ⟨fun h' => h'.1, fun h' => ⟨h', fun h'' => absurd h'' h⟩⟩
      rw [e1]; exact isCompact_closedBall _ _
  exact ((h3.image_of_continuousOn ((N.j_cont e).mono fun ζ h => h1 (mem_closedBall_zero_iff.2 h.1))).image_of_continuousOn (N.cont.mono (by rintro _ ⟨ζ, h, rfl⟩; exact N.cl_dom h))).isClosed

omit [T2Space T] hV in
/-- Every point of the region has a representative in the closed sets. -/
theorem reg_sub (e : 𝓔) : Θ '' N.reg e ⊆ Θ '' (j e '' N.cl e) ∪ Θ '' (j (N.partner e) '' N.cl (N.partner e)) := by
  have key : ∀ e' (ζ : ℂ), ‖ζ‖ < t₀ * 5 ^ 3 → j e' ζ ∈ 𝔓.dom 𝔇 r univ → Θ (j e' ζ) ∈ Θ '' (j e' '' N.cl e') ∪ Θ '' (j (N.partner e') '' N.cl (N.partner e')) := fun e' ζ hζ hd => by
    by_cases h : ζ ∈ N.cl e'
    · exact Or.inl (mem_image_of_mem _ (mem_image_of_mem _ h))
    obtain ⟨h1, h2⟩ : (ε e' ∈ 𝔓.A ∧ 𝔓.c (ε e') ≠ 0) ∧ ‖𝔇.h (ε e') (j e' ζ)‖ < √‖𝔓.c (ε e')‖ := by
      by_contra h1
      exact h ⟨hζ.le, fun h2 => not_lt.1 fun h3 => h1 ⟨h2, h3⟩⟩
    obtain ⟨a1, -⟩ := N.coord e' (N.four_lt (i := 3) (by norm_num) hζ.le)
    have a2 := hd.2 _ h1.1 h1.2 a1
    obtain ⟨q, b1, b2, b3⟩ := N.glue.exists_partner N.r_lt_one.le h1.1 a2
    rw [← N.ε_partner h1] at b1 b2 b3
    have h0 := Real.sqrt_pos.2 (norm_pos_iff.2 h1.2)
    have h6 := Real.mul_self_sqrt (norm_nonneg (𝔓.c (ε e')))
    have h7 := N.c_lt h1.1
    have b4 : √‖𝔓.c (ε e')‖ < ‖𝔇.h (ε (N.partner e')) q‖ := by
      have h8 := congrArg norm b2
      rw [norm_mul] at h8
      by_contra h9
      have := norm_nonneg (𝔇.h (ε e') (j e' ζ))
      nlinarith [not_lt.1 h9, norm_nonneg (𝔇.h (ε (N.partner e')) q)]
    have b5 : 𝔓.c (ε (N.partner e')) = 𝔓.c (ε e') := by rw [N.ε_partner h1, N.glue.pairs.c_σ _ h1.1]
    obtain ⟨w, c1, rfl⟩ := N.k_onto _ q b1
    rw [(N.k_mem _ _ c1).2] at b2 b3 b4
    obtain ⟨ζ', c2, c3, c4, c5⟩ := N.ratio _ w c1
    have c6 : ‖ζ'‖ ≤ t₀ * 5 ^ 3 := by
      have h8 : κ * ‖ζ'‖ ≤ κ * t₀ := by linarith [N.r_lt]
      exact (le_of_mul_le_mul_left h8 N.κ0).trans (by simpa using rad_le N.t_pos (Nat.zero_le 3))
    have c7 : ζ' ∈ N.cl (N.partner e') := ⟨c6, fun _ => by rw [← c3, (N.k_mem _ _ c1).2, b5]; exact b4.le⟩
    refine Or.inr ⟨_, mem_image_of_mem _ c7, ?_⟩
    refine ((N.glue.eq_iff _ hd _ (N.cl_dom c7)).2 (Or.inr ⟨ε e', h1.1, h1.2, ⟨a1, h2.trans h7⟩, ?_, ?_⟩)).symm
    · rw [← N.ε_partner h1, ← c3, (N.k_mem _ _ c1).2]; exact ⟨b1, b3⟩
    · rw [← N.ε_partner h1, ← c3, (N.k_mem _ _ c1).2]; exact b2
  rintro _ ⟨p, ⟨h, e', rfl | rfl, ζ, h1, rfl⟩, rfl⟩
  · exact key _ ζ h1 h
  · have := key _ ζ h1 h
    rw [N.partner_partner] at this
    exact this.symm

omit [T2Space T] hV in
theorem cl_sub {e e' : 𝓔} (he : e' = e ∨ e' = N.partner e) {ζ : ℂ} (h : ζ ∈ N.cl e') : Θ (j e' ζ) ∈ Θ '' N.reg e ∨ ‖ζ‖ = t₀ * 5 ^ 3 := by
  rcases h.1.eq_or_lt with h1 | h1
  · exact Or.inr h1
  · exact Or.inl ⟨_, ⟨N.cl_dom h, e', he, ζ, h1, rfl⟩, rfl⟩

/-- **The regions of the gluing at the ends.** -/
def necks : Necks (V 1) (V 3) where
  s := N.partner
  B e := Θ '' N.reg e
  M e := Θ '' (k e '' N.ann e) ∪ Θ '' (k (N.partner e) '' N.ann (N.partner e))
  isOpen_B e := N.isOpen_map _ (fun _ h => h.1) (N.isOpen_reg e)
  closure_B e := by
    refine (closure_minimal (N.reg_sub e) ((N.isClosed_cl e).union (N.isClosed_cl _))).trans ?_
    have key : ∀ e', (e' = e ∨ e' = N.partner e) → ∀ ζ ∈ N.cl e', Θ (j e' ζ) ∈ Θ '' N.reg e ∪ ⋃ e', V 3 e' := fun e' he ζ hζ =>
      (N.cl_sub he hζ).imp id fun h => mem_iUnion.2 ⟨e', hV.circle 3 (by norm_num) e' ζ h⟩
    rintro _ (⟨_, ⟨ζ, h, rfl⟩, rfl⟩ | ⟨_, ⟨ζ, h, rfl⟩, rfl⟩)
    · exact key e (Or.inl rfl) ζ h
    · exact key _ (Or.inr rfl) ζ h
  sub_B e x hx := by
    obtain ⟨ζ, h1, h2, h3⟩ := N.shell hV (i := 0) (by norm_num) e x hx
    have h4 : ‖ζ‖ < t₀ * 5 ^ 3 := h2.trans_le (rad_le N.t_pos (by norm_num))
    exact ⟨_, ⟨N.mem_dom (h4.le.trans (rad_le N.t_pos (by norm_num))) fun _ => by simpa using h1.le, e, Or.inl rfl, ζ, h4, rfl⟩, h3⟩
  mem_B e e' := by
    rintro ⟨_, h, p, ⟨hp, e'', he, ζ', h1, rfl⟩, rfl⟩
    obtain ⟨ζ, h2, h3, h4⟩ := N.shell hV (i := 0) (by norm_num) e' _ h
    have h5 : ‖ζ‖ ≤ t₀ * 5 ^ 4 := h3.le.trans (rad_le N.t_pos (by norm_num))
    have h6 := N.eq_of_shell h5 (by simpa using h2.le) hp h4.symm
    have h7 := (N.coord e'' (N.four_lt (i := 3) (by norm_num) h1.le)).1
    have h8 := (N.coord e' (N.four_lt le_rfl h5)).1
    obtain rfl := N.disj _ _ _ h7 (h6 ▸ h8)
    exact he
  conn_M := N.ann_partner
  off_M e e' := disjoint_union_left.2 ⟨N.ann_off hV, N.ann_off hV⟩
  meets e := by
    have h1 : ‖((t₀ * 5 ^ 1 : ℝ) : ℂ)‖ = t₀ * 5 ^ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg (N.rad_pos _).le]
    exact ⟨_, hV.circle 1 (by norm_num) e _ h1, Or.inl (mem_image_of_mem _ (N.circle_ann e h1))⟩
  meets_s e := by
    have h1 : ‖((t₀ * 5 ^ 1 : ℝ) : ℂ)‖ = t₀ * 5 ^ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg (N.rad_pos _).le]
    exact ⟨_, hV.circle 1 (by norm_num) _ _ h1, Or.inr (mem_image_of_mem _ (N.circle_ann _ h1))⟩

/-- If nothing is glued at `e`, the image of the end lies in the connected set at `e`. -/
theorem zero_mem {e : 𝓔} (h : ¬ (ε e ∈ 𝔓.A ∧ 𝔓.c (ε e) ≠ 0)) : Θ (j e 0) ∈ (N.necks hV).M e := by
  refine Or.inl ⟨_, ⟨0, ⟨?_, fun h' => absurd h' h⟩, N.zero e⟩, rfl⟩
  rw [norm_zero]
  have := mul_pos N.κ0 (N.rad_pos 1)
  linarith

end NeckData

/-! ## 6. Two gluings -/

section Two

variable {S' E' : Type} [TopologicalSpace S] [TopologicalSpace S'] [TopologicalSpace T] [T2Space S] [T2Space S'] [T2Space T] {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {r : ℝ} {Θ : S → T} {R : Set T} {ε : 𝓔 → E} {j k : 𝓔 → ℂ → S} {κ t₀ : ℝ}
  {𝔇' : EndDiscs S' E'} {𝔓' : EndPairs E'} {r' : ℝ} {Θ' : S' → T} {R' : Set T} {ε' : 𝓔 → E'} {j' k' : 𝓔 → ℂ → S'} {κ' : ℝ} {V : ℕ → 𝓔 → Set T}

/-- **Two gluings which carry the circles into the same thin sets** have the same glued pairs. -/
theorem NeckData.partner_eq (N : NeckData 𝔇 𝔓 r Θ R ε j k κ t₀) (N' : NeckData 𝔇' 𝔓' r' Θ' R' ε' j' k' κ' t₀) (hV : IsThin V Θ j t₀) (hV' : IsThin V Θ' j' t₀) (e : 𝓔) : N'.partner e = N.partner e :=
  (N.necks hV).s_eq (N'.necks hV') e

theorem NeckData.glued_iff (N : NeckData 𝔇 𝔓 r Θ R ε j k κ t₀) (N' : NeckData 𝔇' 𝔓' r' Θ' R' ε' j' k' κ' t₀) (hV : IsThin V Θ j t₀) (hV' : IsThin V Θ' j' t₀) (e : 𝓔) :
    (ε' e ∈ 𝔓'.A ∧ 𝔓'.c (ε' e) ≠ 0) ↔ (ε e ∈ 𝔓.A ∧ 𝔓.c (ε e) ≠ 0) := by
  rw [← not_iff_not, ← N.partner_eq_iff, ← N'.partner_eq_iff, N.partner_eq N' hV hV']

/-- **The image of an end at which nothing is glued** lies, for the other gluing, in the image of the disc of radius `t₃` around this end. -/
theorem NeckData.zero_eq (N : NeckData 𝔇 𝔓 r Θ R ε j k κ t₀) (N' : NeckData 𝔇' 𝔓' r' Θ' R' ε' j' k' κ' t₀) (hV : IsThin V Θ j t₀) (hV' : IsThin V Θ' j' t₀) {e : 𝓔} (h : ¬ (ε e ∈ 𝔓.A ∧ 𝔓.c (ε e) ≠ 0)) :
    ∃ ζ : ℂ, ‖ζ‖ < t₀ * 5 ^ 3 ∧ Θ' (j' e 0) = Θ (j e ζ) := by
  have h1 := N'.zero_mem hV' (fun h' => h ((N.glued_iff N' hV hV' e).1 h'))
  obtain ⟨p, ⟨-, e', he, ζ, h2, rfl⟩, h3⟩ := (N.necks hV).sub (N'.necks hV') e h1
  rw [N.partner_of_not h, or_self] at he
  subst he
  exact ⟨ζ, h2, h3.symm⟩

end Two

end SFT
