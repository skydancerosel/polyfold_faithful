import GWMemoir.General.Degeneration

/-!
# A degeneration from maps of the cut surface

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 4.5: the convergence of noded surfaces is described by maps `φ_n : X ∖ D → Z_n`.  Here a
`Degeneration` is made from such maps, if the coordinates on `Z_n` near the necks and near the other points are close to those of `X` under `φ_n`.

* `DegInput`: the maps, the coordinates, and the neighbourhoods `A x n κ` of the necks.
* **`DegInput.degeneration`**: the `Degeneration`; its limits are `t_n → q` if and only if `t_n = φ_n(q_n)` with `q_n → q` (`DegInput.Lim`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Set Filter Topology Metric Function

noncomputable section

namespace SFT

open GWMemoir GWMemoir.General NodalSurface SmallDiskStructure

variable {ι : Type} {𝒰 : Ultrafilter ι} {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {Z : ι → NodalSurface 0}

/-- A choice from finitely many elements is constant along an ultrafilter. -/
theorem exists_eventually_of_finite {T : Type} [Finite T] {p : ι → T → Prop} (h : ∀ᶠ n in 𝒰, ∃ x, p n x) : ∃ x, ∀ᶠ n in 𝒰, p n x := by
  by_contra hcon
  rw [not_exists] at hcon
  have h1 : ∀ x, ∀ᶠ n in 𝒰, ¬ p n x := fun x => Ultrafilter.eventually_not.2 (hcon x)
  obtain ⟨n, ⟨x, hx⟩, h2⟩ := (h.and (eventually_all.2 h1)).exists
  exact h2 x hx

/-- **The data for a degeneration**: maps `φ_n`, coordinates of `X` and of `Z_n` which are close to each other under `φ_n`, and the neighbourhoods `A x n κ` of the necks. -/
structure DegInput (𝒰 : Ultrafilter ι) (𝒟 : SmallDiskStructure X) (Z : ι → NodalSurface 0) where
  φ : ∀ n, X.S → (Z n).S
  injOn : ∀ᶠ n in 𝒰, InjOn (φ n) (General.nodalPts X)ᶜ
  /-- the coordinates at the points which are not nodal -/
  coord : X.S → OpenPartialHomeomorph X.S ℂ
  coords : X.S → ∀ n, OpenPartialHomeomorph (Z n).S ℂ
  coord_hol : ∀ q ∉ General.nodalPts X, P1soHolChart X (coord q) ∧ q ∈ (coord q).source ∧ coord q q = 0 ∧ ball 0 1 ⊆ (coord q).target
  coord_notMem : ∀ q ∉ General.nodalPts X, ∀ z ∈ ball (0 : ℂ) 1, (coord q).symm z ∉ General.nodalPts X
  coords_hol : ∀ q ∉ General.nodalPts X, ∀ᶠ n in 𝒰, P1soHolChart (Z n) (coords q n) ∧ ball 0 1 ⊆ (coords q n).target
  coords_symm : ∀ q ∉ General.nodalPts X, ∀ z ∈ ball (0 : ℂ) 1, ∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 z) → ∃ ζ' : ι → ℂ, Tendsto ζ' 𝒰 (𝓝 z) ∧ ∀ᶠ n in 𝒰, (coords q n).symm (ζ n) = φ n ((coord q).symm (ζ' n))
  coords_app : ∀ q ∉ General.nodalPts X, ∀ z ∈ ball (0 : ℂ) 1, ∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 z) →
    (∀ᶠ n in 𝒰, φ n ((coord q).symm (ζ n)) ∈ (coords q n).source) ∧ Tendsto (fun n => coords q n (φ n ((coord q).symm (ζ n)))) 𝒰 (𝓝 z)
  /-- the coordinates of the necks -/
  c : General.nodalPts X → ι → ℂ
  W : General.nodalPts X → ∀ n, OpenPartialHomeomorph (Z n).S ℂ
  c_partner : ∀ x n, c (partner x) n = c x n
  c_lim : ∀ x, Tendsto (c x) 𝒰 (𝓝 0)
  W_hol : ∀ x, ∀ᶠ n in 𝒰, P1soHolChart (Z n) (W x n)
  W_target : ∀ x, ∀ᶠ n in 𝒰, ∀ z, z ∈ (W x n).target ↔ ‖z‖ < 1 ∧ (c x n = 0 ∨ ‖c x n‖ < ‖z‖)
  W_partner : ∀ x, ∀ᶠ n in 𝒰, c x n ≠ 0 → ∀ z, ‖c x n‖ < ‖z‖ → ‖z‖ < 1 → (W x n).symm z = (W (partner x) n).symm (c x n / z)
  W_nodes : ∀ᶠ n in 𝒰, ∀ p, p ∈ (Z n).nodes ↔ ∃ x, c x n = 0 ∧ p = s((W x n).symm 0, (W (partner x) n).symm 0)
  W_symm : ∀ x, ∀ z ≠ 0, ‖z‖ ≤ 1 → ∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 z) → ∃ ζ' : ι → ℂ, Tendsto ζ' 𝒰 (𝓝 z) ∧ ∀ᶠ n in 𝒰, (W x n).symm (ζ n) = φ n (𝒟.pt x (ζ' n))
  W_app : ∀ x, ∀ z ≠ 0, ‖z‖ < 1 → ∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 z) → (∀ᶠ n in 𝒰, φ n (𝒟.pt x (ζ n)) ∈ (W x n).source) ∧ Tendsto (fun n => W x n (φ n (𝒟.pt x (ζ n)))) 𝒰 (𝓝 z)
  /-- the neighbourhoods of the necks -/
  A : General.nodalPts X → ∀ n, ℝ → Set (Z n).S
  A_esc : ∀ x (t : ∀ n, (Z n).S), (∀ κ, 0 < κ → ∀ᶠ n in 𝒰, t n ∈ A x n κ) ↔
    ((∀ᶠ n in 𝒰, t n ∈ (W x n).source) ∧ Tendsto (fun n => W x n (t n)) 𝒰 (𝓝 0) ∧ Tendsto (fun n => c x n / W x n (t n)) 𝒰 (𝓝 0))
  A_disc : ∀ x κ, 0 < κ → κ ≤ 1 → ∀ᶠ n in 𝒰, ∀ q ∈ 𝒟.disk x κ, q ≠ x.1 → φ n q ∈ A x n κ
  A_inv : ∀ x κ, 0 < κ → κ ≤ 1 → ∀ᶠ n in 𝒰, ∀ q ∉ General.nodalPts X, φ n q ∈ A x n κ → q ∈ 𝒟.disk x κ ∨ q ∈ 𝒟.disk (partner x) κ
  A_disjoint : ∀ x y, y ≠ x → ∀ᶠ n in 𝒰, (y = partner x → c x n = 0) → Disjoint (A x n 1) (A y n 1)
  A_mono : ∀ x n κ κ', κ ≤ κ' → A x n κ ⊆ A x n κ'
  cover : ∀ᶠ n in 𝒰, ∀ t : (Z n).S, (∃ q ∉ General.nodalPts X, φ n q = t) ∨ ∃ x, ∀ κ, 0 < κ → t ∈ A x n κ

namespace DegInput

variable (P : DegInput 𝒰 𝒟 Z)

/-- `t_n → q`: `t_n = φ_n(q_n)` with `q_n → q`, a point which is not nodal. -/
def Lim (t : ∀ n, (Z n).S) (q : X.S) : Prop := q ∉ General.nodalPts X ∧ ∃ q' : ι → X.S, Tendsto q' 𝒰 (𝓝 q) ∧ ∀ᶠ n in 𝒰, t n = P.φ n (q' n)

/-- `t_n` escapes into the neck at `x`. -/
def Esc (x : General.nodalPts X) (t : ∀ n, (Z n).S) : Prop :=
  (∀ᶠ n in 𝒰, t n ∈ (P.W x n).source) ∧ Tendsto (fun n => P.W x n (t n)) 𝒰 (𝓝 0) ∧ Tendsto (fun n => P.c x n / P.W x n (t n)) 𝒰 (𝓝 0)

theorem eventually_notMem {q : X.S} (hq : q ∉ General.nodalPts X) {q' : ι → X.S} (h : Tendsto q' 𝒰 (𝓝 q)) : ∀ᶠ n in 𝒰, q' n ∉ General.nodalPts X :=
  h.eventually (((General.finite_nodalPts X).isClosed.isOpen_compl).mem_nhds hq)

theorem lim_unique {t : ∀ n, (Z n).S} {q q' : X.S} (h : P.Lim t q) (h' : P.Lim t q') : q = q' := by
  obtain ⟨hq, a, ha, ha'⟩ := h
  obtain ⟨hq', b, hb, hb'⟩ := h'
  refine tendsto_nhds_unique ha (hb.congr' ?_)
  filter_upwards [P.injOn, eventually_notMem hq ha, eventually_notMem hq' hb, ha', hb'] with n h1 h2 h3 h4 h5
  exact h1 h3 h2 (h5.symm.trans h4)

theorem lim_congr {t t' : ∀ n, (Z n).S} {q : X.S} (h : P.Lim t q) (h' : ∀ᶠ n in 𝒰, t n = t' n) : P.Lim t' q := by
  obtain ⟨h1, q', h2, h3⟩ := h
  exact ⟨h1, q', h2, by filter_upwards [h3, h'] with n h3 h4; rw [← h4, h3]⟩

theorem pt_notMem {x : General.nodalPts X} {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ ≤ 1) : 𝒟.pt x z ∉ General.nodalPts X := fun h => by
  have h1 : 𝒟.pt x z ∈ 𝒟.cdisk x 1 := pt_mem_cdisk hz1 hz1
  by_cases h2 : (⟨_, h⟩ : General.nodalPts X) = x
  · have h3 : 𝒟.chart x (𝒟.pt x z) = z := (𝒟.chart x).right_inv (mem_target hz1)
    rw [show 𝒟.pt x z = x.1 from congrArg Subtype.val h2, 𝒟.zero] at h3
    exact hz h3.symm
  · have h3 : 𝒟.pt x z ∈ 𝒟.cdisk ⟨_, h⟩ 1 := self_mem_cdisk (𝒟 := 𝒟) ⟨_, h⟩ zero_le_one
    rw [cdisk_eq_image le_rfl] at h1 h3
    exact disjoint_left.1 (𝒟.disjoint _ _ h2) h3 h1

theorem tendsto_pt {x : General.nodalPts X} {z : ℂ} (hz1 : ‖z‖ ≤ 1) {ζ : ι → ℂ} (h : Tendsto ζ 𝒰 (𝓝 z)) : Tendsto (fun n => 𝒟.pt x (ζ n)) 𝒰 (𝓝 (𝒟.pt x z)) :=
  ((𝒟.chart x).continuousAt_symm (mem_target hz1)).tendsto.comp h

/-- A sequence near the chart point of `z` has coordinates near `z`. -/
theorem exists_coord {ψ : OpenPartialHomeomorph X.S ℂ} {z : ℂ} (hz : z ∈ ψ.target) {q' : ι → X.S} (h : Tendsto q' 𝒰 (𝓝 (ψ.symm z))) :
    Tendsto (fun n => ψ (q' n)) 𝒰 (𝓝 z) ∧ ∀ᶠ n in 𝒰, q' n = ψ.symm (ψ (q' n)) := by
  have hs := ψ.map_target hz
  have h1 := (ψ.continuousAt hs).tendsto.comp h
  rw [ψ.right_inv hz] at h1
  exact ⟨h1, (h.eventually (ψ.open_source.mem_nhds hs)).mono fun n hn => (ψ.left_inv hn).symm⟩

theorem lim_W (x : General.nodalPts X) {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ ≤ 1) {ζ : ι → ℂ} (h : Tendsto ζ 𝒰 (𝓝 z)) : P.Lim (fun n => (P.W x n).symm (ζ n)) (𝒟.pt x z) := by
  obtain ⟨ζ', h1, h2⟩ := P.W_symm x z hz hz1 ζ h
  exact ⟨pt_notMem hz hz1, _, tendsto_pt hz1 h1, h2⟩

theorem not_lim_esc {t : ∀ n, (Z n).S} {q : X.S} {x : General.nodalPts X} (h : P.Lim t q) : ¬ P.Esc x t := fun he => by
  obtain ⟨hq, q', hq', ht⟩ := h
  have hA := (P.A_esc x t).2 he
  -- a small disc which does not contain `q`
  have key : ∀ y : General.nodalPts X, ∃ κ, 0 < κ ∧ κ ≤ 1 ∧ ∀ κ', κ' ≤ κ → ∀ᶠ n in 𝒰, q' n ∉ 𝒟.disk y κ' := fun y => by
    obtain ⟨κ, h0, h1, h2⟩ : ∃ κ, 0 < κ ∧ κ ≤ 1 ∧ q ∉ 𝒟.cdisk y κ := by
      by_cases hs : q ∈ (𝒟.chart y).source
      · have hp : 0 < ‖𝒟.chart y q‖ := norm_pos_iff.2 fun h0 => hq (by
          have := (𝒟.chart y).injOn hs (𝒟.mem y) (h0.trans (𝒟.zero y).symm)
          rw [this]; exact y.2)
        exact ⟨min 1 (‖𝒟.chart y q‖ / 2), lt_min one_pos (half_pos hp), min_le_left _ _, fun h => by
          have := h.2.trans (min_le_right _ _); linarith⟩
      · exact ⟨1, one_pos, le_rfl, fun h => hs h.1⟩
    refine ⟨κ, h0, h1, fun κ' hκ' => ?_⟩
    filter_upwards [hq'.eventually ((isClosed_cdisk (𝒟 := 𝒟) y h1).isOpen_compl.mem_nhds h2)] with n hn hd
    exact hn (cdisk_mono hκ' (disk_subset_cdisk _ _ hd))
  obtain ⟨κ₁, a0, a1, a2⟩ := key x
  obtain ⟨κ₂, b0, b1, b2⟩ := key (partner x)
  have hκ : 0 < min κ₁ κ₂ := lt_min a0 b0
  obtain ⟨n, h1, h2, h3, h4, h5, h6⟩ := ((hA _ hκ).and ((P.A_inv x _ hκ ((min_le_left _ _).trans a1)).and ((a2 _ (min_le_left _ _)).and ((b2 _ (min_le_right _ _)).and
    (ht.and (eventually_notMem hq hq')))))).exists
  rw [h5] at h1
  exact (h2 _ h6 h1).elim h3 h4

theorem lim_or_esc (t : ∀ n, (Z n).S) : (∃ q, P.Lim t q) ∨ ∃ x, P.Esc x t := by
  rcases Ultrafilter.eventually_or.1 (P.cover.mono fun n h => h (t n)) with h | h
  · classical
    let q' : ι → X.S := fun n => if hn : ∃ q ∉ General.nodalPts X, P.φ n q = t n then hn.choose else Classical.arbitrary _
    have hq' : ∀ᶠ n in 𝒰, q' n ∉ General.nodalPts X ∧ P.φ n (q' n) = t n := h.mono fun n hn => by
      have : q' n = hn.choose := dif_pos hn
      rw [this]; exact hn.choose_spec
    obtain ⟨q, -, hq⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map q') (by simp)
    have hq : Tendsto q' 𝒰 (𝓝 q) := hq
    by_cases hqn : q ∈ General.nodalPts X
    · refine Or.inr ⟨⟨q, hqn⟩, (P.A_esc _ t).1 fun κ hκ => ?_⟩
      have hκ' : 0 < min κ 1 := lt_min hκ one_pos
      have hc : Tendsto (fun n => 𝒟.chart ⟨q, hqn⟩ (q' n)) 𝒰 (𝓝 0) := by
        have := ((𝒟.chart ⟨q, hqn⟩).continuousAt (𝒟.mem ⟨q, hqn⟩)).tendsto.comp hq
        rwa [𝒟.zero] at this
      filter_upwards [hq', P.A_disc ⟨q, hqn⟩ _ hκ' (min_le_right _ _), hq.eventually ((𝒟.chart ⟨q, hqn⟩).open_source.mem_nhds (𝒟.mem ⟨q, hqn⟩)), hc.eventually (ball_mem_nhds 0 hκ')] with n h1 h2 h3 h4
      rw [← h1.2]
      exact P.A_mono _ _ _ _ (min_le_left _ _) (h2 _ ⟨h3, mem_ball_zero_iff.1 h4⟩ fun h => h1.1 (h ▸ hqn))
    · exact Or.inl ⟨q, hqn, q', hq, hq'.mono fun n h => h.2.symm⟩
  · obtain ⟨x, hx⟩ := exists_eventually_of_finite (T := General.nodalPts X) h
    exact Or.inr ⟨x, (P.A_esc _ t).1 fun κ hκ => hx.mono fun n h => h κ hκ⟩

theorem W_lim (x : General.nodalPts X) {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ < 1) {t : ∀ n, (Z n).S} (h : P.Lim t (𝒟.pt x z)) :
    (∀ᶠ n in 𝒰, t n ∈ (P.W x n).source) ∧ Tendsto (fun n => P.W x n (t n)) 𝒰 (𝓝 z) := by
  obtain ⟨-, q', hq', ht⟩ := h
  obtain ⟨h1, h2⟩ := exists_coord (mem_target (𝒟 := 𝒟) (x := x) hz1.le) hq'
  obtain ⟨h3, h4⟩ := P.W_app x z hz hz1 _ h1
  have h5 : ∀ᶠ n in 𝒰, t n = P.φ n (𝒟.pt x (𝒟.chart x (q' n))) := by
    filter_upwards [ht, h2] with n h1 h2
    rw [h1, SmallDiskStructure.pt, ← h2]
  exact ⟨by filter_upwards [h3, h5] with n h1 h2; rwa [h2], h4.congr' (by filter_upwards [h5] with n h2; rw [h2])⟩

/-- **Points in the domain of `W_x`** converge to a point of the discs, or escape. -/
theorem of_mem_source (x : General.nodalPts X) {t : ∀ n, (Z n).S} (ht : ∀ᶠ n in 𝒰, t n ∈ (P.W x n).source) :
    (∃ q, P.Lim t q ∧ (q ∈ 𝒟.cdisk x 1 ∨ (q ∈ 𝒟.cdisk (partner x) 1 ∧ ∀ᶠ n in 𝒰, P.c x n ≠ 0))) ∨ P.Esc x t := by
  have hb : ∀ᶠ n in 𝒰, ‖P.W x n (t n)‖ < 1 ∧ (P.c x n = 0 ∨ ‖P.c x n‖ < ‖P.W x n (t n)‖) := by
    filter_upwards [ht, P.W_target x] with n h1 h2
    exact (h2 _).1 ((P.W x n).map_source h1)
  have cpt : ∀ f : ι → ℂ, (∀ᶠ n in 𝒰, ‖f n‖ ≤ 1) → ∃ z, ‖z‖ ≤ 1 ∧ Tendsto f 𝒰 (𝓝 z) := fun f hf => by
    obtain ⟨z, hz, h⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds (𝒰.map f) (le_principal_iff.2 (hf.mono fun n h => mem_closedBall_zero_iff.2 h))
    exact ⟨z, mem_closedBall_zero_iff.1 hz, h⟩
  obtain ⟨w, hw, hw'⟩ := cpt _ (hb.mono fun n h => h.1.le)
  by_cases h0 : w = 0
  · subst h0
    obtain ⟨v, hv, hv'⟩ := cpt (fun n => P.c x n / P.W x n (t n)) (hb.mono fun n h => by
      rcases h.2 with h2 | h2
      · simp [h2]
      · rw [norm_div]; exact div_le_one_of_le₀ h2.le (norm_nonneg _))
    by_cases h1 : v = 0
    · subst h1; exact Or.inr ⟨ht, hw', hv'⟩
    · have hc : ∀ᶠ n in 𝒰, P.c x n ≠ 0 := (hv'.eventually_ne h1).mono fun n h hc => h (by simp [hc])
      refine Or.inl ⟨𝒟.pt (partner x) v, P.lim_congr (P.lim_W (partner x) h1 hv hv') ?_, Or.inr ⟨pt_mem_cdisk hv hv, hc⟩⟩
      filter_upwards [hc, P.W_partner x, hb, ht] with n h1 h2 h3 h4
      rw [← h2 h1 _ (h3.2.resolve_left h1) h3.1, (P.W x n).left_inv h4]
  · refine Or.inl ⟨𝒟.pt x w, P.lim_congr (P.lim_W x h0 hw hw') ?_, Or.inl (pt_mem_cdisk hw hw)⟩
    filter_upwards [ht] with n h4
    rw [(P.W x n).left_inv h4]

theorem W_disjoint (x y : General.nodalPts X) : ∀ᶠ n in 𝒰, ∀ t, t ∈ (P.W x n).source → t ∈ (P.W y n).source → y = x ∨ (y = partner x ∧ P.c x n ≠ 0) := by
  have key : ∀ᶠ n in 𝒰, ∀ t ∈ (P.W x n).source ∩ (P.W y n).source, y = x ∨ (y = partner x ∧ P.c x n ≠ 0) := by
    refine eventually_forall_of_section fun t ht => ?_
    by_cases hxy : y = x
    · exact Eventually.of_forall fun _ => Or.inl hxy
    have hx := P.of_mem_source x (ht.mono fun n h => h.1)
    have hy := P.of_mem_source y (ht.mono fun n h => h.2)
    rcases hx with ⟨q, hq, hx⟩ | hx <;> rcases hy with ⟨q₂, hq₂, hy⟩ | hy
    · obtain rfl := P.lim_unique hq hq₂
      rcases hx with hx | ⟨hx, hc⟩ <;> rcases hy with hy | ⟨hy, hc'⟩
      · exact absurd (eq_of_mem hy hx) hxy
      · have h1 : y = partner x := by rw [eq_of_mem hx hy, partner_partner]
        filter_upwards [hc'] with n h2
        rw [h1, P.c_partner] at h2
        exact Or.inr ⟨h1, h2⟩
      · filter_upwards [hc] with n h2
        exact Or.inr ⟨eq_of_mem hy hx, h2⟩
      · exact absurd (partner_injective (eq_of_mem hy hx)) hxy
    · exact absurd hy (P.not_lim_esc hq)
    · exact absurd hx (P.not_lim_esc hq₂)
    · filter_upwards [(P.A_esc x t).2 hx 1 one_pos, (P.A_esc y t).2 hy 1 one_pos, P.A_disjoint x y hxy] with n h1 h2 h3
      by_contra hcon
      push Not at hcon
      exact disjoint_left.1 (h3 fun h => hcon.2 h) h1 h2
  exact key.mono fun n h t h1 h2 => h t ⟨h1, h2⟩

/-- **The degeneration.** -/
def degeneration : Degeneration 𝒰 𝒟 Z where
  Lim := P.Lim
  lim_congr := P.lim_congr
  lim_unique := P.lim_unique
  lim_notMem := fun h => h.1
  coord := P.coord
  coords := P.coords
  coord_hol := P.coord_hol
  coords_hol := P.coords_hol
  lim_coords := fun q hq z hz ζ h => by
    obtain ⟨ζ', h1, h2⟩ := P.coords_symm q hq z hz ζ h
    exact ⟨P.coord_notMem q hq z hz, _, ((P.coord q).continuousAt_symm ((P.coord_hol q hq).2.2.2 hz)).tendsto.comp h1, h2⟩
  coords_lim := fun q hq z hz t h => by
    obtain ⟨-, q', hq', ht⟩ := h
    obtain ⟨h1, h2⟩ := exists_coord ((P.coord_hol q hq).2.2.2 hz) hq'
    obtain ⟨h3, h4⟩ := P.coords_app q hq z hz _ h1
    have h5 : ∀ᶠ n in 𝒰, t n = P.φ n ((P.coord q).symm (P.coord q (q' n))) := by
      filter_upwards [ht, h2] with n h1 h2
      rw [h1, ← h2]
    exact ⟨by filter_upwards [h3, h5] with n h1 h2; rwa [h2], h4.congr' (by filter_upwards [h5] with n h2; rw [h2])⟩
  c := P.c
  W := P.W
  c_partner := P.c_partner
  c_lim := P.c_lim
  W_hol := P.W_hol
  W_target := P.W_target
  W_partner := P.W_partner
  W_disjoint := P.W_disjoint
  W_nodes := P.W_nodes
  lim_W := fun x _ hz hz1 _ h => P.lim_W x hz hz1 h
  W_lim := fun x _ hz hz1 _ h => P.W_lim x hz hz1 h
  lim_or_esc := P.lim_or_esc
  not_lim_esc := fun _ _ _ h => P.not_lim_esc h
  lim_marked := fun i => i.elim0

end DegInput

end SFT
