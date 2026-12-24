import GWMemoir.General.HolomorphicCompactness
import GWMemoir.General.DiskStructure

/-!
# Families of noded surfaces which degenerate, and limits of holomorphic maps into them

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 2.9–2.11 and
Appendix 5.2 (pp. 146–149).  A family of noded surfaces `Y_n` (the glued surfaces `S_{a_n}` with the
complex structures `j_n`) degenerates to a noded surface `X` with a small disk structure: away from
the nodal points of `X` there are holomorphic coordinates of `Y_n` which converge to holomorphic
coordinates of `X`, and at every nodal pair `{x, y}` there are the coordinates `W_x`, `W_y` of the
neck, `W_x W_y = c_n → 0`.  Limits are taken along an ultrafilter `𝒰`.

* **`Degeneration 𝒰 𝒟 Y`**; `Lim t q`: the points `t_n ∈ Y_n` converge to the point `q ∈ X`, not nodal
  (finite distance to the core); `Esc x t`: they escape into the neck at `x`.  Every family of points
  has one of the two properties.
* `goodSet`: finitely many families of coordinate discs which cover `Y_n`.
* **`exists_limit_or_escape`**: holomorphic maps from a disc into one of these coordinate discs
  converge to a holomorphic map into `X`, or escape into one neck.
* **`limit_or_escape`**: the same alternative on a connected open set, if it holds locally.
* `exists_seq_eq` (Hurwitz), **`injOn_of_limit`**: a limit of injective maps which is not constant is
  injective.
-/

set_option autoImplicit false

open Set Filter Topology Metric Function

noncomputable section

namespace GWMemoir.General

open NodalSurface SmallDiskStructure

variable {ι : Type} {𝒰 : Ultrafilter ι} {m : ℕ} {X : NodalSurface m}

/-- **A family of noded surfaces degenerating to `X`** along the ultrafilter `𝒰`. -/
structure Degeneration (𝒰 : Ultrafilter ι) (𝒟 : SmallDiskStructure X) (Y : ι → NodalSurface m) where
  /-- `t_n → q`, a point of `X` which is not nodal. -/
  Lim : (∀ n, (Y n).S) → X.S → Prop
  lim_congr : ∀ {t t' : ∀ n, (Y n).S} {q : X.S}, Lim t q → (∀ᶠ n in 𝒰, t n = t' n) → Lim t' q
  lim_unique : ∀ {t : ∀ n, (Y n).S} {q q' : X.S}, Lim t q → Lim t q' → q = q'
  lim_notMem : ∀ {t : ∀ n, (Y n).S} {q : X.S}, Lim t q → q ∉ nodalPts X
  /-- The coordinates at the points which are not nodal. -/
  coord : X.S → OpenPartialHomeomorph X.S ℂ
  coords : X.S → ∀ n, OpenPartialHomeomorph (Y n).S ℂ
  coord_hol : ∀ q ∉ nodalPts X, P1soHolChart X (coord q) ∧ q ∈ (coord q).source ∧ coord q q = 0 ∧
    ball 0 1 ⊆ (coord q).target
  coords_hol : ∀ q ∉ nodalPts X, ∀ᶠ n in 𝒰, P1soHolChart (Y n) (coords q n) ∧
    ball 0 1 ⊆ (coords q n).target
  lim_coords : ∀ q ∉ nodalPts X, ∀ z ∈ ball (0 : ℂ) 1, ∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 z) →
    Lim (fun n => (coords q n).symm (ζ n)) ((coord q).symm z)
  coords_lim : ∀ q ∉ nodalPts X, ∀ z ∈ ball (0 : ℂ) 1, ∀ t, Lim t ((coord q).symm z) →
    (∀ᶠ n in 𝒰, t n ∈ (coords q n).source) ∧ Tendsto (fun n => coords q n (t n)) 𝒰 (𝓝 z)
  /-- The coordinates of the necks. -/
  c : nodalPts X → ι → ℂ
  W : nodalPts X → ∀ n, OpenPartialHomeomorph (Y n).S ℂ
  c_partner : ∀ x n, c (partner x) n = c x n
  c_lim : ∀ x, Tendsto (c x) 𝒰 (𝓝 0)
  W_hol : ∀ x, ∀ᶠ n in 𝒰, P1soHolChart (Y n) (W x n)
  W_target : ∀ x, ∀ᶠ n in 𝒰, ∀ z, z ∈ (W x n).target ↔ ‖z‖ < 1 ∧ (c x n = 0 ∨ ‖c x n‖ < ‖z‖)
  W_partner : ∀ x, ∀ᶠ n in 𝒰, c x n ≠ 0 → ∀ z, ‖c x n‖ < ‖z‖ → ‖z‖ < 1 →
    (W x n).symm z = (W (partner x) n).symm (c x n / z)
  W_disjoint : ∀ x y, ∀ᶠ n in 𝒰, ∀ t, t ∈ (W x n).source → t ∈ (W y n).source →
    y = x ∨ (y = partner x ∧ c x n ≠ 0)
  W_nodes : ∀ᶠ n in 𝒰, ∀ p, p ∈ (Y n).nodes ↔
    ∃ x, c x n = 0 ∧ p = s((W x n).symm 0, (W (partner x) n).symm 0)
  lim_W : ∀ x, ∀ z ≠ 0, ‖z‖ ≤ 1 → ∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 z) →
    Lim (fun n => (W x n).symm (ζ n)) (𝒟.pt x z)
  W_lim : ∀ x, ∀ z ≠ 0, ‖z‖ < 1 → ∀ t, Lim t (𝒟.pt x z) →
    (∀ᶠ n in 𝒰, t n ∈ (W x n).source) ∧ Tendsto (fun n => W x n (t n)) 𝒰 (𝓝 z)
  /-- A family of points converges or escapes into a neck, and not both. -/
  lim_or_esc : ∀ t, (∃ q, Lim t q) ∨ ∃ x, (∀ᶠ n in 𝒰, t n ∈ (W x n).source) ∧
    Tendsto (fun n => W x n (t n)) 𝒰 (𝓝 0) ∧ Tendsto (fun n => c x n / W x n (t n)) 𝒰 (𝓝 0)
  not_lim_esc : ∀ t q x, Lim t q → ¬ ((∀ᶠ n in 𝒰, t n ∈ (W x n).source) ∧
    Tendsto (fun n => W x n (t n)) 𝒰 (𝓝 0) ∧ Tendsto (fun n => c x n / W x n (t n)) 𝒰 (𝓝 0))
  lim_marked : ∀ i, Lim (fun n => (Y n).marked i) (X.marked i)

instance nonempty_nodalSurface (Z : NodalSurface m) : Nonempty Z.S := by
  have := Z.connected
  obtain ⟨q⟩ := (inferInstance : Nonempty (Quot fun x y : Z.S => s(x, y) ∈ Z.nodes))
  exact ⟨q.out⟩

/-- `eventually_forall_of_seq` for a family of spaces. -/
lemma eventually_forall_of_section {T : ι → Type*} [∀ n, Nonempty (T n)] {A : ∀ n, Set (T n)}
    {p : ∀ n, T n → Prop}
    (h : ∀ t : ∀ n, T n, (∀ᶠ n in 𝒰, t n ∈ A n) → ∀ᶠ n in 𝒰, p n (t n)) :
    ∀ᶠ n in 𝒰, ∀ y ∈ A n, p n y := by
  classical
  by_contra hcon
  have h1 := Ultrafilter.eventually_not.2 hcon
  let t : ∀ n, T n := fun n =>
    if hn : ∃ y ∈ A n, ¬ p n y then hn.choose else Classical.arbitrary (T n)
  have ht : ∀ᶠ n in 𝒰, t n ∈ A n ∧ ¬ p n (t n) := by
    filter_upwards [h1] with n hn
    push Not at hn
    have : t n = hn.choose := dif_pos hn
    rw [this]; exact hn.choose_spec
  obtain ⟨n, h2, h3⟩ := (ht.and (h t (ht.mono fun _ h => h.1))).exists
  exact h2.2 h3

namespace Degeneration

variable {𝒟 : SmallDiskStructure X} {Y : ι → NodalSurface m} (Φ : Degeneration 𝒰 𝒟 Y)

/-- **The points `t_n` escape into the neck at `x`**: `W_x(t_n) → 0` and `c_n / W_x(t_n) → 0`. -/
def Esc (x : nodalPts X) (t : ∀ n, (Y n).S) : Prop :=
  (∀ᶠ n in 𝒰, t n ∈ (Φ.W x n).source) ∧ Tendsto (fun n => Φ.W x n (t n)) 𝒰 (𝓝 0) ∧
    Tendsto (fun n => Φ.c x n / Φ.W x n (t n)) 𝒰 (𝓝 0)

lemma lim_or_esc' (t : ∀ n, (Y n).S) : (∃ q, Φ.Lim t q) ∨ ∃ x, Φ.Esc x t := Φ.lim_or_esc t

lemma not_esc {t : ∀ n, (Y n).S} {q : X.S} (h : Φ.Lim t q) (x : nodalPts X) : ¬ Φ.Esc x t :=
  Φ.not_lim_esc t q x h

lemma lim_congr_iff {t t' : ∀ n, (Y n).S} {q : X.S} (h : ∀ᶠ n in 𝒰, t n = t' n) :
    Φ.Lim t q ↔ Φ.Lim t' q := ⟨fun h1 => Φ.lim_congr h1 h, fun h1 => Φ.lim_congr h1 (h.mono
      fun _ h => h.symm)⟩

lemma esc_congr {t t' : ∀ n, (Y n).S} {x : nodalPts X} (h : Φ.Esc x t)
    (he : ∀ᶠ n in 𝒰, t n = t' n) : Φ.Esc x t' := by
  refine ⟨?_, h.2.1.congr' ?_, h.2.2.congr' ?_⟩
  · filter_upwards [h.1, he] with n h1 h2; rwa [← h2]
  · filter_upwards [he] with n h2; rw [h2]
  · filter_upwards [he] with n h2; rw [h2]

lemma lim_coord_self {q : X.S} (hq : q ∉ nodalPts X) :
    Φ.Lim (fun n => (Φ.coords q n).symm 0) q := by
  have h := Φ.lim_coords q hq 0 (mem_ball_self one_pos) _ tendsto_const_nhds
  obtain ⟨-, h1, h2, -⟩ := Φ.coord_hol q hq
  have e : (Φ.coord q).symm 0 = q := by rw [← h2, (Φ.coord q).left_inv h1]
  rwa [e] at h

/-- Points on both coordinate discs of a neck. -/
lemma esc_partner {t : ∀ n, (Y n).S} {x : nodalPts X} (h : Φ.Esc x t)
    (h0 : ∀ᶠ n in 𝒰, Φ.c x n ≠ 0) : Φ.Esc (partner x) t := by
  have key : ∀ᶠ n in 𝒰, t n ∈ (Φ.W (partner x) n).source ∧
      Φ.W (partner x) n (t n) = Φ.c x n / Φ.W x n (t n) ∧ Φ.W x n (t n) ≠ 0 ∧ Φ.c x n ≠ 0 := by
    filter_upwards [h.1, h0, Φ.W_target x, Φ.W_partner x, Φ.W_target (partner x)]
      with n h1 h2 h3 h4 h5
    have h6 := (h3 _).1 ((Φ.W x n).map_source h1)
    have h7 : ‖Φ.c x n‖ < ‖Φ.W x n (t n)‖ := h6.2.resolve_left h2
    have hpos : 0 < ‖Φ.W x n (t n)‖ := (norm_nonneg _).trans_lt h7
    have h8 : Φ.c x n / Φ.W x n (t n) ∈ (Φ.W (partner x) n).target := by
      rw [h5, Φ.c_partner, norm_div]
      refine ⟨(div_lt_one hpos).2 h7, Or.inr ?_⟩
      rw [lt_div_iff₀ hpos]
      exact mul_lt_of_lt_one_right (norm_pos_iff.2 h2) h6.1
    have h9 := h4 h2 _ h7 h6.1
    rw [(Φ.W x n).left_inv h1] at h9
    exact ⟨h9 ▸ (Φ.W (partner x) n).map_target h8, by
      conv_lhs => rw [h9]
      exact (Φ.W (partner x) n).right_inv h8, norm_pos_iff.1 hpos, h2⟩
  refine ⟨key.mono fun _ h => h.1, h.2.2.congr' (key.mono fun _ h => h.2.1.symm),
    h.2.1.congr' (key.mono fun n h => ?_)⟩
  change _ = Φ.c (partner x) n / Φ.W (partner x) n (t n)
  rw [Φ.c_partner, h.2.1, div_div_cancel₀ h.2.2.2]

/-- Two necks into which one family escapes are the same. -/
lemma esc_iff_of_esc {t : ∀ n, (Y n).S} {x y : nodalPts X} (hx : Φ.Esc x t) (hy : Φ.Esc y t)
    (t' : ∀ n, (Y n).S) : Φ.Esc x t' ↔ Φ.Esc y t' := by
  obtain ⟨n, h1, h2, h3⟩ := (hx.1.and (hy.1.and (Φ.W_disjoint x y))).exists
  rcases h3 _ h1 h2 with rfl | ⟨rfl, -⟩
  · rfl
  have h0 : ∀ᶠ n in 𝒰, Φ.c x n ≠ 0 := by
    filter_upwards [hx.1, hy.1, Φ.W_disjoint x (partner x)] with n h1 h2 h3
    exact ((h3 _ h1 h2).resolve_left (partner_ne x)).2
  refine ⟨fun h => Φ.esc_partner h h0, fun h => ?_⟩
  have := Φ.esc_partner h (h0.mono fun n h => by rwa [Φ.c_partner])
  rwa [partner_partner] at this

/-- A point of the neck with coordinate `0` is nodal. -/
lemma W_ne_zero (x : nodalPts X) : ∀ᶠ n in 𝒰, ∀ t ∈ (Φ.W x n).source, t ∉ nodalPts (Y n) →
    Φ.W x n t ≠ 0 := by
  filter_upwards [Φ.W_target x, Φ.W_nodes] with n h1 h2 t ht htn h0
  have h3 := (h1 _).1 ((Φ.W x n).map_source ht)
  rw [h0, norm_zero] at h3
  have h4 : Φ.c x n = 0 := h3.2.resolve_right (not_lt.2 (norm_nonneg _))
  refine htn ⟨_, (h2 _).2 ⟨x, h4, rfl⟩, ?_⟩
  rw [← h0, (Φ.W x n).left_inv ht]
  exact Sym2.mem_mk_left _ _

/-- Nodal points escape. -/
lemma not_lim_of_nodal {t : ∀ n, (Y n).S} (h : ∀ᶠ n in 𝒰, t n ∈ nodalPts (Y n)) (q : X.S) :
    ¬ Φ.Lim t q := by
  classical
  intro hq
  have h1 : ∀ᶠ n in 𝒰, ∃ x, Φ.c x n = 0 ∧ t n = (Φ.W x n).symm 0 := by
    filter_upwards [h, Φ.W_nodes] with n ⟨p, hp, htp⟩ h2
    obtain ⟨x, hx, rfl⟩ := (h2 p).1 hp
    rcases Sym2.mem_iff.1 htp with h3 | h3
    · exact ⟨x, hx, h3⟩
    · exact ⟨partner x, by rw [Φ.c_partner, hx], h3⟩
  obtain ⟨x, hx⟩ := Ultrafilter.eventually_exists_iff.1 h1
  have h2 : ∀ᶠ n in 𝒰, t n ∈ (Φ.W x n).source ∧ Φ.W x n (t n) = 0 ∧ Φ.c x n = 0 := by
    filter_upwards [hx, Φ.W_target x] with n ⟨h3, h4⟩ h5
    have h6 : (0 : ℂ) ∈ (Φ.W x n).target := (h5 0).2 ⟨by simp, Or.inl h3⟩
    rw [h4]
    exact ⟨(Φ.W x n).map_target h6, (Φ.W x n).right_inv h6, h3⟩
  refine Φ.not_esc hq x ⟨h2.mono fun _ h => h.1, tendsto_const_nhds.congr' (h2.mono fun _ h =>
    h.2.1.symm), tendsto_const_nhds.congr' (h2.mono fun n h => ?_)⟩
  change _ = Φ.c x n / Φ.W x n (t n)
  rw [h.2.2, zero_div]

/-! ## 2. The coordinate discs -/

/-- The compact part of `X`: the complement of the discs of radius `1/2` about the nodal points. -/
def compactPart (𝒟 : SmallDiskStructure X) (ρ : ℝ) : Set X.S := {q | ∀ x, q ∉ 𝒟.disk x ρ}

lemma isCompact_compactPart (ρ : ℝ) : IsCompact (compactPart 𝒟 ρ) := by
  have h : compactPart 𝒟 ρ = ⋂ x, (𝒟.disk x ρ)ᶜ := by ext q; simp [compactPart]
  rw [h]
  exact (isClosed_iInter fun x => (𝒟.isOpen_disk x ρ).isClosed_compl).isCompact

lemma compactPart_notMem {ρ : ℝ} (hρ : 0 < ρ) {q : X.S} (hq : q ∈ compactPart 𝒟 ρ) :
    q ∉ nodalPts X := fun h => hq ⟨q, h⟩ (𝒟.self_mem_disk ⟨q, h⟩ hρ)

/-- The disc of radius `1/2` about `q`, in the coordinate of `X`. -/
def coordDisc (q : X.S) : Set X.S := (Φ.coord q).source ∩ Φ.coord q ⁻¹' ball 0 (1 / 2)

lemma isOpen_coordDisc (q : X.S) : IsOpen (Φ.coordDisc q) :=
  (Φ.coord q).isOpen_inter_preimage isOpen_ball

lemma exists_centres : ∃ F : Finset X.S, (∀ q ∈ F, q ∉ nodalPts X) ∧
    compactPart 𝒟 (1 / 2) ⊆ ⋃ q ∈ F, Φ.coordDisc q := by
  obtain ⟨F, hF, h1⟩ := (isCompact_compactPart (𝒟 := 𝒟) (1 / 2)).elim_nhds_subcover Φ.coordDisc
    fun q hq => by
      obtain ⟨-, h1, h2, -⟩ := Φ.coord_hol q (compactPart_notMem (by norm_num) hq)
      exact (Φ.isOpen_coordDisc q).mem_nhds ⟨h1, by
        rw [mem_preimage, h2]; exact mem_ball_self (by norm_num)⟩
  exact ⟨F, fun q hq => compactPart_notMem (by norm_num) (hF q hq), h1⟩

/-- Finitely many centres of coordinate discs. -/
def centres : Finset X.S := Φ.exists_centres.choose

lemma centres_notMem {q : X.S} (hq : q ∈ Φ.centres) : q ∉ nodalPts X :=
  Φ.exists_centres.choose_spec.1 q hq

lemma compactPart_subset : compactPart 𝒟 (1 / 2) ⊆ ⋃ q ∈ Φ.centres, Φ.coordDisc q :=
  Φ.exists_centres.choose_spec.2

/-- **The coordinate discs of radius `1/2` of `Y_n`**, finitely many, of two kinds. -/
def goodSet : Φ.centres ⊕ nodalPts X → ∀ n, Set (Y n).S
  | .inl q, n => {t | t ∈ (Φ.coords q.1 n).source ∧ ‖Φ.coords q.1 n t‖ < 1 / 2}
  | .inr x, n => {t | t ∈ (Φ.W x n).source ∧ ‖Φ.W x n t‖ < 1 / 2}

/-- Every point of `X` which is not nodal lies in the interior of one of the discs. -/
theorem exists_good_of_lim {q : X.S} (hq : q ∉ nodalPts X) :
    ∃ i, ∀ t, Φ.Lim t q → ∀ᶠ n in 𝒰, t n ∈ Φ.goodSet i n := by
  by_cases h : q ∈ compactPart 𝒟 (1 / 2)
  · obtain ⟨p, hp, h1, h2⟩ := by simpa using Φ.compactPart_subset h
    have h2' : ‖Φ.coord p q‖ < 1 / 2 := by simpa using h2
    refine ⟨.inl ⟨p, hp⟩, fun t ht => ?_⟩
    have h3 := Φ.coords_lim p (Φ.centres_notMem hp) (Φ.coord p q)
      (mem_ball_zero_iff.2 (h2'.trans (by norm_num))) t (by rwa [(Φ.coord p).left_inv h1])
    filter_upwards [h3.1, h3.2.norm.eventually (gt_mem_nhds h2')] with n h4 h5 using ⟨h4, h5⟩
  · simp only [compactPart, mem_ofPred_eq, not_forall, not_not] at h
    obtain ⟨x, h1, h2⟩ := h
    refine ⟨.inr x, fun t ht => ?_⟩
    have h0 : 𝒟.chart x q ≠ 0 := fun h0 => hq (by
      have : q = x.1 := by
        rw [← (𝒟.chart x).left_inv h1, h0, ← 𝒟.zero x, (𝒟.chart x).left_inv (𝒟.mem x)]
      rw [this]; exact x.2)
    have h3 := Φ.W_lim x (𝒟.chart x q) h0 (h2.trans (by norm_num)) t (by rwa [𝒟.pt_chart h1])
    filter_upwards [h3.1, h3.2.norm.eventually (gt_mem_nhds h2)] with n h4 h5 using ⟨h4, h5⟩

lemma good_of_esc {t : ∀ n, (Y n).S} {x : nodalPts X} (h : Φ.Esc x t) :
    ∀ᶠ n in 𝒰, t n ∈ Φ.goodSet (.inr x) n := by
  have h1 := h.2.1.norm
  rw [norm_zero] at h1
  filter_upwards [h.1, h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n h4 h5
    using ⟨h4, h5⟩

/-- The discs cover `Y_n`. -/
theorem eventually_cover : ∀ᶠ n in 𝒰, ∀ t : (Y n).S, ∃ i, t ∈ Φ.goodSet i n := by
  have h := eventually_forall_of_section (𝒰 := 𝒰) (T := fun n => (Y n).S) (A := fun _ => univ)
    (p := fun n t => ∃ i, t ∈ Φ.goodSet i n) fun t _ => by
      rcases Φ.lim_or_esc' t with ⟨q, hq⟩ | ⟨x, hx⟩
      · obtain ⟨i, hi⟩ := Φ.exists_good_of_lim (Φ.lim_notMem hq)
        exact (hi t hq).mono fun n hn => ⟨i, hn⟩
      · exact (Φ.good_of_esc hx).mono fun n hn => ⟨_, hn⟩
  exact h.mono fun n hn t => hn t trivial

lemma isOpen_goodSet (i : Φ.centres ⊕ nodalPts X) (n : ι) : IsOpen (Φ.goodSet i n) := by
  rcases i with q | x
  · have := (Φ.coords q.1 n).isOpen_inter_preimage (isOpen_ball (x := (0 : ℂ)) (ε := 1 / 2))
    convert this using 1
    ext t; simp [goodSet]
  · have := (Φ.W x n).isOpen_inter_preimage (isOpen_ball (x := (0 : ℂ)) (ε := 1 / 2))
    convert this using 1
    ext t; simp [goodSet]

/-! ## 3. Limits of holomorphic maps -/

/-- The maps `g_n` converge near `a`, continuously, to the map `h`. -/
def ConvTo (g : ∀ n, ℂ → (Y n).S) (h : ℂ → X.S) (Ω : Set ℂ) : Prop :=
  ∀ z ∈ Ω, HolInto X h z ∧ ∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 z) → Φ.Lim (fun n => g n (ζ n)) (h z)

/-- The maps `g_n` escape into the neck at `x`. -/
def EscTo (g : ∀ n, ℂ → (Y n).S) (x : nodalPts X) (Ω : Set ℂ) : Prop :=
  ∀ z ∈ Ω, ∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 z) → Φ.Esc x fun n => g n (ζ n)

/-- **The local alternative**: holomorphic maps from a disc into one of the coordinate discs, which
avoid the nodal points, converge to a holomorphic map into `X`, or escape into a neck. -/
theorem exists_limit_or_escape {g : ∀ n, ℂ → (Y n).S} {a : ℂ} {r : ℝ}
    (hg : ∀ᶠ n in 𝒰, ∀ z ∈ ball a r, HolInto (Y n) (g n) z ∧ g n z ∉ nodalPts (Y n))
    {i : Φ.centres ⊕ nodalPts X} (hi : ∀ᶠ n in 𝒰, MapsTo (g n) (ball a r) (Φ.goodSet i n)) :
    (∃ h, Φ.ConvTo g h (ball a r)) ∨ ∃ x, Φ.EscTo g x (ball a r) := by
  -- continuity at a point of the disc
  have hmem : ∀ z ∈ ball a r, ∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 z) → ∀ᶠ n in 𝒰, ζ n ∈ ball a r :=
    fun z hz ζ hζ => hζ.eventually (isOpen_ball.mem_nhds hz)
  rcases i with q | x
  · left
    have hqN := Φ.centres_notMem q.2
    obtain ⟨h1, h2, h3, h4⟩ := Φ.coord_hol q.1 hqN
    obtain ⟨G, hG, hGc, hGb⟩ := exists_contConv (𝒰 := 𝒰) (g := fun n z => Φ.coords q.1 n (g n z))
      (a := a) (r := r) (B := 1 / 2) (by
        filter_upwards [hg, hi, Φ.coords_hol q.1 hqN] with n k1 k2 k3
        exact ⟨fun z hz => ((k1 z hz).1.read k3.1 (k2 hz).1).differentiableAt.differentiableWithinAt,
          fun z hz => (k2 hz).2.le⟩)
    have hGt : ∀ z ∈ ball a r, G z ∈ ball (0 : ℂ) 1 := fun z hz =>
      mem_ball_zero_iff.2 ((hGb z hz).trans_lt (by norm_num))
    refine ⟨fun z => (Φ.coord q.1).symm (G z), fun z hz => ⟨HolInto.of_chart h1
      (hG.analyticAt (isOpen_ball.mem_nhds hz)) (h4 (hGt z hz)), fun ζ hζ => ?_⟩⟩
    refine Φ.lim_congr (Φ.lim_coords q.1 hqN _ (hGt z hz) _ (hGc z hz ζ hζ)) ?_
    filter_upwards [hi, hmem z hz ζ hζ] with n k1 k2
    exact (Φ.coords q.1 n).left_inv (k1 k2).1
  · have hne : ∀ᶠ n in 𝒰, ∀ z ∈ ball a r, Φ.W x n (g n z) ≠ 0 := by
      filter_upwards [hg, hi, Φ.W_ne_zero x] with n k1 k2 k3 z hz
      exact k3 _ (k2 hz).1 (k1 z hz).2
    have hd : ∀ᶠ n in 𝒰, DifferentiableOn ℂ (fun z => Φ.W x n (g n z)) (ball a r) := by
      filter_upwards [hg, hi, Φ.W_hol x] with n k1 k2 k3 z hz
      exact ((k1 z hz).1.read k3 (k2 hz).1).differentiableAt.differentiableWithinAt
    obtain ⟨G, hG, hGc, hGb⟩ := exists_contConv (𝒰 := 𝒰) (g := fun n z => Φ.W x n (g n z))
      (a := a) (r := r) (B := 1 / 2) (by
        filter_upwards [hd, hi] with n k1 k2 using ⟨k1, fun z hz => (k2 hz).2.le⟩)
    rcases eq_zero_or_ne_zero hd hG hGc hne with h0 | h0
    · -- the first coordinate tends to zero; the second one is `c / W`
      have hnorm : ∀ᶠ n in 𝒰, ∀ z ∈ ball a r, ‖Φ.c x n / Φ.W x n (g n z)‖ ≤ 1 := by
        filter_upwards [hi, hne, Φ.W_target x] with n k2 k3 k4 z hz
        have h5 := ((k4 _).1 ((Φ.W x n).map_source (k2 hz).1)).2
        have h6 := norm_pos_iff.2 (k3 z hz)
        rw [norm_div]
        rcases h5 with h5 | h5
        · rw [h5]; simp
        · exact (div_le_one h6).2 h5.le
      have hd' : ∀ᶠ n in 𝒰, DifferentiableOn ℂ (fun z => Φ.c x n / Φ.W x n (g n z)) (ball a r) := by
        filter_upwards [hd, hne] with n k1 k2
        exact (differentiableOn_const _).div k1 k2
      obtain ⟨H, hH, hHc, hHb⟩ := exists_contConv (𝒰 := 𝒰)
        (g := fun n z => Φ.c x n / Φ.W x n (g n z)) (hd'.and hnorm)
      have hesc : (∀ z ∈ ball a r, H z = 0) → Φ.EscTo g x (ball a r) := by
        intro hH0 z hz ζ hζ
        refine ⟨?_, h0 z hz ▸ hGc z hz ζ hζ, hH0 z hz ▸ hHc z hz ζ hζ⟩
        filter_upwards [hi, hmem z hz ζ hζ] with n k1 k2 using (k1 k2).1
      rcases 𝒰.eventually_or.1 (Eventually.of_forall fun n => em (Φ.c x n = 0)) with hc | hc
      · refine Or.inr ⟨x, hesc fun z hz => tendsto_nhds_unique (hHc.tendsto hz) ?_⟩
        exact tendsto_const_nhds.congr' (hc.mono fun n h => by simp only [h, zero_div])
      rcases eq_zero_or_ne_zero hd' hH hHc (by
        filter_upwards [hc, hne] with n k1 k2 z hz using div_ne_zero k1 (k2 z hz)) with h1 | h1
      · exact Or.inr ⟨x, hesc h1⟩
      · left
        refine ⟨fun z => 𝒟.pt (partner x) (H z), fun z hz => ⟨HolInto.of_chart (𝒟.hol _)
          (hH.analyticAt (isOpen_ball.mem_nhds hz)) (𝒟.mem_target (hHb z hz)), fun ζ hζ => ?_⟩⟩
        refine Φ.lim_congr (Φ.lim_W (partner x) _ (h1 z hz) (hHb z hz) _ (hHc z hz ζ hζ)) ?_
        filter_upwards [hi, hmem z hz ζ hζ, hc, Φ.W_partner x, Φ.W_target x] with n k1 k2 k3 k4 k5
        have h6 := (k5 _).1 ((Φ.W x n).map_source (k1 k2).1)
        rw [← k4 k3 _ (h6.2.resolve_left k3) h6.1, (Φ.W x n).left_inv (k1 k2).1]
    · left
      refine ⟨fun z => 𝒟.pt x (G z), fun z hz => ⟨HolInto.of_chart (𝒟.hol _)
        (hG.analyticAt (isOpen_ball.mem_nhds hz)) (𝒟.mem_target ((hGb z hz).trans (by norm_num))),
        fun ζ hζ => ?_⟩⟩
      refine Φ.lim_congr (Φ.lim_W x _ (h0 z hz) ((hGb z hz).trans (by norm_num)) _
        (hGc z hz ζ hζ)) ?_
      filter_upwards [hi, hmem z hz ζ hζ] with n k1 k2
      exact (Φ.W x n).left_inv (k1 k2).1

/-- The alternative of `exists_limit_or_escape` near a point. -/
def Alternative (g : ∀ n, ℂ → (Y n).S) (a : ℂ) : Prop :=
  ∃ r > 0, (∃ h, Φ.ConvTo g h (ball a r)) ∨ ∃ x, Φ.EscTo g x (ball a r)

/-- **The alternative on a connected open set.** -/
theorem limit_or_escape {g : ∀ n, ℂ → (Y n).S} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩ : IsPreconnected Ω) (hne : Ω.Nonempty) (h : ∀ a ∈ Ω, Φ.Alternative g a) :
    (∃ h, Φ.ConvTo g h Ω) ∨ ∃ x, Φ.EscTo g x Ω := by
  classical
  obtain ⟨a₀, ha₀⟩ := hne
  let S : ℂ → ℂ → Prop := fun a b => ((∃ q, Φ.Lim (fun n => g n a) q) ↔
    ∃ q, Φ.Lim (fun n => g n b) q) ∧ ∀ x, Φ.Esc x (fun n => g n a) ↔ Φ.Esc x fun n => g n b
  have hsym : ∀ {a b}, S a b → S b a := fun h => ⟨h.1.symm, fun x => (h.2 x).symm⟩
  have htr : ∀ {a b c}, S a b → S b c → S a c := fun h h' =>
    ⟨h.1.trans h'.1, fun x => (h.2 x).trans (h'.2 x)⟩
  have hloc : ∀ a ∈ Ω, ∃ r > 0, ∀ b ∈ ball a r, S a b := by
    intro a ha
    obtain ⟨r, hr, ⟨h, hh⟩ | ⟨x, hx⟩⟩ := h a ha
    · refine ⟨r, hr, fun b hb => ?_⟩
      have h1 := (hh a (mem_ball_self hr)).2 _ tendsto_const_nhds
      have h2 := (hh b hb).2 _ tendsto_const_nhds
      exact ⟨iff_of_true ⟨_, h1⟩ ⟨_, h2⟩, fun x => iff_of_false (Φ.not_esc h1 x) (Φ.not_esc h2 x)⟩
    · refine ⟨r, hr, fun b hb => ?_⟩
      have h1 := hx a (mem_ball_self hr) _ tendsto_const_nhds
      have h2 := hx b hb _ tendsto_const_nhds
      refine ⟨iff_of_false (fun ⟨q, hq⟩ => Φ.not_esc hq x h1) fun ⟨q, hq⟩ => Φ.not_esc hq x h2,
        fun y => ⟨fun h3 => (Φ.esc_iff_of_esc h1 h3 _).1 h2, fun h3 =>
          (Φ.esc_iff_of_esc h2 h3 _).1 h1⟩⟩
  have hS : ∀ b ∈ Ω, S a₀ b := fun b hb => hΩ.induction₂ S (fun a ha => by
      obtain ⟨r, hr, h1⟩ := hloc a ha
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr)] with b hb using h1 b hb)
    (fun _ _ _ _ _ _ => htr) (fun _ _ _ _ => hsym) ha₀ hb
  rcases Φ.lim_or_esc' fun n => g n a₀ with h0 | ⟨x, hx⟩
  · left
    have h1 : ∀ b ∈ Ω, ∃ q, Φ.Lim (fun n => g n b) q := fun b hb => (hS b hb).1.1 h0
    choose! f hf using h1
    refine ⟨f, fun a ha => ?_⟩
    obtain ⟨r, hr, ⟨h, hh⟩ | ⟨x, hx⟩⟩ := h a ha
    · have h2 : ∀ b ∈ Ω ∩ ball a r, h b = f b := fun b hb =>
        Φ.lim_unique ((hh b hb.2).2 _ tendsto_const_nhds) (hf b hb.1)
      have har := mem_ball_self (x := a) hr
      refine ⟨(hh a har).1.congr ?_, fun ζ hζ => ?_⟩
      · filter_upwards [hΩo.mem_nhds ha, isOpen_ball.mem_nhds har] with b hb hb' using h2 b ⟨hb, hb'⟩
      · rw [← h2 a ⟨ha, har⟩]; exact (hh a har).2 ζ hζ
    · exact absurd (hx a (mem_ball_self hr) _ tendsto_const_nhds) (Φ.not_esc (hf a ha) x)
  · right
    refine ⟨x, fun a ha ζ hζ => ?_⟩
    obtain ⟨r, hr, ⟨h, hh⟩ | ⟨y, hy⟩⟩ := h a ha
    · exact absurd (((hS a ha).2 x).1 hx) (Φ.not_esc ((hh a (mem_ball_self hr)).2 _
        tendsto_const_nhds) x)
    · exact (Φ.esc_iff_of_esc (hy a (mem_ball_self hr) _ tendsto_const_nhds)
        (((hS a ha).2 x).1 hx) _).1 (hy a (mem_ball_self hr) ζ hζ)

variable {Φ} in
lemma ConvTo.mono {g : ∀ n, ℂ → (Y n).S} {h : ℂ → X.S} {Ω Ω' : Set ℂ} (hc : Φ.ConvTo g h Ω)
    (hs : Ω' ⊆ Ω) : Φ.ConvTo g h Ω' := fun z hz => hc z (hs hz)

/-! ## 4. Values of the limits -/

/-- Being constant near a point. -/
def LocalConst (h : ℂ → X.S) (a : ℂ) : Prop := ∀ᶠ z in 𝓝 a, h z = h a

/-- **Hurwitz's theorem** for maps into the surfaces `Y_n`. -/
theorem exists_seq_eq {g : ∀ n, ℂ → (Y n).S} {h : ℂ → X.S} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : ∀ᶠ n in 𝒰, ∀ z ∈ ball a r, HolInto (Y n) (g n) z) (hc : Φ.ConvTo g h (ball a r))
    (hne : ¬ LocalConst h a) {t : ∀ n, (Y n).S} (ht : Φ.Lim t (h a)) :
    ∃ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 a) ∧ ∀ᶠ n in 𝒰, g n (ζ n) = t n := by
  have har := mem_ball_self (x := a) hr
  have hqN := Φ.lim_notMem ht
  set q := h a with hq
  obtain ⟨h1, h2, h3, h4⟩ := Φ.coord_hol q hqN
  have hcont : ContinuousAt (fun z => Φ.coord q (h z)) a :=
    ((hc a har).1.read h1 h2).continuousAt
  have h5 : ∀ᶠ z in 𝓝 a, h z ∈ (Φ.coord q).source ∧ ‖Φ.coord q (h z)‖ < 1 ∧ z ∈ ball a r := by
    refine ((hc a har).1.1.eventually ((Φ.coord q).open_source.mem_nhds h2)).and
      ((hcont.norm.eventually (gt_mem_nhds ?_)).and (isOpen_ball.mem_nhds har))
    change ‖Φ.coord q q‖ < 1
    rw [h3, norm_zero]; exact one_pos
  obtain ⟨s, hs, hsb⟩ := Metric.eventually_nhds_iff_ball.1 h5
  have key : ∀ z ∈ ball a s, ∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 z) →
      (∀ᶠ n in 𝒰, g n (ζ n) ∈ (Φ.coords q n).source) ∧
        Tendsto (fun n => Φ.coords q n (g n (ζ n))) 𝒰 (𝓝 (Φ.coord q (h z))) := fun z hz ζ hζ => by
    obtain ⟨k1, k2, k3⟩ := hsb z hz
    refine Φ.coords_lim q hqN _ (mem_ball_zero_iff.2 k2) _ ?_
    rw [(Φ.coord q).left_inv k1]; exact (hc z k3).2 ζ hζ
  have hs2 : closedBall a (s / 2) ⊆ ball a s := closedBall_subset_ball (by linarith)
  have hsrc : ∀ᶠ n in 𝒰, ∀ z ∈ closedBall a (s / 2), g n z ∈ (Φ.coords q n).source := by
    refine eventually_forall_of_seq fun ζ hζ => ?_
    obtain ⟨z, hz, hz'⟩ := exists_tendsto_of_mem_compact (isCompact_closedBall _ _) hζ
    exact (key z (hs2 hz) ζ hz').1
  have hs3 : ball a (s / 2) ⊆ ball a s := ball_subset_closedBall.trans hs2
  have hne' : ¬ ∀ᶠ z in 𝓝 a, Φ.coord q (h z) = Φ.coord q (h a) := fun hev => hne (by
    filter_upwards [hev, isOpen_ball.mem_nhds (mem_ball_self hs)] with z k1 k2
    exact (Φ.coord q).injOn (hsb z k2).1 h2 k1)
  obtain ⟨ζ, hζ, hζt⟩ := exists_tendsto_eq (𝒰 := 𝒰) (g := fun n z => Φ.coords q n (g n z))
    (G := fun z => Φ.coord q (h z)) (a := a) (r := s / 2) (by positivity) (by
      filter_upwards [hg, hsrc, Φ.coords_hol q hqN] with n k1 k2 k3 z hz
      exact ((k1 z (hsb z (hs3 hz)).2.2).read k3.1
        (k2 z (ball_subset_closedBall hz))).differentiableAt.differentiableWithinAt)
    (fun z hz => ((hc z (hsb z (hs3 hz)).2.2).1.read h1
      (hsb z (hs3 hz)).1).differentiableAt.differentiableWithinAt)
    (fun z hz ζ hζ => (key z (hs3 hz) ζ hζ).2) hne'
    (w := fun n => Φ.coords q n (t n)) (by
      change Tendsto _ _ (𝓝 (Φ.coord q q))
      rw [h3]
      refine (Φ.coords_lim q hqN 0 (mem_ball_self one_pos) t ?_).2
      have : (Φ.coord q).symm 0 = q := by rw [← h3, (Φ.coord q).left_inv h2]
      rwa [this])
  refine ⟨ζ, hζ, ?_⟩
  have ht' := Φ.coords_lim q hqN 0 (mem_ball_self one_pos) t (by
    have : (Φ.coord q).symm 0 = q := by rw [← h3, (Φ.coord q).left_inv h2]
    rwa [this])
  filter_upwards [hζt, ht'.1, hsrc, hζ.eventually (closedBall_mem_nhds a (half_pos hs))]
    with n k1 k2 k3 k4
  exact (Φ.coords q n).injOn (k3 _ k4) k2 k1

/-- A holomorphic map on a connected open set which is constant near one point is constant near every
point. -/
theorem localConst_of_isPreconnected {h : ℂ → X.S} {Ω : Set ℂ} (hΩ : IsPreconnected Ω)
    (hh : ∀ z ∈ Ω, HolInto X h z) {a b : ℂ} (ha : a ∈ Ω) (hb : b ∈ Ω) (hc : LocalConst h a) :
    LocalConst h b := by
  refine (hΩ.induction₂ (fun a b => LocalConst h a ↔ LocalConst h b) (fun a ha => ?_)
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ha hb).1 hc
  refine mem_nhdsWithin_of_mem_nhds ?_
  by_cases h1 : LocalConst h a
  · filter_upwards [h1.eventually_nhds] with b hb
    exact iff_of_true h1 (hb.mono fun z hz => hz.trans hb.self_of_nhds.symm)
  · obtain ⟨hcont, ψ, hψ, hs, han⟩ := hh a ha
    have h2 : ∀ᶠ z in 𝓝[≠] a, ψ (h z) ≠ ψ (h a) := by
      rcases (han.sub (analyticAt_const (v := ψ (h a)))).eventually_eq_zero_or_eventually_ne_zero
        with h3 | h3
      · refine absurd ?_ h1
        filter_upwards [h3, hcont.eventually (ψ.open_source.mem_nhds hs)] with z hz hz'
        exact ψ.injOn hz' hs (sub_eq_zero.1 hz)
      · exact h3.mono fun z hz => sub_ne_zero.1 hz
    have h3 := han.deriv.eventually_eq_zero_or_eventually_ne_zero
    rcases h3 with h3 | h3
    · exfalso
      obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and han.eventually_analyticAt)
      have h4 : ∀ z ∈ ball a r, ψ (h z) = ψ (h a) := fun z hz =>
        isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
          (fun v hv => (hrs v hv).2.differentiableAt.differentiableWithinAt)
          (fun v hv => (hrs v hv).1) hz (mem_ball_self hr)
      obtain ⟨z, hz, hz'⟩ := (h2.and (Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (ball_mem_nhds a hr))).exists
      exact hz (h4 z hz')
    · filter_upwards [eventually_nhdsWithin_iff.1 h3] with b hb
      refine iff_of_false h1 fun h4 => ?_
      by_cases hba : b = a
      · exact h1 (hba ▸ h4)
      · refine hb hba ?_
        have : (fun w => ψ (h w)) =ᶠ[𝓝 b] fun _ => ψ (h b) := h4.mono fun z hz => by
          simp only [hz]
        rw [this.deriv_eq, deriv_const]

lemma eq_of_localConst {h : ℂ → X.S} {Ω : Set ℂ} (hΩ : IsPreconnected Ω)
    (hh : ∀ z ∈ Ω, HolInto X h z) {a b : ℂ} (ha : a ∈ Ω) (hb : b ∈ Ω) (hc : LocalConst h a) :
    h b = h a := by
  refine hΩ.induction₂ (fun a b => h b = h a) (fun x hx => ?_)
    (fun _ _ _ _ _ _ h1 h2 => h2.trans h1) (fun _ _ _ _ => Eq.symm) ha hb
  exact mem_nhdsWithin_of_mem_nhds (localConst_of_isPreconnected hΩ hh ha hx hc)

/-- **Limits of injective maps are injective**, unless they are constant. -/
theorem injOn_of_limit {g : ∀ n, ℂ → (Y n).S} {h : ℂ → X.S} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩ : IsPreconnected Ω)
    (hg : ∀ᶠ n in 𝒰, ∀ z ∈ Ω, HolInto (Y n) (g n) z) (hc : Φ.ConvTo g h Ω)
    (hi : ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 a) → (∀ᶠ n in 𝒰, g n (ζ n) = g n b) →
      a = b) (hne : ∃ a ∈ Ω, ∃ b ∈ Ω, h a ≠ h b) : InjOn h Ω := by
  intro a ha b hb hab
  have h1 : ¬ LocalConst h a := fun h1 => by
    obtain ⟨a', ha', b', hb', h2⟩ := hne
    have hh := fun z hz => (hc z hz).1
    exact h2 ((eq_of_localConst hΩ hh ha ha' h1).trans (eq_of_localConst hΩ hh ha hb' h1).symm)
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 hΩo a ha
  obtain ⟨ζ, hζ, hζb⟩ := Φ.exists_seq_eq hr (hg.mono fun n hn z hz => hn z (hrs hz))
    (hc.mono hrs) h1 (t := fun n => g n b) (hab ▸ (hc b hb).2 _ tendsto_const_nhds)
  exact hi a ha b hb ζ hζ hζb

end Degeneration

end GWMemoir.General
