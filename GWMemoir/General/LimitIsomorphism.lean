import GWMemoir.General.IsomorphismLimits
import GWMemoir.General.GluedSurface

/-!
# The limit of a sequence of isomorphisms is an isomorphism

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.4, Propositions 3.3
and 3.5 (pp. 64–65) and Appendix 5.2 (pp. 146–149).  The setting is that of `IsoData`:
isomorphisms `φ_n : Y_n → Y'_n`, `U'_n ∘ φ_n = U_n`, between families which degenerate to `(X, u)` and
`(X', u')`, stable by components.

* `IsoData.limMap`: the limit on the complement of the nodal points; `limMap_symm_limMap`: the limit
  of `φ_n⁻¹` is its inverse; `holMapAt_limMap`: it is holomorphic.
* `IsoData.extMap`: the extension over the nodal points; `IsoData.extHomeo`: a homeomorphism.
* `Degeneration.neckNbhd Φ x ρ n`: the part `{|W_x| < ρ, |c_n / W_x| < ρ}` of the neck at `x`, which is
  the disc `{|W_x| < ρ}` if the node is not glued.
* **`IsoData.exists_limit_iso`**: there is an isomorphism `φ₀ : X → X'` with `u' ∘ φ₀ = u`, such that
  `φ_n → φ₀` away from the nodes (Lemma 3.4), and for every `δ` there is `ρ` such that `φ_n` maps the
  neck of width `ρ` at `x` into the neck of width `δ` at `φ₀(x)` (Propositions 3.3, 3.5).
-/

set_option autoImplicit false

open Set Filter Topology Metric Function

noncomputable section

namespace GWMemoir.General

open NodalSurface SmallDiskStructure

variable {ι : Type} {𝒰 : Ultrafilter ι} {m : ℕ} {X X' : NodalSurface m}
  {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure X'} {Y Y' : ι → NodalSurface m}

/-! ## 1. Neighbourhoods of the nodal points -/

lemma exists_disk_subset (𝒟 : SmallDiskStructure X) {V : Set X.S} {x : nodalPts X}
    (hV : V ∈ 𝓝 x.1) : ∃ ρ > 0, ρ < 1 ∧ 𝒟.disk x ρ ⊆ V := by
  have h0 : (0 : ℂ) ∈ (𝒟.chart x).target := 𝒟.mem_target (by simp)
  have e : (𝒟.chart x).symm 0 = x.1 := by rw [← 𝒟.zero x, (𝒟.chart x).left_inv (𝒟.mem x)]
  have h1 := ((𝒟.chart x).continuousAt_symm h0).eventually (e.symm ▸ hV)
  obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨min r (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num), fun p hp => ?_⟩
  have : (𝒟.chart x).symm (𝒟.chart x p) ∈ V :=
    hrs _ (mem_ball_zero_iff.2 (hp.2.trans_le (min_le_left _ _)))
  rwa [(𝒟.chart x).left_inv hp.1] at this

/-- A compact set without nodal points does not meet small discs. -/
lemma exists_disk_disjoint (𝒟 : SmallDiskStructure X) {K : Set X.S} (hK : IsCompact K)
    (h : ∀ q ∈ K, q ∉ nodalPts X) : ∃ ρ > 0, ρ < 1 ∧ ∀ x, ∀ q ∈ K, q ∉ 𝒟.disk x ρ := by
  have := (finite_nodalPts X).to_subtype
  have := Fintype.ofFinite (nodalPts X)
  have h1 : ∀ x : nodalPts X, ∃ ρ > 0, ρ < 1 ∧ 𝒟.disk x ρ ⊆ Kᶜ := fun x =>
    exists_disk_subset 𝒟 (hK.isClosed.isOpen_compl.mem_nhds fun hx => h _ hx x.2)
  choose ρ h2 h3 h4 using h1
  obtain ⟨r, hr, hrs⟩ : ∃ r > 0, r < 1 ∧ ∀ x, r ≤ ρ x := by
    rcases isEmpty_or_nonempty (nodalPts X) with h0 | h0
    · exact ⟨1 / 2, by norm_num, by norm_num, fun x => h0.elim x⟩
    · obtain ⟨x, hx⟩ := Finite.exists_min ρ
      exact ⟨ρ x, h2 x, h3 x, hx⟩
  exact ⟨r, hr, hrs.1, fun x q hq hqx => h4 x (disk_mono (hrs.2 x) hqx) hq⟩

lemma ne_zero_of_notMem {q : X.S} (hq : q ∉ nodalPts X) {x : nodalPts X}
    (hs : q ∈ (𝒟.chart x).source) : 𝒟.chart x q ≠ 0 := fun h0 => hq (by
  have : q = x.1 := by
    rw [← (𝒟.chart x).left_inv hs, h0, ← 𝒟.zero x, (𝒟.chart x).left_inv (𝒟.mem x)]
  rw [this]; exact x.2)

lemma pt_notMem {x : nodalPts X} {z : ℂ} (h0 : z ≠ 0) (hz : ‖z‖ ≤ 1) : 𝒟.pt x z ∉ nodalPts X :=
  fun h => by
    have h1 := eq_of_nodal_mem (𝒟 := 𝒟) (y := ⟨_, h⟩) (x := x) (pt_mem_cdisk hz hz)
    have h2 : 𝒟.pt x z = x.1 := congrArg Subtype.val h1
    have h3 := chart_pt (𝒟 := 𝒟) (x := x) hz
    rw [h2, 𝒟.zero] at h3
    exact h0 h3.symm

lemma isPreconnected_punctured {ρ : ℝ} (hρ : ρ ≤ 1) (x : nodalPts X) :
    IsPreconnected (𝒟.pt x '' (ball 0 ρ \ {0})) := by
  refine (isPreconnected_punctured_ball (0 : ℂ) ρ).image _ fun z hz => ?_
  exact (𝒟.continuousOn_pt x z (ball_subset_closedBall (ball_subset_ball hρ hz.1))).mono
    fun w hw => ball_subset_closedBall (ball_subset_ball hρ hw.1)

namespace Degeneration

variable (Φ : Degeneration 𝒰 𝒟 Y)

/-- **The neck of width `ρ` at `x`**: `|W_x| < ρ` and `|c_n / W_x| < ρ`. -/
def neckNbhd (x : nodalPts X) (ρ : ℝ) (n : ι) : Set (Y n).S :=
  {t | t ∈ (Φ.W x n).source ∧ ‖Φ.W x n t‖ < ρ ∧ ‖Φ.c x n / Φ.W x n t‖ < ρ}

lemma mem_neckNbhd_of_esc {t : ∀ n, (Y n).S} {x : nodalPts X} (h : Φ.Esc x t) {ρ : ℝ}
    (hρ : 0 < ρ) : ∀ᶠ n in 𝒰, t n ∈ Φ.neckNbhd x ρ n := by
  have h1 := h.2.1.norm
  have h2 := h.2.2.norm
  rw [norm_zero] at h1 h2
  filter_upwards [h.1, h1.eventually (gt_mem_nhds hρ), h2.eventually (gt_mem_nhds hρ)] with n a b c
    using ⟨a, b, c⟩

lemma mem_neckNbhd_of_lim {t : ∀ n, (Y n).S} {x : nodalPts X} {q : X.S} (h : Φ.Lim t q) {ρ : ℝ}
    (hρ1 : ρ ≤ 1) (hq : q ∈ 𝒟.disk x ρ) : ∀ᶠ n in 𝒰, t n ∈ Φ.neckNbhd x ρ n := by
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt hq.2
  have h0 := ne_zero_of_notMem (Φ.lim_notMem h) hq.1
  obtain ⟨h1, h2⟩ := Φ.W_lim x _ h0 (hq.2.trans_le hρ1) t (by rwa [𝒟.pt_chart hq.1])
  have h3 : Tendsto (fun n => Φ.c x n / Φ.W x n (t n)) 𝒰 (𝓝 0) := by
    have := (Φ.c_lim x).div h2 h0
    rwa [zero_div] at this
  have h4 := h3.norm
  rw [norm_zero] at h4
  filter_upwards [h1, h2.norm.eventually (gt_mem_nhds hq.2), h4.eventually (gt_mem_nhds hρ)]
    with n a b c using ⟨a, b, c⟩

/-- The second coordinate of a point of the neck. -/
lemma partner_coord (x : nodalPts X) : ∀ᶠ n in 𝒰, Φ.c x n ≠ 0 → ∀ t ∈ (Φ.W x n).source,
    t ∈ (Φ.W (partner x) n).source ∧ Φ.W (partner x) n t = Φ.c x n / Φ.W x n t ∧
      Φ.W x n t ≠ 0 := by
  filter_upwards [Φ.W_target x, Φ.W_partner x, Φ.W_target (partner x)] with n h3 h4 h5 h2 t h1
  have h6 := (h3 _).1 ((Φ.W x n).map_source h1)
  have h7 : ‖Φ.c x n‖ < ‖Φ.W x n t‖ := h6.2.resolve_left h2
  have hpos : 0 < ‖Φ.W x n t‖ := (norm_nonneg _).trans_lt h7
  have h8 : Φ.c x n / Φ.W x n t ∈ (Φ.W (partner x) n).target := by
    rw [h5, Φ.c_partner, norm_div]
    refine ⟨(div_lt_one hpos).2 h7, Or.inr ?_⟩
    rw [lt_div_iff₀ hpos]
    exact mul_lt_of_lt_one_right (norm_pos_iff.2 h2) h6.1
  have h9 := h4 h2 _ h7 h6.1
  rw [(Φ.W x n).left_inv h1] at h9
  exact ⟨h9 ▸ (Φ.W (partner x) n).map_target h8, by
    conv_lhs => rw [h9]
    exact (Φ.W (partner x) n).right_inv h8, norm_pos_iff.1 hpos⟩

/-- A glued neck, seen from the other nodal point. -/
lemma neckNbhd_partner (x : nodalPts X) : ∀ᶠ n in 𝒰, Φ.c x n ≠ 0 → ∀ ρ,
    Φ.neckNbhd x ρ n ⊆ Φ.neckNbhd (partner x) ρ n := by
  filter_upwards [Φ.partner_coord x] with n h1 h0 ρ t ⟨a, b, c⟩
  obtain ⟨h2, h3, h4⟩ := h1 h0 t a
  refine ⟨h2, by rwa [h3], ?_⟩
  rw [h3, Φ.c_partner, div_div_cancel₀ h0]; exact b

/-- **Points of the necks** escape, or converge to a point of one of the two discs. -/
theorem esc_or_lim_of_mem_neckNbhd {t : ∀ n, (Y n).S} {x : nodalPts X} {ρ : ℝ} (hρ : ρ ≤ 1)
    (h : ∀ᶠ n in 𝒰, t n ∈ Φ.neckNbhd x ρ n) :
    Φ.Esc x t ∨ ∃ y, ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ ≤ ρ ∧ Φ.Lim t (𝒟.pt y z) := by
  obtain ⟨z, hz, h1⟩ := exists_tendsto_of_mem_compact (𝒰 := 𝒰) (isCompact_closedBall (0 : ℂ) ρ)
    (t := fun n => Φ.W x n (t n)) (h.mono fun n h => mem_closedBall_zero_iff.2 h.2.1.le)
  obtain ⟨z', hz', h2⟩ := exists_tendsto_of_mem_compact (𝒰 := 𝒰) (isCompact_closedBall (0 : ℂ) ρ)
    (t := fun n => Φ.c x n / Φ.W x n (t n)) (h.mono fun n h => mem_closedBall_zero_iff.2 h.2.2.le)
  rw [mem_closedBall_zero_iff] at hz hz'
  by_cases h0 : z = 0
  · by_cases h0' : z' = 0
    · subst h0 h0'
      exact Or.inl ⟨h.mono fun n h => h.1, h1, h2⟩
    · refine Or.inr ⟨partner x, z', h0', hz', ?_⟩
      refine Φ.lim_congr (Φ.lim_W (partner x) z' h0' (hz'.trans hρ) _ h2) ?_
      filter_upwards [h, h2.eventually_ne h0', Φ.partner_coord x] with n k1 k2 k3
      obtain ⟨k4, k5, -⟩ := k3 (fun hc => k2 (by simp only [hc, zero_div])) _ k1.1
      rw [← k5, (Φ.W (partner x) n).left_inv k4]
  · refine Or.inr ⟨x, z, h0, hz, ?_⟩
    refine Φ.lim_congr (Φ.lim_W x z h0 (hz.trans hρ) _ h1) ?_
    filter_upwards [h] with n k1 using (Φ.W x n).left_inv k1.1

/-- The necks are connected. -/
theorem isPreconnected_neckNbhd (x : nodalPts X) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∀ᶠ n in 𝒰, IsPreconnected (Φ.neckNbhd x ρ n) := by
  filter_upwards [Φ.W_target x] with n h1
  set A : Set ℂ := {z | ‖z‖ < ρ ∧ ‖Φ.c x n / z‖ < ρ ∧ z ∈ (Φ.W x n).target} with hA
  have h2 : Φ.neckNbhd x ρ n = (Φ.W x n).symm '' A := by
    ext t
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨Φ.W x n t, ⟨b, c, (Φ.W x n).map_source a⟩, (Φ.W x n).left_inv a⟩
    · rintro ⟨z, ⟨a, b, c⟩, rfl⟩
      refine ⟨(Φ.W x n).map_target c, ?_, ?_⟩ <;> rw [(Φ.W x n).right_inv c]
      exacts [a, b]
  rw [h2]
  refine IsPreconnected.image ?_ _ ((Φ.W x n).continuousOn_symm.mono fun z hz => hz.2.2)
  by_cases h0 : Φ.c x n = 0
  · have : A = ball 0 ρ := by
      ext z
      rw [hA, mem_ofPred_eq, h1, h0, zero_div, norm_zero, mem_ball_zero_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, hρ, h.trans_le hρ1, Or.inl rfl⟩⟩
    rw [this]; exact (convex_ball _ _).isPreconnected
  · have hc : 0 < ‖Φ.c x n‖ := norm_pos_iff.2 h0
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have : A = (fun w : ℂ => (ρ : ℂ) * w) '' {w | ‖Φ.c x n‖ / ρ ^ 2 < ‖w‖ ∧ ‖w‖ < 1} := by
      ext z
      rw [hA, mem_ofPred_eq, h1, or_iff_right h0]
      constructor
      · rintro ⟨a, b, c, d⟩
        have hz : 0 < ‖z‖ := hc.trans d
        refine ⟨z / ρ, ⟨?_, ?_⟩, mul_div_cancel₀ z hρc⟩
        · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
            div_lt_div_iff₀ (by positivity) hρ]
          rw [norm_div, div_lt_iff₀ hz] at b
          nlinarith
        · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
          exact (div_lt_one hρ).2 a
      · rintro ⟨w, ⟨a, b⟩, rfl⟩
        have e : ‖(ρ : ℂ) * w‖ = ρ * ‖w‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
        rw [div_lt_iff₀ (by positivity)] at a
        have hw : 0 < ‖w‖ := by
          by_contra hcon
          have : ‖w‖ = 0 := le_antisymm (not_lt.1 hcon) (norm_nonneg _)
          rw [this, zero_mul] at a; exact lt_asymm hc a
        have h3 : ρ * ‖w‖ < ρ := mul_lt_of_lt_one_right hρ b
        rw [norm_div, e]
        refine ⟨h3, ?_, h3.trans_le hρ1, ?_⟩
        · rw [div_lt_iff₀ (by positivity)]; nlinarith
        · have : ‖w‖ * ρ ^ 2 ≤ ρ * ‖w‖ := by nlinarith [mul_pos hρ hw]
          linarith
    rw [this]
    exact (isPreconnected_annulus (by positivity)).image _ (by fun_prop)

lemma isOpen_neckNbhd (x : nodalPts X) (ρ : ℝ) :
    ∀ᶠ n in 𝒰, IsOpen (Φ.neckNbhd x ρ n) := by
  filter_upwards [Φ.W_target x] with n h1
  have h2 : ContinuousOn (fun t => Φ.c x n / Φ.W x n t) (Φ.W x n).source := by
    by_cases h0 : Φ.c x n = 0
    · simp only [h0, zero_div]; exact continuousOn_const
    · refine continuousOn_const.div (Φ.W x n).continuousOn fun t ht h3 => ?_
      have h4 := ((h1 _).1 ((Φ.W x n).map_source ht)).2.resolve_left h0
      rw [h3, norm_zero] at h4
      exact absurd h4 (not_lt.2 (norm_nonneg _))
  have h3 := ((Φ.W x n).continuousOn.norm.isOpen_inter_preimage (Φ.W x n).open_source
    (isOpen_gt' ρ)).inter (h2.norm.isOpen_inter_preimage (Φ.W x n).open_source (isOpen_gt' ρ))
  convert h3 using 1
  ext t
  simp only [neckNbhd, mem_ofPred_eq, mem_inter_iff, mem_preimage]
  tauto

end Degeneration

/-! ## 2. The limit away from the nodal points -/

namespace IsoData

variable {Q : Type*} [TopologicalSpace Q] [T2Space Q] {Φ : Degeneration 𝒰 𝒟 Y}
  {Φ' : Degeneration 𝒰 𝒟' Y'} {U : ∀ n, (Y n).S → Q} {u : X.S → Q} {U' : ∀ n, (Y' n).S → Q}
  {u' : X'.S → Q} (I : IsoData Φ Φ' U u U' u')

open Classical in
/-- **The limit of the maps `φ_n`** on the complement of the nodal points. -/
def limMap (q : X.S) : X'.S :=
  if hq : q ∉ nodalPts X then (I.exists_lim hq).choose else Classical.arbitrary X'.S

variable {q : X.S}

theorem lim_limMap (hq : q ∉ nodalPts X) {t : ∀ n, (Y n).S} (ht : Φ.Lim t q) :
    Φ'.Lim (fun n => (I.φ n).φ (t n)) (I.limMap q) := by
  rw [limMap, dif_pos hq]; exact (I.exists_lim hq).choose_spec t ht

lemma limMap_eq {t : ∀ n, (Y n).S} (ht : Φ.Lim t q) {q' : X'.S}
    (h : Φ'.Lim (fun n => (I.φ n).φ (t n)) q') : I.limMap q = q' :=
  Φ'.lim_unique (I.lim_limMap (Φ.lim_notMem ht) ht) h

lemma limMap_notMem (hq : q ∉ nodalPts X) : I.limMap q ∉ nodalPts X' :=
  Φ'.lim_notMem (I.lim_limMap hq (Φ.lim_coord_self hq))

lemma lim_symm {t : ∀ n, (Y n).S} {q' : X'.S} (h : Φ'.Lim (fun n => (I.φ n).φ (t n)) q') :
    Φ.Lim t (I.symm.limMap q') := by
  have h1 := I.symm.lim_limMap (Φ'.lim_notMem h) h
  exact Φ.lim_congr h1 (Eventually.of_forall fun n => symm_φ_apply _ _)

/-- **The limits of `φ_n` and `φ_n⁻¹` are inverse to each other.** -/
theorem limMap_symm_limMap (hq : q ∉ nodalPts X) : I.symm.limMap (I.limMap q) = q :=
  have h := Φ.lim_coord_self hq
  Φ.lim_unique (I.lim_symm (I.lim_limMap hq h)) h

/-- **The limit is holomorphic.** -/
theorem holMapAt_limMap (hq : q ∉ nodalPts X) : HolMapAt X X' I.limMap q := by
  obtain ⟨r, hr, hr1, h, hh⟩ := I.exists_convTo hq
  obtain ⟨m1, m2, m3, m4⟩ := Φ.coord_hol q hq
  have h0 := mem_ball_self (x := (0 : ℂ)) hr
  refine ⟨Φ.coord q, m1, m2, ?_⟩
  rw [m3]
  refine (hh 0 h0).1.congr ?_
  filter_upwards [isOpen_ball.mem_nhds h0] with z hz
  exact (I.limMap_eq (Φ.lim_coords q hq z (ball_subset_ball hr1 hz) _ tendsto_const_nhds)
    ((hh z hz).2 _ tendsto_const_nhds)).symm

lemma continuousAt_limMap (hq : q ∉ nodalPts X) : ContinuousAt I.limMap q :=
  (I.holMapAt_limMap hq).continuousAt

theorem u_limMap (hq : q ∉ nodalPts X) : u' (I.limMap q) = u q := by
  have h := Φ.lim_coord_self hq
  refine tendsto_nhds_unique (I.maps'.lim _ _ (I.lim_limMap hq h)) ((I.maps.lim _ _ h).congr' ?_)
  filter_upwards [I.comm] with n k using (k _).symm

lemma limMap_marked (i : Fin m) : I.limMap (X.marked i) = X'.marked i :=
  I.limMap_eq (Φ.lim_marked i) (Φ'.lim_congr (Φ'.lim_marked i)
    (Eventually.of_forall fun n => ((I.φ n).marked i).symm))

/-! ## 3. The extension over the nodal points -/

/-- Near the nodal points of `X` the limit is near the nodal points of `X'`. -/
lemma exists_near {δ : ℝ} (hδ : 0 < δ) (x : nodalPts X) : ∃ ρ > 0, ρ < 1 ∧
    ∀ p ∈ 𝒟.disk x ρ, p ≠ x.1 → ∃ x', I.limMap p ∈ 𝒟'.disk x' δ := by
  have hK := Degeneration.isCompact_compactPart (𝒟 := 𝒟') δ
  have hKN : ∀ q ∈ Degeneration.compactPart 𝒟' δ, q ∉ nodalPts X' := fun q hq =>
    Degeneration.compactPart_notMem hδ hq
  have hK' : IsCompact (I.symm.limMap '' Degeneration.compactPart 𝒟' δ) :=
    hK.image_of_continuousOn fun q hq =>
      (I.symm.continuousAt_limMap (hKN q hq)).continuousWithinAt
  obtain ⟨ρ, hρ, hρ1, h1⟩ := exists_disk_disjoint 𝒟 hK' (by
    rintro - ⟨q, hq, rfl⟩; exact I.symm.limMap_notMem (hKN q hq))
  refine ⟨ρ, hρ, hρ1, fun p hp hpx => ?_⟩
  by_contra hcon
  push Not at hcon
  have hpN : p ∉ nodalPts X := fun h => hpx (congrArg Subtype.val (eq_of_nodal_mem (𝒟 := 𝒟)
    (y := ⟨p, h⟩) (x := x) (disk_subset_cdisk _ _ (disk_mono hρ1.le hp))))
  exact h1 x p ⟨_, hcon, I.limMap_symm_limMap hpN⟩ hp

lemma disk_disjoint {x y : nodalPts X} (hne : x ≠ y) : Disjoint (𝒟.disk x 1) (𝒟.disk y 1) :=
  Set.disjoint_left.2 fun _ h1 h2 => hne (eq_of_mem (disk_subset_cdisk _ _ h1)
    (disk_subset_cdisk _ _ h2))

lemma mem_disk_punctured {x : nodalPts X} {ρ : ℝ} (hρ : ρ ≤ 1) {p : X.S} :
    p ∈ 𝒟.pt x '' (ball 0 ρ \ {0}) ↔ p ∈ 𝒟.disk x ρ ∧ p ≠ x.1 := by
  constructor
  · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
    rw [mem_ball_zero_iff] at hz
    have h1 := hz.le.trans hρ
    exact ⟨𝒟.pt_mem_disk h1 hz, fun h => pt_notMem hz0 h1 (h ▸ x.2)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨𝒟.chart x p, ⟨mem_ball_zero_iff.2 h1.2, fun h0 => h2 ?_⟩, 𝒟.pt_chart h1.1⟩
    rw [← (𝒟.chart x).left_inv h1.1, mem_singleton_iff.1 h0, ← 𝒟.zero x,
      (𝒟.chart x).left_inv (𝒟.mem x)]

/-- **The nodal point of `X'` at which the limit has the singularity `x`.** -/
theorem exists_nodal (x : nodalPts X) : ∃ x' : nodalPts X', ∀ δ > 0, ∃ ρ > 0, ρ < 1 ∧
    ∀ p ∈ 𝒟.disk x ρ, p ≠ x.1 → I.limMap p ∈ 𝒟'.disk x' δ := by
  have key : ∀ δ > 0, δ ≤ 1 → ∃ x' : nodalPts X', ∃ ρ > 0, ρ < 1 ∧
      ∀ p ∈ 𝒟.disk x ρ, p ≠ x.1 → I.limMap p ∈ 𝒟'.disk x' δ := by
    intro δ hδ hδ1
    obtain ⟨ρ, hρ, hρ1, h1⟩ := I.exists_near hδ x
    have hpc := isPreconnected_punctured (𝒟 := 𝒟) hρ1.le x
    have hp0 : 𝒟.pt x ((ρ / 2 : ℝ) : ℂ) ∈ 𝒟.pt x '' (ball 0 ρ \ {0}) := by
      refine mem_image_of_mem _ ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith
      · simpa using hρ.ne'
    obtain ⟨x', hx'⟩ := h1 _ ((mem_disk_punctured hρ1.le).1 hp0).1
      ((mem_disk_punctured hρ1.le).1 hp0).2
    refine ⟨x', ρ, hρ, hρ1, fun p hp hpx => ?_⟩
    have himg : IsPreconnected (I.limMap '' (𝒟.pt x '' (ball 0 ρ \ {0}))) := by
      refine hpc.image _ fun p hp => (I.continuousAt_limMap ?_).continuousWithinAt
      obtain ⟨z, ⟨hz, hz0⟩, rfl⟩ := hp
      exact pt_notMem hz0 ((mem_ball_zero_iff.1 hz).le.trans hρ1.le)
    have h2 := himg.subset_left_of_subset_union (𝒟'.isOpen_disk x' δ)
      (isOpen_biUnion (s := {y | y ≠ x'}) fun y _ => 𝒟'.isOpen_disk y δ) (by
        rw [Set.disjoint_iUnion₂_right]
        intro y hy
        exact (disk_disjoint hy.symm).mono (disk_mono hδ1) (disk_mono hδ1)) (by
        rintro - ⟨p, hp, rfl⟩
        rw [mem_disk_punctured hρ1.le] at hp
        obtain ⟨y, hy⟩ := h1 p hp.1 hp.2
        by_cases hyx : y = x'
        · exact Or.inl (hyx ▸ hy)
        · exact Or.inr (mem_iUnion₂.2 ⟨y, hyx, hy⟩)) ⟨_, mem_image_of_mem _ hp0, hx'⟩
    exact h2 (mem_image_of_mem _ ((mem_disk_punctured hρ1.le).2 ⟨hp, hpx⟩))
  obtain ⟨x', ρ₁, hρ₁, hρ₁1, h1⟩ := key 1 one_pos le_rfl
  refine ⟨x', fun δ hδ => ?_⟩
  obtain ⟨y, ρ, hρ, hρ1, h2⟩ := key (min δ 1) (by positivity) (min_le_right _ _)
  suffices h : y = x' from ⟨ρ, hρ, hρ1, fun p hp hpx => disk_mono (min_le_left _ _)
    (h ▸ h2 p hp hpx)⟩
  set r := min ρ ρ₁ with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := (min_le_left _ _).trans hρ1.le
  have hp : 𝒟.pt x ((r / 2 : ℝ) : ℂ) ∈ 𝒟.pt x '' (ball 0 r \ {0}) := by
    refine mem_image_of_mem _ ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · simpa using hr0.ne'
  rw [mem_disk_punctured hr1] at hp
  by_contra hne
  exact Set.disjoint_left.1 (disk_disjoint hne)
    (disk_mono (min_le_right _ _) (h2 _ (disk_mono (min_le_left _ _) hp.1) hp.2))
    (h1 _ (disk_mono (min_le_right _ _) hp.1) hp.2)

/-- The limit on the nodal points. -/
def nodal (x : nodalPts X) : nodalPts X' := (I.exists_nodal x).choose

lemma nodal_spec (x : nodalPts X) {δ : ℝ} (hδ : 0 < δ) : ∃ ρ > 0, ρ < 1 ∧
    ∀ p ∈ 𝒟.disk x ρ, p ≠ x.1 → I.limMap p ∈ 𝒟'.disk (I.nodal x) δ :=
  (I.exists_nodal x).choose_spec δ hδ

open Classical in
/-- **The extension of the limit over the nodal points.** -/
def extMap (q : X.S) : X'.S := if hq : q ∈ nodalPts X then (I.nodal ⟨q, hq⟩).1 else I.limMap q

lemma extMap_of_notMem (hq : q ∉ nodalPts X) : I.extMap q = I.limMap q := dif_neg hq

lemma extMap_nodal (x : nodalPts X) : I.extMap x.1 = (I.nodal x).1 := dif_pos x.2

lemma eventually_notMem (q : X.S) : ∀ᶠ p in 𝓝[≠] q, p ∉ nodalPts X := by
  have h1 : (nodalPts X \ {q})ᶜ ∈ 𝓝 q :=
    ((finite_nodalPts X).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with p hp hpq h
  exact hp ⟨h, hpq⟩

theorem continuous_extMap : Continuous I.extMap := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : q ∈ nodalPts X
  · intro V hV
    rw [extMap, dif_pos hq] at hV
    obtain ⟨δ, hδ, -, h1⟩ := exists_disk_subset 𝒟' hV
    obtain ⟨ρ, hρ, hρ1, h2⟩ := I.nodal_spec ⟨q, hq⟩ hδ
    have h3 : 𝒟.disk ⟨q, hq⟩ ρ ∈ 𝓝 q :=
      (𝒟.isOpen_disk ⟨q, hq⟩ ρ).mem_nhds (𝒟.self_mem_disk ⟨q, hq⟩ hρ)
    change ∀ᶠ p in 𝓝 q, I.extMap p ∈ V
    filter_upwards [h3] with p hp
    by_cases hpq : p = q
    · rw [hpq, extMap, dif_pos hq]; exact mem_of_mem_nhds hV
    · have hpN : p ∉ nodalPts X := fun h => hpq (congrArg Subtype.val (eq_of_nodal_mem (𝒟 := 𝒟)
        (y := ⟨p, h⟩) (x := ⟨q, hq⟩) (disk_subset_cdisk _ _ (disk_mono hρ1.le hp))))
      rw [extMap_of_notMem I hpN]
      exact h1 (h2 p hp hpq)
  · refine (I.continuousAt_limMap hq).congr ?_
    filter_upwards [(finite_nodalPts X).isClosed.isOpen_compl.mem_nhds hq] with p hp
    exact (I.extMap_of_notMem hp).symm

theorem extMap_symm_extMap (q : X.S) : I.symm.extMap (I.extMap q) = q := by
  have hcl : IsClosed {q | I.symm.extMap (I.extMap q) = q} :=
    isClosed_eq (I.symm.continuous_extMap.comp I.continuous_extMap) continuous_id
  have h1 : ∀ᶠ p in 𝓝[≠] q, p ∈ {q | I.symm.extMap (I.extMap q) = q} := by
    filter_upwards [eventually_notMem q] with p hp
    rw [I.extMap_of_notMem hp, I.symm.extMap_of_notMem (I.limMap_notMem hp),
      I.limMap_symm_limMap hp]
  have := neBot_punctured q
  exact hcl.mem_of_frequently_of_tendsto h1.frequently
    (tendsto_id.mono_left nhdsWithin_le_nhds)

/-- **The limit as a homeomorphism.** -/
def extHomeo : X.S ≃ₜ X'.S where
  toFun := I.extMap
  invFun := I.symm.extMap
  left_inv := I.extMap_symm_extMap
  right_inv := I.symm.extMap_symm_extMap
  continuous_toFun := I.continuous_extMap
  continuous_invFun := I.symm.continuous_extMap

theorem holMapAt_extMap (q : X.S) : HolMapAt X X' I.extMap q := by
  have key : ∀ p ∉ nodalPts X, HolMapAt X X' I.extMap p := fun p hp => by
    obtain ⟨φ, hφ, hs, hh⟩ := I.holMapAt_limMap hp
    refine ⟨φ, hφ, hs, hh.congr ?_⟩
    have h1 : ContinuousAt φ.symm (φ p) := φ.continuousAt_symm (φ.map_source hs)
    have h2 : (nodalPts X)ᶜ ∈ 𝓝 (φ.symm (φ p)) := by
      rw [φ.left_inv hs]; exact (finite_nodalPts X).isClosed.isOpen_compl.mem_nhds hp
    filter_upwards [h1.eventually h2] with z hz
    exact (I.extMap_of_notMem hz).symm
  refine holMapAt_of_punctured I.continuous_extMap.continuousAt ?_
  filter_upwards [eventually_notMem q] with p hp using key p hp

theorem u_extMap (q : X.S) : u' (I.extMap q) = u q := by
  have hcl : IsClosed {q | u' (I.extMap q) = u q} :=
    isClosed_eq (I.maps'.cont.comp I.continuous_extMap) I.maps.cont
  have h1 : ∀ᶠ p in 𝓝[≠] q, p ∈ {q | u' (I.extMap q) = u q} := by
    filter_upwards [eventually_notMem q] with p hp
    rw [I.extMap_of_notMem hp, I.u_limMap hp]
  have := neBot_punctured q
  exact hcl.mem_of_frequently_of_tendsto h1.frequently
    (tendsto_id.mono_left nhdsWithin_le_nhds)

/-! ## 4. The necks -/

/-- `φ_n` maps thin necks into the union of the necks of width `δ`. -/
lemma exists_neck_union {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ ρ > 0, ρ < 1 ∧ ∀ ρ' ≤ ρ, ∀ x,
    ∀ᶠ n in 𝒰, ∀ t ∈ Φ.neckNbhd x ρ' n, ∃ x', (I.φ n).φ t ∈ Φ'.neckNbhd x' δ n := by
  have hKN : ∀ q ∈ Degeneration.compactPart 𝒟' δ, q ∉ nodalPts X' := fun q hq =>
    Degeneration.compactPart_notMem hδ hq
  have hK' : IsCompact (I.symm.limMap '' Degeneration.compactPart 𝒟' δ) :=
    (Degeneration.isCompact_compactPart (𝒟 := 𝒟') δ).image_of_continuousOn fun q hq =>
      (I.symm.continuousAt_limMap (hKN q hq)).continuousWithinAt
  obtain ⟨ρ, hρ, hρ1, h1⟩ := exists_disk_disjoint 𝒟 hK' (by
    rintro - ⟨q, hq, rfl⟩; exact I.symm.limMap_notMem (hKN q hq))
  refine ⟨ρ / 2, by positivity, by linarith, fun ρ' hρ' x =>
    eventually_forall_of_section fun t ht => ?_⟩
  by_contra hcon
  have hcon' := Ultrafilter.eventually_not.2 hcon
  rcases Φ'.lim_or_esc' fun n => (I.φ n).φ (t n) with ⟨q', hq'⟩ | ⟨x', hx'⟩
  · have h2 : q' ∈ Degeneration.compactPart 𝒟' δ := fun x' hx' => by
      obtain ⟨n, k1, k2⟩ := (hcon'.and (Φ'.mem_neckNbhd_of_lim hq' hδ1 hx')).exists
      exact k1 ⟨x', k2⟩
    have h3 := I.lim_symm hq'
    rcases Φ.esc_or_lim_of_mem_neckNbhd (hρ'.trans (by linarith)) ht with h4 | ⟨y, z, hz0, hz, h4⟩
    · exact Φ.not_esc h3 x h4
    · refine h1 y _ (mem_image_of_mem _ h2) ?_
      rw [Φ.lim_unique h3 h4]
      exact 𝒟.pt_mem_disk (hz.trans (by linarith)) (hz.trans_lt (by linarith))
  · obtain ⟨n, k1, k2⟩ := (hcon'.and (Φ'.mem_neckNbhd_of_esc hx' hδ)).exists
    exact k1 ⟨x', k2⟩

/-- **`φ_n` maps the neck of width `ρ` at `x` into the neck of width `δ` at `φ₀(x)`.** -/
theorem exists_neck_mapsTo {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ ρ > 0, ρ < 1 ∧ ∀ x,
    ∀ᶠ n in 𝒰, MapsTo (I.φ n).φ (Φ.neckNbhd x ρ n) (Φ'.neckNbhd (I.nodal x) δ n) := by
  obtain ⟨ρ₀, hρ₀, hρ₀1, h1⟩ := I.exists_neck_union hδ hδ1
  refine ⟨ρ₀, hρ₀, hρ₀1, fun x => ?_⟩
  -- a point of the neck which stays at a finite distance to the core
  obtain ⟨r, hr, hr1, h2⟩ := I.nodal_spec x hδ
  set z : ℂ := ((min r ρ₀ / 2 : ℝ) : ℂ) with hz
  have hz0 : z ≠ 0 := by
    rw [hz]; exact_mod_cast (by positivity : (0 : ℝ) < min r ρ₀ / 2).ne'
  have hzn : ‖z‖ < min r ρ₀ := by
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [show 0 < min r ρ₀ by positivity]
  have hz1 : ‖z‖ ≤ 1 := (hzn.trans_le ((min_le_left _ _).trans hr1.le)).le
  have hzN := pt_notMem (𝒟 := 𝒟) (x := x) hz0 hz1
  have hL := Φ.lim_W x z hz0 hz1 _ tendsto_const_nhds
  have hmem := Φ.mem_neckNbhd_of_lim hL hρ₀1.le (𝒟.pt_mem_disk hz1 (hzn.trans_le (min_le_right _ _)))
  have hmem' := Φ'.mem_neckNbhd_of_lim (I.lim_limMap hzN hL) hδ1
    (h2 _ (𝒟.pt_mem_disk hz1 (hzn.trans_le (min_le_left _ _))) fun h => hzN (h ▸ x.2))
  have := (finite_nodalPts X').to_subtype
  have ho := eventually_all.2 fun y => Φ'.isOpen_neckNbhd y δ
  have hd := eventually_all.2 fun y => Φ'.W_disjoint (I.nodal x) y
  have hp := Φ'.neckNbhd_partner (partner (I.nodal x))
  filter_upwards [h1 ρ₀ le_rfl x, Φ.isPreconnected_neckNbhd x hρ₀ hρ₀1.le, hmem, hmem', ho, hd, hp]
    with n k1 k2 k3 k4 k5 k6 k7
  have himg := k2.image (I.φ n).φ (I.φ n).φ.continuous.continuousOn
  set B : Set (nodalPts X') := {y | ¬ Φ'.neckNbhd y δ n ⊆ Φ'.neckNbhd (I.nodal x) δ n} with hB
  have h3 := himg.subset_left_of_subset_union (k5 (I.nodal x))
    (isOpen_biUnion (s := B) fun y _ => k5 y) (by
      rw [Set.disjoint_iUnion₂_right]
      intro y hy
      refine Set.disjoint_left.2 fun t ht ht' => hy ?_
      rcases k6 y t ht.1 ht'.1 with rfl | ⟨rfl, h0⟩
      · exact le_rfl
      · have := k7 (by rwa [Φ'.c_partner]) δ
        rwa [partner_partner] at this) (by
      rintro - ⟨t, ht, rfl⟩
      obtain ⟨y, hy⟩ := k1 t ht
      by_cases hyB : y ∈ B
      · exact Or.inr (mem_iUnion₂.2 ⟨y, hyB, hy⟩)
      · exact Or.inl (not_not.1 hyB hy)) ⟨_, mem_image_of_mem _ k3, k4⟩
  exact fun t ht => h3 (mem_image_of_mem _ ht)

/-- **The limit preserves the nodal pairs.** -/
theorem nodal_partner (x : nodalPts X) : I.nodal (partner x) = partner (I.nodal x) := by
  obtain ⟨ρ, hρ, hρ1, h1⟩ := I.exists_neck_mapsTo one_pos le_rfl
  have hinj : I.nodal (partner x) ≠ I.nodal x := fun h => partner_ne x (Subtype.ext
    (I.extHomeo.injective ((I.extMap_nodal _).trans ((congrArg Subtype.val h).trans
      (I.extMap_nodal x).symm))))
  have := (finite_nodalPts X').to_subtype
  have hd := eventually_all.2 fun y => Φ'.W_disjoint (I.nodal x) y
  have hd' := eventually_all.2 fun y => Φ'.W_disjoint (I.nodal (partner x)) y
  have ht := eventually_all.2 fun y => Φ'.W_target y
  have hL := Φ.lim_W x ((ρ / 2 : ℝ) : ℂ) (by exact_mod_cast (half_pos hρ).ne') (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith) _
    tendsto_const_nhds
  have hmem := Φ.mem_neckNbhd_of_lim (x := x) (ρ := ρ) hL hρ1.le (𝒟.pt_mem_disk (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith))
  obtain ⟨n, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ := ((h1 x).and ((h1 (partner x)).and
    (hd.and (hd'.and (ht.and (hmem.and ((Φ.neckNbhd_partner x).and ((Φ.W_nodes).and
      (Φ'.W_nodes.and ((Φ.W_target x).and (Φ.W_target (partner x)))))))))))).exists
  by_cases h0 : Φ.c x n = 0
  · have m1 : (0 : ℂ) ∈ (Φ.W x n).target := (k10 0).2 ⟨by simp, Or.inl h0⟩
    have h0' : Φ.c (partner x) n = 0 := by rw [Φ.c_partner, h0]
    have m2 : (0 : ℂ) ∈ (Φ.W (partner x) n).target := (k11 0).2 ⟨by simp, Or.inl h0'⟩
    have n1 : (Φ.W x n).symm 0 ∈ Φ.neckNbhd x ρ n := by
      refine ⟨(Φ.W x n).map_target m1, ?_, ?_⟩ <;> rw [(Φ.W x n).right_inv m1] <;> simpa using hρ
    have n2 : (Φ.W (partner x) n).symm 0 ∈ Φ.neckNbhd (partner x) ρ n := by
      refine ⟨(Φ.W (partner x) n).map_target m2, ?_, ?_⟩ <;>
        rw [(Φ.W (partner x) n).right_inv m2] <;> simpa using hρ
    have h2 : s((I.φ n).φ ((Φ.W x n).symm 0), (I.φ n).φ ((Φ.W (partner x) n).symm 0)) ∈
        (Y' n).nodes := by
      rw [← (I.φ n).nodes]
      exact ⟨_, (k8 _).2 ⟨x, h0, rfl⟩, rfl⟩
    obtain ⟨y, hy, he⟩ := (k9 _).1 h2
    have hy' : Φ'.c (partner y) n = 0 := by rw [Φ'.c_partner, hy]
    have t1 := (Φ'.W y n).map_target ((k5 y 0).2 ⟨by simp, Or.inl hy⟩)
    have t2 := (Φ'.W (partner y) n).map_target ((k5 (partner y) 0).2 ⟨by simp, Or.inl hy'⟩)
    have p1 := (k1 n1).1
    have p2 := (k2 n2).1
    rcases Sym2.eq_iff.1 he with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have a1 : y = I.nodal x := by
        rcases k3 y _ p1 (e1 ▸ t1) with h | ⟨h, h'⟩
        · exact h
        · exact absurd (by rw [h, Φ'.c_partner] at hy; exact hy) h'
      have a2 : partner y = I.nodal (partner x) := by
        rcases k4 (partner y) _ p2 (e2 ▸ t2) with h | ⟨h, h'⟩
        · exact h
        · exact absurd (by rw [h, Φ'.c_partner] at hy'; exact hy') h'
      rw [← a2, a1]
    · have a1 : partner y = I.nodal x := by
        rcases k3 (partner y) _ p1 (e1 ▸ t2) with h | ⟨h, h'⟩
        · exact h
        · exact absurd (by rw [h, Φ'.c_partner] at hy'; exact hy') h'
      have a2 : y = I.nodal (partner x) := by
        rcases k4 y _ p2 (e2 ▸ t1) with h | ⟨h, h'⟩
        · exact h
        · exact absurd (by rw [h, Φ'.c_partner] at hy; exact hy) h'
      rw [← a2, ← a1, partner_partner]
  · have q1 := k1 k6
    have q2 := k2 (k7 h0 ρ k6)
    exact ((k3 _ _ q1.1 q2.1).resolve_left hinj).1

theorem image_nodes : Sym2.map I.extHomeo '' X.nodes ⊆ X'.nodes := by
  rintro - ⟨p, hp, rfl⟩
  obtain ⟨x, rfl⟩ := exists_nodeOf ⟨p, hp⟩ |>.imp fun x hx => congrArg Subtype.val hx
  rw [nodeOf_eq, Sym2.map_mk]
  change s(I.extMap x.1, I.extMap (partner x).1) ∈ _
  rw [I.extMap_nodal, I.extMap_nodal, I.nodal_partner]
  exact pair_mem _

/-- **The limit isomorphism** `φ₀ : X → X'`. -/
def limitIso : X.Iso X' := isoOfHol I.extHomeo I.holMapAt_extMap I.symm.holMapAt_extMap
  (fun i => (I.extMap_of_notMem (Φ.lim_notMem (Φ.lim_marked i))).trans (I.limMap_marked i)) (by
    refine I.image_nodes.antisymm fun p hp => ⟨Sym2.map I.symm.extHomeo p,
      I.symm.image_nodes (mem_image_of_mem _ hp), ?_⟩
    rw [Sym2.map_map]
    have : (I.extHomeo ∘ I.symm.extHomeo) = id := funext fun q => I.symm.extMap_symm_extMap q
    rw [this, Sym2.map_id, id])

lemma limitIso_apply (q : X.S) : I.limitIso.φ q = I.extMap q := rfl

/-- **Lemma 3.4 and Propositions 3.3, 3.5 along an ultrafilter**: the isomorphisms `φ_n : Y_n → Y'_n`
converge away from the nodes to an isomorphism `φ₀ : X → X'` with `u' ∘ φ₀ = u`, and for every `δ`
there is `ρ` such that `φ_n` maps the neck of width `ρ` at `x` into the neck of width `δ` at
`φ₀(x)`. -/
theorem exists_limit_iso : ∃ φ₀ : X.Iso X', (∀ q, u' (φ₀.φ q) = u q) ∧
    (∀ t q, Φ.Lim t q → Φ'.Lim (fun n => (I.φ n).φ (t n)) (φ₀.φ q)) ∧
    ∀ δ > 0, δ ≤ 1 → ∃ ρ > 0, ρ < 1 ∧ ∀ x : nodalPts X, ∃ x' : nodalPts X', φ₀.φ x.1 = x'.1 ∧
      ∀ᶠ n in 𝒰, MapsTo (I.φ n).φ (Φ.neckNbhd x ρ n) (Φ'.neckNbhd x' δ n) := by
  refine ⟨I.limitIso, I.u_extMap, fun t q ht => ?_, fun δ hδ hδ1 => ?_⟩
  · rw [limitIso_apply, I.extMap_of_notMem (Φ.lim_notMem ht)]
    exact I.lim_limMap (Φ.lim_notMem ht) ht
  · obtain ⟨ρ, hρ, hρ1, h⟩ := I.exists_neck_mapsTo hδ hδ1
    exact ⟨ρ, hρ, hρ1, fun x => ⟨I.nodal x, I.extMap_nodal x, h x⟩⟩

end IsoData

end GWMemoir.General
