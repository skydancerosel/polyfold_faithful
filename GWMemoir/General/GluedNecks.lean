import GWMemoir.General.GluedSurface

/-!
# The core and the necks of the glued surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, pp. 13–14 and 18–19
(the cylinders `Z_a^{x,y}`, the sub-cylinders `Z_a(-h)`, Definition 2.9, Remark 2.10,
Definition 2.11), for the glued surface `S_a = 𝒟.Glued c` of an arbitrary noded Riemann surface.

* **Lifts** (Remark 2.10): `𝒟.lifts c ζ ⊆ S` is the set of the points of `S°` over `ζ ∈ S_a`; it has
  one or two elements (`lifts_eq`).
* **Necks**: `𝒟.neck c x ρ`, the set of the `ζ ∈ S_a` all of whose lifts lie in
  `{|z_x| ≤ ρ} ∪ {|z_y| ≤ ρ}`, `y = partner x`.  This is `Z_a^{x,y}(-h)` for `ρ = e^{-2πh}`, `h ≥ 0`
  (`ρ = 1` for `Z_a^{x,y}`), both for a glued pair,
  **`neck_eq_image`**: `Z_a^{x,y}(-h) = {[s, t] | h ≤ s ≤ R - h}`, and for an unglued one,
  `neck_eq_of_unglued`: `D_x(-h) ∪ D_y(-h)`.
* **Neck coordinates**: `𝒟.neckMap c x z`, `|c_x| ≤ |z| ≤ 1`, the point of `S_a` with coordinate
  `z` at `x`.  `neckMap_partner`: `z` at `x` and `c / z` at `y` are the same point;
  `neckMap_injOn`; `contMDiffAt_neckMap`, `neckMap_holo`: it is smooth and holomorphic, also at the
  boundary circles.
* **Cylinder coordinates**: `𝒟.neckPos c x (s, t)` (positive) and `𝒟.neckNeg c y (s', t')`
  (negative); **`neckPos_eq_neckNeg`**: `[s, t] = [s', t']'` for `s = s' + R`, `t = t' + ϑ`.
* For gluing parameters `a`: `neck_glue`, `neck_glue_zero`, and **`proj_pos_eq_proj_neg`**, the
  identification of the annuli as it is written in the memoir.
* **The core** (Definition 2.9): `𝒟.core c`, the image of `S \ ⋃ {|z_x| < 1}`;
  `core_eq`: it is `S_a \ int Z_a`; `coreHomeo`: the canonical identification of the cores.
* **Finite distance to the core** (Definition 2.11): `FiniteDistToCore`.  A sequence `ζ_l ∈ S_{a_l}`
  is at finite distance to the core if for some `h > 0` it stays outside of the sub-necks
  `Z_{a_l}(-h)`; this is the sense in which the notion is used in the proof of Theorem 3.22 and in
  Appendix 5.2 (points with increasing distance to the core lie in cylinders).
  `finiteDistToCore_iff`: equivalently the points have lifts in `S \ ⋃ {|z_x| ≤ e^{-2πh}}`, a set
  which does not depend on `l` and on which the projections are injective for small parameters
  (`injOn_thick`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

namespace SmallDiskStructure

variable (𝒟 : SmallDiskStructure X) (c : PlumbingPar X)

/-! ## 1. Lifts -/

/-- **The lifts** of a point of `S_a` to `S` (Remark 2.10). -/
def lifts (ζ : 𝒟.Glued c) : Set X.S := {p | p ∈ 𝒟.dom c ∧ 𝒟.proj c p = ζ}

variable {𝒟 c}
variable {x y : nodalPts X} {p q : X.S} {z w : ℂ} {ρ : ℝ} {ζ : 𝒟.Glued c}

lemma lifts_nonempty (ζ : 𝒟.Glued c) : (𝒟.lifts c ζ).Nonempty :=
  let ⟨p, hp, h⟩ := GluingRel.exists_rep (G := 𝒟.plumb c) ζ
  ⟨p, hp, h⟩

lemma mem_lifts_proj (hp : p ∈ 𝒟.dom c) : p ∈ 𝒟.lifts c (𝒟.proj c p) := ⟨hp, rfl⟩

lemma lifts_proj (hp : p ∈ 𝒟.dom c) :
    𝒟.lifts c (𝒟.proj c p) = {q | q = p ∨ ∃ x, 𝒟.RelAt c x p q} := by
  ext q
  constructor
  · rintro ⟨h1, h2⟩
    exact ((proj_eq_iff hp h1).1 h2.symm).imp Eq.symm id
  · rintro (rfl | ⟨x, h⟩)
    · exact ⟨hp, rfl⟩
    · exact ⟨h.symm.mem_dom, h.proj_eq.symm⟩

/-- A point `p` of an annulus `|c_x| < |z_x| < 1` of a glued pair and the point `c / z` at the
partner are the two lifts of their image. -/
lemma lifts_of_relAt (h : 𝒟.RelAt c x p q) : 𝒟.lifts c (𝒟.proj c p) = {p, q} := by
  rw [lifts_proj h.mem_dom]
  ext r
  constructor
  · rintro (rfl | h')
    · exact Or.inl rfl
    · exact Or.inr ((𝒟.plumb c).unique ((𝒟.plumb c).symm h') ⟨x, h⟩)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨x, h⟩

/-- **Remark 2.10**: a point of `S_a` has a unique lift, or exactly two lifts, one in each disc of a
glued nodal pair, whose coordinates satisfy `z_x(p) z_y(q) = c`. -/
theorem lifts_eq (ζ : 𝒟.Glued c) :
    (∃ p, 𝒟.lifts c ζ = {p}) ∨ ∃ x p q, 𝒟.RelAt c x p q ∧ 𝒟.lifts c ζ = {p, q} := by
  obtain ⟨p, hp, rfl⟩ := lifts_nonempty ζ
  by_cases h : ∃ x q, 𝒟.RelAt c x p q
  · obtain ⟨x, q, h⟩ := h
    exact Or.inr ⟨x, p, q, h, lifts_of_relAt h⟩
  · refine Or.inl ⟨p, ?_⟩
    rw [lifts_proj hp]
    ext q
    exact ⟨fun h' => h'.elim id fun ⟨x, h'⟩ => (h ⟨x, q, h'⟩).elim, Or.inl⟩

/-- A point has at most one lift in the disc `D_x`. -/
lemma lift_unique_in_disk (hp : p ∈ 𝒟.lifts c ζ) (hq : q ∈ 𝒟.lifts c ζ) (hpx : p ∈ 𝒟.cdisk x 1)
    (hqx : q ∈ 𝒟.cdisk x 1) : p = q := by
  rcases (proj_eq_iff hp.1 hq.1).1 (hp.2.trans hq.2.symm) with h | ⟨y, h⟩
  · exact h
  · have h1 := eq_of_mem hpx (disk_subset_cdisk _ _ h.2.1)
    have h2 := eq_of_mem hqx (disk_subset_cdisk _ _ h.2.2.1)
    exact absurd (h2.symm.trans h1) (partner_ne y)

/-! ## 2. The necks -/

variable (𝒟 c) in
/-- **The neck** at the nodal pair of `x`: the points of `S_a` all of whose lifts lie in
`{|z_x| ≤ ρ} ∪ {|z_y| ≤ ρ}`.  It is `Z_a^{x,y}(-h)` for `ρ = e^{-2πh}`. -/
def neck (x : nodalPts X) (ρ : ℝ) : Set (𝒟.Glued c) :=
  {ζ | ∀ p ∈ 𝒟.lifts c ζ, p ∈ 𝒟.cdisk x ρ ∪ 𝒟.cdisk (partner x) ρ}

lemma neck_partner (x : nodalPts X) (ρ : ℝ) : 𝒟.neck c (partner x) ρ = 𝒟.neck c x ρ := by
  ext ζ; simp only [neck, partner_partner, mem_ofPred_eq, union_comm]

lemma neck_mono (x : nodalPts X) {ρ ρ' : ℝ} (h : ρ ≤ ρ') : 𝒟.neck c x ρ ⊆ 𝒟.neck c x ρ' :=
  fun _ hζ p hp => (hζ p hp).imp (fun h' => cdisk_mono h h') fun h' => cdisk_mono h h'

/-- **For an unglued pair** the neck is `D_x(-h) ∪ D_y(-h)`. -/
theorem neck_eq_of_unglued (h0 : c.at' x = 0) (hρ : ρ ≤ 1) :
    𝒟.neck c x ρ = 𝒟.proj c '' (𝒟.cdisk x ρ ∪ 𝒟.cdisk (partner x) ρ) := by
  have h0' : c.at' (partner x) = 0 := by rwa [c.at_partner]
  have hd : ∀ y, c.at' y = 0 → ∀ p ∈ 𝒟.cdisk y ρ, p ∈ 𝒟.dom c ∧ ∀ x q, ¬ 𝒟.RelAt c x p q := by
    intro y hy p hp
    refine ⟨(mem_dom_iff (cdisk_mono hρ hp)).2 fun h => absurd hy h, fun x q h => ?_⟩
    obtain rfl := eq_of_mem (cdisk_mono hρ hp) (disk_subset_cdisk _ _ h.2.1)
    exact h.1 hy
  ext ζ
  constructor
  · intro h
    obtain ⟨p, hp⟩ := lifts_nonempty ζ
    exact ⟨p, h p hp, hp.2⟩
  · rintro ⟨p, hp, rfl⟩ q hq
    have hpd : p ∈ 𝒟.dom c ∧ ∀ x q, ¬ 𝒟.RelAt c x p q := hp.elim (hd x h0 p) (hd _ h0' p)
    rw [lifts_proj hpd.1] at hq
    rcases hq with rfl | ⟨y, h⟩
    · exact hp
    · exact absurd h (hpd.2 y q)

/-! ## 3. Neck coordinates -/

variable (𝒟 c) in
open Classical in
/-- **The point of the neck with coordinate `z` at `x`**, `|c_x| ≤ |z| ≤ 1`: the image of
`h̄_x(z)`, and on the circle `|z| = |c_x|` the image of the point `h̄_y(c / z)` of `∂D_y`. -/
def neckMap (x : nodalPts X) (z : ℂ) : 𝒟.Glued c :=
  if ‖c.at' x‖ < ‖z‖ then 𝒟.proj c (𝒟.pt x z) else 𝒟.proj c (𝒟.pt (partner x) (c.at' x / z))

lemma neckMap_of_lt (h : ‖c.at' x‖ < ‖z‖) : 𝒟.neckMap c x z = 𝒟.proj c (𝒟.pt x z) := if_pos h

lemma pt_mem_dom (h : ‖c.at' x‖ < ‖z‖) (hz : ‖z‖ ≤ 1) : 𝒟.pt x z ∈ 𝒟.dom c :=
  (mem_dom_iff (pt_mem_cdisk hz hz)).2 fun _ => by rwa [chart_pt hz]

/-- Points `z`, `w` with `z w = c_x` in the open discs are identified. -/
lemma relAt_pt (h0 : c.at' x ≠ 0) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (hzw : z * w = c.at' x) :
    𝒟.RelAt c x (𝒟.pt x z) (𝒟.pt (partner x) w) :=
  ⟨h0, pt_mem_disk hz.le hz, pt_mem_disk hw.le hw, by rw [chart_pt hz.le, chart_pt hw.le, hzw]⟩

/-- The neck coordinate through the partner. -/
lemma neckMap_eq_of_lt_one (h0 : c.at' x ≠ 0) (h : ‖c.at' x‖ ≤ ‖z‖) (hz : ‖z‖ < 1) :
    𝒟.neckMap c x z = 𝒟.proj c (𝒟.pt (partner x) (c.at' x / z)) := by
  have hz0 : 0 < ‖z‖ := (norm_pos_iff.2 h0).trans_le h
  rcases h.lt_or_eq with h1 | h1
  · rw [neckMap_of_lt h1]
    refine (relAt_pt h0 hz ?_ ?_).proj_eq
    · rw [norm_div, div_lt_one hz0]; exact h1
    · rw [mul_div_cancel₀ _ (norm_pos_iff.1 hz0)]
  · rw [neckMap, if_neg h1.not_lt]

/-- **The two coordinates of a neck**: the point with coordinate `z` at `x` has the coordinate
`c / z` at the partner of `x`. -/
theorem neckMap_partner (h0 : c.at' x ≠ 0) (h : ‖c.at' x‖ ≤ ‖z‖) (hz : ‖z‖ ≤ 1) :
    𝒟.neckMap c (partner x) (c.at' x / z) = 𝒟.neckMap c x z := by
  have hz0 : 0 < ‖z‖ := (norm_pos_iff.2 h0).trans_le h
  have h0' := norm_pos_iff.2 h0
  rcases hz.lt_or_eq with h1 | h1
  · rw [neckMap_eq_of_lt_one h0 h h1, neckMap_of_lt]
    rw [c.at_partner, norm_div, lt_div_iff₀ hz0]
    nlinarith
  · have h2 : ‖c.at' x / z‖ = ‖c.at' x‖ := by rw [norm_div, h1, div_one]
    have h3 : c.at' x / (c.at' x / z) = z := div_div_cancel₀ h0
    have h4 : ¬ ‖c.at' (partner x)‖ < ‖c.at' x / z‖ := by
      rw [c.at_partner, h2]; exact lt_irrefl _
    have h5 : ‖c.at' x‖ < ‖z‖ := by rw [h1]; exact c.norm_lt x
    rw [neckMap_of_lt h5, neckMap, if_neg h4, partner_partner, c.at_partner, h3]

/-- The lifts of a point of a neck. -/
lemma lifts_neckMap (h0 : c.at' x ≠ 0) (h : ‖c.at' x‖ ≤ ‖z‖) (hz : ‖z‖ ≤ 1) {p : X.S} :
    p ∈ 𝒟.lifts c (𝒟.neckMap c x z) ↔ (‖c.at' x‖ < ‖z‖ ∧ p = 𝒟.pt x z) ∨
      (‖z‖ < 1 ∧ p = 𝒟.pt (partner x) (c.at' x / z)) := by
  have hz0 : 0 < ‖z‖ := (norm_pos_iff.2 h0).trans_le h
  have h0' := norm_pos_iff.2 h0
  have hzw : z * (c.at' x / z) = c.at' x := mul_div_cancel₀ _ (norm_pos_iff.1 hz0)
  -- a point of a boundary circle has a single lift
  have hbd : ∀ (y : nodalPts X) (w : ℂ), ‖w‖ = 1 →
      𝒟.lifts c (𝒟.proj c (𝒟.pt y w)) = {𝒟.pt y w} := by
    intro y w hw
    rw [lifts_proj (pt_mem_dom (by rw [hw]; exact c.norm_lt y) hw.le)]
    ext q
    constructor
    · rintro (h | ⟨y', h⟩)
      · exact h
      · have h1 := h.2.1
        obtain rfl := eq_of_mem (pt_mem_cdisk (𝒟 := 𝒟) (x := y) hw.le hw.le)
          (disk_subset_cdisk _ _ h1)
        have := h1.2
        rw [chart_pt hw.le, hw] at this
        exact absurd this (lt_irrefl _)
    · exact Or.inl
  rcases h.lt_or_eq with h1 | h1
  · rw [neckMap_of_lt h1]
    rcases hz.lt_or_eq with h2 | h2
    · have hw : ‖c.at' x / z‖ < 1 := by rw [norm_div, div_lt_one hz0]; exact h1
      rw [lifts_of_relAt (relAt_pt h0 h2 hw hzw)]
      simp [h1, h2]
    · rw [hbd x z h2]
      simp [h2, c.norm_lt x]
  · have h2 : ‖z‖ < 1 := h1 ▸ c.norm_lt x
    rw [neckMap_eq_of_lt_one h0 h h2, hbd (partner x) _ (by rw [norm_div, h1, div_self hz0.ne'])]
    simp [h1, h2]

/-- **The neck coordinate is injective** on `|c_x| ≤ |z| ≤ 1`. -/
theorem neckMap_injOn (h0 : c.at' x ≠ 0) :
    InjOn (𝒟.neckMap c x) {z | ‖c.at' x‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
  rintro z ⟨hz1, hz2⟩ w ⟨hw1, hw2⟩ h
  have h0' := norm_pos_iff.2 h0
  have hz0 := h0'.trans_le hz1
  have hw0 := h0'.trans_le hw1
  have hle : ∀ {v : ℂ}, ‖c.at' x‖ ≤ ‖v‖ → ‖c.at' x / v‖ ≤ 1 := fun hv => by
    rw [norm_div]; exact div_le_one_of_le₀ hv (norm_nonneg _)
  -- the coordinate of the lift
  have key : ∀ {z w : ℂ}, ‖c.at' x‖ ≤ ‖z‖ → ‖z‖ ≤ 1 → ‖c.at' x‖ ≤ ‖w‖ → ‖w‖ ≤ 1 →
      𝒟.neckMap c x z = 𝒟.neckMap c x w → ‖c.at' x‖ < ‖z‖ → ‖c.at' x‖ < ‖w‖ → z = w := by
    intro z w hz1 hz2 hw1 hw2 h hz hw
    have a := (lifts_neckMap (𝒟 := 𝒟) h0 hz1 hz2).2 (Or.inl ⟨hz, rfl⟩)
    have b := (lifts_neckMap (𝒟 := 𝒟) h0 hw1 hw2).2 (Or.inl ⟨hw, rfl⟩)
    rw [← h] at b
    have := lift_unique_in_disk a b (pt_mem_cdisk hz2 hz2) (pt_mem_cdisk hw2 hw2)
    rw [← chart_pt (𝒟 := 𝒟) (x := x) hz2, this, chart_pt hw2]
  have key' : ∀ {z w : ℂ}, ‖c.at' x‖ ≤ ‖z‖ → ‖z‖ < 1 → ‖c.at' x‖ ≤ ‖w‖ → ‖w‖ < 1 →
      𝒟.neckMap c x z = 𝒟.neckMap c x w → z = w := by
    intro z w hz1 hz2 hw1 hw2 h
    have a := (lifts_neckMap (𝒟 := 𝒟) h0 hz1 hz2.le).2 (Or.inr ⟨hz2, rfl⟩)
    have b := (lifts_neckMap (𝒟 := 𝒟) h0 hw1 hw2.le).2 (Or.inr ⟨hw2, rfl⟩)
    rw [← h] at b
    have := lift_unique_in_disk a b (pt_mem_cdisk (hle hz1) (hle hz1))
      (pt_mem_cdisk (hle hw1) (hle hw1))
    have h2 : c.at' x / z = c.at' x / w := by
      rw [← chart_pt (𝒟 := 𝒟) (x := partner x) (hle hz1), this, chart_pt (hle hw1)]
    rw [← div_div_cancel₀ (a := c.at' x) (b := z) h0, h2, div_div_cancel₀ h0]
  rcases hz1.lt_or_eq with a | a
  · rcases hw1.lt_or_eq with b | b
    · exact key hz1 hz2 hw1 hw2 h a b
    · -- `|w| = |c|`, so the only lift of the point is on `∂D_y`
      have hw3 : ‖w‖ < 1 := b ▸ c.norm_lt x
      have e := (lifts_neckMap (𝒟 := 𝒟) h0 hz1 hz2).2 (Or.inl ⟨a, rfl⟩)
      rw [h, lifts_neckMap h0 hw1 hw2] at e
      rcases e with e | e
      · exact absurd e.1 (by rw [b]; exact lt_irrefl _)
      · exact absurd (eq_of_mem (pt_mem_cdisk (𝒟 := 𝒟) (x := x) hz2 hz2)
          (e.2 ▸ pt_mem_cdisk (hle hw1) (hle hw1))) (partner_ne x).symm
  · have hz3 : ‖z‖ < 1 := a ▸ c.norm_lt x
    rcases hw2.lt_or_eq with b | b
    · exact key' hz1 hz3 hw1 b h
    · have hw3 : ‖c.at' x‖ < ‖w‖ := by rw [b]; exact c.norm_lt x
      have e := (lifts_neckMap (𝒟 := 𝒟) h0 hw1 hw2).2 (Or.inl ⟨hw3, rfl⟩)
      rw [← h, lifts_neckMap h0 hz1 hz2] at e
      rcases e with e | e
      · exact absurd e.1 (by rw [a]; exact lt_irrefl _)
      · exact absurd (eq_of_mem (pt_mem_cdisk (𝒟 := 𝒟) (x := x) hw2 hw2)
          (e.2 ▸ pt_mem_cdisk (hle hz1) (hle hz1))) (partner_ne x).symm

/-- **The neck of a glued pair is an annulus**: `Z_a^{x,y}(-h)` is the set of the points with
`|c_x| / ρ ≤ |z| ≤ ρ`, `ρ = e^{-2πh}`. -/
theorem neck_eq_image_annulus (h0 : c.at' x ≠ 0) (h0ρ : 0 < ρ) (hρ : ρ ≤ 1) :
    𝒟.neck c x ρ = 𝒟.neckMap c x '' {z | ‖c.at' x‖ / ρ ≤ ‖z‖ ∧ ‖z‖ ≤ ρ} := by
  have h0' := norm_pos_iff.2 h0
  have hle : ∀ {v : ℂ}, ‖c.at' x‖ ≤ ‖v‖ → ‖c.at' x / v‖ ≤ 1 := fun hv => by
    rw [norm_div]; exact div_le_one_of_le₀ hv (norm_nonneg _)
  have hcρ : ‖c.at' x‖ ≤ ‖c.at' x‖ / ρ := by
    rw [le_div_iff₀ h0ρ]; nlinarith
  ext ζ
  constructor
  · intro h
    -- a lift in `D_x` or in `D_y` gives the coordinate
    obtain ⟨z, hz1, hz2, rfl⟩ : ∃ z, ‖c.at' x‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 ∧ 𝒟.neckMap c x z = ζ := by
      obtain ⟨p, hp⟩ := lifts_nonempty ζ
      rcases h p hp with h1 | h1
      · have h2 := (mem_dom_iff (cdisk_mono hρ h1)).1 hp.1 h0
        exact ⟨𝒟.chart x p, h2.le, h1.2.trans hρ, by rw [neckMap_of_lt h2, pt_chart h1.1, hp.2]⟩
      · have h2 := (mem_dom_iff (cdisk_mono hρ h1)).1 hp.1 (by rwa [c.at_partner])
        rw [c.at_partner] at h2
        have h3 : 0 < ‖𝒟.chart (partner x) p‖ := h0'.trans h2
        have h4 := h1.2.trans hρ
        refine ⟨c.at' x / 𝒟.chart (partner x) p, ?_, hle h2.le, ?_⟩
        · rw [norm_div, le_div_iff₀ h3]; nlinarith
        · have := neckMap_partner (𝒟 := 𝒟) (c := c) (x := partner x)
            (z := 𝒟.chart (partner x) p) (by rwa [c.at_partner]) (by rw [c.at_partner]; exact h2.le)
            h4
          rw [partner_partner, c.at_partner] at this
          rw [this, neckMap_of_lt (by rwa [c.at_partner]), pt_chart h1.1, hp.2]
    have hz0 := h0'.trans_le hz1
    refine ⟨z, ⟨?_, ?_⟩, rfl⟩
    · rcases hz2.lt_or_eq with h2 | h2
      · have h3 := h _ ((lifts_neckMap h0 hz1 hz2).2 (Or.inr ⟨h2, rfl⟩))
        have h4 : ‖c.at' x / z‖ ≤ ρ := by
          rcases h3 with h3 | h3
          · exact absurd (eq_of_mem (cdisk_mono hρ h3) (pt_mem_cdisk (hle hz1) (hle hz1)))
              (partner_ne x).symm
          · have := h3.2; rwa [chart_pt (hle hz1)] at this
        rw [norm_div, div_le_iff₀ hz0] at h4
        rw [div_le_iff₀ h0ρ]; linarith
      · have h3 := h _ ((lifts_neckMap h0 hz1 hz2).2 (Or.inl ⟨h2 ▸ c.norm_lt x, rfl⟩))
        have h4 : ‖z‖ ≤ ρ := by
          rcases h3 with h3 | h3
          · have := h3.2; rwa [chart_pt hz2] at this
          · exact absurd (eq_of_mem (cdisk_mono hρ h3) (pt_mem_cdisk hz2 hz2)) (partner_ne x)
        rw [div_le_iff₀ h0ρ]
        have := c.norm_lt x
        have h5 : ρ = 1 := le_antisymm hρ (h2 ▸ h4)
        rw [h2, h5]; linarith
    · rcases hz1.lt_or_eq with h2 | h2
      · rcases h _ ((lifts_neckMap h0 hz1 hz2).2 (Or.inl ⟨h2, rfl⟩)) with h3 | h3
        · have := h3.2; rwa [chart_pt hz2] at this
        · exact absurd (eq_of_mem (cdisk_mono hρ h3) (pt_mem_cdisk hz2 hz2)) (partner_ne x)
      · have h1 : ‖z‖ < 1 := h2 ▸ c.norm_lt x
        rcases h _ ((lifts_neckMap h0 hz1 hz2).2 (Or.inr ⟨h1, rfl⟩)) with h3 | h3
        · exact absurd (eq_of_mem (cdisk_mono hρ h3) (pt_mem_cdisk (hle hz1) (hle hz1)))
              (partner_ne x).symm
        · have := h3.2
          rw [chart_pt (hle hz1), norm_div, h2, div_self hz0.ne'] at this
          exact h1.le.trans this
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩ p hp
    have hz3 := hcρ.trans hz1
    have hz0 := h0'.trans_le hz3
    rcases (lifts_neckMap h0 hz3 (hz2.trans hρ)).1 hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inl (pt_mem_cdisk (hz2.trans hρ) hz2)
    · refine Or.inr (pt_mem_cdisk (hle hz3) ?_)
      rw [norm_div, div_le_iff₀ hz0]
      rw [div_le_iff₀ h0ρ] at hz1; linarith

/-! ## 4. Smoothness and holomorphicity of the neck coordinates -/

lemma neckMap_eventuallyEq_left (h : ‖c.at' x‖ < ‖z‖) :
    𝒟.neckMap c x =ᶠ[𝓝 z] 𝒟.proj c ∘ 𝒟.pt x := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with w hw
    using neckMap_of_lt hw

lemma neckMap_eventuallyEq_right (h0 : c.at' x ≠ 0) (hz : ‖z‖ < 1) :
    𝒟.neckMap c x =ᶠ[𝓝 z] 𝒟.proj c ∘ 𝒟.pt (partner x) ∘ fun w => c.at' x / w := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
  by_cases h1 : ‖c.at' x‖ ≤ ‖w‖
  · exact neckMap_eq_of_lt_one h0 h1 hw
  · exact if_neg fun h2 => h1 h2.le

/-- **The neck coordinate is smooth**, including the boundary circles. -/
theorem contMDiffAt_neckMap (h0 : c.at' x ≠ 0) (h : ‖c.at' x‖ ≤ ‖z‖) (hz : ‖z‖ ≤ 1) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (𝒟.neckMap c x) z := by
  have hz0 := (norm_pos_iff.2 h0).trans_le h
  rcases h.lt_or_eq with h1 | h1
  · refine ContMDiffAt.congr_of_eventuallyEq ?_ (neckMap_eventuallyEq_left h1)
    exact (GluingRel.contMDiffAt_proj (G := 𝒟.plumb c) (pt_mem_dom h1 hz)).comp z
      (contMDiffAt_pt hz)
  · have h2 : ‖z‖ < 1 := h1 ▸ c.norm_lt x
    have h3 : ‖c.at' x / z‖ = 1 := by rw [norm_div, h1, div_self hz0.ne']
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (neckMap_eventuallyEq_right h0 h2)
    have h4 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : ℂ => c.at' x / w) z := by
      have h5 : ContDiffAt ℝ ∞ (fun w : ℂ => c.at' x / w) z := by
        simp only [div_eq_mul_inv]
        exact contDiffAt_const.mul (contDiffAt_id.inv (norm_pos_iff.1 hz0))
      exact h5.contMDiffAt
    refine (GluingRel.contMDiffAt_proj (G := 𝒟.plumb c) (pt_mem_dom ?_ h3.le)).comp z
      ((contMDiffAt_pt h3.le).comp z h4)
    rw [c.at_partner, h3]; exact c.norm_lt x

variable (𝒟 c) in
/-- The differential of the neck coordinate. -/
def dneckMap (x : nodalPts X) (z : ℂ) : ℂ →L[ℝ] E2 :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (𝒟.neckMap c x) z

/-- **The neck coordinate is holomorphic** from `i` to `k_a`. -/
theorem neckMap_holo {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k)
    (h0 : c.at' x ≠ 0) (h : ‖c.at' x‖ ≤ ‖z‖) (hz : ‖z‖ ≤ 1) (v : ℂ) :
    𝒟.dneckMap c x z (Complex.I * v) =
      (gluedJ hk).J (𝒟.neckMap c x z) (𝒟.dneckMap c x z v) := by
  have hz0 := (norm_pos_iff.2 h0).trans_le h
  -- the map `proj ∘ h̄_y` is holomorphic
  have key : ∀ (y : nodalPts X) (w : ℂ), ‖c.at' y‖ < ‖w‖ → ‖w‖ ≤ 1 → ∀ v : ℂ,
      (𝒟.plumb c).dproj (𝒟.pt y w) (𝒟.dpt y w (Complex.I * v)) =
        (gluedJ hk).J (𝒟.proj c (𝒟.pt y w))
          ((𝒟.plumb c).dproj (𝒟.pt y w) (𝒟.dpt y w v)) := fun y w h1 h2 v => by
    rw [pt_holo h2, ← hk y _ (pt_mem_cdisk h2 h2)]
    exact (GluingRel.descend_proj (invariant_plumb hk) (pt_mem_dom h1 h2) _).symm
  have hcomp : ∀ (y : nodalPts X) (w : ℂ), ‖c.at' y‖ < ‖w‖ → ‖w‖ ≤ 1 →
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (𝒟.proj c ∘ 𝒟.pt y) w
        (((𝒟.plumb c).dproj (𝒟.pt y w)).comp (𝒟.dpt y w)) := fun y w h1 h2 =>
    (GluingRel.mdifferentiableAt_proj (G := 𝒟.plumb c) (pt_mem_dom h1 h2)).hasMFDerivAt.comp w
      ((contMDiffAt_pt h2).mdifferentiableAt (by simp)).hasMFDerivAt
  rcases h.lt_or_eq with h1 | h1
  · have hd : 𝒟.dneckMap c x z = ((𝒟.plumb c).dproj (𝒟.pt x z)).comp (𝒟.dpt x z) :=
      ((neckMap_eventuallyEq_left h1).mfderiv_eq).trans (hcomp x z h1 hz).mfderiv
    rw [hd, neckMap_of_lt h1]
    exact key x z h1 hz v
  · have h2 : ‖z‖ < 1 := h1 ▸ c.norm_lt x
    have h3 : ‖c.at' x / z‖ = 1 := by rw [norm_div, h1, div_self hz0.ne']
    have h3' : ‖c.at' (partner x)‖ < ‖c.at' x / z‖ := by rw [c.at_partner, h3]; exact c.norm_lt x
    have hz' := norm_pos_iff.1 hz0
    let L : ℂ →L[ℝ] ℂ :=
      (ContinuousLinearMap.toSpanSingleton ℂ (c.at' x * (-(z ^ 2)⁻¹))).restrictScalars ℝ
    have hL : ∀ v, L v = v * (c.at' x * (-(z ^ 2)⁻¹)) := fun v => rfl
    have d1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => c.at' x / w) z L := by
      have : HasDerivAt (fun w : ℂ => c.at' x / w) (c.at' x * (-(z ^ 2)⁻¹)) z := by
        simp only [div_eq_mul_inv]; exact (hasDerivAt_inv hz').const_mul _
      exact (this.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
    have d2 := (hcomp (partner x) _ h3' h3.le).comp z d1
    have hd : ∀ v, 𝒟.dneckMap c x z v = (𝒟.plumb c).dproj (𝒟.pt (partner x) (c.at' x / z))
        (𝒟.dpt (partner x) (c.at' x / z) (L v)) := fun v =>
      congrArg (fun T : ℂ →L[ℝ] E2 => T v)
        (((neckMap_eventuallyEq_right h0 h2).mfderiv_eq).trans d2.mfderiv)
    rw [hd, hd, neckMap_eq_of_lt_one h0 h h2, ← key (partner x) _ h3' h3.le, hL, hL, mul_assoc]

/-! ## 5. Cylinder coordinates -/

variable (𝒟 c) in
/-- **The positive coordinates** `[s, t]` of the neck, `0 ≤ s ≤ R`, from the nodal point `x`. -/
def neckPos (x : nodalPts X) (p : ℝ × ℝ) : 𝒟.Glued c := 𝒟.neckMap c x (expPolar p)

variable (𝒟 c) in
/-- **The negative coordinates** `[s', t']'` of the neck, `-R ≤ s' ≤ 0`, from the nodal point
`y`. -/
def neckNeg (y : nodalPts X) (p : ℝ × ℝ) : 𝒟.Glued c := 𝒟.neckMap c y (expPolar (-p))

variable {R ϑ : ℝ}

lemma norm_expPolar_le_iff {s s' t t' : ℝ} :
    ‖expPolar (s, t)‖ ≤ ‖expPolar (s', t')‖ ↔ s' ≤ s := by
  rw [norm_expPolar', norm_expPolar', Real.exp_le_exp]
  constructor <;> intro h <;> nlinarith [Real.pi_pos]

lemma norm_expPolar_lt_iff {s s' t t' : ℝ} :
    ‖expPolar (s, t)‖ < ‖expPolar (s', t')‖ ↔ s' < s := by
  rw [← not_le, norm_expPolar_le_iff, not_le]

lemma norm_expPolar_le_one_iff {s t : ℝ} : ‖expPolar (s, t)‖ ≤ 1 ↔ 0 ≤ s := by
  have := norm_expPolar_le_iff (s := s) (t := t) (s' := 0) (t' := 0)
  rwa [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, expPolar_zero, norm_one] at this

/-- `[s, t]` is the image of the point `h_x(s, t)` of `D_x` for `s < R`. -/
lemma neckPos_of_lt (hc : c.at' x = expPolar (R, ϑ)) {s t : ℝ} (h : s < R) :
    𝒟.neckPos c x (s, t) = 𝒟.proj c (𝒟.pos x (s, t)) :=
  neckMap_of_lt (by rw [hc]; exact norm_expPolar_lt_iff.2 h)

/-- `[s', t']'` is the image of the point `h_y(s', t')` of `D_y` for `-R < s'`. -/
lemma neckNeg_of_lt (hc : c.at' y = expPolar (R, ϑ)) {s t : ℝ} (h : -R < s) :
    𝒟.neckNeg c y (s, t) = 𝒟.proj c (𝒟.neg y (s, t)) :=
  neckMap_of_lt (by rw [hc]; exact norm_expPolar_lt_iff.2 (by linarith))

/-- **The two cylinder coordinates**: `[s, t] = [s', t']'` for `s = s' + R` and `t = t' + ϑ`. -/
theorem neckPos_eq_neckNeg (hc : c.at' x = expPolar (R, ϑ)) {s' t' : ℝ} (h1 : -R ≤ s')
    (h2 : s' ≤ 0) : 𝒟.neckPos c x (s' + R, t' + ϑ) = 𝒟.neckNeg c (partner x) (s', t') := by
  have h0 : c.at' x ≠ 0 := by rw [hc]; exact expPolar_ne_zero' _
  have h3 : c.at' x / expPolar (s' + R, t' + ϑ) = expPolar (-(s', t')) := by
    rw [hc, div_eq_iff (expPolar_ne_zero' _), ← expPolar_add]
    congr 1; ext <;> simp
  rw [neckPos, ← neckMap_partner h0 (by rw [hc]; exact norm_expPolar_le_iff.2 (by linarith))
    (norm_expPolar_le_one_iff.2 (by linarith)), h3]
  rfl

/-- **The sub-necks** `Z_a^{x,y}(-h) = {[s, t] | h ≤ s ≤ R - h}` (p. 18), `h ≥ 0`. -/
theorem neck_eq_image (hc : c.at' x = expPolar (R, ϑ)) {h : ℝ} (hh : 0 ≤ h) :
    𝒟.neck c x (Real.exp (-2 * Real.pi * h)) =
      𝒟.neckPos c x '' (Icc h (R - h) ×ˢ univ) := by
  have hpi := Real.pi_pos
  have h0 : c.at' x ≠ 0 := by rw [hc]; exact expPolar_ne_zero' _
  have key : ∀ p : ℝ × ℝ, (‖c.at' x‖ / Real.exp (-2 * Real.pi * h) ≤ ‖expPolar p‖ ∧
      ‖expPolar p‖ ≤ Real.exp (-2 * Real.pi * h)) ↔ p.1 ∈ Icc h (R - h) := fun p => by
    rw [hc, norm_expPolar', norm_expPolar', ← Real.exp_sub, Real.exp_le_exp, Real.exp_le_exp]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> nlinarith
    · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  rw [neck_eq_image_annulus h0 (Real.exp_pos _) (Real.exp_le_one_iff.2 (by nlinarith))]
  ext ζ
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz0 : z ≠ 0 := norm_pos_iff.1
      ((div_pos (norm_pos_iff.2 h0) (Real.exp_pos _)).trans_le hz.1)
    obtain ⟨p, rfl⟩ := exists_expPolar hz0
    exact ⟨p, ⟨(key p).1 hz, trivial⟩, rfl⟩
  · rintro ⟨p, ⟨hp, -⟩, rfl⟩
    exact ⟨expPolar p, (key p).2 hp, rfl⟩

/-- The positive coordinates are injective modulo `1` in `t`. -/
theorem neckPos_eq_iff (hc : c.at' x = expPolar (R, ϑ)) {p q : ℝ × ℝ} (hp : p.1 ∈ Icc 0 R)
    (hq : q.1 ∈ Icc 0 R) :
    𝒟.neckPos c x p = 𝒟.neckPos c x q ↔ p.1 = q.1 ∧ ∃ n : ℤ, p.2 = q.2 + n := by
  have h0 : c.at' x ≠ 0 := by rw [hc]; exact expPolar_ne_zero' _
  have hm : ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 R → expPolar p ∈ {z : ℂ | ‖c.at' x‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
    fun p hp => ⟨by rw [hc]; exact norm_expPolar_le_iff.2 hp.2, norm_expPolar_le_one_iff.2 hp.1⟩
  rw [← expPolar_eq_iff]
  exact ⟨fun h => neckMap_injOn h0 (hm p hp) (hm q hq) h, fun h => by rw [neckPos, h]; rfl⟩

/-! ## 6. The core -/

variable (𝒟) in
/-- The core of `S`: the complement of the open discs. -/
def coreS : Set X.S := {p | ∀ x, p ∉ 𝒟.disk x 1}

variable (𝒟 c) in
/-- **The core** of `S_a` (Definition 2.9). -/
def core : Set (𝒟.Glued c) := 𝒟.proj c '' 𝒟.coreS

lemma coreS_subset_dom : 𝒟.coreS ⊆ 𝒟.dom c := fun _ hp => mem_dom_of_not_mem hp

lemma isClosed_coreS : IsClosed 𝒟.coreS := by
  have : 𝒟.coreS = ⋂ x, (𝒟.disk x 1)ᶜ := by ext p; simp [coreS]
  rw [this]; exact isClosed_iInter fun x => (isOpen_disk x 1).isClosed_compl

/-- A point of the core has a unique lift. -/
lemma lifts_core (hp : p ∈ 𝒟.coreS) : 𝒟.lifts c (𝒟.proj c p) = {p} := by
  rw [lifts_proj (coreS_subset_dom hp)]
  ext q
  exact ⟨fun h => h.elim id fun ⟨x, h⟩ => absurd h.2.1 (hp x), Or.inl⟩

lemma injOn_core : InjOn (𝒟.proj c) 𝒟.coreS := fun p hp q hq h => by
  have h1 := lifts_core (c := c) hp
  rw [h, lifts_core hq] at h1
  exact (singleton_injective h1).symm

variable (𝒟 c) in
/-- **The cores of `S` and `S_a` are canonically identified** (p. 18). -/
def coreHomeo : 𝒟.coreS ≃ₜ 𝒟.core c :=
  haveI : CompactSpace 𝒟.coreS := isCompact_iff_compactSpace.1 isClosed_coreS.isCompact
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn _ _ injOn_core)
    ((continuousOn_iff_continuous_domRestrict.1
      ((GluingRel.continuousOn_proj (G := 𝒟.plumb c)).mono coreS_subset_dom)).subtype_mk _)

@[simp] lemma coreHomeo_apply (p : 𝒟.coreS) : (𝒟.coreHomeo c p : 𝒟.Glued c) = 𝒟.proj c p := rfl

lemma marked_mem_core (i : Fin m) : 𝒟.proj c (X.marked i) ∈ 𝒟.core c :=
  ⟨_, fun x h => marked_not_mem x i (disk_subset_cdisk _ _ h), rfl⟩

/-- The interior of `Z_a` contains the image of the open discs. -/
lemma proj_mem_interior_neck (hp : p ∈ 𝒟.dom c) (hx : p ∈ 𝒟.disk x 1) :
    𝒟.proj c p ∈ interior (𝒟.neck c x 1) := by
  rw [mem_interior_iff_mem_nhds]
  refine (GluingRel.eventually_nhds_proj (G := 𝒟.plumb c) hp).2 ?_
  filter_upwards [(isOpen_disk x 1).mem_nhds hx, isOpen_dom.mem_nhds hp] with p' h1 h2 q hq
  rw [lifts_proj h2] at hq
  rcases hq with rfl | ⟨y, h⟩
  · exact Or.inl (disk_subset_cdisk _ _ h1)
  · obtain rfl := eq_of_mem (disk_subset_cdisk _ _ h1) (disk_subset_cdisk _ _ h.2.1)
    exact Or.inr (disk_subset_cdisk _ _ h.2.2.1)

/-- **Definition 2.9**: the core is `S_a \ int Z_a`, `Z_a` the union of the necks. -/
theorem core_eq : 𝒟.core c = (interior (⋃ x, 𝒟.neck c x 1))ᶜ := by
  ext ζ
  constructor
  · rintro ⟨p, hp, rfl⟩ h
    rw [mem_interior_iff_mem_nhds] at h
    have h1 := (GluingRel.eventually_nhds_proj (G := 𝒟.plumb c) (coreS_subset_dom hp)).1 h
    have h2 : ∀ᶠ q in 𝓝 p, ∃ x, q ∈ 𝒟.cdisk x 1 := by
      filter_upwards [h1, isOpen_dom.mem_nhds (coreS_subset_dom hp)] with q hq hqd
      obtain ⟨x, hx⟩ := mem_iUnion.1 hq
      exact (hx q (mem_lifts_proj hqd)).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    obtain ⟨x, hx⟩ := h2.self_of_nhds
    have hz : ‖𝒟.chart x p‖ = 1 := le_antisymm hx.2 (not_lt.1 fun h => hp x ⟨hx.1, h⟩)
    -- near `p` the points lie in `D_x`
    have h3 : ∀ᶠ q in 𝓝 p, q ∈ 𝒟.cdisk x 1 := by
      have h4 : ∀ᶠ q in 𝓝 p, ∀ y, y ≠ x → q ∉ 𝒟.cdisk y 1 :=
        eventually_all.2 fun y => by
          by_cases hy : y = x
          · exact Eventually.of_forall fun q h => absurd hy h
          · filter_upwards [(isClosed_cdisk y le_rfl).isOpen_compl.mem_nhds
              fun h => hy (eq_of_mem h hx)] with q hq _ using hq
      filter_upwards [h2, h4] with q ⟨y, hy⟩ hq
      by_cases hyx : y = x
      · exact hyx ▸ hy
      · exact absurd hy (hq y hyx)
    -- but `h̄_x(t z)`, `t > 1`, does not
    set z := 𝒟.chart x p with hzdef
    have hpz : (𝒟.chart x).symm z = p := pt_chart hx.1
    have hzt : z ∈ (𝒟.chart x).target := mem_target hz.le
    have hc : ContinuousAt (fun t : ℝ => (t : ℂ) * z) 1 := by fun_prop
    have h1z : ((1 : ℝ) : ℂ) * z = z := by simp
    have h5 : ∀ᶠ t : ℝ in 𝓝 1, (t : ℂ) * z ∈ (𝒟.chart x).target :=
      hc.preimage_mem_nhds (by rw [h1z]; exact (𝒟.chart x).open_target.mem_nhds hzt)
    have h6 : ∀ᶠ t : ℝ in 𝓝 1, (𝒟.chart x).symm ((t : ℂ) * z) ∈ 𝒟.cdisk x 1 := by
      have hcs : ContinuousAt (𝒟.chart x).symm (((1 : ℝ) : ℂ) * z) := by
        rw [h1z]; exact (𝒟.chart x).continuousAt_symm hzt
      refine (ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) * z) hcs hc).preimage_mem_nhds ?_
      rw [comp_apply, h1z, hpz]; exact h3
    have h56 : ∀ᶠ t : ℝ in 𝓝[>] 1, ((t : ℂ) * z ∈ (𝒟.chart x).target ∧
        (𝒟.chart x).symm ((t : ℂ) * z) ∈ 𝒟.cdisk x 1) ∧ 1 < t :=
      ((h5.and h6).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := h56.exists
    have h7 := ht2.2
    rw [(𝒟.chart x).right_inv ht1, norm_mul, hz, mul_one, Complex.norm_real] at h7
    exact absurd h7 (not_le.2 (lt_of_lt_of_le ht3 (le_abs_self t)))
  · intro h
    obtain ⟨p, hp, rfl⟩ := lifts_nonempty ζ
    refine ⟨p, fun x hx => h ?_, rfl⟩
    exact interior_mono (subset_iUnion _ x) (proj_mem_interior_neck hp hx)

/-! ## 7. Finite distance to the core -/

/-- A point lies outside of all necks `Z_a(-h)`, `ρ = e^{-2πh}`, exactly when it has a lift outside
of all discs `{|z_x| ≤ ρ}`. -/
theorem not_mem_neck_iff (ζ : 𝒟.Glued c) (hρ : ρ ≤ 1) :
    (∀ x, ζ ∉ 𝒟.neck c x ρ) ↔ ∃ p ∈ 𝒟.lifts c ζ, ∀ x, p ∉ 𝒟.cdisk x ρ := by
  constructor
  · intro h
    rcases lifts_eq ζ with ⟨p, hp⟩ | ⟨x, p, q, hr, hpq⟩
    · refine ⟨p, by rw [hp]; rfl, fun x hx => h x fun q hq => ?_⟩
      rw [hp] at hq; exact Or.inl (hq ▸ hx)
    · have h1 := h x
      simp only [neck, mem_ofPred_eq, not_forall] at h1
      obtain ⟨r, hr1, hr2⟩ := h1
      refine ⟨r, hr1, fun y hy => hr2 ?_⟩
      rw [hpq] at hr1
      rcases hr1 with rfl | rfl
      · rw [eq_of_mem (disk_subset_cdisk _ _ hr.2.1) (cdisk_mono hρ hy)]; exact Or.inl hy
      · rw [eq_of_mem (disk_subset_cdisk _ _ hr.2.2.1) (cdisk_mono hρ hy)]; exact Or.inr hy
  · rintro ⟨p, hp, h⟩ x hx
    exact (hx p hp).elim (h x) (h _)

variable (𝒟) in
/-- **Finite distance to the core** (Definition 2.11) for points `ζ_l ∈ S_{a_l}`: there is `h > 0`
such that `ζ_l ∉ Z_{a_l}(-h)` for all large `l`. -/
def FiniteDistToCore (c : ℕ → PlumbingPar X) (ζ : ∀ l, 𝒟.Glued (c l)) : Prop :=
  ∃ h > 0, ∀ᶠ l in atTop, ∀ x, ζ l ∉ 𝒟.neck (c l) x (Real.exp (-2 * Real.pi * h))

/-- A sequence is at finite distance to the core exactly when its points have lifts in a fixed set
`S \ ⋃ {|z_x| ≤ e^{-2πh}}`. -/
theorem finiteDistToCore_iff {c : ℕ → PlumbingPar X} {ζ : ∀ l, 𝒟.Glued (c l)} :
    𝒟.FiniteDistToCore c ζ ↔ ∃ h > 0, ∀ᶠ l in atTop, ∃ p ∈ 𝒟.lifts (c l) (ζ l),
      ∀ x, p ∉ 𝒟.cdisk x (Real.exp (-2 * Real.pi * h)) := by
  refine exists_congr fun h => and_congr_right fun hh => eventually_congr
    (Eventually.of_forall fun l => not_mem_neck_iff _ (Real.exp_le_one_iff.2 ?_))
  nlinarith [Real.pi_pos]

/-- For `|c_x| ≤ ρ²` the projection is defined and injective on `S \ ⋃ {|z_x| ≤ ρ}`, a set which
does not depend on `c`: the parts at a given finite distance to the core are canonically
identified. -/
theorem injOn_thick (hρ : ρ ≤ 1) (h0 : 0 ≤ ρ) (hc : ∀ x, ‖c.at' x‖ ≤ ρ ^ 2) :
    {p | ∀ x, p ∉ 𝒟.cdisk x ρ} ⊆ 𝒟.dom c ∧ InjOn (𝒟.proj c) {p | ∀ x, p ∉ 𝒟.cdisk x ρ} := by
  have h1 : {p | ∀ x, p ∉ 𝒟.cdisk x ρ} ⊆ 𝒟.dom c := fun p hp x _ hx =>
    hp x (cdisk_mono ((hc x).trans (by nlinarith)) hx)
  refine ⟨h1, fun p hp q hq h => ?_⟩
  refine ((proj_eq_iff (h1 hp) (h1 hq)).1 h).resolve_right ?_
  rintro ⟨x, hr⟩
  have h2 : ρ < ‖𝒟.chart x p‖ := not_le.1 fun h => hp x ⟨hr.2.1.1, h⟩
  have h3 : ρ < ‖𝒟.chart (partner x) q‖ := not_le.1 fun h => hq _ ⟨hr.2.2.1.1, h⟩
  have h4 := hc x
  rw [← hr.2.2.2, norm_mul] at h4
  nlinarith

/-! ## 8. Gluing parameters -/

section Gluing

open Neck

variable {a : GluingPar X}

/-- **The neck** `Z_a^{x,y}(-h) = {[s, t] | h ≤ s ≤ R - h}` of a gluing parameter `a_{x,y} ≠ 0`,
`R = φ(|a_{x,y}|)`. -/
theorem neck_glue (h0 : a.at' x ≠ 0) {h : ℝ} (hh : 0 ≤ h) :
    𝒟.neck a.toPlumbing x (Real.exp (-2 * Real.pi * h)) =
      𝒟.neckPos a.toPlumbing x '' (Icc h (glLength (a.at' x) - h) ×ˢ univ) :=
  neck_eq_image (a.toPlumbing_at_eq h0) hh

/-- **The identification of the memoir** (pp. 13–14): the points `h_x(s, t)` and `h_y(s', t')`, with
`s = s' + φ(|a|)`, `t = t' + ϑ`, `0 < s < φ(|a|)`, have the same image in `S_a`. -/
theorem proj_pos_eq_proj_neg (h0 : a.at' x ≠ 0) {s' t' : ℝ} (h1 : -glLength (a.at' x) < s')
    (h2 : s' < 0) :
    𝒟.proj a.toPlumbing (𝒟.pos x (s' + glLength (a.at' x), t' + glTwist (a.at' x))) =
      𝒟.proj a.toPlumbing (𝒟.neg (partner x) (s', t')) := by
  have hc := a.toPlumbing_at_eq h0
  rw [← neckPos_of_lt hc (by linarith), ← neckNeg_of_lt (y := partner x)
    (by rw [PlumbingPar.at_partner]; exact hc) h1, neckPos_eq_neckNeg hc h1.le h2.le]

/-- The neck of an unglued pair is `D_x(-h) ∪ D_y(-h)`. -/
theorem neck_glue_zero (h0 : a.at' x = 0) {h : ℝ} (hh : 0 ≤ h) :
    𝒟.neck a.toPlumbing x (Real.exp (-2 * Real.pi * h)) = 𝒟.proj a.toPlumbing ''
      (𝒟.cdisk x (Real.exp (-2 * Real.pi * h)) ∪
        𝒟.cdisk (partner x) (Real.exp (-2 * Real.pi * h))) :=
  neck_eq_of_unglued (a.toPlumbing_at_eq_zero.2 h0)
    (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))

end Gluing

end SmallDiskStructure

end GWMemoir.General
