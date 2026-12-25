import SFT.Building.LimitFloors
import SFT.Building.NeckRatio

/-!
# The limits of isomorphisms of buildings: angles

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 3.2 and Lecture 10.1; HWZ, *Applications of Polyfold Theory I*,
Memoirs AMS 248, no. 1179, Appendix 5.2.

The isomorphisms `φ_n` converge to `φ₀`. At a nodal pair `{x, y}` of the limit let `α`, `β` be the derivatives of `φ₀` at `x`, `y` in the coordinates of the discs. If the neck at
`{x, y}` is glued, with parameters `c_n` and `c'_n`, then `c'_n / c_n → α β`; if it is not glued, then the derivatives of `φ_n` at the two points converge to `α` and `β`. The angle at an
interface of the limit is the limit of the directions of the `c_n`, or of the angles of the `B_n`. So `φ₀` preserves the angles.

## Main definitions

* `IsoLim`: isomorphisms which converge, also in the necks.
* **`AngleLim`**: the angles of `B_n` converge to the angles of `B`.

## Main results

* **`IsoLim.tendsto_ratio`**, `IsoLim.tendsto_deriv`; `IsoLim.broken`, `IsoLim.unbroken`: a neck is glued if and only if its image is glued.
* **`IsoSeq.IsLimit.angle`**: the limit of the isomorphisms preserves the angles.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-! ## 1. The derivatives at a nodal pair and the ratio of the parameters -/

section Necks

variable {ι : Type} {𝒰 : Ultrafilter ι} {X X' : NodalSurface 0} {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure X'}
  {Y Y' : ι → NodalSurface 0} {Φ : Degeneration 𝒰 𝒟 Y} {Φ' : Degeneration 𝒰 𝒟' Y'}

/-- The image of a nodal point. -/
def imgNode (φ₀ : X.Iso X') (x : General.nodalPts X) : General.nodalPts X' := ⟨φ₀.φ x.1, (mem_nodalPts_iso φ₀).2 x.2⟩

theorem eq_partner {y z : General.nodalPts X} (h : s(y.1, z.1) ∈ X.nodes) : z = partner y := by
  exact Subtype.ext (Sym2.congr_right.1 (X.disjoint _ h _ (pair_mem y) y.1 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)))

theorem partner_imgNode (φ₀ : X.Iso X') (x : General.nodalPts X) : partner (imgNode φ₀ x) = imgNode φ₀ (partner x) := by
  refine (eq_partner ?_).symm
  rw [← φ₀.nodes]
  exact ⟨_, pair_mem x, rfl⟩

theorem imgNode_injective (φ₀ : X.Iso X') : Injective (imgNode φ₀) := fun _ _ h => Subtype.ext (φ₀.φ.injective (congrArg Subtype.val h))

/-- **The limit in the coordinates of the discs.** -/
def readLim (𝒟 : SmallDiskStructure X) (𝒟' : SmallDiskStructure X') (φ₀ : X.Iso X') (x : General.nodalPts X) (w : ℂ) : ℂ :=
  𝒟'.chart (imgNode φ₀ x) (φ₀.φ (𝒟.pt x w))

/-- **The isomorphisms in the coordinates of the necks.** -/
def readSeq (Φ : Degeneration 𝒰 𝒟 Y) (Φ' : Degeneration 𝒰 𝒟' Y') (φ : ∀ n, (Y n).Iso (Y' n)) (φ₀ : X.Iso X') (x : General.nodalPts X) (n : ι) (w : ℂ) : ℂ :=
  Φ'.W (imgNode φ₀ x) n ((φ n).φ ((Φ.W x n).symm w))

theorem pt_zero (x : General.nodalPts X) : 𝒟.pt x 0 = x.1 := by
  rw [SmallDiskStructure.pt, ← 𝒟.zero x, (𝒟.chart x).left_inv (𝒟.mem x)]

theorem readLim_zero (φ₀ : X.Iso X') (x : General.nodalPts X) : readLim 𝒟 𝒟' φ₀ x 0 = 0 := by
  rw [readLim, pt_zero]; exact 𝒟'.zero (imgNode φ₀ x)

/-- Small discs are mapped into the discs. -/
theorem exists_disc_radius (𝒟 : SmallDiskStructure X) (𝒟' : SmallDiskStructure X') (φ₀ : X.Iso X') (x : General.nodalPts X) :
    ∃ r > 0, r < 1 ∧ ∀ w : ℂ, ‖w‖ ≤ r → φ₀.φ (𝒟.pt x w) ∈ 𝒟'.disk (imgNode φ₀ x) 1 := by
  have h1 : φ₀.φ ⁻¹' 𝒟'.disk (imgNode φ₀ x) 1 ∈ 𝓝 x.1 :=
    φ₀.φ.continuous.continuousAt.preimage_mem_nhds ((𝒟'.isOpen_disk _ _).mem_nhds (𝒟'.self_mem_disk (imgNode φ₀ x) one_pos))
  obtain ⟨ρ, h2, h3, h4⟩ := General.exists_disk_subset 𝒟 h1
  refine ⟨ρ / 2, half_pos h2, by linarith, fun w hw => h4 (𝒟.pt_mem_disk (by linarith) (by linarith))⟩

theorem differentiableAt_readLim (φ₀ : X.Iso X') (x : General.nodalPts X) {w : ℂ} (hw : ‖w‖ ≤ 1) (h : φ₀.φ (𝒟.pt x w) ∈ 𝒟'.disk (imgNode φ₀ x) 1) :
    DifferentiableAt ℂ (readLim 𝒟 𝒟' φ₀ x) w :=
  transition_differentiableAt (𝒟.hol x) (𝒟'.hol (imgNode φ₀ x)) φ₀ (SmallDiskStructure.mem_target hw) h.1

theorem readLim_ne_zero (φ₀ : X.Iso X') (x : General.nodalPts X) {w : ℂ} (hw : ‖w‖ ≤ 1) (h : φ₀.φ (𝒟.pt x w) ∈ 𝒟'.disk (imgNode φ₀ x) 1)
    (h0 : readLim 𝒟 𝒟' φ₀ x w = 0) : w = 0 := by
  have h1 : φ₀.φ (𝒟.pt x w) = φ₀.φ x.1 := by
    have h2 := SmallDiskStructure.pt_chart h.1
    change 𝒟'.pt _ (readLim 𝒟 𝒟' φ₀ x w) = _ at h2
    rw [h0, pt_zero] at h2
    exact h2.symm
  have h3 := φ₀.φ.injective h1
  rw [← SmallDiskStructure.chart_pt (𝒟 := 𝒟) (x := x) hw, h3, 𝒟.zero]

/-- **The derivative at a nodal point is not zero.** -/
theorem deriv_readLim_ne (φ₀ : X.Iso X') (x : General.nodalPts X) : deriv (readLim 𝒟 𝒟' φ₀ x) 0 ≠ 0 := by
  obtain ⟨r, h1, h2, h3⟩ := exists_disc_radius 𝒟 𝒟' φ₀ x
  have e : imgNode φ₀.symm (imgNode φ₀ x) = x := Subtype.ext (φ₀.φ.symm_apply_apply x.1)
  obtain ⟨r', h1', h2', h3'⟩ := exists_disc_radius 𝒟' 𝒟 φ₀.symm (imgNode φ₀ x)
  have d1 := (differentiableAt_readLim (𝒟 := 𝒟) (𝒟' := 𝒟') φ₀ x (w := 0) (by simp) (h3 0 (by simpa using h1.le))).hasDerivAt
  have d2 := (differentiableAt_readLim (𝒟 := 𝒟') (𝒟' := 𝒟) φ₀.symm (imgNode φ₀ x) (w := 0) (by simp) (h3' 0 (by simpa using h1'.le))).hasDerivAt
  have d3 := (readLim_zero (𝒟 := 𝒟) (𝒟' := 𝒟') φ₀ x ▸ d2 : HasDerivAt _ _ (readLim 𝒟 𝒟' φ₀ x 0)).comp 0 d1
  have h4 : readLim 𝒟' 𝒟 φ₀.symm (imgNode φ₀ x) ∘ readLim 𝒟 𝒟' φ₀ x =ᶠ[𝓝 0] id := by
    filter_upwards [closedBall_mem_nhds (0 : ℂ) h1] with w hw
    rw [mem_closedBall_zero_iff] at hw
    simp only [comp_apply, readLim, id]
    have e' : φ₀.symm.φ (φ₀.φ (𝒟.pt x w)) = 𝒟.pt x w := φ₀.φ.symm_apply_apply _
    rw [SmallDiskStructure.pt_chart (h3 w hw).1, e', e, SmallDiskStructure.chart_pt (hw.trans h2.le)]
  have h5 := (d3.congr_of_eventuallyEq h4.symm).unique (hasDerivAt_id 0)
  intro h0
  rw [h0, mul_zero] at h5
  exact zero_ne_one h5

/-- The isomorphisms `φ_n` converge to `φ₀`, also in the necks. -/
structure IsoLim (Φ : Degeneration 𝒰 𝒟 Y) (Φ' : Degeneration 𝒰 𝒟' Y') (φ : ∀ n, (Y n).Iso (Y' n)) (φ₀ : X.Iso X') : Prop where
  near : ∀ t x, Near Φ t x → Near Φ' (fun n => (φ n).φ (t n)) (φ₀.φ x)
  necks : ∀ ε > 0, ε ≤ 1 → ∃ ρ > 0, ρ < 1 ∧ ∀ x : General.nodalPts X, ∃ x' : General.nodalPts X', φ₀.φ x.1 = x'.1 ∧
    ∀ᶠ n in 𝒰, MapsTo (φ n).φ (Φ.neckNbhd x ρ n) (Φ'.neckNbhd x' ε n)

/-- Nodal points in a neck. -/
theorem nodal_esc {t : ∀ n, (Y n).S} {x : General.nodalPts X} (h : Φ.Esc x t) (ht : ∀ᶠ n in 𝒰, t n ∈ General.nodalPts (Y n)) :
    ∀ᶠ n in 𝒰, Φ.c x n = 0 ∧ t n = (Φ.W x n).symm 0 := by
  have := (finite_nodalPts X).to_subtype
  filter_upwards [h.1, ht, Φ.W_nodes, eventually_all.2 fun y => Φ.W_disjoint x y, eventually_all.2 fun y => Φ.W_target y] with n h1 h2 h3 h4 h5
  obtain ⟨p, hp, htp⟩ := h2
  obtain ⟨y, hy, rfl⟩ := (h3 p).1 hp
  have key : ∀ y, Φ.c y n = 0 → t n = (Φ.W y n).symm 0 → Φ.c x n = 0 ∧ t n = (Φ.W x n).symm 0 := fun y hy hty => by
    have h6 : t n ∈ (Φ.W y n).source := hty ▸ (Φ.W y n).map_target ((h5 y 0).2 ⟨by simp, Or.inl hy⟩)
    rcases h4 y _ h1 h6 with rfl | ⟨rfl, h7⟩
    · exact ⟨hy, hty⟩
    · exact absurd (by rw [← Φ.c_partner, hy]) h7
  rcases Sym2.mem_iff.1 htp with h6 | h6
  · exact key y hy h6
  · exact key (partner y) (by rw [Φ.c_partner, hy]) h6

/-- The centre of a broken neck. -/
theorem esc_center {x : General.nodalPts X} (h : ∀ᶠ n in 𝒰, Φ.c x n = 0) : Φ.Esc x (fun n => (Φ.W x n).symm 0) ∧ ∀ᶠ n in 𝒰, (Φ.W x n).symm 0 ∈ General.nodalPts (Y n) := by
  have h1 : ∀ᶠ n in 𝒰, (0 : ℂ) ∈ (Φ.W x n).target := by
    filter_upwards [h, Φ.W_target x] with n a b using (b 0).2 ⟨by simp, Or.inl a⟩
  refine ⟨⟨h1.mono fun n a => (Φ.W x n).map_target a, tendsto_const_nhds.congr' (h1.mono fun n a => ((Φ.W x n).right_inv a).symm),
    tendsto_const_nhds.congr' (h.mono fun n a => ?_)⟩, ?_⟩
  · change _ = Φ.c x n / _
    rw [a, zero_div]
  · filter_upwards [h, Φ.W_nodes] with n a b using ⟨_, (b _).2 ⟨x, a, rfl⟩, Sym2.mem_mk_left _ _⟩

theorem Near.esc' {t : ∀ n, (Y n).S} {x : General.nodalPts X} (h : Near Φ t x.1) : Φ.Esc x t :=
  h.elim (fun h => absurd x.2 (Φ.lim_notMem h)) fun h => h.2

theorem Near.lim' {t : ∀ n, (Y n).S} {x : X.S} (h : Near Φ t x) (hx : x ∉ General.nodalPts X) : Φ.Lim t x :=
  h.elim id fun h => absurd h.1 hx

namespace IsoLim

variable {φ : ∀ n, (Y n).Iso (Y' n)} {φ₀ : X.Iso X'} (h : IsoLim Φ Φ' φ φ₀) (x : General.nodalPts X)
include h

theorem broken (hc : ∀ᶠ n in 𝒰, Φ.c x n = 0) :
    ∀ᶠ n in 𝒰, Φ'.c (imgNode φ₀ x) n = 0 ∧ (φ n).φ ((Φ.W x n).symm 0) = (Φ'.W (imgNode φ₀ x) n).symm 0 := by
  obtain ⟨h1, h2⟩ := esc_center hc
  exact nodal_esc (Near.esc' (x := imgNode φ₀ x) (h.near _ x.1 (Or.inr ⟨x.2, h1⟩))) (h2.mono fun n a => (mem_nodalPts_iso (φ n)).2 a)

theorem unbroken (hc : ∀ᶠ n in 𝒰, Φ.c x n ≠ 0) : ∀ᶠ n in 𝒰, Φ'.c (imgNode φ₀ x) n ≠ 0 := by
  by_contra hcon
  have hc' : ∀ᶠ n in 𝒰, Φ'.c (imgNode φ₀ x) n = 0 := (Ultrafilter.eventually_not.2 hcon).mono fun n a => not_not.1 a
  obtain ⟨h1, h2⟩ := esc_center hc'
  set t : ∀ n, (Y n).S := fun n => (φ n).symm.φ ((Φ'.W (imgNode φ₀ x) n).symm 0) with ht
  have h3 : ∀ᶠ n in 𝒰, t n ∈ General.nodalPts (Y n) := h2.mono fun n a => (mem_nodalPts_iso (φ n).symm).2 a
  obtain ⟨y, hy⟩ : ∃ y, Φ.Esc y t := (Φ.lim_or_esc' t).resolve_left fun ⟨q, hq⟩ => Φ.not_lim_of_nodal h3 q hq
  have h4 : Φ'.Esc (imgNode φ₀ y) fun n => (Φ'.W (imgNode φ₀ x) n).symm 0 :=
    Φ'.esc_congr (Near.esc' (x := imgNode φ₀ y) (h.near _ y.1 (Or.inr ⟨y.2, hy⟩))) (Eventually.of_forall fun n => (φ n).φ.apply_symm_apply _)
  obtain ⟨n, a, b, c, d, e, f⟩ := (h4.1.and (h1.1.and (hc'.and ((Φ'.W_disjoint (imgNode φ₀ x) (imgNode φ₀ y)).and (hc.and (nodal_esc hy h3)))))).exists
  rcases d _ b a with g | g
  · obtain rfl := imgNode_injective φ₀ g
    exact e f.1
  · exact g.2 c

/-- The convergence on circles. -/
theorem tendsto_read {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ ≤ 1) (hd : φ₀.φ (𝒟.pt x z) ∈ 𝒟'.disk (imgNode φ₀ x) 1) {ζ : ι → ℂ} (hζ : Tendsto ζ 𝒰 (𝓝 z)) :
    Tendsto (fun n => readSeq Φ Φ' φ φ₀ x n (ζ n)) 𝒰 (𝓝 (readLim 𝒟 𝒟' φ₀ x z)) := by
  have h1 := Φ.lim_W x z hz hz1 ζ hζ
  have h2 : φ₀.φ (𝒟.pt x z) ∉ General.nodalPts X' := fun h2 => Φ.lim_notMem h1 ((mem_nodalPts_iso φ₀).1 h2)
  have h3 := (h.near _ _ (Or.inl h1)).lim' h2
  exact (Φ'.W_lim (imgNode φ₀ x) (readLim 𝒟 𝒟' φ₀ x z) (fun h0 => hz (readLim_ne_zero φ₀ x hz1 hd h0)) hd.2 _ (by rwa [readLim, SmallDiskStructure.pt_chart hd.1])).2

/-- **A common radius.** -/
theorem exists_common_radius : ∃ r > 0, r < 1 ∧ (∀ x (w : ℂ), ‖w‖ ≤ r → φ₀.φ (𝒟.pt x w) ∈ 𝒟'.disk (imgNode φ₀ x) 1) ∧
    ∀ x, ∀ᶠ n in 𝒰, ∀ w ∈ (Φ.W x n).target, ‖w‖ ≤ r → ‖Φ.c x n / w‖ ≤ r → (φ n).φ ((Φ.W x n).symm w) ∈ (Φ'.W (imgNode φ₀ x) n).source := by
  have := (finite_nodalPts X).to_subtype
  have := Fintype.ofFinite (General.nodalPts X)
  choose R h1 h2 h3 using exists_disc_radius 𝒟 𝒟' φ₀
  obtain ⟨ρ, hρ, hρ1, h4⟩ := h.necks 1 one_pos le_rfl
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r > 0, r < ρ ∧ ∀ x, r ≤ R x := by
    rcases isEmpty_or_nonempty (General.nodalPts X) with h0 | h0
    · exact ⟨ρ / 2, by linarith, by linarith, fun x => h0.elim x⟩
    · obtain ⟨x, hx⟩ := Finite.exists_min R
      exact ⟨min (R x) (ρ / 2), lt_min (h1 x) (by linarith), (min_le_right _ _).trans_lt (by linarith), fun y => (min_le_left _ _).trans (hx y)⟩
  refine ⟨r, hr, by linarith, fun x w hw => h3 x w (hw.trans (hr2 x)), fun x => ?_⟩
  obtain ⟨x', h5, h6⟩ := h4 x
  obtain rfl : imgNode φ₀ x = x' := Subtype.ext h5
  filter_upwards [h6] with n a w hw b c
  refine (a ⟨(Φ.W x n).map_target hw, ?_, ?_⟩).1 <;> rw [(Φ.W x n).right_inv hw]
  · exact b.trans_lt hr1
  · exact c.trans_lt hr1

/-- **The ratio of the parameters** of a neck and of its image. -/
theorem tendsto_ratio (hc : ∀ᶠ n in 𝒰, Φ.c x n ≠ 0) : Tendsto (fun n => Φ'.c (imgNode φ₀ x) n / Φ.c x n) 𝒰
    (𝓝 (deriv (readLim 𝒟 𝒟' φ₀ x) 0 * deriv (readLim 𝒟 𝒟' φ₀ (partner x)) 0)) := by
  obtain ⟨r, hr, hr1, h1, h2⟩ := h.exists_common_radius
  have hc' := h.unbroken x hc
  have hdiff : ∀ x, (∀ᶠ n in 𝒰, Φ.c x n ≠ 0) → ∀ᶠ n in 𝒰, ∀ w, ‖Φ.c x n‖ / r ≤ ‖w‖ → ‖w‖ ≤ r → DifferentiableAt ℂ (readSeq Φ Φ' φ φ₀ x n) w := fun x hc => by
    filter_upwards [hc, h2 x, Φ.W_target x, Φ.W_hol x, Φ'.W_hol (imgNode φ₀ x)] with n a b c d e w h3 h4
    have h5 : 0 < ‖w‖ := (div_pos (norm_pos_iff.2 a) hr).trans_le h3
    have h6 : w ∈ (Φ.W x n).target := by
      refine (c w).2 ⟨h4.trans_lt hr1, Or.inr ?_⟩
      rw [div_le_iff₀ hr] at h3
      nlinarith
    refine transition_differentiableAt d e (φ n) h6 (b w h6 h4 ?_)
    rwa [norm_div, div_le_iff₀ h5, mul_comm, ← div_le_iff₀ hr]
  have hcp : ∀ᶠ n in 𝒰, Φ.c (partner x) n ≠ 0 := hc.mono fun n a => by rwa [Φ.c_partner]
  have hsm : ∀ᶠ n in 𝒰, ‖Φ.c x n‖ < r ^ 2 := by
    have := (Φ.c_lim x).norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  have hne : ∀ z ∈ sphere (0 : ℂ) r, z ≠ 0 ∧ ‖z‖ = r := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨norm_pos_iff.1 (hz ▸ hr), hz⟩
  refine tendsto_neck_ratio (h := fun n => readSeq Φ Φ' φ φ₀ x n) (k := fun n => readSeq Φ Φ' φ φ₀ (partner x) n) hr hc (Φ.c_lim x) (hdiff x hc) ?_ ?_
    (fun z hz ζ hζ => h.tendsto_read x (hne z hz).1 ((hne z hz).2.le.trans hr1.le) (h1 x z (hne z hz).2.le) hζ)
    (fun z hz ζ hζ => h.tendsto_read (partner x) (hne z hz).1 ((hne z hz).2.le.trans hr1.le) (h1 _ z (hne z hz).2.le) hζ)
    (fun z hz => differentiableAt_readLim φ₀ x ((mem_closedBall_zero_iff.1 hz).trans hr1.le) (h1 x z (mem_closedBall_zero_iff.1 hz))) (readLim_zero φ₀ x)
    (fun z hz => differentiableAt_readLim φ₀ (partner x) ((mem_closedBall_zero_iff.1 hz).trans hr1.le) (h1 _ z (mem_closedBall_zero_iff.1 hz))) (readLim_zero φ₀ _)
    (fun z hz => readLim_ne_zero φ₀ (partner x) ((mem_closedBall_zero_iff.1 hz).trans hr1.le) (h1 _ z (mem_closedBall_zero_iff.1 hz))) (deriv_readLim_ne φ₀ _)
  · filter_upwards [hdiff (partner x) hcp, hsm] with n a b w hw
    refine (a w ?_ (hne w hw).2.le).continuousAt.continuousWithinAt
    rw [Φ.c_partner, (hne w hw).2, div_le_iff₀ hr]; nlinarith
  · filter_upwards [hc, hc', hsm, Φ.W_partner (partner x), Φ.W_target x, h2 x, Φ'.partner_coord (imgNode φ₀ x)] with n a b c d e f g w hw
    obtain ⟨h3, h4⟩ := hne w hw
    have h5 : ‖Φ.c x n‖ < ‖w‖ := by rw [h4]; nlinarith
    have h6 := d (by rwa [Φ.c_partner]) w (by rwa [Φ.c_partner]) (h4.trans_lt hr1)
    rw [partner_partner, Φ.c_partner] at h6
    have h7 : ‖Φ.c x n / w‖ ≤ r := by rw [norm_div, h4, div_le_iff₀ hr]; nlinarith
    have h8 : Φ.c x n / w ∈ (Φ.W x n).target := by
      refine (e _).2 ⟨h7.trans_lt hr1, Or.inr ?_⟩
      rw [norm_div, lt_div_iff₀ (h4 ▸ hr), h4]
      nlinarith [norm_pos_iff.2 a]
    have h9 := g b _ (f _ h8 h7 (by rw [div_div_cancel₀ a]; exact h4.le))
    simp only [readSeq]
    rw [h6, ← partner_imgNode, h9.2.1, mul_div_cancel₀ _ h9.2.2]

/-- **The derivatives at a broken pair converge.** -/
theorem tendsto_deriv (hc : ∀ᶠ n in 𝒰, Φ.c x n = 0) : Tendsto (fun n => deriv (readSeq Φ Φ' φ φ₀ x n) 0) 𝒰 (𝓝 (deriv (readLim 𝒟 𝒟' φ₀ x) 0)) := by
  obtain ⟨r, hr, hr1, h1, h2⟩ := h.exists_common_radius
  have hdiff : ∀ᶠ n in 𝒰, ∀ w ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ (readSeq Φ Φ' φ φ₀ x n) w := by
    filter_upwards [hc, h2 x, Φ.W_target x, Φ.W_hol x, Φ'.W_hol (imgNode φ₀ x)] with n a b c d e w hw
    rw [mem_closedBall_zero_iff] at hw
    have h6 : w ∈ (Φ.W x n).target := (c w).2 ⟨hw.trans_lt hr1, Or.inl a⟩
    exact transition_differentiableAt d e (φ n) h6 (b w h6 hw (by rw [a, zero_div, norm_zero]; exact hr.le))
  have h0 : ∀ᶠ n in 𝒰, readSeq Φ Φ' φ φ₀ x n 0 = 0 := by
    filter_upwards [h.broken x hc, Φ'.W_target (imgNode φ₀ x)] with n a b
    rw [readSeq, a.2, (Φ'.W (imgNode φ₀ x) n).right_inv ((b 0).2 ⟨by simp, Or.inl a.1⟩)]
  have hne : ∀ z ∈ sphere (0 : ℂ) r, z ≠ 0 ∧ ‖z‖ = r := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨norm_pos_iff.1 (hz ▸ hr), hz⟩
  refine (tendsto_average_div (h := fun n => readSeq Φ Φ' φ φ₀ x n) hr (hdiff.mono fun n a z hz => (a z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt)
    (fun z hz ζ hζ => h.tendsto_read x (hne z hz).1 ((hne z hz).2.le.trans hr1.le) (h1 x z (hne z hz).2.le) hζ)
    (fun z hz => differentiableAt_readLim φ₀ x ((mem_closedBall_zero_iff.1 hz).trans hr1.le) (h1 x z (mem_closedBall_zero_iff.1 hz))) (readLim_zero φ₀ x)).congr' ?_
  filter_upwards [hdiff, h0] with n a b using circleAverage_div hr a b

end IsoLim

/-! ## 2. The angles in coordinates -/

/-- `dφ(v) dψ(w)`. -/
def dProd {X : NodalSurface 0} (φ ψ : OpenPartialHomeomorph X.S ℂ) (x y : X.S) (w : E2 × E2) : ℂ := X.areaMD φ x w.1 * X.areaMD ψ y w.2

/-- The derivative of an isomorphism. -/
def dIso (g : X.Iso X') (x : X.S) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ x

/-- An isomorphism in two holomorphic coordinates, in first order. -/
theorem areaMD_dIso {φ : OpenPartialHomeomorph X.S ℂ} {ψ : OpenPartialHomeomorph X'.S ℂ} (hφ : P1soHolChart X φ) (hψ : P1soHolChart X' ψ) (g : X.Iso X') {x : X.S}
    (hx : x ∈ φ.source) (hx' : g.φ x ∈ ψ.source) (v : E2) :
    X'.areaMD ψ (g.φ x) (dIso g x v) = deriv (fun w => ψ (g.φ (φ.symm w))) (φ x) * X.areaMD φ x v := by
  have h1 := ((transition_differentiableAt hφ hψ g (φ.map_source hx) (by rwa [φ.left_inv hx])).hasDerivAt.hasFDerivAt).restrictScalars ℝ
  have h3 := h1.hasMFDerivAt.comp x ((hφ.smooth x hx).mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 : (fun w => ψ (g.φ (φ.symm w))) ∘ φ =ᶠ[𝓝 x] ψ ∘ g.φ := by
    filter_upwards [φ.open_source.mem_nhds hx] with y hy
    simp only [comp_apply, φ.left_inv hy]
  have h5 := hasMFDerivAt_unique (h3.congr_of_eventuallyEq h4.symm) (((hψ.smooth _ hx').mdifferentiableAt (by simp)).hasMFDerivAt.comp x (g.mdifferentiableAt x).hasMFDerivAt)
  have h6 := congrArg (fun T : E2 →L[ℝ] ℂ => T v) h5
  refine h6.symm.trans ?_
  exact (smul_eq_mul _ _).trans (mul_comm _ _)

theorem dProd_dIso {φ₁ φ₂ : OpenPartialHomeomorph X.S ℂ} {ψ₁ ψ₂ : OpenPartialHomeomorph X'.S ℂ} (h₁ : P1soHolChart X φ₁) (h₂ : P1soHolChart X φ₂) (k₁ : P1soHolChart X' ψ₁)
    (k₂ : P1soHolChart X' ψ₂) (g : X.Iso X') {x y : X.S} (hx : x ∈ φ₁.source) (hy : y ∈ φ₂.source) (hx' : g.φ x ∈ ψ₁.source) (hy' : g.φ y ∈ ψ₂.source) (w : E2 × E2) :
    dProd ψ₁ ψ₂ (g.φ x) (g.φ y) (Prod.map (dIso g x) (dIso g y) w) =
      deriv (fun w => ψ₁ (g.φ (φ₁.symm w))) (φ₁ x) * deriv (fun w => ψ₂ (g.φ (φ₂.symm w))) (φ₂ y) * dProd φ₁ φ₂ x y w := by
  have e1 := areaMD_dIso h₁ k₁ g hx hx' w.1
  have e2 := areaMD_dIso h₂ k₂ g hy hy' w.2
  refine (congrArg₂ (· * ·) e1 e2).trans ?_
  simp only [dProd]; ring

theorem areaMD_surjective {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) {x : X.S} (hx : x ∈ φ.source) : Surjective (X.areaMD φ x) := by
  have h : Module.finrank ℝ E2 = Module.finrank ℝ ℂ := by rw [Complex.finrank_real_complex]; simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h (f := (X.areaMD φ x : E2 →ₗ[ℝ] ℂ))).1 (areaMD_injective hφ hx)

/-- Every value is attained by `dφ(v) dψ(w)`. -/
theorem dProd_surjective {φ ψ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) (hψ : P1soHolChart X ψ) {x y : X.S} (hx : x ∈ φ.source)
    (hy : y ∈ ψ.source) (z : ℂ) : ∃ w, dProd φ ψ x y w = z := by
  obtain ⟨v, hv⟩ := areaMD_surjective hφ hx z
  obtain ⟨w, hw⟩ := areaMD_surjective hψ hy 1
  exact ⟨(v, w), by rw [dProd, hv, hw, mul_one]⟩

end Necks

/-- The derivative of an isomorphism of disjoint unions on a piece. -/
theorem D_piece {I I' : Type} [Finite I] [Finite I'] {X : I → NodalSurface 0} {X' : I' → NodalSurface 0} (F : (NodedSurface.sigma X).Iso (NodedSurface.sigma X')) {c : I} {c' : I'}
    (g : (X c).Iso (X' c')) (h : ∀ y, F.φ (inc X c y) = inc X' c' (g.φ y)) (y : (X c).S) : F.D (inc X c y) = dIso g y := by
  refine (mfderiv_sigma (M := fun c => (X c).S) (J₀ := 𝓘(ℝ, E2)) (J₁ := 𝓘(ℝ, E2)) F.φ c y).trans ?_
  have h1 : F.φ ∘ Sigma.mk (β := fun c => (X c).S) c = Sigma.mk (β := fun c => (X' c).S) c' ∘ g.φ := funext h
  refine (congrArg (fun f : (X c).S → Σ c, (X' c).S => (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y)) h1).trans ?_
  have h2 := (contMDiff_sigmaMk (M := fun c => (X' c).S) (J₀ := 𝓘(ℝ, E2)) (n := ∞) c' (g.φ y)).mdifferentiableAt (by simp)
  refine (mfderiv_comp y h2 (g.mdifferentiableAt y)).trans ?_
  refine ContinuousLinearMap.ext fun v => ?_
  exact congrArg (fun T : E2 →L[ℝ] E2 => T (dIso g y v)) (mfderiv_sigmaMk (M := fun c => (X' c).S) (J₀ := 𝓘(ℝ, E2)) c' (g.φ y))

section Angles

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {N : ℕ} {H : StableHamiltonian E Q N}
  {ι : Type} {𝒰 : Ultrafilter ι} {I I' : Type} [Finite I] [Finite I'] {X : I → NodalSurface 0} {X' : I' → NodalSurface 0}
  {𝒟 : ∀ c, SmallDiskStructure (X c)} {𝒟' : ∀ c, SmallDiskStructure (X' c)} {Z : ι → I → NodalSurface 0} {Z' : ι → I' → NodalSurface 0}
  {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Φ' : ∀ c, Degeneration 𝒰 (𝒟' c) fun n => Z' n c}
  {B : BuildingData H (NodedSurface.sigma X)} {B' : BuildingData H (NodedSurface.sigma X')}
  {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))} {Bn' : ∀ n, BuildingData H (NodedSurface.sigma (Z' n))}
  {κ : ℕ} {δ : OrbitsStar H → ℝ} {L : BuildingLim Φ B Bn} {L' : BuildingLim Φ' B' Bn'} {J : Type}

/-- `x` and its partner form an interface pair of `B`. -/
def IfaceAt (B : BuildingData H (NodedSurface.sigma X)) (c : I) (x : General.nodalPts (X c)) : Prop := B.IsIface (inc X c x.1) (inc X c (partner x).1)

/-- **The angles of `B_n` converge to the angle of `B`**: `ω_n → ω₀`, where `ω_n` is the direction of the parameter `c_n` of the neck, or the angle at an interface
which is not glued. -/
structure AngleLim (Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c) (B : BuildingData H (NodedSurface.sigma X)) (Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))) where
  dir : ∀ c, General.nodalPts (X c) → ι → ℂ
  dir₀ : ∀ c, General.nodalPts (X c) → ℂ
  norm : ∀ c x n, ‖dir c x n‖ = 1
  tendsto : ∀ c x, IfaceAt B c x → Tendsto (dir c x) 𝒰 (𝓝 (dir₀ c x))
  c_eq : ∀ c x, IfaceAt B c x → ∀ᶠ n in 𝒰, (Φ c).c x n = ‖(Φ c).c x n‖ * dir c x n
  angle : ∀ c x, IfaceAt B c x → ∀ w, w ∈ B.angle (inc X c x.1) (inc X c (partner x).1) ↔
    ∃ r : ℝ, 0 < r ∧ dProd ((𝒟 c).chart x) ((𝒟 c).chart (partner x)) x.1 (partner x).1 w = r * dir₀ c x
  angle_n : ∀ c x, IfaceAt B c x → ∀ᶠ n in 𝒰, (Φ c).c x n = 0 → ∀ w, w ∈ (Bn n).angle (inc (Z n) c (((Φ c).W x n).symm 0)) (inc (Z n) c (((Φ c).W (partner x) n).symm 0)) ↔
    ∃ r : ℝ, 0 < r ∧ dProd ((Φ c).W x n) ((Φ c).W (partner x) n) (((Φ c).W x n).symm 0) (((Φ c).W (partner x) n).symm 0) w = r * dir c x n

theorem AngleLim.norm₀ (A : AngleLim Φ B Bn) {c : I} {x : General.nodalPts (X c)} (hx : IfaceAt B c x) : ‖A.dir₀ c x‖ = 1 :=
  tendsto_nhds_unique (A.tendsto c x hx).norm (tendsto_const_nhds.congr fun n => (A.norm c x n).symm)

/-- Two unit vectors in the same direction. -/
theorem eq_of_dir {q a b : ℂ} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : q * a = r * b) : b = q / ‖q‖ * a := by
  have h1 : ‖q‖ = r := by
    have := congrArg norm h
    rwa [norm_mul, norm_mul, ha, hb, mul_one, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le] at this
  have h2 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [h1, div_mul_eq_mul_div, h, mul_div_cancel_left₀ _ h2]

namespace IsoSeq.IsLimit

variable {S : IsoSeq κ δ L L' J} {j : J} {d : ℕ → ℝ} {φ₀ : (X (S.p j)).Iso (X' (S.p' j))} (h : S.IsLimit d j φ₀)
include h

theorem isoLim : IsoLim (Φ (S.p j)) (Φ' (S.p' j)) (fun n => S.φ n j) φ₀ := ⟨h.near, h.necks⟩

variable [T2Space Q] [CompactSpace Q]

theorem ifaceAt (x : General.nodalPts (X (S.p j))) : IfaceAt B' (S.p' j) (imgNode φ₀ x) ↔ IfaceAt B (S.p j) x := by
  simp only [IfaceAt, BuildingData.IsIface, partner_imgNode]
  have h1 : ∀ x, B'.floor (inc X' (S.p' j) (imgNode φ₀ x).1) = B.floor (inc X (S.p j) x.1) := fun x => h.floor x.1
  rw [h1, h1]
  refine and_congr_left fun _ => iff_of_true ?_ ?_
  · rw [← partner_imgNode]; exact mem_nodes_sigma.2 ⟨_, _, rfl, rfl⟩
  · exact mem_nodes_sigma.2 ⟨_, _, rfl, rfl⟩

/-- **The angles in the limit.** -/
theorem angle_unit (A : AngleLim Φ B Bn) (A' : AngleLim Φ' B' Bn') {x : General.nodalPts (X (S.p j))} (hx : IfaceAt B (S.p j) x) {q : ℂ}
    (hq : q = deriv (readLim (𝒟 (S.p j)) (𝒟' (S.p' j)) φ₀ x) 0 * deriv (readLim (𝒟 (S.p j)) (𝒟' (S.p' j)) φ₀ (partner x)) 0) :
    A'.dir₀ (S.p' j) (imgNode φ₀ x) = q / ‖q‖ * A.dir₀ (S.p j) x := by
  have hq0 : q ≠ 0 := hq ▸ mul_ne_zero (deriv_readLim_ne φ₀ x) (deriv_readLim_ne φ₀ _)
  have hx' := (h.ifaceAt x).2 hx
  have key : ∀ qn : ι → ℂ, Tendsto qn 𝒰 (𝓝 q) → (∀ᶠ n in 𝒰, A'.dir (S.p' j) (imgNode φ₀ x) n = qn n / ‖qn n‖ * A.dir (S.p j) x n) →
      A'.dir₀ (S.p' j) (imgNode φ₀ x) = q / ‖q‖ * A.dir₀ (S.p j) x := fun qn h1 h2 => by
    refine tendsto_nhds_unique (A'.tendsto _ _ hx') (((h1.div ((Complex.continuous_ofReal.tendsto _).comp h1.norm) ?_).mul (A.tendsto _ _ hx)).congr' (h2.mono fun n a => a.symm))
    exact_mod_cast (norm_pos_iff.2 hq0).ne'
  by_cases hc : ∀ᶠ n in 𝒰, (Φ (S.p j)).c x n ≠ 0
  · -- the neck is glued
    refine key _ (hq ▸ h.isoLim.tendsto_ratio x hc) ?_
    filter_upwards [hc, h.isoLim.unbroken x hc, A.c_eq _ x hx, A'.c_eq _ _ hx'] with n a b k1 k2
    refine eq_of_dir (r := ‖(Φ' (S.p' j)).c (imgNode φ₀ x) n‖ / ‖(Φ (S.p j)).c x n‖) (div_pos (norm_pos_iff.2 b) (norm_pos_iff.2 a)) (A.norm _ _ n) (A'.norm _ _ n) ?_
    have k3 : ((‖(Φ (S.p j)).c x n‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 a).ne'
    have k4 : A.dir (S.p j) x n = (Φ (S.p j)).c x n / ‖(Φ (S.p j)).c x n‖ := by rw [eq_div_iff k3, mul_comm]; exact k1.symm
    rw [k4, Complex.ofReal_div, div_mul_div_cancel₀ a, div_mul_eq_mul_div, ← k2]
  · -- the interface is not glued
    have hc : ∀ᶠ n in 𝒰, (Φ (S.p j)).c x n = 0 := (Ultrafilter.eventually_not.2 hc).mono fun n a => not_not.1 a
    have hcp : ∀ᶠ n in 𝒰, (Φ (S.p j)).c (partner x) n = 0 := hc.mono fun n a => by rwa [(Φ (S.p j)).c_partner]
    have h1 := (h.isoLim.tendsto_deriv x hc).mul (h.isoLim.tendsto_deriv (partner x) hcp)
    rw [← hq] at h1
    refine key _ h1 ?_
    filter_upwards [hc, h1.eventually_ne hq0, h.isoLim.broken x hc, h.isoLim.broken (partner x) hcp, A.angle_n _ x hx, A'.angle_n _ _ hx', (Φ (S.p j)).W_hol x, (Φ (S.p j)).W_hol (partner x),
      (Φ' (S.p' j)).W_hol (imgNode φ₀ x), (Φ' (S.p' j)).W_hol (imgNode φ₀ (partner x)), (Φ (S.p j)).W_target x, (Φ (S.p j)).W_target (partner x), (Φ' (S.p' j)).W_target (imgNode φ₀ x),
      (Φ' (S.p' j)).W_target (imgNode φ₀ (partner x))] with n a b c c' e e' f1 f2 f3 f4 g1 g2 g3 g4
    have m1 := (g1 0).2 ⟨by simp, Or.inl a⟩
    have m2 := (g2 0).2 ⟨by simp, Or.inl (((Φ (S.p j)).c_partner x n).trans a)⟩
    have m3 := (g3 0).2 ⟨by simp, Or.inl c.1⟩
    have m4 := (g4 0).2 ⟨by simp, Or.inl c'.1⟩
    obtain ⟨w, hw⟩ := dProd_surjective f1 f2 (((Φ (S.p j)).W x n).map_target m1) (((Φ (S.p j)).W (partner x) n).map_target m2) (A.dir (S.p j) x n)
    have hwA := (e a w).2 ⟨1, one_pos, by rw [hw]; simp⟩
    have hwB : Prod.map (dIso (S.φ n j) (((Φ (S.p j)).W x n).symm 0)) (dIso (S.φ n j) (((Φ (S.p j)).W (partner x) n).symm 0)) w ∈
        (Bn' n).angle (inc (Z' n) (S.p' j) (((Φ' (S.p' j)).W (imgNode φ₀ x) n).symm 0)) (inc (Z' n) (S.p' j) (((Φ' (S.p' j)).W (partner (imgNode φ₀ x)) n).symm 0)) := by
      rw [← (S.rel n).angle] at hwA
      have h2 : Prod.map ((S.f n).D _) ((S.f n).D _) w ∈ (Bn' n).angle ((S.f n).φ (inc (Z n) (S.p j) _)) ((S.f n).φ (inc (Z n) (S.p j) _)) := hwA
      rw [S.f_inc, S.f_inc, D_piece (S.f n) (S.φ n j) (S.f_inc n j), D_piece (S.f n) (S.φ n j) (S.f_inc n j), c.2, c'.2] at h2
      rwa [partner_imgNode]
    obtain ⟨r, hr, h3⟩ := (e' c.1 _).1 hwB
    have h4 := dProd_dIso f1 f2 f3 f4 (S.φ n j) (((Φ (S.p j)).W x n).map_target m1) (((Φ (S.p j)).W (partner x) n).map_target m2)
      (c.2 ▸ ((Φ' (S.p' j)).W (imgNode φ₀ x) n).map_target m3) (c'.2 ▸ ((Φ' (S.p' j)).W (imgNode φ₀ (partner x)) n).map_target m4) w
    rw [c.2, c'.2, hw, ((Φ (S.p j)).W x n).right_inv m1, ((Φ (S.p j)).W (partner x) n).right_inv m2] at h4
    rw [partner_imgNode, h4] at h3
    exact eq_of_dir hr (A.norm _ _ n) (A'.norm _ _ n) h3

/-- **The limit preserves the angles.** -/
theorem angle (A : AngleLim Φ B Bn) (A' : AngleLim Φ' B' Bn') {x : General.nodalPts (X (S.p j))} (hx : IfaceAt B (S.p j) x) (w : E2 × E2) :
    Prod.map (dIso φ₀ x.1) (dIso φ₀ (partner x).1) w ∈ B'.angle (inc X' (S.p' j) (φ₀.φ x.1)) (inc X' (S.p' j) (φ₀.φ (partner x).1)) ↔
      w ∈ B.angle (inc X (S.p j) x.1) (inc X (S.p j) (partner x).1) := by
  have h1 := A'.angle _ _ ((h.ifaceAt x).2 hx) (Prod.map (dIso φ₀ x.1) (dIso φ₀ (partner x).1) w)
  rw [partner_imgNode] at h1
  refine h1.trans ((A.angle _ x hx w).trans ?_).symm
  have h2 := dProd_dIso ((𝒟 (S.p j)).hol x) ((𝒟 (S.p j)).hol (partner x)) ((𝒟' (S.p' j)).hol (imgNode φ₀ x)) ((𝒟' (S.p' j)).hol (imgNode φ₀ (partner x))) φ₀ ((𝒟 (S.p j)).mem x)
    ((𝒟 (S.p j)).mem (partner x)) ((𝒟' (S.p' j)).mem (imgNode φ₀ x)) ((𝒟' (S.p' j)).mem (imgNode φ₀ (partner x))) w
  rw [(𝒟 (S.p j)).zero, (𝒟 (S.p j)).zero] at h2
  set q := deriv (readLim (𝒟 (S.p j)) (𝒟' (S.p' j)) φ₀ x) 0 * deriv (readLim (𝒟 (S.p j)) (𝒟' (S.p' j)) φ₀ (partner x)) 0 with hq
  have hq0 : q ≠ 0 := mul_ne_zero (deriv_readLim_ne φ₀ x) (deriv_readLim_ne φ₀ _)
  have hn : ((‖q‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hq0).ne'
  rw [h.angle_unit A A' hx hq]
  have h3 : ∀ r : ℝ, dProd ((𝒟' (S.p' j)).chart (imgNode φ₀ x)) ((𝒟' (S.p' j)).chart (imgNode φ₀ (partner x))) (imgNode φ₀ x).1 (imgNode φ₀ (partner x)).1
      (Prod.map (dIso φ₀ x.1) (dIso φ₀ (partner x).1) w) = r * (q / ‖q‖ * A.dir₀ (S.p j) x) ↔
      dProd ((𝒟 (S.p j)).chart x) ((𝒟 (S.p j)).chart (partner x)) x.1 (partner x).1 w = (r / ‖q‖ : ℝ) * A.dir₀ (S.p j) x := fun r => by
    refine Iff.trans (Eq.congr_left (h2 : _ = q * _)) ?_
    rw [show (r : ℂ) * (q / ‖q‖ * A.dir₀ (S.p j) x) = q * ((r / ‖q‖ : ℝ) * A.dir₀ (S.p j) x) by push_cast; ring]
    exact mul_right_inj' hq0
  constructor
  · rintro ⟨r, hr, h4⟩
    refine ⟨r * ‖q‖, mul_pos hr (norm_pos_iff.2 hq0), (h3 _).2 ?_⟩
    rwa [mul_div_cancel_right₀ _ (norm_pos_iff.2 hq0).ne']
  · rintro ⟨r, hr, h4⟩
    exact ⟨_, div_pos hr (norm_pos_iff.2 hq0), (h3 _).1 h4⟩

end IsoSeq.IsLimit

end Angles

end SFT
