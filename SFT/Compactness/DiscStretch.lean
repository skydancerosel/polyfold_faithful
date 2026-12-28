import SFT.Compactness.RadialStretch
import GWMemoir.General.GluedCharts

/-!
# The diffeomorphism from the punctured surface onto the glued surface without the middle circles

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 4.4 and 4.5.  `S` is a noded surface with discs `|z_x| ≤ 1` at the nodal points, and `S_c` is the glued surface with `z_x z_y = c_x`.

* `discMap 𝒟 α τ ζ`: the map `S → S` which is `stretch (α x) (τ x) ζ` on the disc at `x`, and the identity off the discs.
* `contMDiffAt_discMap`, `injective_mfderiv_discMap`, `discMap_injOn`, `exists_discMap_eq`: off the nodal points it is smooth, immersive and injective, and its image is given by `|z_x| > α x`.
* `injOn_half`: for `α x = √|c_x|` the projection to `S_c` is injective on this image.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General GWMemoir.General.SmallDiskStructure

noncomputable section

namespace SFT.Compactness

variable {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {α τ : nodalPts X → ℝ} {ζ : ℝ} {x y : nodalPts X} {p q : X.S} {z w : ℂ}

/-! ## 1. The map on the surface -/

open Classical in
/-- **The map** which is `z ↦ z g_x(|z|)` on the disc at `x`, and the identity off the discs. -/
def discMap (𝒟 : SmallDiskStructure X) (α τ : nodalPts X → ℝ) (ζ : ℝ) (p : X.S) : X.S :=
  if h : ∃ x, p ∈ 𝒟.cdisk x 1 then 𝒟.pt h.choose (stretch (α h.choose) (τ h.choose) ζ (𝒟.chart h.choose p)) else p

/-- The conditions on the radii: the map is the identity near the boundary of the discs. -/
structure SmallRadii (α : nodalPts X → ℝ) (ζ : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ α x
  lt_one : ∀ x, cutK * α x < 1
  pos : 0 < ζ
  lt_one' : ζ < 1

/-- The radius off which the map is the identity. -/
def farR (α : nodalPts X → ℝ) (ζ : ℝ) (x : nodalPts X) : ℝ := max (cutK * α x) ζ

theorem SmallRadii.farR_lt (h : SmallRadii α ζ) (x : nodalPts X) : farR α ζ x < 1 := max_lt (h.lt_one x) h.lt_one'

theorem SmallRadii.farR_pos (h : SmallRadii α ζ) (x : nodalPts X) : 0 < farR α ζ x := h.pos.trans_le (le_max_right _ _)

theorem discMap_of_mem (hp : p ∈ 𝒟.cdisk x 1) : discMap 𝒟 α τ ζ p = 𝒟.pt x (stretch (α x) (τ x) ζ (𝒟.chart x p)) := by
  have h : ∃ x, p ∈ 𝒟.cdisk x 1 := ⟨x, hp⟩
  have e : h.choose = x := eq_of_mem h.choose_spec hp
  rw [discMap, dif_pos h, e]

theorem discMap_pt (hz : ‖z‖ ≤ 1) : discMap 𝒟 α τ ζ (𝒟.pt x z) = 𝒟.pt x (stretch (α x) (τ x) ζ z) := by
  rw [discMap_of_mem (pt_mem_cdisk hz hz), chart_pt hz]

theorem discMap_of_notMem (hp : ∀ x, p ∉ 𝒟.cdisk x 1) : discMap 𝒟 α τ ζ p = p := dif_neg fun ⟨x, hx⟩ => hp x hx

theorem chart_ne_zero (hp : p ∈ 𝒟.cdisk x 1) (hn : p ∉ nodalPts X) : 𝒟.chart x p ≠ 0 := fun h => hn (by
  rw [← 𝒟.zero x] at h
  exact chart_injOn x hp.1 (𝒟.mem x) h ▸ x.2)

theorem pt_notMem_nodalPts (hz : ‖z‖ ≤ 1) (h0 : z ≠ 0) : 𝒟.pt x z ∉ nodalPts X := fun h => by
  have h1 := eq_of_nodal_mem (𝒟 := 𝒟) (x := x) (y := ⟨_, h⟩) (pt_mem_cdisk hz hz)
  have h2 := chart_pt (𝒟 := 𝒟) (x := x) hz
  rw [show 𝒟.pt x z = x.1 from congrArg Subtype.val h1, 𝒟.zero] at h2
  exact h0 h2.symm

/-- Off the discs of radius `farR` the map is the identity. -/
theorem discMap_of_far (h : SmallRadii α ζ) (hp : ∀ x, p ∉ 𝒟.disk x (farR α ζ x)) : discMap 𝒟 α τ ζ p = p := by
  by_cases h1 : ∃ x, p ∈ 𝒟.cdisk x 1
  · obtain ⟨x, hx⟩ := h1
    have h2 : farR α ζ x ≤ ‖𝒟.chart x p‖ := not_lt.1 fun h3 => hp x ⟨hx.1, h3⟩
    rw [discMap_of_mem hx, stretch_of_ge (h.nonneg x) h.pos ((le_max_left _ _).trans h2) ((le_max_right _ _).trans h2), pt_chart hx.1]
  · exact discMap_of_notMem fun x hx => h1 ⟨x, hx⟩

theorem discMap_eventuallyEq (h : SmallRadii α ζ) (hp : ∀ x, p ∉ 𝒟.disk x 1) : discMap 𝒟 α τ ζ =ᶠ[𝓝 p] id := by
  have h1 : ∀ x, ∀ᶠ q in 𝓝 p, q ∉ 𝒟.disk x (farR α ζ x) := fun x => by
    have h2 : p ∉ 𝒟.cdisk x (farR α ζ x) := fun h3 => hp x (cdisk_subset_disk (h.farR_lt x) h3)
    filter_upwards [(isClosed_cdisk x (h.farR_lt x).le).isOpen_compl.mem_nhds h2] with q hq hq' using hq (disk_subset_cdisk _ _ hq')
  filter_upwards [eventually_all.2 h1] with q hq using discMap_of_far h hq

theorem discMap_eventuallyEq' (hp : p ∈ 𝒟.disk x 1) : discMap 𝒟 α τ ζ =ᶠ[𝓝 p] fun q => 𝒟.pt x (stretch (α x) (τ x) ζ (𝒟.chart x q)) := by
  filter_upwards [(isOpen_disk x 1).mem_nhds hp] with q hq using discMap_of_mem (disk_subset_cdisk _ _ hq)

theorem discMap_mem_cdisk (h : SmallRadii α ζ) (hp : p ∈ 𝒟.cdisk x 1) : discMap 𝒟 α τ ζ p ∈ 𝒟.cdisk x 1 := by
  have h1 := norm_stretch_le_one (τ := τ x) (ζ := ζ) (h.nonneg x) (h.lt_one x).le hp.2
  rw [discMap_of_mem hp]; exact pt_mem_cdisk h1 h1

theorem discMap_mem_cdisk_iff (h : SmallRadii α ζ) : discMap 𝒟 α τ ζ p ∈ 𝒟.cdisk x 1 ↔ p ∈ 𝒟.cdisk x 1 := by
  refine ⟨fun h1 => ?_, discMap_mem_cdisk h⟩
  by_cases h2 : ∃ y, p ∈ 𝒟.cdisk y 1
  · obtain ⟨y, hy⟩ := h2
    rwa [eq_of_mem h1 (discMap_mem_cdisk h hy)]
  · rwa [discMap_of_notMem fun y hy => h2 ⟨y, hy⟩] at h1

/-- **On the image** `|z_x| > α x`. -/
theorem lt_chart_discMap (h : SmallRadii α ζ) (hn : p ∉ nodalPts X) (hp : discMap 𝒟 α τ ζ p ∈ 𝒟.cdisk x 1) : α x < ‖𝒟.chart x (discMap 𝒟 α τ ζ p)‖ := by
  have hp' := (discMap_mem_cdisk_iff h).1 hp
  rw [discMap_of_mem hp', chart_pt (norm_stretch_le_one (h.nonneg x) (h.lt_one x).le hp'.2)]
  exact lt_norm_stretch (h.nonneg x) (chart_ne_zero hp' hn)

theorem discMap_notMem_nodalPts (h : SmallRadii α ζ) (hn : p ∉ nodalPts X) : discMap 𝒟 α τ ζ p ∉ nodalPts X := fun h1 => by
  have h2 := lt_chart_discMap (x := ⟨_, h1⟩) h hn (self_mem_cdisk ⟨_, h1⟩ zero_le_one)
  rw [show 𝒟.chart ⟨_, h1⟩ (discMap 𝒟 α τ ζ p) = 0 from 𝒟.zero ⟨_, h1⟩, norm_zero] at h2
  exact (h.nonneg _).not_gt h2

theorem discMap_injOn (h : SmallRadii α ζ) : InjOn (discMap 𝒟 α τ ζ) (nodalPts X)ᶜ := fun p hp q hq hpq => by
  by_cases h1 : ∃ x, p ∈ 𝒟.cdisk x 1
  · obtain ⟨x, hx⟩ := h1
    have hx' : q ∈ 𝒟.cdisk x 1 := (discMap_mem_cdisk_iff h).1 (hpq ▸ discMap_mem_cdisk h hx)
    have h2 := congrArg (𝒟.chart x) hpq
    rw [discMap_of_mem hx, discMap_of_mem hx', chart_pt (norm_stretch_le_one (h.nonneg x) (h.lt_one x).le hx.2), chart_pt (norm_stretch_le_one (h.nonneg x) (h.lt_one x).le hx'.2)] at h2
    exact chart_injOn x hx.1 hx'.1 (stretch_injOn (h.nonneg x) (chart_ne_zero hx hp) (chart_ne_zero hx' hq) h2)
  · have h2 : ∀ x, q ∉ 𝒟.cdisk x 1 := fun x hx => h1 ⟨x, (discMap_mem_cdisk_iff h).1 (hpq ▸ discMap_mem_cdisk h hx)⟩
    rwa [discMap_of_notMem fun x hx => h1 ⟨x, hx⟩, discMap_of_notMem h2] at hpq

/-- **The image** contains all points with `|z_x| > α x`. -/
theorem exists_discMap_eq (h : SmallRadii α ζ) (hp : ∀ x, p ∈ 𝒟.cdisk x 1 → α x < ‖𝒟.chart x p‖) : ∃ q ∉ nodalPts X, discMap 𝒟 α τ ζ q = p := by
  by_cases h1 : ∃ x, p ∈ 𝒟.cdisk x 1
  · obtain ⟨x, hx⟩ := h1
    obtain ⟨z, hz, h2⟩ := exists_stretch_eq (τ := τ x) (ζ := ζ) (h.nonneg x) (hp x hx)
    have hz1 : ‖z‖ ≤ 1 := by
      have h3 := le_radR (h.nonneg x) ‖z‖
      rw [← norm_stretch (τ := τ x) (ζ := ζ) (h.nonneg x) hz, h2] at h3
      exact h3.trans hx.2
    exact ⟨𝒟.pt x z, pt_notMem_nodalPts hz1 hz, by rw [discMap_pt hz1, h2, pt_chart hx.1]⟩
  · have h2 : ∀ x, p ∉ 𝒟.cdisk x 1 := fun x hx => h1 ⟨x, hx⟩
    exact ⟨p, fun hn => h2 ⟨p, hn⟩ (self_mem_cdisk ⟨p, hn⟩ zero_le_one), discMap_of_notMem h2⟩

/-! ## 2. Smoothness -/

theorem contMDiffAt_discMap (h : SmallRadii α ζ) (hn : p ∉ nodalPts X) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (discMap 𝒟 α τ ζ) p := by
  by_cases h1 : ∃ x, p ∈ 𝒟.disk x 1
  · obtain ⟨x, hx⟩ := h1
    have hx' := disk_subset_cdisk _ _ hx
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (discMap_eventuallyEq' hx)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (stretch (α x) (τ x) ζ) (𝒟.chart x p) := (contDiffAt_stretch (chart_ne_zero hx' hn)).contMDiffAt
    exact ((contMDiffAt_pt (𝒟 := 𝒟) (x := x) (norm_stretch_le_one (h.nonneg x) (h.lt_one x).le hx'.2)).comp _ h2).comp p (contMDiffAt_chart hx.1)
  · exact contMDiffAt_id.congr_of_eventuallyEq (discMap_eventuallyEq h fun x hx => h1 ⟨x, hx⟩)

/-- **The map is immersive.** -/
theorem injective_mfderiv_discMap (h : SmallRadii α ζ) (hn : p ∉ nodalPts X) : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (discMap 𝒟 α τ ζ) p) := by
  by_cases h1 : ∃ x, p ∈ 𝒟.disk x 1
  · obtain ⟨x, hx⟩ := h1
    have hx' := disk_subset_cdisk _ _ hx
    have h0 := chart_ne_zero hx' hn
    have hs := norm_stretch_le_one (τ := τ x) (ζ := ζ) (h.nonneg x) (h.lt_one x).le hx'.2
    have e1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (𝒟.chart x) p := (contMDiffAt_chart hx.1).mdifferentiableAt (by simp)
    have e2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (stretch (α x) (τ x) ζ) (𝒟.chart x p) := ((contDiffAt_stretch h0).differentiableAt (by simp)).mdifferentiableAt
    have e3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (𝒟.pt x) (stretch (α x) (τ x) ζ (𝒟.chart x p)) := (contMDiffAt_pt hs).mdifferentiableAt (by simp)
    have e4 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun q => 𝒟.pt x (stretch (α x) (τ x) ζ (𝒟.chart x q))) p =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (𝒟.pt x) (stretch (α x) (τ x) ζ (𝒟.chart x p))).comp ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (stretch (α x) (τ x) ζ) (𝒟.chart x p)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (𝒟.chart x) p)) := by
      have := mfderiv_comp p e3 (e2.comp p e1)
      rw [mfderiv_comp p e2 e1] at this
      exact this
    rw [(discMap_eventuallyEq' hx).mfderiv_eq, e4]
    have i3 : Injective (𝒟.dpt x (stretch (α x) (τ x) ζ (𝒟.chart x p))) := fun v w hvw => by
      rw [← areaMD_dpt hs v, hvw, areaMD_dpt hs]
    have i2 : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (stretch (α x) (τ x) ζ) (𝒟.chart x p)) := by
      rw [mfderiv_eq_fderiv]; exact injective_fderiv_stretch (h.nonneg x) h0
    exact Injective.comp (g := 𝒟.dpt x _) i3 (i2.comp (areaMD_injective (𝒟.hol x) hx.1))
  · rw [(discMap_eventuallyEq h fun x hx => h1 ⟨x, hx⟩).mfderiv_eq, mfderiv_id]
    exact injective_id

/-! ## 3. The projection to the glued surface -/

variable {c : PlumbingPar X}

theorem norm_le_sqrt (c : PlumbingPar X) (x : nodalPts X) : ‖c.at' x‖ ≤ √‖c.at' x‖ :=
  Real.le_sqrt_of_sq_le (by nlinarith [c.norm_lt x, norm_nonneg (c.at' x)])

/-- The points with `|z_x| ≥ √|c_x|`, `z_x ≠ 0`, belong to `S°`. -/
theorem mem_dom_half (hp : ∀ x, p ∈ 𝒟.cdisk x 1 → √‖c.at' x‖ ≤ ‖𝒟.chart x p‖) : p ∈ 𝒟.dom c := fun x h0 hx => by
  have h1 := hp x (cdisk_mono (c.norm_lt x).le hx)
  have h2 := hx.2
  have h3 := norm_pos_iff.2 h0
  have h4 : ‖c.at' x‖ < √‖c.at' x‖ := Real.lt_sqrt_of_sq_lt (by nlinarith [c.norm_lt x])
  linarith

/-- **The projection is injective on the halves of the necks.** -/
theorem injOn_half : InjOn (𝒟.proj c) {p | ∀ x, p ∈ 𝒟.cdisk x 1 → √‖c.at' x‖ < ‖𝒟.chart x p‖} := fun p hp q hq hpq => by
  refine ((proj_eq_iff (mem_dom_half fun x hx => (hp x hx).le) (mem_dom_half fun x hx => (hq x hx).le)).1 hpq).resolve_right ?_
  rintro ⟨x, -, h1, h2, h3⟩
  have h4 := hp x (disk_subset_cdisk _ _ h1)
  have h5 := hq (partner x) (disk_subset_cdisk _ _ h2)
  rw [c.at_partner] at h5
  have h6 := congrArg norm h3
  rw [norm_mul] at h6
  nlinarith [Real.mul_self_sqrt (norm_nonneg (c.at' x)), Real.sqrt_nonneg ‖c.at' x‖]

/-- Two points on the middle circle are different from the points of the halves. -/
theorem proj_circle_ne (hp : ∀ x, p ∈ 𝒟.cdisk x 1 → √‖c.at' x‖ < ‖𝒟.chart x p‖) (hw : ‖w‖ = √‖c.at' x‖) (hw1 : ‖w‖ ≤ 1) : 𝒟.proj c p ≠ 𝒟.proj c (𝒟.pt x w) := fun h => by
  have hd : 𝒟.pt x w ∈ 𝒟.dom c := mem_dom_half fun y hy => by
    rw [← eq_of_mem (pt_mem_cdisk hw1 hw1) hy, chart_pt hw1, hw]
  rcases (proj_eq_iff (mem_dom_half fun x hx => (hp x hx).le) hd).1 h with h1 | ⟨y, h0, h1, h2, h3⟩
  · have h2 := hp x (h1 ▸ pt_mem_cdisk hw1 hw1)
    rw [h1, chart_pt hw1, hw] at h2; exact lt_irrefl _ h2
  · have h4 := hp y (disk_subset_cdisk _ _ h1)
    have h5 : partner y = x := eq_of_mem (disk_subset_cdisk _ _ h2) (pt_mem_cdisk hw1 hw1)
    subst h5
    rw [chart_pt hw1] at h3
    rw [c.at_partner] at hw
    have h6 := congrArg norm h3
    rw [norm_mul, hw] at h6
    have h7 : 0 < √‖c.at' y‖ := Real.sqrt_pos.2 (norm_pos_iff.2 h0)
    nlinarith [Real.mul_self_sqrt (norm_nonneg (c.at' y))]

end SFT.Compactness
