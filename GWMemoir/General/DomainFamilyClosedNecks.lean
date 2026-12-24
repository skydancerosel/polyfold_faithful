import GWMemoir.General.DomainFamilyNeckRegions
import GWMemoir.General.DomainCompactnessGluing

/-!
# Smooth charts which contain the closed necks

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Definition 2.3 and pp. 15–24.

Let `Y ≅ S_c` be a glued surface with a structure `k₀` which agrees with `j` on the closed discs `|z_x| ≤ 1`.  The image
of the discs of a nodal pair in `Y` is a closed disc, two closed discs, or a closed annulus `|c| ≤ |z| ≤ 1`.  There are
smooth charts of `Y` whose domains contain these sets and which are holomorphic on the open discs and the open
annuli.  They are holomorphic everywhere for the structure induced by `j`; the smooth structure of `Y` does not depend on
the structure.

## Main results

* `exists_disjoint_extension`: the coordinates on discs `|z_x| < l` with `l > 1`, with disjoint images.
* `holInto_proj`, `neckInv`, `holInto_neckInv`, `injOn_neckInv`: the inverse of the coordinate on the longer necks.
* `exists_transported_chart`: charts of `Y` from holomorphic maps to `S_c`.
* **`exists_closed_neck_charts`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure FrozenBase

variable {m : ℕ} {X Y : NodalSurface m} {𝒟 : SmallDiskStructure X} {c : PlumbingPar X}
  {k : AlmostComplexStructure E2 X.S} {x y : nodalPts X}

/-! ### Longer discs -/

variable (𝒟) in
/-- **The coordinates `z_x` on slightly larger discs**, whose images are disjoint. -/
theorem exists_disjoint_extension : ∃ (l : ℝ) (U : nodalPts X → Set X.S), 1 < l ∧ (∀ x, IsOpen (U x)) ∧
    (∀ x, 𝒟.cdisk x 1 ⊆ U x) ∧ (∀ x y, x ≠ y → Disjoint (U x) (U y)) ∧
    ∀ x, ∀ z : ℂ, ‖z‖ < l → z ∈ (𝒟.chart x).target ∧ 𝒟.pt x z ∈ U x := by
  obtain ⟨V, hV, hd⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun x : nodalPts X => 𝓝ˢ (𝒟.cdisk x 1))
    fun x y hxy => (SeparatedNhds.of_isCompact_isCompact (isCompact_cdisk x le_rfl) (isCompact_cdisk y le_rfl)
      (disjoint_left.2 fun p hp hq => hxy (eq_of_mem hp hq))).disjoint_nhdsSet
  have key : ∀ x : nodalPts X, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z : ℂ, ‖z‖ < 1 + δ →
      z ∈ (𝒟.chart x).target ∧ 𝒟.pt x z ∈ interior (V x) := fun x => by
    have ho : IsOpen ((𝒟.chart x).target ∩ (𝒟.chart x).symm ⁻¹' interior (V x)) :=
      (𝒟.chart x).isOpen_inter_preimage_symm isOpen_interior
    have hs : closedBall (0 : ℂ) 1 ⊆ (𝒟.chart x).target ∩ (𝒟.chart x).symm ⁻¹' interior (V x) := fun z hz => by
      have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
      exact ⟨𝒟.target x hz, subset_interior_iff_mem_nhdsSet.2 (hV x) (pt_mem_cdisk hz' hz')⟩
    obtain ⟨δ, hδ, h⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open ho hs
    rw [thickening_closedBall hδ zero_le_one] at h
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε z hz
    exact h (mem_ball_zero_iff.2 (by linarith [hε.2]))
  obtain ⟨δ, h1, h2⟩ := ((eventually_all.2 key).and self_mem_nhdsWithin).exists
  exact ⟨1 + δ, fun x => interior (V x), lt_add_of_pos_right 1 h2, fun _ => isOpen_interior,
    fun x => subset_interior_iff_mem_nhdsSet.2 (hV x),
    fun x y hxy => (hd hxy).mono interior_subset interior_subset, fun x z hz => h1 x z hz⟩

/-! ### Holomorphic maps to the glued surface -/

/-- `z ↦ [z_x⁻¹(z)]` is holomorphic where `k = j`. -/
lemma holInto_proj (hk : 𝒟.AgreesOn k) {z : ℂ} (hz : z ∈ (𝒟.chart x).target) (hd : 𝒟.pt x z ∈ 𝒟.dom c)
    {U : Set X.S} (hU : IsOpen U) (hzU : 𝒟.pt x z ∈ U) (hkU : ∀ p ∈ U, k.J p = X.j.J p) :
    HolInto (𝒟.glueC c k hk) (fun w => 𝒟.proj c (𝒟.pt x w)) z := by
  obtain ⟨U₁, hU₁, hpU₁, hUd, hUi⟩ := GluingRel.exists_injOn (G := 𝒟.plumb c) hd
  set φ := (𝒟.chart x).restrOpen (U ∩ U₁) (hU.inter hU₁) with hφ
  have hs : φ.source = (𝒟.chart x).source ∩ (U ∩ U₁) := OpenPartialHomeomorph.restrOpen_source _ _ _
  have hh : P1soHolChart (withJ X k) φ := holChart_withJ (P1soHolChart_restrOpen (𝒟.hol x) _) fun p hp =>
    hkU p (hs ▸ hp).2.1
  have hd' : φ.source ⊆ 𝒟.dom c := fun q hq => hUd (hs ▸ hq).2.2
  have hi : InjOn (𝒟.proj c) φ.source := hUi.mono fun q hq => (hs ▸ hq).2.2
  have hps : 𝒟.pt x z ∈ φ.source := hs ▸ ⟨(𝒟.chart x).map_target hz, hzU, hpU₁⟩
  have hct : ContinuousAt (𝒟.pt x) z := (𝒟.chart x).continuousAt_symm hz
  refine ⟨ContinuousAt.comp (g := 𝒟.proj c) (GluingRel.continuousAt_proj (G := 𝒟.plumb c) hd) hct,
    pushChart φ hd' hi, pushChart_hol hd' hi hk hh, ?_, ?_⟩
  · rw [pushChart_source]; exact ⟨_, hps, rfl⟩
  · refine (analyticAt_id (𝕜 := ℂ) (z := z)).congr ?_
    filter_upwards [hct.eventually (φ.open_source.mem_nhds hps), (𝒟.chart x).open_target.mem_nhds hz] with w h1 h2
    refine Eq.symm ((pushChart_proj hd' hi h1).trans ?_)
    exact (𝒟.chart x).right_inv h2

lemma HolInto.congr_eventuallyEq {Z : NodalSurface m} {g g' : ℂ → Z.S} {z : ℂ} (hg : HolInto Z g z)
    (h : g =ᶠ[𝓝 z] g') : HolInto Z g' z := by
  obtain ⟨h1, κ, h2, h3, h4⟩ := hg
  exact ⟨h1.congr h, κ, h2, h.self_of_nhds ▸ h3, h4.congr (h.mono fun w hw => congrArg κ hw)⟩

variable (𝒟 c x) in
open Classical in
/-- **The inverse of the coordinate `z_x` on the longer neck**: `[z_x⁻¹(z)]` for `|z| > |c|` and `[z_x̄⁻¹(c / z)]` for
`|z| ≤ |c|`. -/
def neckInv (z : ℂ) : 𝒟.Glued c :=
  if ‖c.at' x‖ < ‖z‖ then 𝒟.proj c (𝒟.pt x z) else 𝒟.proj c (𝒟.pt (partner x) (c.at' x / z))

lemma neckInv_of_lt {z : ℂ} (h : ‖c.at' x‖ < ‖z‖) : neckInv 𝒟 c x z = 𝒟.proj c (𝒟.pt x z) := if_pos h

/-- On the neck the two expressions agree. -/
lemma neckInv_of_lt_one {z : ℂ} (h0 : c.at' x ≠ 0) (h : ‖z‖ < 1) :
    neckInv 𝒟 c x z = 𝒟.proj c (𝒟.pt (partner x) (c.at' x / z)) := by
  by_cases hz : ‖c.at' x‖ < ‖z‖
  · rw [neckInv_of_lt hz]
    have h1 : 0 < ‖z‖ := (norm_nonneg _).trans_lt hz
    have h2 : ‖c.at' x / z‖ < 1 := by rw [norm_div, div_lt_one h1]; exact hz
    refine RelAt.proj_eq (x := x) ⟨h0, pt_mem_disk h.le h, pt_mem_disk h2.le h2, ?_⟩
    rw [chart_pt h.le, chart_pt h2.le, mul_div_cancel₀ _ (norm_pos_iff.1 h1)]
  · exact if_neg hz

section Long

variable {l : ℝ} {U : nodalPts X → Set X.S} (hl : 1 < l) (hc : ∀ x, 𝒟.cdisk x 1 ⊆ U x)
  (hd : ∀ x y, x ≠ y → Disjoint (U x) (U y))
  (hU : ∀ x, ∀ z : ℂ, ‖z‖ < l → z ∈ (𝒟.chart x).target ∧ 𝒟.pt x z ∈ U x)
include hc hd hU

lemma eq_of_mem_ext {p : X.S} (h1 : p ∈ U x) (h2 : p ∈ U y) : x = y :=
  by_contra fun h => disjoint_left.1 (hd x y h) h1 h2

lemma pt_mem_dom_ext {z : ℂ} (hz : ‖z‖ < l) (h : c.at' x ≠ 0 → ‖c.at' x‖ < ‖z‖) : 𝒟.pt x z ∈ 𝒟.dom c := by
  intro y hy hp
  obtain rfl := eq_of_mem_ext hc hd hU (hU x z hz).2 (hc y (cdisk_mono (c.norm_lt y).le hp))
  have h1 : 𝒟.chart x (𝒟.pt x z) = z := (𝒟.chart x).right_inv (hU x z hz).1
  exact absurd (h hy) (not_lt.2 (h1 ▸ hp.2))

lemma pt_injective_ext {z w : ℂ} (hz : ‖z‖ < l) (hw : ‖w‖ < l) (h : 𝒟.pt x z = 𝒟.pt x w) : z = w :=
  (𝒟.chart x).symm.injOn (hU x z hz).1 (hU x w hw).1 h

/-- The identifications between points of the longer discs. -/
lemma relAt_ext {z w : ℂ} {y' : nodalPts X} (hz : ‖z‖ < l) (hw : ‖w‖ < l)
    (h : 𝒟.RelAt c y' (𝒟.pt x z) (𝒟.pt y w)) : y' = x ∧ y = partner x ∧ z * w = c.at' x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain rfl := eq_of_mem_ext hc hd hU (hc y' (disk_subset_cdisk _ _ h2)) (hU x z hz).2
  obtain rfl := eq_of_mem_ext hc hd hU (hU y w hw).2 (hc _ (disk_subset_cdisk _ _ h3))
  refine ⟨rfl, rfl, ?_⟩
  rw [← h4]
  exact congrArg₂ (· * ·) ((𝒟.chart y').right_inv (hU y' z hz).1).symm ((𝒟.chart _).right_inv (hU _ w hw).1).symm

/-- Two points of the same longer disc are not identified. -/
lemma proj_pt_injective_ext {z w : ℂ} (hz : ‖z‖ < l) (hw : ‖w‖ < l) (hz' : c.at' x ≠ 0 → ‖c.at' x‖ < ‖z‖)
    (hw' : c.at' x ≠ 0 → ‖c.at' x‖ < ‖w‖) (h : 𝒟.proj c (𝒟.pt x z) = 𝒟.proj c (𝒟.pt x w)) : z = w := by
  rcases (proj_eq_iff (pt_mem_dom_ext hc hd hU hz hz') (pt_mem_dom_ext hc hd hU hw hw')).1 h with h | ⟨y, h⟩
  · exact pt_injective_ext hc hd hU hz hw h
  · exact absurd (relAt_ext hc hd hU hz hw h).2.1.symm (partner_ne x)

include hl in
lemma norm_div_lt_ext {z : ℂ} (h0 : c.at' x ≠ 0) (hz : ‖c.at' x‖ / l < ‖z‖) : z ≠ 0 ∧ ‖c.at' x / z‖ < l := by
  have hl0 : 0 < l := one_pos.trans hl
  have h1 : 0 < ‖z‖ := (div_pos (norm_pos_iff.2 h0) hl0).trans hz
  refine ⟨norm_pos_iff.1 h1, ?_⟩
  rw [norm_div, div_lt_iff₀ h1]
  rw [div_lt_iff₀ hl0] at hz; linarith

include hl in
/-- **The inverse of the coordinate is holomorphic on the longer neck.** -/
lemma holInto_neckInv (hk : 𝒟.AgreesOn k) (hj : ∀ p ∈ U x ∪ U (partner x), k.J p = X.j.J p) (hUo : ∀ x, IsOpen (U x))
    (h0 : c.at' x ≠ 0) {z : ℂ} (h1 : ‖c.at' x‖ / l < ‖z‖) (h2 : ‖z‖ < l) :
    HolInto (𝒟.glueC c k hk) (neckInv 𝒟 c x) z := by
  by_cases hz : ‖c.at' x‖ < ‖z‖
  · refine (holInto_proj hk (hU x z h2).1 (pt_mem_dom_ext hc hd hU h2 fun _ => hz) (hUo x) (hU x z h2).2
      fun p hp => hj p (Or.inl hp)).congr_eventuallyEq ?_
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with w hw using (neckInv_of_lt hw).symm
  · have hz1 : ‖z‖ < 1 := (not_lt.1 hz).trans_lt (c.norm_lt x)
    obtain ⟨hz0, h3⟩ := norm_div_lt_ext hl hc hd hU h0 h1
    have h4 : c.at' (partner x) ≠ 0 → ‖c.at' (partner x)‖ < ‖c.at' x / z‖ := fun _ => by
      rw [c.at_partner, norm_div, lt_div_iff₀ (norm_pos_iff.2 hz0)]
      exact mul_lt_of_lt_one_right (norm_pos_iff.2 h0) hz1
    have h5 := holInto_proj hk (hU _ _ h3).1 (pt_mem_dom_ext hc hd hU h3 h4) (hUo _) (hU _ _ h3).2
      fun p hp => hj p (Or.inr hp)
    refine (h5.comp_analytic (τ := fun w => c.at' x / w) (analyticAt_const.div analyticAt_id hz0)).congr_eventuallyEq ?_
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz1)] with w hw
    exact (neckInv_of_lt_one h0 hw).symm

include hl in
lemma injOn_neckInv (h0 : c.at' x ≠ 0) : InjOn (neckInv 𝒟 c x) {z | ‖c.at' x‖ / l < ‖z‖ ∧ ‖z‖ < l} := by
  -- the second expression
  have key : ∀ {w : ℂ}, ‖c.at' x‖ / l < ‖w‖ → ¬ ‖c.at' x‖ < ‖w‖ → w ≠ 0 ∧ ‖c.at' x / w‖ < l ∧
      ‖c.at' (partner x)‖ < ‖c.at' x / w‖ ∧ neckInv 𝒟 c x w = 𝒟.proj c (𝒟.pt (partner x) (c.at' x / w)) :=
    fun {w} h1 h2 => by
      have hw1 : ‖w‖ < 1 := (not_lt.1 h2).trans_lt (c.norm_lt x)
      obtain ⟨hw0, h3⟩ := norm_div_lt_ext hl hc hd hU h0 h1
      refine ⟨hw0, h3, ?_, neckInv_of_lt_one h0 hw1⟩
      rw [c.at_partner, norm_div, lt_div_iff₀ (norm_pos_iff.2 hw0)]
      exact mul_lt_of_lt_one_right (norm_pos_iff.2 h0) hw1
  have mixed : ∀ {z w : ℂ}, ‖z‖ < l → ‖c.at' x‖ < ‖z‖ → ‖c.at' x‖ / l < ‖w‖ → ¬ ‖c.at' x‖ < ‖w‖ →
      neckInv 𝒟 c x z = neckInv 𝒟 c x w → z = w := fun {z w} hz hz' hw hw' h => by
    obtain ⟨a1, a2, a3, a4⟩ := key hw hw'
    rw [neckInv_of_lt hz', a4] at h
    rcases (proj_eq_iff (pt_mem_dom_ext hc hd hU hz fun _ => hz')
      (pt_mem_dom_ext hc hd hU a2 fun _ => a3)).1 h with h | ⟨y, h⟩
    · exact absurd (eq_of_mem_ext hc hd hU (h ▸ (hU x z hz).2) (hU _ _ a2).2).symm (partner_ne x)
    · have h5 := (relAt_ext hc hd hU hz a2 h).2.2
      field_simp at h5
      exact h5
  rintro z ⟨hz1, hz2⟩ w ⟨hw1, hw2⟩ h
  by_cases hz : ‖c.at' x‖ < ‖z‖ <;> by_cases hw : ‖c.at' x‖ < ‖w‖
  · rw [neckInv_of_lt hz, neckInv_of_lt hw] at h
    exact proj_pt_injective_ext hc hd hU hz2 hw2 (fun _ => hz) (fun _ => hw) h
  · exact mixed hz2 hz hw1 hw h
  · exact (mixed hw2 hw hz1 hz h.symm).symm
  · obtain ⟨a1, a2, a3, a4⟩ := key hz1 hz
    obtain ⟨b1, b2, b3, b4⟩ := key hw1 hw
    rw [a4, b4] at h
    have h5 := proj_pt_injective_ext hc hd hU a2 b2 (fun _ => a3) (fun _ => b3) h
    field_simp at h5
    exact h5.symm

end Long

/-! ### Charts of `Y` -/

/-- **Charts of `Y ≅ S_c` from holomorphic maps.**  The map `g` is holomorphic on `O` for the structure `j`, and
on `K₀` for the structure `k₀`. -/
theorem exists_transported_chart {k₀ : AlmostComplexStructure E2 X.S} (hk₀ : 𝒟.AgreesOn k₀)
    (ψ : (𝒟.glueC c k₀ hk₀).Iso Y) (hj : 𝒟.AgreesOn X.j) {g : ℂ → 𝒟.Glued c} {O K K₀ : Set ℂ} (hO : IsOpen O)
    (hg : ∀ z ∈ O, HolInto (𝒟.glueC c X.j hj) g z) (hi : InjOn g O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hK₀ : IsOpen K₀) (hKK : K₀ ⊆ K) (hcl : K ⊆ closure K₀) (hg₀ : ∀ z ∈ K₀, HolInto (𝒟.glueC c k₀ hk₀) g z) :
    ∃ (φ : OpenPartialHomeomorph Y.S ℂ) (C₀ : Set Y.S), SmoothChart φ ∧ IsCompact ((fun z => ψ.φ (g z)) '' K) ∧
      (fun z => ψ.φ (g z)) '' K ⊆ φ.source ∧ IsOpen C₀ ∧ C₀ ⊆ (fun z => ψ.φ (g z)) '' K ∧
      (fun z => ψ.φ (g z)) '' K ⊆ closure C₀ ∧
      ∀ y ∈ C₀, ∀ v, dC φ y (Y.j.J y v) = Complex.I * dC φ y v := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_holChart_of_injOn hO hg hi
  obtain ⟨φ₀, a1, a2, a3, a4, a5⟩ := exists_holChart_of_injOn hK₀ hg₀ (hi.mono (hKK.trans hKO))
  have hψ : ∀ ζ, ψ.φ.symm (ψ.φ ζ) = ζ := ψ.φ.symm_apply_apply
  have hgc : ContinuousOn (fun z => ψ.φ (g z)) K := fun z hz =>
    (ContinuousAt.comp (g := ψ.φ) ψ.φ.continuous.continuousAt (hg z (hKO hz)).1).continuousWithinAt
  let Φ : OpenPartialHomeomorph Y.S ℂ := ψ.φ.toHomeomorph.symm.transOpenPartialHomeomorph φ
  let Φ₀ : OpenPartialHomeomorph Y.S ℂ := ψ.φ.toHomeomorph.symm.transOpenPartialHomeomorph φ₀
  have hh : P1soHolChart Y Φ₀ := holChart_iso ψ a1
  have hs₀ : Φ₀.source = (fun z => ψ.φ (g z)) '' K₀ := by
    ext y
    change ψ.φ.symm y ∈ φ₀.source ↔ _
    rw [a3]
    constructor
    · rintro ⟨z, hz, h⟩; exact ⟨z, hz, (congrArg ψ.φ h).trans (ψ.φ.apply_symm_apply y)⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (hψ _).symm⟩
  have heq : ∀ y ∈ Φ₀.source, Φ y = Φ₀ y := fun y hy => by
    rw [hs₀] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    change φ (ψ.φ.symm (ψ.φ (g z))) = φ₀ (ψ.φ.symm (ψ.φ (g z)))
    rw [hψ, h5 z (hKO (hKK hz)), a5 z hz]
  refine ⟨Φ, Φ₀.source, ⟨fun y hy => ?_, fun z hz => ?_⟩, hK.image_of_continuousOn hgc, ?_, Φ₀.open_source, ?_, ?_, ?_⟩
  · exact (h1.smooth _ hy).comp y ψ.φ.symm.contMDiffAt
  · exact ψ.φ.contMDiffAt.comp z (h1.smooth_symm z hz)
  · rintro _ ⟨z, hz, rfl⟩
    change ψ.φ.symm (ψ.φ (g z)) ∈ φ.source
    rw [hψ, h3]; exact ⟨z, hKO hz, rfl⟩
  · rw [hs₀]; exact image_mono hKK
  · rw [hs₀]
    rintro _ ⟨z, hz, rfl⟩
    exact ContinuousWithinAt.mem_closure_image (f := fun z => ψ.φ (g z)) (s := K₀)
      ((hgc z hz).mono hKK) (hcl hz)
  · intro y hy v
    have h6 : dC Φ y = dC Φ₀ y := Filter.EventuallyEq.mfderiv_eq
      (by filter_upwards [Φ₀.open_source.mem_nhds hy] with q hq using heq q hq)
    rw [h6]; exact hh.holo y hy v

/-! ### The closed necks -/

/-- The points of a closed annulus are limits of points of the open annulus. -/
lemma mem_closure_annulus {r : ℝ} (hr : r < 1) {z : ℂ} (h1 : r ≤ ‖z‖) (h2 : ‖z‖ ≤ 1) (h0 : z ≠ 0) :
    z ∈ closure {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} := by
  have hz := norm_pos_iff.2 h0
  -- the segment to a point of norm `s ∈ (r, 1)`
  obtain ⟨s, hs1, hs2⟩ := exists_between (max_lt hr one_pos)
  have hsr : r < s := (le_max_left _ _).trans_lt hs1
  have hs0 : 0 < s := (le_max_right _ _).trans_lt hs1
  let γ : ℝ → ℂ := fun t => ((1 + t * (s / ‖z‖ - 1) : ℝ) : ℂ) * z
  have hγ : Continuous γ := (Complex.continuous_ofReal.comp
    (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const
  have hγ0 : γ 0 = z := by simp [γ]
  rw [← hγ0]
  have h3 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
  refine map_mem_closure hγ h3 fun t ht => ?_
  have h4 : 0 < 1 + t * (s / ‖z‖ - 1) := by
    have : 0 < s / ‖z‖ := div_pos hs0 hz
    nlinarith [ht.1, ht.2, mul_pos ht.1 this]
  have h5 : ‖γ t‖ = (1 - t) * ‖z‖ + t * s := by
    change ‖((1 + t * (s / ‖z‖ - 1) : ℝ) : ℂ) * z‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h4.le]
    field_simp
    ring
  change r < ‖γ t‖ ∧ ‖γ t‖ < 1
  rw [h5]
  have b1 := mul_pos ht.1 (sub_pos.2 hsr)
  have b2 := mul_pos ht.1 (sub_pos.2 hs2)
  have b3 := mul_nonneg (sub_pos.2 ht.2).le (sub_nonneg.2 h1)
  have b4 := mul_nonneg (sub_pos.2 ht.2).le (sub_nonneg.2 h2)
  constructor <;> nlinarith

/-- The nodal points whose discs belong to the neck of `x`. -/
def InNeck (c : PlumbingPar X) (x x' : nodalPts X) : Prop := x' = x ∨ (c.at' x ≠ 0 ∧ x' = partner x)

/-- **The chart of one neck.** -/
theorem exists_closed_neck_chart {k₀ : AlmostComplexStructure E2 X.S} (hk₀ : 𝒟.AgreesOn k₀)
    (ψ : (𝒟.glueC c k₀ hk₀).Iso Y) (x : nodalPts X) :
    ∃ (φ : OpenPartialHomeomorph Y.S ℂ) (C C₀ : Set Y.S), SmoothChart φ ∧ IsCompact C ∧ C ⊆ φ.source ∧ IsOpen C₀ ∧
      C₀ ⊆ C ∧ C ⊆ closure C₀ ∧ (∀ y ∈ C₀, ∀ v, dC φ y (Y.j.J y v) = Complex.I * dC φ y v) ∧
      ∀ y, y ∈ C ↔ ∃ x' p, InNeck c x x' ∧ p ∈ 𝒟.dom c ∧ p ∈ 𝒟.cdisk x' 1 ∧ ψ.φ (𝒟.proj c p) = y := by
  obtain ⟨l, U, hl, hUo, hc, hd, hU⟩ := exists_disjoint_extension 𝒟
  have hj : 𝒟.AgreesOn X.j := fun _ _ _ => rfl
  have hdj : ∀ x, ∀ p ∈ 𝒟.disk x 1, k₀.J p = X.j.J p := fun x p hp => hk₀ x p (disk_subset_cdisk _ _ hp)
  by_cases h0 : c.at' x = 0
  · -- a disc
    have hi : InjOn (fun z => 𝒟.proj c (𝒟.pt x z)) (ball 0 l) := fun z hz w hw h =>
      proj_pt_injective_ext hc hd hU (mem_ball_zero_iff.1 hz) (mem_ball_zero_iff.1 hw) (absurd h0) (absurd h0) h
    obtain ⟨φ, C₀, h1, h2, h3, h4, h5, h6, h7⟩ := exists_transported_chart hk₀ ψ hj (O := ball 0 l)
      (K := closedBall 0 1) (K₀ := ball 0 1) isOpen_ball
      (fun z hz => holInto_proj hj (hU x z (mem_ball_zero_iff.1 hz)).1
        (pt_mem_dom_ext hc hd hU (mem_ball_zero_iff.1 hz) (absurd h0)) isOpen_univ (mem_univ _) fun _ _ => rfl)
      hi (isCompact_closedBall _ _) (closedBall_subset_ball hl) isOpen_ball ball_subset_closedBall
      (by rw [closure_ball (0 : ℂ) one_ne_zero])
      (fun z hz => by
        have hz' := mem_ball_zero_iff.1 hz
        exact holInto_proj hk₀ (hU x z (hz'.trans hl)).1 (pt_mem_dom_ext hc hd hU (hz'.trans hl) (absurd h0))
          (isOpen_disk x 1) (pt_mem_disk hz'.le hz') (hdj x))
    refine ⟨φ, _, C₀, h1, h2, h3, h4, h5, h6, h7, fun y => ⟨?_, ?_⟩⟩
    · rintro ⟨z, hz, rfl⟩
      have hz' := mem_closedBall_zero_iff.1 hz
      exact ⟨x, 𝒟.pt x z, Or.inl rfl, pt_mem_dom_ext hc hd hU (hz'.trans_lt hl) (absurd h0),
        pt_mem_cdisk hz' hz', rfl⟩
    · rintro ⟨x', p, (rfl | ⟨h, -⟩), hp, hpx, rfl⟩
      · exact ⟨𝒟.chart x' p, mem_closedBall_zero_iff.2 hpx.2, congrArg (fun q => ψ.φ (𝒟.proj c q)) (pt_chart hpx.1)⟩
      · exact absurd h0 h
  · -- an annulus
    have hcp := norm_pos_iff.2 h0
    have hlt : ‖c.at' x‖ / l < ‖c.at' x‖ := div_lt_self hcp hl
    have hOo : IsOpen {z : ℂ | ‖c.at' x‖ / l < ‖z‖ ∧ ‖z‖ < l} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hK₀ : IsOpen {z : ℂ | ‖c.at' x‖ < ‖z‖ ∧ ‖z‖ < 1} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hK : IsCompact {z : ℂ | ‖c.at' x‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
      (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun z hz => mem_closedBall_zero_iff.2 hz.2
    obtain ⟨φ, C₀, h1, h2, h3, h4, h5, h6, h7⟩ := exists_transported_chart hk₀ ψ hj hOo
      (fun z hz => holInto_neckInv hl hc hd hU hj (fun _ _ => rfl) hUo h0 hz.1 hz.2)
      (injOn_neckInv hl hc hd hU h0) hK (fun z hz => ⟨hlt.trans_le hz.1, hz.2.trans_lt hl⟩) hK₀
      (fun z hz => ⟨hz.1.le, hz.2.le⟩)
      (fun z hz => mem_closure_annulus (c.norm_lt x) hz.1 hz.2 (norm_pos_iff.1 (hcp.trans_le hz.1)))
      (fun z hz => by
        refine (holInto_proj hk₀ (hU x z (hz.2.trans hl)).1 (pt_mem_dom_ext hc hd hU (hz.2.trans hl) fun _ => hz.1)
          (isOpen_disk x 1) (pt_mem_disk hz.2.le hz.2) (hdj x)).congr_eventuallyEq ?_
        filter_upwards [hK₀.mem_nhds hz] with w hw using (neckInv_of_lt hw.1).symm)
    refine ⟨φ, _, C₀, h1, h2, h3, h4, h5, h6, h7, fun y => ⟨?_, ?_⟩⟩
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      rcases hz1.lt_or_eq with hz | hz
      · exact ⟨x, 𝒟.pt x z, Or.inl rfl, pt_mem_dom_ext hc hd hU (hz2.trans_lt hl) fun _ => hz, pt_mem_cdisk hz2 hz2,
          congrArg ψ.φ (neckInv_of_lt hz).symm⟩
      · have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ hcp)
        have h8 : ‖c.at' x / z‖ = 1 := by rw [norm_div, hz, div_self (norm_ne_zero_iff.2 hz0)]
        refine ⟨partner x, 𝒟.pt (partner x) (c.at' x / z), Or.inr ⟨h0, rfl⟩,
          pt_mem_dom_ext hc hd hU (h8 ▸ hl) fun _ => ?_, pt_mem_cdisk h8.le h8.le,
          congrArg ψ.φ (neckInv_of_lt_one h0 (hz ▸ c.norm_lt x)).symm⟩
        rw [h8]; exact c.norm_lt _
    · rintro ⟨x', p, (rfl | ⟨-, rfl⟩), hp, hpx, rfl⟩
      · have h8 := (mem_dom_iff hpx).1 hp h0
        exact ⟨𝒟.chart x' p, ⟨h8.le, hpx.2⟩, congrArg ψ.φ ((neckInv_of_lt h8).trans
          (congrArg (𝒟.proj c) (pt_chart hpx.1)))⟩
      · have h8 := (mem_dom_iff hpx).1 hp (by rwa [c.at_partner])
        rw [c.at_partner] at h8
        have h9 : 0 < ‖𝒟.chart (partner x) p‖ := hcp.trans h8
        have h10 : 𝒟.chart (partner x) p ≠ 0 := norm_pos_iff.1 h9
        have h11 : ‖c.at' x / 𝒟.chart (partner x) p‖ < 1 := by rw [norm_div, div_lt_one h9]; exact h8
        refine ⟨c.at' x / 𝒟.chart (partner x) p, ⟨?_, h11.le⟩, congrArg ψ.φ ((neckInv_of_lt_one h0 h11).trans
          (congrArg (𝒟.proj c) ?_))⟩
        · rw [norm_div, le_div_iff₀ h9]
          exact mul_le_of_le_one_right hcp.le hpx.2
        · rw [div_div_cancel₀ h0]; exact pt_chart hpx.1

/-- Different necks have disjoint images. -/
lemma neck_disjoint {p q : X.S} {x' y' : nodalPts X} (hxy : ∀ z, InNeck c x z → ¬ InNeck c y z)
    (hx : InNeck c x x') (hy : InNeck c y y') (hp : p ∈ 𝒟.dom c) (hq : q ∈ 𝒟.dom c) (hpx : p ∈ 𝒟.cdisk x' 1)
    (hqy : q ∈ 𝒟.cdisk y' 1) : 𝒟.proj c p ≠ 𝒟.proj c q := fun h => by
  rcases (proj_eq_iff hp hq).1 h with rfl | ⟨z, h1, h2, h3, -⟩
  · obtain rfl := eq_of_mem hpx hqy
    exact hxy _ hx hy
  · obtain rfl := eq_of_mem hpx (disk_subset_cdisk _ _ h2)
    obtain rfl := eq_of_mem hqy (disk_subset_cdisk _ _ h3)
    refine hxy _ ?_ hy
    rcases hx with rfl | ⟨h4, rfl⟩
    · exact Or.inr ⟨h1, rfl⟩
    · exact Or.inl (partner_partner x)

/-- **Smooth charts which contain the closed discs and the closed necks**, and are holomorphic on the open parts. -/
theorem exists_closed_neck_charts (𝒟 : SmallDiskStructure X) {c₀ : PlumbingPar X}
    {k₀ : AlmostComplexStructure E2 X.S} (hk₀ : 𝒟.AgreesOn k₀) (ψ : (𝒟.glueC c₀ k₀ hk₀).Iso Y) :
    ∃ (ι : Type) (_ : Finite ι) (φ : ι → OpenPartialHomeomorph Y.S ℂ) (C C₀ : ι → Set Y.S),
      (∀ i, SmoothChart (φ i)) ∧ (∀ i, IsCompact (C i)) ∧ (∀ i, C i ⊆ (φ i).source) ∧
      (∀ i, IsOpen (C₀ i)) ∧ (∀ i, C₀ i ⊆ C i) ∧ (∀ i, C i ⊆ closure (C₀ i)) ∧
      (∀ i, ∀ y ∈ C₀ i, ∀ v, dC (φ i) y (Y.j.J y v) = Complex.I * dC (φ i) y v) ∧
      (∀ i i', i ≠ i' → Disjoint (C i) (C i')) ∧
      ∀ x, ∀ p ∈ 𝒟.dom c₀, p ∈ 𝒟.cdisk x 1 → ∃ i, ψ.φ (𝒟.proj c₀ p) ∈ C i := by
  choose φ C C₀ h1 h2 h3 h4 h5 h6 h7 h8 using exists_closed_neck_chart (c := c₀) hk₀ ψ
  let P : {x : nodalPts X // c₀.at' x = 0} ⊕ Frozen c₀ → nodalPts X := Sum.elim Subtype.val Frozen.pt
  have hP : ∀ i i', i ≠ i' → ∀ z, InNeck c₀ (P i) z → ¬ InNeck c₀ (P i') z := by
    -- the parameter and the pair of a nodal point of a neck
    have a1 : ∀ x z, InNeck c₀ x z → nodeOf z = nodeOf x := fun x z h => by
      rcases h with rfl | ⟨-, rfl⟩
      · rfl
      · exact (nodeOf_eq_iff.2 (Or.inr rfl)).symm
    have a2 : ∀ x z, InNeck c₀ x z → c₀.at' z = c₀.at' x := fun x z h => congrArg c₀.1 (a1 x z h)
    rintro (i | i) (i' | i') hii z hz hz'
    · rcases hz with hz | hz
      · rcases hz' with hz' | hz'
        · exact hii (congrArg Sum.inl (Subtype.ext (hz.symm.trans hz')))
        · exact hz'.1 i'.2
      · exact hz.1 i.2
    · exact i'.ne ((a2 _ _ hz').symm.trans ((a2 _ _ hz).trans i.2))
    · exact i.ne ((a2 _ _ hz).symm.trans ((a2 _ _ hz').trans i'.2))
    · exact hii (congrArg Sum.inr (Subtype.ext (i.nodeOf_pt.symm.trans ((a1 _ _ hz).symm.trans
        ((a1 _ _ hz').trans i'.nodeOf_pt)))))
  refine ⟨_, inferInstance, fun i => φ (P i), fun i => C (P i), fun i => C₀ (P i), fun i => h1 _, fun i => h2 _,
    fun i => h3 _, fun i => h4 _, fun i => h5 _, fun i => h6 _, fun i => h7 _, fun i i' hii => ?_, fun x p hp hx => ?_⟩
  · refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨x', p, b1, b2, b3, b4⟩ := (h8 _ y).1 hy
    obtain ⟨y', q, d1, d2, d3, d4⟩ := (h8 _ y).1 hy'
    exact neck_disjoint (hP i i' hii) b1 d1 b2 d2 b3 d3 (ψ.φ.injective (b4.trans d4.symm))
  · by_cases h0 : c₀.at' x = 0
    · exact ⟨Sum.inl ⟨x, h0⟩, (h8 _ _).2 ⟨x, p, Or.inl rfl, hp, hx, rfl⟩⟩
    · let e : Frozen c₀ := ⟨nodeOf x, h0⟩
      refine ⟨Sum.inr e, (h8 _ _).2 ⟨x, p, ?_, hp, hx, rfl⟩⟩
      rcases nodeOf_eq_iff.1 e.nodeOf_pt with h | h
      · exact Or.inl h
      · exact Or.inr ⟨e.ne, h⟩

end GWMemoir.General
