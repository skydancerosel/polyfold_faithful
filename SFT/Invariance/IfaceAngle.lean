import SFT.Lift.ChartMarkers
import SFT.Building.LimitAnglesGlue
import SFT.Invariance.JoinFloors

/-!
# Interface pairs and angles of the buildings near the centre, for `r = 0`

Eliashberg–Givental–Hofer, Introduction to Symplectic Field Theory (math/0010059), 1.6–1.8; Fish–Hofer, Lectures on Polyfolds and Symplectic Field Theory (arXiv 1808.07147), Lectures 8.1 and 14.

Let `p` be a point of a chart with `r = 0`; no interface of the building at the centre is glued.

* **`ChartData.glued_isIface_iff`**: the interface pairs of the building over `p` are the images of the interface pairs of the building at the centre.
* **`ChartData.mem_angle_glued`**: two rays belong to the angle at such a pair if and only if the product of their directions in the coordinates is a positive multiple of `e^{-2πiϑ}`, `ϑ` the parameter of `p` at the pair.
* **`ChartData.phaseAt_retr`**: the retraction of the chart does not change the phases at the free punctures.
* **`ChartData.noCylPart_glued`**: if the building at the centre has no connected part of trivial cylinders, neither has the building over `p`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

local notation "S¹" => AddCircle (1 : ℝ)

open SmallDiskStructure BuildingDisks NodedSurface ChartData Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable {X : ChartData δ}

theorem glueDom_mem {p : X.Sp 0} (hp : p ∈ X.O) : p.1 ∈ glueDom X.hB := mem_glueDom hp

/-- The gluing parameter at an interface pair with `r = 0` is `0`. -/
theorem gluePar_iface {p : X.Sp 0} (hp : p ∈ X.O) {x x' : (NodedSurface.sigma X.Y).S} (h : X.B.IsIface x x') (h0 : p.1.1 (ifaceIdx X.hB ⟨(x, x'), h⟩) = 0) : (gluePar p.1).at' x = 0 := by
  rw [gluePar_at_nodes (mem_glueDom hp) h.1]
  exact (congrArg gluingConst ((glPar_iface_eq_zero_iff (mem_glueDom hp) ⟨(x, x'), h⟩).2 h0)).trans gluingConst_zero

/-- The punctures lie in the part of the surface which is not changed, if `r = 0`. -/
theorem punct_mem_core {p : X.Sp 0} (hp : p ∈ X.O) (hr : ∀ m, p.1.1 m = 0) {x : (NodedSurface.sigma X.Y).S} (hx : x ∈ X.B.punct) : x ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1) := by
  rcases hx with (hx | ⟨x', hx⟩) | (hx | ⟨x', hx⟩)
  · exact free_mem_core p (Or.inr hx)
  · exact (BuildingData.mem_core_of_nodes hx.1 (gluePar_iface hp hx (hr _))).1
  · exact free_mem_core p (Or.inl (Or.inl hx))
  · exact (BuildingData.mem_core_of_nodes hx.1 (gluePar_iface hp hx (hr _))).2

theorem pr_inj {p : X.Sp 0} {x x' : (NodedSurface.sigma X.Y).S} (hx : x ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1)) (hx' : x' ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1)) (h : pr p x = pr p x') : x = x' := MultiDisks.injOn_core (X.𝓕.agrees_parO p) hx hx' h

/-- **The interface pairs with `r = 0`** are the interface pairs of the glued building. -/
theorem glued_isIface_iff {p : X.Sp 0} (hp : p ∈ X.O) (hr : ∀ m, p.1.1 m = 0) {x x' : (NodedSurface.sigma X.Y).S} (hx : x ∈ X.B.punct) (hx' : x' ∈ X.B.punct) :
    (glued p hp).data.IsIface (pr p x) (pr p x') ↔ X.B.IsIface x x' := by
  refine ((isShape_withAngles X.𝓕.𝔅 p.1.2.2).glue_isIface (X.𝓕.agrees_parO p) (admissible_withAngles (mem_glueDom hp))).trans ⟨?_, fun h => ⟨x, x', h, gluePar_iface hp h (hr _), rfl, rfl⟩⟩
  rintro ⟨z, z', hz, h0, e1, e2⟩
  obtain ⟨c1, c2⟩ := BuildingData.mem_core_of_nodes (𝒟 := X.𝓕.𝔅.𝒟) (a := gluePar p.1) hz.1 h0
  obtain rfl := pr_inj c1 (punct_mem_core hp hr hx) e1
  obtain rfl := pr_inj c2 (punct_mem_core hp hr hx') e2
  exact hz

/-- **The angle of the glued building** at an interface pair with `r = 0`: `[w₁]`, `[w₂]` belong to it if the product of the directions is `e^{-2πiϑ}`, `ϑ` the parameter of `p`. -/
theorem mem_angle_glued {p : X.Sp 0} (hp : p ∈ X.O) (hr : ∀ m, p.1.1 m = 0) (z : IfacePair X.B) (w₁ w₂ : E2) :
    (prD p z.1.1 w₁, prD p z.1.2 w₂) ∈ (glued p hp).data.angle (pr p z.1.1) (pr p z.1.2) ↔
      ∃ r : ℝ, 0 < r ∧ (NodedSurface.sigma X.Y).dφ (X.𝓕.𝔅.chart z.1.1) z.1.1 w₁ * (NodedSurface.sigma X.Y).dφ (X.𝓕.𝔅.chart z.1.2) z.1.2 w₂ = r * Complex.exp (-2 * Real.pi * ((ZSp.par p.1.2.2).1 z).2.2.2 * Complex.I) := by
  have h0 := gluePar_iface hp z.2 (hr _)
  obtain ⟨c1, c2⟩ := BuildingData.mem_core_of_nodes (𝒟 := X.𝓕.𝔅.𝒟) (a := gluePar p.1) z.2.1 h0
  refine Iff.trans ?_ ((mem_angleOf δ (𝔅 := X.𝓕.𝔅) (hB := X.hB) (v := p.1.2.2) (z := z.1.1) (z' := z.1.2) (w := (w₁, w₂))).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨z.2, h⟩⟩)
  constructor
  · rintro ⟨x, x', hx, hx0, e1, e2, ⟨a, b⟩, hw, e3⟩
    obtain ⟨d1, d2⟩ := BuildingData.mem_core_of_nodes (𝒟 := X.𝓕.𝔅.𝒟) (a := gluePar p.1) hx.1 hx0
    obtain rfl := pr_inj d1 c1 e1
    obtain rfl := pr_inj d2 c2 e2
    obtain ⟨e4, e5⟩ := Prod.ext_iff.1 e3
    have e6 : a = w₁ := (MultiDisks.D_bijective (X.𝓕.agrees_parO p) (MultiDisks.core_subset_dom c1)).1 e4
    have e7 : b = w₂ := (MultiDisks.D_bijective (X.𝓕.agrees_parO p) (MultiDisks.core_subset_dom c2)).1 e5
    rw [← e6, ← e7]
    exact hw
  · exact fun h => ⟨_, _, z.2, h0, rfl, rfl, _, h, rfl⟩

/-- **The retraction does not change the phases at the free punctures.** -/
theorem phaseAt_retr (z : FreePunct X.B) (p : X.Sp 0) : X.phaseAt z (X.retr p) = X.phaseAt z p := by
  let p₁ := (X.𝓕.sRet (L := X.L) X.hB X.A X.lam p).1
  have h0 : ZSp.par p₁.2.2 = shiftPar X.hB (X.lam - anchorLevel X.𝓕.𝔅 X.L X.hB X.A p.1.2.2) (ZSp.par p.1.2.2) := ZSp.par_mk _ _
  have h1 := par_tauV X.hβ X.𝓕.𝔅 X.L X.hB p₁
  have h2 := par_pushV X.𝓕.𝔅 X.R X.hB (tauV X.hβ X.𝓕.𝔅 X.L X.hB p₁)
  have h3 := par_tauV X.hβ X.𝓕.𝔅 X.L X.hB (pushG X.𝓕.𝔅 X.R X.hB (tau X.hβ X.𝓕.𝔅 X.L X.hB p₁))
  have e1 := congrArg (fun m : NPar X.B => (m.2 z).2) h1
  have e2 := congrArg (fun m : NPar X.B => (m.2 z).2) h2
  have e3 := congrArg (fun m : NPar X.B => (m.2 z).2) h3
  have e0 := congrArg (fun m : NPar X.B => (m.2 z).2) h0
  exact e3.trans (e2.trans (e1.trans e0))

/-- **No connected part of trivial cylinders appears** near the centre of a chart for `r = 0`. -/
theorem noCylPart_glued [CompactSpace Q] (h : NoCylPart (_root_.SFT.bld X.hB)) {p : X.Sp 0} (hp : p ∈ X.O) (hr : ∀ m, p.1.1 m = 0) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (X.glued p hp).data.u) : NoCylPart (X.glued p hp) := by
  rintro W hW hn ⟨ζ, hζ⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨W₀, hW₀, h1⟩ := exists_clopen_lift (X.𝓕.agrees_parO p) hW
  have h2 := (ChartData.trivial_iff_glued hp ha hW₀ hW h1).1 hcon
  obtain ⟨y, hy, rfl⟩ := X.exists_pr p ζ
  obtain ⟨x, hx, h3⟩ := h W₀ hW₀ (fun z z' hz hz' => by
    have h0 : (gluePar p.1).at' z = 0 := by
      rw [gluePar_at_nodes (mem_glueDom hp) hz]
      have h4 := hatPar_cyl (i := ⟨_, hz⟩) (mem_glueDom hp) hr (Sym2.mem_mk_left _ _) (h2 z hz')
      change glPar p.1 _ = 0 at h4
      rw [h4, gluingConst_zero]
    obtain ⟨c1, c2⟩ := BuildingData.mem_core_of_nodes (𝒟 := X.𝓕.𝔅.𝒟) (a := gluePar p.1) hz h0
    exact (h1 z' (MultiDisks.core_subset_dom c2)).1 (hn _ _ ((MultiDisks.mem_nodes_glued (X.𝓕.agrees_parO p)).2 ⟨z, z', hz, h0, rfl, rfl⟩) ((h1 z (MultiDisks.core_subset_dom c1)).2 hz'))) ⟨y, (h1 y hy).1 hζ⟩
  exact h3 (h2 x hx)


end ChartData

end SFT
