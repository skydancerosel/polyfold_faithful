import SFT.Orientation.RetrPathCommon
import SFT.Orientation.NeckChartStab
import SFT.Orientation.GluedCentre

/-!
# The points of a chart for a family of gluing parameters

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Sections 13.5, 15.1–15.5, 18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.6.

Let `w : κ → (r, a)` be a family of positive gluing parameters, and let `t` tend to `0` in the sense that `w t → 0`. The glued maps of the centre are the points `P(w_t, v₀)` of the chart.

* **`FaceChart.exists_cenCoord_family`**: the coordinates `v_t` of these points around the centre, in the level `2`. They are smooth, tend to `0`, and are in the set `rayPts` of the chart.
* `ChartData.pairGl_retr_cen`: the retraction does not change the gluing parameters of the pairs.
* `FaceChart.gVel_centre_of_tot`: where the field `E_n + h` vanishes, the derivative of the glued maps is the derivative of this field.
* **`FaceChart.eventually_cenFacts`**: for all small `t` the point `P(w_t, v₀)` has the gluing parameters of the family, `r_l ≠ 0` for all `l`, the map of the centre off the discs, and at the points off the necks the derivative of the glued maps is the derivative of the field `E_n + h`.

The proofs are ours.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient tanMap)
open SFT.RetractBundle (trRetr)

noncomputable section

namespace SFT

open Perturbation BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ}

/-- **The retraction does not change the gluing parameters of the pairs.** -/
theorem ChartData.pairGl_retr_cen (w : GlPar X) (j : Pr X.B) : pairGl (X.retr.toFun (cenP X w)).1 j = pairGl (cenX X w) j := by
  rw [retr_cen, pairGl_eq, pairGl_eq]
  exact glPar_tgt _ _

variable {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰)

/-- **The coordinates of the glued maps of a family.** For a family `w` of positive parameters there are points `v_t` in the level `2` which tend to `0` for `w t → 0`. For all small `t` the point `v_t` is smooth, it is in `rayPts` of the domain of the chart, `kcen + v_t` is in the retract, the parameter of the chart at `v_t` is `P(w_t, v₀)`, and `kcen + v_t` are the coordinates of `P(w_t, v₀)`. -/
theorem FaceChart.exists_cenCoord_family (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) {κ : Type*} {w : κ → GlPar X} (hw : ∀ t, (w t).Pos) :
    ∃ v : κ → (KSrc X 𝒜 h) 2, Tendsto v (comap w (𝓝 0)) (𝓝 0) ∧
      (∀ᶠ t in comap w (𝓝 0), (KSrc X 𝒜 h).toBase 2 (v t) ∈ (KSrc X 𝒜 h).smooth) ∧
      (∀ᶠ t in comap w (𝓝 0), (KSrc X 𝒜 h).incl 1 (v t) ∈ rayPts (trU Fch.r)) ∧
      (∀ᶠ t in comap w (𝓝 0), kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 ((KSrc X 𝒜 h).incl 1 (v t)) ∈ Fch.r.retract) ∧
      (∀ᶠ t in comap w (𝓝 0), Fch.par ((KSrc X 𝒜 h).toBase 1 ((KSrc X 𝒜 h).incl 1 (v t))) = X.retr.toFun (cenP X (w t))) ∧
      ∀ᶠ t in comap w (𝓝 0), projK (C.inv (X.retr.toFun (cenP X (w t)))) = kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 2 (v t) := by
  have hrel := (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen
  have h0 : (0 : (KSrc X 𝒜 h) 0) ∈ trU Fch.r := by
    change kcen X 𝒜 h + 0 ∈ Fch.r.U
    rw [add_zero]; exact Fch.r.retract_subset Fch.cen_mem
  obtain ⟨y, h1, -, h2⟩ := Fch.exists_cenCoord hB hrel h0
  have hT : Tendsto w (comap w (𝓝 0)) (𝓝[{w | ∀ m, 0 ≤ w.1 m}] 0) := tendsto_nhdsWithin_iff.2 ⟨tendsto_comap, Eventually.of_forall fun t m => ((hw t).1 m).le⟩
  have h3 := hT.eventually h2
  exact ⟨fun t => y (w t), h1.comp hT, h3.mono fun t k => k.2.2.2.1, h3.mono fun t k => k.2.2.2.2.2.2 (hw t), h3.mono fun t k => k.2.2.2.2.1, h3.mono fun t k => k.2.2.2.2.2.1, h3.mono fun t k => k.2.2.1⟩

/-- **Where the field `E_n + h` vanishes, the derivative of the glued maps off the necks is the derivative of this field**, without a further factor. -/
theorem FaceChart.gVel_centre_of_tot {v : (KSrc X 𝒜 h) 1} (hv : (KSrc X 𝒜 h).toBase 1 v ∈ trU Fch.r) {ρ₀ ρ₁ : ℝ} (h𝒰 : ∀ p ∈ 𝒰 ∩ kquad X 𝒜 h, C.T.IsSmall X.hβ C.M ρ₀ ρ₁ (inclK (kfix C p)).1) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts)
    (hl : IsLow X (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) y) (h0 : SecSp.tot C.D (secO (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v))) y = 0) {q : (KSrc X 𝒜 h) 0} (hq : IsEq q) :
    gVel X (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) (velL Fch v q) (ChartData.pr (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) y) = dTot C (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v)) y (retL Fch v q) := by
  have hyp : y ∉ X.B.punct := fun h => hy ((mem_pts_iff X.hB).2 (Or.inl h))
  rw [Fch.gVel_low₀ hv h𝒰 hy hl hq, h0]
  obtain ⟨e, he⟩ := totD_tan C hyp (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v)) (retL Fch v q)
  rw [dTot_apply, show totD C (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v)) (retL Fch v q) y = ((totD C (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v)) (retL Fch v q) y).1, tanMap E (emC X.L) (X.B.u y) e) from Prod.ext rfl he]
  exact C.S.fderiv_map y _ e

/-- **The facts about the chart at the glued maps of a family.** Let `w` be a family of positive parameters, `𝒢` glued maps with these parameters, and let the chart have the two properties of `exists_faceChart_centre` which are used in `exists_glued_chart_read` (`h𝒰`, `hc`). Let `v_t` be points with `F(r(kcen + v_t)) = P(w_t, v₀)`. For all small `t` and all `p = P(w_t, v₀)` the four statements hold. -/
theorem FaceChart.eventually_cenFacts {κ : Type} {w : κ → GlPar X} {𝒢 : GluedMaps (agrees_cen X) κ} (hw : ∀ t, (w t).Pos ∧ 𝒢.x t = cenX X (w t)) {ρ₀ ρ₁ : ℝ} (h𝒰 : ∀ p ∈ 𝒰 ∩ kquad X 𝒜 h, C.T.IsSmall X.hβ C.M ρ₀ ρ₁ (inclK (kfix C p)).1)
    (hc : ∀ {v : (KSrc X 𝒜 h) 1}, (KSrc X 𝒜 h).toBase 1 v ∈ trU Fch.r → ∀ {w' : GlPar X}, cenP X w' ∈ X.retr.U → Fch.par ((KSrc X 𝒜 h).toBase 1 v) = X.retr.toFun (cenP X w') →
      ∀ {y : X.Srf.S}, y ∉ (endSystem δ X.hB).pts → IsLow X (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) y → SecSp.tot C.D (secO (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v))) y = 0)
    {v : κ → (KSrc X 𝒜 h) 1} (hv : ∀ᶠ t in comap w (𝓝 0), kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v t) ∈ Fch.r.retract) (hp : ∀ᶠ t in comap w (𝓝 0), Fch.par ((KSrc X 𝒜 h).toBase 1 (v t)) = X.retr.toFun (cenP X (w t))) :
    ∀ᶠ t in comap w (𝓝 0), ∀ {p : X.Sp 0}, p = X.retr.toFun (cenP X (w t)) →
      (∀ j, pairGl p.1 j = pairGl (𝒢.x t) j) ∧ (∀ l, p.1.1 l ≠ 0) ∧ (∀ z, Perturbation.Change.OffDiscs X z → z ∉ X.B.punct → uOf p z = uOf X.center z) ∧
      ∀ {z}, z ∉ (endSystem δ X.hB).pts → IsLow X (Fch.par ((KSrc X 𝒜 h).toBase 1 (v t))) z → ∀ {q}, IsEq q →
        gVel X (Fch.par ((KSrc X 𝒜 h).toBase 1 (v t))) (velL Fch (v t) q) (ChartData.pr (Fch.par ((KSrc X 𝒜 h).toBase 1 (v t))) z) = dTot C (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v t))) z (retL Fch (v t) q) := by
  have h1 : ∀ᶠ t in comap w (𝓝 0), cenP X (w t) ∈ X.retr.U := (tendsto_comap.eventually (eventually_cenP X)).mono fun t h2 => h2 fun m => ((hw t).1.1 m).le
  filter_upwards [hv, hp, h1] with t k1 k2 k3
  rintro p rfl
  have hU : (KSrc X 𝒜 h).toBase 1 (v t) ∈ trU Fch.r := Fch.r.retract_subset k1
  refine ⟨fun j => (pairGl_retr_cen (w t) j).trans (by rw [(hw t).2]), fun l => ?_, fun z => uOf_retr_cen (w t), fun {z} hz hl {q} hq => Fch.gVel_centre_of_tot hU h𝒰 hz hl (hc hU k3 k2 hz hl) hq⟩
  rw [retr_cen]; exact ((hw t).1.1 l).ne'

end SFT
