import SFT.Building.PubBuilding

/-!
# The area of a holomorphic map with asymptotics at the punctures

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Section 5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Definition 4.1.4.

* `eq_reeb_of_om_eq_zero`: `ω(v, J̃ v) = 0` only for multiples of the Reeb vector field.
* `integrable_of_pubEnd`: `u^*ω` is integrable if the asymptotics `PubEnd` hold at the punctures.
* **`BuildingData.area_pos`**: the area of a component is positive if `u^*ω` is not zero at one of its points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

theorem eq_reeb_of_om_eq_zero (J : H.CompatibleJ) (q : Q) {v : E} {r : ℝ} (h : H.om q ![v, r • H.reeb q + J.J q v] = 0) : v = H.lam q ![v] • H.reeb q := by
  have h1 : v - H.lam q ![v] • H.reeb q ∈ H.xi q := H.sub_mem_xi q v
  have h2 : J.J q v = J.J q (v - H.lam q ![v] • H.reeb q) := by rw [map_sub, map_smul, J.reeb, smul_zero, sub_zero]
  have h3 : ∀ x y : E, H.om q ![x, y] = twoL E (H.om q) x y := fun x y => (twoL_apply _ _ _).symm
  have h4 : ∀ y, twoL E (H.om q) (H.reeb q) y = 0 := fun y => (twoL_apply _ _ _).trans (H.om_reeb q y)
  have h5 : ∀ x, twoL E (H.om q) x (H.reeb q) = 0 := fun x => (twoL_apply _ _ _).trans (H.om_reeb' q x)
  by_contra hne
  have h7 : v - H.lam q ![v] • H.reeb q ≠ 0 := sub_ne_zero.2 hne
  refine (J.pos q _ h1 h7).ne' ?_
  rw [h3, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, h4, smul_zero, sub_zero, ← h2]
  rw [h3, map_add, map_smul, h5, smul_zero, zero_add] at h
  exact h

variable {X : NodedSurface} {B : BuildingData H X}

/-- **`u^*ω` is integrable** if the asymptotics hold at the punctures and the periodic orbits are non-degenerate. -/
theorem integrable_of_pubEnd [CompactSpace Q] (J : H.CompatibleJ) (hn : 2 ≤ n) (hnd : H.IsNondegenerate) (hfin : B.punct.Finite) (hhol : ∀ x ∉ B.punct, CylHol J.Jtilde X.j B.a B.u x)
    (hend : ∀ z ∈ B.punct, ∃ (β : Bool) (P : PeriodicOrbit E Q), IsReebOrbit H P ∧ PubEnd X H β P B.a B.u z) : X.Integrable (pullOm H.om B.u) := by
  refine integrable_of_densBd fun {_} y => ?_
  by_cases hy : y ∈ B.punct
  · obtain ⟨β, P, hP, hE⟩ := hend y hy
    obtain ⟨d, hd, hd'⟩ := exists_admissibleWeight (J := J) hP (hnd P hP) (by positivity : 0 < 2 * Real.pi)
    have h1 : (B.punct \ {y}).Finite := hfin.subset sdiff_subset
    have h2 : ∀ᶠ z in 𝓝 y, z ∉ B.punct \ {y} := h1.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    have h3 : ∀ᶠ z in 𝓝[≠] y, CylHol J.Jtilde X.j B.a B.u z := by
      filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz'
      exact hhol z fun h3 => hz ⟨h3, hz'⟩
    exact NodedSurface.densBd_end H.smooth_om (isEndSign_sgn β) (le_refl 3) hd'.1 (h3.mono fun z hz => hz.smooth_a.continuousAt) (h3.mono fun z hz => hz.smooth_u.of_le (by simp)) (hE.hasEnd hn hP h3 hd' hd)
  · exact NodedSurface.densBd_smooth H.smooth_om ((hhol y hy).smooth_u.of_le (by simp))

namespace BuildingData

/-- **The area of a component is positive** if `u^*ω` is not zero at one of its points. -/
theorem area_pos (hfin : B.punct.Finite) (hhol : ∀ x ∉ B.punct, CylHol J.Jtilde X.j B.a B.u x) (hint : X.Integrable (pullOm H.om B.u)) {x z : X.S} (hz : z ∈ connectedComponent x) (hzp : z ∉ B.punct) {v : E2}
    (hv : pullOm H.om B.u z v (X.j.J z v) ≠ 0) : 0 < B.area x := by
  classical
  have hne : Nonempty X.S := ⟨x⟩
  have hloc : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have hpos : ∀ z ∉ B.punct, ∀ v, 0 ≤ pullOm H.om B.u z v (X.j.J z v) := fun z hz v => om_nonneg_of_hol ((hhol z hz).holo v)
  have h0 : 0 ≤ B.area x := by
    obtain ⟨ρ, s, -, -, hsum⟩ := p1na_surfaceIntegral_eq_sum X.conn
    have e : B.area x = ∑ i ∈ s, X.conn.chartIntegral i fun y => ρ i y • (connectedComponent x).indicator (pullOm H.om B.u) y := hsum _
    rw [e]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [NodalSurface.chartIntegral_eq_areaDens]
    refine integral_nonneg_of_ae ?_
    have e2 : (fun y => ρ i y • (connectedComponent x).indicator (pullOm H.om B.u) y) = fun y => (ρ i y * (connectedComponent x).indicator (fun _ => (1 : ℝ)) y) • pullOm H.om B.u y := funext fun y => by
      by_cases hy : y ∈ connectedComponent x
      · have e3 : (connectedComponent x).indicator (pullOm H.om B.u) y = pullOm H.om B.u y := indicator_of_mem hy _
        have e4 : (connectedComponent x).indicator (fun _ => (1 : ℝ)) y = 1 := indicator_of_mem hy _
        rw [e3, e4, mul_one]
      · have e3 : (connectedComponent x).indicator (pullOm H.om B.u) y = 0 := indicator_of_notMem hy _
        have e4 : (connectedComponent x).indicator (fun _ => (1 : ℝ)) y = 0 := indicator_of_notMem hy _
        rw [e3, e4, mul_zero, smul_zero, zero_smul]
    rw [e2]
    exact ae_dens_nonneg (X := X.conn) hfin hpos fun y => mul_nonneg (ρ.nonneg i y) (indicator_nonneg (fun _ _ => zero_le_one) y)
  refine lt_of_le_of_ne h0 fun h => hv ?_
  exact om_eq_zero_of_integral (X := X.conn) H.smooth_om hfin (isClopen_connectedComponent (x := x)) (hint hne) (fun z _ hz => (hhol z hz).smooth_u.of_le (by simp)) (fun z _ hz => hpos z hz) h.symm z hz hzp v

end BuildingData

end SFT
