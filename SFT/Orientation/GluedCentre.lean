import SFT.Orientation.NeckBuildingFamily
import SFT.Orientation.BreakValues

/-!
# The maps at the points of a chart with the sections of the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.4.

Let `v₀` be the sections of the centre of a chart `X`. The point `(r, a, v₀)` is in general not a point of the chart; the point of the chart which belongs to it is its image `P(r, a, v₀)` under the retraction.

* **`ChartData.uOf_retr_cen`**: at the points off the discs the map of `P(r, a, v₀)` is that of the centre.
* **`ChartData.eventually_retr_cen`**: for small `(r, a)` with `r ≥ 0` this point lies in the chart and near the centre and has the gluing parameters `(r, a)`. `ChartData.exists_retr_cen`: such points with all parameters positive exist in every neighbourhood of the centre.
* `ChartData.exists_cylinder_of_member`: if a point `p` of the chart has the sections `v₀` themselves and the gluing parameter at an interface pair is positive, then the map of the building at the centre is equal to a cylinder over the periodic orbit near the puncture. So for other buildings there are no such points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm SFT.Glue
open GWMemoir.Neck (glLength glTwist IsCutoff expProfile)

noncomputable section

namespace SFT.ChartData

open EndSystem EndBundle SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation SFT.Filler SFT.Orientation BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {X : ChartData δ}

/-- The points off the discs are not in the discs of the pairs. -/
theorem notMem_disc_of_offDiscs {x : (NodedSurface.sigma X.Y).S} (hx : Change.OffDiscs X x) (q : (IfacePair X.B ⊕ FloorNode X.B) × Bool) : x ∉ X.𝓕.𝔅.disc (pairPt (B := X.B) q) := fun h => by
  obtain ⟨j, b⟩ := q
  have h1 : pairPt (B := X.B) (j, b) ∈ (NodedSurface.sigma X.Y).nodalPts := ⟨_, pairPt_nodes' j b, Sym2.mem_mk_left _ _⟩
  obtain ⟨c, y, h2⟩ : ∃ (c : X.I) (y : nodalPts (X.Y c)), pairPt (B := X.B) (j, b) = ⟨c, y.1⟩ := ⟨_, ⟨_, mem_nodalPts_sigma.1 h1⟩, rfl⟩
  rw [h2, disc_eq (hB := X.hB)] at h
  obtain ⟨p, hp, rfl⟩ := h
  exact hx (show p ∈ (X.𝓕.S.G c).𝒟.union from SmallDiskStructure.mem_union.2 ⟨y, X.𝓕.discs c ▸ hp⟩)

/-- **The map of `P(r, a, v₀)` at the points off the discs** is the map of the centre. -/
theorem uOf_retr_cen (w : GlPar X) {x : (NodedSurface.sigma X.Y).S} (hx : Change.OffDiscs X x) (hxp : x ∉ X.B.punct) : uOf (X.retr.toFun (cenP X w)) x = uOf X.center x := by
  have hd := notMem_disc_of_offDiscs hx
  have h0 : mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ x = (X.B.a x, X.L.emb (X.B.u x)) := X.h₀.1 x hxp
  have h1 : uOf (X.retr.toFun (cenP X w)) x = mapOf δ X.𝓕.𝔅 X.L X.hB (tgt X.hβ X.𝓕.𝔅 X.R X.hB (cenX X w)).2.2 x := by rw [retr_cen]; rfl
  refine h1.trans ((mapOf_tau_off hd).trans ((mapOf_pushV X.𝓕.𝔅 X.R X.hB _ hxp).trans ?_))
  have h2 : mapOf δ X.𝓕.𝔅 X.L X.hB (tau X.hβ X.𝓕.𝔅 X.L X.hB (cenX X w)).2.2 x = (X.B.a x, X.L.emb (X.B.u x)) := (mapOf_tau_off hd).trans h0
  have h3 : X.R.toFun (X.L.emb (X.B.u x)) = X.L.emb (X.B.u x) := X.R.apply_of_mem ⟨X.B.u x, rfl⟩
  rw [h2]
  have h4 : ((X.B.a x, X.R.toFun (X.L.emb (X.B.u x))) : ℝ × RN X.N) = (X.B.a x, X.L.emb (X.B.u x)) := congrArg (Prod.mk _) h3
  exact h4.trans h0.symm

/-- **The points of the chart with the sections `v₀`.** If `p` is a point of the chart with the sections of the centre and `r > 0` at the pair `z`, then the map of the centre is a cylinder over the periodic orbit in a neighbourhood of the puncture `z⁺`. -/
theorem exists_cylinder_of_member {p : X.Sp 0} (hp : p ∈ X.O) (hv : p.1.2.2 = X.v₀) (z : IfacePair X.B) (hr : p.1.1 (ifaceIdx X.hB z) ≠ 0) :
    ∃ c m R : ℝ, ∀ q : ℝ × ℝ, R ≤ q.1 → (X.B.a ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart z.1.1) q), X.L.emb (X.B.u ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart z.1.1) q))) =
      stdEnd (loopR (X.L.emb ∘ X.L.γ z.1.1)) (perOf X.B z.1.1) (covOf X.B z.1.1) c m q := by
  have h1 := (mem_O_iff.1 hp).1.2.1.1
  have ht := tgt_eq hp
  have h2 : tau X.hβ X.𝓕.𝔅 X.L X.hB p.1 = p.1 := (congrArg _ ht.symm).trans ((tau_tgt h1).trans ht)
  have hx := h1.1
  have h3 : ifaceH X.𝓕.𝔅 X.L X.hB z p.1.2.2 = (ifOut X.hβ X.𝓕.𝔅 X.L X.hB z p.1).2 := (congrArg (fun y : (GSp δ X.hB X.N) 0 => ifaceH X.𝓕.𝔅 X.L X.hB z y.2.2) h2).symm.trans (ifaceH_tau hx z)
  have h0 := (hx.2 (ifaceIdx X.hB z)).lt_of_ne' hr
  obtain ⟨ha0, -⟩ := coreGl_adapted (ifaceOrb δ X.L X.hB z).T_pos h0 (mem_corePar hx z)
  refine ⟨((ZSp.par p.1.2.2).1 z).1, ((ZSp.par p.1.2.2).1 z).2.2.1, max 0 (glLength (parGl (ifaceOrb δ X.L X.hB z).T (p.1.1 (ifaceIdx X.hB z), ifPar X.hB z p.1.2.2)) / 2 + 3), fun q hq => ?_⟩
  have hq0 : 0 ≤ q.1 := (le_max_left _ _).trans hq
  have hq1 := (le_max_right _ _).trans hq
  have hne : (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart z.1.1) q ∉ X.B.punct := polar_notMem_punct X.𝓕.𝔅 (.inl z) hq0
  refine (X.h₀.1 _ hne).symm.trans ?_
  rw [← hv]
  refine (mapOf_lower X.𝓕.𝔅 X.L z p.1.2.2 hq0).trans ?_
  rw [h3]
  refine (congrArg _ ?_).trans (add_zero _)
  have e : (upP q).1.1 = q.1 := max_eq_left hq0
  refine (valP_coreVal X.hβ (contDiff_orbitLoop (mem_ifaceOrb δ X.L X.hB z)) (ifRad_good X.L X.hB z) (ifaceOrb δ X.L X.hB z).k (a := coreGl (ifaceOrb δ X.L X.hB z).T (p.1.1 (ifaceIdx X.hB z), ifPar X.hB z p.1.2.2)) (p := ifPar X.hB z p.1.2.2)
    ha0 (mem_corePar hx z).2 (ifaceH X.𝓕.𝔅 X.L X.hB z p.1.2.2) (ifaceOrb δ X.L X.hB z).T (upP q)).trans ?_
  split_ifs
  · rw [X.hβ.zero_of_ge (by rw [e]; change 1 ≤ q.1 - glLength (parGl (ifaceOrb δ X.L X.hB z).T (p.1.1 (ifaceIdx X.hB z), ifPar X.hB z p.1.2.2)) / 2 - 2; linarith), zero_smul]
  · rfl

/-- **The points `P(r, a, v₀)` near the centre.** For small parameters with `r ≥ 0` the point `P(r, a, v₀)` is a point of the chart near the centre, with the gluing parameters `(r, a)` and the variation `0`, and off the discs its map is that of the centre. -/
theorem eventually_retr_cen {𝒱₀ : Set (X.Sp 0)} (h𝒱 : 𝒱₀ ∈ 𝓝 X.center) : ∀ᶠ w : GlPar X in 𝓝 0, (∀ m, 0 ≤ w.1 m) → X.retr.toFun (cenP X w) ∈ X.O ∧ X.retr.toFun (cenP X w) ∈ 𝒱₀ ∧
    (X.retr.toFun (cenP X w)).2 = 0 ∧ (X.retr.toFun (cenP X w)).1.1 = w.1 ∧ (X.retr.toFun (cenP X w)).1.2.1 = w.2 ∧
      ∀ x, Change.OffDiscs X x → x ∉ X.B.punct → uOf (X.retr.toFun (cenP X w)) x = uOf X.center x := by
  have c0 : cenP X 0 = X.center := rfl
  have c1 : ContinuousWithinAt X.retr.toFun X.retr.U (cenP X 0) := (X.retr.isScSmooth.isSc1.isSc0.continuousOn_base) _ (X.retr.retract_subset X.center_mem)
  have c2 : X.retr.toFun (cenP X 0) = X.center := X.retr.apply_eq_self_of_mem_retract X.center_mem
  have c3 : X.retr.toFun ⁻¹' 𝒱₀ ∈ 𝓝[X.retr.U] (cenP X 0) := c1.preimage_mem_nhdsWithin (by rw [c2]; exact h𝒱)
  obtain ⟨W, hW, hWs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 c3
  filter_upwards [eventually_cenP X, (continuous_cenP X).continuousAt.preimage_mem_nhds hW] with w h1 h2 h3
  have h4 := h1 h3
  refine ⟨(cen_mem X h4).1, hWs ⟨h2, h4⟩, ?_, ?_, ?_, fun x => uOf_retr_cen w⟩
  · rw [retr_cen]
  · rw [retr_cen]; rfl
  · rw [retr_cen]; rfl

/-- In every neighbourhood of the centre there is such a point with all gluing parameters positive. -/
theorem exists_retr_cen {𝒱₀ : Set (X.Sp 0)} (h𝒱 : 𝒱₀ ∈ 𝓝 X.center) : ∃ w : GlPar X, w.Pos ∧ X.retr.toFun (cenP X w) ∈ X.O ∧ X.retr.toFun (cenP X w) ∈ 𝒱₀ ∧
    (X.retr.toFun (cenP X w)).2 = 0 ∧ (X.retr.toFun (cenP X w)).1.1 = w.1 ∧ (X.retr.toFun (cenP X w)).1.2.1 = w.2 ∧
      ∀ x, Change.OffDiscs X x → x ∉ X.B.punct → uOf (X.retr.toFun (cenP X w)) x = uOf X.center x := by
  have c : Continuous fun t : ℝ => ((fun _ => t, fun _ => (t : ℂ)) : GlPar X) := by fun_prop
  have h0 : Tendsto (fun t : ℝ => ((fun _ => t, fun _ => (t : ℂ)) : GlPar X)) (𝓝[>] 0) (𝓝 0) := (c.tendsto' 0 0 (Prod.ext rfl (funext fun _ => Complex.ofReal_zero))).mono_left nhdsWithin_le_nhds
  obtain ⟨t, h1, h2⟩ := ((h0.eventually (eventually_retr_cen h𝒱)).and self_mem_nhdsWithin).exists
  have ht : 0 < t := h2
  exact ⟨_, ⟨fun _ => ht, fun _ => ⟨by simpa using ht, by simp⟩⟩, h1 fun _ => ht.le⟩

end SFT.ChartData

