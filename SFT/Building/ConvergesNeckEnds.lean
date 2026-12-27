import SFT.Building.ConvergesNeckLimits
import SFT.Building.Area

/-!
# The ends of convergent buildings at the necks which are not glued

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 7.3 and 10.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*
(arXiv 1808.07147), Lecture 3, Definitions 3.1 and 3.2, and Lecture 10.

Let the buildings `B_n` converge to `B`, with domains glued from the domain of `B` with the parameters `c_n` (`DomRep`), and let `z` be a puncture of `B` at which the parameter `c_n` is `0`.

* `DomRep.eventually_mem_punct`: the point of the domain of `B_n` which belongs to `z` is a puncture of `B_n`.
* **`DomRep.eventually_endRep`**: `B_n` is asymptotic, in the coordinate of the disc of `z`, to a cylinder over the periodic orbit of `B` at `z`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {I : Type} [Fintype I] {X : I → NodalSurface 0}
  {𝒟 : ∀ c, SmallDiskStructure (X c)} {δ₀ : OrbitsStar H → ℝ} {B : BuildingData H (NodedSurface.sigma X)} {P F₀ : Set (NodedSurface.sigma X).S}

theorem BuildingData.IsSign.isEndSign {Y : NodedSurface} {B : BuildingData H Y} {z : Y.S} {ε : ℝ} (h : B.IsSign z ε) : IsEndSign ε := h.elim (fun h => Or.inl h.2) fun h => Or.inr h.2

namespace DomRep

variable {ι : Type} {𝒰 : Ultrafilter ι} {Z : ι → I → NodalSurface 0} {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))}
  {Λ : GeometricLim Φ B Bn} {𝓕 : BuildingFamily B P F₀} (R : DomRep Λ 𝓕)

/-- **An interface which is not glued** is an interface of `B_n`. -/
theorem eventually_isIface (hB : B.IsShape) : ∀ᶠ i in 𝒰, ∀ c (x : General.nodalPts (X c)), B.IsIface (inc X c x.1) (inc X c (partner x).1) → (R.cc i c).at' x = 0 →
    (Bn i).IsIface (R.pnt i (inc X c x.1)) (R.pnt i (inc X c (partner x).1)) := by
  filter_upwards [R.exists_iso, eventually_all.2 fun c => (R.rep c).iso, eventually_all.2 fun c => R.floor hB c,
    eventually_all.2 fun c => eventually_all.2 fun x : General.nodalPts (X c) => eventually_imp_distrib_left.2 fun h => R.iface (x := x) h] with i h1 h2 h3 h4 c x h h0
  choose hk e' he' using h2
  obtain ⟨e, he⟩ := h1 (R.cc i) _ hk rfl rfl
  have h0' : (R.cc i).at' (inc X c x.1) = 0 := ((R.cc i).at_mk x).trans h0
  have hc := mem_core_of_nodes (𝒟 := 𝓕.𝔅.𝒟) h.1 h0'
  have hg : Λ.g (B.floor (inc X c x.1) + 1) ≠ Λ.g (B.floor (inc X c x.1)) := fun hg => (h4 c x h).2 hg h0
  have hj : B.floor (inc X c x.1) < B.top := by have := hB.floor_le (inc X c (partner x).1); rw [h.2] at this; omega
  have hg' := (Λ.g_succ _ hj).resolve_left hg
  refine ⟨?_, ?_⟩
  · have e1 : ∀ y : (NodedSurface.sigma X).S, R.pnt i y = e.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk y) := fun y => (he y.1 y.2).1.symm
    rw [e1, e1]
    exact (e.mem_nodes_iff _ _).2 ((MultiDisks.mem_nodes_glued hk).2 ⟨_, _, h.1, h0', rfl, rfl⟩)
  · have f1 : (Bn i).floor (R.pnt i (inc X c x.1)) = Λ.g (B.floor (inc X c x.1)) := h3 c x.1 (MultiDisks.core_subset_dom hc.1)
    have f2 : (Bn i).floor (R.pnt i (inc X c (partner x).1)) = Λ.g (B.floor (inc X c (partner x).1)) := h3 c (partner x).1 (MultiDisks.core_subset_dom hc.2)
    rw [f1, f2, h.2, hg']

/-- **A puncture which is not glued** is a puncture of `B_n`. -/
theorem eventually_mem_punct (hB : B.IsShape) : ∀ᶠ i in 𝒰, ∀ z ∈ B.punct, (R.cc i).at' z = 0 → R.pnt i z ∈ (Bn i).punct := by
  have hfr : B.free.Finite := (hB.finite_neg.union hB.finite_mark).union hB.finite_pos
  have F3 : ∀ᶠ i in 𝒰, ∀ z ∈ B.free, R.pt i z.1 z.2 = Λ.tr i z.1 z.2 := (eventually_all_finite hfr).2 fun z hz => R.free z.1 z.2 hz
  filter_upwards [R.eventually_isIface hB, F3] with i h1 h2 z hz h0
  rcases hz with (hz | ⟨z', hz⟩) | (hz | ⟨z', hz⟩)
  · exact Or.inl (Or.inl ((Λ.pos_iff i z.1 _).2 ⟨z.2, hz, (h2 z (Or.inr hz)).symm⟩))
  · obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 hz.1
    exact Or.inl (Or.inr ⟨_, h1 c x hz (((R.cc i).at_mk x).symm.trans h0)⟩)
  · exact Or.inr (Or.inl ((Λ.neg_iff i z.1 _).2 ⟨z.2, hz, (h2 z (Or.inl (Or.inl hz))).symm⟩))
  · obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 hz.1
    refine Or.inr (Or.inr ⟨_, h1 c x hz ?_⟩)
    have h3 : (R.cc i).at' (inc X c (partner x).1) = (R.cc i c).at' (partner x) := (R.cc i).at_mk (partner x)
    rw [← (R.cc i c).at_partner x, ← h3]; exact h0

/-- **The signs and the periodic orbits** at the punctures which are not glued. -/
theorem eventually_sign_orbit (hB : B.IsShape) : ∀ᶠ i in 𝒰, ∀ z ∈ B.punct, (R.cc i).at' z = 0 → (∀ ε, B.IsSign z ε → (Bn i).IsSign (R.pnt i z) ε) ∧ (Bn i).orbit (R.pnt i z) = B.orbit z := by
  refine (eventually_all_finite hB.finite_punct).2 fun z hz => ?_
  by_cases h : ∀ᶠ i in 𝒰, (R.cc i).at' z = 0
  swap
  · exact (Ultrafilter.eventually_not.2 h).mono fun i a b => absurd b a
  have hd : ∀ᶠ i in 𝒰, z.2 ∈ (𝓕.𝔅.𝒟 z.1).dom (R.cc i z.1) := h.mono fun i a => MultiDisks.core_subset_dom (show z ∈ MultiDisks.core 𝓕.𝔅.𝒟 (R.cc i) by
    rcases free_or_nodal (Or.inl hz) with h1 | h1
    · exact 𝓕.𝔅.free_subset_core _ (h1.elim (fun h => Or.inl (Or.inl h)) Or.inr)
    · exact MultiDisks.nodal_mem_core (𝒟 := 𝓕.𝔅.𝒟) (x := ⟨z.2, h1⟩) (((R.cc i).at_mk (⟨z.2, h1⟩ : General.nodalPts (X z.1))).symm.trans a))
  have h1 : Near (Φ z.1) (fun i => R.pt i z.1 z.2) z.2 := R.near tendsto_const_nhds hd fun y hy => by
    refine tendsto_const_nhds.congr' (h.mono fun i a => ?_)
    have h3 : (R.cc i z.1).at' y = 0 := by
      have h4 := (R.cc i).at_mk y
      rw [← hy] at h4
      exact h4.symm.trans a
    exact ((congrArg (· / (𝓕.𝔅.𝒟 z.1).chart y z.2) h3).trans (zero_div _)).symm
  obtain ⟨-, h2, h3⟩ := Λ.punct_near z.1 _ z.2 h1 (((R.eventually_mem_punct hB).and h).mono fun i a => a.1 z hz a.2)
  have h4 : ∀ᶠ i in 𝒰, ∀ ε ∈ ({1, -1} : Set ℝ), B.IsSign z ε → (Bn i).IsSign (R.pnt i z) ε :=
    (eventually_all_finite (Set.toFinite _)).2 fun ε _ => eventually_imp_distrib_left.2 fun h => h2 ε h
  filter_upwards [h3, h4] with i a b _ using ⟨fun ε hε => b ε (hε.isEndSign.elim (fun h => Or.inl h) fun h => Or.inr h) hε, a⟩

/-- **The ends of `B_n`** at the punctures which are not glued, in the coordinates of the discs. -/
theorem eventually_endRep (hB : B.IsShape) (hBn : ∀ n, (Bn n).IsBuilding 3 δ₀) (hδ : ∀ o, 0 < δ₀ o) (hδ' : ∀ o, δ₀ o < 2 * Real.pi) :
    ∀ᶠ i in 𝒰, ∃ (hk : ∀ c, (𝓕.𝔅.𝒟 c).AgreesOn ((𝓕.S.G c).𝔡.j (R.v i c))) (e : (MultiDisks.glued 𝓕.𝔅.𝒟 (R.cc i) hk).Iso (NodedSurface.sigma (Z i))),
      (∀ c q, e.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk ⟨c, q⟩) = inc (Z i) c (R.pt i c q) ∧
        (q ∈ (𝓕.𝔅.𝒟 c).dom (R.cc i c) → ∀ v : E2, e.D (MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk ⟨c, q⟩) (MultiDisks.D 𝓕.𝔅.𝒟 (R.cc i) hk ⟨c, q⟩ v) =
        mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (R.ψ i c) ((𝓕.𝔅.𝒟 c).proj (R.cc i c) q) (((𝓕.𝔅.𝒟 c).plumb (R.cc i c)).dproj q v))) ∧
      ∀ z ∈ B.punct, (R.cc i).at' z = 0 → ∀ O : orbits H, B.orbit z = some O → ∀ ε, B.IsSign z ε → ∃ φ', (MultiDisks.glued 𝓕.𝔅.𝒟 (R.cc i) hk).IsHolChart φ' (MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk z) ∧
        (∀ s, (MultiDisks.glued 𝓕.𝔅.𝒟 (R.cc i) hk).polar φ' s = MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) s)) ∧
        (∀ v, (MultiDisks.glued 𝓕.𝔅.𝒟 (R.cc i) hk).dφ φ' (MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk z) (MultiDisks.D 𝓕.𝔅.𝒟 (R.cc i) hk z v) = (NodedSurface.sigma X).dφ (𝓕.𝔅.chart z) z v) ∧
        ∃ c, ∃ γ ∈ O.1.reps, (MultiDisks.glued 𝓕.𝔅.𝒟 (R.cc i) hk).EndRep 3 (δ₀ (some O)) ε O.1 ((Bn i).pull e).a ((Bn i).pull e).u φ' c γ := by
  filter_upwards [R.exists_iso, eventually_all.2 fun c => (R.rep c).iso, R.eventually_sign_orbit hB, R.eventually_str hB] with i h1 h2 h3 h4
  choose hk e' he' using h2
  obtain ⟨e, he⟩ := h1 (R.cc i) _ hk rfl rfl
  refine ⟨hk, e, he, fun z hz h0 O hO ε hε => ?_⟩
  have hzs : z ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts := Or.inl hz
  have hc : z ∈ MultiDisks.core 𝓕.𝔅.𝒟 (R.cc i) := by
    rcases free_or_nodal hzs with h1 | h1
    · exact 𝓕.𝔅.free_subset_core _ (h1.elim (fun h => Or.inl (Or.inl h)) Or.inr)
    · exact MultiDisks.nodal_mem_core (𝒟 := 𝓕.𝔅.𝒟) (x := ⟨z.2, h1⟩) (((R.cc i).at_mk (⟨z.2, h1⟩ : General.nodalPts (X z.1))).symm.trans h0)
  have hch := 𝓕.𝔅.isHolChart hzs
  have hj : ∀ᶠ y : (NodedSurface.sigma X).S in 𝓝 z, ((𝓕.S.G y.1).𝔡.j (R.v i y.1)).J y.2 = (X y.1).j.J y.2 := by
    have h5 : ∀ᶠ y in 𝓝 z, y ∈ (𝓕.𝔅.chart z).source ∧ ‖𝓕.𝔅.chart z y‖ < 1 := ((𝓕.𝔅.chart z).open_source.eventually_mem hch.1.1).and
      (((𝓕.𝔅.chart z).continuousAt hch.1.1).norm.eventually_lt_const (by change ‖𝓕.𝔅.chart z z‖ < 1; rw [hch.1.2.1, norm_zero]; exact one_pos))
    filter_upwards [h5] with y hy
    exact h4 z hzs y ⟨𝓕.𝔅.chart z y, mem_closedBall_zero_iff.2 hy.2.le, (𝓕.𝔅.chart z).left_inv hy.1⟩
  obtain ⟨φ', k1, k2, k3⟩ := exists_coreChart (𝒟 := 𝓕.𝔅.𝒟) hk hc hj hch.1
  have hpb := (hBn i).pull e le_rfl hδ
  have hez : e.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk z) = R.pnt i z := (he z.1 z.2).1
  obtain ⟨s1, s2⟩ := h3 z hz h0
  have ho : ((Bn i).pull e).orbit (MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk z) = some O := (congrArg (Bn i).orbit hez).trans (s2.trans hO)
  have hend : (MultiDisks.glued 𝓕.𝔅.𝒟 (R.cc i) hk).HasEnd 3 (δ₀ (some O)) ε O.1 ((Bn i).pull e).a ((Bn i).pull e).u (MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk z) := by
    rcases s1 ε hε with ⟨hp, rfl⟩ | ⟨hp, rfl⟩
    · exact hpb.end_pos _ (by rw [posAll_pull, mem_preimage, hez]; exact hp) O ho
    · exact hpb.end_neg _ (by rw [negAll_pull, mem_preimage, hez]; exact hp) O ho
  have hev : ∀ᶠ y in 𝓝[≠] (MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk z), ContinuousAt ((Bn i).pull e).a y ∧ ContinuousAt ((Bn i).pull e).u y := by
    filter_upwards [hpb.eventually_punct (MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk z)] with y hy
    have hop := hpb.finite_punct.isClosed.isOpen_compl.mem_nhds hy.1
    exact ⟨hpb.continuousOn_a.continuousAt hop, hpb.continuousOn_u.continuousAt hop⟩
  exact ⟨φ', k1, k2, k3, hend.read hε.isEndSign (by norm_num) (hδ _).le (hδ' _) (hev.mono fun y h => h.1) (hev.mono fun y h => h.2) k1⟩

end DomRep

end SFT
