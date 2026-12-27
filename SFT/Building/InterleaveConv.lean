import SFT.Building.InterleaveCores
import SFT.Building.InterleaveNodes
import SFT.Building.InterleaveEnds
import SFT.Building.InterleaveRetarget

/-!
# Interleaving: the convergence of the maps

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4 and 12.3.

* **`InterleaveData.IsRead.exists_famConv`**: the maps on the glued surfaces which are put together from the maps of the sequences and trivial cylinders converge to the map of `v₀`: on the cores, at the nodal pairs, at the
  interface pairs and at the free punctures. The coordinates at the interface pairs and free punctures, and the convergence on the cylinders of the columns, are hypotheses here; for the maps of the columns they are the conclusion of `InterleaveData.exists_ifaces_free` in `InterleaveEnds`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace InterleaveData

variable {K S : Type} [Finite K] {𝒰 : Ultrafilter ℕ} {z : K → ℕ → Building H 3 (δ.δ 0).δ} {col : S → orbits H} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {D : InterleaveData 𝒰 z col hβ} {βs : ℕ → Building H 3 (δ.δ 0).δ} {C₀ : FamConv D.𝓕 D.L β D.v₀ (𝒰 : Filter ℕ) βs}
  {γ : ∀ (s : S) (i : ℕ), ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) → EmbeddedLoop E Q} {τ : ∀ (s : S) (i : ℕ), ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) → ℝ}
  {a₂ : ∀ i, (C₀.srf i).S → ℝ} {u₂ : ∀ i, (C₀.srf i).S → Q}

/-- The convergence on the cylinders of the columns, at every point of the columns. -/
theorem cylLim_col (hcyl : ∀ s q p, D.B.IsCylPair q p → q ∈ D.U s →
      CylReads δ D.N D.B (𝒰 : Filter ℕ) (fun i => C₀.rdH i (C₀.r i) (a₂ i) (u₂ i)) (mapOf δ D.𝓕.𝔅 D.L D.hB D.v₀) p q)
    (s : S) {x : (NodedSurface.sigma D.Y).S} (hx : x ∈ D.U s) : D.CylLim C₀ a₂ u₂ x := by
  obtain ⟨p, h1, q, h2, h3, h4, -⟩ := BuildingData.IsTrivialCyl.exists_punct D.hB (D.placed.col_trivial s x hx)
  have e := connectedComponent_eq h4
  have hp : D.B.IsCylPair q p := ⟨h2, h1, e ▸ h3, (BuildingData.isTrivialCyl_congr e).1 (D.placed.col_trivial s x hx)⟩
  exact ⟨q, p, hp, e ▸ mem_connectedComponent, .inr (hcyl s q p hp ((D.placed.col_range s).mem_component D.hB hx h4))⟩

/-- **The maps converge.** Let the maps `(a₂, u₂)` on the glued surfaces of `C₀` be put together from the maps of the sequences and trivial cylinders (`IsRead`), let them converge on the cylinders of the columns, and have
coordinates at the interface pairs and at the free punctures. If they are isomorphic to the buildings `cs`, then `cs` converges to the building of `v₀`, in the coordinates of the same family. -/
theorem IsRead.exists_famConv (h : D.IsRead C₀ γ τ a₂ u₂)
    (hcyl : ∀ s q p, D.B.IsCylPair q p → q ∈ D.U s →
      CylReads δ D.N D.B (𝒰 : Filter ℕ) (fun i => C₀.rdH i (C₀.r i) (a₂ i) (u₂ i)) (mapOf δ D.𝓕.𝔅 D.L D.hB D.v₀) p q)
    (hI : ∀ z : IfacePair D.B, C₀.HasIface a₂ u₂ z) (hF : ∀ y : FreePunct D.B, C₀.HasFree a₂ u₂ y)
    {cs : ℕ → Building H 3 (δ.δ 0).δ}
    (hiso : ∀ᶠ i in (𝒰 : Filter ℕ), ∃ hb : (D.𝓕.gluedData (C₀.pp i) (a₂ i) (u₂ i)).IsBuilding 3 (δ.δ 0).δ, Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (cs i))) :
    Nonempty (FamConv D.𝓕 D.L β D.v₀ (𝒰 : Filter ℕ) cs) := by
  obtain ⟨core, core₀, c1, c2, c3⟩ := h.exists_core fun s x hx => cylLim_col hcyl s hx
  obtain ⟨hn, n1, n2, n3⟩ := h.exists_nodes
  choose P hi p1 p2 p3 using hI
  choose m hf f1 f2 f3 using hF
  have : Fintype (IfacePair D.B) := Fintype.ofFinite _
  have : Finite (FreePunct D.B) := (D.hB.finite_neg.union D.hB.finite_pos).to_subtype
  have : Fintype (FreePunct D.B) := Fintype.ofFinite _
  have p3 := eventually_all.2 p3
  obtain ⟨C₂, -⟩ := C₀.retargetPar a₂ u₂ C₀.r_nonneg C₀.r_lim (.of_forall fun _ _ => Iff.rfl) hiso c1 c2 c3 n1 n2 n3 (P₂ := fun i => (fun z => P z i, fun y => m y i))
    ((tendsto_pi_nhds.2 p1).prodMk_nhds (tendsto_pi_nhds.2 f1)) (p3.mono fun i h z => (h z).1) (p3.mono fun i h z => (h z).2.1)
    (hi := fun i z => hi z i) p2 (p3.mono fun i h z => (h z).2.2) (hf := fun i z => hf z i) f2 (eventually_all.2 f3)
  exact ⟨C₂⟩

end InterleaveData

end SFT
