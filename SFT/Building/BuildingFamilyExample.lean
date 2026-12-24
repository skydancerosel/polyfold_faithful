import SFT.Building.BuildingFamily
import SFT.Building.PlaneExample
import SFT.Building.ConstraintsExample

/-!
# Two examples for the family of domains

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §8.4 and Section 17.

* **`exists_family_height_two`**: for a building of height two over the ellipsoid `S³` the family of `Building.exists_family` contains, in every neighbourhood of the
  centre, surfaces without nodes, although the domain of the building has a nodal pair at the interface.
* **`exists_family_plane`**: for the plane which is asymptotic to a periodic orbit, a building of height one, there are at least two additional points; the germs `φ_x` which
  move the additional points map `x_z` to `z`, although all additional points have the same label.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

/-- A member with all gluing parameters different from `0` has no nodes. -/
theorem ParamSystem.nodes_member_eq_empty {L I : Type} [Finite I] {α : I → MarkedSurface L} {S : GluingSystem α} (T : ParamSystem S) {o : T.Par} {c : I}
    (h : ∀ p, (o c).1.1 p ≠ 0) : (T.member o c).X.nodes = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hz => by
    obtain ⟨x, h1, -⟩ := hz
    exact h _ (((T.F c).a (o c)).toPlumbing_at_eq_zero.1 h1)

namespace Ellipsoid

variable {b : ℝ}

/-- **The family of domains of a building of height two.** `(z, z')` is an interface pair, so a node of the domain; near the centre there are members without nodes. -/
theorem exists_family_height_two (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (α : Building (ellSH hb) 3 (δ.δ 0).δ), α.data.top = 1 ∧
      ∃ (I : Type) (_ : Finite I) (Y : I → NodalSurface 0) (e : (NodedSurface.sigma Y).Iso α.dom) (P F : Set (NodedSurface.sigma Y).S)
        (𝓕 : BuildingFamily (α.data.pull e) P F) (z z' : (NodedSurface.sigma Y).S), (α.data.pull e).IsIface z z' ∧ s(z, z') ∈ (NodedSurface.sigma Y).nodes ∧
          (∀ c, HasStableComponents (Y c) (piecePts ((α.data.pull e).special ∪ P) c)) ∧
          ∀ W ∈ 𝓝 (0 : 𝓕.T.Par), ∃ o ∈ W, ∀ c, (𝓕.T.member o c).X.nodes = ∅ := by
  obtain ⟨δ, α, z, z', -, -, htop, hi, -⟩ := exists_building_transversal hb hirr
  obtain ⟨I, hI, Y, e, -, -, -, -, -, A, P, 𝓕, -, -, -, -, -, -, -, hst, -⟩ := α.exists_family δ
  obtain ⟨x, rfl⟩ := e.surjective z
  obtain ⟨x', rfl⟩ := e.surjective z'
  have hi' := (α.data.isIface_pull e x x').2 hi
  refine ⟨δ, α, htop, I, hI, Y, e, P, _, 𝓕, x, x', hi', hi'.1, hst, fun W hW => ?_⟩
  obtain ⟨o, h1, -, h2⟩ := 𝓕.T.exists_ne_zero hW
  exact ⟨o, h1, fun c => 𝓕.T.nodes_member_eq_empty (h2 c)⟩

/-- **The family of domains of the plane**, with at least two additional points. For `(o, x)` near the centre the isomorphism `φ_{o,x}` maps `x_z` to `z`. -/
theorem exists_family_plane (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (α : Building (ellSH hb) 3 (δ.δ 0).δ), α.data.top = 0 ∧ α.data.special.ncard = 1 ∧
      ∃ (I : Type) (_ : Finite I) (Y : I → NodalSurface 0) (e : (NodedSurface.sigma Y).Iso α.dom) (P : Finset (NodedSurface.sigma Y).S) (F : Set (NodedSurface.sigma Y).S)
        (𝓕 : BuildingFamily (α.data.pull e) P F), 2 ≤ P.card ∧ (∀ c, HasStableComponents (Y c) (piecePts ((α.data.pull e).special ∪ P) c)) ∧
          ∀ c, ∀ᶠ t in 𝓝 ((𝓕.T.F c).toDomainPar 0), ∀ i, (𝓕.T.movingGerm c).φ t ((𝓕.T.F c).𝒟.proj (GluingProfile.exponential.par t.1) (t.2.2 i)) =
            (𝓕.T.F c).𝒟.proj ((𝓕.T.F c).c .exponential ((𝓕.T.movingGerm c).μ t)) i.1 := by
  obtain ⟨δ⟩ := exists_weightSequence (ellCJ hb) (isNondegenerate_ell hb hirr)
  let α : Building (ellSH hb) 3 (δ.δ 0).δ := ⟨spheres Unit, planeData hb, isBuilding_plane hb le_rfl (fun o => ((δ.δ 0).pos o).le) (δ.δ 0).lt⟩
  have hsp : α.data.special = {sp () zeroS} := planeData_special hb
  obtain ⟨I, hI, Y, e, hB, N, L, ℛ, O₁, A, P, 𝓕, K, v₀, -, -, -, -, -, hst, hP, -⟩ := α.exists_family δ
  refine ⟨δ, α, rfl, by rw [hsp, ncard_singleton], I, hI, Y, e, P, _, 𝓕, ?_, hst, fun c => ?_⟩
  · obtain ⟨⟨c, y⟩, -⟩ := e.surjective (sp () zeroS)
    by_contra hcard
    let m : (Y c).S → (NodedSurface.sigma Y).S := fun x => ⟨c, x⟩
    have hmi : Injective m := sigma_mk_injective (β := fun c => (Y c).S) (i := c)
    have hme : Topology.IsEmbedding m := (Topology.IsClosedEmbedding.sigmaMk (σ := fun c => (Y c).S) (i := c)).isEmbedding
    have hcc : connectedComponent (m y) = m '' connectedComponent y := connectedComponent_sigma (M := fun c => (Y c).S) c y
    let f : connectedComponent y ≃ₜ connectedComponent (e.φ (m y)) :=
      ((hme.homeomorphImage _).trans (Homeomorph.setCongr hcc.symm)).trans (e.componentHomeo (m y))
    have hsc : SimplyConnectedSpace (connectedComponent (e.φ (m y))) := by
      obtain ⟨i, p, h⟩ := sp_surj (I := Unit) (e.φ (m y))
      have h1 := simplyConnected_component i p
      rwa [← h] at h1
    set S := (α.data.pull e).special ∪ (P : Set (NodedSurface.sigma Y).S) with hS
    have hs1 : (α.data.pull e).special.ncard = 1 := by
      rw [BuildingData.special_pull, hsp, ncard_preimage_of_injective_subset_range e.injective fun y _ => e.surjective y, ncard_singleton]
    have hSf : S.Finite := (finite_of_ncard_ne_zero (by rw [hs1]; exact one_ne_zero)).union P.finite_toSet
    have hS2 : S.ncard ≤ 2 := (ncard_union_le _ _).trans (by rw [hs1, ncard_coe_finset]; omega)
    have hnod : piecePts S c ∪ (Y c).nodalPts = piecePts S c := union_eq_left.2 fun x hx => Or.inl (Or.inr (mem_nodalPts_sigma.2 hx))
    refine hst c y (Or.inl ⟨f.toHomotopyEquiv.simplyConnectedSpace, ?_⟩)
    rw [hnod]
    refine le_trans ?_ hS2
    rw [← ncard_image_of_injective _ hmi]
    refine ncard_le_ncard ?_ hSf
    rintro _ ⟨x, ⟨h1, -⟩, rfl⟩; exact h1
  · have hα := admissible_markedPieces hB P.finite_toSet (disjoint_left.2 fun z hz => (hP z hz).1) c
    have : Finite (markedPieces (α.data.pull e) P c).marks := hα.finite
    exact (𝓕.T.movingGerm c).apply_point hα

end Ellipsoid

end SFT
