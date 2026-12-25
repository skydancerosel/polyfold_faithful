import SFT.Filler.SectionConstraints
import SFT.Filler.SectionTangent
import SFT.Building.BuildingFamily

/-!
# Existence of the coordinates by sections

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 8.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorem 3.20.

* **`exists_sectionCoordinates`**: along a building `ũ₀` which is in all levels there are the maps `e_y`, the field `E_n` and the coordinates `Θ`, `Θ⁻` of the space of maps, such that the slice and the constraints at
  given additional points are linear conditions.
* **`Building.exists_sectionCoordinates`**: this holds for every building over a closed manifold which is in all levels, with the anchors, the constraints and the discs of `Building.exists_family`.
* **`exists_sectionCoordinates_height_two`**: an example, a building of height two over an ellipsoid.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- **The coordinates by sections along a building in all levels.** The charts `κ_z` at the additional points are such that `H_z` is linear in them. -/
theorem exists_sectionCoordinates {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ}
    {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {v₀ : (ZSp δ hB N) 0} {A : Anchors B} {ℛ : RN N → RN N} [inst : Fintype (FreePunct B)]
    (hn : 2 ≤ n) (𝒜 : Ambient J (emC L)) (h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u) (hl : ∀ m, B.IsBuilding (2 + m + 1) (δ.δ m).δ) (h₀ : IsCenter 𝔅 L v₀)
    (hA : AnchorsOffAll 𝔅 A) (K : Constraints 𝔅 A L.emb ℛ) (hK : ∀ z ∈ K.pts, ConstraintAt A hB (K.type z) z) :
    ∃ (κ : (NodedSurface.sigma Y).S → OpenPartialHomeomorph Q (Fin (finrank ℝ E) → ℝ)) (P : Finset (NodedSurface.sigma Y).S) (S : SectionChart E (endSystem δ hB) P (emC L) B.u κ)
      (D : ParField 𝔅 S v₀) (M : SecMap D 𝒜 h), (∀ x ∈ P, IsDiffeoChart E (κ x)) ∧ (∀ z ∈ K.pts, z ∈ P ∧ B.u z ∈ (κ z).source) ∧
        ∀ᶠ p in 𝓝 (SecSp.cen 𝒜 h v₀), (anchorLevel 𝔅 L hB A (M.fwd p) = anchorLevel 𝔅 L hB A v₀ ∧ K.Sat L hB (M.fwd p)) ↔ conMap 𝒜 h K p = 0 := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_goodChart (ι' := Fin (finrank ℝ E)) (hB := hB) (by simp) K hK
  have hoff : ∀ z ∈ K.pts, z ∉ (endSystem δ hB).pts := fun z hz hc => K.off_disc hz ((mem_pts_iff hB).1 hc) (𝔅.mem_disc ((mem_pts_iff hB).1 hc))
  obtain ⟨κ, k1, -, -, k2, -, -, ⟨S⟩⟩ := SFT.Building.exists_sectionChart (α := ⟨NodedSurface.sigma Y, B, hB⟩) (d := δ) (ι' := Fin (finrank ℝ E)) hn 𝒜 hl (by simp) K.pts hoff ψ
    fun z hz => ⟨(hψ z hz).1, (hψ z hz).2.1⟩
  have hd : ∀ x ∈ (open Classical in (endSystem δ hB).finite_pts.toFinset ∪ K.pts), IsDiffeoChart E (κ x) := fun x hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · exact k1 x ((endSystem δ hB).finite_pts.mem_toFinset.1 hx)
    · rw [k2 x hx]; exact (hψ x hx).1
  obtain ⟨D⟩ := exists_parField h₀ 𝒜.emb hd S
  obtain ⟨M⟩ := exists_secMap D h₀ (center_mem_smooth h₀ fun l => hl l) 𝒜 h
  have hzP : ∀ z ∈ K.pts, z ∈ (open Classical in (endSystem δ hB).finite_pts.toFinset ∪ K.pts) := fun z hz => Finset.mem_union_right _ hz
  refine ⟨κ, _, S, D, M, hd, fun z hz => ⟨hzP z hz, by rw [k2 z hz]; exact (hψ z hz).2.1⟩, M.eventually_constraints h₀ hA K hK fun z hz => ?_⟩
  obtain ⟨-, -, a1, a2⟩ := hψ z hz
  exact ⟨hzP z hz, hd z (hzP z hz), by rw [k2 z hz]; exact a1, by rw [k2 z hz]; exact a2⟩

/-- **The coordinates exist for every building over a closed manifold** which is in all levels. The building is written on a finite family of nodal surfaces, with the discs, anchors and constraints of
`Building.exists_family`. -/
theorem _root_.SFT.Building.exists_sectionCoordinates [CompactSpace Q] (hn : 2 ≤ n) (α : Building H 3 (δ.δ 0).δ) (hl : ∀ m, α.IsLevel δ m) :
    ∃ (I : Type) (_ : Finite I) (Y : I → NodalSurface 0) (e : (NodedSurface.sigma Y).Iso α.dom) (hB : (α.data.pull e).IsBuilding 3 (δ.δ 0).δ) (_ : Fintype (FreePunct (α.data.pull e))) (N : ℕ)
      (L : BaseLoops (α.data.pull e) N) (ℛ : RN N → RN N) (A : Anchors (α.data.pull e)) (𝔅 : BuildingDisks (α.data.pull e)) (K : Constraints (E := E) 𝔅 A L.emb ℛ) (v₀ : (ZSp δ hB N) 0)
      (𝒜 : Ambient J (emC L)) (h : (endSystem δ hB).IsSmoothCylMap J.Jtilde (α.data.pull e).a (α.data.pull e).u)
      (κ : (NodedSurface.sigma Y).S → OpenPartialHomeomorph Q (Fin (finrank ℝ E) → ℝ)) (P : Finset (NodedSurface.sigma Y).S) (S : SectionChart E (endSystem δ hB) P (emC L) (α.data.pull e).u κ)
      (D : ParField 𝔅 S v₀) (M : SecMap D 𝒜 h), IsCenter 𝔅 L v₀ ∧ AnchorsOffAll 𝔅 A ∧ (∀ z ∈ K.pts, ConstraintAt A hB (K.type z) z) ∧
        (∀ c, HasStableComponents (Y c) (piecePts ((α.data.pull e).special ∪ K.pts) c)) ∧
        ∀ᶠ p in 𝓝 (SecSp.cen 𝒜 h v₀), (anchorLevel 𝔅 L hB A (M.fwd p) = anchorLevel 𝔅 L hB A v₀ ∧ K.Sat L hB (M.fwd p)) ↔ conMap 𝒜 h K p = 0 := by
  obtain ⟨I, hI, Y, e, hB, N, L, ℛ, O₁, A, P, 𝓕, K, v₀, hP, -, h3, -, h₀, h5, h6, -⟩ := α.exists_family δ
  have hP' : ∀ z ∈ K.pts, z ∈ P := fun z hz => hP ▸ hz
  have hl' : ∀ m, (α.data.pull e).IsBuilding (2 + m + 1) (δ.δ m).δ := fun m => (hl m).pull e (by omega) (δ.δ m).pos
  have h := BuildingData.IsBuilding.isSmoothCylMap hl' hB.finite_punct
  have hΦ : IsProperEmbedding E (emC L) := by
    refine IsProperEmbedding.of_compactSpace ((crdN N).contDiff.contMDiff.comp L.smooth) ((crdN N).injective.comp L.embedding.injective) fun q => ?_
    have h1 := (crdN N).toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp q ((L.smooth q).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin N → ℝ) (fun q => crdN N (L.emb q)) q = (crdN N).toContinuousLinearMap.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN N) L.emb q) := h1.mfderiv
    change Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin N → ℝ) (fun q => crdN N (L.emb q)) q)
    rw [h2]
    exact (crdN N).injective.comp (L.immersion q)
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J hΦ
  have hA : AnchorsOffAll 𝓕.𝔅 A := fun i y hy x hx => 𝓕.notMem_disc hx (Or.inl (mem_iUnion.2 ⟨i, hy⟩)) (h3 i y hy).2
  let _ := hB.fintypeFree
  obtain ⟨κ, P, S, D, M, -, -, hM⟩ := SFT.Filler.exists_sectionCoordinates hn 𝒜 h hl' h₀ hA K fun z hz => (h6 z (hP' z hz)).2.2.1
  exact ⟨I, hI, Y, e, hB, inferInstance, N, L, ℛ, A, 𝓕.𝔅, K, v₀, 𝒜, h, κ, P, S, D, M, h₀, hA, fun z hz => (h6 z (hP' z hz)).2.2.1, by rw [hP]; exact h5, hM⟩

end General

open Ellipsoid in
/-- **An example**: a building of height two over an ellipsoid, with an interface pair, for which the coordinates exist. -/
theorem exists_sectionCoordinates_height_two {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (α : Building (ellSH hb) 3 (δ.δ 0).δ) (I : Type) (_ : Finite I) (Y : I → NodalSurface 0) (e : (NodedSurface.sigma Y).Iso α.dom)
      (hB : (α.data.pull e).IsBuilding 3 (δ.δ 0).δ) (_ : Fintype (FreePunct (α.data.pull e))) (N : ℕ) (L : BaseLoops (α.data.pull e) N) (𝔅 : BuildingDisks (α.data.pull e)) (v₀ : (ZSp δ hB N) 0)
      (𝒜 : Ambient (ellCJ hb) (emC L)) (h : (endSystem δ hB).IsSmoothCylMap (ellCJ hb).Jtilde (α.data.pull e).a (α.data.pull e).u)
      (κ : (NodedSurface.sigma Y).S → OpenPartialHomeomorph S3 (Fin (finrank ℝ R3) → ℝ)) (P : Finset (NodedSurface.sigma Y).S)
      (S : SectionChart R3 (endSystem δ hB) P (emC L) (α.data.pull e).u κ) (D : ParField 𝔅 S v₀), α.data.top = 1 ∧ (∃ z z', α.data.IsIface z z') ∧ IsCenter 𝔅 L v₀ ∧ Nonempty (SecMap D 𝒜 h) := by
  obtain ⟨δ, α, z, z', -, -, -, -, h1, h2, -, h3, -⟩ := SFT.Building.exists_sectionChart_height_two hb hirr
  obtain ⟨I, hI, Y, e, hB, hF, N, L, ℛ, A, 𝔅, K, v₀, 𝒜, h, κ, P, S, D, M, h₀, -⟩ := α.exists_sectionCoordinates le_rfl h3
  exact ⟨δ, α, I, hI, Y, e, hB, hF, N, L, 𝔅, v₀, 𝒜, h, κ, P, S, D, h1, ⟨z, z', h2⟩, h₀, ⟨M⟩⟩

end SFT.Filler
