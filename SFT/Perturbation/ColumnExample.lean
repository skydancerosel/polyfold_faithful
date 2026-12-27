import SFT.Perturbation.ColumnGluing
import SFT.Perturbation.PieceLimitsDropPar

/-!
# A chain of three trivial cylinders with glued necks

Sources: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4 and 8; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Chapters 4 and 9.

* **`exists_column_example`**: over every periodic orbit of every stable Hamiltonian structure there is a chain of three trivial cylinders with glued necks (`ColumnData`); the glued surface over it is a sphere with two punctures.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

open BuildingData NodedSurface BuildingDisks SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P : orbits H} {γ : EmbeddedLoop E Q}

/-- **A chain of three trivial cylinders with glued necks**, over every periodic orbit. The glued surface over the chain is a sphere with two punctures. -/
theorem exists_column_example (δ : WeightSequence J) (q₀ : Q) (hγ : γ ∈ P.1.reps) :
    ∃ (I : Type) (_ : Finite I) (Y : I → NodalSurface 0) (B : BuildingData H (NodedSurface.sigma Y)) (W : Set (NodedSurface.sigma Y).S) (𝔅 : BuildingDisks B) (a : MultiPar Y) (D : ColumnData B W 𝔅 a fun c => (Y c).j),
      B.IsBuilding 3 (δ.δ 0).δ ∧ B.top = 2 ∧ B.IsRange W 0 B.top ∧ B.orbit (D.q 0) = some P ∧
      ∃ Φ : CylEnd.Sp.S → (MultiDisks.glued 𝔅.𝒟 a fun _ => SmallDiskStructure.agreesOn_j).S, NodedSurface.IsEmb (X := MultiDisks.glued 𝔅.𝒟 a fun _ => SmallDiskStructure.agreesOn_j) (Y := CylEnd.Sp) Φ ∧
        range Φ = MultiDisks.proj 𝔅.𝒟 a (fun _ => SmallDiskStructure.agreesOn_j) '' (W ∩ MultiDisks.dom 𝔅.𝒟 a) := by
  classical
  have hδ : ∀ o, 0 < (δ.δ 0).δ o := (δ.δ 0).pos
  obtain ⟨I, hI, Y, ⟨e⟩⟩ := (towerSurface 2).exists_iso_sigma
  have := Fintype.ofFinite I
  let B := (towerData q₀ 2 hγ).pull e
  have hB : B.IsBuilding 3 (δ.δ 0).δ := (isBuilding_tower q₀ 2 hγ le_rfl _).pull e le_rfl hδ
  have hW₀ : (towerData q₀ 2 hγ).IsRange exRange 0 2 := let h := isRange_exData q₀ hγ; ⟨h.clopen, h.node, h.floor_ge, h.floor_le, h.neg, h.pos⟩
  let W : Set (NodedSurface.sigma Y).S := e.φ ⁻¹' exRange
  have hW : B.IsRange W 0 B.top := isRange_pull e hW₀
  have ht : ∀ x ∈ W, B.IsTrivialCyl x := fun x hx => by
    obtain ⟨i, p, h⟩ := hx
    rw [isTrivialCyl_pull, h]
    exact isTrivialCyl_tower q₀ 2 hγ i p
  obtain ⟨z, hz⟩ := e.surjective (cp 0 inftyS)
  obtain ⟨P', h1, -, h3, h4, -⟩ := exists_oneOnCyl hB (F := ∅) finite_empty
  obtain ⟨𝓕, ρ, h5, -⟩ := exists_nat_buildingFamily hB (P := P') (F := ∅) P'.finite_toSet (h1.mono_right subset_union_left) h3 finite_empty (V := fun _ => univ) fun _ => univ_mem
  obtain ⟨Λ, h6, h7⟩ := h5.exists_factor h4 hB
  have h8 := h7 0 fun c => (𝓕.S.G c).𝔡.zero_mem
  rw [show (fun c => (𝓕.S.G c).𝔡.j ((0 : 𝓕.DefPar) c)) = fun c => (Y c).j from funext fun c => (𝓕.S.G c).𝔡.j_zero] at h8
  obtain ⟨a, -, a2, -⟩ := exists_smallPar hB W h6
  have hzn : z ∈ B.negAll := by
    rw [negAll_pull]
    show e.φ z ∈ (towerData q₀ 2 hγ).negAll
    rw [hz]
    exact (tower_negAll P γ q₀ 2).symm.subset ⟨0, rfl⟩
  have hq : ∀ x, x ∈ B.negAll → B.floor x = 0 → x = z := fun x hx hf => by
    rw [negAll_pull] at hx
    obtain ⟨i, hi⟩ := (tower_negAll P γ q₀ 2).subset hx
    have h9 : ((i : Fin 3) : ℕ) = 0 := (congrArg (towerData q₀ 2 hγ).floor hi).symm.trans hf
    obtain rfl : i = 0 := Fin.ext h9
    exact e.injective (hi.trans hz.symm)
  obtain ⟨D, hD0, -⟩ := exists_columnData (𝔅 := 𝓕.𝔅) (a := a) (k := fun c => (Y c).j) hB hW Λ ht (q₀ := z) ⟨show e.φ z ∈ exRange from ⟨0, inftyS, hz⟩, hzn, (congrArg (towerData q₀ 2 hγ).floor hz).trans rfl⟩
    (fun q _ => hq q) (fun q p _ => h8 q p) fun x x' hx hxW => a2 x x' hx.1 hxW (by
      obtain ⟨y, hy, h9⟩ := DropGluing.exists_iface_up hW hxW (Or.inr ⟨_, hx⟩) (by have := hx.2; have := hB.floor_le x'; omega)
      exact hx.eq_right h9 ▸ hy)
  obtain ⟨Φ, hΦ, hr, -⟩ := D.exists_emb hB (fun _ => SmallDiskStructure.agreesOn_j) hW.clopen
  refine ⟨I, hI, Y, B, W, 𝓕.𝔅, a, D, hB, rfl, hW, ?_, Φ, hΦ, hr⟩
  rw [hD0]
  change (towerData q₀ 2 hγ).orbit (e.φ z) = _
  rw [hz]
  exact tower_orbit P γ q₀ 2 ((tower_punct P γ q₀ 2 _).2 ⟨0, Or.inr rfl⟩)

end SFT
