import SFT.Building.NaturalFamily
import SFT.Building.GoodData
import SFT.Building.Fullness

/-!
# Charts with natural families

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.4, 9.2, 9.3 and 11.2.

* **`Building.exists_nat_family`**, **`Building.exists_nat_chartData`**, **`Building.exists_full_nat_chartData`**: the statements of `SplitFamily.lean`, `ChartData.lean` and `Fullness.lean` with a natural family of domains:
  every building over a closed manifold has full data for a chart whose deformations and discs are natural.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- **Natural families for every building over a closed manifold**, with base parametrizations, anchors, constraints and a centre; the discs lie in prescribed neighbourhoods `U z`. -/
theorem Building.exists_nat_family [T2Space Q] [CompactSpace Q] (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) :
    ∃ (I : Type) (_ : Finite I) (Y : I → NodalSurface 0) (e : (NodedSurface.sigma Y).Iso α.dom) (hB : (α.data.pull e).IsBuilding 3 (δ.δ 0).δ),
      ∀ U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S, (∀ z, U z ∈ 𝓝 z) → ∃ (N : ℕ)
      (L : BaseLoops (α.data.pull e) N) (ℛ : RN N → RN N) (O₁ : Set (RN N)) (A : Anchors (α.data.pull e)) (P : Finset (NodedSurface.sigma Y).S)
      (𝓕 : BuildingFamily (α.data.pull e) P (⋃ i, A.Υ i)) (K : Constraints (E := E) 𝓕.𝔅 A L.emb ℛ) (v₀ : (ZSp δ hB N) 0) (ρ : ℝ), 𝓕.IsNat ρ ∧
      (∀ z z', (α.data.pull e).orbit z = (α.data.pull e).orbit z' → ((α.data.pull e).orbit z).isSome → L.γ z = L.γ z') ∧
      (∀ z ∈ (α.data.pull e).punct ∪ (NodedSurface.sigma Y).nodalPts, (𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ U z) ∧
      K.pts = P ∧ (ContDiff ℝ ∞ ℛ ∧ IsOpen O₁ ∧ range L.emb ⊆ O₁ ∧ (∀ q, ℛ (L.emb q) = L.emb q) ∧ ∀ y ∈ O₁, ℛ y ∈ range L.emb) ∧
      (∀ i, ∀ x ∈ A.Υ i, ¬ (α.data.pull e).IsTrivialCyl x ∧ x ∉ (α.data.pull e).special) ∧
      IsCenter 𝓕.𝔅 L v₀ ∧ (∀ c, HasStableComponents (Y c) (piecePts ((α.data.pull e).special ∪ P) c)) ∧
      (∀ z ∈ P, z ∉ (α.data.pull e).special ∧ (∀ i, z ∉ A.Υ i) ∧ ConstraintAt A hB (K.type z) z ∧
        ((K.type z).lev = none → (α.data.pull e).u z ∉ (α.data.pull e).circles ∧ (α.data.pull e).u z ∉ (α.data.pull e).u '' (α.data.pull e).special)) ∧
      (∀ f : Building.Iso (bld hB) (bld hB), K.IsInv f.φ ∧ f.φ.φ '' (P : Set (NodedSurface.sigma Y).S) = P) ∧ v₀ ∈ K.dom L hB ∧ K.kap L hB v₀ = v₀ := by
  obtain ⟨I, hI, Y, ⟨e⟩⟩ := α.dom.exists_iso_sigma
  have hB := α.isBuilding.pull e le_rfl (δ.δ 0).pos
  refine ⟨I, hI, Y, e, hB, fun U hU => ?_⟩
  obtain ⟨N, L, hL⟩ := exists_baseLoops_orbit hB
  have hφ : IsProperEmbedding E L.emb := IsProperEmbedding.of_compactSpace L.smooth L.embedding.injective L.immersion
  obtain ⟨ℛ, O₁, r1, r2, r3, r4, r5⟩ := exists_contDiff_retraction hφ
  obtain ⟨A, h3, h2⟩ := exists_anchors hB
  obtain ⟨𝔅₀, K₀, v, -, k0, h6, -, h8, -, -⟩ := SFT.exists_stabilizing_constraints hB L hφ r1 r2 r3 r4 r5 A h3
  have h5 := hasStableComponents_sigma (subset_union_right.trans subset_union_left) k0
  have hPs : Disjoint (K₀.pts : Set (NodedSurface.sigma Y).S) (α.data.pull e).special := disjoint_left.2 fun z hz => (h6 z hz).1
  obtain ⟨𝓕, ρ, hsp, hsm⟩ := exists_nat_buildingFamily hB K₀.pts.finite_toSet hPs h5 (F := ⋃ i, (A.Υ i : Set (NodedSurface.sigma Y).S)) (finite_iUnion fun i => (A.Υ i).finite_toSet) hU
  obtain ⟨v₀, hv₀⟩ := exists_center 𝓕.𝔅 L hB
  obtain ⟨K, k1, k2, -, k4, k5, k6⟩ := exists_constraints hB 𝓕.𝔅 L A h3 K₀.pts (fun f z hz => ((h8 f).pts z).1 hz)
    (fun z hz x hx => 𝓕.notMem_disc hx (Or.inr hz) (h6 z hz).1) (fun z hz => (h6 z hz).2.1) K₀.type (fun f z hz => (h8 f).type z hz)
    (fun z hz => (h6 z hz).2.2.1) (U := fun _ => univ) (fun _ _ => univ_mem) hv₀
  refine ⟨N, L, ℛ, O₁, A, K₀.pts, 𝓕, K, v₀, ρ, hsp, hL, hsm, k1, ⟨r1, r2, r3, r4, r5⟩, h2, hv₀, h5, fun z hz => ?_, fun f => ⟨k4 f, ?_⟩, k5, k6⟩
  · rw [k2]; exact h6 z hz
  · ext y
    obtain ⟨z, rfl⟩ := f.φ.surjective y
    exact f.φ.injective.mem_set_image.trans ((h8 f).pts z)

/-- **Every building over a closed manifold has data for a chart with a natural family.** -/
theorem Building.exists_nat_chartData [T2Space Q] [CompactSpace Q] (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ X : ChartData δ, X.β = β ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top ∧ ∃ ρ, X.𝓕.IsNat ρ := by
  obtain ⟨I, hI, Y, e, hB, hall⟩ := α.exists_nat_family δ
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨V, hV, hbd⟩ := exists_isBuilding_model hB
  obtain ⟨N, L, ℛ, O₁, A, P, 𝓕, K, v₀, ρ, hsp, hL, hsm, h1, ⟨r1, r2, r3, r4, r5⟩, h3, h₀, h4, h5, h7, hv, hv'⟩ := hall V hV
  have hP : ∀ f : Building.Iso (bld hB) (bld hB), f.φ.φ '' (P : Set (NodedSurface.sigma Y).S) = P := fun f => (h7 f).2
  let R : TargetProj L := ⟨ℛ, O₁, r1, r2, r3, r4, r5⟩
  have hA : AnchorsOffAll 𝓕.𝔅 A := fun i y hy x hx => 𝓕.notMem_disc hx (Or.inl (mem_iUnion.2 ⟨i, hy⟩)) (h3 i y hy).2
  let g : ∀ c, MovingGerm (𝓕.T.F c) := 𝓕.T.movingGerm
  have hfin : ∀ c, Finite (markedPieces (α.data.pull e) (P : Set (NodedSurface.sigma Y).S) c).marks := fun c =>
    (admissible_markedPieces hB P.finite_toSet (disjoint_left.2 fun z hz => (h5 z hz).1) c).finite
  let _ : ∀ c, Fintype (markedPieces (α.data.pull e) (P : Set (NodedSurface.sigma Y).S) c).marks := fun c => Fintype.ofFinite _
  obtain ⟨D⟩ := 𝓕.nonempty_goodData K β g h₀ hP (mem_univ _) (fun _ _ _ => mem_univ _) (𝓕.eventually_goodAt K g hβ (𝓕.anchor_notMem_union hB fun i x hx => (h3 i x hx).2) hsp.split
    (fun z hz => (h5 z (h1 ▸ hz)).2.2.1) (fun i υ hυ => (h3 i υ hυ).1) h₀)
  have hD : D.O ∈ 𝓝 (𝓕.pZero N hB v₀) := by
    obtain ⟨V', h6, h7⟩ := D.isOpen
    rw [univ_inter] at h7
    exact h7 ▸ h6.mem_nhds (h7 ▸ D.mem)
  obtain ⟨U, u1, u2, u3, u4, u5⟩ := 𝓕.exists_isNear hβ R (K := K) h₀ hP hv (inter_mem hD (hbd 𝓕 hsm L R hβ h₀))
  have key : ∀ (p : (𝓕.PSp N hB) 0) (o o' : 𝓕.T.Par), o = o' → (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_nodal o) p.1).IsBuilding 3 (δ.δ 0).δ → (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_nodal o') p.1).IsBuilding 3 (δ.δ 0).δ := by
    rintro p o _ rfl h; exact h
  refine ⟨{
      I := I, fintypeI := inferInstance, Y := Y, B := _, hB := hB, N := N, L := L, R := R, A := A, P := P, 𝓕 := 𝓕, K := K, v₀ := v₀, h₀ := h₀, pts_eq := (by rw [h1]), hP := hP, hL := hL, anchor_spec := h3,
      stable := h4, con := fun z hz => ?_, hK := fun f => (h7 f).1, center_dom := hv, center_kap := hv', β := β, hβ := hβ, g := g, U := U, isOpen_U := u2, center_mem_U := u3, invariant_U := u4, near := u5,
      good := fun p hp => D.good p (u1 hp).1, building := fun p hp hr ht => ?_ }, rfl, ⟨α.transportIso le_rfl (δ.δ 0).pos _ e⟩, rfl, ρ, hsp⟩
  · exact h5 z (h1 ▸ hz)
  · obtain ⟨b1, b2⟩ := (u1 hp).2 hr
    exact key p _ _ (funext fun c => (optO_eq _ (b1 c)).symm) (b2 ht)

/-- **Every building over a closed manifold has full data for a chart with a natural family.** -/
theorem Building.exists_full_nat_chartData [T2Space Q] [CompactSpace Q] (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ X : ChartData δ, X.β = β ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top ∧ X.IsFull ∧ ∃ ρ, X.𝓕.IsNat ρ := by
  obtain ⟨X, h1, h2, h3, ρ, hρ⟩ := Building.exists_nat_chartData δ α hβ
  obtain ⟨U, a1, a2, a3, a4, -, -, h4⟩ := X.exists_isFull univ_mem
  exact ⟨X.withU U a1 a2 a3 a4, h1, h2, h3, h4, ρ, hρ⟩

end SFT
