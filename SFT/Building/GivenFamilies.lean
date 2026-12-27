/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Building.HalvedExists
import SFT.Building.FamConvPoints

/-!
# Families which are restrictions of other families

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4, 8.4 and 9.2.

* **`exists_famTarget_given`**: for small discs a given family with split deformations has the data `FamTarget`, if its additional points are visible or points of the second kind.
* **`exists_isBuilding_values'`**: for small discs the glued data near `v₀` are a building, if the glued map has values in `ℝ × Q`; here only the component of the map in `Q` is prescribed at `v₀`, and nothing about the angles.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck SFT.Filler

noncomputable section

namespace SFT

open BuildingDisks NodedSurface BuildingData SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {B' : BuildingData H (NodedSurface.sigma Y')}

/-- **The data `FamTarget` for a given family** with split deformations and small discs. -/
theorem exists_famTarget_given (hB' : B'.IsBuilding 3 (δ.δ 0).δ) : ∃ V : (NodedSurface.sigma Y').S → Set (NodedSurface.sigma Y').S, (∀ z, V z ∈ 𝓝 z) ∧
    ∀ (A : Anchors B') (_ : ∀ i, ∀ x ∈ A.Υ i, ¬ B'.IsTrivialCyl x ∧ x ∉ B'.special) {P' F' : Set (NodedSurface.sigma Y').S} (_ : P'.Finite)
      (_ : ∀ z ∈ P', (∀ i, z ∉ A.Υ i) ∧ (B'.IsVisible z ∨ B'.IsCylPoint z)) (𝓕' : BuildingFamily B' P' F') (_ : (⋃ i, (A.Υ i : Set (NodedSurface.sigma Y').S)) ⊆ F') (_ : ∀ c, IsSplit (𝓕'.S.G c).𝔡)
      (_ : ∀ z ∈ B'.punct ∪ (NodedSurface.sigma Y').nodalPts, (𝓕'.𝔅.chart z).symm '' closedBall 0 1 ⊆ V z)
      {N' : ℕ} (L' : BaseLoops B' N') {β' : ℝ → ℝ} (hβ' : IsCutoff β') {v₀' : (ZSp δ hB' N') 0}, IsCenter 𝓕'.𝔅 L' v₀' → Nonempty (FamTarget 𝓕' L' hβ' v₀') := by
  obtain ⟨V, hV, hbd⟩ := exists_isBuilding_model hB'
  refine ⟨V, hV, fun A hA {P' F'} hPf hP 𝓕' hAF hs hsm {N'} L' {β'} hβ' {v₀'} h₀ => ?_⟩
  have hPs : ∀ z ∈ P', z ∉ B'.special := fun z hz => (hP z hz).2.elim (fun h => h.not_special) fun h => h.not_special
  have hφ : IsProperEmbedding E L'.emb := IsProperEmbedding.of_compactSpace L'.smooth L'.embedding.injective L'.immersion
  obtain ⟨ℛ, O₁, r1, r2, r3, r4, r5⟩ := exists_contDiff_retraction hφ
  let R : TargetProj L' := ⟨ℛ, O₁, r1, r2, r3, r4, r5⟩
  obtain ⟨x₀, -⟩ := hB'.nontrivial 0 (Nat.zero_le _)
  obtain ⟨D₀⟩ : Nonempty (ConstraintType (E := E) L'.emb ℛ) := nonempty_constraintType H (B'.u x₀) hφ r1 r2 r3 r4 r5
  have hD : ∀ z, ∃ D : ConstraintType (E := E) L'.emb ℛ, z ∈ P' → ConstraintAt A hB' D z := fun z => by
    by_cases hz : z ∈ P'
    swap
    · exact ⟨D₀, fun h => absurd h hz⟩
    rcases (hP z hz).2 with h | h
    · obtain ⟨T, hT, hb⟩ := h.transversal
      obtain ⟨C⟩ := exists_sliceChart hφ r1 r2 r3 r4 r5 T
      exact ⟨.ofFirst T C, fun _ => ⟨hT, fun _ => ⟨h.not_cyl, hb⟩, fun r hr => absurd hr (by simp [ConstraintType.ofFirst])⟩⟩
    · obtain ⟨T, hT, hb⟩ := h.transversal
      obtain ⟨C⟩ := exists_sliceChart hφ r1 r2 r3 r4 r5 T
      exact ⟨.ofSecond T C (B'.a z - anchorMean A (flo hB' z) (flo hB' z).2), fun _ => ⟨hT, fun hl => absurd hl (by simp [ConstraintType.ofSecond]), fun r hr => ⟨h.cyl, Option.some.inj hr, hb⟩⟩⟩
  choose type htype using hD
  obtain ⟨K, k1, k2⟩ := exists_constraints_at hB' 𝓕'.𝔅 L' A (ℛ := ℛ) hPf.toFinset (fun z hz x hx => 𝓕'.notMem_disc hx (Or.inr (hPf.mem_toFinset.1 hz)) (hPs z (hPf.mem_toFinset.1 hz))) (fun z hz => (hP z (hPf.mem_toFinset.1 hz)).1) type
  refine ⟨{ center := h₀, split := hs, R := R, A := A, anchor_sub := hAF, anchor_spec := hA, K := K, pts_eq := by rw [k1, hPf.coe_toFinset], con := fun z hz => ?_, building := ?_ }⟩
  · rw [k1, hPf.mem_toFinset] at hz; rw [k2]; exact ⟨hPs z hz, htype z hz⟩
  · have key : ∀ (p : (𝓕'.PSp N' hB') 0) (o o' : 𝓕'.T.Par), o = o' → (glueBuilding β' 𝓕'.𝔅 L' (𝓕'.agrees_nodal o) p.1).IsBuilding 3 (δ.δ 0).δ → (glueBuilding β' 𝓕'.𝔅 L' (𝓕'.agrees_nodal o') p.1).IsBuilding 3 (δ.δ 0).δ := by
      rintro p o _ rfl h; exact h
    filter_upwards [hbd 𝓕' hsm L' R hβ' h₀] with p h1 hr ht
    obtain ⟨b1, b2⟩ := h1 hr
    exact key p _ _ (funext fun c => (optO_eq _ (b1 c)).symm) (b2 ht)

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)}

/-- **For small discs the glued data near `v₀` are a stable building, if the glued map has values in `ℝ × Q`.** At `v₀` only the component in `Q` of the map is prescribed. -/
theorem exists_isBuilding_values' (hB : B.IsBuilding 3 (δ.δ 0).δ) :
    ∃ V : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S, (∀ z, V z ∈ 𝓝 z) ∧
      ∀ {P F : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F) (_ : ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ V z)
        {N : ℕ} (L : BaseLoops B N) (_ : TargetProj L) {β : ℝ → ℝ} (_ : IsCutoff β) {v₀ : (ZSp δ hB N) 0} (_ : ∀ y ∉ B.punct, (mapOf δ 𝓕.𝔅 L hB v₀ y).2 = L.emb (B.u y)),
        ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), (∀ m, 0 ≤ p.1.1 m) →
          (∀ q ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1), q ∉ B.punct → (glueAt β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 q).2 ∈ range L.emb) → (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ := by
  obtain ⟨V, hV, h⟩ := exists_isBuilding_glueBuilding hB
  refine ⟨V, hV, fun {P F} 𝓕 h𝔅 {N} L R {β} hβ {v₀} h₀ => ?_⟩
  have hv : v₀ ∈ tgtSet 𝓕.𝔅 L hB (range L.emb) := fun y hy => ⟨B.u y, (h₀ y hy).symm⟩
  have h1 := eventually_tgtDom (hβ := hβ) (𝔅 := 𝓕.𝔅) (R := R) (hB := hB) hv (h 𝓕.𝔅 h𝔅 L R hβ (v₀ := v₀) h₀)
  have hc : ContinuousAt (fun p : (𝓕.PSp N hB) 0 => p.1) (𝓕.pZero N hB v₀) := continuous_fst.continuousAt
  have h2 : ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O := eventually_all.2 fun c =>
    (𝓕.tendsto_famPar (hB := hB) v₀ c).eventually ((𝓕.T.F c).isOpen_O.mem_nhds (𝓕.T.F c).zero_mem)
  have h3 : ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∀ c, PreservesOrientation (Y c) ((𝓕.S.G c).𝔡.j (p.2 c)) := eventually_all.2 fun c => by
    have h4 := eventually_preservesOrientation (X := Y c) ((𝓕.S.G c).𝔡.smooth 0 (𝓕.S.G c).𝔡.zero_mem) (𝓕.S.G c).𝔡.j_zero
    have h5 : ContinuousAt (fun p : (𝓕.PSp N hB) 0 => p.2 c) (𝓕.pZero N hB v₀) := ((continuous_apply c).comp continuous_snd).continuousAt
    exact h5.eventually h4
  filter_upwards [hc.eventually h1, h2, h3] with p a1 a2 a3 hr hval
  obtain ⟨b1, b2⟩ := a1 hr
  have hk := 𝓕.agrees_parO p
  have b3 := (b2 hr).2 (tgt_tgt hk b1) hk (fun c => by rw [𝓕.parO_snd (a2 c)]; exact a3 c) fun z hz => 𝓕.agrees_free (𝓕.parO p) hz
  have hx := mem_glueDom_of_tauDom b1.1.1
  refine (BuildingData.exists_glueIso (fun o => ((δ.δ 0).pos o).le) B (A := angleOf δ 𝓕.𝔅 hB p.1.2.2) (A' := angleOf δ 𝓕.𝔅 hB (tgt hβ 𝓕.𝔅 R hB p.1).2.2)
    (funext fun z => funext fun z' => (angleOf_tgt p.1 z z').symm) (isShape_withAngles 𝓕.𝔅 p.1.2.2) 𝓕.𝔅.𝒟 (gluePar_tgt p.1).symm (tgt_r p.1).symm (admissible_withAngles hx)
    ((Set.union_subset_iff.1 (𝓕.𝔅.free_subset_core _)) |> fun h => Set.union_subset h.1 h.2) rfl hk hk (fun q hq hqp => ?_) b3).choose
  have b4 : glueAt β 𝓕.𝔅 L hk (tgt hβ 𝓕.𝔅 R hB p.1) q = glueAt β 𝓕.𝔅 L hk p.1 q := by
    obtain ⟨s, hs⟩ := hval q hq hqp
    refine (glueAt_tgt hk b1.1 hq hqp).trans (Prod.ext rfl ?_)
    change R.toFun _ = _
    rw [← hs, R.apply_emb]
  refine ⟨(congrArg Prod.fst b4).symm, ?_⟩
  obtain ⟨s, hs⟩ := hval q hq hqp
  exact (glueQ_eq hk hs.symm).trans (glueQ_eq hk ((congrArg Prod.snd b4).trans hs.symm)).symm

end SFT
