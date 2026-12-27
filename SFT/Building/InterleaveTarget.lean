import SFT.Building.PiecesNearWalkFix
import SFT.Building.FamConvChange
import SFT.Building.RestrictTransition
import SFT.Perturbation.ProductPositionCharts

/-!
# Interleaving: one family of the limit and its restrictions to the parts

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4, Theorem 3.12, Lecture 12.1; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.3.

* `exists_famTarget_of`: a given family with small discs has the data `FamTarget`, by which sequences are written in its coordinates.
* `BuildingData.IsRestr.isVisible`, `BuildingData.IsRestr.isCylPoint`: points of the first and of the second kind of a building are such points of a building which lies in it.
* **`exists_family_with_parts`**: for a building `B` and finitely many buildings `C_c` which lie in it there is a natural family of `B` which has data `FamTarget`, and whose restrictions to all `C_c` have such data.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck MarkedSurface

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. Points of the first and of the second kind -/

section Points

variable {I I' : Type} [Finite I] [Finite I'] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {Y' : I' → NodalSurface 0} {C : BuildingData H (NodedSurface.sigma Y')} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}

/-- The derivative of a composition with an embedding. -/
theorem NodedSurface.IsEmb.bijective_mfderiv_comp (he : NodedSurface.IsEmb (X := NodedSurface.sigma Y) (Y := NodedSurface.sigma Y') e) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : (NodedSurface.sigma Y).S → V} {y : (NodedSurface.sigma Y').S}
    (h3 : Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, V) g (e y))) : Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, V) (g ∘ e) y) := by
  have h5 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) g (e y) := mdifferentiableAt_of_mfderiv_injective h3.1
  obtain ⟨k, g1, g2⟩ := he.inv y
  have he' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) e y := (he.smooth y).mdifferentiableAt (by simp)
  have h7 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) k (e y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) e y) = ContinuousLinearMap.id ℝ E2 := by
    rw [← mfderiv_comp y (g2.mdifferentiableAt (by simp)) he', show k ∘ e = _root_.id from funext g1]
    exact mfderiv_id
  have key : ∀ A G : E2 →L[ℝ] E2, G.comp A = ContinuousLinearMap.id ℝ E2 → Bijective A := fun A G h => by
    have h1 : Injective A := fun a b hab => ((DFunLike.congr_fun h a).symm.trans (congrArg G hab)).trans (DFunLike.congr_fun h b)
    exact ⟨h1, LinearMap.surjective_of_injective (f := A.toLinearMap) h1⟩
  rw [mfderiv_comp y h5 he']
  exact h3.comp (key (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) e y) _ h7)

variable (hR : C.IsRestr B e)
include hR

theorem BuildingData.IsRestr.special_of (y : (NodedSurface.sigma Y').S) (h : y ∈ C.special) : e y ∈ B.special := (hR.special y).2 h

/-- Points of the first kind. -/
theorem BuildingData.IsRestr.isVisible {y : (NodedSurface.sigma Y').S} (ht : C.IsTrivialCyl y → B.IsTrivialCyl (e y)) (h : B.IsVisible (e y)) : C.IsVisible y where
  not_special h' := h.not_special (hR.special_of y h')
  not_cyl h' := h.not_cyl (ht h')
  off_circles := by
    rintro ⟨z, P, h1, γ, h2, h3⟩
    exact h.off_circles ⟨e z, P, by rw [← hR.orbit]; exact h1, γ, h2, by rw [← hR.u]; exact h3⟩
  off_values := by
    rintro ⟨z, h1, h2⟩
    exact h.off_values ⟨e z, hR.special_of z h1, by rw [← hR.u, ← hR.u]; exact h2⟩
  transversal := by
    obtain ⟨T, h1, h2⟩ := h.transversal
    refine ⟨T, h1.trans (hR.u y).symm, ?_⟩
    rw [show (fun x => T.h (C.u x)) = (fun x => T.h (B.u x)) ∘ e from funext fun x => by rw [comp_apply, hR.u]]
    exact hR.emb.bijective_mfderiv_comp h2

/-- Points of the second kind. -/
theorem BuildingData.IsRestr.isCylPoint {y : (NodedSurface.sigma Y').S} (ht : B.IsTrivialCyl (e y) → C.IsTrivialCyl y) (h : B.IsCylPoint (e y)) : C.IsCylPoint y where
  not_special h' := h.not_special (hR.special_of y h')
  cyl := ht h.cyl
  transversal := by
    obtain ⟨T, h1, h2⟩ := h.transversal
    refine ⟨T, h1.trans (hR.u y).symm, ?_⟩
    rw [show (fun x => (C.a x, T.h (C.u x))) = (fun x => (B.a x, T.h (B.u x))) ∘ e from funext fun x => by rw [comp_apply, hR.u, hR.a]]
    exact hR.emb.bijective_mfderiv_comp h2

end Points

/-! ## 2. The data for a given family -/

/-- **A given family with small discs has the data `FamTarget`.** The points `P'` are of the first or of the second kind; the anchors lie in the set `F'` of the family. -/
theorem exists_famTarget_of [CompactSpace Q] {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {B' : BuildingData H (NodedSurface.sigma Y')} (hB' : B'.IsBuilding 3 (δ.δ 0).δ) :
    ∃ V : (NodedSurface.sigma Y').S → Set (NodedSurface.sigma Y').S, (∀ z, V z ∈ 𝓝 z) ∧ ∀ (A : Anchors B') (_ : ∀ i, ∀ x ∈ A.Υ i, ¬ B'.IsTrivialCyl x ∧ x ∉ B'.special) {P' F' : Set (NodedSurface.sigma Y').S} (_ : P'.Finite)
      (_ : ∀ z ∈ P', (∀ i, z ∉ A.Υ i) ∧ (B'.IsVisible z ∨ B'.IsCylPoint z)) (_ : (⋃ i, (A.Υ i : Set (NodedSurface.sigma Y').S)) ⊆ F') (𝓕' : BuildingFamily B' P' F') (_ : ∀ c, IsSplit (𝓕'.S.G c).𝔡)
      (_ : ∀ z ∈ B'.punct ∪ (NodedSurface.sigma Y').nodalPts, (𝓕'.𝔅.chart z).symm '' closedBall 0 1 ⊆ V z) {N' : ℕ} (L' : BaseLoops B' N') {β' : ℝ → ℝ} (hβ' : IsCutoff β') {v₀' : (ZSp δ hB' N') 0}, IsCenter 𝓕'.𝔅 L' v₀' → Nonempty (FamTarget 𝓕' L' hβ' v₀') := by
  classical
  obtain ⟨V, hV, hbd⟩ := exists_isBuilding_model hB'
  refine ⟨V, hV, fun A hA P'₀ F' hfin hP hAF 𝓕' hs hsm N' L' β' hβ' v₀' h₀ => ?_⟩
  obtain ⟨P', rfl⟩ := hfin.exists_finset_coe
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
  obtain ⟨K, k1, k2⟩ := exists_constraints_at hB' 𝓕'.𝔅 L' A (ℛ := ℛ) P' (fun z hz x hx => 𝓕'.notMem_disc hx (Or.inr hz) (hPs z hz)) (fun z hz => (hP z hz).1) type
  refine ⟨{ center := h₀, split := hs, R := R, A := A, anchor_sub := hAF, anchor_spec := hA, K := K, pts_eq := by rw [k1], con := fun z hz => ?_, building := ?_ }⟩
  · rw [k1] at hz; rw [k2]; exact ⟨hPs z hz, htype z hz⟩
  · have key : ∀ (p : (𝓕'.PSp N' hB') 0) (o o' : 𝓕'.T.Par), o = o' → (glueBuilding β' 𝓕'.𝔅 L' (𝓕'.agrees_nodal o) p.1).IsBuilding 3 (δ.δ 0).δ → (glueBuilding β' 𝓕'.𝔅 L' (𝓕'.agrees_nodal o') p.1).IsBuilding 3 (δ.δ 0).δ := by
      rintro p o _ rfl h; exact h
    filter_upwards [hbd 𝓕' hsm L' R hβ' h₀] with p h1 hr ht
    obtain ⟨b1, b2⟩ := h1 hr
    exact key p _ _ (funext fun c => (optO_eq _ (b1 c)).symm) (b2 ht)

/-! ## 3. One family for a building and its parts -/

/-- **One natural family of `B`, whose restrictions to all buildings `C_c` have data `FamTarget`.** The `C_c` lie in `B` and have the same trivial cylinders. -/
theorem exists_family_with_parts [CompactSpace Q] {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (hB : B.IsBuilding 3 (δ.δ 0).δ) {K : Type} [Finite K] {I' : K → Type} [∀ c, Fintype (I' c)]
    {Y' : ∀ c, I' c → NodalSurface 0} {C : ∀ c, BuildingData H (NodedSurface.sigma (Y' c))} {e : ∀ c, (NodedSurface.sigma (Y' c)).S → (NodedSurface.sigma Y).S} (hC : ∀ c, (C c).IsBuilding 3 (δ.δ 0).δ) (hR : ∀ c, (C c).IsRestr B (e c))
    (hq : ∀ c y y', (C c).IsIface y y' → (e c y).1 = (e c y').1) (ht : ∀ c y, (C c).IsTrivialCyl y ↔ B.IsTrivialCyl (e c y)) {U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S} (hU : ∀ z, U z ∈ 𝓝 z) :
    ∃ (P F : Set (NodedSurface.sigma Y).S) (𝓕 : BuildingFamily B P F) (ρ : ℝ) (q : ∀ c, (𝓕.S.G c).𝔡.E ≃ₗ[ℂ] (markedPieces B P c).H1), 𝓕.IsNat ρ ∧ OneOnCyl B P ∧ (∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ U z) ∧
      ∀ {N : ℕ} (L : BaseLoops B N) (hL : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z') {β : ℝ → ℝ} (hβ : IsCutoff β) {v₀ : (ZSp δ hB N) 0} (_ : IsCenter 𝓕.𝔅 L v₀), Nonempty (FamTarget 𝓕 L hβ v₀) ∧
        ∀ c, ∃ (𝔭 : PieceEmbs (e c)) (𝓕' : BuildingFamily (C c) (e c ⁻¹' P) (e c ⁻¹' F)) (κ : IfacePair (C c) → ℤ) (lam : 𝓕.DefPar →L[ℂ] 𝓕'.DefPar), DiscRestr 𝓕'.𝔅 𝓕.𝔅 (e c) ∧
          (∀ z, B.IsIface (e c z.1.1) (e c z.1.2) → κ z = 0) ∧ DefRestr q 𝔭 lam ∧
          Nonempty (FamTarget 𝓕' (L.restr hL (hR c) (hC c)) hβ ((hR c).resZ (hC c) hB κ v₀)) := by
  classical
  obtain ⟨A, -, hA⟩ := exists_anchors hB
  choose A' _ hA' using fun c => exists_anchors (hC c)
  obtain ⟨V, hV, hVt⟩ := exists_famTarget_of hB
  choose V' hV' hVt' using fun c => exists_famTarget_of (hC c)
  let F : Set (NodedSurface.sigma Y).S := (⋃ i, (A.Υ i : Set (NodedSurface.sigma Y).S)) ∪ ⋃ c, e c '' ⋃ i, ((A' c).Υ i : Set (NodedSurface.sigma (Y' c)).S)
  have hF : F.Finite := (finite_iUnion fun i => (A.Υ i).finite_toSet).union (finite_iUnion fun c => (finite_iUnion fun i => ((A' c).Υ i).finite_toSet).image _)
  obtain ⟨P, h1, -, h3, h4, h5⟩ := exists_oneOnCyl hB hF
  have hPs : Disjoint (P : Set (NodedSurface.sigma Y).S) B.special := h1.mono_right subset_union_left
  have hPF : ∀ z ∈ P, z ∉ F := fun z hz h => disjoint_left.1 h1 (Finset.mem_coe.2 hz) (.inr h)
  have hU' : ∀ z, (U z ∩ V z) ∩ ⋂ c, {q | ∀ y, e c y = z → q ∈ e c '' V' c y} ∈ 𝓝 z := fun z => inter_mem (inter_mem (hU z) (hV z)) (iInter_mem.2 fun c => by
    by_cases hz : ∃ y, e c y = z
    · obtain ⟨y, rfl⟩ := hz
      refine mem_of_superset ((hR c).emb.emb.isOpenMap.image_mem_nhds (hV' c y)) fun q hq y' hy' => ?_
      rwa [(hR c).emb.injective hy']
    · exact mem_of_superset univ_mem fun q _ y hy => absurd ⟨y, hy⟩ hz)
  obtain ⟨𝓕, ρ, hn, hsm⟩ := exists_nat_buildingFamily hB P.finite_toSet hPs h3 hF hU'
  refine ⟨P, F, 𝓕, ρ, fun c => (hn.natural c).choose, hn, h4, fun z hz => (hsm z hz).trans (inter_subset_left.trans inter_subset_left), fun {N} L hL {β} hβ {v₀} h₀ => ⟨?_, fun c => ?_⟩⟩
  · exact hVt A hA P.finite_toSet (fun z hz => ⟨fun i hi => hPF z hz (.inl (mem_iUnion.2 ⟨i, hi⟩)), h5 z hz⟩) subset_union_left 𝓕 hn.split (fun z hz => (hsm z hz).trans (inter_subset_left.trans inter_subset_right)) L hβ h₀
  · obtain ⟨𝔭, 𝓕', κ, -, hnat, hD, -, hκ, hcent, -, -⟩ := hn.exists_restriction hB (hC c) P.finite_toSet hPs h3 (hR c) (hq c) L hL h₀
    obtain ⟨lam, hlam⟩ := exists_defRestr hn.natural (fun c' => (hnat c').1) (hR c) 𝔭
    refine ⟨𝔭, 𝓕', κ, lam, hD, hκ, hlam, hVt' c (A' c) (hA' c) (P.finite_toSet.preimage (hR c).emb.injective.injOn) (fun z hz => ⟨fun i hi => hPF _ hz (.inr (mem_iUnion.2 ⟨c, z, mem_iUnion.2 ⟨i, hi⟩, rfl⟩)), ?_⟩) ?_ 𝓕' (fun c' => (hnat c').2) (fun z hz => ?_) _ hβ hcent⟩
    · exact (h5 _ hz).imp (fun h => (hR c).isVisible (ht c z).1 h) fun h => (hR c).isCylPoint (ht c z).2 h
    · exact fun z hz => .inr (mem_iUnion.2 ⟨c, z, hz, rfl⟩)
    · rintro _ ⟨w, hw, rfl⟩
      have k1 := mem_iInter.1 (hsm (e c z) ((hR c).mem_ends (hC c) hz) ⟨w, hw, rfl⟩).2 c z rfl
      rw [← hD z hz w hw] at k1
      exact ((hR c).emb.injective.mem_set_image).1 k1

end SFT
