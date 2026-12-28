import SFT.Invariance.FloorGerm
import SFT.Invariance.BlockJoin
import SFT.Invariance.MarkedPerturbation
import SFT.Perturbation.ProductPositionReduced
import SFT.Lift.SignedBoundary

/-!
# The branches of a perturbation with a marked sphere at a solution, floor by floor

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 18.

`Λ` is a perturbation for the buildings with a marked sphere, given by the consistent perturbation `Λ₀` below the marked sphere and by `Λ₁` above it (`MarkedPerturbation`), and `α` is a solution. Near `α` the weights are the products of the weights at the floors: `Λ` at the floor of the marked sphere, `Λ₀` below and `Λ₁` above. The same is shown for the branches.

* `ConsistentPerturbation.isSolutionFor_floorBlock`: a floor is a solution if its pieces are solutions; `ConsistentPerturbation.eventually_product`: the product formula holds near a solution, on its stratum;
* `MarkedPerturbation.isSolutionFor_floor`: the floors of a solution are solutions for `Λ`, `Λ₀`, `Λ₁`;
* **`MarkedPerturbation.exists_branch_product_floor`**: every solution has a germ of variations together with its floors, for which `∑_L w(L) S(L) = ∏_i ∑_{L_i} w_i(L_i) S_i(L_i)` whenever `S(L) = ∏_i S_i(L_i)` for the operators `L` which restrict to the `L_i`;
* **`MarkedPerturbation.exists_branch_product_join`**: the same for a joined building with the lower floor `v` and the upper floor `u`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. Floors of solutions of a consistent perturbation -/

/-- The product formula of a consistent perturbation at a building, together with its hypothesis on the pieces. -/
def HasPieceProduct (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (γ : Building H 3 (δ.δ 0).δ) : Prop :=
  (∀ p : γ.floorPieces, buildingClass δ (γ.piece p) ∈ 𝒰) ∧ ∀ e : γ.Forms, IsProductAt (Λ (formClass γ e)) (fun _ => Λ) e

namespace ConsistentPerturbation

variable {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (h : ConsistentPerturbation R 𝒰 Λ)

include h in
/-- **A floor whose pieces are solutions is a solution.** -/
theorem isSolutionFor_floorBlock {α : Building H 3 (δ.δ 0).δ} {i : ℕ} (hi : i ≤ α.data.top) (hs : ∀ p : α.floorPieces, pieceFloor p = i → IsSolutionFor 𝒰 Λ (α.piece p)) : IsSolutionFor 𝒰 Λ (α.floorBlock hi) := by
  obtain ⟨φ, -, h2, h3⟩ := α.exists_pieces_floorBlock hi
  refine (h.solution_iff _).2 ⟨fun y hy => absurd hy (not_isTrivialCyl_floorBlock hi y), fun q => ?_⟩
  obtain ⟨f⟩ := buildingClass_eq.1 (h3 q).1
  exact (hs _ ((h2 _).1 ⟨q, rfl⟩)).iso ⟨f.symm⟩

variable (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F)

include h hR hF in
/-- **The product formula near a solution**: it holds for all buildings near the solution `w` with the same number of floors. -/
theorem eventually_product {w : Building H 3 (δ.δ 0).δ} (hw : IsSolutionFor 𝒰 Λ w) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ w) :
    ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → γ.data.top = w.data.top → HasPieceProduct 𝒰 Λ γ := by
  obtain ⟨N, Φ, hΦ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (hΦ.linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ))
  obtain ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, e, hface, 𝔓, he, -⟩ := h.exists_branch_product hR hF 𝒜 hw hx
  have h1 : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), ∀ b, R.g (𝔤.ptb b u) ∈ 𝒰 := eventually_all.2 fun b => by
    have h3 := (VarGerm.continuousAt_ptb (𝔤 := 𝔤) b).tendsto
    rw [𝔤.ptb_zero] at h3
    exact ((continuous_g R).continuousAt.tendsto.comp h3).eventually (h.isOpen.mem_nhds ((he b) ▸ (h.isSol_piece hw (e b)).1))
  filter_upwards [hface.onto_face _ h1, (R.isOpen_over h.isOpen).mem_nhds (show R.g _ ∈ 𝒰 from hx ▸ hw.1), T.iso.base.isOpen_source.mem_nhds T.mem] with y h2 h3 h4 γ hγ ht
  obtain ⟨u, ⟨h6, h7⟩, rfl⟩ := h2 (by rw [degIndex_eq_top hγ, degIndex_eq_top hx, ht])
  obtain ⟨e', he'⟩ := hface.pieces u h7
  obtain ⟨f⟩ := buildingClass_eq.1 ((buildingClass_bld T h4).trans hγ)
  obtain ⟨ε, hε⟩ := exists_equiv_pieces_of_iso f
  have h9 : ∀ p : γ.floorPieces, buildingClass δ (γ.piece p) ∈ 𝒰 := fun p => by
    obtain ⟨p, rfl⟩ := ε.surjective p
    obtain ⟨b, rfl⟩ := e'.surjective p
    rw [← hε]
    exact (g_of_restrictsTo (he' b) (𝔓.mem_Vb b u h7)) ▸ h6 b
  exact ⟨h9, h.product γ (hγ ▸ h3) h9⟩

end ConsistentPerturbation

/-! ## 2. Floors of solutions of a perturbation with a marked sphere -/

namespace MarkedPerturbation

variable {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁)

include h h₀ h₁ in
/-- **The floors of a solution are solutions**: for `Λ` the floor of the marked sphere, for `Λ₀` the floors below it, and for `Λ₁` the floors above it. -/
theorem isSolutionFor_floor {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {i : ℕ} (hi : i ≤ α.data.top) :
    (i = α.sphereFloor → IsSolutionFor 𝒰 Λ (α.floorBlock hi)) ∧ (i < α.sphereFloor → IsSolutionFor 𝒰₀ Λ₀ (α.floorBlock hi)) ∧ (α.sphereFloor < i → IsSolutionFor 𝒰₁ Λ₁ (α.floorBlock hi)) := by
  obtain ⟨-, h2, h3, h4⟩ := (h.solution_iff α (h.isMarked hα) (h.ncard_mark_eq hα)).1 hα
  exact ⟨fun h5 => by subst h5; exact h2, fun h5 => h₀.isSolutionFor_floorBlock hi fun p hp => h3 p (hp ▸ h5), fun h5 => h₁.isSolutionFor_floorBlock hi fun p hp => h4 p (hp ▸ h5)⟩

/-- The floor of the marked sphere is the floor whose building has a marked sphere. -/
theorem _root_.SFT.Building.IsMarked.sphereFloor_eq_of_floorBlock {γ : Building H 3 (δ.δ 0).δ} (hγ : γ.IsMarked) {i : ℕ} (hi : i ≤ γ.data.top) (hm : (γ.floorBlock hi).IsMarked) : γ.sphereFloor = i := by
  obtain ⟨y, hy, -⟩ := hm.exists_sphere le_rfl (δ.δ 0).pos
  have hA := agree_part (γ.isPart_floorPart hi)
  rw [← hγ.floor_eq ((hA.sphereMark y).2 hy)]
  exact (γ.dom.incl_mem (γ.isPart_floorPart hi).clopen y).1

include h in
/-- **The product formula for the floors** at a building in `𝒰`, if the floors satisfy the conditions of the product formulas. -/
theorem isProductAt_floors {γ : Building H 3 (δ.δ 0).δ} {s : ℕ} (hs : γ.sphereFloor = s) (hγ : buildingClass δ γ ∈ 𝒰)
    (hfl : ∀ i (hi : i ≤ γ.data.top), (i = s → buildingClass δ (γ.floorBlock hi) ∈ 𝒰) ∧ (i < s → HasPieceProduct 𝒰₀ Λ₀ (γ.floorBlock hi)) ∧ (s < i → HasPieceProduct 𝒰₁ Λ₁ (γ.floorBlock hi))) (e : γ.Forms) :
    @IsProductAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ γ γ.floorPartition (Λ (formClass γ e)) (fun i : Fin (γ.data.top + 1) => blockWeight Λ₀ Λ₁ Λ s i.1) e := by
  subst hs
  have key : ∀ (p : γ.floorPieces) (𝒱 : Set (BldSpace δ)) (Θ : FormSpace δ → ℚ≥0), HasPieceProduct 𝒱 Θ (γ.floorBlock (γ.isBuilding.floor_le (Building.pieceBase p))) → buildingClass δ (γ.piece p) ∈ 𝒱 := fun p 𝒱 Θ h1 => by
    obtain ⟨φ, -, h2, h3⟩ := γ.exists_pieces_floorBlock (γ.isBuilding.floor_le (Building.pieceBase p))
    obtain ⟨q, hq⟩ := (h2 p).2 rfl
    have h4 := h1.1 q
    rwa [(h3 q).1, hq] at h4
  refine isProductAt_floor (h.product γ hγ ((hfl _ γ.sphereFloor_le).1 rfl) (fun p hp => key p _ _ ((hfl _ _).2.1 hp)) (fun p hp => key p _ _ ((hfl _ _).2.2 hp)) e) fun i hi hne e' => ?_
  rcases lt_or_gt_of_ne hne with h1 | h1
  · rw [blockWeight_lt h1]; exact ((hfl i hi).2.1 h1).2 e'
  · rw [blockWeight_gt h1]; exact ((hfl i hi).2.2 h1).2 e'

variable (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F)

set_option maxHeartbeats 8000000 in
include h h₀ h₁ hR hF in
/-- **Every solution has a germ of variations together with its floors for which the branches multiply.** The parts `b` of the germ are the floors `e(b)` of the solution `α`, as buildings of height one; the weights at the part `b` are those of `Λ` if `e(b)` is the floor of the marked sphere, of `Λ₀` below it, and of `Λ₁` above it. -/
theorem exists_branch_product_floor {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) :
    letI P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι)
      (e : 𝒥 ≃ Fin (α.data.top + 1)), IsFaceGerm T xb Tb 𝔤 ∧ PieceVariations T xb Tb 𝒜 𝔤 ∧ (∀ w, scDeriv 𝔤.U 𝔤.g 0 w = 0 → ∀ b, scDeriv 𝔤.U (𝔤.gb b) 0 w = 0) ∧ (∀ b, R.g (R.S.A.X.PObj.levelVal 1 (xb b)) = buildingClass δ (α.floorBlock (Nat.lt_succ_iff.1 (e b).2))) ∧
        (∀ u ∈ 𝔤.U, ∀ b, ∃ c : (T.bld (𝔤.pt u)).floorPieces, pieceFloor c = (e b).1 ∧ RestrictsTo T (Tb b) (𝔤.pt u) (𝔤.ptb b u) c fun w w' => ((𝔤.cb b) w').2 = 𝔤.n b u (𝔤.c w).2) ∧
        (∀ u ∈ 𝔤.U, ∀ b (hb : (e b).1 ≤ (T.bld (𝔤.pt u)).data.top), R.g (𝔤.ptb b u) = buildingClass δ ((T.bld (𝔤.pt u)).floorBlock hb)) ∧
        (𝔤.IsProductAlong (pullΛ R Λ) fun b => pullΛ R (blockWeight Λ₀ Λ₁ Λ α.sphereFloor (e b))) ∧ (∀ 𝔓 : PieceVariations T xb Tb 𝒜 𝔤, (𝔓.toPartGerm hR hF.1.1.1).Supports (pullΛ R Λ) fun b => pullΛ R (blockWeight Λ₀ Λ₁ Λ α.sphereFloor (e b))) ∧
        ∀ {K : Type} [CommSemiring K] (c : ℚ≥0 →+* K) (S : (R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}) → K) (Sb : ∀ b, (R.S.A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 (xb b)}) → K),
          (∀ L ∈ (linearization R.F (pullΛ R Λ) x).support, ∀ Lb, (∀ b, Lb b ∈ (linearization R.F (pullΛ R (blockWeight Λ₀ Λ₁ Λ α.sphereFloor (e b))) (xb b)).support) → 𝔤.Related L Lb → S L = ∏ b, Sb b (Lb b)) →
            ((linearization R.F (pullΛ R Λ) x).sum fun L q => c q * S L) = ∏ b, (linearization R.F (pullΛ R (blockWeight Λ₀ Λ₁ Λ α.sphereFloor (e b))) (xb b)).sum fun L q => c q * Sb b L := by
  letI P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  have hs : IsSection R.S.A.P R.F := hF.1.1.1
  have hαm := h.isMarked hα
  obtain ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, e, h1, 𝔓, hdg, hxb, hfl⟩ := exists_faceGerm_floor hR hs 𝒜 ((h.solution_iff α hαm (h.ncard_mark_eq hα)).1 hα).1 hx (h.mem_smoothSet hR hF hα hx)
  have hsol := fun b => h.isSolutionFor_floor h₀ h₁ hα (Nat.lt_succ_iff.1 (e b).2)
  -- representations by sections
  have hrep : ∀ b, HasRepNear (pullΛ R (blockWeight Λ₀ Λ₁ Λ α.sphereFloor (e b))) (R.S.A.X.PObj.levelVal 1 (xb b)) := fun b => by
    rcases lt_trichotomy (e b).1 α.sphereFloor with h3 | h3 | h3
    · rw [blockWeight_lt h3]
      exact (scPlusGermClass R.S.A).hasRepNear (h₀.multi.2 _ (show R.g _ ∈ 𝒰₀ from (hxb b).symm ▸ ((hsol b).2.1 h3).1))
    · rw [h3, blockWeight_self]
      exact (scPlusGermClass R.S.A).hasRepNear (h.multi.2 _ (show R.g _ ∈ 𝒰 from (hxb b).symm ▸ ((hsol b).1 h3).1))
    · rw [blockWeight_gt h3]
      exact (scPlusGermClass R.S.A).hasRepNear (h₁.multi.2 _ (show R.g _ ∈ 𝒰₁ from (hxb b).symm ▸ ((hsol b).2.2 h3).1))
  have hrepx : HasRepNear (pullΛ R Λ) (R.S.A.X.PObj.levelVal 1 x) := (scPlusGermClass R.S.A).hasRepNear (h.multi.2 _ (show R.g _ ∈ 𝒰 from hx.symm ▸ hα.1))
  have hpos : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x)) := by rw [pullΛ_section hR hs Λ hx]; exact hα.2
  -- the floors near `x`
  have hnear : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), ∀ b, ∀ γ : Building H 3 (δ.δ 0).δ, R.g (𝔤.ptb b u) = buildingClass δ γ → γ.data.top = 0 →
      ((e b).1 = α.sphereFloor → buildingClass δ γ ∈ 𝒰) ∧ ((e b).1 < α.sphereFloor → HasPieceProduct 𝒰₀ Λ₀ γ) ∧ (α.sphereFloor < (e b).1 → HasPieceProduct 𝒰₁ Λ₁ γ) := eventually_all.2 fun b => by
    have h3 := (VarGerm.continuousAt_ptb (𝔤 := 𝔤) b).tendsto
    rw [𝔤.ptb_zero] at h3
    have ht : (α.floorBlock (Nat.lt_succ_iff.1 (e b).2)).data.top = 0 := top_floorBlock _
    rcases lt_trichotomy ((e b).1) α.sphereFloor with h4 | h4 | h4
    · filter_upwards [h3.eventually (h₀.eventually_product hR hF ((hsol b).2.1 h4) (hxb b))] with u hu γ h5 h6
      exact ⟨fun h7 => absurd h7 h4.ne, fun _ => hu γ h5 (h6.trans ht.symm), fun h7 => absurd h7 h4.not_gt⟩
    · filter_upwards [((continuous_g R).continuousAt.tendsto.comp h3).eventually (h.isOpen.mem_nhds ((hxb b).symm ▸ ((hsol b).1 h4).1))] with u hu γ h5 h6
      exact ⟨fun _ => h5 ▸ hu, fun h7 => absurd h4 h7.ne, fun h7 => absurd h4 h7.ne'⟩
    · filter_upwards [h3.eventually (h₁.eventually_product hR hF ((hsol b).2.2 h4) (hxb b))] with u hu γ h5 h6
      exact ⟨fun h7 => absurd h7 h4.ne', fun h7 => absurd h7 h4.not_gt, fun _ => hu γ h5 (h6.trans ht.symm)⟩
  have h𝒰 : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), R.g (𝔤.pt u) ∈ 𝒰 := by
    have h3 := 𝔤.continuousAt_pt.tendsto
    rw [𝔤.pt_zero] at h3
    exact ((continuous_g R).continuousAt.tendsto.comp h3).eventually (h.isOpen.mem_nhds (hx.symm ▸ hα.1))
  -- the product along the germ
  have hpa : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), u ∈ 𝔤.U → ∃ e' : 𝒥 ≃ (T.bld (𝔤.pt u)).floorPieces, (∀ b, RestrictsTo T (Tb b) (𝔤.pt u) (𝔤.ptb b u) (e' b) fun w w' => ((𝔤.cb b) w').2 = 𝔤.n b u (𝔤.c w).2) ∧
      ∀ e₁ : (T.bld (𝔤.pt u)).Forms, IsProductAt (Λ (formClass (T.bld (𝔤.pt u)) e₁)) (fun p => blockWeight Λ₀ Λ₁ Λ α.sphereFloor (e (e'.symm p))) e₁ := by
    filter_upwards [hnear, h𝒰] with u hu hu' hU
    obtain ⟨e', hf', he', hclass⟩ := hfl u hU
    let γ := T.bld (𝔤.pt u)
    have hγ : buildingClass δ γ ∈ 𝒰 := (buildingClass_bld T (𝔓.mem_V u hU)).symm ▸ hu'
    have hall : ∀ i (hi : i ≤ γ.data.top), ∃ b, (e b).1 = i := fun i hi =>
      ⟨e'.symm (⟨i, Nat.lt_succ_iff.2 hi⟩ : Fin (γ.data.top + 1)), (hf' _).symm.trans ((congrArg pieceFloor (e'.apply_symm_apply _)).trans (floor_base_floor _))⟩
    have hle : ∀ b, (e b).1 ≤ γ.data.top := fun b => hf' b ▸ γ.isBuilding.floor_le _
    have hsf : γ.sphereFloor = α.sphereFloor := by
      let b₀ : 𝒥 := e.symm ⟨α.sphereFloor, Nat.lt_succ_iff.2 α.sphereFloor_le⟩
      have hb₀ : (e b₀).1 = α.sphereFloor := congrArg Fin.val (Equiv.apply_symm_apply e _)
      have h3 := (hu b₀ _ (hclass b₀ (hle b₀)) (top_floorBlock _)).1 hb₀
      exact ((mem_markedSet.1 (h.sub hγ)).sphereFloor_eq_of_floorBlock (hle b₀) (mem_markedSet.1 (h.sub h3))).trans hb₀
    refine ⟨e', he', fun e₁ => ?_⟩
    have h3 := h.isProductAt_floors hsf hγ (fun i hi => by
      obtain ⟨b, rfl⟩ := hall i hi
      exact hu b _ (hclass b hi) (top_floorBlock _)) e₁
    have h4 : (fun p => blockWeight Λ₀ Λ₁ Λ α.sphereFloor (e (e'.symm p))) = fun i : γ.floorPieces => blockWeight Λ₀ Λ₁ Λ α.sphereFloor (Fin.val (n := γ.data.top + 1) i) := funext fun p => by
      exact congrArg (blockWeight Λ₀ Λ₁ Λ α.sphereFloor) ((hf' _).symm.trans ((congrArg pieceFloor (e'.apply_symm_apply p)).trans (floor_base_floor p)))
    exact h4 ▸ h3
  have hres : ∀ u ∈ 𝔤.U, ∀ b, ∃ c : (T.bld (𝔤.pt u)).floorPieces, pieceFloor c = (e b).1 ∧ RestrictsTo T (Tb b) (𝔤.pt u) (𝔤.ptb b u) c fun w w' => ((𝔤.cb b) w').2 = 𝔤.n b u (𝔤.c w).2 := fun u hu b => by
    obtain ⟨e', hf', he', -⟩ := hfl u hu
    exact ⟨e' b, hf' b, he' b⟩
  have hcls : ∀ u ∈ 𝔤.U, ∀ b (hb : (e b).1 ≤ (T.bld (𝔤.pt u)).data.top), R.g (𝔤.ptb b u) = buildingClass δ ((T.bld (𝔤.pt u)).floorBlock hb) := fun u hu => by
    obtain ⟨-, -, -, h3⟩ := hfl u hu
    exact h3
  have hprod := isProductAlong_of_isProductAt (Λ := Λ) (Λb := fun b => blockWeight Λ₀ Λ₁ Λ α.sphereFloor (e b)) 𝔓 hpa
  refine ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, e, h1, 𝔓, hdg, hxb, hres, hcls, hprod, fun 𝔓' => supports_of_isProductAt (Λ := Λ) (Λb := fun b => blockWeight Λ₀ Λ₁ Λ α.sphereFloor (e b)) 𝔓' hR hs hpa, fun c S Sb hS => ?_⟩
  exact 𝔤.sum_linearization_eq_prod hF (fun b _ hu => 𝔓.n_f hR hs b hu) hprod (nonempty_localLinData_of_hasRepNear hrepx).some (fun b => (nonempty_localLinData_of_hasRepNear (hrep b)).some) hpos c hS

set_option maxHeartbeats 8000000 in
include h h₀ h₁ hR hF in
/-- **The branches at a joined building** with the lower floor `v` and the upper floor `u`, both without trivial cylinders. There is a germ of variations of the object `x` over the joined building with exactly two parts `bv`, `bu`, which lie over `v` and `u`, such that `∑_L w(L) S(L) = (∑_{L_v} w_v(L_v) S_v(L_v)) (∑_{L_u} w_u(L_u) S_u(L_u))` whenever `S(L) = S_v(L_v) S_u(L_u)` for the operators `L` which restrict to `L_v` and `L_u`. With `s` the floor of the marked sphere the weights `w_v`, `w_u` belong to `blockWeight Λ₀ Λ₁ Λ s 0` and `blockWeight Λ₀ Λ₁ Λ s 1`: these are `Λ₀` and `Λ` for `s = 1`, and `Λ` and `Λ₁` for `s = 0`. -/
theorem exists_branch_product_join {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z)
    (hα : IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) :
    letI P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι)
      (bv bu : 𝒥), bv ≠ bu ∧ (∀ b, b = bv ∨ b = bu) ∧ IsFaceGerm T xb Tb 𝔤 ∧ PieceVariations T xb Tb 𝒜 𝔤 ∧ (∀ w, scDeriv 𝔤.U 𝔤.g 0 w = 0 → ∀ b, scDeriv 𝔤.U (𝔤.gb b) 0 w = 0) ∧ R.g (R.S.A.X.PObj.levelVal 1 (xb bv)) = buildingClass δ v ∧ R.g (R.S.A.X.PObj.levelVal 1 (xb bu)) = buildingClass δ u ∧
        (∀ u ∈ 𝔤.U, (∃ c : (T.bld (𝔤.pt u)).floorPieces, pieceFloor c = 0 ∧ RestrictsTo T (Tb bv) (𝔤.pt u) (𝔤.ptb bv u) c fun w w' => ((𝔤.cb bv) w').2 = 𝔤.n bv u (𝔤.c w).2) ∧
          ∃ c : (T.bld (𝔤.pt u)).floorPieces, pieceFloor c = 1 ∧ RestrictsTo T (Tb bu) (𝔤.pt u) (𝔤.ptb bu u) c fun w w' => ((𝔤.cb bu) w').2 = 𝔤.n bu u (𝔤.c w).2) ∧
        (∀ u ∈ 𝔤.U, R.g (𝔤.ptb bv u) = buildingClass δ ((T.bld (𝔤.pt u)).floorBlock (Nat.zero_le _)) ∧ ∀ h1 : 1 ≤ (T.bld (𝔤.pt u)).data.top, R.g (𝔤.ptb bu u) = buildingClass δ ((T.bld (𝔤.pt u)).floorBlock h1)) ∧
        (∃ Λb : 𝒥 → FormSpace δ → ℚ≥0, Λb bv = blockWeight Λ₀ Λ₁ Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).sphereFloor 0 ∧ Λb bu = blockWeight Λ₀ Λ₁ Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).sphereFloor 1 ∧ (𝔤.IsProductAlong (pullΛ R Λ) fun b => pullΛ R (Λb b)) ∧
          ∀ 𝔓 : PieceVariations T xb Tb 𝒜 𝔤, (𝔓.toPartGerm hR hF.1.1.1).Supports (pullΛ R Λ) fun b => pullΛ R (Λb b)) ∧
        ∀ {K : Type} [CommSemiring K] (c : ℚ≥0 →+* K) (S : (R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}) → K)
          (Sv : (R.S.A.X.PObj.tangentFiber (xb bv) →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 (xb bv)}) → K) (Su : (R.S.A.X.PObj.tangentFiber (xb bu) →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 (xb bu)}) → K),
          (∀ L ∈ (linearization R.F (pullΛ R Λ) x).support, ∀ Lb, Lb bv ∈ (linearization R.F (pullΛ R (blockWeight Λ₀ Λ₁ Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).sphereFloor 0)) (xb bv)).support →
            Lb bu ∈ (linearization R.F (pullΛ R (blockWeight Λ₀ Λ₁ Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).sphereFloor 1)) (xb bu)).support → 𝔤.Related L Lb → S L = Sv (Lb bv) * Su (Lb bu)) →
            ((linearization R.F (pullΛ R Λ) x).sum fun L q => c q * S L) =
              ((linearization R.F (pullΛ R (blockWeight Λ₀ Λ₁ Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).sphereFloor 0)) (xb bv)).sum fun L q => c q * Sv L) *
                (linearization R.F (pullΛ R (blockWeight Λ₀ Λ₁ Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).sphereFloor 1)) (xb bu)).sum fun L q => c q * Su L := by
  classical
  obtain ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, e, h1, h2, hdg, h3, hres, hfl, hprod, hsupp, h4⟩ := h.exists_branch_product_floor h₀ h₁ hR hF 𝒜 hα hx
  obtain ⟨bv, hbv⟩ := e.surjective (⟨0, Nat.succ_pos _⟩ : Fin (1 + 1))
  obtain ⟨bu, hbu⟩ := e.surjective (⟨1, Nat.lt_succ_self _⟩ : Fin (1 + 1))
  have hv0 : (e bv).1 = 0 := congrArg Fin.val hbv
  have hu1 : (e bu).1 = 1 := congrArg Fin.val hbu
  have hne : bv ≠ bu := fun h5 => by rw [h5, hu1] at hv0; exact one_ne_zero hv0
  have hall : ∀ b, b = bv ∨ b = bu := fun b => by
    have h5 : (e b).1 < 2 := (e b).2
    rcases (show (e b).1 = 0 ∨ (e b).1 = 1 by omega) with h6 | h6
    · exact Or.inl (e.injective (Fin.ext (h6.trans hv0.symm)))
    · exact Or.inr (e.injective (Fin.ext (h6.trans hu1.symm)))
  have hcl' : ∀ (β : Building H 3 (δ.δ 0).δ) (i j : ℕ) (hi : i ≤ β.data.top) (hj : j ≤ β.data.top), i = j → buildingClass δ (β.floorBlock hi) = buildingClass δ (β.floorBlock hj) := by
    rintro β i j hi hj rfl; rfl
  have hcl : ∀ (i j : ℕ) (hi : i ≤ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top) (hj : j ≤ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top), i = j → buildingClass δ ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floorBlock hi) = buildingClass δ ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floorBlock hj) := by
    rintro i j hi hj rfl; rfl
  refine ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, bv, bu, hne, hall, h1, h2, hdg, ?_, ?_, fun w hw => ⟨(hres w hw bv).imp fun _ h5 => ⟨h5.1.trans hv0, h5.2⟩, (hres w hw bu).imp fun _ h5 => ⟨h5.1.trans hu1, h5.2⟩⟩, fun w hw => ⟨?_, fun h6 => ?_⟩, ⟨fun b => blockWeight Λ₀ Λ₁ Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).sphereFloor (e b), congrArg _ hv0, congrArg _ hu1, hprod, hsupp⟩, fun {K} _ c S Sv Su hS => ?_⟩
  · exact (h3 bv).trans ((hcl _ 0 _ (Nat.zero_le _) hv0).trans (buildingClass_eq.2 (floorBlock_join_low hv hu M nv)))
  · exact (h3 bu).trans ((hcl _ 1 _ le_rfl hu1).trans (buildingClass_eq.2 (floorBlock_join_upp hv hu M nu)))
  · have h7 : (e bv).1 ≤ (T.bld (𝔤.pt w)).data.top := hv0.trans_le (Nat.zero_le _)
    exact (hfl w hw bv h7).trans (hcl' (T.bld (𝔤.pt w)) (e bv).1 0 h7 (Nat.zero_le _) hv0)
  · have h7 : (e bu).1 ≤ (T.bld (𝔤.pt w)).data.top := hu1.trans_le h6
    exact (hfl w hw bu h7).trans (hcl' (T.bld (𝔤.pt w)) (e bu).1 1 h7 h6 hu1)
  · let Sb : ∀ b, (R.S.A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 (xb b)}) → K := fun b => if h5 : b = bv then h5 ▸ Sv else if h6 : b = bu then h6 ▸ Su else fun _ => 1
    have hSv : Sb bv = Sv := dif_pos rfl
    have hSu : Sb bu = Su := (dif_neg hne.symm).trans (dif_pos rfl)
    have hprod' : ∀ g : 𝒥 → K, ∏ b, g b = g bv * g bu := fun g => Fintype.prod_eq_mul bv bu hne fun b hb => absurd (hall b) (not_or.2 hb)
    have h5 := h4 c S Sb fun L hL Lb hLb hrel => by
      rw [hprod', hSv, hSu]
      have h6 := hLb bv
      have h7 := hLb bu
      rw [hv0] at h6
      rw [hu1] at h7
      exact hS L hL Lb h6 h7 hrel
    rw [h5, hprod', hSv, hSu, hv0, hu1]

end MarkedPerturbation

end SFT
