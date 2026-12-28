import SFT.Marked.FaceTangent
import SFT.Invariance.JoinSplitting
import SFT.Invariance.BlockIndex

/-!
# The tangent spaces of the solutions with two floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.7, 1.8, 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1, 15.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Definition 2.5.8, Theorem 15.1.1.

* `HasPieceProduct.isProductAt_floors`: the product formula for the connected pieces gives the product formula for the floors, for all forms;
* `hasInd_floors`: `ind D` of a building is the sum of the `ind D` of its floors;
* **`PerturbationOver.exists_tangentProduct`**: at a solution `α` with two floors which splits at its floors, the weighted tangent spaces `∑ σ_L · (ker L ∩ T^R_x)` of the face are the products of the weighted tangent spaces `∑ σ_L · ker L` at the two floors, through the derivatives of the cut maps. The indices are arbitrary, so the operators may have kernels;
* `PerturbationOver.exists_ker_equiv`: for every branch at `x` there are branches at the floors with `ker L ∩ T^R_x ≅ ker L_0 × ker L_1`;
* `ConsistentPerturbation.isSolutionFor_join`, `exists_isSolutionFor_top_one`: there are solutions with two floors as soon as there is a connected solution of height one.

A floor may have several connected pieces: the parts of the germ are the floors, and the translation of a floor is divided out as a whole.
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

/-! ## 2. Existence -/

variable {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

/-! ## 1. The product formula and the index for the floors -/

/-- **The product formula for the floors, for all forms**: it follows from the product formula for the connected pieces, if the floors lie in `𝒰`. -/
theorem HasPieceProduct.isProductAt_floors (h : ConsistentPerturbation R 𝒰 Λ) {α : Building H 3 (δ.δ 0).δ} (hα : HasPieceProduct 𝒰 Λ α) (hfl : ∀ i (hi : i ≤ α.data.top), buildingClass δ (α.floorBlock hi) ∈ 𝒰) (e : α.Forms) :
    @IsProductAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ α α.floorPartition (Λ (formClass α e)) (fun _ : Fin (α.data.top + 1) => Λ) e := by
  classical
  let g : α.floorPieces → ℚ≥0 := fun p => Λ (formClass (α.piece p) (α.resForm p e))
  let fl : α.floorPieces → Fin (α.data.top + 1) := fun p => ⟨pieceFloor p, Nat.lt_succ_iff.2 (α.isBuilding.floor_le _)⟩
  have hG : ∀ i : Fin (α.data.top + 1), Λ (formClass (α.floorBlock (Nat.lt_succ_iff.1 i.2)) (resPart (α.isPart_floorPart (Nat.lt_succ_iff.1 i.2)) e)) = ∏ p ∈ Finset.univ.filter (fun p => fl p = i), g p := fun i => by
    obtain ⟨φ, h2, h3, h4⟩ := α.exists_pieces_floorBlock (Nat.lt_succ_iff.1 i.2)
    have h1 := h.product _ (hfl i (Nat.lt_succ_iff.1 i.2)) (fun q => by rw [(h4 q).1]; exact hα.1 _) (resPart (α.isPart_floorPart (Nat.lt_succ_iff.1 i.2)) e)
    have hvan : VanishesOnCyl (resPart (α.isPart_floorPart (Nat.lt_succ_iff.1 i.2)) e) := fun y hy => absurd hy (not_isTrivialCyl_floorBlock (Nat.lt_succ_iff.1 i.2) y)
    rw [IsProductAt, if_pos hvan] at h1
    refine h1.trans (Finset.prod_bij (fun q _ => φ q) (fun q _ => ?_) (fun q _ q' _ hq => h2 hq) (fun p hp => ?_) fun q _ => ?_)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.ext ((h3 _).1 ⟨q, rfl⟩)⟩
    · obtain ⟨q, hq⟩ := (h3 p).2 (congrArg Fin.val (Finset.mem_filter.1 hp).2)
      exact ⟨q, Finset.mem_univ _, hq⟩
    · rw [(h4 q).2 e]
  have h1 := hα.2 e
  unfold IsProductAt at h1 ⊢
  refine h1.trans (if_congr Iff.rfl ?_ rfl)
  rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := fl) fun _ _ => Finset.mem_univ _]
  refine Finset.prod_congr rfl fun i _ => (hG i).symm.trans ?_
  exact congrArg Λ (formClass_part_congr (floor_base_floor i) (floor_base_floor i) (α.floorPartition.isPart i) (α.isPart_floorPart (Nat.lt_succ_iff.1 i.2)) e).2.symm

/-- **The index of a building is the sum of the indices of its floors.** -/
theorem hasInd_floors (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {α : Building H 3 (δ.δ 0).δ} (hcyl : α.CylHolomorphic) {i : ℤ} (hi : HasInd R α i) {j : Fin (α.data.top + 1) → ℤ}
    (hj : ∀ m, HasInd R (α.floorBlock (Nat.lt_succ_iff.1 m.2)) (j m)) : i = ∑ m, j m := by
  classical
  have hF := (isTameFredholm_rep hn hR).1
  have hl := hi.isLevel hF
  choose jp hjp _ using fun c : α.floorPieces => exists_hasInd hn hR fun m => Building.isLevel_piece (hl m) c
  let fl : α.floorPieces → Fin (α.data.top + 1) := fun p => ⟨pieceFloor p, Nat.lt_succ_iff.2 (α.isBuilding.floor_le _)⟩
  rw [hasInd_pieces hn hR hF hcyl hi hjp, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := fl) fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun m _ => ?_
  obtain ⟨φ, hφ, hφr, hφi⟩ := exists_piecesEquiv_floorBlock (Nat.lt_succ_iff.1 m.2)
  rw [hasInd_pieces hn hR hF (fun x hx => (not_isTrivialCyl_floorBlock (Nat.lt_succ_iff.1 m.2) x hx).elim) (hj m) fun q => (hjp (φ q)).congr (hφi q)]
  symm
  refine Finset.sum_bij (fun q _ => φ q) (fun q _ => ?_) (fun q _ q' _ hq => hφ hq) (fun p hp => ?_) fun q _ => rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.ext ((hφr _).1 ⟨q, rfl⟩)⟩
  · obtain ⟨q, hq⟩ := (hφr p).2 (congrArg Fin.val (Finset.mem_filter.1 hp).2)
    exact ⟨q, Finset.mem_univ _, hq⟩

/-! ## 2. The tangent spaces of the face -/

namespace PerturbationOver

variable (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)

include h hn hR in
/-- **The indices at a solution with two floors**: `ind(∂̄_J̃, x) = 1 + ∑_b ind(∂̄_J̃, x_b)` with `ind(∂̄_J̃, x_b) ≥ 0`, for objects `x`, `x_b` over the solution and its floors. The summand `1` is the additional translation. -/
theorem exists_index_floors {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (hsp : SplitsAtFloors 𝒰 Λ α) (ht : α.data.top = 1) {𝒥 : Type} [Fintype 𝒥] (e : 𝒥 ≃ Fin (α.data.top + 1)) :
    ∃ i : 𝒥 → ℕ, HasInd R α ((1 + ∑ b, i b : ℕ) + 1) ∧ ∀ b, HasInd R (α.floorBlock (Nat.lt_succ_iff.1 (e b).2)) (i b + 1) := by
  have hF := (isTameFredholm_rep hn hR).1
  have hfl := hsp.self.solution_iff.1 hα
  obtain ⟨i, hi, -⟩ := h.existsUnique_ind hR hF hα
  choose j hj _ using fun m : Fin (α.data.top + 1) => h.existsUnique_ind hR hF (hfl.2 m (Nat.lt_succ_iff.1 m.2))
  have h1 : ∀ m, ((j m - 1).toNat : ℤ) + 1 = j m := fun m => by
    have := h.one_le_ind hR hF (hfl.2 m (Nat.lt_succ_iff.1 m.2)) (hj m)
    omega
  refine ⟨fun b => (j (e b) - 1).toNat, ?_, fun b => by rw [h1]; exact hj _⟩
  have hc : Fintype.card 𝒥 = 2 := by rw [Fintype.card_congr e, Fintype.card_fin, ht]
  have h2 : (((1 + ∑ b, (j (e b) - 1).toNat : ℕ) : ℤ) + 1) = i := by
    have h3 : ∑ b, (((j (e b) - 1).toNat : ℤ) + 1) = i := by
      rw [Finset.sum_congr rfl fun b _ => h1 (e b), e.sum_comp j, hasInd_floors hn hR hfl.1 hi hj]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hc, two_nsmul] at h3
    push_cast at h3 ⊢
    omega
  rw [h2]
  exact hi

set_option maxHeartbeats 4000000 in
include h hn hR in
/-- **The tangent spaces at a solution with two floors.** Let `x` lie over a solution `α` with two floors. There are a germ of variations with one part for each floor and a cut map with values `cut_b`, defined on an open neighbourhood `O` of `x`, such that the branches at `x` have on the face the tangent spaces `ker L ∩ T^R_x = ker L_0 × ker L_1` through the derivatives of `cut_0`, `cut_1`, with `L_b`
branches at the floors, and the weight of `E_0 × E_1` is the product of the weights of `E_0` and `E_1`. The germ separates the objects of the face by their floors. -/
theorem exists_tangentProduct {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (hsp : SplitsAtFloors 𝒰 Λ α) (ht : α.data.top = 1) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) :
    letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι)
      (e : 𝒥 ≃ Fin (α.data.top + 1)) (S : ScOperator 𝔤.c.φ.model.E 𝔤.V) (hS : 𝔤.IsCut S) (O : Set R.S.A.Obj) (N : Submodule ℝ (R.S.A.X.PObj.tangentFiber x)), IsFaceGerm T xb Tb 𝔤 ∧ PieceVariations T xb Tb 𝒜 𝔤 ∧ CutsOn 𝔤 S α e O ∧ SeparatesFloors T 𝔤 ∧
        (∀ b, R.g (R.S.A.X.PObj.levelVal 1 (xb b)) = buildingClass δ (α.floorBlock (Nat.lt_succ_iff.1 (e b).2))) ∧
          IsTangentProduct R.F (pullΛ R Λ) x (fun _ => pullΛ R Λ) xb N fun b => (MPolyfold.tangentMapOnCLM (hS.isScSmoothOn_cut b) (𝔤.mem_cutDom S) (VarGerm.cut_center b) : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.X.PObj.tangentFiber (xb b)) := by
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  have hs : IsSection R.S.A.P R.F := hF.1.1.1
  have hfl := hsp.self.solution_iff.1 hα
  obtain ⟨x', hx', hsm, -⟩ := h.exists_level hR hF hα hx
  have hprod := hsp.eventually hx
  let _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  obtain ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, e, S, hface, 𝔓, h0, hS, hsep, he⟩ := exists_faceGerm_cut hR hs 𝒜 hfl.1 hx hsm
  obtain ⟨O, -, hO⟩ := exists_cutsOn hx hS (fun u hu => (he u hu).choose_spec.2.2) univ_mem
  have hxb : ∀ b, R.g (R.S.A.X.PObj.levelVal 1 (xb b)) = buildingClass δ (α.floorBlock (Nat.lt_succ_iff.1 (e b).2)) := fun b =>
    (congrArg R.g (VarGerm.cut_center b).symm).trans (hO.floor _ hO.mem rfl α hx b (Nat.lt_succ_iff.1 (e b).2))
  -- the buildings over the germ have as many floors as `α`
  have htop : ∀ u ∈ 𝔤.U, (T.bld (𝔤.pt u)).data.top = α.data.top := fun u hu => by
    obtain ⟨e', -⟩ := he u hu
    have h1 : 𝒥 ≃ Fin ((T.bld (𝔤.pt u)).data.top + 1) := e'
    have h2 := Fintype.card_congr (h1.symm.trans e)
    rw [Fintype.card_fin, Fintype.card_fin] at h2
    omega
  have hU := 𝔤.isOpen.mem_nhds 𝔤.zero_mem
  have hdeg : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), R.S.A.X.PObj.degIndex (𝔤.pt u) = R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) := by
    filter_upwards [hU] with u hu
    rw [degIndex_eq_top hx, degIndex_eq_top (buildingClass_bld T (𝔓.mem_V u hu)).symm, htop u hu]
  have hpt := 𝔤.continuousAt_pt.tendsto
  rw [𝔤.pt_zero] at hpt
  have h1 : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), ∀ b, R.g (𝔤.ptb b u) ∈ 𝒰 := eventually_all.2 fun b => by
    have h3 := (VarGerm.continuousAt_ptb (𝔤 := 𝔤) b).tendsto
    rw [𝔤.ptb_zero] at h3
    exact ((continuous_g R).continuousAt.tendsto.comp h3).eventually (h.isOpen.mem_nhds (hxb b ▸ (hfl.2 _ _).1))
  have hp : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), u ∈ 𝔤.U → ∃ e' : 𝒥 ≃ (T.bld (𝔤.pt u)).floorPieces, (∀ b, RestrictsTo T (Tb b) (𝔤.pt u) (𝔤.ptb b u) (e' b) fun w w' => ((𝔤.cb b) w').2 = 𝔤.n b u (𝔤.c w).2) ∧
      ∀ e₁ : (T.bld (𝔤.pt u)).Forms, IsProductAt (Λ (formClass (T.bld (𝔤.pt u)) e₁)) (fun _ => Λ) e₁ := by
    filter_upwards [h1, hpt.eventually hprod] with u h2 h3 hu
    obtain ⟨e', -, h4, h5⟩ := he u hu
    refine ⟨e', h4, (h3 _ (buildingClass_bld T (𝔓.mem_V u hu)).symm (htop u hu)).product fun i hi => ?_⟩
    have h6 := h5 (e.symm ⟨i, by rw [← htop u hu]; omega⟩)
    rw [e.apply_symm_apply] at h6
    exact h6 hi ▸ h2 _
  obtain ⟨i, hi, hib⟩ := h.exists_index_floors hn hR hα hsp ht e
  have r := h.isPartReady hR hF hft hα hi hx
  have rb := fun b => h.isPartReady hR hF hft (hfl.2 _ _) (hib b) (hxb b)
  have hl : ∀ m, (T.bld (R.S.A.X.PObj.levelVal 1 x)).IsLevel δ m := T.isLevel_of_smooth T.mem hsm
  obtain ⟨f⟩ := buildingClass_eq.1 (hx.symm.trans (buildingClass_bld T T.mem).symm)
  refine ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, e, S, hS, O, (𝔓.toPartGerm hR hs).valSpace, hface, 𝔓, hO, hsep, hxb, ?_⟩
  exact (𝔓.toPartGerm hR hs).isTangentProduct_cut (𝔓.onto hR hs hl (hfl.1.iso f)) hF (supports_of_isProductAt 𝔓 hR hs hp) r.lin.some (fun b => (rb b).lin) hsm
    (fun b => (h.exists_level hR hF (hfl.2 _ _) (hxb b)).choose_spec.2.1) (isTame_rep R) (hasScPlusSectionsThrough_rep R) (by rw [degIndex_eq_top hx, ht]) r.ker (fun b => (rb b).ker) (fun b => (rb b).onto) r.index (fun b => (rb b).index) h0
    (isProductAlong_of_isProductAt 𝔓 hp) r.pos hS hdeg

set_option maxHeartbeats 4000000 in
include h hn hR in
/-- **Every branch of the face is a product**: let `x` lie over a solution with two floors. There are sc-smooth maps `cut_i` near `x`, which cut the buildings of the face into their floors, with the following property: for every branch `L` at `x` there are branches `L_i` at the objects `x_i = cut_i(x)` over the floors, such that the derivatives of the
`cut_i` give an isomorphism `ker L ∩ T^R_x ≅ ∏_i ker L_i`. -/
theorem exists_ker_equiv {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (hsp : SplitsAtFloors 𝒰 Λ α) (ht : α.data.top = 1) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) :
    ∃ (O : Set R.S.A.Obj) (hxO : R.S.A.X.PObj.levelVal 1 x ∈ O) (cut : Fin (α.data.top + 1) → R.S.A.Obj → R.S.A.Obj) (xb : Fin (α.data.top + 1) → R.S.A.X.PObj.Level 1) (hc : ∀ i, R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj (cut i) O) (hxb : ∀ i, cut i (R.S.A.X.PObj.levelVal 1 x) = R.S.A.X.PObj.levelVal 1 (xb i)),
      (∀ y ∈ O, R.S.A.X.PObj.degIndex y = α.data.top → ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → ∀ i (hi : i.1 ≤ γ.data.top), R.g (cut i y) = buildingClass δ (γ.floorBlock hi)) ∧
        ∀ L ∈ (linearization R.F (pullΛ R Λ) x).support, ∃ Lb : ∀ i, R.S.A.X.PObj.tangentFiber (xb i) →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 (xb i)}, (∀ i, Lb i ∈ (linearization R.F (pullΛ R Λ) (xb i)).support) ∧
          ∃ E : ↥(LinearMap.ker L ⊓ R.S.A.X.PObj.redFiber x) ≃ₗ[ℝ] ∀ i, LinearMap.ker (Lb i), ∀ v i, (E v i).1 = MPolyfold.tangentMapOnCLM (hc i) hxO (hxb i) v.1 := by
  obtain ⟨N, Φ, hΦ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (hΦ.linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ))
  obtain ⟨𝒥, _, T, xb, Tb, 𝔤, e, S, hS, O, N, -, -, hO, -, -, hT⟩ := h.exists_tangentProduct hn hR 𝒜 hα hsp ht hx
  have hdx : R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) = α.data.top := degIndex_eq_top hx
  refine ⟨O, hO.mem, fun i => 𝔤.cut S (e.symm i), fun i => xb (e.symm i), fun i => (hS.isScSmoothOn_cut _).mono hO.isOpen hO.subset, fun i => VarGerm.cut_center _, fun y hy hd γ hγ i hi => ?_, fun L hL => ?_⟩
  · obtain ⟨b, rfl⟩ := e.surjective i
    change R.g (𝔤.cut S (e.symm (e b)) y) = _
    rw [e.symm_apply_apply]
    exact hO.floor y hy (hd.trans hdx.symm) γ hγ b hi
  · obtain ⟨Lb, h1, E, hE⟩ := hT.exists_equiv hL
    refine ⟨fun i => Lb (e.symm i), fun i => h1 _, E.trans (LinearEquiv.piCongrLeft' ℝ (fun b => LinearMap.ker (Lb b)) e), fun v i => ?_⟩
    refine (hE v (e.symm i)).trans (Subtype.ext ?_)
    have h2 : v.1.1 ∈ R.S.A.X.PObj.tangentPreimage O := by
      rw [MPolyfold.mem_tangentPreimage, MPolyfold.tangentProj_eq_of_mem_fiber v.1.2]
      exact hO.mem
    exact (MPolyfold.tangentMapOnCLM_apply _ _ _ _).trans ((MPolyfold.tangentMapOn_mono (hS.isScSmoothOn_cut (e.symm i)) hO.isOpen hO.subset h2).symm.trans (MPolyfold.tangentMapOnCLM_apply _ _ _ _).symm)

end PerturbationOver

/-! ## 3. Solutions with two floors -/

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ)

include h in
/-- **Two solutions of height one, joined along a partial matching of their ends, are a solution with two floors.** The ends which are not matched are continued by trivial cylinders. -/
theorem isSolutionFor_join {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (nv : ∀ y, ¬ v.data.IsTrivialCyl y) (nu : ∀ y, ¬ u.data.IsTrivialCyl y) (sv : IsSolutionFor 𝒰 Λ v) (su : IsSolutionFor 𝒰 Λ u) (M : PMatching v u) :
    IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∧ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top = 1 := by
  refine ⟨h.isSolutionFor_iff_floors.2 ⟨(stdCyl_join hv hu nv nu M).cylHolomorphic, fun i hi => ?_⟩, rfl⟩
  have hi' : i ≤ 1 := hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact sv.iso ⟨(floorBlock_join_low hv hu M nv).some.symm⟩
  · exact su.iso ⟨(floorBlock_join_upp hv hu M nu).some.symm⟩

include h in
/-- **The theorems of the last section are not empty**: as soon as there is a connected solution of height one, there are solutions with two floors, for example two copies of it on two floors with no matched ends. -/
theorem exists_isSolutionFor_top_one {v : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hc : v.cls.IsConn) (sv : IsSolutionFor 𝒰 Λ v) : ∃ α : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ α ∧ α.data.top = 1 :=
  ⟨_, h.isSolutionFor_join hv hv (not_isTrivialCyl_of_conn hv hc) (not_isTrivialCyl_of_conn hv hc) sv sv ⟨∅, ⟨fun z => z.2.elim, fun z => z.2.elim⟩, fun z => z.2.elim, fun z => z.2.elim, fun z => z.2.elim, fun z => z.2.elim⟩⟩

end ConsistentPerturbation

end SFT
