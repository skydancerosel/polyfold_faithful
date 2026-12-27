import SFT.Hamiltonian.IndexFace
import SFT.Perturbation.PieceLimitsAssembly
import SFT.Perturbation.ProductPositionAssembly
import SFT.Perturbation.ProductPositionCylVar
import SFT.Perturbation.ProductPositionFaceExists
import SFT.Perturbation.InductionStepBasics
import SFT.Perturbation.InductionTheorem
import SFT.Perturbation.JoinedCylinders

/-!
# The index of the solutions of a consistent perturbation

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), Section 1.7 and 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 18.

`Λ` is a consistent perturbation of `∂̄_J̃` over `𝒰` (`ConsistentPerturbation`), and `R` a representative of the section. A building `α` is a solution if `[α] ∈ 𝒰` and `Λ(α, ∂̄_J̃ α) > 0`.

* `isIndexAt_of_mor`: the index of an sc-Fredholm section functor is the same at the source and at the target of a morphism;
* **`HasInd R α i`**: the number `ind D_α = i` of a building, one more than the index of `∂̄_J̃` on the space of stable buildings, where the shifts are divided out;
* `ConsistentPerturbation.existsUnique_ind`, **`ConsistentPerturbation.one_le_ind`**: at a solution it exists, is unique, and is at least `1`;
* `ConsistentPerturbation.isProductNear`: the product formula holds near a solution on its stratum;
* **`ConsistentPerturbation.sum_ind_le`**: `Σ_p ind D_p ≤ ind D` over the pieces which are not trivial cylinders;
* **`ConsistentPerturbation.of_ind_one`**, **`ConsistentPerturbation.of_ind_two`**: a solution with `ind D = 1` has one floor and one piece; a solution with `ind D = 2` has at most two floors, and if it has two, it is joined from two solutions with `ind D = 1`
  and trivial cylinders.

*Properties of the perturbation which enter.* (P3), every piece of a solution is a solution (`isSol_piece`); (P5), general position at the pieces and at the solution; (P1), the local section structures; (P2) with the openness of `𝒰`, the product formula on the stratum.

*Not proved here*: the equality `Σ_p ind D_p = ind D`, and the comparison of `ind D` with the index formula in terms of the Conley–Zehnder indices.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15
open SFT.Fredholm (Ambient tanMap)

noncomputable section

/-! ## 1. The index along morphisms -/

namespace Polyfold.SBLocalization

/-- **The index at the source and at the target of a morphism** are the same, at smooth points. -/
theorem isIndexAt_of_mor {A : SEP} {f : A.Obj → A.W} (hf : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) (φ : A.Mor) {x y : A.Obj} (hx : A.X.src φ = x) (hy : A.X.tgt φ = y) (hxs : x ∈ A.X.PObj.smoothSet) (hys : y ∈ A.X.PObj.smoothSet) {i : ℤ}
    (h : A.B.IsIndexAt f x i) : A.B.IsIndexAt f y i := by
  let a : ChartPoint A.B x := restrPt A.B x (EpStrongBundle.isOpen_srcSet φ) (EpStrongBundle.mem_srcSet hx) hxs
  have ha : a.c.φ.source ⊆ (A.X.sheetAt φ).srcSet := restrPt_sub x _ _ _
  obtain ⟨L, hL⟩ := a.linSet_nonempty hf.2 hxs hsec
  obtain ⟨-, hi⟩ := a.fredholmIndex_of_mem_linSet hf.2 h hL
  rw [← A.E.linSet_pullPt_mor hf hsec φ hx hy a ha hxs hys] at hL
  rw [← hi]
  exact (ChartPoint.isFredholm_isIndexAt_of_mem_linSet _ hf.2 hL).2

end Polyfold.SBLocalization

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 2. The index `ind D` of a building -/

/-- **`ind D_α = i`**: `i - 1` is the index of the section `∂̄_J̃` of the bundle over the space of stable buildings, at an object over `α`. On that space the map of a building is taken modulo the shifts of the floors, so for a building with one floor the index of the operator before
the quotient by `ℝ` is larger by `1`. -/
def HasInd (R : CRRep δ) (α : Building H 3 (δ.δ 0).δ) (i : ℤ) : Prop := ∃ x : R.S.A.Obj, R.g x = buildingClass δ α ∧ R.S.A.B.IsIndexAt R.F x (i - 1)

theorem HasInd.congr {R : CRRep δ} {α β : Building H 3 (δ.δ 0).δ} {i : ℤ} (h : HasInd R α i) (e : Nonempty (Building.Iso α β)) : HasInd R β i := by
  obtain ⟨x, h1, h2⟩ := h
  exact ⟨x, h1.trans (buildingClass_eq.2 e), h2⟩

theorem admitsBumpFunctions_rep (R : CRRep δ) : R.S.A.X.PObj.AdmitsBumpFunctions :=
  (((crBundle (buildingsData δ) holdsForSmall_true fibreTransitions).polyfold.definition_16_1_5_one).1 (admitsBumpFunctions_crBundle _ _ _) _ (congrArg StrongPolyfoldBundle.polyfold R.hS))

theorem hasScPlusSectionsThrough_rep (R : CRRep δ) : R.S.A.B.HasScPlusSectionsThrough := (admitsBumpFunctions_rep R).hasScPlusSectionsThrough

/-- `α` is a solution for `Λ` over `𝒰`. -/
def IsSolutionFor (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (α : Building H 3 (δ.δ 0).δ) : Prop := buildingClass δ α ∈ 𝒰 ∧ 0 < Λ (formClass α α.cr)

theorem pullΛ_section {R : CRRep δ} (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : IsSection R.S.A.P R.F) (Λ : FormSpace δ → ℚ≥0) {x : R.S.A.Obj} {α : Building H 3 (δ.δ 0).δ} (hx : R.g x = buildingClass δ α) :
    pullΛ R Λ (R.F x) = Λ (formClass α α.cr) := by
  obtain ⟨T⟩ := ChartTriv.nonempty R x
  obtain ⟨f⟩ := buildingClass_eq.1 ((buildingClass_bld T T.mem).trans hx)
  have h1 := ChartTriv.π_form T.mem ⟨R.F x, hF x⟩
  rw [ChartTriv.form_section hR T.mem (hF x), π_pair_eq_formClass] at h1
  exact (congrArg Λ h1).trans (congrArg Λ ((formClass_iso f (T.bld x).cr).symm.trans (congrArg _ (Building.actCLE_cr f))))

namespace ConsistentPerturbation

variable {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

/-- **Every piece of a solution is a solution.** -/
theorem isSol_piece (h : ConsistentPerturbation R 𝒰 Λ) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (p : α.floorPieces) : IsSolutionFor 𝒰 Λ (α.piece p) := ((h.solution_iff α).1 hα).2 p

variable (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F)

include h in
theorem nonempty_localLinData {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) ∈ 𝒰) : Nonempty (LocalLinData R.S.A (pullΛ R Λ) x) := by
  obtain ⟨O, k, s, σ, hO, hxO, hrep⟩ := (scPlusGermClass R.S.A).hasRepNear (h.multi.2 _ hx)
  obtain ⟨c, hc, hxc⟩ := StrongBundle.exists_chart_mem R.S.A.B (R.S.A.X.PObj.levelVal 1 x)
  exact ⟨⟨O, hO, k, s, σ, hrep, c.restrict (s := c.φ.source ∩ O) inter_subset_left (c.φ.isOpen_source.inter hO), (R.S.A.B.isChart_of_mem hc).restrict _ _, fun _ hy => hy.2, ⟨hxc, hxO⟩⟩⟩

include h hR hF in
/-- A solution is smooth, and in general position. -/
theorem exists_level {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ α) :
    ∃ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y = x ∧ x ∈ R.S.A.X.PObj.smoothSet ∧ 0 < pullΛ R Λ (R.F x) ∧ Nonempty (LocalLinData R.S.A (pullΛ R Λ) y) ∧ IsReducedOntoAtPt R.F (pullΛ R Λ) y := by
  have hpos : 0 < pullΛ R Λ (R.F x) := by rw [pullΛ_section hR hF.1.1.1 Λ hx]; exact hα.2
  obtain ⟨h1, h2⟩ := h.generalPos x (hx ▸ hα.1) hpos
  have h3 := R.S.A.X.PObj.levelVal_levelMk 1 x h1
  obtain ⟨d⟩ := h.nonempty_localLinData (x := R.S.A.X.PObj.levelMk 1 x h1) (by rw [h3, hx]; exact hα.1)
  exact ⟨_, h3, h3 ▸ mem_smoothSet_of_pos hF d (by rw [h3]; exact hpos), hpos, ⟨d⟩, h2⟩

include h hR hF in
/-- The index does not depend on the object over the building. -/
theorem isIndexAt_of_hasInd {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {i : ℤ} (hi : HasInd R α i) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ α) : R.S.A.B.IsIndexAt R.F x (i - 1) := by
  obtain ⟨y, hy, hi⟩ := hi
  obtain ⟨-, -, h1, -⟩ := h.exists_level hR hF hα hx
  obtain ⟨-, -, h2, -⟩ := h.exists_level hR hF hα hy
  obtain ⟨φ, h3, h4⟩ := (GroupoidStr.π_eq_π_iff _).1 ((g_eq_iff R).1 (hy.trans hx.symm))
  exact isIndexAt_of_mor hF (hasScPlusSectionsThrough_rep R) φ h3 h4 h2 h1 hi

include h hR hF in
/-- **The number `ind D` of a solution**: it exists and is unique. -/
theorem existsUnique_ind {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) : ∃! i, HasInd R α i := by
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
  obtain ⟨-, -, h1, -⟩ := h.exists_level hR hF hα hx
  obtain ⟨i, hi⟩ := StrongBundle.exists_isIndexAt (admitsBumpFunctions_rep R) hF.2 h1
  refine ⟨i + 1, ⟨x, hx, by rwa [add_sub_cancel_right]⟩, fun j hj => ?_⟩
  have := (h.isIndexAt_of_hasInd hR hF hα hj hx).unique hF.2 hi
  omega

include h hR hF in
/-- **`ind D ≥ 1`** for every solution. -/
theorem one_le_ind {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {i : ℤ} (hi : HasInd R α i) : 1 ≤ i := by
  obtain ⟨x, hx, hi⟩ := hi
  obtain ⟨y, rfl, h1, h2, ⟨d⟩, h3⟩ := h.exists_level hR hF hα hx
  have := index_nonneg hF (hasScPlusSectionsThrough_rep R) h1 d (support_nonempty hF d h2) h3 hi
  omega

/-- Isomorphic buildings have the same pieces. -/
theorem exists_equiv_pieces_of_iso {α β : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) : ∃ ε : α.floorPieces ≃ β.floorPieces, ∀ p, buildingClass δ (α.piece p) = buildingClass δ (β.piece (ε p)) := by
  obtain ⟨κ, hκ, hg⟩ := Building.exists_piecesEquiv f
  exact ⟨Equiv.ofBijective κ hκ, fun p => buildingClass_eq.2 ⟨(hg p).choose⟩⟩

/-- The object `y'` lies over the piece `c`. -/
theorem g_of_restrictsTo [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] {x x' y y' : R.S.A.Obj} {T : ChartTriv R x} {T' : ChartTriv R x'} {c : (T.bld y).floorPieces} {r : R.S.A.W → R.S.A.W → Prop} (hr : RestrictsTo T T' y y' c r) (hy' : y' ∈ T'.V) : R.g y' = buildingClass δ ((T.bld y).piece c) := by
  obtain ⟨f, -⟩ := hr
  exact ((buildingClass_eq.2 ⟨f⟩).trans (buildingClass_bld T' hy')).symm

section Pieces

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : Ambient J Φ} {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {B : Type} [Finite B] {xb : B → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))}
  {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι}

include h in
/-- **The product formula near a solution.** Near `x`, on the stratum of `x`, all pieces lie in `𝒰`, since the objects of the stratum are parametrized by the germ together with their pieces; so the product formula holds there. -/
theorem isProductNear (hface : IsFaceGerm T xb Tb 𝔤) (hmem : ∀ b, ∀ u ∈ 𝔤.U, 𝔤.ptb b u ∈ (Tb b).V) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) ∈ 𝒰) (hxb : ∀ b, R.g (R.S.A.X.PObj.levelVal 1 (xb b)) ∈ 𝒰) : IsProductNear T (pullΛ R Λ) (pullΛ R Λ) := by
  have h1 : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), ∀ b, R.g (𝔤.ptb b u) ∈ 𝒰 := eventually_all.2 fun b => by
    have h2 : ContinuousAt (𝔤.ptb b) 0 :=
      ((𝔤.cb b).φ.continuousOn_invFun.comp (𝔤.smooth_gb b).isSc1.isSc0.continuousOn_base (𝔤.maps_gb b)).continuousAt (𝔤.isOpen.mem_nhds 𝔤.zero_mem)
    have h3 := h2.tendsto
    rw [𝔤.ptb_zero] at h3
    exact ((continuous_g R).continuousAt.tendsto.comp h3).eventually (h.isOpen.mem_nhds (hxb b))
  refine isProductNear_of_isProductAt (T := T) (Λ₀ := Λ) (Θ₀ := Λ) ?_
  filter_upwards [hface.onto_face _ h1, (R.isOpen_over h.isOpen).mem_nhds hx, T.iso.base.isOpen_source.mem_nhds T.mem] with y h2 h3 h4 h5 e
  obtain ⟨u, ⟨h6, h7⟩, rfl⟩ := h2 h5
  obtain ⟨e', he'⟩ := hface.pieces u h7
  have h8 : buildingClass δ (T.bld (𝔤.pt u)) ∈ 𝒰 := (buildingClass_bld T h4).symm ▸ h3
  have h9 : ∀ p : (T.bld (𝔤.pt u)).floorPieces, buildingClass δ ((T.bld (𝔤.pt u)).piece p) ∈ 𝒰 := fun p => by
    obtain ⟨b, rfl⟩ := e'.surjective p
    exact (g_of_restrictsTo (he' b) (hmem b u h7)) ▸ h6 b
  exact h.product (T.bld (𝔤.pt u)) h8 h9 e

/-- The objects `x_b` lie over the pieces of the building over `x`. -/
theorem exists_equiv_pieces (hface : IsFaceGerm T xb Tb 𝔤) (hmem : ∀ b, ∀ u ∈ 𝔤.U, 𝔤.ptb b u ∈ (Tb b).V) {α : Building H 3 (δ.δ 0).δ} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) :
    ∃ e : B ≃ α.floorPieces, ∀ b, R.g (R.S.A.X.PObj.levelVal 1 (xb b)) = buildingClass δ (α.piece (e b)) := by
  obtain ⟨e₁, he₁⟩ := hface.pieces 0 𝔤.zero_mem
  have h5 : buildingClass δ (T.bld (𝔤.pt 0)) = buildingClass δ α := by rw [𝔤.pt_zero, buildingClass_bld T T.mem, hx]
  obtain ⟨f'⟩ := buildingClass_eq.1 h5
  obtain ⟨ε, hε⟩ := exists_equiv_pieces_of_iso f'
  refine ⟨e₁.trans ε, fun b => ?_⟩
  have h6 : R.g (𝔤.ptb b 0) = buildingClass δ ((T.bld (𝔤.pt 0)).piece (e₁ b)) := g_of_restrictsTo (he₁ b) (hmem b 0 𝔤.zero_mem)
  exact (congrArg R.g (𝔤.ptb_zero b).symm).trans (h6.trans (hε (e₁ b)))

end Pieces

include h hR hF in
/-- **The index of a solution and the indices of its pieces.** `∑_p ind D_p ≤ ind D`, where `p` runs over the pieces of the solution `α` which are not trivial cylinders. -/
theorem sum_ind_le {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {i : ℤ} (hi : HasInd R α i) {ip : α.floorPieces → ℤ} (hip : ∀ p, HasInd R (α.piece p) (ip p)) : ∑ p, ip p ≤ i := by
  classical
  obtain ⟨x, hx, hi⟩ := hi
  obtain ⟨x, rfl, hs, hpos, ⟨d⟩, -⟩ := h.exists_level hR hF hα hx
  obtain ⟨𝒥, h𝒥, F, hP⟩ := exists_faceSetup hs
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (Filler.isProperEmbedding_emC (E := E) F.X.L)
  have := Fintype.ofFinite 𝒥
  have hF1 : IsSection R.S.A.P R.F := hF.1.1.1
  obtain ⟨Λc, h1, h2, h3, h4⟩ := ChartData.exists_cylMaps 𝒜 F.S F.K F.smooth_center (F.T.pt (R.S.A.X.PObj.levelVal 1 x)) F.pt_center
  obtain ⟨U, G, -⟩ := F.exists_germDom (W := univ) univ_mem
  obtain ⟨f⟩ := buildingClass_eq.1 (hx.symm.trans (buildingClass_bld F.T F.T.mem).symm)
  have hcyl : F.CylHol := ((h.solution_iff α).1 hα).1.iso f
  have 𝔓 := FaceSetup.pieceVariations_germ G hP hR hF1 h1 h2 (h3 hcyl) (h4 (F.ontoCyl (ontoCylStatement (𝒜 := 𝒜)) hcyl))
  have hface := FaceSetup.isFaceGerm G Λc hP
  -- the pieces of `α` and the objects `x_b`
  obtain ⟨e, he⟩ := exists_equiv_pieces hface 𝔓.mem_Vb hx
  have hsol : ∀ b, IsSolutionFor 𝒰 Λ (α.piece (e b)) := fun b => h.isSol_piece hα (e b)
  choose y hy hys hyp hyd hyr using fun b => h.exists_level hR hF (hsol b) (he b)
  obtain rfl : y = F.xb := funext fun b => R.S.A.X.PObj.levelVal_injective 1 (hy b)
  have hprod := h.isProductNear hface 𝔓.mem_Vb (hx ▸ hα.1) fun b => (he b) ▸ (hsol b).1
  obtain ⟨m, h7, h8⟩ := FaceSetup.index_eq_add G 𝔓 hR hF (hasScPlusSectionsThrough_rep R) h1 hprod d hpos hyd hyr hys hi (ib := fun b => ip (e b) - 1) fun b => h.isIndexAt_of_hasInd hR hF (hsol b) (hip (e b)) (he b)
  rw [Finset.sum_sub_distrib, e.sum_comp ip, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h7
  omega

/-! ## 4. The solutions of index `1` and `2` -/

/-- Every floor contains a piece which is not a trivial cylinder. -/
theorem _root_.SFT.Building.exists_pieceFloor (α : Building H 3 (δ.δ 0).δ) {i : ℕ} (hi : i ≤ α.data.top) : ∃ p : α.floorPieces, pieceFloor p = i := by
  obtain ⟨x, hx, hx'⟩ := α.isBuilding.nontrivial i hi
  obtain ⟨c, hc⟩ := Building.exists_pieceSet hx'
  exact ⟨c, (Building.floor_of_mem_pieceSet hc).symm.trans hx⟩

theorem _root_.SFT.Building.top_lt_card (α : Building H 3 (δ.δ 0).δ) : α.data.top + 1 ≤ Fintype.card α.floorPieces := by
  choose f hf using fun i : Fin (α.data.top + 1) => α.exists_pieceFloor (Nat.lt_succ_iff.1 i.2)
  have h1 : Injective f := fun i j hij => Fin.ext (by rw [← hf i, ← hf j, hij])
  simpa using Fintype.card_le_of_injective f h1

include h hR hF in
/-- **The number of pieces, and so the number of floors, of a solution is at most `ind D`.** -/
theorem card_pieces_le_ind {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {i : ℤ} (hi : HasInd R α i) : (Fintype.card α.floorPieces : ℤ) ≤ i := by
  choose ip hip _ using fun p => h.existsUnique_ind hR hF (h.isSol_piece hα p)
  refine le_trans ?_ (h.sum_ind_le hR hF hα hi hip)
  calc (Fintype.card α.floorPieces : ℤ) = ∑ _p : α.floorPieces, (1 : ℤ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun p _ => h.one_le_ind hR hF (h.isSol_piece hα p) (hip p)

include h hR hF in
/-- **A solution with `ind D = 1` has one floor and one piece.** -/
theorem of_ind_one {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (hi : HasInd R α 1) : α.data.top = 0 ∧ Fintype.card α.floorPieces = 1 := by
  have h1 := h.card_pieces_le_ind hR hF hα hi
  have h2 := α.top_lt_card
  omega

include h hR hF in
/-- **A solution with `ind D = 2` has at most two floors.** If it has two floors, it is a join of two rigid solutions: on each floor there is exactly one piece which is not a trivial cylinder, this piece is a solution with `ind = 1`, and the other parts of the floor are standard trivial cylinders. -/
theorem of_ind_two {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (hi : HasInd R α 2) :
    α.data.top ≤ 1 ∧ (α.data.top = 1 → ∃ v u : Building H 3 (δ.δ 0).δ, IsJoin le_rfl (δ.δ 0).pos v u α ∧ IsSolutionFor 𝒰 Λ v ∧ IsSolutionFor 𝒰 Λ u ∧ HasInd R v 1 ∧ HasInd R u 1) := by
  classical
  have h1 := h.card_pieces_le_ind hR hF hα hi
  have h2 := α.top_lt_card
  refine ⟨by omega, fun ht => ?_⟩
  obtain ⟨p, hp⟩ := α.exists_pieceFloor (i := 0) (Nat.zero_le _)
  obtain ⟨q, hq⟩ := α.exists_pieceFloor (i := 1) ht.ge
  have hpq : p ≠ q := fun e => by rw [e, hq] at hp; exact one_ne_zero hp
  have hU : ({p, q} : Finset α.floorPieces) = Finset.univ := Finset.eq_univ_of_card _ (by rw [Finset.card_pair hpq]; omega)
  have hall : ∀ r, r = p ∨ r = q := fun r => by
    have h8 : r ∈ ({p, q} : Finset α.floorPieces) := by rw [hU]; exact Finset.mem_univ r
    simpa using h8
  choose ip hip _ using fun p => h.existsUnique_ind hR hF (h.isSol_piece hα p)
  have h3 := h.sum_ind_le hR hF hα hi hip
  rw [← hU, Finset.sum_pair hpq] at h3
  have h4 := h.one_le_ind hR hF (h.isSol_piece hα p) (hip p)
  have h5 := h.one_le_ind hR hF (h.isSol_piece hα q) (hip q)
  have h6 : ip p = 1 := by omega
  have h7 : ip q = 1 := by omega
  exact ⟨α.piece p, α.piece q, ⟨ht, stdCyl_iff.2 ((h.solution_iff α).1 hα).1, p, q, hp, hq, hall, ⟨.refl _⟩, ⟨.refl _⟩⟩, h.isSol_piece hα p, h.isSol_piece hα q, h6 ▸ hip p, h7 ▸ hip q⟩

end ConsistentPerturbation

end SFT
