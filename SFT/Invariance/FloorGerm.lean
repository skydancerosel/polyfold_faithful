import SFT.Invariance.FloorPartition
import SFT.Hamiltonian.BranchSolutions

/-!
# Germs of variations with one part for each floor

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 and 18.

* `Building.buildingClass_piece_floor`: the part of `floorPartition` on the floor `j` is the floor `j` as a building of height one;
* **`exists_faceGerm_floor`**: at every smooth object over a building `α` which is holomorphic on its trivial cylinders there is a germ of variations which parametrizes its stratum with one part for each floor of `α`. Each floor has its own shift, also if it is not connected.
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

/-- **The variation of a part is determined to first order by the variation of the building**: if the derivative of the variation of the building vanishes in the direction `v`, then so do those of the parts, since these are functions of it. -/
theorem _root_.SFT.FaceSetup.GermDom.deriv_gb {𝒞 : ChartData δ → Prop} {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞} {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1} {𝒥 : Type}
    {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U) {v : F.X.Var 0} (h : scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 v = 0) (b : 𝒥) : scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) U (F.gb b) 0 v = 0 := by
  have hU := (relOpen_univ' G.isOpen).isScDomain
  have h0 : (0 : F.X.Var 1) ∈ F.X.Var.lvlSet U 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact G.zero_mem
  have h1 := scDeriv_comp hU (isScDomain_univ _) G.smooth_g.isSc1 (F.𝔮 b).isScSmooth_res.isSc1 (mapsTo_univ _ _) h0
  have h2 : IsScSmooth (E := F.X.Var) (F := (F.Xb b).Sp) U ((F.𝔮 b).res ∘ F.X.var) := IsScSmooth.comp hU (isScDomain_univ _) (F.𝔮 b).isScSmooth_res G.smooth_g (mapsTo_univ _ _)
  have h3 := scDeriv_comp hU (F.Xb b).retr.isScDomain h2.isSc1 (F.Xb b).retr.isScSmooth.isSc1 (fun u hu => (G.varb b hu).2) h0
  refine (congrArg (fun T : F.X.Var 0 →L[ℝ] (F.Xb b).Sp 0 => T v) h3).trans ?_
  refine (congrArg (scDeriv (F.Xb b).retr.U (F.Xb b).retr _) ((congrArg (fun T : F.X.Var 0 →L[ℝ] (F.Xb b).Sp 0 => T v) h1).trans ?_)).trans (map_zero _)
  exact (congrArg (scDeriv univ (F.𝔮 b).res _) h).trans (map_zero _)

/-- **The part on the floor `j`** is this floor as a building of height one. -/
theorem Building.buildingClass_piece_floor {β : Building H 3 (δ.δ 0).δ} (i : β.floorPartition.idx) {j : ℕ} (hj : j ≤ β.data.top) (h : β.data.floor (β.floorPartition.base i) = j) :
    buildingClass δ (letI := β.floorPartition; β.piece i) = buildingClass δ (β.floorBlock hj) := by
  have h3 := floor_base_floor (α := β) i
  have h4 : ∀ (k : ℕ) (hk : k ≤ β.data.top), k = Fin.val (n := β.data.top + 1) i → buildingClass δ (letI := β.floorPartition; β.piece i) = buildingClass δ (β.floorBlock hk) := by
    rintro k hk rfl
    exact (formClass_part_congr h3 h3 (β.floorPartition.isPart i) (β.isPart_floorPart hk) 0).1
  exact h4 j hj (h.symm.trans h3)

set_option maxHeartbeats 1000000 in
/-- **A product formula along the germ gives the condition `Supports`**: a vector of positive weight vanishes on the trivial cylinders, and its restrictions to the parts have positive weight. -/
theorem supports_of_isProductAt [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] {R : CRRep δ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : Ambient J Φ} {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {B : Type} [Fintype B] {xb : B → R.S.A.X.PObj.Level 1}
    {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} (𝔓 : PieceVariations T xb Tb 𝒜 𝔤) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : IsSection R.S.A.P R.F)
    {Λ : FormSpace δ → ℚ≥0} {Λb : B → FormSpace δ → ℚ≥0}
    (hp : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), u ∈ 𝔤.U → ∃ e : B ≃ (T.bld (𝔤.pt u)).floorPieces, (∀ b, RestrictsTo T (Tb b) (𝔤.pt u) (𝔤.ptb b u) (e b) fun w w' => ((𝔤.cb b) w').2 = 𝔤.n b u (𝔤.c w).2) ∧
      ∀ e₁ : (T.bld (𝔤.pt u)).Forms, IsProductAt (Λ (formClass (T.bld (𝔤.pt u)) e₁)) (fun p => Λb (e.symm p)) e₁) : (𝔓.toPartGerm hR hs).Supports (pullΛ R Λ) fun b => pullΛ R (Λb b) := by
  classical
  filter_upwards [hp, isProductAlong_of_isProductAt 𝔓 hp, 𝔤.isOpen.mem_nhds 𝔤.zero_mem] with u h1 h3 hu w hw hpos
  obtain ⟨e', -, h2⟩ := h1 hu
  obtain ⟨wb, h4, h5⟩ := h3.1 w hw hpos
  refine ⟨fun b => ⟨wb b, (h4 b).1, ?_, (h4 b).2⟩, fun z => 𝔓.value u hu ⟨w, hw⟩ (pullΛ_eq_prod (𝔓.mem_V u hu) h2 ⟨w, hw⟩ hpos).1 z⟩
  rw [h5] at hpos
  exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.1 hpos.ne' b (Finset.mem_univ b))

variable {R : CRRep δ} (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : IsSection R.S.A.P R.F)

set_option maxHeartbeats 8000000 in
include hR hs in
/-- **A germ of variations with one part for each floor.** At every smooth object `x` over a building `α` which is holomorphic on its trivial cylinders there is a germ of variations which parametrizes the stratum of `x`, with parts `b` which correspond to the floors `e(b)` of `α`; the objects `x_b` lie over these floors, and along the germ the part `b` lies over the floor `e(b)` of the building over the variation. The variations of the parts are determined to first order by the variation of `x`. -/
theorem exists_faceGerm_floor {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {α : Building H 3 (δ.δ 0).δ} (hα : α.CylHolomorphic)
    {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (hsm : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) :
    letI P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι)
      (e : 𝒥 ≃ Fin (α.data.top + 1)), IsFaceGerm T xb Tb 𝔤 ∧ PieceVariations T xb Tb 𝒜 𝔤 ∧ (∀ w, scDeriv 𝔤.U 𝔤.g 0 w = 0 → ∀ b, scDeriv 𝔤.U (𝔤.gb b) 0 w = 0) ∧ (∀ b, R.g (R.S.A.X.PObj.levelVal 1 (xb b)) = buildingClass δ (α.floorBlock (Nat.lt_succ_iff.1 (e b).2))) ∧
        ∀ u ∈ 𝔤.U, ∃ e' : 𝒥 ≃ (T.bld (𝔤.pt u)).floorPieces, (∀ b, pieceFloor (e' b) = (e b).1) ∧ (∀ b, RestrictsTo T (Tb b) (𝔤.pt u) (𝔤.ptb b u) (e' b) fun w w' => ((𝔤.cb b) w').2 = 𝔤.n b u (𝔤.c w).2) ∧
          ∀ b (hb : (e b).1 ≤ (T.bld (𝔤.pt u)).data.top), R.g (𝔤.ptb b u) = buildingClass δ ((T.bld (𝔤.pt u)).floorBlock hb) := by
  letI P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  obtain ⟨𝒥, h𝒥, F, e, he⟩ := exists_faceSetup_parts hsm fun β _ => invariantParts_floor β
  have hP : F.HasParts := fun p hp hr ha _ b =>
    F.exists_floorPart hp hr e (fun b => by
      obtain ⟨g, hg⟩ := he b
      have h3 : range ((bld F.hB).pieceIncl (e b)) = pieceSet (e b) := (bld F.hB).dom.range_incl _
      refine Eq.trans ?_ h3
      rw [← g.φ.surjective.range_comp]
      exact congrArg range (funext fun y => (hg y).symm)) ha b
  obtain ⟨Λ, U, G, k1, k2⟩ := FaceSetup.exists_pieceVariations 𝒜 (ontoCylStatement (𝒜 := 𝒜)) F hP hR hs
  have k3 : ∀ w, scDeriv (F.germ G Λ).U (F.germ G Λ).g 0 w = 0 → ∀ b, scDeriv (F.germ G Λ).U ((F.germ G Λ).gb b) 0 w = 0 := fun w hw b => G.deriv_gb hw b
  have h𝒥' := Fintype.ofFinite 𝒥
  obtain ⟨T, xb, Tb, 𝔤, h1, h2, h0⟩ : ∃ (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι),
      IsFaceGerm T xb Tb 𝔤 ∧ ((∀ z, (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.IsTrivialCyl z → (T.bld (R.S.A.X.PObj.levelVal 1 x)).crSection δ z = 0) → PieceVariations T xb Tb 𝒜 𝔤) ∧ (∀ w, scDeriv 𝔤.U 𝔤.g 0 w = 0 → ∀ b, scDeriv 𝔤.U (𝔤.gb b) 0 w = 0) := ⟨F.T, F.xb, F.Tb, F.germ G Λ, k1, k2, k3⟩
  clear k3 k2 k1 hP he e
  obtain ⟨f⟩ := buildingClass_eq.1 (hx.symm.trans (buildingClass_bld T T.mem).symm)
  have 𝔓 := h2 (hα.iso f)
  obtain ⟨fl, hfl⟩ := h1.pieces_floor
  -- the floors of `α`
  obtain ⟨e₀, hf₀, he₀⟩ := hfl 0 𝔤.zero_mem
  obtain ⟨f'⟩ := buildingClass_eq.1 (show buildingClass δ (T.bld (𝔤.pt 0)) = buildingClass δ α by rw [𝔤.pt_zero, buildingClass_bld T T.mem, hx])
  obtain ⟨κ, hκ, hg⟩ := exists_partsEquiv f' (carriesParts_floor f')
  let e : 𝒥 ≃ Fin (α.data.top + 1) := e₀.trans (Equiv.ofBijective κ hκ)
  have hef : ∀ b, (e b).1 = fl b := fun b => by
    have h3 : pieceFloor (κ (e₀ b)) = Fin.val (n := α.data.top + 1) (κ (e₀ b)) := floor_base_floor _
    obtain ⟨g, hg⟩ := hg (e₀ b)
    obtain ⟨y, -⟩ := (α.piece (κ (e₀ b))).isBuilding.nontrivial 0 (Nat.zero_le _)
    obtain ⟨y, rfl⟩ := g.φ.surjective y
    have h4 : α.pieceIncl (κ (e₀ b)) (g.φ.φ y) ∈ pieceSet (κ (e₀ b)) := (α.dom.range_incl _).subset ⟨_, rfl⟩
    have h5 : (T.bld (𝔤.pt 0)).pieceIncl (e₀ b) y ∈ pieceSet (e₀ b) := ((T.bld (𝔤.pt 0)).dom.range_incl _).subset ⟨_, rfl⟩
    have h6 := floor_of_mem_pieceSet h4
    rw [hg, f'.floor, floor_of_mem_pieceSet h5, hf₀] at h6
    exact h3.symm.trans h6.symm
  have hxb : ∀ b, R.g (R.S.A.X.PObj.levelVal 1 (xb b)) = buildingClass δ (α.floorBlock (Nat.lt_succ_iff.1 (e b).2)) := fun b => by
    have h6 : R.g (𝔤.ptb b 0) = buildingClass δ ((T.bld (𝔤.pt 0)).piece (e₀ b)) := ConsistentPerturbation.g_of_restrictsTo (he₀ b) (𝔓.mem_Vb b 0 𝔤.zero_mem)
    rw [𝔤.ptb_zero] at h6
    exact h6.trans ((buildingClass_eq.2 ⟨(hg (e₀ b)).choose⟩).trans (Building.buildingClass_piece_floor (κ (e₀ b)) _ (floor_base_floor _)))
  refine ⟨𝒥, h𝒥', T, xb, Tb, 𝔤, e, h1, 𝔓, h0, hxb, fun u hu => ?_⟩
  obtain ⟨e', hf', he'⟩ := hfl u hu
  exact ⟨e', fun b => (hf' b).trans (hef b).symm, he', fun b hb => (ConsistentPerturbation.g_of_restrictsTo (he' b) (𝔓.mem_Vb b u hu)).trans (Building.buildingClass_piece_floor (e' b) hb ((hf' b).trans (hef b).symm))⟩

end SFT
