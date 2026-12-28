import SFT.Invariance.JoinGerm

/-!
# Germs at the joined buildings of rigid curves

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 14 and 18.

The properties `IsFloorGerm`, `HasFloors` and `IsJoinGerm` of a germ of variations hold for one and the same germ over the building joined from two rigid curves. So the statements which assume them are not empty.

* `exists_floorGerm_hasFloors`: at every smooth object over a joined building there is a germ with `IsFloorGerm` and `HasFloors`; no perturbation occurs;
* **`ConsistentPerturbation.exists_joinGerm`**: for two rigid curves of a consistent perturbation `Λ`, joined along a matching which is not empty, there is a germ with `IsFloorGerm`, `HasFloors` and `IsJoinGerm`; `Λ` is along the germ the product of `Λ` at the two floors;
* `ConsistentPerturbation.hasFloorGerm`: the same in the form `HasFloorGerm`.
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

variable {R : CRRep δ}

set_option maxHeartbeats 4000000 in
/-- **At every smooth object over a joined building there is a germ whose parts are the floors along its whole domain** (`HasFloors`), the lower one for `bv` and the upper one for `bu`. The variations of the parts are determined to first order by the variation of `x`. -/
theorem exists_floorGerm_hasFloors (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : IsSection R.S.A.P R.F) {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u)
    (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hsm : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) :
    letI P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι)
      (bv bu : 𝒥) (fl : 𝒥 → ℕ), IsFaceGerm T xb Tb 𝔤 ∧ PieceVariations T xb Tb 𝒜 𝔤 ∧ IsFloorGerm hv hu M T Tb 𝔤 bv bu ∧ HasFloors T Tb 𝔤 fl ∧ fl bv = 0 ∧ fl bu = 1 ∧ ∀ w, scDeriv 𝔤.U 𝔤.g 0 w = 0 → ∀ b, scDeriv 𝔤.U (𝔤.gb b) 0 w = 0 := by
  letI P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  obtain ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, e, hface, 𝔓, hdg, hxb, hfl⟩ := exists_faceGerm_floor hR hs 𝒜 (stdCyl_join hv hu nv nu M).cylHolomorphic hx hsm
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
  have hcl : ∀ (i j : ℕ) (hi : i ≤ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top) (hj : j ≤ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top), i = j →
      buildingClass δ ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floorBlock hi) = buildingClass δ ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floorBlock hj) := by
    rintro i j hi hj rfl; rfl
  refine ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, bv, bu, fun b => (e b).1, hface, 𝔓, PieceVariations.isFloorGerm hv hu M nv nu hx hne hall ?_ ?_ 𝔓 fun w hw => ?_, ⟨fun w hw b => ?_, 𝔓.value⟩, hv0, hu1, hdg⟩
  · exact (hxb bv).trans ((hcl _ 0 _ (Nat.zero_le _) hv0).trans (buildingClass_eq.2 (floorBlock_join_low hv hu M nv)))
  · exact (hxb bu).trans ((hcl _ 1 _ le_rfl hu1).trans (buildingClass_eq.2 (floorBlock_join_upp hv hu M nu)))
  · obtain ⟨e', h2, h3, -⟩ := hfl w hw
    exact ⟨⟨e' bv, (h2 bv).trans hv0, h3 bv⟩, e' bu, (h2 bu).trans hu1, h3 bu⟩
  · obtain ⟨e', h2, h3, -⟩ := hfl w hw
    exact restrictsToFloor_of_restrictsTo (e' b) (h2 b) (h3 b)

/-- Without marked points on a sphere with the invariant `sphereInv` the mean value at these points is `0`. -/
theorem markVal_eq_zero {x : R.S.A.Obj} {α : Building H 3 (δ.δ 0).δ} (hx : R.g x = buildingClass δ α) (hm : α.data.sphereMark = ∅) {k : ℕ} (Ψ : Q → EuclideanSpace ℝ (Fin k)) : markVal R Ψ x = ULift.up 0 := by
  rw [markVal, hx, markMeanC_buildingClass, Building.markMean, hm]
  simp

/-- A chart at a building without marked points contains only such buildings. -/
theorem _root_.SFT.ChartTriv.mark_bld {x : R.S.A.Obj} (T : ChartTriv R x) {y : R.S.A.Obj} (h : (T.bld y).data.mark = ∅) (y' : R.S.A.Obj) : (T.bld y').data.mark = ∅ := by
  have h1 : (T.bld y').cls.1 = (bld T.i.X.hB).cls.1 := ChartData.type_glued _
  have h2 : (T.bld y).cls.1 = (bld T.i.X.hB).cls.1 := ChartData.type_glued _
  exact cls_mark.1 ((congrArg (fun t => t.2.1) (h1.trans h2.symm)).trans (cls_mark.2 h))

set_option maxHeartbeats 4000000 in
/-- **At two rigid curves one germ has all properties**: the parts are the floors along the whole domain, `Λ` is the product over the two parts, and no marked point occurs. -/
theorem ConsistentPerturbation.exists_joinGerm {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hadd : IndexAdditive R)
    {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (hM : M.dom.Nonempty) (rv : IsRigid R 𝒰 Λ v) (ru : IsRigid R 𝒰 Λ u) :
    ∃ (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (𝒥 : Type) (_ : Fintype 𝒥) (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b)))
      (Y : Type) (G : Y → ScBanach) (𝔤 : PartGerm R.S.A R.F x xb G) (bv bu : 𝒥) (fl : 𝒥 → ℕ),
      IsFloorGerm hv hu M T Tb 𝔤.toVarGerm bv bu ∧ HasFloors T Tb 𝔤.toVarGerm fl ∧ fl bv = 0 ∧ fl bu = 1 ∧ ∀ bm, IsJoinGerm hv hu M T 𝔤 Λ (fun _ => Λ) bv bu bm := by
  classical
  obtain ⟨N, Φ, hΦ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (hΦ.linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ))
  have hα := (OrientationSigns.isFace_join_iff h hR hF hadd hv hu rv.2.1 ru.2.1 M hM).2 ⟨rv, ru⟩
  obtain ⟨x, T₀, ⟨f₀⟩⟩ := h.exists_triv hR hF hα.1.1
  have hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) := (class_bld T₀).trans (buildingClass_eq.2 ⟨f₀.symm⟩)
  obtain ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, bv, bu, fl, hface, 𝔓, hg, hfl, h0, h1, hdg⟩ := exists_floorGerm_hasFloors hR hF.1.1.1 𝒜 hv hu M (not_isTrivialCyl_of_conn hv rv.2.1) (not_isTrivialCyl_of_conn hu ru.2.1) hx (smooth_of_solution h hR hF hα.1.1 hx)
  have hrig : ∀ b, IsRigid R 𝒰 Λ ((Tb b).bld (R.S.A.X.PObj.levelVal 1 (xb b))) := fun b => by
    rcases hg.all b with rfl | rfl
    · exact ru.iso hg.isou.some
    · exact rv.iso hg.isov.some
  have hc : ∀ b, ((Tb b).bld (R.S.A.X.PObj.levelVal 1 (xb b))).cls.IsConn := fun b => (hrig b).2.1
  have 𝔓' := PieceVariations.connPieces (fun β => β.floorPartition) hc 𝔓
  have hface' := IsFaceGerm.connPieces (fun β => β.floorPartition) hc hface
  have hT : IsSolutionFor 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x)) := (hα.iso hg.iso.some).1.1
  have hso := h.supports_onto hR hF 𝔓' hface' hT fun b => (hrig b).1.1
  have hmark : (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.mark = ∅ := (hα.iso hg.iso.some).2.2
  refine ⟨x, T, 𝒥, h𝒥, xb, Tb, _, _, 𝔓'.toPartGerm hR hF.1.1.1, bv, bu, fl, hg, hfl, h0, h1, fun bm => ?_⟩
  exact
    { iso := hg.iso
      ne := hg.ne
      all := hg.all
      product := h.isProductAlong 𝔓' hface' (by rw [class_bld T]; exact hT.1) fun b => by rw [class_bld (Tb b)]; exact (hrig b).1.1.1
      supports := hso.1
      onto := hso.2
      deriv := hdg
      value := fun Ψ => by
        filter_upwards [𝔤.isOpen.mem_nhds 𝔤.zero_mem] with w hw
        exact (markVal_eq_zero (buildingClass_bld T (𝔓'.mem_V w hw)).symm (BuildingData.sphereMark_eq_empty (T.mark_bld hmark _)) Ψ).trans (markVal_eq_zero (buildingClass_bld (Tb bm) (𝔓'.mem_Vb bm w hw)).symm (BuildingData.sphereMark_eq_empty ((Tb bm).mark_bld (hrig bm).2.2 _)) Ψ).symm }

/-- **`HasFloorGerm` at two rigid curves**, for the same perturbation at both floors. -/
theorem ConsistentPerturbation.hasFloorGerm {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hadd : IndexAdditive R)
    {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (hM : M.dom.Nonempty) (rv : IsRigid R 𝒰 Λ v) (ru : IsRigid R 𝒰 Λ u) (up : Bool) : HasFloorGerm R Λ Λ Λ up hv hu M := by
  obtain ⟨x, T, 𝒥, h𝒥, xb, Tb, Y, G, 𝔤, bv, bu, -, hg, -, -, -, hj⟩ := h.exists_joinGerm hR hF hadd hv hu M hM rv ru
  exact ⟨x, T, 𝒥, h𝒥, xb, Tb, Y, G, 𝔤, _, bv, bu, hg, hj _, rfl, rfl⟩

end SFT

