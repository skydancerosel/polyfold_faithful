import SFT.Invariance.FloorGerm
import SFT.Invariance.FloorBranches
import SFT.Invariance.BlockJoin
import SFT.Marked.FloorInjective
import SFT.Marked.PerturbationOver

/-!
# Cutting a building into its floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.7, 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 14, 18; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 2.3.8, 7.1.1.

Let `x` be an object over a building `α`. The objects `y` near `x` with the same degeneracy index as `x` lie over the buildings near `α` with the same number of floors. To such a `y` belong its floors, as buildings of height one.

* **`VarGerm.IsCut`**: a linear sc-operator `S` which assigns, in the charts, to `y` a variation `u(y)` of `x`, with `g(u(y)) = y` for all `y` near `x` with `d(y) = d(x)`; and `VarGerm.cut S b`: the map `y ↦ g_b(u(y))`;
* **`VarGerm.IsCut.isScSmoothOn_cut`**: the map is sc-smooth on an open neighbourhood of `x` in the ambient M-polyfold, also outside of the face;
* **`exists_faceGerm_cut`**: at every smooth object over a building which is holomorphic on its trivial cylinders there is a germ of variations with one part for each floor which has such an operator. No perturbation occurs;
* `IsFloorProduct`: the only property of a perturbation which is used: the value of `Λ` at the Cauchy–Riemann form of `γ` is the product of the values for the floors of `γ`, if the trivial cylinders of `γ` are holomorphic, and `0` otherwise;
* **`pullΛ_eq_prod_cut`**: then `Λ(∂̄ y) = ∏_b Λ_b(∂̄ y_b)` for the floors `y_b` of `y`;
* **`PerturbationOver.exists_cut`**: for a perturbation and a solution `x` which splits at its floors: the maps "floor `i`" are sc-smooth near `x`, they carry isomorphic objects of the face to isomorphic objects, and an object `y` of the face is a solution if and only if its trivial cylinders are holomorphic and all its floors are
  solutions; the weight of `y` is the product of the weights of the floors.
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

universe u

/-! ## 1. The cut map of a germ of variations -/

namespace Polyfold.SBLocalization.VarGerm

variable {A : SEP.{u}} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : VarGerm A x xb G)

/-- The variation `u(y) = S(y − x)` which `S` assigns to `y`, in the chart at `x`. -/
def coord (S : ScOperator 𝔤.c.φ.model.E 𝔤.V) (y : A.Obj) : 𝔤.V 0 := S 0 (𝔤.c.φ y) - S 0 (𝔤.c.φ (A.X.PObj.levelVal 1 x))

/-- **The cut map**: the part `b` of the variation `u(y)`. -/
def cut (S : ScOperator 𝔤.c.φ.model.E 𝔤.V) (b : B) (y : A.Obj) : A.Obj := 𝔤.ptb b (𝔤.coord S y)

/-- The set on which the cut map is considered: the `y` in the chart for which `u(y)` lies in the domain of the germ. -/
def cutDom (S : ScOperator 𝔤.c.φ.model.E 𝔤.V) : Set A.Obj := 𝔤.c.φ.source ∩ 𝔤.coord S ⁻¹' 𝔤.U

variable {𝔤} {S : ScOperator 𝔤.c.φ.model.E 𝔤.V}

theorem coord_center : 𝔤.coord S (A.X.PObj.levelVal 1 x) = 0 := sub_self _

theorem cut_center (b : B) : 𝔤.cut S b (A.X.PObj.levelVal 1 x) = A.X.PObj.levelVal 1 (xb b) := by rw [cut, coord_center, 𝔤.ptb_zero]

theorem continuousOn_coord : ContinuousOn (𝔤.coord S) 𝔤.c.φ.source := ((S 0).continuous.comp_continuousOn 𝔤.c.φ.continuousOn_toFun).sub continuousOn_const

variable (𝔤 S) in
theorem isOpen_cutDom : IsOpen (𝔤.cutDom S) := continuousOn_coord.isOpen_inter_preimage 𝔤.c.φ.isOpen_source 𝔤.isOpen

variable (𝔤 S) in
theorem mem_cutDom : A.X.PObj.levelVal 1 x ∈ 𝔤.cutDom S := ⟨𝔤.mem, by change 𝔤.coord S _ ∈ 𝔤.U; rw [coord_center]; exact 𝔤.zero_mem⟩

variable (𝔤 S) in
/-- **The operator `S` gives a cut map**: `x` is a smooth point, and the variation `u(y)` leads to `y`, for all `y` near `x` with the degeneracy index of `x`. -/
structure IsCut : Prop where
  smooth : 𝔤.c.φ (A.X.PObj.levelVal 1 x) ∈ 𝔤.c.φ.model.E.smooth
  face : ∀ᶠ y in 𝓝 (A.X.PObj.levelVal 1 x), A.X.PObj.degIndex y = A.X.PObj.degIndex (A.X.PObj.levelVal 1 x) → 𝔤.g (𝔤.coord S y) = 𝔤.c.φ y

/-- On the face the variation `u(y)` leads to `y`. -/
theorem IsCut.eventually_pt (h : 𝔤.IsCut S) : ∀ᶠ y in 𝓝 (A.X.PObj.levelVal 1 x), y ∈ 𝔤.cutDom S ∧ (A.X.PObj.degIndex y = A.X.PObj.degIndex (A.X.PObj.levelVal 1 x) → 𝔤.pt (𝔤.coord S y) = y) := by
  filter_upwards [h.face, (𝔤.isOpen_cutDom S).mem_nhds (𝔤.mem_cutDom S)] with y h1 h2
  exact ⟨h2, fun h3 => (congrArg 𝔤.c.φ.symm (h1 h3)).trans (𝔤.c.φ.symm_apply_apply h2.1)⟩

/-- **The cut map is sc-smooth** as a map into the M-polyfold of objects, on an open neighbourhood of `x`. -/
theorem IsCut.isScSmoothOn_cut (h : 𝔤.IsCut S) (b : B) : A.X.PObj.IsScSmoothOn A.X.PObj (𝔤.cut S b) (𝔤.cutDom S) := by
  have hO : ∀ {u}, u ∈ 𝔤.U → 𝔤.gb b u ∈ (𝔤.cb b).φ.toPartialEquiv.target := fun hu => (𝔤.cb b).φ.target_eq.symm.subset (𝔤.maps_gb b hu)
  have hmaps : MapsTo (𝔤.cut S b) (𝔤.cutDom S) (𝔤.cb b).φ.source := fun y hy => (𝔤.cb b).φ.toPartialEquiv.map_target (hO hy.2)
  have hcont : ContinuousOn (𝔤.cut S b) (𝔤.cutDom S) :=
    ((𝔤.cb b).φ.continuousOn_invFun.comp (𝔤.smooth_gb b).isSc1.isSc0.continuousOn_base (𝔤.maps_gb b)).comp (continuousOn_coord.mono inter_subset_left) fun _ hy => hy.2
  refine MPolyfold.IsScSmoothOn.of_exists_charts (𝔤.isOpen_cutDom S) hcont fun y hy => ⟨𝔤.c.φ, (𝔤.cb b).φ, 𝔤.cutDom S, 𝔤.c.isChart, (𝔤.cb b).isChart, 𝔤.isOpen_cutDom S, hy, fun z hz => ⟨hz, hz.1⟩, hmaps, ?_⟩
  -- the map in the charts
  let κ : 𝔤.c.φ.model.E 0 → 𝔤.V 0 := fun p => S 0 p + -(S 0 (𝔤.c.φ (A.X.PObj.levelVal 1 x)))
  have hκs : S 0 (𝔤.c.φ (A.X.PObj.levelVal 1 x)) ∈ 𝔤.V.smooth := (S.isScSmooth (isScDomain_univ _)).isSc1.isSc0.mem_smooth (mem_univ _) h.smooth
  have hκ : IsScSmooth (E := 𝔤.c.φ.model.E) (F := 𝔤.V) univ κ :=
    IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _) (isScSmooth_add_const (𝔤.V.smooth.neg_mem hκs) (isScDomain_univ _)) (S.isScSmooth (isScDomain_univ _)) (mapsTo_univ _ _)
  have hval : ∀ z ∈ 𝔤.cutDom S, κ (𝔤.c.φ z) = 𝔤.coord S z := fun z _ => (sub_eq_add_neg _ _).symm
  have hcalc : ∀ z ∈ 𝔤.cutDom S, ((𝔤.cb b).φ ∘ 𝔤.cut S b ∘ 𝔤.c.φ.symm) (𝔤.c.φ z) = 𝔤.gb b (κ (𝔤.c.φ z)) := fun z hz => by
    change (𝔤.cb b).φ (𝔤.cut S b (𝔤.c.φ.symm (𝔤.c.φ z))) = _
    rw [𝔤.c.φ.symm_apply_apply hz.1, hval z hz]
    exact (𝔤.cb b).φ.toPartialEquiv.right_inv (hO hz.2)
  refine ⟨?_, fun r hr => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [hcalc z hz, hval z hz]
    exact 𝔤.maps_gb b hz.2
  · have hrz : ∀ p ∈ r.U, ∃ z ∈ 𝔤.cutDom S, 𝔤.c.φ z = r p := fun p hp => hr.subset (r.apply_mem_retract hp)
    have h1 : IsScSmooth r.U (κ ∘ r) := IsScSmooth.comp r.isScDomain (isScDomain_univ _) hκ r.isScSmooth (mapsTo_univ _ _)
    have h2 : MapsTo (κ ∘ r) r.U 𝔤.U := fun p hp => by
      obtain ⟨z, hz, h3⟩ := hrz p hp
      change κ (r p) ∈ 𝔤.U
      rw [← h3, hval z hz]
      exact hz.2
    refine (IsScSmooth.comp r.isScDomain (relOpen_univ 𝔤.isOpen).isScDomain (𝔤.smooth_gb b) h1 h2).congr r.isScDomain fun p hp => ?_
    obtain ⟨z, hz, h3⟩ := hrz p hp
    change 𝔤.gb b (κ (r p)) = ((𝔤.cb b).φ ∘ 𝔤.cut S b ∘ 𝔤.c.φ.symm) (r p)
    rw [← h3]
    exact (hcalc z hz).symm

end Polyfold.SBLocalization.VarGerm

namespace SFT

open Building ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 2. Existence -/

/-- The operator which forgets the gluing parameters at the interfaces: `(r, a, ũ, v) ↦ (a, ũ, v)`. -/
def ChartData.forget (X : ChartData δ) : ScOperator X.Sp X.Var where
  lvl m := (ContinuousLinearMap.snd ℝ (Fin X.B.top → ℝ) (((ScBanach.const (FloorNode X.B → ℂ)).prod (ZSp δ X.hB X.N)) m)).prodMap (ContinuousLinearMap.id ℝ X.𝓕.DefPar)
  incl_comm _ _ := rfl

/-- **The germ of a system of compatible charts has a cut map.** -/
theorem FaceSetup.isCut {𝒞 : ChartData δ → Prop} {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞} {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Finite 𝒥]
    (F : FaceSetup a x 𝒥) {U : Set (F.X.Var 0)} (G : F.GermDom U) {ι : Type} [Fintype ι] (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)) :
    (F.germ G Λ).IsCut (show ScOperator (F.germ G Λ).c.φ.model.E (F.germ G Λ).V from F.X.forget) := by
  have hc : (F.T.pt (a.S.A.X.PObj.levelVal 1 x)).1 = F.X.center := congrArg Subtype.val F.pt_center
  refine ⟨?_, ?_⟩
  · change (F.T.pt (a.S.A.X.PObj.levelVal 1 x)).1 ∈ F.X.Sp.smooth
    rw [hc]
    exact F.X.center_smooth F.smooth_center
  · filter_upwards [F.t.iso.base.isOpen_source.mem_nhds F.t.mem] with y a3 hd
    have hr := (F.T.degIndex_eq_top_iff a3).1 (hd.trans FaceSetup.degIndex_x)
    change F.X.var (F.X.forget 0 (F.T.pt y).1 - F.X.forget 0 (F.T.pt (a.S.A.X.PObj.levelVal 1 x)).1) = (F.T.pt y).1
    rw [hc]
    have h4 : F.X.center + F.X.ins 0 (F.X.forget 0 (F.T.pt y).1 - F.X.forget 0 F.X.center) = (F.T.pt y).1 := by
      refine Prod.ext (Prod.ext (funext fun m => ?_) ?_) ?_
      · exact (add_zero _).trans ((center_r (X := F.X) m).trans (hr m).symm)
      · exact add_sub_cancel _ _
      · exact add_sub_cancel _ _
    exact (congrArg F.X.retr h4).trans (F.X.retr.apply_eq_self_of_mem_retract (F.T.pt y).2)

variable {R : CRRep δ}

set_option maxHeartbeats 2000000 in
/-- **The parts of a germ with one part for each floor**: they correspond to the floors of `α`, the objects `x_b` lie over these floors, and along the germ the part `b` lies over the floor `e(b)` of the building over the variation. -/
theorem IsFaceGerm.exists_floorEquiv {ι : Type} [Fintype ι] {α : Building H 3 (δ.δ 0).δ} {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) {𝒥 : Type} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)}
    {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι}
    (h1 : letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition; IsFaceGerm T xb Tb 𝔤) (hV : ∀ b, ∀ u ∈ 𝔤.U, 𝔤.ptb b u ∈ (Tb b).V) :
    letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∃ e : 𝒥 ≃ Fin (α.data.top + 1), ∀ u ∈ 𝔤.U, ∃ e' : 𝒥 ≃ (T.bld (𝔤.pt u)).floorPieces, (∀ b, pieceFloor (e' b) = (e b).1) ∧ (∀ b, RestrictsTo T (Tb b) (𝔤.pt u) (𝔤.ptb b u) (e' b) fun w w' => ((𝔤.cb b) w').2 = 𝔤.n b u (𝔤.c w).2) ∧
      ∀ b (hb : (e b).1 ≤ (T.bld (𝔤.pt u)).data.top), R.g (𝔤.ptb b u) = buildingClass δ ((T.bld (𝔤.pt u)).floorBlock hb) := by
  let _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  obtain ⟨fl, hfl⟩ := h1.pieces_floor
  obtain ⟨e₀, hf₀, -⟩ := hfl 0 𝔤.zero_mem
  obtain ⟨f'⟩ := buildingClass_eq.1 (show buildingClass δ (T.bld (𝔤.pt 0)) = buildingClass δ α by rw [𝔤.pt_zero, buildingClass_bld T T.mem, hx])
  let e : 𝒥 ≃ Fin (α.data.top + 1) := e₀.trans (finCongr (congrArg (· + 1) f'.top.symm))
  have hef : ∀ b, (e b).1 = fl b := fun b => (floor_base_floor (α := T.bld (𝔤.pt 0)) (e₀ b)).symm.trans (hf₀ b)
  refine ⟨e, fun u hu => ?_⟩
  obtain ⟨e', hf', he'⟩ := hfl u hu
  exact ⟨e', fun b => (hf' b).trans (hef b).symm, he', fun b hb => (ConsistentPerturbation.g_of_restrictsTo (he' b) (hV b u hu)).trans (Building.buildingClass_piece_floor (e' b) hb ((hf' b).trans (hef b).symm))⟩

variable (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : IsSection R.S.A.P R.F)

set_option maxHeartbeats 8000000 in
include hR hs in
/-- **At every smooth object over a building which is holomorphic on its trivial cylinders there is a germ of variations with one part for each floor and with a cut map.** The germ separates the objects of the face by their floors. -/
theorem exists_faceGerm_cut {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {α : Building H 3 (δ.δ 0).δ} (hα : α.CylHolomorphic)
    {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (hsm : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) :
    letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι)
      (e : 𝒥 ≃ Fin (α.data.top + 1)) (S : ScOperator 𝔤.c.φ.model.E 𝔤.V), IsFaceGerm T xb Tb 𝔤 ∧ PieceVariations T xb Tb 𝒜 𝔤 ∧ (∀ w, scDeriv 𝔤.U 𝔤.g 0 w = 0 → ∀ b, scDeriv 𝔤.U (𝔤.gb b) 0 w = 0) ∧ 𝔤.IsCut S ∧ SeparatesFloors T 𝔤 ∧
        ∀ u ∈ 𝔤.U, ∃ e' : 𝒥 ≃ (T.bld (𝔤.pt u)).floorPieces, (∀ b, pieceFloor (e' b) = (e b).1) ∧ (∀ b, RestrictsTo T (Tb b) (𝔤.pt u) (𝔤.ptb b u) (e' b) fun w w' => ((𝔤.cb b) w').2 = 𝔤.n b u (𝔤.c w).2) ∧
          ∀ b (hb : (e b).1 ≤ (T.bld (𝔤.pt u)).data.top), R.g (𝔤.ptb b u) = buildingClass δ ((T.bld (𝔤.pt u)).floorBlock hb) := by
  let _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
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
  have k4 := F.isCut G Λ
  have hi : ∀ b, (F.𝔓.i b).1 = (e b).1 := fun b => by
    obtain ⟨g, hg⟩ := he b
    obtain ⟨y, -⟩ := (F.𝔓.hC b).nontrivial 0 (Nat.zero_le _)
    have h3 : (bld F.hB).pieceIncl (e b) (g.φ.φ y) ∈ pieceSet (e b) := ((bld F.hB).dom.range_incl _).subset ⟨_, rfl⟩
    exact (F.𝔓.floor b y).symm.trans ((congrArg F.B.floor (hg y).symm).trans ((floor_of_mem_pieceSet h3).trans (floor_base_floor (α := bld F.hB) (e b))))
  have k5 : SeparatesFloors F.T (F.germ G Λ) := F.separatesFloors_germ ⟨fun b b' hb => e.injective (Fin.ext ((hi b).symm.trans ((congrArg Fin.val hb).trans (hi b')))), fun m => ⟨e.symm m, Fin.ext ((hi _).trans (congrArg Fin.val (e.apply_symm_apply m)))⟩⟩ G Λ
  have h𝒥' := Fintype.ofFinite 𝒥
  obtain ⟨T, xb, Tb, 𝔤, S, h1, h2, h0, h4, h5⟩ : ∃ (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι)
      (S : ScOperator 𝔤.c.φ.model.E 𝔤.V),
      IsFaceGerm T xb Tb 𝔤 ∧ ((∀ z, (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.IsTrivialCyl z → (T.bld (R.S.A.X.PObj.levelVal 1 x)).crSection δ z = 0) → PieceVariations T xb Tb 𝒜 𝔤) ∧ (∀ w, scDeriv 𝔤.U 𝔤.g 0 w = 0 → ∀ b, scDeriv 𝔤.U (𝔤.gb b) 0 w = 0) ∧ 𝔤.IsCut S ∧ SeparatesFloors T 𝔤 :=
    ⟨F.T, F.xb, F.Tb, F.germ G Λ, _, k1, k2, k3, k4, k5⟩
  clear k5 hi k4 k3 k2 k1 hP he e
  obtain ⟨f⟩ := buildingClass_eq.1 (hx.symm.trans (buildingClass_bld T T.mem).symm)
  have 𝔓 := h2 (hα.iso f)
  obtain ⟨e, he⟩ := h1.exists_floorEquiv hx 𝔓.mem_Vb
  exact ⟨𝒥, h𝒥', T, xb, Tb, 𝔤, e, S, h1, 𝔓, h0, h4, h5, he⟩

/-! ## 3. The floors of the objects of the face -/

section Face

variable {ι : Type} [Fintype ι] {α : Building H 3 (δ.δ 0).δ} {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)}
  {xb : 𝒥 → R.S.A.X.PObj.Level 1} {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} {S : ScOperator 𝔤.c.φ.model.E 𝔤.V}

variable (𝔤 S) in
/-- **The cut map carries the objects of the face in `O` to their floors**: `O` is an open neighbourhood of `x` in the domain of the cut map, and every `y ∈ O` with the degeneracy index of `x` lies over buildings `γ` with as many floors as `α`, and `cut_b(y)` lies over the floor `e(b)` of `γ`. -/
structure CutsOn (α : Building H 3 (δ.δ 0).δ) (e : 𝒥 ≃ Fin (α.data.top + 1)) (O : Set R.S.A.Obj) : Prop where
  isOpen : IsOpen O
  mem : R.S.A.X.PObj.levelVal 1 x ∈ O
  subset : O ⊆ 𝔤.cutDom S
  top_eq : ∀ y ∈ O, R.S.A.X.PObj.degIndex y = R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) → ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → γ.data.top = α.data.top
  floor : ∀ y ∈ O, R.S.A.X.PObj.degIndex y = R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) → ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → ∀ b (hb : (e b).1 ≤ γ.data.top), R.g (𝔤.cut S b y) = buildingClass δ (γ.floorBlock hb)

/-- **A germ with one part for each floor and with a cut map cuts the objects of the face into their floors.** -/
theorem exists_cutsOn (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) {e : 𝒥 ≃ Fin (α.data.top + 1)} (hS : 𝔤.IsCut S)
    (he : ∀ u ∈ 𝔤.U, ∀ b (hb : (e b).1 ≤ (T.bld (𝔤.pt u)).data.top), R.g (𝔤.ptb b u) = buildingClass δ ((T.bld (𝔤.pt u)).floorBlock hb)) {W : Set R.S.A.Obj} (hW : W ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x)) :
    ∃ O ⊆ W, CutsOn 𝔤 S α e O := by
  obtain ⟨O, h1, h2, h3⟩ := mem_nhds_iff.1 (hS.eventually_pt.and ((show ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), y ∈ W from hW).and (T.iso.base.isOpen_source.mem_nhds T.mem)))
  refine ⟨O, fun y hy => (h1 hy).2.1, h2, h3, fun y hy => (h1 hy).1.1, fun y _ hd γ hγ => ?_, fun y hy hd γ hγ b hb => ?_⟩
  · rw [← degIndex_eq_top hγ, hd, degIndex_eq_top hx]
  · have h4 := (h1 hy).1.2 hd
    have h5 := he _ (h1 hy).1.1.2 b
    rw [h4] at h5
    obtain ⟨f⟩ := buildingClass_eq.1 ((buildingClass_bld T (h1 hy).2.2).trans hγ)
    have h6 : (e b).1 ≤ (T.bld y).data.top := hb.trans f.top.le
    exact (h5 h6).trans (buildingClass_eq.2 (nonempty_iso_floorBlock_of_iso f h6 hb))

namespace CutsOn

variable {e : 𝒥 ≃ Fin (α.data.top + 1)} {O : Set R.S.A.Obj} (h : CutsOn 𝔤 S α e O)

include h in
/-- **The cut map is compatible with the morphisms**: a morphism between objects of the face in `O` gives morphisms between their floors. -/
theorem exists_mor (φ : R.S.A.Mor) (h1 : R.S.A.X.src φ ∈ O) (h2 : R.S.A.X.tgt φ ∈ O) (hd : R.S.A.X.PObj.degIndex (R.S.A.X.src φ) = R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x)) (b : 𝒥) :
    ∃ ψ : R.S.A.Mor, R.S.A.X.src ψ = 𝔤.cut S b (R.S.A.X.src φ) ∧ R.S.A.X.tgt ψ = 𝔤.cut S b (R.S.A.X.tgt φ) := by
  obtain ⟨T'⟩ := ChartTriv.nonempty R (R.S.A.X.src φ)
  have h3 := (buildingClass_bld T' T'.mem).symm
  have h4 := ((g_eq_iff R).2 (R.S.A.X.π_eq_π_iff.2 ⟨φ, rfl, rfl⟩)).symm.trans h3
  have h5 : (e b).1 ≤ (T'.bld (R.S.A.X.src φ)).data.top := by rw [h.top_eq _ h1 hd _ h3]; exact Nat.lt_succ_iff.1 (e b).2
  have hd' := (degIndex_eq_top h4).trans ((degIndex_eq_top h3).symm.trans hd)
  exact R.S.A.X.π_eq_π_iff.1 ((g_eq_iff R).1 ((h.floor _ h1 hd _ h3 b h5).trans (h.floor _ h2 hd' _ h4 b h5).symm))

end CutsOn

/-! ## 4. The weights -/

/-- **The product formula for the floors at the Cauchy–Riemann form of `γ`**: `Λ(γ, ∂̄_J̃ γ) = ∏_i Λ_i(γ_i, ∂̄_J̃ γ_i)` for the floors `γ_i` of `γ`, if the trivial cylinders of `γ` are holomorphic, and `Λ(γ, ∂̄_J̃ γ) = 0` otherwise. -/
def IsFloorProduct (Λ : FormSpace δ → ℚ≥0) (Λf : ℕ → FormSpace δ → ℚ≥0) (γ : Building H 3 (δ.δ 0).δ) : Prop :=
  open Classical in Λ (formClass γ γ.cr) = if γ.CylHolomorphic then ∏ i : Fin (γ.data.top + 1), Λf i (formClass (γ.floorBlock (Nat.lt_succ_iff.1 i.2)) (γ.floorBlock (Nat.lt_succ_iff.1 i.2)).cr) else 0

open Classical in
include hR hs in
/-- **The weight of an object of the face is the product of the weights of its floors.** Of the perturbation only the product formula for the floors at the building of this object is used. -/
theorem pullΛ_eq_prod_cut [Fintype 𝒥] {e : 𝒥 ≃ Fin (α.data.top + 1)} {O : Set R.S.A.Obj} (h : CutsOn 𝔤 S α e O) {Λ : FormSpace δ → ℚ≥0} {Λf : ℕ → FormSpace δ → ℚ≥0} {y : R.S.A.Obj} (hy : y ∈ O)
    (hd : R.S.A.X.PObj.degIndex y = R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x)) {γ : Building H 3 (δ.δ 0).δ} (hγ : R.g y = buildingClass δ γ) (hp : IsFloorProduct Λ Λf γ) :
    pullΛ R Λ (R.F y) = if γ.CylHolomorphic then ∏ b, pullΛ R (Λf (e b)) (R.F (𝔤.cut S b y)) else 0 := by
  rw [pullΛ_section hR hs Λ hγ, hp]
  refine if_congr Iff.rfl ?_ rfl
  have ht := h.top_eq y hy hd γ hγ
  refine Fintype.prod_equiv ((finCongr (congrArg (· + 1) ht)).trans e.symm) _ _ fun i => ?_
  have h1 : (e (((finCongr (congrArg (· + 1) ht)).trans e.symm) i)).1 = i.1 := by simp
  have h2 : ∀ (b : 𝒥) (j : ℕ) (hj : j ≤ γ.data.top), (e b).1 = j → Λf j (formClass (γ.floorBlock hj) (γ.floorBlock hj).cr) = pullΛ R (Λf (e b)) (R.F (𝔤.cut S b y)) := by
    rintro b _ hj rfl
    exact (pullΛ_section hR hs _ (h.floor y hy hd γ hγ b hj)).symm
  exact h2 _ _ _ h1

end Face

/-! ## 5. Consistent perturbations -/

section Consistent

variable {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

/-- **Consistency gives the product formula for the floors**, if the pieces and the floors lie in `𝒰`. -/
theorem HasPieceProduct.isFloorProduct (h : ConsistentPerturbation R 𝒰 Λ) {γ : Building H 3 (δ.δ 0).δ} (hγ : HasPieceProduct 𝒰 Λ γ) (hfl : ∀ i (hi : i ≤ γ.data.top), buildingClass δ (γ.floorBlock hi) ∈ 𝒰) : IsFloorProduct Λ (fun _ => Λ) γ := by
  classical
  have h1 := hγ.2 γ.cr
  unfold IsProductAt at h1
  refine h1.trans (if_congr Iff.rfl ?_ rfl)
  simp only [Building.resForm_cr]
  rw [← Fintype.prod_fiberwise (fun p : γ.floorPieces => (⟨pieceFloor p, Nat.lt_succ_iff.2 (γ.isBuilding.floor_le _)⟩ : Fin (γ.data.top + 1))) fun p => Λ (formClass (γ.piece p) (γ.piece p).cr)]
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨φ, k1, k2, k3⟩ := γ.exists_pieces_floorBlock (Nat.lt_succ_iff.1 i.2)
  rw [h.theta_eq_prod _ (hfl i _) (fun q => by rw [(k3 q).1]; exact hγ.1 _) fun y hy => absurd hy (not_isTrivialCyl_floorBlock _ y)]
  symm
  refine Fintype.prod_bijective (fun q => (⟨φ q, Fin.ext (show pieceFloor (φ q) = i.1 from (k2 _).1 ⟨q, rfl⟩)⟩ : {p : γ.floorPieces // (⟨pieceFloor p, Nat.lt_succ_iff.2 (γ.isBuilding.floor_le _)⟩ : Fin (γ.data.top + 1)) = i})) ⟨fun q q' hq => k1 (congrArg Subtype.val hq), fun p => ?_⟩ _ _ fun q => ?_
  · obtain ⟨q, hq⟩ := (k2 p.1).2 (congrArg Fin.val p.2)
    exact ⟨q, Subtype.ext hq⟩
  · obtain ⟨f⟩ := buildingClass_eq.1 (k3 q).1
    exact congrArg Λ (formClass_cr_iso f).symm

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ)

include h in
/-- **A building is a solution if and only if its trivial cylinders are holomorphic and its floors are solutions.** -/
theorem isSolutionFor_iff_floors {γ : Building H 3 (δ.δ 0).δ} : IsSolutionFor 𝒰 Λ γ ↔ γ.CylHolomorphic ∧ ∀ i (hi : i ≤ γ.data.top), IsSolutionFor 𝒰 Λ (γ.floorBlock hi) := by
  refine ⟨fun h1 => ⟨((h.solution_iff γ).1 h1).1, fun i hi => h.isSolutionFor_floorBlock hi fun p _ => h.isSol_piece h1 p⟩, fun ⟨h1, h2⟩ => (h.solution_iff γ).2 ⟨h1, fun p => ?_⟩⟩
  obtain ⟨φ, -, k2, k3⟩ := γ.exists_pieces_floorBlock (γ.isBuilding.floor_le (Building.pieceBase p))
  obtain ⟨q, hq⟩ := (k2 p).2 rfl
  have h3 := (k3 q).1
  rw [hq] at h3
  exact (h.isSol_piece (h2 _ _) q).iso (buildingClass_eq.1 h3)

end ConsistentPerturbation

open Classical in
/-- **The product formula for the floors at the Cauchy–Riemann form** for a building which splits at its floors, if the floors lie in `𝒰`. -/
theorem IsFloorSplit.isFloorProduct {γ : Building H 3 (δ.δ 0).δ} (h : IsFloorSplit 𝒰 Λ γ) (hfl : ∀ i (hi : i ≤ γ.data.top), buildingClass δ (γ.floorBlock hi) ∈ 𝒰) : IsFloorProduct Λ (fun _ => Λ) γ := by
  have h1 := h.product hfl γ.cr
  unfold IsProductAt at h1
  refine h1.trans (if_congr Iff.rfl (Finset.prod_congr rfl fun i _ => ?_) rfl)
  exact congrArg Λ ((formClass_part_congr (floor_base_floor i) (floor_base_floor i) (γ.floorPartition.isPart i) (γ.isPart_floorPart (Nat.lt_succ_iff.1 i.2)) γ.cr).2.trans (congrArg _ (resPart_cr _)))

namespace PerturbationOver

variable (h : PerturbationOver R 𝒰 Λ) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F)

open Classical in
set_option maxHeartbeats 2000000 in
include h hR hF in
/-- **The cut map at a solution which splits at its floors.** Let `x` lie over a solution `α`. There are an open neighbourhood `O` of `x` and maps `cut_i`, one for each floor of `α`, which are sc-smooth on `O`, such that on the face `{y ∈ O | d(y) = d(x)}`:
morphisms `y → y'` give morphisms `cut_i(y) → cut_i(y')`; and if `y` lies over `γ`, then `γ` has as many floors as `α`, `cut_i(y)` lies over the floor `i` of `γ`, the weight of `y` is the product of the weights of the `cut_i(y)` if the trivial cylinders of `γ` are holomorphic and `0` otherwise, and
`γ` is a solution if and only if its trivial cylinders are holomorphic and all `cut_i(y)` lie over solutions. -/
theorem exists_cut {α₀ : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α₀) (hsp : SplitsAtFloors 𝒰 Λ α₀) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α₀) :
    ∃ (O : Set R.S.A.Obj) (cut : Fin (α₀.data.top + 1) → R.S.A.Obj → R.S.A.Obj), R.S.A.X.PObj.levelVal 1 x ∈ O ∧ (∀ i, R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj (cut i) O) ∧
      (∀ φ : R.S.A.Mor, R.S.A.X.src φ ∈ O → R.S.A.X.tgt φ ∈ O → R.S.A.X.PObj.degIndex (R.S.A.X.src φ) = α₀.data.top → ∀ i, ∃ ψ : R.S.A.Mor, R.S.A.X.src ψ = cut i (R.S.A.X.src φ) ∧ R.S.A.X.tgt ψ = cut i (R.S.A.X.tgt φ)) ∧
      ∀ y ∈ O, R.S.A.X.PObj.degIndex y = α₀.data.top → ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → γ.data.top = α₀.data.top ∧ (∀ i (hi : i.1 ≤ γ.data.top), R.g (cut i y) = buildingClass δ (γ.floorBlock hi)) ∧
        (pullΛ R Λ (R.F y) = if γ.CylHolomorphic then ∏ i, pullΛ R Λ (R.F (cut i y)) else 0) ∧ (IsSolutionFor 𝒰 Λ γ ↔ γ.CylHolomorphic ∧ ∀ i, R.g (cut i y) ∈ 𝒰 ∧ 0 < pullΛ R Λ (R.F (cut i y))) := by
  have hs : IsSection R.S.A.P R.F := hF.1.1.1
  obtain ⟨N, Φ, hΦ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (hΦ.linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ))
  obtain ⟨x', hx', hsm, -⟩ := h.exists_level hR hF hα hx
  obtain ⟨𝒥, _, T, xb, Tb, 𝔤, e, S, -, -, -, hS, -, he⟩ := exists_faceGerm_cut hR hs 𝒜 (hsp.self.solution_iff.1 hα).1 hx hsm
  have hfl0 := (hsp.self.solution_iff.1 hα).2
  obtain ⟨O₀, -, hO₀⟩ := exists_cutsOn hx hS (fun u hu => (he u hu).choose_spec.2.2) univ_mem
  have hdx : R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) = α₀.data.top := degIndex_eq_top hx
  -- near `x` the floors lie in `𝒰`
  have h1 : ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∀ b, R.g (𝔤.cut S b y) ∈ 𝒰 := eventually_all.2 fun b => by
    have h2 := ((hS.isScSmoothOn_cut b).continuousOn.continuousAt ((𝔤.isOpen_cutDom S).mem_nhds (𝔤.mem_cutDom S)))
    refine ((continuous_g R).continuousAt.comp h2).eventually (h.isOpen.mem_nhds ?_)
    change R.g (𝔤.cut S b _) ∈ 𝒰
    rw [hO₀.floor _ hO₀.mem rfl α₀ hx b (Nat.lt_succ_iff.1 (e b).2)]
    exact (hfl0 _ _).1
  obtain ⟨O, hOW, hO⟩ := exists_cutsOn (W := {y | (∀ b, R.g (𝔤.cut S b y) ∈ 𝒰) ∧ ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → γ.data.top = α₀.data.top → IsFloorSplit 𝒰 Λ γ}) hx hS (fun u hu => (he u hu).choose_spec.2.2)
    (h1.and (hsp.eventually hx))
  refine ⟨O, fun i => 𝔤.cut S (e.symm i), hO.mem, fun i => (hS.isScSmoothOn_cut _).mono hO.isOpen hO.subset, fun φ h2 h3 hd i => hO.exists_mor φ h2 h3 (hd.trans hdx.symm) _, fun y hy hd γ hγ => ?_⟩
  have hd' := hd.trans hdx.symm
  have ht := hO.top_eq y hy hd' γ hγ
  have hcut : ∀ i (hi : Fin.val (n := α₀.data.top + 1) i ≤ γ.data.top), R.g (𝔤.cut S (e.symm i) y) = buildingClass δ (γ.floorBlock hi) := fun i hi => by
    obtain ⟨b, rfl⟩ := e.surjective i
    rw [e.symm_apply_apply]
    exact hO.floor y hy hd' γ hγ b hi
  have hU : ∀ i (hi : i ≤ γ.data.top), buildingClass δ (γ.floorBlock hi) ∈ 𝒰 := fun i hi => hcut ⟨i, by omega⟩ hi ▸ (hOW hy).1 _
  refine ⟨ht, hcut, ?_, ?_⟩
  · rw [pullΛ_eq_prod_cut hR hs hO hy hd' hγ (((hOW hy).2 γ hγ ht).isFloorProduct hU)]
    exact if_congr Iff.rfl (Fintype.prod_equiv e _ _ fun b => by change _ = pullΛ R Λ (R.F (𝔤.cut S (e.symm (e b)) y)); rw [e.symm_apply_apply]) rfl
  · rw [((hOW hy).2 γ hγ ht).solution_iff]
    refine and_congr_right fun _ => ⟨fun h4 i => ?_, fun h4 i hi => ?_⟩
    · have hi : i.1 ≤ γ.data.top := by have := i.2; omega
      rw [hcut i hi, pullΛ_section hR hs Λ (hcut i hi)]
      exact h4 i hi
    · have h5 := h4 ⟨i, by omega⟩
      rw [hcut ⟨i, by omega⟩ hi, pullΛ_section hR hs Λ (hcut ⟨i, by omega⟩ hi)] at h5
      exact h5

end PerturbationOver

end Consistent

end SFT
