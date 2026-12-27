import SFT.Perturbation.ProductPositionFaceLemmas

/-!
# The germ of the variations of a building together with its pieces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 14, §18.3.

* `FaceSetup a x 𝒥`: compatible charts at a building and at its pieces `b ∈ 𝒥`, trivializations of the bundle `A` by these charts, centred at the object `x` over the building and at objects `x_b` over the pieces;
* `FaceSetup.GermDom`: the domains `U` of the germ; **`FaceSetup.exists_germDom`**: there are arbitrarily small ones;
* **`FaceSetup.germ`**: the germ of the variations: `g(u)` is the point `r(p₀ + u)` with the parameters `r = 0` at the interfaces, `g_b(u)` is its restriction to the piece `b`, `n_b(u)` is the restriction of the forms, and the `n_z(u)` are the values of the forms at the points of the trivial cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem.EndBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}

/-- **Compatible charts and trivializations** at an object `x` over a building `B` and at objects `x_b` over the pieces of `B`. -/
structure FaceSetup (a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)) (x : a.S.A.X.PObj.Level 1) (𝒥 : Type) where
  I : Type
  finI : Fintype I
  Y : I → NodalSurface 0
  B : BuildingData H (NodedSurface.sigma Y)
  hB : B.IsBuilding 3 (δ.δ 0).δ
  level : ∀ m, (bld hB).IsLevel δ m
  𝔓 : PieceSystem hB 𝒥
  conn : ∀ b, (bld (𝔓.hC b)).cls.IsConn
  N : ℕ
  L : BaseLoops B N
  R : TargetProj L
  D : PreChart δ B hB L R
  ρ : ℝ
  nat : D.𝓕.IsNat ρ
  𝔮 : ∀ b, D.Part (𝔓.hC b) (𝔓.e b)
  β : ℝ → ℝ
  hβ : IsCutoff β
  S : D.Dom hβ
  area : (D.chart S).AreaNear
  full : (D.chart S).IsFull
  cond : 𝒞 (D.chart S)
  K : (D.chart S).CRData
  S' : ∀ b, (𝔮 b).D'.Dom hβ
  full' : ∀ b, ((𝔮 b).D'.chart (S' b)).IsFull
  cond' : ∀ b, 𝒞 ((𝔮 b).D'.chart (S' b))
  K' : ∀ b, ((𝔮 b).D'.chart (S' b)).CRData
  t : TrivAt a (⟨D.chart S, full, cond, K⟩ : CRChart δ 𝒞) (a.S.A.X.PObj.levelVal 1 x)
  xb : 𝒥 → a.S.A.X.PObj.Level 1
  tb : ∀ b, TrivAt a (⟨(𝔮 b).D'.chart (S' b), full' b, cond' b, K' b⟩ : CRChart δ 𝒞) (a.S.A.X.PObj.levelVal 1 (xb b))

attribute [instance] FaceSetup.finI

namespace FaceSetup

variable {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} (F : FaceSetup a x 𝒥)

/-- The chart at the building. -/
abbrev X : ChartData δ := F.D.chart F.S

/-- The charts at the pieces. -/
abbrev Xb (b : 𝒥) : ChartData δ := (F.𝔮 b).D'.chart (F.S' b)

/-- The trivialization at `x`. -/
abbrev T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x) := F.t.toTriv

/-- The trivializations at the `x_b`. -/
abbrev Tb (b : 𝒥) : ChartTriv a (a.S.A.X.PObj.levelVal 1 (F.xb b)) := (F.tb b).toTriv

theorem pt_center : F.T.pt (a.S.A.X.PObj.levelVal 1 x) = (⟨F.X.center, F.X.center_mem⟩ : F.X.O) := congrArg ULift.down F.t.center

theorem ptb_center (b : 𝒥) : (F.Tb b).pt (a.S.A.X.PObj.levelVal 1 (F.xb b)) = (⟨(F.Xb b).center, (F.Xb b).center_mem⟩ : (F.Xb b).O) := congrArg ULift.down (F.tb b).center

theorem smooth_center : F.D.v₀ ∈ (ZSp δ F.hB F.N).smooth := ChartData.center_smooth_of_isLevel (X := F.X) F.level

/-- The restriction of the variations to the piece `b`. -/
abbrev gb (b : 𝒥) (u : F.X.Var 0) : (F.Xb b).Sp 0 := (F.𝔮 b).varb F.S (F.S' b) u

/-- **The domains of the germ.** -/
structure GermDom (U : Set (F.X.Var 0)) : Prop where
  isOpen : IsOpen U
  zero_mem : (0 : F.X.Var 0) ∈ U
  var : U ⊆ F.X.varDom
  varb : ∀ b, U ⊆ (F.𝔮 b).varbDom F.S (F.S' b)
  mem : ∀ u ∈ U, ∀ hp : F.X.var u ∈ F.X.O, (ULift.up ⟨F.X.var u, hp⟩ : F.X.Space) ∈ F.t.V'
  memb : ∀ u ∈ U, ∀ b, ∀ hp : F.gb b u ∈ (F.Xb b).O, (ULift.up ⟨F.gb b u, hp⟩ : (F.Xb b).Space) ∈ (F.tb b).V'
  good : ∀ u ∈ U, ∀ b, (F.𝔮 b).Good F.S (F.X.var u)
  area : ∀ u ∈ U, ∀ hp : F.X.var u ∈ F.X.O, SameAreas (F.D.𝓕.agrees_parO (F.X.var u)) H F.B.u (F.X.glued (F.X.var u) hp).data.u

theorem tendsto_var : Tendsto F.X.var (𝓝 0) (𝓝 F.X.center) := by
  have h1 : ContinuousAt F.X.var 0 := (F.X.isScSmooth_var F.smooth_center).isSc1.isSc0.continuousOn_base.continuousAt (F.X.isOpen_varDom.mem_nhds F.X.zero_mem_varDom)
  have h2 := h1.tendsto
  rwa [F.X.var_zero] at h2

theorem tendsto_gb (b : 𝒥) : Tendsto (F.gb b) (𝓝 0) (𝓝 (F.Xb b).center) := by
  have h1 : ContinuousAt (F.gb b) 0 := ((F.𝔮 b).isScSmooth_varb F.S (F.S' b) F.smooth_center).isSc1.isSc0.continuousOn_base.continuousAt (((F.𝔮 b).isOpen_varbDom F.S (F.S' b) F.smooth_center).mem_nhds ((F.𝔮 b).zero_mem_varbDom F.S (F.S' b)))
  have h2 := h1.tendsto
  rwa [show F.gb b 0 = (F.Xb b).center from (F.𝔮 b).varb_zero F.S (F.S' b)] at h2

/-- **There are arbitrarily small domains.** -/
theorem exists_germDom [Finite 𝒥] {W : Set (F.X.Var 0)} (hW : W ∈ 𝓝 0) : ∃ U, F.GermDom U ∧ U ⊆ W := by
  have h1 : ∀ᶠ p in 𝓝 F.X.center, ∀ hp : p ∈ F.X.O, (ULift.up ⟨p, hp⟩ : F.X.Space) ∈ F.t.V' :=
    (eventually_space (x := F.X.centerPt)).1 (F.t.iso.base.isOpen_target.mem_nhds ((congrArg (· ∈ F.t.V') F.t.center).mp (F.t.iso.base.mapsTo F.t.mem)))
  have h2 : ∀ b, ∀ᶠ p in 𝓝 (F.Xb b).center, ∀ hp : p ∈ (F.Xb b).O, (ULift.up ⟨p, hp⟩ : (F.Xb b).Space) ∈ (F.tb b).V' := fun b =>
    (eventually_space (x := (F.Xb b).centerPt)).1 ((F.tb b).iso.base.isOpen_target.mem_nhds ((congrArg (· ∈ (F.tb b).V') (F.tb b).center).mp ((F.tb b).iso.base.mapsTo (F.tb b).mem)))
  have h3 : ∀ᶠ u in 𝓝 (0 : F.X.Var 0), (u ∈ W ∧ u ∈ F.X.varDom) ∧ (∀ b, u ∈ (F.𝔮 b).varbDom F.S (F.S' b)) ∧ (∀ hp : F.X.var u ∈ F.X.O, (ULift.up ⟨F.X.var u, hp⟩ : F.X.Space) ∈ F.t.V') ∧
      (∀ b, ∀ hp : F.gb b u ∈ (F.Xb b).O, (ULift.up ⟨F.gb b u, hp⟩ : (F.Xb b).Space) ∈ (F.tb b).V') ∧ (∀ b, (F.𝔮 b).Good F.S (F.X.var u)) ∧
        ∀ hp : F.X.var u ∈ F.X.O, SameAreas (F.D.𝓕.agrees_parO (F.X.var u)) H F.B.u (F.X.glued (F.X.var u) hp).data.u :=
    (Filter.Eventually.and hW (F.X.isOpen_varDom.mem_nhds F.X.zero_mem_varDom)).and ((eventually_all.2 fun b => ((F.𝔮 b).isOpen_varbDom F.S (F.S' b) F.smooth_center).mem_nhds ((F.𝔮 b).zero_mem_varbDom F.S (F.S' b))).and
      ((F.tendsto_var.eventually h1).and ((eventually_all.2 fun b => (F.tendsto_gb b).eventually (h2 b)).and ((eventually_all.2 fun b => F.tendsto_var.eventually ((F.𝔮 b).eventually_good F.S)).and (F.tendsto_var.eventually F.area)))))
  obtain ⟨U, a1, a2, a3⟩ := _root_.eventually_nhds_iff.1 h3
  exact ⟨U, ⟨a2, a3, fun u hu => (a1 u hu).1.2, fun b u hu => (a1 u hu).2.1 b, fun u hu => (a1 u hu).2.2.1, fun u hu => (a1 u hu).2.2.2.1, fun u hu => (a1 u hu).2.2.2.2.1, fun u hu => (a1 u hu).2.2.2.2.2⟩, fun u hu => (a1 u hu).1.1⟩

variable {F}

namespace GermDom

variable {U : Set (F.X.Var 0)} (G : F.GermDom U)
include G

theorem var_mem {u : F.X.Var 0} (hu : u ∈ U) : F.X.var u ∈ F.X.O := F.X.var_mem (G.var hu)

theorem gb_mem {u : F.X.Var 0} (hu : u ∈ U) (b : 𝒥) : F.gb b u ∈ (F.Xb b).O := (F.Xb b).retr.apply_mem_retract (G.varb b hu).2

theorem smooth_g : IsScSmooth (E := F.X.Var) (F := F.X.Sp) U F.X.var := (F.X.isScSmooth_var F.smooth_center).of_subset (relOpen_univ' G.isOpen).isScDomain G.var

theorem smooth_gb (b : 𝒥) : IsScSmooth (E := F.X.Var) (F := (F.Xb b).Sp) U (F.gb b) := ((F.𝔮 b).isScSmooth_varb F.S (F.S' b) F.smooth_center).of_subset (relOpen_univ' G.isOpen).isScDomain (G.varb b)

/-- The parameters `r` of the tangent vectors along the variations are `0`. -/
theorem deriv_r (v : F.X.Var 0) (m : Fin F.B.top) : (show F.X.Sp 0 from scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 v).1.1 m = 0 := by
  let T : ScOperator F.X.Sp (ScBanach.const (Fin F.B.top → ℝ)) := (ScBanach.prodFstOp (ScBanach.const (Fin F.B.top → ℝ)) ((ScBanach.const (FloorNode F.B → ℂ)).prod (ZSp δ F.hB F.N))).comp (ScBanach.prodFstOp (GSp δ F.hB F.N) (ScBanach.const F.D.𝓕.DefPar))
  have h1 := scDeriv_op_comp G.isOpen G.zero_mem T G.smooth_g v
  have h2 : (fun u => T 0 (F.X.var u)) = fun _ => (0 : (ScBanach.const (Fin F.B.top → ℝ)) 0) := funext fun u => funext fun m => F.X.var_r u m
  rw [h2] at h1
  have h3 : scDeriv (E := F.X.Var) (F := ScBanach.const (Fin F.B.top → ℝ)) U (fun _ => (0 : (ScBanach.const (Fin F.B.top → ℝ)) 0)) 0 v = 0 := by
    have h4 : IsScSmooth (E := F.X.Var) (F := ScBanach.const (Fin F.B.top → ℝ)) univ (fun _ => (0 : (ScBanach.const (Fin F.B.top → ℝ)) 0)) := isScSmooth_const_of_mem_smooth (isScDomain_univ _) (Submodule.zero_mem _)
    rw [scDeriv_shrink (U := univ) G.isOpen (subset_univ _) G.zero_mem h4.isSc1]
    exact scDeriv_const_apply (Submodule.zero_mem _) _ _
  exact congrFun (h1.symm.trans h3) m

/-- The tangent vectors along the variations are reduced. -/
theorem reduced (v : F.X.Var 0) (k : ℕ) (W : ScBanach) (T' : ScIso F.X.Sp ((ScBanach.const (Fin k → ℝ)).prod W)) (hT' : {p : F.X.Sp 0 | ∀ m, 0 ≤ p.1.1 m} = T' 0 ⁻¹' quadrant k W 0) (z : F.X.Sp 0) :
    scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 v ∈ minimalSubspaceWith T' z :=
  mem_minimalSubspaceWith_of_neg_mem T' hT' (fun m => (G.deriv_r v m).ge) (fun m => ((congrArg Neg.neg (G.deriv_r v m)).trans neg_zero).ge) z

end GermDom

/-- The restriction of forms to the piece `b`. -/
abbrev resb (F : FaceSetup a x 𝒥) (b : 𝒥) : ScOperator F.X.Fm (F.Xb b).Fm := (F.𝔮 b).hR.resF (F.𝔓.hC b) F.hB F.N

theorem smooth_resb (F : FaceSetup a x 𝒥) {U : Set (F.X.Var 0)} (hU : IsOpen U) (b : 𝒥) : IsScSmooth (E := F.X.Var.prod F.X.Fm) (F := (F.Xb b).Fm) (U ×ˢ (univ : Set (F.X.Fm 0))) fun p => F.resb b 0 p.2 :=
  IsScSmooth.comp ((relOpen_univ' hU).prod_univ F.X.Fm).isScDomain (isScDomain_univ _) ((F.resb b).isScSmooth (isScDomain_univ _)) ((ScBanach.prodSndOp F.X.Var F.X.Fm).isScSmooth ((relOpen_univ' hU).prod_univ F.X.Fm).isScDomain) (mapsTo_univ _ _)

theorem smooth_val (F : FaceSetup a x 𝒥) {U : Set (F.X.Var 0)} (hU : IsOpen U) {ι : Type} [Fintype ι] (l : F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)) :
    IsScSmooth (E := F.X.Var.prod F.X.Fm) (F := valSp ι) (U ×ˢ (univ : Set (F.X.Fm 0))) fun p => l p.2 :=
  isScSmooth_const_clm (V := F.X.Var) (F := F.X.Fm) (G := E2 →L[ℝ] ℝ × (ι → ℝ)) l hU

/-- **The germ of the variations of the building together with its pieces**, for given maps `Λ_z` for the points of the trivial cylinders. -/
def germ (F : FaceSetup a x 𝒥) {U : Set (F.X.Var 0)} (G : F.GermDom U) {ι : Type} [Fintype ι] (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)) :
    VarGerm a.S.A x F.xb fun _ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι where
  V := F.X.Var
  U := U
  isOpen := G.isOpen
  zero_mem := G.zero_mem
  c := F.T.chart
  isChart := F.T.isChart_chart
  mem := F.T.chart_source.symm.subset F.t.mem
  cb b := (F.Tb b).chart
  isChartb b := (F.Tb b).isChart_chart
  memb b := (F.Tb b).chart_source.symm.subset (F.tb b).mem
  g := F.X.var
  smooth_g := G.smooth_g
  maps_g u hu := F.T.mem_chart_O.2 ⟨G.var_mem hu, G.mem u hu _⟩
  g_zero := F.X.var_zero.trans (congrArg Subtype.val F.pt_center).symm
  reduced v k W T' hT' := G.reduced v k W T' hT' _
  gb := F.gb
  smooth_gb := G.smooth_gb
  maps_gb b u hu := (F.Tb b).mem_chart_O.2 ⟨G.gb_mem hu b, G.memb u hu b _⟩
  gb_zero b := ((F.𝔮 b).varb_zero F.S (F.S' b)).trans (congrArg Subtype.val (F.ptb_center b)).symm
  n b _ := (F.resb b 0).toLinearMap
  smooth_n b := F.smooth_resb G.isOpen b
  nY z _ := (Λ z).toLinearMap
  smooth_nY z := F.smooth_val G.isOpen (Λ z)

end FaceSetup

end SFT
