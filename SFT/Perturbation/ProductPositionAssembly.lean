import SFT.Perturbation.ProductPositionVariations
import SFT.Building.IndexGlueNear

/-!
# The variations of a building together with its pieces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 14, §18.3.

* `FaceSetup.dY_germ`: the derivative of the values of `∂̄_J̃` along the germ, in terms of the section of the chart;
* **`FaceSetup.exists_pieceVariations`**: for a system of compatible charts at `x` there is a germ which parametrizes the stratum of `x` with all pieces, and which satisfies all conditions of `PieceVariations` if the building over `x` is holomorphic on its trivial cylinders;
* **`exists_faceSetup`**: such systems exist at every smooth object `x`; the objects `x_b` lie over the pieces of the building over `x`.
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

/-- The derivative of `l ∘ g` for a bounded linear map `l` into a space of finite dimension; `g` is only known on a smaller open set. -/
theorem scDeriv_clm_comp {V F : ScBanach} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {U U' : Set (V 0)} (hU : IsOpen U) (hs : U ⊆ U') (h0 : (0 : V 0) ∈ U) (l : F 0 →L[ℝ] G) {g : V 0 → F 0} (hg : IsScSmooth U' g)
    {f : V 0 → G} (hf : ∀ u ∈ U, f u = l (g u)) (v : V 0) : scDeriv (E := V) (F := ScBanach.const G) U f 0 v = l (scDeriv U' g 0 v) := by
  let T : ScOperator F (ScBanach.const G) := ⟨fun m => l.comp (F.toBase m), fun _ _ => rfl⟩
  have h1U : (0 : V 1) ∈ V.lvlSet U 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have hgU : IsScSmooth U g := hg.of_subset (relOpen_univ' hU).isScDomain hs
  have hT : IsScSmooth (E := V) (F := ScBanach.const G) U (fun u => T 0 (g u)) := IsScSmooth.comp (relOpen_univ' hU).isScDomain (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) hgU (mapsTo_univ _ _)
  have h3 : EqOn (fun u => T 0 (g u)) f U := fun u hu => (hf u hu).symm
  have h2 : scDeriv (E := V) (F := ScBanach.const G) U f 0 = scDeriv (E := V) (F := ScBanach.const G) U (fun u => T 0 (g u)) 0 := Polyfold.scDeriv_congr (E := V) (F := ScBanach.const G) (relOpen_univ' hU).isScDomain hT.isSc1 h3 h1U
  rw [h2]
  refine (scDeriv_op_comp hU h0 T hgU v).trans ?_
  exact congrArg l (DFunLike.congr_fun (scDeriv_shrink hU hs h0 hg.isSc1) v)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}

/-- The form of a vector, in terms of the chart. -/
theorem ChartTriv.exists_form_eq_fibre {x : a.S.A.Obj} (T : ChartTriv a x) {y : a.S.A.Obj} (hy : y ∈ T.V) (w : a.S.A.P ⁻¹' {y}) :
    ∃ h : (show T.i.X.Fm 0 from (T.chart w.1).2) ∈ T.i.X.Fm.levelSub (T.i.D.model.fib (T.pt y)) 0, T.form y w = T.i.D.fibreEquiv₀ (T.pt y) (m := 0) (Nat.zero_le 1) ⟨_, h⟩ := by
  have h1 : (show T.i.X.Fm 0 from (T.chart w.1).2) ∈ T.i.X.Fm.levelSub (T.i.D.model.fib (T.pt y)) 0 := by rw [ScBanach.levelSub_zero]; exact T.chart_snd_mem hy w
  exact ⟨h1, T.form_eq hy w h1⟩

section Values

variable {X : ChartData δ} {h1 : X.IsFull} {h2 : 𝒞 X} {K : X.CRData} {x : a.S.A.Obj} (t : TrivAt a (⟨X, h1, h2, K⟩ : CRChart δ 𝒞) x) {y : a.S.A.Obj} {G : Type}

/-- A map on the forms before gluing which is constant on the forms over `y` which vanish on the trivial cylinders. -/
theorem TrivAt.apply_eq_const {c : G} {l : X.Fm 0 → G} (h : ∀ ξ : X.Fm.levelSub (K.model.fib (t.toTriv.pt y)) 0, (∀ z, (X.glued (t.toTriv.pt y).1 (t.toTriv.pt y).2).data.IsTrivialCyl z → (K.fibreEquiv₀ (t.toTriv.pt y) (m := 0) (Nat.zero_le 1) ξ).1 z = 0) → l ξ.1 = c)
    (hy : y ∈ t.V) (w : a.S.A.P ⁻¹' {y}) (hw : VanishesOnCyl (Forms.up _ (t.toTriv.form y w))) : l (t.toTriv.chart w.1).2 = c := by
  obtain ⟨h5, h6⟩ := t.toTriv.exists_form_eq_fibre hy w
  exact h ⟨_, h5⟩ fun z hz => (congrArg (fun e : (t.toTriv.bld y).mu δ 0 => e.1 z) h6).symm.trans (hw z hz)

/-- A map on the forms before gluing which is a function of the form over `y`. -/
theorem TrivAt.apply_eq {l : X.Fm 0 → G} {l' : (t.toTriv.bld y).mu δ 0 → G} (h : ∀ ξ : X.Fm.levelSub (K.model.fib (t.toTriv.pt y)) 0, l ξ.1 = l' (K.fibreEquiv₀ (t.toTriv.pt y) (m := 0) (Nat.zero_le 1) ξ)) (hy : y ∈ t.V) (w : a.S.A.P ⁻¹' {y}) :
    l (t.toTriv.chart w.1).2 = l' (t.toTriv.form y w) := by
  obtain ⟨h5, h6⟩ := t.toTriv.exists_form_eq_fibre hy w
  exact (h ⟨_, h5⟩).trans (congrArg l' h6.symm)

end Values

namespace FaceSetup

variable {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Finite 𝒥] {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U)

/-- The derivative of the section along the variations. -/
abbrev secDeriv (F : FaceSetup a x 𝒥) (v : F.X.Var 0) : F.X.Fm 0 := scDeriv (E := F.X.Var) (F := F.X.Fm) F.X.varDom (fun u => F.K.s (F.X.var u)) 0 v

/-- **The derivative of the values of `∂̄_J̃` along the germ.** -/
theorem dY_germ (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (z : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x))) (v : F.X.Var 0) :
    (F.germ G Λ).dY a.F z v = Λ z (F.secDeriv v) :=
  scDeriv_clm_comp (V := F.X.Var) (F := F.X.Fm) G.isOpen G.var G.zero_mem (Λ z) (F.K.isScSmooth_var F.smooth_center) (fun u hu => congrArg (Λ z) (F.T.principal_chart ha hF (G.var_mem hu) (G.mem u hu _))) v

include G in
/-- The derivative of the restriction to a piece, on a smaller domain. -/
theorem deriv_gb (b : 𝒥) : scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) U (F.gb b) 0 = scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) ((F.𝔮 b).varbDom F.S (F.S' b)) ((F.𝔮 b).varb F.S (F.S' b)) 0 :=
  scDeriv_shrink G.isOpen (G.varb b) G.zero_mem ((F.𝔮 b).isScSmooth_varb F.S (F.S' b) F.smooth_center).isSc1

include G in
/-- **All tangent vectors at the pieces are attained.** -/
theorem exists_deriv_gb (τ : ∀ b, a.S.A.X.PObj.tangentFiber (F.xb b)) :
    ∃ v : F.X.Var 0, ∀ b, scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) U (F.gb b) 0 v = fiberCoord (F.Tb b).chart.isChart ((F.Tb b).chart_source.symm.subset (F.tb b).mem) (τ b) := by
  have h0 : ∀ b, a.S.A.X.PObj.levelVal 1 (F.xb b) ∈ (F.Tb b).chart.φ.source := fun b => (F.Tb b).chart_source.symm.subset (F.tb b).mem
  obtain ⟨v, hv⟩ := F.𝔓.exists_var_tangent F.𝔮 F.S F.S' F.smooth_center (c' := fun b => levelLift (F.Tb b).chart.φ 1 (a.S.A.X.PObj.levelVal 1 (F.xb b)))
    (fun b => (a.S.A.X.PObj.toBase_levelLift (F.Tb b).chart.isChart (h0 b) (levelVal_mem _)).trans (congrArg Subtype.val (F.ptb_center b))) (fun b => fiberCoord (F.Tb b).chart.isChart (h0 b) (τ b))
    fun b => mem_range_scDeriv_of_model (F.Tb b).chart (F.Xb b).retr (fun p hp => ((F.Tb b).mem_chart_O.1 hp).choose) (h0 b) (τ b)
  exact ⟨v, fun b => (DFunLike.congr_fun (deriv_gb G b) v).trans (hv b)⟩

/-- **The building at the centre is holomorphic on its trivial cylinders.** -/
def CylHol (F : FaceSetup a x 𝒥) : Prop := ∀ z, (F.T.bld (a.S.A.X.PObj.levelVal 1 x)).data.IsTrivialCyl z → (F.T.bld (a.S.A.X.PObj.levelVal 1 x)).crSection δ z = 0

theorem ontoCyl {𝒜 : Ambient J Φ} (F : FaceSetup a x 𝒥) (hO : OntoCylStatement (δ := δ) 𝒜) (h : F.CylHol) : F.S.OntoCyl F.K 𝒜 := by
  have key : ∀ p : F.X.O, p = ⟨F.X.center, F.X.center_mem⟩ → (∀ z, (F.X.glued p.1 p.2).data.IsTrivialCyl z → (F.X.glued p.1 p.2).crSection δ z = 0) → F.S.OntoCyl F.K 𝒜 := by
    rintro _ rfl h1
    exact hO F.I F.finI F.Y F.B F.hB F.N F.L F.R F.D F.β F.hβ F.S F.K F.ρ F.nat F.full (fun m => let ⟨Φ, _⟩ := F.X.exists_isoCenter; Φ.isLevel_near (F.level m)) h1
  exact key _ F.pt_center h

/-- Every piece occurs at the centre. -/
theorem cover [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] (hP : F.HasParts) (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)) (c : (F.T.bld (a.S.A.X.PObj.levelVal 1 x)).floorPieces) :
    ∃ b, RestrictsTo F.T (F.Tb b) (a.S.A.X.PObj.levelVal 1 x) (a.S.A.X.PObj.levelVal 1 (F.xb b)) c fun w w' => (((F.germ G Λ).cb b) w').2 = (F.germ G Λ).n b 0 ((F.germ G Λ).c w).2 := by
  let P : a.S.A.Obj → (𝒥 → a.S.A.Obj) → Prop := fun y y' => ∀ c : (F.T.bld y).floorPieces, ∃ b, RestrictsTo F.T (F.Tb b) y (y' b) c fun w w' => (((F.germ G Λ).cb b) w').2 = (F.germ G Λ).n b 0 ((F.germ G Λ).c w).2
  have h1 : P ((F.germ G Λ).pt 0) (fun b => (F.germ G Λ).ptb b 0) := fun c => by
    obtain ⟨e, -, he⟩ := exists_pieces G Λ hP G.zero_mem
    obtain ⟨b, rfl⟩ := e.surjective c
    exact ⟨b, he b⟩
  exact Eq.mp (congrArg₂ P (F.germ G Λ).pt_zero (funext fun b => (F.germ G Λ).ptb_zero b)) h1 c

/-- The values of the forms along the germ, for a form which vanishes on the trivial cylinders. -/
theorem value_germ {Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)}
    (h1 : ∀ q : F.X.O, (∀ m, q.1.1.1 m = 0) → (∀ y, F.B.IsTrivialCyl y → (F.X.glued q.1 q.2).data.IsTrivialCyl (ChartData.pr (X := F.X) q.1 y)) → ∀ ξ : F.X.Fm.levelSub (F.K.model.fib q) 0,
      (∀ z, (F.X.glued q.1 q.2).data.IsTrivialCyl z → (F.K.fibreEquiv₀ q (m := 0) (Nat.zero_le 1) ξ).1 z = 0) → ∀ z, Λ z ξ.1 = 0) {y : a.S.A.Obj} (hy : y ∈ F.t.V) (hr : ∀ m, (F.T.pt y).1.1.1 m = 0)
    (ha : SameAreas (F.D.𝓕.agrees_parO (F.T.pt y).1) H F.B.u (F.X.glued (F.T.pt y).1 (F.T.pt y).2).data.u) (w : a.S.A.P ⁻¹' {y}) (hw : VanishesOnCyl (Forms.up _ (F.T.form y w))) (z : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x))) :
    Λ z (F.T.chart w.1).2 = 0 := by
  have k1 : ∀ y', F.B.IsTrivialCyl y' → (F.X.glued (F.T.pt y).1 (F.T.pt y).2).data.IsTrivialCyl (ChartData.pr (X := F.X) (F.T.pt y).1 y') := fun y' hy' => ChartData.trivial_pr (X := F.X) (p := (F.T.pt y).1) (F.T.pt y).2 ha hr hy'
  have k2 := h1 (F.T.pt y) hr k1
  let l : F.X.Fm 0 → E2 →L[ℝ] ℝ × (ι → ℝ) := fun ξ => Λ z ξ
  have k3 : l (F.T.chart w.1).2 = 0 := F.t.apply_eq_const (l := l) (fun ξ hξ => k2 ξ hξ z) hy w hw
  exact k3

/-- The values of the forms at the centre. -/
theorem value_zero_germ {Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)} (z : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)))
    (h2 : ∀ ξ : F.X.Fm.levelSub (F.K.model.fib (F.T.pt (a.S.A.X.PObj.levelVal 1 x))) 0, Λ z ξ.1 = hatV E Φ ((F.X.glued (F.T.pt (a.S.A.X.PObj.levelVal 1 x)).1 (F.T.pt (a.S.A.X.PObj.levelVal 1 x)).2).data.u z.1) ∘L (F.K.fibreEquiv₀ (F.T.pt (a.S.A.X.PObj.levelVal 1 x)) (m := 0) (Nat.zero_le 1) ξ).1 z.1)
    (w : a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 x}) : Λ z (F.T.chart w.1).2 = hatV E Φ ((F.T.bld (a.S.A.X.PObj.levelVal 1 x)).data.u z.1) ∘L (F.T.form _ w).1 z.1 := by
  let l : F.X.Fm 0 → E2 →L[ℝ] ℝ × (ι → ℝ) := fun ξ => Λ z ξ
  let l' : (F.t.toTriv.bld (a.S.A.X.PObj.levelVal 1 x)).mu δ 0 → E2 →L[ℝ] ℝ × (ι → ℝ) := fun e => hatV E Φ ((F.T.bld (a.S.A.X.PObj.levelVal 1 x)).data.u z.1) ∘L e.1 z.1
  have k3 : l (F.T.chart w.1).2 = l' (F.T.form _ w) := F.t.apply_eq (l := l) (l' := l') h2 F.t.mem w
  exact k3

/-- The degeneracy index is constant along the germ. -/
theorem degIndex_germ (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)) {u : F.X.Var 0} (hu : u ∈ U) :
    a.S.A.X.PObj.degIndex ((F.germ G Λ).pt u) = a.S.A.X.PObj.degIndex (a.S.A.X.PObj.levelVal 1 x) := ((F.T.degIndex_eq_top_iff (pt_mem G Λ hu)).2 (pt_r G Λ hu)).trans degIndex_x.symm

theorem isValue_germ {𝒜 : Ambient J Φ} {Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)} (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) {d : CylDatum (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) 𝒜}
    (h : ∃ v : F.X.Var 0, (∀ (I' : Type) (_ : Fintype I') (Y' : I' → NodalSurface 0) (C : BuildingData H (NodedSurface.sigma Y')) (hC : C.IsBuilding 3 (δ.δ 0).δ) (ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma F.Y).S) (𝔮 : F.D.Part hC ε) (S' : 𝔮.D'.Dom F.hβ),
      scDeriv (E := F.X.Var) (F := (𝔮.D'.chart S').Sp) (𝔮.varbDom F.S S') (𝔮.varb F.S S') 0 v = 0) ∧ d.IsValue fun z => Λ z (F.secDeriv v)) :
    ∃ v : F.X.Var 0, (∀ b, scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) U (F.gb b) 0 v = 0) ∧ d.IsValue fun z => (F.germ G Λ).dY a.F z v := by
  obtain ⟨v, hv, hd⟩ := h
  have h5 : (fun z => Λ z (F.secDeriv v)) = fun z => (F.germ G Λ).dY a.F z v := funext fun z => (dY_germ G Λ ha hF z v).symm
  have h6 : ∀ b, scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) ((F.𝔮 b).varbDom F.S (F.S' b)) ((F.𝔮 b).varb F.S (F.S' b)) 0 v = 0 := fun b => hv (F.𝔓.I' b) (F.𝔓.fin b) (F.𝔓.Y' b) (F.𝔓.C b) (F.𝔓.hC b) (F.𝔓.e b) (F.𝔮 b) (F.S' b)
  have h7 : ∀ b, scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) U (F.gb b) 0 v = 0 := fun b => by
    rw [deriv_gb G b]
    exact h6 b
  refine ⟨v, h7, ?_⟩
  exact Eq.mp (congrArg (fun f => d.IsValue f) h5) hd

theorem ontoPieces_germ {Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)} (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F)
    (h3 : ∀ v : F.X.Var 0, ∃ e₁ : (F.T.bld (a.S.A.X.PObj.levelVal 1 x)).mu δ 0, ∀ z, Λ z (F.secDeriv v) = hatV E Φ ((F.T.bld (a.S.A.X.PObj.levelVal 1 x)).data.u z.1) ∘L e₁.1 z.1) (τ : ∀ b, a.S.A.X.PObj.tangentFiber (F.xb b)) :
    ∃ v : F.X.Var 0, (∀ b, scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) U (F.gb b) 0 v = fiberCoord (F.Tb b).chart.isChart ((F.Tb b).chart_source.symm.subset (F.tb b).mem) (τ b)) ∧
      ∃ e₁ : (F.T.bld (a.S.A.X.PObj.levelVal 1 x)).mu δ 0, ∀ z, (F.germ G Λ).dY a.F z v = hatV E Φ ((F.T.bld (a.S.A.X.PObj.levelVal 1 x)).data.u z.1) ∘L e₁.1 z.1 := by
  obtain ⟨v, hv⟩ := exists_deriv_gb G τ
  obtain ⟨e₁, he⟩ := h3 v
  exact ⟨v, hv, e₁, fun z => (dY_germ G Λ ha hF z v).trans (he z)⟩

/-- The conditions of `PieceVariations` for the germ, from the properties of the maps `Λ_z`. -/
theorem pieceVariations_germ [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] (hP : F.HasParts) {𝒜 : Ambient J Φ} {Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)} (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F)
    (h1 : ∀ q : F.X.O, (∀ m, q.1.1.1 m = 0) → (∀ y, F.B.IsTrivialCyl y → (F.X.glued q.1 q.2).data.IsTrivialCyl (ChartData.pr (X := F.X) q.1 y)) → ∀ ξ : F.X.Fm.levelSub (F.K.model.fib q) 0,
      (∀ z, (F.X.glued q.1 q.2).data.IsTrivialCyl z → (F.K.fibreEquiv₀ q (m := 0) (Nat.zero_le 1) ξ).1 z = 0) → ∀ z, Λ z ξ.1 = 0)
    (h2 : ∀ (ξ : F.X.Fm.levelSub (F.K.model.fib (F.T.pt (a.S.A.X.PObj.levelVal 1 x))) 0) z, Λ z ξ.1 = hatV E Φ ((F.X.glued (F.T.pt (a.S.A.X.PObj.levelVal 1 x)).1 (F.T.pt (a.S.A.X.PObj.levelVal 1 x)).2).data.u z.1) ∘L (F.K.fibreEquiv₀ (F.T.pt (a.S.A.X.PObj.levelVal 1 x)) (m := 0) (Nat.zero_le 1) ξ).1 z.1)
    (h3 : ∀ v : F.X.Var 0, ∃ e₁ : (F.T.bld (a.S.A.X.PObj.levelVal 1 x)).mu δ 0, ∀ z, Λ z (F.secDeriv v) = hatV E Φ ((F.T.bld (a.S.A.X.PObj.levelVal 1 x)).data.u z.1) ∘L e₁.1 z.1)
    (h4 : ∀ d : CylDatum (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) 𝒜, ∃ v : F.X.Var 0, (∀ (I' : Type) (_ : Fintype I') (Y' : I' → NodalSurface 0) (C : BuildingData H (NodedSurface.sigma Y')) (hC : C.IsBuilding 3 (δ.δ 0).δ) (ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma F.Y).S) (𝔮 : F.D.Part hC ε) (S' : 𝔮.D'.Dom F.hβ),
      scDeriv (E := F.X.Var) (F := (𝔮.D'.chart S').Sp) (𝔮.varbDom F.S S') (𝔮.varb F.S S') 0 v = 0) ∧ d.IsValue fun z => Λ z (F.secDeriv v)) : PieceVariations F.T F.xb F.Tb 𝒜 (F.germ G Λ) where
  mem_V _ hu := pt_mem G Λ hu
  mem_Vb b _ hu := ptb_mem G Λ b hu
  degIndex _ hu := degIndex_germ G Λ hu
  piece b _ hu := (restrictsTo_germ G Λ hP b hu).imp fun _ h => h.2
  cover := cover G hP Λ
  value _ hu w hw z := value_germ h1 (pt_mem G Λ hu) (pt_r G Λ hu) (areas_germ G Λ hu) w hw z
  value_zero w z := value_zero_germ z (fun ξ => h2 ξ z) w
  onto_pieces := ontoPieces_germ G ha hF h3
  onto_cyl d := isValue_germ G ha hF (h4 d)

/-- **The germ of the variations of a building together with its pieces.** For a system of compatible charts at `x` there are maps `Λ` and a domain `U` such that the germ parametrizes the stratum of `x` with all pieces; if the building over `x` is holomorphic on its trivial cylinders, it satisfies all conditions of `PieceVariations`. -/
theorem exists_pieceVariations (𝒜 : Ambient J Φ) (hO : OntoCylStatement (δ := δ) 𝒜) [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] (F : FaceSetup a x 𝒥) (hP : F.HasParts) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) :
    ∃ (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)) (U : Set (F.X.Var 0)) (G : F.GermDom U),
      IsFaceGerm F.T F.xb F.Tb (F.germ G Λ) ∧ (F.CylHol → PieceVariations F.T F.xb F.Tb 𝒜 (F.germ G Λ)) := by
  obtain ⟨Λ, h1, h2, h3, h4⟩ := ChartData.exists_cylMaps 𝒜 F.S F.K F.smooth_center (F.T.pt (a.S.A.X.PObj.levelVal 1 x)) F.pt_center
  obtain ⟨U, G, -⟩ := F.exists_germDom (W := univ) univ_mem
  exact ⟨Λ, U, G, isFaceGerm G Λ hP, fun h0 => pieceVariations_germ G hP ha hF h1 h2 (h3 h0) (h4 (F.ontoCyl hO h0))⟩

end FaceSetup

end SFT
