import SFT.Perturbation.ProductPositionFaceGerm

/-!
# Every building has a germ of variations together with its pieces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 14, §18.3.

The floors of the buildings are divided by partitions (`Building.Partition`), which are an instance argument; where no partition is named, the parts are the connected pieces.

* `IsFaceGerm`: the germ parametrizes the whole stratum of `x` near `x`, and for all `u` the parts are exactly the parts of the building over `g(u)`, each once and on a floor which does not depend on `u` (`IsFaceGerm.pieces_floor`, `IsFaceGerm.pieces`);
* `FaceSetup.HasParts`: near the centre the images of the parts of the system are parts of the given partitions. This holds for the connected pieces (`FaceSetup.hasParts_of_isConn`);
* **`FaceSetup.isFaceGerm`**: the germ of a system of compatible charts has this property;
* **`FaceSetup.pieceVariations`**: it satisfies all conditions of `PieceVariations`, if the building at the centre is holomorphic on its trivial cylinders.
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
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {ι : Type} [Fintype ι] {Φ : Q → ι → ℝ}

/-- **The germ parametrizes the whole stratum of `x` near `x`, and for each `u` the parts are exactly the pieces of the building over `g(u)`**, each once, and the floor of the part `b` does not depend on `u`. -/
structure IsFaceGerm [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] {x : a.S.A.X.PObj.Level 1} (T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x)) {B : Type} (xb : B → a.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv a (a.S.A.X.PObj.levelVal 1 (xb b)))
    (𝔤 : VarGerm a.S.A x xb fun _ : CylPt (T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι) : Prop where
  onto_face : ∀ W ∈ 𝓝 (0 : 𝔤.V 0), ∀ᶠ y in 𝓝 (a.S.A.X.PObj.levelVal 1 x), a.S.A.X.PObj.degIndex y = a.S.A.X.PObj.degIndex (a.S.A.X.PObj.levelVal 1 x) → ∃ u ∈ W ∩ 𝔤.U, 𝔤.pt u = y
  pieces_floor : ∃ fl : B → ℕ, ∀ u ∈ 𝔤.U, ∃ e : B ≃ (T.bld (𝔤.pt u)).floorPieces, (∀ b, pieceFloor (e b) = fl b) ∧ ∀ b, RestrictsTo T (Tb b) (𝔤.pt u) (𝔤.ptb b u) (e b) fun w w' => ((𝔤.cb b) w').2 = 𝔤.n b u (𝔤.c w).2

theorem IsFaceGerm.pieces [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] {x : a.S.A.X.PObj.Level 1} {T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x)} {B : Type} {xb : B → a.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv a (a.S.A.X.PObj.levelVal 1 (xb b))}
    {𝔤 : VarGerm a.S.A x xb fun _ : CylPt (T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι} (h : IsFaceGerm T xb Tb 𝔤) : ∀ u ∈ 𝔤.U, ∃ e : B ≃ (T.bld (𝔤.pt u)).floorPieces, ∀ b, RestrictsTo T (Tb b) (𝔤.pt u) (𝔤.ptb b u) (e b) fun w w' => ((𝔤.cb b) w').2 = 𝔤.n b u (𝔤.c w).2 := fun u hu =>
  let ⟨_, h1⟩ := h.pieces_floor
  (h1 u hu).imp fun _ h2 => h2.2

/-- Every form over the building of `y` is the form of a vector over `y`. -/
theorem ChartTriv.exists_form_eq {x : a.S.A.Obj} {T : ChartTriv a x} {y : a.S.A.Obj} (hy : y ∈ T.V) (η : (T.bld y).mu δ 0) : ∃ w, T.form y w = η := by
  have hV' : T.ψ y ∈ T.V' := T.iso.base.mapsTo hy
  obtain ⟨M, hM⟩ := T.iso.fiber_linear_inv _ hV'
  let k := (T.i.D.toForms (T.ψ y)).symm η
  have h1 : a.S.A.P (M k).1 = y := (M k).2.trans (T.iso.base.left_inv y hy)
  have h2 : T.Φ (M k).1 = k.1 := by rw [hM k]; exact T.iso.zero.right_inv _ (show T.i.D.proj k.1 ∈ T.V' by rw [show T.i.D.proj k.1 = T.ψ y from k.2]; exact hV')
  refine ⟨⟨(M k).1, h1⟩, ?_⟩
  rw [T.form_apply hy ⟨(M k).1, h1⟩ (by rw [h2]; exact k.2)]
  exact (congrArg (T.i.D.toForms (T.ψ y)) (Subtype.ext h2)).trans ((T.i.D.toForms (T.ψ y)).apply_symm_apply η)

/-- The second component of the chart is determined by the form. -/
theorem ChartTriv.chart_snd_eq {x : a.S.A.Obj} {T : ChartTriv a x} {y : a.S.A.Obj} (hy : y ∈ T.V) (w : a.S.A.P ⁻¹' {y}) {ξ : T.i.X.Fm 0} (hξ : ξ ∈ T.i.X.Fm.levelSub (T.i.D.model.fib (T.pt y)) 0)
    (h : T.form y w = T.i.D.fibreEquiv₀ (T.pt y) (m := 0) (Nat.zero_le 1) ⟨ξ, hξ⟩) : (show T.i.X.Fm 0 from (T.chart w.1).2) = ξ := by
  have h1 : (show T.i.X.Fm 0 from (T.chart w.1).2) ∈ T.i.X.Fm.levelSub (T.i.D.model.fib (T.pt y)) 0 := by rw [ScBanach.levelSub_zero]; exact T.chart_snd_mem hy w
  exact congrArg Subtype.val ((T.i.D.fibreEquiv₀ (T.pt y) (m := 0) (Nat.zero_le 1)).injective ((T.form_eq hy w h1).symm.trans h))

section Piece

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hC : C.IsBuilding 3 (δ.δ 0).δ}
  {N : ℕ} {L : BaseLoops B N} {R : TargetProj L} {D : PreChart δ B hB L R} {β : ℝ → ℝ} {hβ : IsCutoff β} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC e) {S : D.Dom hβ} {S' : 𝔮.D'.Dom hβ}
  {h1 : (D.chart S).IsFull} {h2 : 𝒞 (D.chart S)} {K : (D.chart S).CRData} {h1' : (𝔮.D'.chart S').IsFull} {h2' : 𝒞 (𝔮.D'.chart S')} {K' : (𝔮.D'.chart S').CRData} {x x' : a.S.A.Obj}
  (t : TrivAt a (⟨D.chart S, h1, h2, K⟩ : CRChart δ 𝒞) x) (t' : TrivAt a (⟨𝔮.D'.chart S', h1', h2', K'⟩ : CRChart δ 𝒞) x')

omit [HasProperEmbedding E Q] in
/-- **The parts are the pieces**, each once, for `r = 0` and constant areas. -/
theorem bijective_pieces {𝒥 : Type} [Finite 𝒥] (𝔓 : PieceSystem hB 𝒥) (𝔮 : ∀ b, D.Part (𝔓.hC b) (𝔓.e b)) (S : D.Dom hβ) {p : (D.chart S).Sp 0} (hp : p ∈ (D.chart S).O) (hr : ∀ m, p.1.1 m = 0)
    (ha : SameAreas (D.𝓕.agrees_parO p) H B.u ((D.chart S).glued p hp).data.u) [((D.chart S).glued p hp).Partition] (e : 𝒥 → ((D.chart S).glued p hp).floorPieces)
    (he : ∀ b, pieceSet (e b) = ChartData.pr (X := D.chart S) p '' (range (𝔓.e b) ∩ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1))) : Bijective e := by
  refine ⟨fun b b' h => ?_, fun c => ?_⟩
  · by_contra h1
    have h2 := (𝔮 b).disjoint_image S hp hr (𝔓.disjoint_range (b := b') (b' := b) h1)
    have h3 : pieceBase (e b') ∈ pieceSet (e b') := pieceBase_mem_pieceSet _
    exact disjoint_left.1 h2 ((he b).subset (h ▸ h3)) ((he b').subset h3)
  · obtain ⟨b, hb⟩ := 𝔓.exists_eq_pieceAt S hp ha hr c
    exact ⟨b, hb _ (he b)⟩

set_option maxHeartbeats 1000000 in
/-- **The restriction to a part, for objects over `p` and its restriction.** -/
theorem restrictsTo_of_piece [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] {y y' : a.S.A.Obj} (hy : y ∈ t.V) (hy' : y' ∈ t'.V) (hr : ∀ m, (t.toTriv.pt y).1.1.1 m = 0) (hg : 𝔮.Good S (t.toTriv.pt y).1) (hqe : (t'.toTriv.pt y').1 = (𝔮.D'.chart S').retr (𝔮.res (t.toTriv.pt y).1))
    (h : 𝔮.IsPieceAt S S' (t.toTriv.pt y).1 (t'.toTriv.pt y').1) {c : (t.toTriv.bld y).floorPieces} (hc : pieceSet c = ChartData.pr (X := D.chart S) (t.toTriv.pt y).1 '' (range e ∩ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar (t.toTriv.pt y).1.1))) :
      RestrictsTo t.toTriv t'.toTriv y y' c fun w w' => (show (𝔮.D'.chart S').Fm 0 from (t'.toTriv.chart w').2) = 𝔮.hR.resF hC hB N 0 (t.toTriv.chart w).2 := by
  obtain ⟨hp, hq, l, hW, f, hf⟩ := 𝔮.exists_restr_fibre K.toFormData K'.toFormData hr hg hqe h
  refine RestrictsTo.of_part hW hc f fun w => ?_
  have h1 : (show (D.chart S).Fm 0 from (t.toTriv.chart w.1).2) ∈ (D.chart S).Fm.levelSub (K.model.fib (t.toTriv.pt y)) 0 := by rw [ScBanach.levelSub_zero]; exact t.toTriv.chart_snd_mem hy w
  obtain ⟨h2, h3⟩ := hf _ h1
  obtain ⟨w', hw'⟩ := ChartTriv.exists_form_eq (T := t'.toTriv) hy' (f.act 0 (partForm hW (t.toTriv.form y w)))
  exact ⟨w', ChartTriv.chart_snd_eq (T := t'.toTriv) hy' w' h2 (hw'.trans ((congrArg (fun η => f.act 0 (partForm hW η)) (t.toTriv.form_eq hy w h1)).trans h3.symm)), hw'⟩

end Piece

namespace FaceSetup

variable {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Finite 𝒥] {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U)

variable (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))

theorem pt_mem {u : F.X.Var 0} (hu : u ∈ U) : (F.germ G Λ).pt u ∈ F.t.V := F.T.chart_symm_mem (G.var_mem hu) (G.mem u hu _)

theorem ptb_mem (b : 𝒥) {u : F.X.Var 0} (hu : u ∈ U) : (F.germ G Λ).ptb b u ∈ (F.tb b).V := (F.Tb b).chart_symm_mem (G.gb_mem hu b) (G.memb u hu b _)

theorem pt_pt {u : F.X.Var 0} (hu : u ∈ U) : (F.T.pt ((F.germ G Λ).pt u)).1 = F.X.var u := congrArg (fun z : F.X.Space => z.down.1) (F.T.pt_chart_symm (G.var_mem hu) (G.mem u hu _))

theorem ptb_ptb (b : 𝒥) {u : F.X.Var 0} (hu : u ∈ U) : ((F.Tb b).pt ((F.germ G Λ).ptb b u)).1 = F.gb b u := congrArg (fun z : (F.Xb b).Space => z.down.1) ((F.Tb b).pt_chart_symm (G.gb_mem hu b) (G.memb u hu b _))

theorem pt_r {u : F.X.Var 0} (hu : u ∈ U) (m : Fin F.B.top) : (F.T.pt ((F.germ G Λ).pt u)).1.1.1 m = 0 := (congrArg (fun p : F.X.Sp 0 => p.1.1 m) (pt_pt G Λ hu)).trans (F.X.var_r u m)

/-- The areas of the parts are constant along the germ. -/
theorem areas_germ {u : F.X.Var 0} (hu : u ∈ U) : SameAreas (F.D.𝓕.agrees_parO (F.T.pt ((F.germ G Λ).pt u)).1) H F.B.u (F.X.glued (F.T.pt ((F.germ G Λ).pt u)).1 (F.T.pt ((F.germ G Λ).pt u)).2).data.u := by
  have h1 := G.area u hu
  rw [← pt_pt G Λ hu] at h1
  exact h1 _

/-- **The parts of the system `F` are parts of the partitions of the buildings near the centre.** At the points with `r = 0` the images `[e_b(y)]` are parts with one floor (`PreChart.Part.isPieceAt_retr`); it is required that they belong to the given partitions. For the connected pieces this holds if the buildings at the
centres of the parts are connected (`hasParts_of_isConn`). -/
def HasParts [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] (F : FaceSetup a x 𝒥) : Prop :=
  ∀ (p : F.X.Sp 0) (hp : p ∈ F.X.O), (∀ m, p.1.1 m = 0) → SameAreas (F.D.𝓕.agrees_parO p) H F.B.u (F.X.glued p hp).data.u → (∀ b, ∃ q, (F.𝔮 b).IsPieceAt F.S (F.S' b) p q) →
    ∀ b, ∃ c : (F.X.glued p hp).floorPieces, pieceSet c = ChartData.pr (X := F.X) p '' (range (F.𝔓.e b) ∩ MultiDisks.dom F.D.𝓕.𝔅.𝒟 (gluePar p.1))

omit [Finite 𝒥] in
theorem hasParts_of_isConn (F : FaceSetup a x 𝒥) (h : ∀ b, (bld (F.𝔓.hC b)).cls.IsConn) : F.HasParts := fun _ hp _ _ h1 b => (h1 b).choose_spec.exists_connPiece (F.𝔮 b) F.S (F.S' b) (h b) hp

/-- The point of the chart at the part `b` belongs to the part `b` of the building, along the germ. -/
theorem isPieceAt_germ (b : 𝒥) {u : F.X.Var 0} (hu : u ∈ U) : (F.𝔮 b).IsPieceAt F.S (F.S' b) (F.T.pt ((F.germ G Λ).pt u)).1 ((F.Tb b).pt ((F.germ G Λ).ptb b u)).1 := by
  rw [pt_pt G Λ hu, ptb_ptb G Λ b hu]
  exact (F.𝔮 b).isPieceAt_retr F.S (F.S' b) (G.var_mem hu) (F.X.var_r u) (G.good u hu b) (G.varb b hu).2

omit [Finite 𝒥] in
/-- The floor of the part `b` of a building near the centre with `r = 0`. -/
theorem pieceFloor_eq (F : FaceSetup a x 𝒥) {p : F.X.Sp 0} (hp : p ∈ F.X.O) (hr : ∀ m, p.1.1 m = 0) [(F.X.glued p hp).Partition] {b : 𝒥} {c : (F.X.glued p hp).floorPieces}
    (hc : pieceSet c = ChartData.pr (X := F.X) p '' (range (F.𝔓.e b) ∩ MultiDisks.dom F.D.𝓕.𝔅.𝒟 (gluePar p.1))) : pieceFloor c = F.𝔓.i b := by
  obtain ⟨_, ⟨⟨y, rfl⟩, hy⟩, hyc⟩ := hc.subset (pieceBase_mem_pieceSet c)
  have h1 : (F.X.glued p hp).data.floor (ChartData.pr (X := F.X) p (F.𝔓.e b y)) = floorIndex p.1.1 (F.B.floor (F.𝔓.e b y)) := glueBuilding_floor _ (ChartData.mem_glueDom hp) hy
  have h2 : p.1.1 = 0 := funext hr
  rw [hyc, h2] at h1
  exact h1.trans ((floorIndex_const_zero (F.hB.floor_le _)).trans (F.𝔓.floor b y))

variable [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] (hP : F.HasParts)
include hP

set_option maxHeartbeats 1000000 in
/-- **The restriction to the parts along the germ.** -/
theorem restrictsTo_germ (b : 𝒥) {u : F.X.Var 0} (hu : u ∈ U) :
    ∃ c : (F.T.bld ((F.germ G Λ).pt u)).floorPieces, pieceSet c = ChartData.pr (X := F.X) (F.T.pt ((F.germ G Λ).pt u)).1 '' (range (F.𝔓.e b) ∩ MultiDisks.dom F.D.𝓕.𝔅.𝒟 (gluePar (F.T.pt ((F.germ G Λ).pt u)).1.1)) ∧
      RestrictsTo F.T (F.Tb b) ((F.germ G Λ).pt u) ((F.germ G Λ).ptb b u) c fun w w' => (((F.germ G Λ).cb b) w').2 = (F.germ G Λ).n b u ((F.germ G Λ).c w).2 := by
  have h1 := pt_pt G Λ hu
  have h2 := ptb_ptb G Λ b hu
  obtain ⟨c, hc⟩ := hP _ (F.T.pt ((F.germ G Λ).pt u)).2 (pt_r G Λ hu) (areas_germ G Λ hu) (fun b => ⟨_, isPieceAt_germ G Λ b hu⟩) b
  exact ⟨c, hc, restrictsTo_of_piece (F.𝔮 b) F.t (F.tb b) (pt_mem G Λ hu) (ptb_mem G Λ b hu) (pt_r G Λ hu) (by rw [h1]; exact G.good u hu b) (by rw [h1, h2]; rfl) (isPieceAt_germ G Λ b hu) hc⟩

/-- **The parts are the pieces of the buildings near the centre**, each once. -/
theorem exists_pieces {u : F.X.Var 0} (hu : u ∈ U) :
    ∃ e : 𝒥 ≃ (F.T.bld ((F.germ G Λ).pt u)).floorPieces, (∀ b, pieceFloor (e b) = F.𝔓.i b) ∧ ∀ b, RestrictsTo F.T (F.Tb b) ((F.germ G Λ).pt u) ((F.germ G Λ).ptb b u) (e b) fun w w' => (((F.germ G Λ).cb b) w').2 = (F.germ G Λ).n b u ((F.germ G Λ).c w).2 := by
  choose e he hR using fun b => restrictsTo_germ G Λ hP b hu
  have ha := areas_germ G Λ hu
  exact ⟨Equiv.ofBijective e (bijective_pieces F.𝔓 F.𝔮 F.S _ (pt_r G Λ hu) ha e he), fun b => F.pieceFloor_eq _ (pt_r G Λ hu) (he b), hR⟩

omit hP in
/-- The degeneracy index of `x` is the number of the interfaces. -/
theorem degIndex_x : a.S.A.X.PObj.degIndex (a.S.A.X.PObj.levelVal 1 x) = F.B.top :=
  (F.T.degIndex_eq_top_iff F.t.mem).2 fun m => (congrArg (fun p : F.X.O => p.1.1.1 m) F.pt_center).trans (center_r (X := F.X) m)

omit hP in
/-- **The germ parametrizes the stratum of `x`.** -/
theorem onto_face {W : Set (F.X.Var 0)} (hW : W ∈ 𝓝 0) : ∀ᶠ y in 𝓝 (a.S.A.X.PObj.levelVal 1 x), a.S.A.X.PObj.degIndex y = a.S.A.X.PObj.degIndex (a.S.A.X.PObj.levelVal 1 x) → ∃ u ∈ W ∩ U, (F.germ G Λ).pt u = y := by
  let κ : F.X.Sp 0 → F.X.Var 0 := fun p => ((p.1.2.1 - F.X.center.1.2.1, p.1.2.2 - F.X.center.1.2.2), p.2 - F.X.center.2)
  have hκ : Continuous κ := (((continuous_fst.comp (continuous_snd.comp continuous_fst)).sub continuous_const).prodMk ((continuous_snd.comp (continuous_snd.comp continuous_fst)).sub continuous_const)).prodMk (continuous_snd.sub continuous_const)
  have hκ0 : κ F.X.center = 0 := Prod.ext (Prod.ext (sub_self _) (sub_self _)) (sub_self _)
  have h1 : ContinuousAt (fun y => (F.T.pt y).1) (a.S.A.X.PObj.levelVal 1 x) :=
    (continuous_subtype_val.comp continuous_uliftDown).continuousAt.comp (F.t.iso.base.isScSmoothOn.continuousOn.continuousAt (F.t.iso.base.isOpen_source.mem_nhds F.t.mem))
  have h2 : Tendsto (fun y => κ (F.T.pt y).1) (𝓝 (a.S.A.X.PObj.levelVal 1 x)) (𝓝 0) := by
    have h3 := (hκ.tendsto _).comp h1.tendsto
    rwa [show κ (F.T.pt (a.S.A.X.PObj.levelVal 1 x)).1 = 0 from (congrArg κ (congrArg Subtype.val F.pt_center)).trans hκ0] at h3
  filter_upwards [h2.eventually hW, h2.eventually (G.isOpen.mem_nhds G.zero_mem), F.t.iso.base.isOpen_source.mem_nhds F.t.mem] with y a1 a2 a3 hd
  have hr := (F.T.degIndex_eq_top_iff a3).1 (hd.trans degIndex_x)
  refine ⟨κ (F.T.pt y).1, ⟨a1, a2⟩, ?_⟩
  have h4 : F.X.center + F.X.ins 0 (κ (F.T.pt y).1) = (F.T.pt y).1 := by
    refine Prod.ext (Prod.ext (funext fun m => ?_) (Prod.ext ?_ ?_)) ?_
    · exact (add_zero _).trans ((center_r (X := F.X) m).trans (hr m).symm)
    · exact add_sub_cancel _ _
    · exact add_sub_cancel _ _
    · exact add_sub_cancel _ _
  have h5 : F.X.var (κ (F.T.pt y).1) = (F.T.pt y).1 := (congrArg F.X.retr h4).trans (F.X.retr.apply_eq_self_of_mem_retract (F.T.pt y).2)
  refine (congrArg F.T.chart.φ.symm h5).trans ?_
  exact F.T.chart.φ.symm_apply_apply (F.T.chart_source.symm.subset a3)

/-- **The germ of compatible charts parametrizes the face, with all pieces.** -/
theorem isFaceGerm : IsFaceGerm F.T F.xb F.Tb (F.germ G Λ) := ⟨fun _ hW => onto_face G Λ hW, fun b => F.𝔓.i b, fun _ hu => exists_pieces G Λ hP hu⟩

end FaceSetup

end SFT
