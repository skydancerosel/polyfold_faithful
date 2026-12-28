import SFT.Orientation.FloorCoordOp
import SFT.Invariance.FaceStart

/-!
# The operators of the two floors on a direction which does not change the parts

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.3.

`F` is a system of compatible charts at `x`, `𝔤` its germ seen from `u₀ = 0`, `S ∈ Lin(∂̄_J̃, x)` and `S_b` are operators which are related along `𝔤`, and `w` is a variation which does not change the parts: `Dg_b(0)w = 0` for all `b`.

* `GermFace.tE_apply`, `GermFace.tF_apply`: the coordinates of the tangent space and of the fibre, in the chart at `x`.
* `GermFloors.op_eq`: a form with the values of the operator on a field and a variation of the domain, on the two floors.
* `FaceSetup.evM_own`: the values of `S(Dg(0)w)` are those of the operator on the field and the variation of the domain of `Dg(0)w`. Over the trivial cylinders this is the derivative of the section; over the parts both sides are `0`.
* **`FaceSetup.own_op`**: on each floor `S(Dg(0)w)` is the value of the operator of the floor at the coordinates of `Dg(0)w`.

Only the trivial cylinders of the building are assumed to be holomorphic.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SFT.Fredholm (Ambient)
open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization ChartTriv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finParts

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : a.S.A.X.PObj.Level 1} {hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F}

section Coord

variable {T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x)} {𝔠 : GermChart T 𝔉 hv hu M d d'} [IsEmpty (FloorNode T.i.X.B)] (𝔣 : GermFace 𝔠 hys hF) (p : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 x))

/-- The coordinates `tE` are the coordinates `tanX` in the chart `T`. -/
theorem GermFace.tE_apply (t : ↥p.T) : 𝔣.tE p t = tanX 𝔣.Fch 𝔣.hV 𝔠.centred hys (p.transferT (T.centrePt T.mem hys) t) := ContinuousLinearEquiv.trans_apply (p.transferT (T.centrePt T.mem hys)) (tanX 𝔣.Fch 𝔣.hV 𝔠.centred hys) t

/-- The coordinates `tF` are a composition. -/
theorem GermFace.tF_eq : 𝔣.tF p = (p.transferK (T.centrePt T.mem hys)).trans (fibX 𝔣.Fch 𝔣.hV 𝔠.centred hys) := by delta GermFace.tF; with_reducible rfl

/-- The coordinates `tF` are the coordinates `fibX` in the chart `T`. -/
theorem GermFace.tF_apply (κ : ↥p.K) : 𝔣.tF p κ = fibX 𝔣.Fch 𝔣.hV 𝔠.centred hys (p.transferK (T.centrePt T.mem hys) κ) :=
  (DFunLike.congr_fun (GermFace.tF_eq 𝔣 p) κ).trans (ContinuousLinearEquiv.trans_apply (p.transferK (T.centrePt T.mem hys)) (fibX 𝔣.Fch 𝔣.hV 𝔠.centred hys) κ)

/-- **A form with the values of the operator on the field and the variation of `e`** is, on the two floors, the pair of the values of the operators of the floors at the coordinates of `e`; here `𝒲` is the variation of the domain of the family of the chart. -/
theorem GermFloors.op_eq [∀ i, Unique {k // T.i.X.isUpper k = i}] {𝔣 : GermFace 𝔠 hys hF} (𝔩 : GermFloors 𝔣) (h𝒲 : 𝔩.𝒲 = T.i.X.𝓕.domainVar) (q : (KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) (η : ((mapBundle 𝔣.𝒜 𝔠.map).sp 2 le_rfl) 0)
    (hη : ∀ y ∉ (endSystem δ T.i.X.hB).pts, ∀ v, evM 𝔣.𝒜 𝔠.map y η v = (mapBundle 𝔣.𝒜 𝔠.map).cr (mapTerm 𝔣.𝒜 T.i.X.B.a T.i.X.B.u) (fldA T.i.X.𝓕.𝔅 T.i.X.L T.i.X.v₀ (𝔣.C.tanB q).1.2.2) y v + varForm 𝔣.𝒜 T.i.X.B.a T.i.X.B.u (T.i.X.𝓕.domainVar.A q.2).val y v) :
    (twoFloorsF 𝔣.𝒜 𝔠.map η).2.1 = (partSplit 𝔠.ends 𝔩.pt 𝔩.div true (𝔩.b true)).op.1 (floorS 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔠.top 𝔩.sq q).2.1 ∧
      (twoFloorsF 𝔣.𝒜 𝔠.map η).2.2 = (partSplit 𝔠.ends 𝔩.pt 𝔩.div false (𝔩.b false)).op.1 (floorS 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔠.top 𝔩.sq q).2.2 :=
  ChartData.twoFloorsF_eq_op 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔠.top 𝔣.C 𝔩.sq 𝔩.par 𝔩.tot q η fun y hy v =>
    (hη y hy v).trans (congrArg (fun 𝒲 : DomainVar T.i.X.Srf.j {x : T.i.X.Srf.S | x.2 ∈ (markedPieces T.i.X.B T.i.X.P x.1).Z} T.i.X.𝓕.DefPar => (mapBundle 𝔣.𝒜 𝔠.map).cr (mapTerm 𝔣.𝒜 T.i.X.B.a T.i.X.B.u) (fldA T.i.X.𝓕.𝔅 T.i.X.L T.i.X.v₀ (𝔣.C.tanB q).1.2.2) y v + varForm 𝔣.𝒜 T.i.X.B.a T.i.X.B.u (𝒲.A q.2).val y v) h𝒲.symm)

end Coord

variable {𝒥 : Type} [Fintype 𝒥] {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U) {ι : Type} [Fintype ι] (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))
  {u₀ : F.X.Var 0} {hu₀ : u₀ ∈ U} {h₀ : u₀ ∈ F.X.Var.smooth} {xb : 𝒥 → a.S.A.X.PObj.Level 1} {hx : a.S.A.X.PObj.levelVal 1 x = (F.germ G Λ).pt u₀} {hxb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb b) = (F.germ G Λ).ptb b u₀}
  {𝔤 : PartGerm a.S.A a.F x xb fun _ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι} (e : 𝔤.toVarGerm = F.germShift G Λ hu₀ h₀ hx hxb) (h0 : u₀ = 0)
  {𝔠 : GermChart F.T 𝔉 hv hu M d d'} (𝔣 : GermFace 𝔠 hys hF)
  [∀ b, IsEmpty (FloorNode (F.𝔓.C b))] [IsEmpty (FloorNode F.T.i.X.B)] [∀ i, Unique {k // F.T.i.X.isUpper k = i}]
  [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))]

namespace FaceSetup

include e h0 in
set_option maxHeartbeats 3200000 in
/-- The direction `Dg(0)w` and a vector of the fibre with the values of `Dg(0)w`, read in the chart of `F`. -/
theorem own_read (hyb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb b) ∈ a.S.A.X.PObj.smoothSet) (w : 𝔤.V 0) (hw : ∀ b, 𝔤.dgb hyb b w = 0) (κ : ↥(𝔤.point hys).K) (hκ : ∀ y, 𝔤.val hys y κ = 𝔤.dY a.F y w) (hb : ∀ b, 𝔤.res hys hyb b κ = 0) :
    ∃ w₁ : F.X.Var 0, ((𝔤.point hys).transferT (F.T.centrePt F.T.mem hys) (𝔤.dg hys w)).1 = scDeriv (F.germ G Λ).U (F.germ G Λ).g 0 w₁ ∧ (∀ b, scDeriv (F.germ G Λ).U ((F.germ G Λ).gb b) 0 w₁ = 0) ∧
      (∀ b, (F.germ G Λ).n b 0 ((𝔤.point hys).transferK (F.T.centrePt F.T.mem hys) κ).1 = 0) ∧
      ∀ z, (F.germ G Λ).nY z 0 ((𝔤.point hys).transferK (F.T.centrePt F.T.mem hys) κ).1 = (F.germ G Λ).dY a.F z w₁ :=
  PartGerm.form_of_shift (F.germ G Λ) (hx := hx) (hxb := hxb) (𝔤 := 𝔤) (hu := hu₀) (h₀ := h₀) e h0 hys (F.germ G Λ).mem hyb w hw κ hκ hb

include e h0 in
set_option maxHeartbeats 1600000 in
/-- **The values of a related operator on a direction which does not change the parts.** Let `κ` be a vector of the fibre at `x` whose restrictions to the parts are `0` and whose values under the `Λ_z` are the derivatives of the values of `∂̄_J̃` in the direction `w`, where `Dg_b(0)w = 0` for all parts `b`. Then the values of `κ` are those of the operator on the field and the variation of the domain of `Dg(0)w`. -/
theorem evM_own (hc : F.CylHol) (hΛ : F.CylInj Λ) (hV : F.VanishCond Λ) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hbump : a.S.A.X.PObj.AdmitsBumpFunctions)
    (hyb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb b) ∈ a.S.A.X.PObj.smoothSet) (w : 𝔤.V 0) (hw : ∀ b, 𝔤.dgb hyb b w = 0) (κ : ↥(𝔤.point hys).K) (hκ : ∀ y, 𝔤.val hys y κ = 𝔤.dY a.F y w) (hb : ∀ b, 𝔤.res hys hyb b κ = 0)
    {y : F.T.i.X.Srf.S} (hy : y ∉ (endSystem δ F.T.i.X.hB).pts) (v : E2) :
    evM 𝔣.𝒜 𝔠.map y (𝔣.tF (𝔤.point hys) κ) v = (mapBundle 𝔣.𝒜 𝔠.map).cr (mapTerm 𝔣.𝒜 F.T.i.X.B.a F.T.i.X.B.u) (fldA F.T.i.X.𝓕.𝔅 F.T.i.X.L F.T.i.X.v₀ (𝔣.C.tanB (𝔣.tE (𝔤.point hys) (𝔤.dg hys w))).1.2.2) y v +
      varForm 𝔣.𝒜 F.T.i.X.B.a F.T.i.X.B.u (F.T.i.X.𝓕.domainVar.A (𝔣.tE (𝔤.point hys) (𝔤.dg hys w)).2).val y v := by
  refine Exists.elim (own_read G Λ e h0 hyb w hw κ hκ hb) fun w₁ g => ?_
  let t : ↥(F.T.centrePt F.T.mem hys).T := (𝔤.point hys).transferT (F.T.centrePt F.T.mem hys) (𝔤.dg hys w)
  let k : ↥(F.T.centrePt F.T.mem hys).K := (𝔤.point hys).transferK (F.T.centrePt F.T.mem hys) κ
  have g1 : (show F.X.Sp 0 from (t.1 : (F.T.centrePt F.T.mem hys).c.φ.model.E 0)) = scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w₁ := g.1
  have hT : scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w₁ ∈ (F.T.centrePt F.T.mem hys).T := Eq.subst (motive := fun z => z ∈ (F.T.centrePt F.T.mem hys).T) g1 t.2
  have g2 : ∀ b, scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) U (F.gb b) 0 w₁ = 0 := g.2.1
  have g3 : ∀ b, F.resb b 0 (show F.X.Fm 0 from (k.1 : (F.T.centrePt F.T.mem hys).c.F 0)) = 0 := g.2.2.1
  have hD := FaceSetup.tanB_tanX (C := 𝔣.C) G 𝔣.Fch 𝔣.hV 𝔠.centred hys g1
  have hM := FaceSetup.evM_centre G Λ 𝔣.Fch 𝔣.hV 𝔠.centred hys hc hΛ hV ha hbump hF.2 hT hD g2 g3 g.2.2.2 hy v
  have e1 : 𝔣.tF (𝔤.point hys) κ = fibX 𝔣.Fch 𝔣.hV 𝔠.centred hys k := GermFace.tF_apply 𝔣 _ κ
  have e2 : 𝔣.tE (𝔤.point hys) (𝔤.dg hys w) = tanX 𝔣.Fch 𝔣.hV 𝔠.centred hys t := GermFace.tE_apply 𝔣 _ _
  have key : ∀ (η η' : ((mapBundle 𝔣.𝒜 𝔠.map).sp 2 le_rfl) 0) (q q' : (KSrc F.T.i.X 𝔣.𝒜 𝔠.map) 0), η' = η → q' = q →
      (evM 𝔣.𝒜 𝔠.map y η v = (mapBundle 𝔣.𝒜 𝔠.map).cr (mapTerm 𝔣.𝒜 F.T.i.X.B.a F.T.i.X.B.u) (fldA F.T.i.X.𝓕.𝔅 F.T.i.X.L F.T.i.X.v₀ (𝔣.C.tanB q).1.2.2) y v + varForm 𝔣.𝒜 F.T.i.X.B.a F.T.i.X.B.u (F.T.i.X.𝓕.domainVar.A q.2).val y v) →
      evM 𝔣.𝒜 𝔠.map y η' v = (mapBundle 𝔣.𝒜 𝔠.map).cr (mapTerm 𝔣.𝒜 F.T.i.X.B.a F.T.i.X.B.u) (fldA F.T.i.X.𝓕.𝔅 F.T.i.X.L F.T.i.X.v₀ (𝔣.C.tanB q').1.2.2) y v + varForm 𝔣.𝒜 F.T.i.X.B.a F.T.i.X.B.u (F.T.i.X.𝓕.domainVar.A q'.2).val y v := by
    rintro _ _ _ _ rfl rfl h; exact h
  exact key _ _ _ _ e1 e2 hM

variable (𝔩 : GermFloors 𝔣) (h𝒲 : 𝔩.𝒲 = F.T.i.X.𝓕.domainVar)

include e h0 h𝒲 in
set_option maxHeartbeats 1600000 in
/-- **A related operator on a direction which does not change the parts is the pair of the operators of the two floors.** Let `S ∈ Lin(∂̄_J̃, x)` and `S_b ∈ Lin(∂̄_J̃, x_b)` be related along `𝔤`, and let `w` be a variation with `Dg_b(0)w = 0` for all parts. Then on each floor the form `S(Dg(0)w)` is the value of the operator of the floor at the coordinates of `Dg(0)w`. -/
theorem own_op (hc : F.CylHol) (hΛ : F.CylInj Λ) (hV : F.VanishCond Λ) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hbump : a.S.A.X.PObj.AdmitsBumpFunctions)
    (hyb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb b) ∈ a.S.A.X.PObj.smoothSet) {honto : 𝔤.Onto} {ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ} {hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hys v = t} {k0 : ∀ v, 𝔤.dg hys v = 0 → ∀ b, 𝔤.dgb hyb b v = 0}
    {S : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K} {Sb : ∀ b, ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K}
    (hrel : (𝔤.blockData hys hyb honto ρ hρ k0).Related S (ContinuousLinearMap.piMap Sb)) (w : 𝔤.V 0) (hw : (𝔤.blockData hys hyb honto ρ hρ k0).Dp w = 0) :
    (twoFloorsF 𝔣.𝒜 𝔠.map (𝔣.tF (𝔤.point hys) (S (𝔤.dg hys w)))).2.1 = (partSplit 𝔠.ends 𝔩.pt 𝔩.div true (𝔩.b true)).op.1 (floorS 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔠.top 𝔩.sq (𝔣.tE (𝔤.point hys) (𝔤.dg hys w))).2.1 ∧
      (twoFloorsF 𝔣.𝒜 𝔠.map (𝔣.tF (𝔤.point hys) (S (𝔤.dg hys w)))).2.2 = (partSplit 𝔠.ends 𝔩.pt 𝔩.div false (𝔩.b false)).op.1 (floorS 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔠.top 𝔩.sq (𝔣.tE (𝔤.point hys) (𝔤.dg hys w))).2.2 := by
  have h1 : ∀ b, 𝔤.dgb hyb b w = 0 := fun b => congrFun hw b
  have h2 : ∀ b, 𝔤.res hys hyb b (S (𝔤.dg hys w)) = 0 := fun b => by
    refine (congrFun (hrel w).1 b).trans ?_
    exact (congrArg (Sb b) (h1 b)).trans (map_zero _)
  have h3 : ∀ y, 𝔤.val hys y (S (𝔤.dg hys w)) = 𝔤.dY a.F y w := fun y => congrFun (hrel w).2 y
  exact 𝔩.op_eq h𝒲 (𝔣.tE (𝔤.point hys) (𝔤.dg hys w)) (𝔣.tF (𝔤.point hys) (S (𝔤.dg hys w))) fun y hy v => evM_own G Λ e h0 𝔣 hc hΛ hV ha hbump hyb w h1 (S (𝔤.dg hys w)) h3 h2 hy v

end FaceSetup

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/

run_cmd
  for n in ["tE_apply", "tF_eq", "tF_apply", "op_eq", "own_read", "evM_own", "own_op"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
