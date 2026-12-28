import SFT.Orientation.BreakInputsFloors
import SFT.Orientation.GermPoint
import SFT.Orientation.GermConsts
import SFT.Orientation.GermBlockInputs
import SFT.Orientation.GermConstsInputs
import SFT.Orientation.GermGeometry
import SFT.Orientation.GermCurveFactor
import SFT.Orientation.PointOrientation
import SFT.Orientation.KernelTerm

/-!
# The inputs of the sign rule from the two floors, for the common choice at a floor germ

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

* **`GermConsts.exists_inputs`**: `Building.IsJoinDeco.exists_inputs` for the operators `(𝔨.s i).op` and the orientations `FloorConsts.floorOr 𝔨 i` of the data `𝔨 : GermConsts 𝔩 𝔫 hl hl'`. The isomorphism of the joined building, its decoration, the orbit data and the order of the ends are those of the chart `𝔠`.

The orientation of a floor is written with a decision of the equality of its ends. The two theorems which are joined here use different ones; they are equal because there is only one (`Subsingleton.elim`), and not by definition.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory

open Lean Meta Elab Tactic in
/-- `kernel_subst h := t with e`: `t` is a proof of `∀ x, l x = r x`, and `e` of `∀ x, u x = w x`; `h` is the statement `∀ x, l' x = r x`, with `w x` in place of `u x` in `l x`. The types are compared by the kernel only. -/
elab "kernel_subst " h:ident " := " t:term:max " with " e:term : tactic => withMainContext do
  let t ← instantiateMVars (← elabTerm t none)
  let e ← instantiateMVars (← elabTerm e none)
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let T ← instantiateMVars (← inferType t)
  let r ← forallBoundedTelescope T (some 1) fun xs P => do
    let some (α, u, w) := (← instantiateForall (← instantiateMVars (← inferType e)) xs).headBeta.eq? | throwError "no equation"
    let u := u.headBeta
    let m ← withLocalDeclD `z α fun z => do
      let some (β, l, r) := P.headBeta.eq? | throwError "no equation"
      let P' ← mkEq (l.replace fun s => if s == u then some z else none) r
      if P' == mkApp3 (mkConst ``Eq [← getLevel β]) β l r then throwError "the term does not occur"
      mkLambdaFVars #[z] P'
    let pf := mkApp4 (mkConst ``Eq.mp [.zero]) (m.beta #[u]) (m.beta #[w]) (← mkCongrArg m (mkAppN e xs).headBeta) (mkAppN t xs)
    return (← mkLambdaFVars xs pf, ← mkForallFVars xs (m.beta #[w]))
  let g ← getMainGoal
  let (_, g') ← (← g.assert h.getId r.2 r.1).intro1P
  replaceMainGoal [g']

noncomputable section

namespace SFT

open SFT.Fredholm (Ambient SumV sumCS)
open SmallDiskStructure BuildingFamily
open Perturbation BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization ChartTriv

attribute [local instance 2000] completeSpace_kerLoops
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finParts Perturbation.marksFintype

open SFT.Weyl CylEnd EndSystem.EndBundle EndSystem.Partition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q]
  {R : CRRep δ} {hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {hX : R.S.A.X.PObj.IsTame} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hft : R.S.A.B.IsScFredholmSectionTame R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough}
  {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {hn : 2 ≤ n} {hb : 𝔉.IsBased bp} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : R.S.A.Obj} {T : ChartTriv R x} {𝔠 : GermChart T 𝔉 hv hu M d d'} {hx : x ∈ R.S.A.X.PObj.smoothSet} {𝔣 : GermFace 𝔠 hx hF} {𝔩 : GermFloors 𝔣} {𝔫 : GermNeck 𝔠 𝔣.𝒜}
  [DecidableEq (Pr T.i.X.B)] [IsEmpty (FloorNode T.i.X.B)] [∀ i, Unique {k // T.i.X.isUpper k = i}] {l : ∀ i, List (T.i.X.floorPart.sys i).Γ} {hl : ∀ i, (l i).Nodup} {hl' : ∀ i y, y ∈ l i}

set_option maxHeartbeats 12800000 in
/-- **The curves and the trivial cylinders of the two floors, for the common choices.** `φ` is a map of the letters for the isomorphism `𝔠.Φ`, and `l i` are the words of the ends of the floors. There are coordinates of the operators `(𝔨.s i).op` of both floors with the two equations for the orientations `FloorConsts.floorOr 𝔨 i`, their relations with the curves of the floors, and `(-1)^(m + (k_u + k_v)) = faceSign` for every `m` with the property which the reading at the necks gives for `𝔠.Φ` and `φ`. -/
theorem GermConsts.exists_inputs (𝔨 : GermConsts 𝔩 𝔫 hl hl') {φ : CylLetter (v.dom.S ⊕ u.dom.S) → (bld T.i.X.hB).dom.S} (hφ : Building.IsLetters 𝔠.Φ d d' φ) (nv : ∀ y, ¬ v.data.IsTrivialCyl y) (nu : ∀ y, ¬ u.data.IsTrivialCyl y)
    [∀ i j, Fintype ((T.i.X.partLev i).cylPart.sys j).Γ] [∀ i, Nonempty ((T.i.X.partLev i).cylPart.surf true).S]
    (hlu : (l true).map (fun y => T.i.X.floorPart.val true y.1) = (Building.uppWord M d d').map φ) (hll : (l false).map (fun y => T.i.X.floorPart.val false y.1) = (Building.lowWord M d d').map φ)
    -- the objects over the floors
    {xu xv : R.S.A.X.PObj.Level 1} {hyu : R.S.A.X.PObj.levelVal 1 xu ∈ R.S.A.X.PObj.smoothSet} {hyv : R.S.A.X.PObj.levelVal 1 xv ∈ R.S.A.X.PObj.smoothSet} (hsu : R.S.A.X.PObj.levelVal 1 xu ∈ floorSet R) (hsv : R.S.A.X.PObj.levelVal 1 xv ∈ floorSet R)
    (Su : CentreSetup R 𝔉 bp hyu) (Sv : CentreSetup R 𝔉 bp hyv) {Tu : ChartTriv R (R.S.A.X.PObj.levelVal 1 xu)} {Tv : ChartTriv R (R.S.A.X.PObj.levelVal 1 xv)} (fu : Building.Iso u (Tu.bld (R.S.A.X.PObj.levelVal 1 xu))) (fv : Building.Iso v (Tv.bld (R.S.A.X.PObj.levelVal 1 xv)))
    (hSu : Su.deco = (ModelDeco.inTriv Tu Tu.mem).symm (Building.DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt fu d'.num.cls)) (hSv : Sv.deco = (ModelDeco.inTriv Tv Tv.mem).symm (Building.DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt fv d.num.cls))
    {Iu : Building.Iso (bld Su.T.i.X.hB) (Tu.bld (R.S.A.X.PObj.levelVal 1 xu))} {Iv : Building.Iso (bld Sv.T.i.X.hB) (Tv.bld (R.S.A.X.PObj.levelVal 1 xv))} (hIu : Su.IsCentreIso Tu Tu.mem Iu) (hIv : Sv.IsCentreIso Tv Tv.mem Iv)
    -- the operators at the objects
    (pu : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 xu)) (pv : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 xv)) {T₂ : ↥pu.T →L[ℝ] ↥pu.K} (hT₂ : T₂ ∈ pu.linSet R.F) {T₁ : ↥pv.T →L[ℝ] ↥pv.K} (hT₁ : T₁ ∈ pv.linSet R.F) :
    ∃ (εu : ((T.i.X.partLev true).cylPart.surf true).Iso Su.T.i.X.Srf) (hcu : CompatOn εu ((T.i.X.partLev true).cylPart.sys true) (endSystem δ Su.T.i.X.hB)) (ru : ℝ)
      (hau : ∀ z ∉ ((T.i.X.partLev true).cylPart.sys true).pts, T.i.X.B.a (T.i.X.floorPart.val true ((T.i.X.partLev true).cylPart.val true z)) = Su.T.i.X.B.a (εu.φ z) + (fun _ => ru) z)
      (huu : ∀ z ∉ ((T.i.X.partLev true).cylPart.sys true).pts, T.i.X.B.u (T.i.X.floorPart.val true ((T.i.X.partLev true).cylPart.val true z)) = Su.T.i.X.B.u (εu.φ z))
      (εv : ((T.i.X.partLev false).cylPart.surf true).Iso Sv.T.i.X.Srf) (hcv : CompatOn εv ((T.i.X.partLev false).cylPart.sys true) (endSystem δ Sv.T.i.X.hB)) (rv : ℝ)
      (hav : ∀ z ∉ ((T.i.X.partLev false).cylPart.sys true).pts, T.i.X.B.a (T.i.X.floorPart.val false ((T.i.X.partLev false).cylPart.val true z)) = Sv.T.i.X.B.a (εv.φ z) + (fun _ => rv) z)
      (huv : ∀ z ∉ ((T.i.X.partLev false).cylPart.sys true).pts, T.i.X.B.u (T.i.X.floorPart.val false ((T.i.X.partLev false).cylPart.val true z)) = Sv.T.i.X.B.u (εv.φ z)),
      (∀ y z, εu.φ z = (fu.trans Iu.symm).φ.φ y → 𝔠.Φ.φ.φ (Building.joinUpp hv hu M y) = T.i.X.floorPart.val true ((T.i.X.partLev true).cylPart.val true z)) ∧ (∀ y z, εv.φ z = (fv.trans Iv.symm).φ.φ y → 𝔠.Φ.φ.φ (Building.joinLow hv hu M y) = T.i.X.floorPart.val false ((T.i.X.partLev false).cylPart.val true z)) ∧
    ∃ (C D C' D' : Type) (_ : NormedAddCommGroup C) (_ : NormedSpace ℝ C) (_ : CompleteSpace C) (_ : NormedAddCommGroup D) (_ : NormedSpace ℝ D) (_ : CompleteSpace D) (_ : NormedAddCommGroup C') (_ : NormedSpace ℝ C') (_ : CompleteSpace C') (_ : NormedAddCommGroup D') (_ : NormedSpace ℝ D') (_ : CompleteSpace D')
      (Cu : FredholmOp C D) (Cv : FredholmOp C' D') (Au : _ ≃L[ℝ] (↥pu.T × C)) (Gu : _ ≃L[ℝ] (↥pu.K × D)) (Av : _ ≃L[ℝ] (↥pv.T × C')) (Gv : _ ≃L[ℝ] (↥pv.K × D'))
      (nu : Orientation.Near Au Gu (𝔨.s true).op (Orientation.prodOp (ptOpr hF.2 pu hT₂) Cu)) (nv : Orientation.Near Av Gv (𝔨.s false).op (Orientation.prodOp (ptOpr hF.2 pv hT₁) Cv)) (iu : Orientation.IsIso Cu) (iv : Orientation.IsIso Cv) (ku kv : ℕ),
      Orientation.glue nu (FloorConsts.floorOr 𝔨 true) = Orientation.sgn ku (Orientation.sumRay (readOr hF.2 hyu (limDeco hd hX hF hft hsec hn hb xu Tu (d'.map fu) hyu) hT₂) (Orientation.unitOr iu)) ∧
      Orientation.glue nv (FloorConsts.floorOr 𝔨 false) = Orientation.sgn kv (Orientation.sumRay (readOr hF.2 hyv (limDeco hd hX hF hft hsec hn hb xv Tv (d.map fv) hyv) hT₁) (Orientation.unitOr iv)) ∧
      (∀ x, Su.FloorReadT (𝒪 := 𝔠.orb) 𝔣.𝒜 𝔠.map 𝔩.D₀ true (partVar 𝔩.pt 𝔩.div true) (pts_part T.i.X.floorPart pts_subset_markedB true) (𝔩.b true) hcu hau huu pu x (Au x).1) ∧ (∀ g, Su.FloorReadK 𝔣.𝒜 𝔠.map true εu pu g (Gu g).1) ∧
      (IsHolAmb ((T.i.X.partLev true).cylPart.sys false) 𝔣.𝒜 (fun y => T.i.X.B.a (T.i.X.floorPart.val true ((T.i.X.partLev true).cylPart.val false y))) (fun y => T.i.X.B.u (T.i.X.floorPart.val true ((T.i.X.partLev true).cylPart.val false y))) → ∀ x, (Gu ((𝔨.s true).op.1 x)).2 = Cu.1 (Au x).2) ∧
      (∀ x, Sv.FloorReadT (𝒪 := 𝔠.orb) 𝔣.𝒜 𝔠.map 𝔩.D₀ false (partVar 𝔩.pt 𝔩.div false) (pts_part T.i.X.floorPart pts_subset_markedB false) (𝔩.b false) hcv hav huv pv x (Av x).1) ∧ (∀ g, Sv.FloorReadK 𝔣.𝒜 𝔠.map false εv pv g (Gv g).1) ∧
      (IsHolAmb ((T.i.X.partLev false).cylPart.sys false) 𝔣.𝒜 (fun y => T.i.X.B.a (T.i.X.floorPart.val false ((T.i.X.partLev false).cylPart.val false y))) (fun y => T.i.X.B.u (T.i.X.floorPart.val false ((T.i.X.partLev false).cylPart.val false y))) → ∀ x, (Gv ((𝔨.s false).op.1 x)).2 = Cv.1 (Av x).2) ∧
      ∀ m : ℕ, (∀ {Γ₂ Γ₁ : Type} {pt₂ : Γ₂ → (bld T.i.X.hB).dom.S} {pt₁ : Γ₁ → (bld T.i.X.hB).dom.S} (_ : Injective pt₂) (_ : Injective pt₁) {ϖ₂ : Γ₂ → ZMod 2} {ϖ₁ : Γ₁ → ZMod 2} (_ : ∀ y, ϖ₂ y = Building.ptPar 𝔉.orbPar (bld T.i.X.hB) (pt₂ y)) (_ : ∀ y, ϖ₁ y = Building.ptPar 𝔉.orbPar (bld T.i.X.hB) (pt₁ y))
          {l₂ l₂' : List Γ₂} {l₁ l₁' : List Γ₁} (_ : l₂.map pt₂ = (Building.uppWord M d d').map φ) (_ : l₂'.map pt₂ = (Building.uppSplit M d d').map φ) (_ : l₁.map pt₁ = (Building.lowWord M d d').map φ) (_ : l₁'.map pt₁ = (Building.lowSplit M d d').map φ)
          {ku kv : ℕ} (_ : (ku : ZMod 2) = koszulExp ϖ₂ l₂ l₂') (_ : (kv : ZMod 2) = koszulExp ϖ₁ l₁ l₁'), (-1 : ℚ) ^ (m + (ku + kv)) = Building.faceSign M d d' 𝔉.orbPar) →
        (-1 : ℚ) ^ (m + (ku + kv)) = Building.faceSign M d d' 𝔉.orbPar := by
  have h1 := 𝔠.join.exists_inputs (centreContinuous_all hd hX hF hft hsec hn hb) hφ nv nu 𝔠.level 𝔣.𝒜 𝔠.map 𝔩.D₀ 𝔠.orb_uses_all 𝔠.orb_marked (fun i => partVar 𝔩.pt 𝔩.div i) (fun i => pts_part T.i.X.floorPart pts_subset_markedB i) (fun i => FloorConsts.trans_part 𝔣.𝒜 𝔠.map i) 𝔩.b 𝔨.τ_eq hl hl' hlu hll
    (S₀ := fun i => (𝔨.s i).op)
  kernel_subst ho := 𝔨.or_eq with (fun i : Bool => (Subsingleton.elim (instDecidableEqElemSSurfBoolFloorPartΓSys T.i.X i) (fun a b => @Subtype.instDecidableEq _ _ (fun a b => Classical.propDecidable (a = b)) a b) : (instDecidableEqElemSSurfBoolFloorPartΓSys T.i.X i : DecidableEq (T.i.X.floorPart.sys i).Γ) = fun a b => @Subtype.instDecidableEq _ _ (fun a b => Classical.propDecidable (a = b)) a b))
  kernel_app (@h1) 𝔨.s_op (fun i => FloorConsts.floorOr 𝔨 i) ho xu xv hyu hyv hsu hsv Su Sv Tu Tv fu fv hSu hSv Iu Iv hIu hIv pu pv T₂ hT₂ T₁ hT₁

end SFT

/-! The statement is long. It is left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statement and the proof. -/
run_cmd
  for n in ["exists_inputs"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
