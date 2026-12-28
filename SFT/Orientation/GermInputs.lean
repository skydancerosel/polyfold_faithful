import SFT.Orientation.BreakDeco
import SFT.Orientation.FloorInputsAt
import SFT.Orientation.LimitDeco

/-!
# The inputs of the sign rule in one chart at the joined building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

`HasFloorInputs` for `limDeco` asks for isomorphisms `f_v`, `f_u` of the floors with the buildings over the two parts, and for a decoration `e` of the joined building, in arbitrary trivializations at the objects. Here they are chosen: from a chart which is centred at the joined building, with an isomorphism of the joined building with its centre.

* `GermInputsAt`: the statement which remains, for one germ and given `f_v`, `f_u`: `BlockInputs` for all block data and all related operators, with the orientation at the joined building read in the chart centred at it.
* `HasGermInputs`: `GermInputsAt` for all germs, all face setups with the choices `GermChart` in their chart, and the isomorphisms which belong to the germ.
* **`HasGermInputs.hasFloorInputs`**: `HasGermInputs` implies `HasFloorInputs` for `limDeco`, for floors without nodes.

`HasGermInputs` is a hypothesis here. For the germs of the sign rule the inputs are proved in `SFT/Orientation/OwnInputs.lean` (`hasOwnInputs`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.setOption false
set_option linter.style.maxHeartbeats false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface Building EndSystem ChartData SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q] {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  {R : CRRep δ} (hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hX : R.S.A.X.PObj.IsTame) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
  (hn : 2 ≤ n) (hb : 𝔉.IsBased bp)

/-- **What remains for one germ.** `T₀` is a chart centred at the joined building `x`, `e₁` a numbered decoration over `x` in `T₀`, and `f_v`, `f_u` are isomorphisms of the floors with the buildings over the two parts. For all block data of the germ and all related operators the inputs `BlockInputs` hold, with the orientation `decoOrx … T₀ … e₁` at `x`. -/
def GermInputsAt {v u : Building H 3 (δ.δ 0).δ} (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u) {x : R.S.A.X.PObj.Level 1} (T₀ : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (e₁ : NumDeco bp (T₀.bld (R.S.A.X.PObj.levelVal 1 x)))
    {𝒥 : Type} [Fintype 𝒥] {xb : 𝒥 → R.S.A.X.PObj.Level 1} (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) {Y : Type} {G : Y → ScBanach} (𝔤 : PartGerm R.S.A R.F x xb G) (bv bu : 𝒥)
    (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet)
    (fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))) (fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))) : Prop :=
  ∀ (honto : 𝔤.Onto) (ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hys v = t) (h0 : ∀ v, 𝔤.dg hys v = 0 → ∀ b, 𝔤.dgb hyb b v = 0) (h : ↥(𝔤.point hys).T), FaceBlock (𝔤.blockData hys hyb honto ρ hρ h0) h → (𝔤.blockData hys hyb honto ρ hρ h0).constVec = ⊥ →
    (∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hys).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1) →
    ∀ (S : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K) (hS : S ∈ (𝔤.point hys).linSet R.F) (Sb : ∀ b, ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K) (hSb : ∀ b, Sb b ∈ (𝔤.pointb hyb b).linSet R.F), (𝔤.blockData hys hyb honto ρ hρ h0).Related S (ContinuousLinearMap.piMap Sb) →
      BlockInputs (XX := fun b => ↥(𝔤.pointb hyb b).T) (WW := fun b => ↥(𝔤.pointb hyb b).K) (𝔤.blockData hys hyb honto ρ hρ h0) bu bv (ptOpr hF.2 (𝔤.point hys) hS) (ptOpr hF.2 (𝔤.pointb hyb bu) (hSb bu)) (ptOpr hF.2 (𝔤.pointb hyb bv) (hSb bv))
        (readOr hF.2 hys (decoOrx hd hX hF hft hsec hn hb T₀ T₀.mem hys e₁) hS) (readOr hF.2 (hyb bu) (limDeco hd hX hF hft hsec hn hb (xb bu) (Tb bu) (d'.map fu) (hyb bu)) (hSb bu)) (readOr hF.2 (hyb bv) (limDeco hd hX hF hft hsec hn hb (xb bv) (Tb bv) (d.map fv) (hyb bv)) (hSb bv)) (faceSign M d d' 𝔉.orbPar)

/-- **The statement which remains for all germs**: for every floor germ of two floors without nodes, every face setup `F` at the joined building whose pieces are the floors, all choices `𝔠` in its chart, the isomorphism `G₀` of the centre with the building over `x`, the decoration `e₁` which is the image of the one of the centre, and the isomorphisms `f_v`, `f_u` which belong to the germ. -/
def HasGermInputs : Prop :=
  letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  ∀ {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0), v.IsSmoothFloor → u.IsSmoothFloor → ∀ (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u), Fits M d d' →
    ∀ {x : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) {𝒥 : Type} [Fintype 𝒥] {xb : 𝒥 → R.S.A.X.PObj.Level 1} (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b)))
      {Y : Type} {G : Y → ScBanach} (𝔤 : PartGerm R.S.A R.F x xb G) {bv bu : 𝒥}, IsFloorGerm hv hu M T Tb 𝔤.toVarGerm bv bu →
        ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet)
          {𝒥' : Type} [Finite 𝒥'] (F : FaceSetup R x 𝒥') (e : 𝒥' ≃ (bld F.hB).floorPieces), (∀ b, ∃ g : Building.Iso (bld (F.𝔓.hC b)) ((bld F.hB).piece (e b)), ∀ y, (bld F.hB).pieceIncl (e b) (g.φ.φ y) = F.𝔓.e b y) →
          ∀ (𝔠 : GermChart F.T 𝔉 hv hu M d d') (G₀ : Building.Iso (bld F.T.i.X.hB) (F.T.bld (R.S.A.X.PObj.levelVal 1 x))) (e₁ : NumDeco bp (F.T.bld (R.S.A.X.PObj.levelVal 1 x))),
            (∀ y, G₀.φ.φ y = ChartData.pr (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1 y) → (decoMap bp (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).2).Rel 𝔠.e₀.num e₁ → e₁.toDeco = 𝔠.e₀.map G₀ →
              ∀ (fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))) (fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))),
                IsFloorIso T (Tb bv) _ _ 0 (VarGermRel 𝔤.toVarGerm bv) (inLow ((𝔠.Φ.trans G₀).trans (trivIso F.T T))) fv → IsFloorIso T (Tb bu) _ _ 1 (VarGermRel 𝔤.toVarGerm bu) (inUpp ((𝔠.Φ.trans G₀).trans (trivIso F.T T))) fu →
                  GermInputsAt hd hX hF hft hsec hn hb M d d' F.T e₁ Tb 𝔤 bv bu hys hyb fv fu

set_option maxHeartbeats 1600000 in
/-- **The inputs of the sign rule follow from the statement in one chart.** -/
theorem HasGermInputs.hasFloorInputs (h : HasGermInputs hd hX hF hft hsec hn hb) : HasFloorInputs 𝔉.orbPar Building.IsSmoothFloor (limDeco hd hX hF hft hsec hn hb) := by
  suffices HI : HasFloorInputsAt 𝔉.orbPar Building.IsSmoothFloor (limDeco hd hX hF hft hsec hn hb) from fun {_ _} => HI.hasFloorInputs
  intro v u hv hu cv cu M d d' hfit x T 𝒥 _ xb Tb Y G 𝔤 bv bu hg hys hyb
  refine Exists.elim (hg.exists_setup_germChart cv cu hb hfit hys) fun 𝒥' H => Exists.elim H fun _ H => Exists.elim H fun F H => Exists.elim H fun ε H => Nonempty.elim H.1 fun 𝔠 => ?_
  refine Exists.elim (𝔠.exists_deco (hd := hd) (hX := hX) (hF := hF) (hft := hft) (hsec := hsec) (hn := hn) (hb := hb) T) fun G₀ K => Exists.elim K fun e₁ K => Exists.elim K fun e K => ?_
  refine Exists.elim (hg.exists_isFloorIso ((𝔠.Φ.trans G₀).trans (trivIso F.T T))) fun fv L => Exists.elim L fun fu L => ⟨fv, fu, e, K.2.2.2.2.1, K.2.2.2.2.2.1, ?_⟩
  have key := h hv hu cv cu M d d' hfit T Tb 𝔤 hg hys hyb F ε H.2 𝔠 G₀ e₁ K.1 K.2.1 K.2.2.1 fv fu L.1 L.2
  intro honto ρ hρ h0 hh hB hc hi S hS Sb hSb hrel
  have key' := key honto ρ hρ h0 hh hB hc hi S hS Sb hSb hrel
  rw [K.2.2.2.2.2.2 hys]
  exact key'

/-- **The sign rule at a face from the statement in one chart**, for floors without nodes. -/
theorem HasGermInputs.isGluedFloors (h : HasGermInputs hd hX hF hft hsec hn hb) : IsGluedFloors 𝔉.orbPar Building.IsSmoothFloor (limDeco hd hX hF hft hsec hn hb) :=
  isGluedFloors_of_inputs h.hasFloorInputs

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["GermInputsAt", "HasGermInputs", "hasFloorInputs", "isGluedFloors"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
