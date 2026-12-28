import SFT.Orientation.BreakInputsFloors
import SFT.Orientation.GermPoint
import SFT.Orientation.GermConsts
import SFT.Orientation.GermBlockInputs
import SFT.Orientation.GermConstsInputs
import SFT.Orientation.GermGeometry

import SFT.Orientation.GermCurveFactor
import SFT.Orientation.PointOrientation
import SFT.Orientation.KernelTerm
import SFT.Orientation.GermPath
import SFT.Orientation.GermCoord
import SFT.Orientation.GermDataFamily
import SFT.Orientation.HolCylinders
import SFT.Orientation.GermInputsExist
import SFT.Orientation.NeckReadLetters
import SFT.Orientation.GermNeckSign
import SFT.Orientation.GermHasCoords

/-!
# The inputs of the sign rule from the data at a joined building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `𝔇 : GermData 𝔫` be the choices at a joined building and `𝔪 : GermFamily 𝔫` the family of glued maps near it.

* `GermData.HasNeckSigns`: the sign of the necks at all points near the building. It is a statement still to be proved from the family of glued maps.
* **`GermData.blockInputs`**: the inputs `BlockInputs` for block data over the two floors. Hypotheses are `HasNeckSigns` and `GermConsts.HasCoords`. The path to a point near the building, the decomposition of the floors into curves and trivial cylinders, and the sign of the words are supplied by `GermPoint.exists_path` and `GermConsts.exists_inputs`.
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

open SFT.Fredholm (Ambient SumV sumCS)
open SmallDiskStructure BuildingFamily
open Perturbation BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization ChartTriv

attribute [local instance 2000] completeSpace_kerLoops
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finParts Perturbation.marksFintype

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q]
  {R : CRRep δ} {hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {hX : R.S.A.X.PObj.IsTame} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hft : R.S.A.B.IsScFredholmSectionTame R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough}
  {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {hn : 2 ≤ n} {hb : 𝔉.IsBased bp} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝔠 : GermChart T 𝔉 hv hu M d d'} {hx : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} {𝔣 : GermFace 𝔠 hx hF} {𝔫 : GermNeck 𝔠 𝔣.𝒜}
  [DecidableEq (Pr T.i.X.B)] [IsEmpty (FloorNode T.i.X.B)] [∀ i, Unique {k // T.i.X.isUpper k = i}]

set_option maxHeartbeats 6400000

variable (hX hft hsec) in
/-- **The sign of the necks** at all points near the building, for the data `𝔇` and the family of glued maps. -/
def GermData.HasNeckSigns (𝔇 : GermData 𝔫) (𝔪 : GermFamily 𝔫) : Prop :=
  ∀ ⦃A₀ B₀ : Type⦄ [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] (𝒮 : Stab ((KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) (((mapBundle 𝔣.𝒜 𝔠.map).sp 2 le_rfl) 0) A₀ B₀) (h𝒮 : 𝒮.Good 𝔣.L),
    ∀ᶠ k in comap 𝔪.w (𝓝 0), ∀ 𝔭 : GermPoint 𝔣 hX hft hsec 𝒮 h𝒮 𝔪.w 𝔪.𝒢 𝔇.yv univ k, 𝔭.NeckSign 𝔇.𝔩 𝔇.𝔨 (Building.IsFaceExp M d d' (bld T.i.X.hB) 𝔇.𝔴.φ 𝔉.orbPar)

/-- **The inputs of the sign rule for block data over the floors**, from the sign of the necks and the coordinates of the block data. -/
theorem GermData.blockInputs (𝔇 : GermData 𝔫) (𝔪 : GermFamily 𝔫) (h6 : 𝔇.HasNeckSigns hX hft hsec 𝔪) (nv : ∀ y, ¬ v.data.IsTrivialCyl y) (nu : ∀ y, ¬ u.data.IsTrivialCyl y) [∀ i j, Fintype ((T.i.X.partLev i).cylPart.sys j).Γ] [∀ i, Nonempty ((T.i.X.partLev i).cylPart.surf true).S]
    {e₁ : NumDeco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))} (he₁ : (decoMap bp (T.pt (R.S.A.X.PObj.levelVal 1 x)).2).Rel 𝔠.e₀.num e₁)
    {𝒥 : Type} [Fintype 𝒥] {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {bv bu : 𝒥} {hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet} (hs : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ floorSet R)
    {fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))} {fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))} {Su : CentreSetup R 𝔉 bp (hyb bu)} {Sv : CentreSetup R 𝔉 bp (hyb bv)}
    (hSu : Su.deco = (ModelDeco.inTriv (Tb bu) (Tb bu).mem).symm (Building.DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt fu d'.num.cls)) (hSv : Sv.deco = (ModelDeco.inTriv (Tb bv) (Tb bv).mem).symm (Building.DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt fv d.num.cls))
    {Iu : Building.Iso (bld Su.T.i.X.hB) ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))} {Iv : Building.Iso (bld Sv.T.i.X.hB) ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))} (hIu : Su.IsCentreIso (Tb bu) (Tb bu).mem Iu) (hIv : Sv.IsCentreIso (Tb bv) (Tb bv).mem Iv)
    {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)} {pb : ∀ b, ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 (xb b))} {VV ZZ : Type} [NormedAddCommGroup VV] [NormedSpace ℝ VV] [CompleteSpace VV] [AddCommGroup ZZ] [Module ℝ ZZ] [TopologicalSpace ZZ] [T1Space ZZ]
    {𝔅 : BlockData VV ↥p.T ↥p.K (∀ b, ↥(pb b).T) (∀ b, ↥(pb b).K) ZZ} {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet R.F) {Sb : ∀ b, ↥(pb b).T →L[ℝ] ↥(pb b).K} (hSb : ∀ b, Sb b ∈ (pb b).linSet R.F)
    (h8 : 𝔇.𝔨.HasCoords Tb hyb fv fu Su Sv Iu Iv p pb 𝔅 S) :
    BlockInputs (XX := fun b => ↥(pb b).T) (WW := fun b => ↥(pb b).K) 𝔅 bu bv (ptOpr hF.2 p hS) (ptOpr hF.2 (pb bu) (hSb bu)) (ptOpr hF.2 (pb bv) (hSb bv)) (readOr hF.2 hx (decoOrx hd hX hF hft hsec hn hb T T.mem hx e₁) hS)
      (readOr hF.2 (hyb bu) (limDeco hd hX hF hft hsec hn hb (xb bu) (Tb bu) (d'.map fu) (hyb bu)) (hSb bu)) (readOr hF.2 (hyb bv) (limDeco hd hX hF hft hsec hn hb (xb bv) (Tb bv) (d.map fv) (hyb bv)) (hSb bv)) (faceSign M d d' 𝔉.orbPar) := by
  have H := 𝔇.𝔨.exists_inputs (hd := hd) (hX := hX) (hF := hF) (hft := hft) (hsec := hsec) (hn := hn) (hb := hb) 𝔇.𝔴.letters nv nu 𝔇.𝔴.upp 𝔇.𝔴.low (hs bu) (hs bv) Su Sv fu fv hSu hSv hIu hIv (pb bu) (pb bv) (hSb bu) (hSb bv)
  ex_intro H with εu hcu ru hau huu εv hcv rv hav huv H
  have H2 := H.2.2
  ex_intro H2 with C D C' D' i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈ i₉ i₁₀ i₁₁ i₁₂ Cu Cv Au Gu Av Gv mu mv iu iv ku kv K
  have k3 := K.2.2.1
  have k4 := K.2.2.2.1
  have k5 := K.2.2.2.2.1 (𝔠.isHolAmb_cyl nv nu 𝔣.𝒜 true)
  have k6 := K.2.2.2.2.2.1
  have k7 := K.2.2.2.2.2.2.1
  have k8 := K.2.2.2.2.2.2.2.1 (𝔠.isHolAmb_cyl nv nu 𝔣.𝒜 false)
  have k9 := K.2.2.2.2.2.2.2.2
  unfold GermConsts.HasCoords at h8
  kernel_have H8 := h8 εu hcu ru hau huu εv hcv rv hav huv (H.1) (H.2.1) C D C' D' i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈ i₉ i₁₀ i₁₁ i₁₂ Cu Cv Au Gu Av Gv k3 k4 k5 k6 k7 k8
  ex_intro H8 with ρ₀ H8
  refine Exists.elim (Stab.exists_good 𝔣.L) fun n₀ Z => Exists.elim Z fun 𝒮 h𝒮 => ?_
  refine Exists.elim (𝔇.cen.exists_point hX hft hsec 𝒮 h𝒮 hd hn hb isOpen_univ (mem_univ _) 𝔪.cover 𝔪.pos 𝔪.param 𝔪.chart (h6 𝒮 h𝒮)) fun k Z => Nonempty.elim Z.2 fun 𝔭 => ?_
  have h2 := 𝔭.exists_path hd hn hb he₁ p hS
  have hN := Z.1 𝔭
  unfold GermPoint.NeckSign at hN
  kernel_app (𝔭.blockInputs_consts (𝔅 := 𝔅) (bu := bu) (bv := bv) (T₀ := ptOpr hF.2 p hS) (Tu := ptOpr hF.2 (pb bu) (hSb bu)) (Tv := ptOpr hF.2 (pb bv) (hSb bv)) (ox := readOr hF.2 hx (decoOrx hd hX hF hft hsec hn hb T T.mem hx e₁) hS)
      (ou := readOr hF.2 (hyb bu) (limDeco hd hX hF hft hsec hn hb (xb bu) (Tb bu) (d'.map fu) (hyb bu)) (hSb bu)) (ov := readOr hF.2 (hyb bv) (limDeco hd hX hF hft hsec hn hb (xb bv) (Tb bv) (d.map fv) (hyb bv)) (hSb bv)) (r := faceSign M d d' 𝔉.orbPar)
      (CC := C) (DD := D) (CC' := C') (DD' := D') hd 𝔇.𝔩 𝔭.par_pos 𝔇.𝔨 (Pm := Building.IsFaceExp M d d' (bld T.i.X.hB) 𝔇.𝔴.φ 𝔉.orbPar) (Pp := 𝔭.IsNeckPath) (t := 𝔣.tE p) (k' := 𝔣.tF p)) h2 hN Au Gu Av Gv Cu Cv mu mv iu iv ku kv (K.1) (K.2.1) ρ₀ (H8.1) (H8.2) k9

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["HasNeckSigns", "blockInputs"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
