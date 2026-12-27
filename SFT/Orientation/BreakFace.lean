import SFT.Orientation.BreakRead

/-!
# The orientation near a building, read in the filled section of its chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3–18.4; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 6.2.1 and 6.6.2.

* **`ChartTriv.glue_face`**: `CentreSetup.glue_ofOrx` for the filled section of a chart centred at a building, at all smooth objects near the centre at which the linearized filled section is a Fredholm operator. The data of the filler are those of `exists_fillData_face`; the Fredholm property at these objects is a hypothesis.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler SecCoord RetractBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}

/-! ## The filled section of the chart at the building with several floors -/

namespace ChartTriv

variable {x : a.S.A.Obj} {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u} {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)}
  (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V') {y : a.S.A.Obj} (hy : y ∈ T.V) (hys : y ∈ a.S.A.X.PObj.smoothSet) (hyN : (T.pt y).1 ∈ Fch.N)

/-- **The orientation near a building, read in its chart.** Let `T` be a chart centred at `x` with a filled section `f` of `∂̄_J̃`, `y` a smooth object near `x`, and `d` the data of the filler at `y` (`nonempty_faceChart`, `exists_fillData_face`). For all choices `S` at `y` the maps `a`, `g` take the reading of `S.or` by the operator `d.resOp` to the orientation of the operator of the floor. -/
theorem glue_face (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough) {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc T.i.X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsFilledSection Fc T.i.D f W s₂) (hW : 𝒰 ⊆ W)
    (hs : IsScPlus (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (faceData Fch hV hy hys hyN).rc.U (Fch.𝓜.shiftSec Fch.r (faceData Fch hV hy hys hyN).c (f ((faceData Fch hV hy hys hyN).c + (KSrc T.i.X 𝒜 h).toBase 1 (faceData Fch hV hy hys hyN).z))))
    (hL : (scDeriv (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (faceData Fch hV hy hys hyN).rc.U ((faceData Fch hV hy hys hyN).fillSec f) (faceData Fch hV hy hys hyN).z).IsFredholm)
    (d : FillData (scDeriv (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (faceData Fch hV hy hys hyN).rc.U ((faceData Fch hV hy hys hyN).fillSec f) (faceData Fch hV hy hys hyN).z)) (hp : d.p = (faceData Fch hV hy hys hyN).param.dr) (hq : d.q = (faceData Fch hV hy hys hyN).param.dq)
    {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (S : CentreSetup a 𝔉 bp hys) :
    glue (S.near_brk (ha := ha) (hF := hF) hsec (reads_face Fch hV hy hys hyN ha hF hf hW hs hL d hp hq)) ((reads_face Fch hV hy hys hyN ha hF hf hW hs hL d hp hq).ofOrx hys hsec (S.or ha hF hsec)) = S.flOr :=
  S.glue_ofOrx hsec _

end ChartTriv

end SFT
