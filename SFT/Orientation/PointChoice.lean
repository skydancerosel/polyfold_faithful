import SFT.Orientation.CentreOr
import SFT.Orientation.ChangeDeriv
import SFT.Orientation.CentreForms
import SFT.Building.FilledClassical

/-!
# The choices for the orientation at a point near the centre of a chart

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §14.4 and §18.3.

`X` is a chart centred at a building with one floor, and `p` a point of the chart. The building at `p` is written on the surface of the centre, with the complex structure `j(v_p)` and the map `(a_p, u_p)`.

* `ChartData.ptEnds`, `aAt`, `uAt`, `floorLevAt`, `pointConAt`: the surface, the map, the floors and the constraints at `p`.
* **`ChartData.PtChoice`**: the choices for the orientation at `p`; `PtChoice.op` is the operator and `PtChoice.or` its orientation.
* `CentreSetup.IsDerPt`, `CentreSetup.IsFibrePt`: the isomorphisms of the domains and of the fibres by which the derivative of the section at `p`, in the chart, is compared with this operator.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

namespace ChartData

attribute [local instance] ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

variable (X : ChartData δ)

/-- The punctures and weights of the building at the centre, on the surface with the structure `j(v)`. -/
abbrev ptEnds (v : X.VS) : EndSystem (X.Srf.withJ (X.strJ v)) := (endSystem δ X.hB).withJ (X.strJ v)

variable {X} {p : X.Sp 0} (hp : p ∈ X.O)

/-- There are finitely many punctures. -/
@[reducible] def finPtEnds (v : X.VS) : Fintype (X.ptEnds v).Γ := X.finEnds
/-- Equality of punctures is decidable. -/
@[reducible] def decPtEnds (v : X.VS) : DecidableEq (X.ptEnds v).Γ := X.decEnds
attribute [local instance] finPtEnds decPtEnds

/-- The component in `ℝ` of the map `(a_p, u_p)` of the building at `p`, on the surface of the centre. -/
def aAt (y : X.Srf.S) : ℝ := (X.glued p hp).data.a (X.pr p y)
/-- The component in `Q` of this map. -/
def uAt (y : X.Srf.S) : Q := (X.glued p hp).data.u (X.pr p y)

/-- The floors and anchors. -/
def floorLevAt (v : X.VS) : FloorLevels (X.ptEnds v) (Fin (X.B.top + 1)) :=
  ⟨X.floorLev.fl, X.floorLev.clopen, X.floorLev.pair, X.floorLev.Υ, X.floorLev.nonempty, X.floorLev.floor, X.floorLev.off, X.floorLev.cyl, X.floorLev.cyl_clopen, X.floorLev.cyl_pair, X.floorLev.cyl_anchor⟩

variable (𝒜 : Ambient J (emC X.L))

/-- The constraints at the additional points, for the map `u_p`. -/
def pointConAt : PointCon (X.floorLevAt p.2) (Fin X.N) X.K.pts fun z => RN (X.K.type z).d × (Fin (levN X z) → ℝ) where
  pt := (X.pointCon 𝒜).pt
  inj := (X.pointCon 𝒜).inj
  off := (X.pointCon 𝒜).off
  anchor := (X.pointCon 𝒜).anchor
  L z := ((trL 𝒜.emb (X.K.type z).H (uAt hp z)).comp (ContinuousLinearMap.snd ℝ ℝ (Fin X.N → ℝ))).prod (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.fst ℝ ℝ (Fin X.N → ℝ))
  inv z hz := Prod.ext (map_zero (trL 𝒜.emb (X.K.type z).H (uAt hp z))) (show (fun _ => (1 : ℝ)) = 0 from congrArg Prod.snd ((X.pointCon 𝒜).inv z hz))

/-- **The choices for the orientation at the building of `p`**, on the surface of the centre. -/
structure PtChoice (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (ray : X.Srf.S → E2) (l : List (endSystem δ X.hB).Γ) where
  h : (X.ptEnds p.2).IsSmoothCylMap J.Jtilde (aAt hp) (uAt hp)
  D₀ : PunctChoice (X.ptEnds p.2) J (aAt hp) (uAt hp)
  cut : ∀ x, ∀ y ∈ X.condPts, (D₀ x).χ y = 0
  smooth : SmoothJ X.strJ p.2
  𝒱 : DomainVar (X.strJ p.2) {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar
  var : ∀ e, 𝒱.A e = KSfield X.strJ smooth e
  trans : PointCon.IsTransversal (W := X.ptEnds p.2) (𝓁 := X.floorLevAt p.2) (emC X.L) (aAt hp) (uAt hp) (pointConAt hp 𝒜)
  X₁ : Type
  [i₁ : NormedAddCommGroup X₁]
  [i₂ : NormedSpace ℝ X₁]
  [i₃ : CompleteSpace X₁]
  c : ConstraintCut ((pointConAt hp 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₁
  𝒪 : OrbitData (X.ptEnds p.2) J (aAt hp) (uAt hp)
  uses : 𝒪.Uses 𝔉 0
  marked : 𝒪.Marked fun x => X.Srf.rotL x (X.turn p x) (ray x)

namespace PtChoice

attribute [instance] i₁ i₂ i₃

variable {hp 𝒜} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {ray : X.Srf.S → E2} {l : List (endSystem δ X.hB).Γ} (d : PtChoice hp 𝒜 𝔉 ray l) [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)]

/-- The variables `{e_p = 0, ℓ = 0}`. -/
abbrev Dm : Type := LinearMap.ker (cutLevel d.c ((X.floorLevAt p.2).lev 0 (isMatched_mapBundle 𝒜 d.h) (d.D₀.fields 𝒜 d.h) (le_refl 2)) : d.X₁ →ₗ[ℝ] Fin (X.B.top + 1) → ℝ)

/-- **The operator `L_p`**. -/
def op : FredholmOp d.Dm (((mapBundle 𝒜 d.h).sp 2 (le_refl 2)) 0) := (floorSplit 𝒜 d.h d.𝒪.hasOrbitEnds d.D₀ (le_refl 2) 0 d.𝒱 (pointConAt hp 𝒜) pts_subset_marked d.c).op

/-- **Its orientation**. -/
def or (hl : l.Nodup) (hl' : ∀ x, x ∈ l) : Or d.op := floorSurfOr 𝒜 d.h d.D₀ (le_refl 2) 0 d.𝒱 (pointConAt hp 𝒜) pts_subset_marked d.trans d.c (oneFloorOr X.B.top) d.uses (l := l) hl hl'

end PtChoice

end ChartData

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}

attribute [local instance] ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx)

/-- The point of the chart with the coordinates `p`. -/
abbrev pt (p : (KSrc S.T.i.X S.𝒜 S.h) 0) : S.T.i.X.Sp 0 := S.C.fwd (inclK p)

/-- The smooth points of `W₀`, with the topology of the level `1`. -/
abbrev SmPts (W₀ : Set ((KSrc S.T.i.X S.𝒜 S.h) 0)) : Type _ := {z : (KSrc S.T.i.X S.𝒜 S.h) 1 // (KSrc S.T.i.X S.𝒜 S.h).toBase 1 z ∈ W₀ ∧ (KSrc S.T.i.X S.𝒜 S.h).toBase 1 z ∈ (KSrc S.T.i.X S.𝒜 S.h).smooth}

/-- The point of the level `0`. -/
abbrev SmPts.base {S : CentreSetup a 𝔉 bp hx} {W₀} (z : S.SmPts W₀) : (KSrc S.T.i.X S.𝒜 S.h) 0 := (KSrc S.T.i.X S.𝒜 S.h).toBase 1 z.1

variable {S} {p : (KSrc S.T.i.X S.𝒜 S.h) 0} {hp : S.pt p ∈ S.T.i.X.O}

/-- `Λ_p` is the derivative of `(v, (a, u)(y))` at `p`. -/
def IsDerPt (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) (Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm) : Prop :=
  ∀ q, (d.c.incl (Λ q : d.X₁)).1 = q.2 ∧ ∀ y ∉ (endSystem δ S.T.i.X.hB).pts,
    HasFDerivAt (fun p' => mapOf δ S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.hB (S.pt p').1.2.2 y) (fderiv ℝ (fun p' => mapOf δ S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.hB (S.pt p').1.2.2 y) p) p ∧
    fderiv ℝ (fun p' => mapOf δ S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.hB (S.pt p').1.2.2 y) p q = cvT S.T.i.X.N (fullEv 0 (isMatched_mapBundle S.𝒜 d.h) (d.D₀.fields S.𝒜 d.h) (le_refl 2) y (d.c.incl (Λ q : d.X₁)).2)

/-- `Γ_p` takes the coordinates `A(p) k` of a form `k` along the building at `p` to its values on the surface of the centre. -/
def IsFibrePt (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) (Γ : ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0 ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0) : Prop :=
  ∀ k : S.T.i.X.Fm.levelSub (S.T.i.D.model.fib ⟨S.pt p, hp⟩) 0, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, ∀ v : E2,
    let om : ℝ × E := (S.T.i.D.fibreEquiv₀ ⟨S.pt p, hp⟩ (m := 0) (Nat.zero_le 1) k).1 (ChartData.pr (S.pt p) y) (MultiDisks.D S.T.i.X.𝓕.𝔅.𝒟 (gluePar (S.pt p).1) (S.T.i.X.𝓕.agrees_parO (S.pt p)) y v)
    (mapBundle S.𝒜 d.h).ev le_rfl 0 y (Γ (S.Fc.A (S.pt p) k.1)) v = (om.1, tanMap E (emC S.T.i.X.L) (uAt hp y) om.2)

end CentreSetup

end SFT
