import SFT.Orientation.GermPoint
import SFT.Orientation.TransportPath
import SFT.Orientation.BreakDeco

/-!
# The path from a joined building to the point near it

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.6 and §12.5.

* `GermPoint.par_pos`: at the point near the face the gluing parameters of the interfaces are positive.
* **`GermPoint.exists_path`**: for the data `GermPoint` at a point `y` near the joined building `x`, and a decoration `e` over `x` which belongs to the one of the centre, there is a path from the linearization at `x`, read in an arbitrary chart point, to the operator at `y`, stabilized by an isomorphism, which takes the orientation at `x` to `S.or`. Its operators are those of `BuildingNecks.path`. This is input (2) of the sign rule.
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
open Perturbation BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization ChartTriv

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finParts Perturbation.marksFintype

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u}

section Pos

variable {x : a.S.A.Obj} {T : ChartTriv a x} {𝔠 : GermChart T 𝔉 hv hu M d d'} {hx : x ∈ a.S.A.X.PObj.smoothSet} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} {𝔣 : GermFace 𝔠 hx hF} [DecidableEq (Pr T.i.X.B)]
  {hX : a.S.A.X.PObj.IsTame} {hft : a.S.A.B.IsScFredholmSectionTame a.F} {hsec : a.S.A.B.HasScPlusSectionsThrough}
  {A₀ B₀ : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] {𝒮 : Stab ((KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) (((mapBundle 𝔣.𝒜 𝔠.map).sp 2 le_rfl) 0) A₀ B₀} {h𝒮 : 𝒮.Good 𝔣.L}
  {κ : Type} {w : κ → GlPar T.i.X} {𝒢 : GluedMaps (agrees_cen T.i.X) κ} {yv : GlPar T.i.X → (KSrc T.i.X 𝔣.𝒜 𝔠.map) 2} {N : Set a.S.A.Obj} {k : κ}

/-- The gluing parameters of the interfaces are positive. -/
theorem GermPoint.par_pos (𝔭 : GermPoint 𝔣 hX hft hsec 𝒮 h𝒮 w 𝒢 yv N k) : ∀ l, 0 < (T.pt (𝔭.γ (pt1 𝔭.t))).1.1.1 l := fun l => by
  have hr : (T.i.X.retr.toFun (cenP T.i.X (w k))).1.1 = (w k).1 := by rw [retr_cen]; rfl
  rw [𝔭.point, hr]
  exact 𝔭.pos.1 l

end Pos

section Path

variable {x : a.S.A.X.PObj.Level 1} {T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x)} {𝔠 : GermChart T 𝔉 hv hu M d d'} {hx : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} {𝔣 : GermFace 𝔠 hx hF} [DecidableEq (Pr T.i.X.B)]
  {hX : a.S.A.X.PObj.IsTame} {hft : a.S.A.B.IsScFredholmSectionTame a.F} {hsec : a.S.A.B.HasScPlusSectionsThrough}
  {A₀ B₀ : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] {𝒮 : Stab ((KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) (((mapBundle 𝔣.𝒜 𝔠.map).sp 2 le_rfl) 0) A₀ B₀} {h𝒮 : 𝒮.Good 𝔣.L}
  {κ : Type} {w : κ → GlPar T.i.X} {𝒢 : GluedMaps (agrees_cen T.i.X) κ} {yv : GlPar T.i.X → (KSrc T.i.X 𝔣.𝒜 𝔠.map) 2} {N : Set a.S.A.Obj} {k : κ}

/-- The coordinates of the tangent space at the joined building, read in the chart point `p`, in the chart at the face. -/
abbrev GermFace.tE (𝔣 : GermFace 𝔠 hx hF) (p : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 x)) : ↥p.T ≃L[ℝ] (KSrc T.i.X 𝔣.𝒜 𝔠.map) 0 :=
  haveI := 𝔠.noNode
  (p.transferT (T.centrePt T.mem hx)).trans (tanX 𝔣.Fch 𝔣.hV 𝔠.centred hx)

/-- The coordinates of the fibre at the joined building, read in the chart point `p`. -/
abbrev GermFace.tF (𝔣 : GermFace 𝔠 hx hF) (p : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 x)) : ↥p.K ≃L[ℝ] ((mapBundle 𝔣.𝒜 𝔠.map).sp 2 le_rfl) 0 :=
  haveI := 𝔠.noNode
  (p.transferK (T.centrePt T.mem hx)).trans (fibX 𝔣.Fch 𝔣.hV 𝔠.centred hx)

/-- The operators of a path from the linearization at the joined building to the one at the point are those of `BuildingNecks.path`. -/
def GermPoint.IsNeckPath (𝔭 : GermPoint 𝔣 hX hft hsec 𝒮 h𝒮 w 𝒢 yv N k) (hA : (dShift 𝔣.f 𝔣.Fch.r 𝔣.Fch.𝓜 (𝔭.z (pt1 𝔭.t))).IsFredholm) (P : PathNear 𝔭.fd.totA 𝔭.fd.totG 𝔣.L (SFT.Orientation.prodOp (𝔭.fd.resOp hA) 𝔭.fd.isoOp)) : Prop :=
  ∀ s : unitInterval, (P.path s).1 = 𝔣.necks.path 𝔣.L.1 (𝔭.z (pt1 𝔭.t)) (dShift 𝔣.f 𝔣.Fch.r 𝔣.Fch.𝓜 (𝔭.z (pt1 𝔭.t))) s

/-- **The path from the joined building to the point near it, with the orientations**: input (2) of the sign rule. -/
theorem GermPoint.exists_path (𝔭 : GermPoint 𝔣 hX hft hsec 𝒮 h𝒮 w 𝒢 yv N k) (hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hn : 2 ≤ n) (hb : 𝔉.IsBased bp)
    {e : NumDeco bp (T.bld (a.S.A.X.PObj.levelVal 1 x))} (he : (decoMap bp (T.pt (a.S.A.X.PObj.levelVal 1 x)).2).Rel 𝔠.e₀.num e)
    (p : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 x)) {S₀ : ↥p.T →L[ℝ] ↥p.K} (hS₀ : S₀ ∈ p.linSet a.F) :
    ∃ (n' : Orientation.Near (𝔣.tE p) (𝔣.tF p) (ptOpr hF.2 p hS₀) 𝔣.L) (hA : (dShift 𝔣.f 𝔣.Fch.r 𝔣.Fch.𝓜 (𝔭.z (pt1 𝔭.t))).IsFredholm)
      (hR : FaceReads 𝔣.Fch 𝔣.hV 𝔭.hyT 𝔭.smooth 𝔭.hyN hF hA 𝔭.fd 𝔭.fd_p 𝔭.fd_q) (P : PathNear 𝔭.fd.totA 𝔭.fd.totG 𝔣.L (SFT.Orientation.prodOp (𝔭.fd.resOp hA) 𝔭.fd.isoOp)),
      𝔭.IsNeckPath hA P ∧
      P.map (Orientation.glue n' (Polyfold.SBLocalization.readOr hF.2 hx (decoOrx hd hX hF hft hsec hn hb T T.mem hx e) hS₀)) = Orientation.sumRay (Reads.ofOrx hR 𝔭.smooth hsec (𝔭.S.or hd hF hsec)) (Orientation.unitOr 𝔭.fd.isIso_isoOp) := by
  have := 𝔠.noNode
  have g : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj fun q => 𝔭.γ (pt1 (q 0 * 𝔭.t)) := by
    refine MPolyfold.IsScSmoothMap.comp 𝔭.path.1 (isScSmoothMap_rn_rn_of_contDiff (σ := fun q : Fin 1 → ℝ => pt1 (q 0 * 𝔭.t)) ?_)
    exact contDiff_pi.2 fun _ => (contDiff_apply ℝ ℝ (0 : Fin 1)).mul contDiff_const
  have hγ0 : 𝔭.γ (pt1 0) = a.S.A.X.PObj.levelVal 1 x := 𝔭.path.2.2.2.2.2.2.2.2.1
  have k := TransportAt.exists_path_of_eq 𝔣.Fch 𝔣.hV 𝔠.centred hx (centreContinuous_all hd hX hF hft hsec hn hb) 𝔣.filled 𝔣.sub 𝔣.L_eq 𝔭.transport hγ0 g 𝔭.floor 𝔭.hyT 𝔭.smooth 𝔭.hyN 𝔭.fd 𝔭.fd_p 𝔭.fd_q he 𝔭.S 𝔭.deco p hS₀
  kernel_app k

end Path

end SFT
