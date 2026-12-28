import SFT.Orientation.PathTwist
import SFT.Orientation.PointNear
import SFT.Orientation.StructureMap
import SFT.Orientation.CentreTwist
import SFT.Orientation.OrbitUnique
import SFT.Orientation.SegmentNear

/-!
# The orientations of the maps at the points of a chart near its centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

`X` is a chart centred at a building with one floor, `p` a point near the centre. The markers at `p` are those of the centre rotated by the angles `turn p` between the phases.

* **`ChartData.orbit_pt`**: the maps of the chart have the same periodic orbits and the same signs at the punctures.
* **`CentreSetup.exists_mapOr_pt`**: the rotations by the angles `turn p` and the complex linear part of the projection take the orientation of the linearized operator of the map of the centre, for the structure `ρ_{-turn p}^* j(v_p)` and the coordinates of the centre, to the one of the map
of `p`, for `j(v_p)` and the coordinates of `p`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

open Fredholm EndSystem EndSystem.EndBundle Orientation SFT.Glue BuildingDisks NodedSurface ChartData Filler SecCoord Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable [CompactSpace Q] {X : ChartData δ}

/-- **The orbits and signs of a map of the chart** are those of the building. -/
theorem orbit_of_mapOf (v : (ZSp δ X.hB X.N) 0) {a' : X.Srf.S → ℝ} {u' : X.Srf.S → Q} (hm : ∀ y ∉ X.B.punct, mapOf δ X.𝓕.𝔅 X.L X.hB v y = (a' y, X.L.emb (u' y))) (𝒪 : OrbitData (endSystem δ X.hB) J a' u') (x : (endSystem δ X.hB).Γ)
    (hx : x.1 ∈ X.B.neg ∪ X.B.pos) {P : orbits H} (hP : X.B.orbit x.1 = some P) : 𝒪.ε x = X.sgnAt ⟨x.1, hx⟩ ∧ 𝒪.P x = P.1 := by
  let e : PEnd X.B := .inr (.inr ⟨x.1, hx⟩)
  obtain ⟨γ, hγ, -, h2⟩ := (isMapWith_self (𝔅 := X.𝓕.𝔅) (L := X.L) v).endRep_u (hB := X.hB) (u := u') (fun y hy => (congrArg Prod.snd (hm y hy)).symm) e hP
  have hc : X.Srf.IsHolChart (X.𝓕.𝔅.chart x.1) x.1 := chart_hol (𝔅 := X.𝓕.𝔅) x.1
  obtain ⟨s, hs⟩ := hc.exists_polar_mem ((X.hB.eventually_punct x.1).mono fun _ h => h.1)
  have h3 : X.Srf.EndRep 3 ((δ.δ 0).δ (some P)) (X.sgnAt ⟨x.1, hx⟩) P.1 a' u' (X.𝓕.𝔅.chart x.1) (e.cst (ZSp.par v)) (loopRot γ (e.phase (ZSp.par v) : S¹)) :=
    ⟨h2.a_cls.congr (s₁ := s) fun p hp => congrArg (· - ((X.sgnAt ⟨x.1, hx⟩ : ℝ) * P.1.T * p.1 + e.cst (ZSp.par v))) (congrArg Prod.fst (hm _ (hs p hp).2)), h2.u_cls⟩
  have h := 𝒪.end_ x
  have h1 : X.Srf.EndRep 3 ((endSystem δ X.hB).w 0 x.1) (𝒪.ε x) (𝒪.P x) a' u' (𝒪.φ x) (𝒪.c x) (𝒪.γ x) := ⟨h.end_.a_cls 3 0, fun f hf => h.end_.u_cls f hf 3 0⟩
  obtain ⟨z, -, h4⟩ := h1.change h.sign (by norm_num) ((endSystem δ X.hB).w_pos 0 x.1).le ((endSystem δ X.hB).lt 0 x.1) h.end_.hol hc
  obtain ⟨e1, e2, -, -⟩ := h4.unique le_rfl le_rfl h.sign (X.isEndSign_sgnAt ⟨x.1, hx⟩) ((PeriodicOrbit.mem_reps_iff _ h.mem).2 ⟨_, fun _ => rfl⟩) ((PeriodicOrbit.mem_reps_iff _ hγ).2 ⟨_, fun _ => rfl⟩) h3
  exact ⟨e1, e2⟩

variable [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)]

/-- **The maps at the points of the chart** have the periodic orbits and the signs of the centre. -/
theorem orbit_pt (hT : X.B.top = 0) {p : X.Sp 0} (hp : p ∈ X.O) (𝒪₀ : OrbitData (endSystem δ X.hB) J X.B.a X.B.u) (𝒪 : OrbitData (X.ptEnds p.2) J (aAt hp) (uAt hp)) (x : (endSystem δ X.hB).Γ) : 𝒪.P x = 𝒪₀.P x ∧ 𝒪.ε x = 𝒪₀.ε x := by
  obtain ⟨N, h1, h2, h3⟩ := exists_strJ_eq (X := X) X.nodalPts_eq_empty
  let 𝒪' : OrbitData (endSystem δ X.hB) J (aAt hp) (uAt hp) := OrbitData.withJ (X := X.Srf.withJ (X.strJ p.2)) (W := X.ptEnds p.2) (κ := X.Srf.j) h1 h2 (fun y hy => (h3 p hp y hy).symm) 𝒪
  have hx : x.1 ∈ X.B.neg ∪ X.B.pos := isFree_iff.1 ((mem_punct_iff_of_top hT).1 x.2)
  obtain ⟨P, hP⟩ := X.hB.exists_orbit x.2
  obtain ⟨e1, e2⟩ := orbit_of_mapOf p.1.2.2 (fun y hy => mapOf_eq_at hp hy) 𝒪' x hx hP
  obtain ⟨e3, e4⟩ := orbit_of_mapOf X.v₀ (fun y hy => X.h₀.1 y hy) 𝒪₀ x hx hP
  exact ⟨Eq.trans (b := P.1) e2 e4.symm, Eq.trans (b := X.sgnAt ⟨x.1, hx⟩) e1 e3.symm⟩

end ChartData

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype Shifted.dec Shifted.fin

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx)

/-- The structure `ρ_{-turn p}^* j(v_p)`. -/
abbrev jAt (p : (KSrc S.T.i.X S.𝒜 S.h) 0) : AlmostComplexStructure E2 S.T.i.X.Srf.S := S.T.i.X.chartTwist.rotJ (S.T.i.X.strJ (S.pt p).2) (-S.ang p)

/-- **The orientation of the map at `p`.** -/
theorem exists_mapOr_pt {p : (KSrc S.T.i.X S.𝒜 S.h) 0} {hp : S.pt p ∈ S.T.i.X.O} (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) (h₀ : ((endSystem δ S.T.i.X.hB).withJ (S.jAt p)).IsSmoothCylMap J.Jtilde S.T.i.X.B.a S.T.i.X.B.u)
    {N : Set S.T.i.X.Srf.S} (hNo : IsOpen N) (hW : (endSystem δ S.T.i.X.hB).pts ⊆ N) (hκ : ∀ y ∈ N, (S.jAt p).J y = S.T.i.X.Srf.j.J y) (hn : IsNearMap S.𝒜 (S.T.i.X.ptEnds (S.pt p).2) (fun y => S.T.i.X.B.u (S.T.i.X.chartTwist.ρ (S.ang p) y)) (uAt hp)) :
    ∃ (A : (sec (isMatched_mapBundle S.𝒜 h₀) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0 ≃L[ℝ] (sec (isMatched_mapBundle S.𝒜 d.h) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) (R : ((mapBundle S.𝒜 h₀).sp 2 (le_refl 2)) 0 ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 (le_refl 2)) 0)
      (hN : Orientation.Near A R (floorSec S.𝒜 h₀ (S.𝒪.withJ hNo hW hκ).hasOrbitEnds (le_refl 2) 0) (floorSec S.𝒜 d.h d.𝒪.hasOrbitEnds (le_refl 2) 0)),
      (∀ v y, sev (isMatched_mapBundle S.𝒜 d.h) ((le_refl 2).trans (Nat.le_succ 2)) 0 y (A v) = cxNear S.𝒜 (emC S.T.i.X.L (uAt hp y), emC S.T.i.X.L (S.T.i.X.B.u (S.T.i.X.chartTwist.ρ (S.ang p) y)))
        (sev (isMatched_mapBundle S.𝒜 h₀) ((le_refl 2).trans (Nat.le_succ 2)) 0 (S.T.i.X.chartTwist.ρ (S.ang p) y) v)) ∧
      (∀ ξ y w, (mapBundle S.𝒜 d.h).ev (le_refl 2) 0 y (R ξ) w = cxNear S.𝒜 (emC S.T.i.X.L (uAt hp y), emC S.T.i.X.L (S.T.i.X.B.u (S.T.i.X.chartTwist.ρ (S.ang p) y)))
        ((mapBundle S.𝒜 h₀).ev (le_refl 2) 0 (S.T.i.X.chartTwist.ρ (S.ang p) y) ξ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (S.T.i.X.chartTwist.ρ (S.ang p)) y w : E2))) ∧
      Orientation.glue hN (mapOr (W := (endSystem δ S.T.i.X.hB).withJ (S.jAt p)) S.𝒜 h₀ (le_refl 2) (S.uses.withJ hNo hW hκ) (l := S.l) S.nodup S.all) = mapOr (W := S.T.i.X.ptEnds (S.pt p).2) S.𝒜 d.h (le_refl 2) d.uses (l := S.l) S.nodup S.all := by
  have := S.node; have := S.iface; have := S.top
  have hn0 : S.T.i.X.Srf.nodalPts = ∅ := S.T.i.X.nodalPts_eq_empty
  have hN0 : S.T.i.X.Srf.nodes = ∅ := eq_empty_iff_forall_notMem.2 fun i hi => notMem_empty i.out.1 (hn0 ▸ ⟨i, hi, Sym2.out_fst_mem i⟩)
  have hD : (endSystem δ S.T.i.X.hB).D = ∅ := eq_empty_iff_forall_notMem.2 fun i hi => notMem_empty i (hN0 ▸ hi.1)
  exact exists_mapOr_rot S.T.i.X.chartTwist S.𝒜 (by rw [hn0]; exact empty_subset _) hD h₀ d.h (𝒪₀ := S.𝒪.withJ hNo hW hκ) (𝒪₁ := d.𝒪) (le_refl 2) (S.uses.withJ hNo hW hκ) d.uses hn
    (fun y => (orbit_pt S.top_eq hp S.𝒪 d.𝒪 y).1) (fun y => (orbit_pt S.top_eq hp S.𝒪 d.𝒪 y).2) (ray := S.d.ray) S.marked d.marked S.nodup S.all

end CentreSetup

end SFT
