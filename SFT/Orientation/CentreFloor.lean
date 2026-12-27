import SFT.Orientation.FloorTypes
import SFT.SectionIndex.ConstraintIndex
import SFT.Building.GluedCylinder
import SFT.Perturbation.ProductPositionCylVarTangent

/-!
# The floors, the anchors and the constraints of a chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

A chart `X` is centred at a building. Its anchors give the levels of the floors, and its additional points give constraints, `Dh_z(u(z)) h_Q(z)`, and `h_ℝ(z)` for a constraint of the second kind. Here these data are brought into the form in which the operator of a floor is defined.

* `ChartData.floorLev`: the floors, the anchors and the trivial cylinders of the building at the centre;
* `ChartData.pointCon`: the constraints at the additional points;
* **`ChartData.pointCon_isTransversal`**: the map of the building is transversal to them.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle Filler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable (X : ChartData δ)

/-- **The floors, the anchors and the trivial cylinders** of the building at the centre. -/
def floorLev : FloorLevels (endSystem δ X.hB) (Fin (X.B.top + 1)) where
  fl := flo X.hB
  clopen i := by
    have h1 := X.hB.isClopen_floor fun m => m = i.1
    refine (congrArg IsClopen (Set.ext fun x => ?_)).mp h1
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  pair x y h := by
    have hx := h.2 x (Sym2.mem_mk_left _ _)
    have hy := h.2 y (Sym2.mem_mk_right _ _)
    rcases X.hB.floor_node x y h.1 with h1 | h1 | h1
    · exact Fin.ext h1
    · exact absurd (Or.inl (Or.inr ⟨y, h1⟩)) hx
    · exact absurd (Or.inl (Or.inr ⟨x, h1⟩)) hy
  Υ := X.A.Υ
  nonempty := X.A.nonempty
  floor i x hx := Fin.ext (X.A.floor i x hx)
  off _ _ hx := anchor_notMem_pts hx
  cyl := {y | X.B.IsTrivialCyl y}
  cyl_clopen := BuildingData.isClopen_trivialCyl
  cyl_pair x y h := by
    have key : ∀ z : X.Srf.S, z ∈ (NodedSurface.sigma X.Y).nodalPts → z ∉ X.B.punct → ¬ X.B.IsTrivialCyl z := fun z hz hzp ht => by
      obtain ⟨-, p, hp, q, hq, -, he, -⟩ := ht
      have h1 : z ∈ X.B.special ∩ connectedComponent z := ⟨Or.inr hz, mem_connectedComponent⟩
      rw [he] at h1
      rcases h1 with rfl | rfl
      · exact hzp (Or.inl hp)
      · exact hzp (Or.inr hq)
    exact iff_of_false (key x ⟨_, h.1, Sym2.mem_mk_left _ _⟩ (h.2 x (Sym2.mem_mk_left _ _))) (key y ⟨_, h.1, Sym2.mem_mk_right _ _⟩ (h.2 y (Sym2.mem_mk_right _ _)))
  cyl_anchor i x hx := (X.anchor_spec i x hx).1

variable (𝒜 : Ambient J (emC X.L))

/-- **The constraints at the additional points.** -/
def pointCon : PointCon X.floorLev (Fin X.N) X.K.pts fun z => RN (X.K.type z).d × (Fin (levN X z) → ℝ) where
  pt := Subtype.val
  inj := Subtype.val_injective
  off z := con_notMem_pts z.2
  anchor z i := (X.con z z.2).2.1 i
  L z := ((trL 𝒜.emb (X.K.type z).H (X.B.u z)).comp (ContinuousLinearMap.snd ℝ ℝ (Fin X.N → ℝ))).prod (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.fst ℝ ℝ (Fin X.N → ℝ))
  inv z hz := by
    refine Prod.ext (map_zero (trL 𝒜.emb (X.K.type z).H (X.B.u z))) (funext fun j => ?_)
    exfalso
    have hj : 0 < levN X z := j.pos
    rw [levN] at hj
    split_ifs at hj with h
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
      exact hz ((X.con z z.2).2.2.1.second r hr).1
    · exact lt_irrefl _ hj

variable (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u)

include h in
/-- **The map of the building is transversal to the constraints.** -/
theorem pointCon_isTransversal : (X.pointCon 𝒜).IsTransversal (emC X.L) X.B.a X.B.u := fun z => by
  have hs := h.smooth _ (con_notMem_pts z.2)
  have ha := hs.1.mdifferentiableAt (by simp)
  have hu := hs.2.mdifferentiableAt (by simp)
  have hc := (X.con z z.2).2.2.1
  have h1 : ∀ v, (X.pointCon 𝒜).tan (emC X.L) X.B.a X.B.u z v = ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, RN (X.K.type z).d) (fun x => (X.K.type z).H.h (X.B.u x)) z : E2 →L[ℝ] _) v, fun _ => (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) X.B.a z : E2 →L[ℝ] ℝ) v) := fun v => by
    change (X.pointCon 𝒜).L z (X.Srf.d (ambMap (emC X.L) X.B.a X.B.u) z v) = _
    rw [d_ambMap_eq 𝒜 ha hu v]
    refine Prod.ext ((trL_tan 𝒜.emb _ _ _).trans ?_) rfl
    exact congrArg (fun T : E2 →L[ℝ] _ => T v) ((((X.K.type z).H.hasMFDerivAt (X.B.u z)).comp (z : X.Srf.S) hu.hasMFDerivAt).mfderiv).symm
  rw [show ⇑((X.pointCon 𝒜).tan (emC X.L) X.B.a X.B.u z) = _ from funext h1]
  rcases hl : (X.K.type z).lev with _ | r
  · have e : IsEmpty (Fin (levN X z)) := by rw [levN, hl]; exact Fin.isEmpty
    have h2 := (hc.first hl).2
    exact ⟨fun v w hvw => h2.1 (congrArg Prod.fst hvw), fun p => (h2.2 p.1).imp fun v hv => Prod.ext hv (Subsingleton.elim _ _)⟩
  · have e : levN X z = 1 := by rw [levN, hl]; rfl
    have h2 := (hc.second r hl).2.2
    have hq : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, RN (X.K.type z).d) (fun x => (X.K.type z).H.h (X.B.u x)) z := (((X.K.type z).H.hasMFDerivAt (X.B.u z)).comp (z : X.Srf.S) hu.hasMFDerivAt).mdifferentiableAt
    have hp : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN (X.K.type z).d) (fun x => (X.B.a x, (X.K.type z).H.h (X.B.u x))) z
        ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) X.B.a z : E2 →L[ℝ] ℝ).prod (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, RN (X.K.type z).d) (fun x => (X.K.type z).H.h (X.B.u x)) z : E2 →L[ℝ] _)) :=
      ⟨(ha.prodMk_space hq).continuousAt, ha.hasMFDerivAt.2.prodMk hq.hasMFDerivAt.2⟩
    have h3 : ∀ v, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN (X.K.type z).d) (fun x => (X.B.a x, (X.K.type z).H.h (X.B.u x))) z : E2 →L[ℝ] _) v =
        ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) X.B.a z : E2 →L[ℝ] ℝ) v, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, RN (X.K.type z).d) (fun x => (X.K.type z).H.h (X.B.u x)) z : E2 →L[ℝ] _) v) := fun v =>
      congrArg (fun T : E2 →L[ℝ] _ => T v) hp.mfderiv
    refine ⟨fun v w hvw => h2.1 ?_, fun p => ?_⟩
    · exact (h3 v).trans ((Prod.ext (congrFun (congrArg Prod.snd hvw) ⟨0, by omega⟩) (congrArg Prod.fst hvw)).trans (h3 w).symm)
    · obtain ⟨v, hv⟩ := h2.2 (p.2 ⟨0, by omega⟩, p.1)
      have h4 := (h3 v).symm.trans hv
      refine ⟨v, Prod.ext (congrArg Prod.snd h4) (funext fun j => (congrArg Prod.fst h4).trans (congrArg p.2 (Fin.ext ?_)))⟩
      have := j.2; change 0 = j.1; omega

end ChartData

end SFT
