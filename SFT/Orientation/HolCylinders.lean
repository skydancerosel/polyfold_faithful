import SFT.Orientation.GermGeometry
import SFT.Orientation.FloorFlow
import SFT.Orientation.ChartCurveFactor
import SFT.Orientation.CurveCylinderOr
import SFT.Invariance.JoinCylHol
import SFT.Perturbation.ProductPositionCylVarTangent

/-!
# The trivial cylinders of a floor are holomorphic, in ambient coordinates

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.4 and 14.1, §18.3–18.4.

A floor is its curves together with trivial cylinders. The comparison of its operator with the one of the curves uses that the map is holomorphic on the trivial cylinders, in the form `IsHolAmb`.

* **`ChartData.isHolAmb_cylPart`**: if the building at the centre of a chart is holomorphic on its trivial cylinders, then so is the map on the part of the trivial cylinders of each floor, in the form `IsHolAmb`.
* **`GermChart.cylHolomorphic`**, **`GermChart.isHolAmb_cyl`**: this holds for the chart at a building which is joined from two floors without trivial cylinders.

The proofs are ours.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.MPolyfold

noncomputable section

namespace SFT

open NodedSurface EndSystem ChartData Building SFT.Orientation Polyfold.SBLocalization SFT.Filler
open SFT.Fredholm (Ambient)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- **The map is holomorphic on the trivial cylinders of a floor**, in ambient coordinates, if the building at the centre is holomorphic on its trivial cylinders. -/
theorem ChartData.isHolAmb_cylPart {X : ChartData δ} (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (hc : (bld X.hB).CylHolomorphic) (𝒜 : Ambient J (emC X.L)) (i : Bool) :
    IsHolAmb ((X.partLev i).cylPart.sys false) 𝒜 (fun y => X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val false y))) (fun y => X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val false y))) := fun y hy v => by
  have h1 : X.B.IsTrivialCyl (X.floorPart.val i ((X.partLev i).cylPart.val false y)) := (X.partLev i).mem_cylPart_false.1 (pval_mem y)
  have h2 : X.floorPart.val i ((X.partLev i).cylPart.val false y) ∉ (endSystem δ X.hB).pts := fun h' =>
    hy ((pts_restr ((X.partLev i).cylPart.sat false)).2 ((pts_restr (X.floorPart.sat i)).2 h'))
  have ha := h.smooth _ h2
  have hs := (smooth_ambMap 𝒜 ha.1 ha.2).mdifferentiableAt (n := ∞) (by simp)
  have k1 : (X.floorPart.surf i).d (ambMap (emC X.L) (fun z => X.B.a (X.floorPart.val i z)) fun z => X.B.u (X.floorPart.val i z)) ((X.partLev i).cylPart.val false y) = X.Srf.d (ambMap (emC X.L) X.B.a X.B.u) (X.floorPart.val i ((X.partLev i).cylPart.val false y)) :=
    d_part (hU := X.floorPart.closed i) (h := ambMap (emC X.L) X.B.a X.B.u) hs
  have ha' := (h.restr (X.floorPart.sat i) (hU := X.floorPart.closed i)).smooth _ fun h' => h2 ((pts_restr (X.floorPart.sat i)).1 h')
  have k2 : ((X.partLev i).cylPart.surf false).d (ambMap (emC X.L) (fun y => X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val false y))) (fun y => X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val false y)))) y = X.Srf.d (ambMap (emC X.L) X.B.a X.B.u) (X.floorPart.val i ((X.partLev i).cylPart.val false y)) :=
    (d_part (hU := (X.partLev i).cylPart.closed false) (h := ambMap (emC X.L) (fun z => X.B.a (X.floorPart.val i z)) fun z => X.B.u (X.floorPart.val i z)) ((smooth_ambMap 𝒜 ha'.1 ha'.2).mdifferentiableAt (n := ∞) (by simp))).trans k1
  have k3 := ambMap_holo 𝒜 h h2 (hc _ h1) v
  rw [d_ambMap_eq 𝒜 (ha.1.mdifferentiableAt (by simp)) (ha.2.mdifferentiableAt (by simp)) (X.Srf.j.J _ v), 𝒜.aK_of (𝒜.aP_tv _ _), ← d_ambMap_eq 𝒜 (ha.1.mdifferentiableAt (by simp)) (ha.2.mdifferentiableAt (by simp))] at k3
  rw [k2]
  exact k3

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : a.S.A.Obj} {T : ChartTriv a x}

namespace GermChart

variable (𝔠 : GermChart T 𝔉 hv hu M d d') (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z)

include 𝔠 nv nu

/-- **The building at the centre is holomorphic on its trivial cylinders**, if the two floors have no trivial cylinders. -/
theorem cylHolomorphic : (bld T.i.X.hB).CylHolomorphic := (join_cylHolomorphic hv hu M nv nu).iso 𝔠.Φ

/-- **The map is holomorphic on the trivial cylinders of the floors**, in ambient coordinates. -/
theorem isHolAmb_cyl (𝒜 : Ambient J (emC T.i.X.L)) (i : Bool) :
    IsHolAmb ((T.i.X.partLev i).cylPart.sys false) 𝒜 (fun y => T.i.X.B.a (T.i.X.floorPart.val i ((T.i.X.partLev i).cylPart.val false y))) (fun y => T.i.X.B.u (T.i.X.floorPart.val i ((T.i.X.partLev i).cylPart.val false y))) :=
  ChartData.isHolAmb_cylPart (BuildingData.IsBuilding.isSmoothCylMap 𝔠.level T.i.X.hB.finite_punct) (𝔠.cylHolomorphic nv nu) 𝒜 i

end GermChart

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["isHolAmb_cylPart", "isHolAmb_cyl", "cylHolomorphic"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
