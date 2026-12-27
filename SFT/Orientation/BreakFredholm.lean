import SFT.Orientation.BuildingPath
import SFT.Orientation.BreakFace

/-!
# The linearized filled section at the points near a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lemma 18.13, §18.3–18.4; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.7 and Theorem 3.1.22.

* **`BuildingNecks.eventually_isFredholm`**: for `v` near `0` with positive gluing parameters and with the twists of the building `Df(v)` is a Fredholm operator.
* **`ChartTriv.exists_reads_face`**: the hypotheses of `ChartTriv.glue_face` hold at all these points: the section through the value `f(y)` is an sc⁺-section, the linearization of the filled section minus this section is a Fredholm operator, and the data of the filler exist.

The points are near `0` in the topology of the level `1`, in which the linearizations are compared. The filler is an isomorphism between the complements only if all necks are long, which is used here; for points which are near in the topology of the level `0` nothing is claimed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT.Filler

open BuildingDisks NodedSurface ChartData EndSystem EndBundle SecCoord RetractBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}
  {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {U : Set ((KSrc X 𝒜 h) 0)}

/-- **The linearization at the points near the building** with positive gluing parameters is a Fredholm operator, if the one at the building is. -/
theorem BuildingNecks.eventually_isFredholm (B : BuildingNecks C f U) (h0 : (dF f U 0).IsFredholm) : ∀ᶠ v in 𝓝[rayPts U] 0, (dF f U v).IsFredholm := by
  classical
  let T : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0) := ⟨dF f U 0, h0⟩
  haveI : FiniteDimensional ℝ (Ker T) := T.2.finite_ker
  obtain ⟨N, 𝒮, h𝒮⟩ := Stab.exists_good T
  filter_upwards [B.eventually_path (T := T) rfl 𝒮 h𝒮] with v hv
  obtain ⟨S, -, -, e, hF, -⟩ := hv
  exact e ▸ hF 1

end SFT.Filler

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler SecCoord RetractBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

namespace ChartTriv

variable {x : a.S.A.Obj} {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u} {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C}
  {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc T.i.X 𝒜 h) 0)} {s₂ : ℝ}

/-- **The hypotheses of `glue_face` near a building.** Let `f` be a filled section in the chart centred at the building of `x`. There is a neighbourhood `W'` of the centre such that for every chart `Fch` of the model in `W'` the following holds at all `y` whose parameter is `c + v`, with `v` near `0` on the level `1`, with positive gluing
parameters and with the twists of the building: the section through `f(c + v)` is an sc⁺-section, the linearization of the filled section minus this section is a Fredholm operator, and there are the data of the filler with the projections of the chart. -/
theorem exists_reads_face (hB : ∀ m, T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hf : IsFilledSection Fc T.i.D f W s₂) (hL : LinkNear C) :
    ∃ W' ⊆ W, IsOpen W' ∧ kcen T.i.X 𝒜 h ∈ W' ∧ ∀ {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V'), 𝒰 ⊆ W' →
      ∀ᶠ v in 𝓝[rayPts {v | kcen T.i.X 𝒜 h + v ∈ Fch.r.U}] (0 : (KSrc T.i.X 𝒜 h) 1), ∀ {y : a.S.A.Obj} (hy : y ∈ T.V) (hys : y ∈ a.S.A.X.PObj.smoothSet) (hyN : (T.pt y).1 ∈ Fch.N),
        projK (C.inv (T.pt y).1) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 v →
        IsScPlus (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (faceData Fch hV hy hys hyN).rc.U (Fch.𝓜.shiftSec Fch.r (faceData Fch hV hy hys hyN).c (f ((faceData Fch hV hy hys hyN).c + (KSrc T.i.X 𝒜 h).toBase 1 (faceData Fch hV hy hys hyN).z))) ∧
        (scDeriv (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (faceData Fch hV hy hys hyN).rc.U ((faceData Fch hV hy hys hyN).fillSec f) (faceData Fch hV hy hys hyN).z).IsFredholm ∧
        ∃ d : FillData (scDeriv (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (faceData Fch hV hy hys hyN).rc.U ((faceData Fch hV hy hys hyN).fillSec f) (faceData Fch hV hy hys hyN).z), d.p = (faceData Fch hV hy hys hyN).param.dr ∧ d.q = (faceData Fch hV hy hys hyN).param.dq := by
  obtain ⟨W₁, a1, a2, a3, a4⟩ := exists_fillData_face (T := T) hf hL
  obtain ⟨W₂, b1, b2, b3, b4⟩ := exists_buildingNecks hB hf
  obtain ⟨W₃, c1, c2, c3, c4⟩ := hf.exists_isFredholm hB
  refine ⟨W₁ ∩ (W₂ ∩ W₃), inter_subset_left.trans a1, a2.inter (b2.inter c2), ⟨a3, b3, c3⟩, fun {𝒱₀ 𝒰} Fch hV h𝒰 => ?_⟩
  set U : Set ((KSrc T.i.X 𝒜 h) 0) := {v | kcen T.i.X 𝒜 h + v ∈ Fch.r.U} with hU
  have hUo : IsRelOpenInQuadrant (KSrc T.i.X 𝒜 h) (kquad T.i.X 𝒜 h) U := (trRetr Fch.r kcen_mem_smooth kcen_add_mem).relOpen
  have h0 : (0 : (KSrc T.i.X 𝒜 h) 0) ∈ U := by
    change kcen T.i.X 𝒜 h + 0 ∈ Fch.r.U
    rw [add_zero]; exact Fch.r.retract_subset Fch.cen_mem
  have hUW : ∀ v ∈ U, kcen T.i.X 𝒜 h + v ∈ W₁ ∩ (W₂ ∩ W₃) := fun v hv => h𝒰 (Fch.dom_sub hv)
  obtain ⟨B⟩ := b4 U hUo h0 fun v hv => (hUW v hv).2.1
  filter_upwards [B.eventually_isFredholm (c4 U hUo h0 fun v hv => (hUW v hv).2.2)] with v hv y hy hys hyN e
  have hz : (faceData Fch hV hy hys hyN).z = v := (KSrc T.i.X 𝒜 h).toBase_injective 1 (((faceData Fch hV hy hys hyN).toBase_z).trans (sub_eq_of_eq_add' e))
  refine a4 Fch hV (h𝒰.trans inter_subset_left) hy hys hyN ?_
  rw [hz]; exact hv

end ChartTriv

end SFT
