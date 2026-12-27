import SFT.Perturbation.EndBlindSame
import SFT.Perturbation.EndBlindDeep
import SFT.Perturbation.LevelSmoothIntegral
import SFT.Building.LimitAnglesGlue
import GWMemoir.P1TSmTo2

/-!
# Functions on a chart which do not see the ends, and which separate the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10 and §18.1; HWZ, *Polyfold and Fredholm Theory*, §5.5 (bump functions).

Let `p = ((r, a, ũ), v)` be the points of a chart `X` of the space of buildings. The following functions of `p` do not depend on the map near the free punctures:

* the parameters `(ã(p), v)` of the surface;
* the directions `e^{-2πiϑ}` of the angles at the interface pairs, also at `r = 0`;
* the value `ũ(y)` at a point `y` which is neither a puncture nor a nodal point, for the `p` with small `ã(p)`.

They determine the centre: if `(ã(p), v)`, the angles, and all `ũ(y)` are those of the centre, then `p` is the centre.

* `ChartData.exists_visible`: the points of the core at which the glued map is `ũ`, for all `p` with `(ã(p), v)` near `0`.
* **`ChartData.AgreesOff.mapOf_eq`**, `AgreesOff.dirOf_eq`: the values and the angles are the same at points which agree off a small neighbourhood of the free punctures.
* `ChartData.eq_center_of`: these functions separate the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable {X : ChartData δ}

/-! ## 1. The parameters and the angles -/

theorem AgreesOff.gluePar_eq {S : Set X.Srf.S} {p q : X.O} (h : AgreesOff S p q) : gluePar q.1.1 = gluePar p.1.1 := by
  rw [BuildingFamily.gluePar_eq (glueReg q.2) (goodAt q.2).param, BuildingFamily.gluePar_eq (glueReg p.2) (goodAt p.2).param, h.parO_eq]

/-- The direction `e^{-2πiϑ}` of the angle at an interface pair. -/
def dirOf (z : IfacePair X.B) (p : X.Sp 0) : ℂ := Complex.exp (-2 * Real.pi * ((ZSp.par p.1.2.2).1 z).2.2.2 * Complex.I)

/-- The angles at the interface pairs which are not glued are the same. -/
theorem AgreesOff.angleOf_eq {S : Set X.Srf.S} {p q : X.O} (h : AgreesOff S p q) (z : IfacePair X.B) (h0 : (gluePar p.1.1).at' z.1.1 = 0) :
    angleOf δ X.𝓕.𝔅 X.hB q.1.1.2.2 z.1.1 z.1.2 = angleOf δ X.𝓕.𝔅 X.hB p.1.1.2.2 z.1.1 z.1.2 := by
  have h0' : (gluePar q.1.1).at' z.1.1 = 0 := by rw [h.gluePar_eq]; exact h0
  obtain ⟨hdom, e, h2, h3⟩ := h
  have key : ∀ (q : X.O), (gluePar q.1.1).at' z.1.1 = 0 → (glued q.1 q.2).data.angle (pr q.1 z.1.1) (pr q.1 z.1.2) =
      Prod.map (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar q.1.1) (X.𝓕.agrees_parO q.1) z.1.1) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar q.1.1) (X.𝓕.agrees_parO q.1) z.1.2) '' angleOf δ X.𝓕.𝔅 X.hB q.1.1.2.2 z.1.1 z.1.2 := fun q hq => by
    obtain ⟨m, m'⟩ := BuildingData.mem_core_of_nodes (𝒟 := X.𝓕.𝔅.𝒟) z.2.1 hq
    ext w
    constructor
    · rintro ⟨x, x', h1, h2, h3, h4, hw⟩
      obtain ⟨l, l'⟩ := BuildingData.mem_core_of_nodes (𝒟 := X.𝓕.𝔅.𝒟) h1.1 h2
      obtain rfl := MultiDisks.injOn_core _ l m h3
      obtain rfl := MultiDisks.injOn_core _ l' m' h4
      exact hw
    · exact fun hw => ⟨_, _, z.2, hq, rfl, rfl, hw⟩
  obtain ⟨m, m'⟩ := BuildingData.mem_core_of_nodes (𝒟 := X.𝓕.𝔅.𝒟) z.2.1 h0
  have m := MultiDisks.core_subset_dom m
  have m' := MultiDisks.core_subset_dom m'
  have hD : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1.1), ∀ v : E2, e.D (pr p.1 y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1.1) (X.𝓕.agrees_parO p.1) y v) =
      MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar q.1.1) (X.𝓕.agrees_parO q.1) y v := fun y hy v => by
    have h1 := MultiDisks.mfderiv_comp_proj (X.𝓕.agrees_parO p.1) (f := e.φ) hy (e.φ.contMDiff.mdifferentiableAt (by simp)) v
    refine h1.symm.trans ?_
    have h2 : (e.φ ∘ MultiDisks.proj X.𝓕.𝔅.𝒟 (gluePar p.1.1) (X.𝓕.agrees_parO p.1)) =ᶠ[𝓝 y] MultiDisks.proj X.𝓕.𝔅.𝒟 (gluePar q.1.1) (X.𝓕.agrees_parO q.1) :=
      Filter.mem_of_superset (MultiDisks.isOpen_dom.mem_nhds hy) fun q hq => h2 q hq
    exact congrArg (fun T : E2 →L[ℝ] E2 => T v) h2.mfderiv_eq
  have h1 := h3.angle (pr p.1 z.1.1) (pr p.1 z.1.2)
  rw [h2 _ m, h2 _ m'] at h1
  have h2 := (key q h0').symm.trans (h1.trans (congrArg _ (key p h0)))
  have h3 : Function.Injective (Prod.map (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar q.1.1) (X.𝓕.agrees_parO q.1) z.1.1) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar q.1.1) (X.𝓕.agrees_parO q.1) z.1.2)) :=
    (MultiDisks.D_bijective _ (hdom ▸ m)).1.prodMap (MultiDisks.D_bijective _ (hdom ▸ m')).1
  refine h3.image_injective (h2.trans ((image_image _ _ _).trans (image_congr fun w _ => ?_)))
  exact Prod.ext (hD _ m w.1) (hD _ m' w.2)

theorem dirOf_eq_iff {z : IfacePair X.B} {p q : X.Sp 0} : dirOf z p = dirOf z q ↔ angleOf δ X.𝓕.𝔅 X.hB p.1.2.2 z.1.1 z.1.2 = angleOf δ X.𝓕.𝔅 X.hB q.1.2.2 z.1.1 z.1.2 := by
  rw [angleOf_eq_iff X.hB z, circle_eq_iff, dirOf, dirOf, Complex.exp_eq_exp_iff_exists_int]
  have hp : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have h1 : ((((ZSp.par p.1.2.2).1 z).2.2.2 : ℝ) : ℂ) = ((((ZSp.par q.1.2.2).1 z).2.2.2 + (-n : ℤ) : ℝ) : ℂ) := by
      push_cast
      refine mul_left_cancel₀ hp ?_
      linear_combination -hn
    exact_mod_cast h1
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [hn]; push_cast; ring

/-- **The angles are the same**, also at the interface pairs which are glued: there they are given by the gluing parameters. -/
theorem AgreesOff.dirOf_eq {S : Set X.Srf.S} {p q : X.O} (h : AgreesOff S p q) (z : IfacePair X.B) : dirOf z q.1 = dirOf z p.1 := by
  by_cases h0 : (gluePar p.1.1).at' z.1.1 = 0
  · exact dirOf_eq_iff.2 (h.angleOf_eq z h0)
  · obtain ⟨⟨u, v⟩, hz⟩ := z
    obtain ⟨c, y, rfl, rfl⟩ := mem_nodes_sigma.1 hz.1
    have hd := fun p : X.O => gluePar_dir (mem_glueDom p.2) (c := c) (y := y) hz
    have h1 := hd p
    have h2 := hd q
    rw [h.gluePar_eq] at h2
    have h3 : ((‖(gluePar p.1.1 c).at' y‖ : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, norm_ne_zero_iff]
      exact fun h' => h0 ((MultiPar.at_mk _ y).trans h')
    have h4 := mul_left_cancel₀ h3 (h2.symm.trans h1)
    have hz' : X.B.IsIface (inc X.Y c y.1) (inc X.Y c (partner y).1) := hz
    rw [ifaceDir, ifaceDir, dif_pos hz', dif_pos hz'] at h4
    exact h4

/-! ## 2. The values of the map -/

/-- The parameter space of a chart with the topology given by `(ã(p), v)`. -/
private def ParTop (X : ChartData δ) : Type := X.O

private instance : TopologicalSpace (ParTop X) := TopologicalSpace.induced (fun p : X.O => X.𝓕.famPar p.1) inferInstance

/-- **For `(ã(p), v)` near the centre the glued map at `y` is `ũ(y)`**, up to the shift of the floor. -/
theorem exists_visible {y : X.Srf.S} (hy : y ∉ X.B.punct ∪ X.Srf.nodalPts) : ∃ W ∈ 𝓝 (X.𝓕.famPar X.center), ∀ p ∈ X.O, X.𝓕.famPar p ∈ W →
    y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) ∧ repVal X.𝓕.𝔅 X.L X.β p.1 y = tShift (gluedShift p.1.1 (flo X.hB y)) (mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y) := by
  obtain ⟨c, q⟩ := y
  have hn : q ∉ GWMemoir.General.nodalPts (X.Y c) := fun h => hy (Or.inr (mem_nodalPts_sigma.2 h))
  let z₀ : ParTop X := (⟨X.center, X.center_mem⟩ : X.O)
  have hcont : Continuous fun p : ParTop X => X.𝓕.famPar (show X.O from p).1 := continuous_induced_dom
  have hat : ∀ (x : GWMemoir.General.nodalPts (X.Y c)) (p : X.O), (gluePar p.1.1 c).at' x = gluingConst ((X.𝓕.famPar p.1 c).1 (nodeOf x)) := fun x p => by
    rw [gluePar_at (mem_glueDom p.2)]
    refine congrArg gluingConst ?_
    change _ = glPar p.1.1 (Sym2.map (Sigma.mk c) (nodeOf x).1)
    rw [nodeOf_eq]; rfl
  have hC : ∀ x : GWMemoir.General.nodalPts (X.Y c), Continuous fun p : ParTop X => (gluePar (show X.O from p).1.1 c).at' x := fun x => by
    refine Continuous.congr (contDiff_gluingConst.continuous.comp ((continuous_apply (nodeOf x)).comp (continuous_fst.comp ((continuous_apply c).comp hcont)))) fun p => (hat x p).symm
  have h0 : ∀ x : GWMemoir.General.nodalPts (X.Y c), (gluePar (show X.O from z₀).1.1 c).at' x = 0 := fun x => by
    change (gluePar X.center.1 c).at' x = 0
    rw [show gluePar X.center.1 = 0 from gluePar_center X.v₀]; rfl
  have h1 := Perturbation.eventually_preVec_eq (𝒟 := X.𝓕.𝔅.𝒟 c) (F := Tgt X.N) X.hβ (C := fun p : ParTop X => gluePar (show X.O from p).1.1 c) (q := fun _ => q) (z₀ := z₀) (fun x => (hC x).continuousAt) h0
    continuousAt_const hn
  have h2 : ∀ᶠ p : ParTop X in 𝓝 z₀, q ∈ (X.𝓕.𝔅.𝒟 c).dom (gluePar (show X.O from p).1.1 c) := by
    have h3 : Tendsto (fun p : ParTop X => (gluePar (show X.O from p).1.1 c, q)) (𝓝 z₀) (𝓝 (gluePar X.center.1 c, q)) := by
      refine Tendsto.prodMk_nhds (tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun e => ?_)) tendsto_const_nhds
      obtain ⟨x, rfl⟩ := exists_nodeOf e
      exact (hC x).tendsto z₀
    have hq₀ : q ∈ (X.𝓕.𝔅.𝒟 c).dom (gluePar X.center.1 c) := by rw [show gluePar X.center.1 = 0 from gluePar_center X.v₀]; exact fun x hx => absurd rfl hx
    exact h3.eventually (eventually_mem_dom hq₀ hn)
  have h4 := h1.and h2
  rw [nhds_induced, eventually_comap] at h4
  refine ⟨_, h4, fun p hp hW => ?_⟩
  obtain ⟨h5, h6⟩ := hW ⟨p, hp⟩ rfl
  exact ⟨h6, (h5 _).trans (shiftedMap_apply X.𝓕.𝔅 X.L p.1 fun h => hy (Or.inl h))⟩

/-- **The shifts of the floors at points which agree off `S`** are determined by the levels at the anchors. -/
theorem AgreesOff.exists_shift_level {S : Set X.Srf.S} {p q : X.O} (h : AgreesOff S p q) (hA : ∀ i, ∀ υ ∈ X.A.Υ i, υ ∉ S) : ∃ s : ℕ → ℝ, (∀ i : Fin (X.B.top + 1), gluedShift q.1.1.1 i = gluedShift p.1.1.1 i + s (floorIndex p.1.1.1 i)) ∧
    ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1.1), y ∉ X.B.punct → y ∉ S →
      repVal X.𝓕.𝔅 X.L X.β q.1.1 y = ((repVal X.𝓕.𝔅 X.L X.β p.1.1 y).1 + s (floorIndex p.1.1.1 (flo X.hB y)), (repVal X.𝓕.𝔅 X.L X.β p.1.1 y).2) := by
  obtain ⟨s, hs⟩ := h.exists_shift
  refine ⟨s, fun i => ?_, hs⟩
  have hfl : ∀ y : X.Srf.S, X.B.floor y = (flo X.hB y : ℕ) := fun _ => rfl
  have h2 : ∀ υ ∈ X.A.Υ i, (mapOf δ X.𝓕.𝔅 X.L X.hB q.1.1.2.2 υ).1 = (mapOf δ X.𝓕.𝔅 X.L X.hB p.1.1.2.2 υ).1 + (gluedShift p.1.1.1 i + s (floorIndex p.1.1.1 i) - gluedShift q.1.1.1 i) := fun υ hυ => by
    have k1 : υ ∉ X.B.punct := X.A.off i υ hυ
    have k2 : υ.2 ∉ (X.𝓕.S.G υ.1).𝒟.union := X.𝓕.notMem_union (fun x hx => X.𝓕.notMem_disc hx (Or.inl (mem_iUnion.2 ⟨i, hυ⟩)) (X.anchor_spec i υ hυ).2) X.hB
    have k3 := hs υ (MultiDisks.core_subset_dom (mem_dom_of_core (c := υ.1) (y := υ.2) k2 p.1)) k1 (hA i υ hυ)
    have k4 := BuildingFamily.repVal_core (L := X.L) X.hβ (glueReg p.2) (goodAt p.2).param k2 k1
    have k5 := BuildingFamily.repVal_core (L := X.L) X.hβ (glueReg q.2) (goodAt q.2).param k2 k1
    have k6 : flo X.hB υ = i := Fin.ext (X.A.floor i υ hυ)
    rw [k4, k5, hfl, k6] at k3
    have k7 := congrArg Prod.fst k3
    simp only [tShift] at k7
    linarith
  have h3 := congrFun ((level_eq q.2).trans (level_eq p.2).symm) i
  have h4 : ((X.A.Υ i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (X.A.nonempty i))
  change ((X.A.Υ i).card : ℝ)⁻¹ * ∑ υ ∈ X.A.Υ i, (mapOf δ X.𝓕.𝔅 X.L X.hB q.1.1.2.2 υ).1 = ((X.A.Υ i).card : ℝ)⁻¹ * ∑ υ ∈ X.A.Υ i, (mapOf δ X.𝓕.𝔅 X.L X.hB p.1.1.2.2 υ).1 at h3
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ h4] at h3
  linarith

/-- **The values `ũ(y)` are the same** at points `p`, `q` which agree off `S`, if `y` and the anchors lie off `S` and the glued maps at `y` are `ũ(y)`. -/
theorem AgreesOff.mapOf_eq {S : Set X.Srf.S} {p q : X.O} (h : AgreesOff S p q) (hA : ∀ i, ∀ υ ∈ X.A.Υ i, υ ∉ S) {y : X.Srf.S} (hy : y ∉ X.B.punct) (hyS : y ∉ S)
    (hd : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1.1)) (hp : repVal X.𝓕.𝔅 X.L X.β p.1.1 y = tShift (gluedShift p.1.1.1 (flo X.hB y)) (mapOf δ X.𝓕.𝔅 X.L X.hB p.1.1.2.2 y))
    (hq : repVal X.𝓕.𝔅 X.L X.β q.1.1 y = tShift (gluedShift q.1.1.1 (flo X.hB y)) (mapOf δ X.𝓕.𝔅 X.L X.hB q.1.1.2.2 y)) :
    mapOf δ X.𝓕.𝔅 X.L X.hB q.1.1.2.2 y = mapOf δ X.𝓕.𝔅 X.L X.hB p.1.1.2.2 y := by
  obtain ⟨s, h1, hs⟩ := h.exists_shift_level hA
  have h5 := hs y hd hy hyS
  rw [hp, hq, h1] at h5
  have h6 := congrArg Prod.fst h5
  have h7 := congrArg Prod.snd h5
  simp only [tShift] at h6 h7
  exact Prod.ext (by linarith) h7

/-- The floors of the glued surfaces are the same. -/
theorem AgreesOff.floorIndex_eq {S : Set X.Srf.S} {p q : X.O} (h : AgreesOff S p q) : ∀ i ≤ X.B.top, floorIndex q.1.1.1 i = floorIndex p.1.1.1 i := by
  obtain ⟨hd, e, h2, h3⟩ := h
  intro i hi
  obtain ⟨x, rfl⟩ := X.hB.isShape.floor_surj i hi
  obtain ⟨y, hy, h1⟩ := BuildingData.exists_mem_dom (𝒟 := X.𝓕.𝔅.𝒟) (a := gluePar p.1.1) X.hB.floor_const x
  rw [← h1]
  have h1 := h3.floor (pr p.1 y)
  rw [h2 y hy] at h1
  exact (glueBuilding_floor _ (mem_glueDom q.2) (hd ▸ hy)).symm.trans (h1.trans (glueBuilding_floor _ (mem_glueDom p.2) hy))

/-- **The parameters `r` are the same.** -/
theorem AgreesOff.r_eq {S : Set X.Srf.S} {p q : X.O} (h : AgreesOff S p q) (hA : ∀ i, ∀ υ ∈ X.A.Υ i, υ ∉ S) : q.1.1.1 = p.1.1.1 := by
  obtain ⟨s, h1, -⟩ := h.exists_shift_level hA
  have hf := h.floorIndex_eq
  have h0 : ∀ m, p.1.1.1 m = 0 ↔ q.1.1.1 m = 0 := fun m => by
    have e1 := hf m m.2.le
    have e2 := hf (m + 1) m.2
    constructor <;> intro h3 <;> by_contra h4
    · rw [floorIndex_succ_of_eq h3, floorIndex_succ_of_ne h4] at e2; omega
    · rw [floorIndex_succ_of_eq h3, floorIndex_succ_of_ne h4] at e2; omega
  have hb : ∀ i : Fin (X.B.top + 1), floorBottom q.1.1.1 i = floorBottom p.1.1.1 i := fun i => by
    have hf' : ∀ j : Fin (X.B.top + 1), floorIndex q.1.1.1 j = floorIndex p.1.1.1 j := fun j => hf j (Nat.lt_succ_iff.1 j.2)
    refine le_antisymm (floorBottom_le_of_eq ?_) (floorBottom_le_of_eq ?_)
    · rw [hf', hf', floorIndex_bottom]
    · rw [← hf', ← hf', floorIndex_bottom]
  have hc : ∀ i : Fin (X.B.top + 1), s (floorIndex p.1.1.1 i) = 0 := fun i => by
    have e1 := h1 (floorBottom p.1.1.1 i)
    rw [gluedShift_bottom, ← hb, gluedShift_bottom, hb, floorIndex_bottom, zero_add] at e1
    exact e1.symm
  exact (eq_of_gluedShift_eq (fun m => (mem_glueDom p.2).2 m) (fun m => (mem_glueDom q.2).2 m) h0 (funext fun i => by rw [h1, hc, add_zero])).symm

/-! ## 3. The centre -/

/-- **The parameters, the angles and the values of the map determine the centre.** -/
theorem eq_center_of {p : X.Sp 0} (hp : p ∈ X.O) (hr : p.1.1 = X.center.1.1) (hv : X.𝓕.famPar p = X.𝓕.famPar X.center) (hd : ∀ z, dirOf z p = dirOf z X.center)
    (hm : ∀ y ∉ X.B.punct ∪ X.Srf.nodalPts, mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y = mapOf δ X.𝓕.𝔅 X.L X.hB X.center.1.2.2 y) : p = X.center := by
  have hm' : ∀ y ∉ X.B.punct, mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y = mapOf δ X.𝓕.𝔅 X.L X.hB X.center.1.2.2 y := fun y hy => by
    by_cases hn : y ∈ X.Srf.nodalPts
    · have hc : ∀ w : (ZSp δ X.hB X.N) 0, Tendsto (fun z => mapOf δ X.𝓕.𝔅 X.L X.hB w z) (𝓝[≠] y) (𝓝 (mapOf δ X.𝓕.𝔅 X.L X.hB w y)) := fun w =>
        ((continuousAt_mapOf (𝔅 := X.𝓕.𝔅) (L := X.L) X.hB hy w).comp (f := fun z => (w, z)) (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
      have : (𝓝[≠] y).NeBot := by
        refine neBot_iff.2 fun h0 => ?_
        have h2 := (chartAt E2 y).isOpen_image_of_subset_source ((isOpen_singleton_iff_punctured_nhds y).2 h0) (singleton_subset_iff.2 (mem_chart_source E2 y))
        rw [image_singleton] at h2
        exact not_isOpen_singleton _ h2
      refine tendsto_nhds_unique_of_eventuallyEq (hc _) (hc _) ?_
      have hf : (X.B.punct ∪ X.Srf.nodalPts).Finite := X.hB.finite_punct.union X.Srf.finite_nodalPts
      filter_upwards [eventually_notMem hf y] with z hz using hm z hz
    · exact hm y fun h => h.elim hy hn
  have hv' : p.2 = X.center.2 := funext fun c => congrArg Prod.snd (congrFun hv c)
  have ha : ∀ e, glPar p.1 e = glPar X.center.1 e := fun e => by
    by_cases he : e ∈ (NodedSurface.sigma X.Y).nodes
    · induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 he
        have h1 := congrFun (congrArg Prod.fst (congrFun hv c)) (nodeOf x)
        have h2 : Sym2.map (Sigma.mk c) (nodeOf x).1 = s((⟨c, x.1⟩ : (NodedSurface.sigma X.Y).S), ⟨c, (partner x).1⟩) := by rw [nodeOf_eq]; rfl
        exact (congrArg (glPar p.1) h2).symm.trans (h1.trans (congrArg (glPar X.center.1) h2))
    · have h3 : ∀ x : (GSp δ X.hB X.N) 0, glPar x e = 0 := fun x => by
        rw [glPar, dif_neg (by rintro ⟨z, hz⟩; exact he (hz ▸ z.2.1)), dif_neg fun h => he h.1]
      rw [h3, h3]
  have h0 : ∀ j, pairGl X.center.1 j = 0 := fun j => by
    rcases j with z | e
    · exact orbitGluing_zero _ _ _
    · rfl
  have h0' : ∀ j, pairGl p.1 j = 0 := fun j => by rw [pairGl_eq, ha, ← pairGl_eq, h0]
  refine (eq_of_glued X.center_mem hp (X.𝓕.agrees_parO X.center) hv' ha (fun z _ => dirOf_eq_iff.1 (hd z)) (c := fun _ => 0) (fun i _ => by rw [hr]) fun q _ hq' => ?_).1
  have e1 := glueAt_off (L := X.L) X.hβ (X.𝓕.agrees_parO X.center) (mem_glueDom hp) (fun j h => absurd (h0' j) h) hq'
  have e2 := glueAt_off (L := X.L) X.hβ (X.𝓕.agrees_parO X.center) (mem_glueDom X.center_mem) (fun j h => absurd (h0 j) h) hq'
  refine e1.trans (Eq.trans ?_ (congrArg (tShift 0) e2).symm)
  rw [hm' q hq', hr]
  exact Prod.ext (by simp only [tShift]; ring) rfl

end ChartData

end SFT
