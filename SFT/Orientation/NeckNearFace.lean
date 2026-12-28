import SFT.Orientation.CentreStab
import SFT.Orientation.FaceConditionsGluing
import SFT.Orientation.NeckFloorsNear
import SFT.Orientation.VariationsFaceVar

/-!
# The data at a building with two floors for all points near it

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The hypotheses of `CentreSetup.map_stack` on the building with two floors, for the coordinates `s = (unip N).trans twoFloorsE` and the stabilization `centreStab α 𝒮` of the centre, whose second conditions are the levels and the constraints of the two floors (`exists_good_centre_levels`).

* `ChartData.neckE_symm_fst`, `ChartData.neckE_symm_one`: the component `ṙ` of the directions `s⁻¹ (0, u)` is `0`, and the one of `s⁻¹ (1, 0)` is negative.
* **`ChartData.exists_centreSplit`**: the splittings by the common subspace, with the second conditions of `centreStab α 𝒮` as complement.
* **`ChartData.eventually_centreData`**: `eventually_neckData` for the change `ϖ = condDiff` of the conditions at points. This change tends to `0` at each vector and is bounded, by `tendsto_condDiff`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

namespace ChartData

set_option maxHeartbeats 1600000

/-- With two floors `l.succ` is the upper and `l.castSucc` the lower floor. -/
theorem isUpper_succ_castSucc (X : ChartData δ) (ht : X.B.top = 1) (l : Fin X.B.top) : X.isUpper l.succ = true ∧ X.isUpper l.castSucc = false :=
  ⟨decide_eq_true (Nat.succ_pos _), decide_eq_false (by have := l.2; rw [Fin.val_castSucc]; omega)⟩

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} [Fintype (endSystem δ X.hB).Γ] [∀ i, Fintype (X.floorPart.sys i).Γ] {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u}
  {ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u} {p : ∀ i, (X.floorPart.surf i).S}
  {𝒱 : DomainVar X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar} {hs : 𝒱.IsDivided X.floorPart}
  {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] {c : ConstraintCut ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₁}
  {X₂ X₃ : Type} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [CompleteSpace X₃] {c₂ : ConstraintCut (partConV 𝒜 h D₀ 𝒱 true) X₂} {c₁ : ConstraintCut (partConV 𝒜 h D₀ 𝒱 false) X₃}
  [IsEmpty (FloorNode X.B)] {hD : CutVanishes D₀ X.condPts} {ht : X.B.top = 1} {N : (KSrc X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0} {hN : ∀ q, N (N q) = 0} (hNp : ∀ q, (N q).1.1 = 0 ∧ (N q).2 = 0 ∧ SecSp.par (secO (N q)) = 0)

/-! ## 1. The component `ṙ` in the coordinates of the two floors -/

include hNp in
/-- The component `ṙ` is minus the first coordinate. -/
theorem neckE_symm_r (q : ℝ × (PartKer D₀ 𝒱 true c₂ × PartKer D₀ 𝒱 false c₁)) (l : Fin X.B.top) : (((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)).symm q).1.1 l = -q.1 := by
  let e := ((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)).symm q
  have h1 : twoFloorsE ho p hs c c₂ c₁ hD ht (e + N e) = q := ((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)).apply_symm_apply q
  have h2 : (e + N e).1.1 = e.1.1 := (congrArg (e.1.1 + ·) (hNp e).1).trans (add_zero _)
  refine (congrFun h2 l).symm.trans ((X.eq_neg_paramE ht _ l).trans (congrArg Neg.neg ?_))
  exact (twoFloorsE_fst ho p hs c c₂ c₁ hD ht (e + N e)).symm.trans (congrArg Prod.fst h1)

include hNp in
/-- **The directions of the slices** do not change the gluing parameter. -/
theorem neckE_symm_fst (u : PartKer D₀ 𝒱 true c₂ × PartKer D₀ 𝒱 false c₁) (l : Fin X.B.top) : (((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)).symm (0, u)).1.1 l = 0 :=
  (neckE_symm_r hNp _ l).trans neg_zero

include hNp in
/-- **The direction of the first coordinate** makes the gluing parameter smaller. -/
theorem neckE_symm_one (l : Fin X.B.top) : (((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)).symm (1, 0)).1.1 l < 0 := by
  rw [neckE_symm_r hNp _ l]
  exact neg_one_lt_zero

/-! ## 2. The second conditions of the centre are the levels and the constraints of the two floors -/

variable {pF : ∀ i, (X.floorPart.sys i).Γ → Prop} [∀ i, DecidablePred (pF i)] {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [∀ i, Unique {k // X.isUpper k = i}]
  {T : ∀ i, (PartSec 𝒜 h i × ({y // pF i y} → ℝ × ℝ)) ≃L[ℝ] (PartSec 𝒜 h i × K)} {R : ∀ i, FredholmOp (PartSec 𝒜 h i × K) (PartForm 𝒜 h i)}
  {b₀ : X.Srf.S → K →ₗ[ℝ] ℝ × (Fin X.N → ℝ)}
  (hRep : ∀ i v, Reps 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2) ((endSplit (pF i)).symm (0, ((T i).symm v).2), ((T i).symm v).1)
    fun z => sev (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (Nat.le_succ 2) 0 z v.1 + b₀ (X.floorPart.val i z) v.2)
  {α : (PartSec 𝒜 h true × PartSec 𝒜 h false) ≃L[ℝ] FreeSec 𝒜 h}
  (hα : ∀ (w : ∀ i, PartSec 𝒜 h i) i z, sev (isMatched_mapBundle 𝒜 h.free) (le_rfl.trans (Nat.le_succ 2)) 0 (X.floorPart.val i z) (α (w true, w false)) = sev (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (Nat.le_succ 2) 0 z (w i))

variable (α b₀) in
/-- The field at the centre of a pair of sections on the floors with the constants `k`. -/
def centreField (m : (PartSec 𝒜 h false × PartSec 𝒜 h true) × K) (x : X.Srf.S) : ℝ × (Fin X.N → ℝ) :=
  sev (isMatched_mapBundle 𝒜 h.free) (le_rfl.trans (Nat.le_succ 2)) 0 x (α (m.1.2, m.1.1)) + b₀ x m.2

include hRep hα in
/-- On each floor this is the field of the section of the floor. -/
theorem reps_centreField (m : (PartSec 𝒜 h false × PartSec 𝒜 h true) × K) (i : Bool) :
    Reps 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2) (partElt (fun i => (T i).symm) i (twoPart m i)) fun z => centreField b₀ α m (X.floorPart.val i z) := fun z hz => by
  refine (hRep i (twoPart m i) z hz).trans ?_
  refine congrArg₂ (· + ·) (hα (fun i => (twoPart m i).1) i z).symm ?_
  cases i <;> rfl

include hRep hα in
/-- The level of a floor is the level of this field. -/
theorem partLevK_centreField (m : (PartSec 𝒜 h false × PartSec 𝒜 h true) × K) {i : Bool} {k : Fin (X.B.top + 1)} (hk : X.isUpper k = i) : partLevK D₀ T i (twoPart m i) = X.floorLev.lvl (centreField b₀ α m) k := by
  have e : (default : {k // X.isUpper k = i}) = ⟨k, hk⟩ := (Unique.eq_default _).symm
  rw [partLevK_apply, (reps_centreField hRep hα m i).lev, e]
  exact FloorLevels.restr_lvl X.floorLev X.mem_floorPart (centreField b₀ α m) i ⟨k, hk⟩

include hRep hα in
/-- The constraints of a floor are the constraints of this field. -/
theorem partE_centreField (m : (PartSec 𝒜 h false × PartSec 𝒜 h true) × K) (i : Bool) (z : {z : X.K.pts // X.isUpper (X.floorLev.fl z.1) = i}) : partE D₀ 𝒱 T i (0, twoPart m i) z = (X.pointCon 𝒜).conF (centreField b₀ α m) z.1 := by
  have h1 : partE D₀ 𝒱 T i (0, twoPart m i) = (X.partCon 𝒜 i).conF fun z => centreField b₀ α m (X.floorPart.val i z) := (partE_zero i _).trans ((reps_centreField hRep hα m i).con (X.partCon 𝒜 i))
  exact (congrFun h1 z).trans (PointCon.restr_conF X.mem_floorPart (X.pointCon 𝒜) (centreField b₀ α m) i z)

variable {A₀ W ι : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [CompleteSpace A₀] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [CompleteSpace W] [Fintype ι]
  {𝒮 : Stab (K × FreeSec 𝒜 h) (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) A₀ (W × ((ℝ × ℝ) × (PartCond X true × PartCond X false)))} {z₀ : ι → X.Srf.S} {gc : ι → ℝ × (Fin X.N → ℝ) →L[ℝ] W × ((ℝ × ℝ) × (PartCond X true × PartCond X false))}
  (hπ : ∀ k ξ, 𝒮.π (k, ξ) = ∑ i, gc i (sev (isMatched_mapBundle 𝒜 h.free) (le_rfl.trans (Nat.le_succ 2)) 0 (z₀ i) ξ + b₀ (z₀ i) k))
  {ju j : Fin (X.B.top + 1)} (hju : X.isUpper ju = true) (hj : X.isUpper j = false) (hgc : ∀ η : X.Srf.S → ℝ × (Fin X.N → ℝ), (∑ i, gc i (η (z₀ i))).2 = X.centCond 𝒜 ju j X.upperPt η)

include hRep hα hπ hju hj hgc in
/-- **The second conditions of `centreStab α 𝒮`** are the levels and the constraints of the two floors. -/
theorem centreStab_snd (m : (PartSec 𝒜 h false × PartSec 𝒜 h true) × K) : ((centreStab α 𝒮).π m).2 = (neckLevels (D₀ := D₀) T m, conE (partE D₀ 𝒱 T true) (partE D₀ 𝒱 T false) m) := by
  refine (congrArg Prod.snd (centreStab_of_values hπ m (F := fun i => centreField b₀ α m (z₀ i)) fun _ => rfl)).trans ((hgc _).trans ?_)
  exact (Prod.ext (Prod.ext (partLevK_centreField hRep hα m hju) (partLevK_centreField hRep hα m hj)) (Prod.ext (funext fun z => partE_centreField hRep hα m true z) (funext fun z => partE_centreField hRep hα m false z))).symm

variable {B₂ : (𝒱.partV X.floorPart true × ({x // ¬pF true x} → ℝ × ℝ)) →L[ℝ] PartForm 𝒜 h true} {B₁ : (𝒱.partV X.floorPart false × ({x // ¬pF false x} → ℝ × ℝ)) →L[ℝ] PartForm 𝒜 h false}
  (s₂ : ShiftSplit ((partCut T true c₂).op B₂ (R true)) ℝ (PartKer D₀ 𝒱 true c₂)) (s₁ : ShiftSplit ((partCut T false c₁).op B₁ (R false)) ℝ (PartKer D₀ 𝒱 false c₁))
  (hs₂ : ∀ x, s₂.toE x = (((partSplit ho p hs true c₂).toE x).1 default, ((partSplit ho p hs true c₂).toE x).2)) (hs₁ : ∀ x, s₁.toE x = (((partSplit ho p hs false c₁).toE x).1 default, ((partSplit ho p hs false c₁).toE x).2))
  (hT0 : ∀ i v, (T i).symm (v, 0) = (v, 0))

include hs₂ hs₁ hT0 hRep hα hπ hju hj hgc in
/-- **The splittings by the common subspace with the conditions of the centre.** The complement in the sections of the floors is given by the second conditions of `centreStab α 𝒮`. -/
theorem exists_centreSplit {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] (s : E' ≃L[ℝ] (ℝ × (PartKer D₀ 𝒱 true c₂ × PartKer D₀ 𝒱 false c₁))) :
    ∃ (d : ℕ) (𝔰 : SliceSplit s₂ s₁ s (LinearMap.ker ((neckLevels (D₀ := D₀) T).prod (conE (partE D₀ 𝒱 T true) (partE D₀ 𝒱 T false))).toLinearMap) (Fin d → ℝ)), ∀ m, ((centreStab α 𝒮).π m).2 = (𝔰.e' m).2 := by
  have key := exists_sliceSplit s₂ s₁ s (neckLevels (D₀ := D₀) T) (neckLevels_eq (ho := ho) (p := p) (hs := hs) s₂ s₁ hs₂ hs₁) (surjective_neckLevels (D₀ := D₀) (𝒱 := 𝒱) hT0)
  exact key.imp fun d => Exists.imp fun 𝔰 h1 m => (centreStab_snd hRep hα hπ hju hj hgc m).trans (h1 m).symm

/-! ## 3. The points near the building -/

/-- **The change `condDiff` of the conditions at points** tends to `0` at each vector and is bounded, for points `v_i → 0` near the building. -/
theorem _root_.SFT.CentreSetup.tendsto_condDiff_incl {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰)
    {G W ι : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι] {z₀ : ι → X.Srf.S} (hz₀ : ∀ i, z₀ i ∉ (endSystem δ X.hB).pts) (g : ι → ℝ × (Fin X.N → ℝ) →L[ℝ] W) (j₀ : G →L[ℝ] (KSrc X 𝒜 h) 0)
    {I : Type*} {l : Filter I} {v : I → (KSrc X 𝒜 h) 2} (hv : Tendsto v l (𝓝 0)) (hvr : ∀ᶠ i in l, (KSrc X 𝒜 h).incl 1 (v i) ∈ rayPts (trU Fch.r)) :
    (∀ x, Tendsto (fun i => CentreSetup.condDiff Fch z₀ g j₀ ((KSrc X 𝒜 h).incl 1 (v i)) x) l (𝓝 0)) ∧ ∃ M : ℝ, ∀ᶠ i in l, ‖CentreSetup.condDiff Fch z₀ g j₀ ((KSrc X 𝒜 h).incl 1 (v i))‖ ≤ M := by
  have hv1 : Tendsto (fun i => (KSrc X 𝒜 h).incl 1 (v i)) l (𝓝 0) := by
    have := (((KSrc X 𝒜 h).incl 1).continuous.tendsto 0).comp hv
    rwa [map_zero] at this
  exact tendsto_condDiff Fch (fun i hi => hz₀ i ((mem_pts_iff X.hB).2 (Or.inl hi))) g j₀ hv1 (hvr.mono fun _ hi => hi.1)

variable [DecidableEq (Pr X.B)] {C : SecCoord X 𝒜 h} (hNd : ∀ q, ∀ y ∉ (endSystem δ X.hB).pts, dTot C (kcen X 𝒜 h) y q = fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y (X.lamOp 𝒜 h (q + N q)).2)
  (hR : ∀ i v, (floorExt 𝒜 (X.floorPart.restr_map h i) (X.floorPart.restr_ends ho i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (pF i)).1 ((T i).symm v) = (R i).1 v)
  (hpF : ∀ i (y : (X.floorPart.sys i).Γ), pF i y ↔ X.floorPart.val i y.1 ∉ X.B.neg ∪ X.B.pos) (ζK : K ≃L[ℝ] (IfacePair X.B → ℝ × ℝ))
  (hζ₂ : ∀ v z (y : {y // pF true y}), X.floorPart.val true y.1.1 = z.1.2 → ζK v.2 z = ((((T true).symm v).2 y).1, (((T true).symm v).2 y).2 * (X.floorPart.choice D₀ true y.1).A))
  (hζ₁ : ∀ v z (y : {y // pF false y}), X.floorPart.val false y.1.1 = z.1.1 → ζK v.2 z = ((((T false).symm v).2 y).1, (((T false).symm v).2 y).2 * (X.floorPart.choice D₀ false y.1).A))
  {Fc : FibreChange C} {D : X.CRData} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰) {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (D₁ : X.FormData) (𝔅 : BuildingNecks C f (trU Fch.r)) (h0 : (0 : (KSrc X 𝒜 h) 0) ∈ trU Fch.r)
  (hf : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trU Fch.r) fun q => f (kcen X 𝒜 h + q)) (hfs : ∀ p ∈ Fch.r.retract, f p = Fc.A (C.fwd (inclK p)) (D.s (C.fwd (inclK p))))
  {T₀ L₀ : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (hT₀ : T₀.1 = Fch.floorOp (cxData D₁ 𝒜) f 0) (hL₀ : L₀.1 = dShift f Fch.r Fch.𝓜 0)
  {𝒢 N₀ : Type} [NormedAddCommGroup 𝒢] [NormedSpace ℝ 𝒢] [CompleteSpace 𝒢] [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] [FiniteDimensional ℝ N₀] [CompleteSpace N₀]
  (𝔰 : SliceSplit s₂ s₁ ((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)) 𝒢 N₀) (hB : ∀ m, ((centreStab α 𝒮).π m).2 = (𝔰.e' m).2) (h𝒮 : (centreStab α 𝒮).Good (matchOp (R false) (R true)))
  (hz₀ : ∀ i, z₀ i ∉ (endSystem δ X.hB).pts)

set_option maxHeartbeats 6400000 in
-- the statement contains the spaces of sections and forms of both floors with all their instances
include hs₂ hs₁ hNp hNd hR hpF hζ₂ hζ₁ h0 hf hfs hT₀ hL₀ hB hz₀ in
/-- **The path near a building with two floors, for the conditions of the centre.** Let `v_i → 0` be smooth points with positive gluing parameters. Finally, with the change `ϖ = condDiff` of the conditions at the points `z₀` along the common subspace, the stabilization `centreStab α 𝒮` is good at the building with the same readings,
and the transport along the path to the operator at `v_i` is the one through it. This path and the path to the linearization in the chart differ by compact operators. -/
theorem eventually_centreData {I : Type*} {l : Filter I} {v : I → (KSrc X 𝒜 h) 2} (hv : Tendsto v l (𝓝 0)) (hvs : ∀ᶠ i in l, (KSrc X 𝒜 h).toBase 2 (v i) ∈ (KSrc X 𝒜 h).smooth) (hvr : ∀ᶠ i in l, (KSrc X 𝒜 h).incl 1 (v i) ∈ rayPts (trU Fch.r)) :
    ∀ᶠ i in l, ∀ ϖ : 𝒢 →L[ℝ] W, ϖ = CentreSetup.condDiff Fch z₀ (fun i => .fst ℝ W _ ∘L gc i) ((((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)).symm : (ℝ × (PartKer D₀ 𝒱 true c₂ × PartKer D₀ 𝒱 false c₁)) →L[ℝ] (KSrc X 𝒜 h) 0) ∘L (.inr ℝ ℝ (PartKer D₀ 𝒱 true c₂ × PartKer D₀ 𝒱 false c₁)) ∘L 𝔰.y) ((KSrc X 𝒜 h).incl 1 (v i)) →
      ∃ h₁ : ((centreStab α 𝒮).addK 𝔰.e' ϖ).Good (matchOp (R false) (R true)), (∀ o, Stab.read h₁ o = Stab.read h𝒮 o) ∧
      ∃ (P : C(unitInterval, FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0))) (k : ((((centreStab α 𝒮).addK 𝔰.e' ϖ).cutK 𝔰.e' (valE (twoFloorsF 𝒜 h))).extK 𝔰.e).Good T₀), GoodAlong T₀ P ((((centreStab α 𝒮).addK 𝔰.e' ϖ).cutK 𝔰.e' (valE (twoFloorsF 𝒜 h))).extK 𝔰.e) k ∧
        (P 1).1 = Fch.floorOp (cxData D₁ 𝒜) f ((KSrc X 𝒜 h).incl 1 (v i)) ∧
        ∀ M : C(unitInterval, FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)), (∀ t : unitInterval, (M t).1 = 𝔅.path L₀.1 ((KSrc X 𝒜 h).incl 1 (v i)) (dShift f Fch.r Fch.𝓜 ((KSrc X 𝒜 h).incl 1 (v i))) t) → ∀ t, IsCompactOperator fun x => (P t).1 x - (M t).1 x := by
  let j₀ := (((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)).symm : (ℝ × (PartKer D₀ 𝒱 true c₂ × PartKer D₀ 𝒱 false c₁)) →L[ℝ] (KSrc X 𝒜 h) 0) ∘L (.inr ℝ ℝ (PartKer D₀ 𝒱 true c₂ × PartKer D₀ 𝒱 false c₁)) ∘L 𝔰.y
  let ϖ : I → 𝒢 →L[ℝ] W := fun i => CentreSetup.condDiff Fch z₀ (fun i => .fst ℝ W _ ∘L gc i) j₀ ((KSrc X 𝒜 h).incl 1 (v i))
  have k : (∀ x, Tendsto (fun i => ϖ i x) l (𝓝 0)) ∧ ∃ M : ℝ, ∀ᶠ i in l, ‖ϖ i‖ ≤ M := CentreSetup.tendsto_condDiff_incl Fch hz₀ _ j₀ hv hvr
  obtain ⟨a, Mb, b⟩ := k
  have key := eventually_neckData (𝒮 := centreStab α 𝒮) (ϖ := ϖ) (Mb := Mb) s₂ s₁ hs₂ hs₁ hNp hNd hR hpF ζK hζ₂ hζ₁ Fch D₁ 𝔅 h0 hf hfs hT₀ hL₀ 𝔰 h𝒮 hB hv hvs hvr a b
  refine key.mono fun i hi ϖ' hϖ => ?_
  have e : ϖ' = ϖ i := hϖ
  clear_value ϖ
  subst e
  exact hi

end ChartData

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["neckE_symm_r", "neckE_symm_fst", "neckE_symm_one", "centreField", "reps_centreField", "partLevK_centreField", "partE_centreField", "centreStab_snd", "exists_centreSplit", "eventually_centreData"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
