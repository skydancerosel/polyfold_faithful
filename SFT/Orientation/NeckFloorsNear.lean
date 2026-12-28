import SFT.Orientation.NeckSlices
import SFT.Orientation.NeckFaceInput

/-!
# The value of the gluing map at a building with two floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.4–6.6.

`IsGluing.exists_map_near_addK` for a chart centred at a building with two floors. The hypotheses on the building and on the path near it are proved here; those on the glued surface remain.

* `FaceChart.isCompact_corr`, `BuildingNecks.isCompact_path_sub`: the path to the operator with the values of the Cauchy–Riemann section and the path to the linearization in the chart differ by compact operators.
* **`ChartData.eventually_neckData`**: for points `v_i → 0` and changes `ϖ_i → 0` of the conditions at points, finally the changed stabilization is good at the building, with the same readings, and the transport along the path is the one through it.
* **`ChartData.map_floors_near`**: the value of the gluing map on the orientations of the two floors.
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

/-! ## 1. The two paths -/

section Paths

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}
  {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰) (D₁ : X.FormData) {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0}
  (hf : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trU Fch.r) fun q => f (kcen X 𝒜 h + q))

include hf in
/-- **The added term is compact** at a smooth point. -/
theorem FaceChart.isCompact_corr {v : (KSrc X 𝒜 h) 2} (hv : (KSrc X 𝒜 h).toBase 2 v ∈ trU Fch.r) (hs : (KSrc X 𝒜 h).toBase 2 v ∈ (KSrc X 𝒜 h).smooth) :
    IsCompactOperator ((Fch.fibRead D₁).corr ((KSrc X 𝒜 h).incl 1 v) (f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 ((KSrc X 𝒜 h).incl 1 v)))) := by
  let F₀ := (mapBundle 𝒜 h).sp 2 le_rfl
  let g : (KSrc X 𝒜 h) 0 → F₀ 0 := fun q => f (kcen X 𝒜 h + q)
  let η : F₀ 2 := levelMap (E := KSrc X 𝒜 h) (F := F₀) g 2 v
  have g0 : IsSc0 (KSrc X 𝒜 h) F₀ (trU Fch.r) g := hf.isSc1.isSc0
  have e : F₀.toBase 2 η = g ((KSrc X 𝒜 h).toBase 1 ((KSrc X 𝒜 h).incl 1 v)) := g0.toBase_levelMap hv
  have s : F₀.toBase 2 η ∈ F₀.smooth := by rw [e]; exact hf.mem_smooth hv hs
  have k := (Fch.fibRead D₁).collCpt_corr (l := (⊤ : Filter Unit)) (x := fun _ => (KSrc X 𝒜 h).incl 1 v) (η := fun _ => η) tendsto_const_nhds (Eventually.of_forall fun _ => hv) hv tendsto_const_nhds (Eventually.of_forall fun _ => s)
  have k' := k.isCompact.exists.choose_spec
  rw [e] at k'
  exact k'

include hf in
/-- **The two paths differ by compact operators**: the one to the operator with the values of the Cauchy–Riemann section and the one to the linearization in the chart. -/
theorem _root_.SFT.Filler.BuildingNecks.isCompact_path_sub [DecidableEq (Pr X.B)] (𝔅 : BuildingNecks C f (trU Fch.r)) (h0 : (0 : (KSrc X 𝒜 h) 0) ∈ trU Fch.r)
    {T L : (KSrc X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (hT : T = Fch.floorOp D₁ f 0) (hL : L = dShift f Fch.r Fch.𝓜 0) {v : (KSrc X 𝒜 h) 2} (hv : (KSrc X 𝒜 h).toBase 2 v ∈ trU Fch.r) (hs : (KSrc X 𝒜 h).toBase 2 v ∈ (KSrc X 𝒜 h).smooth) (t : ℝ) :
    IsCompactOperator fun x => 𝔅.path T ((KSrc X 𝒜 h).incl 1 v) (Fch.floorOp D₁ f ((KSrc X 𝒜 h).incl 1 v)) t x - 𝔅.path L ((KSrc X 𝒜 h).incl 1 v) (dShift f Fch.r Fch.𝓜 ((KSrc X 𝒜 h).incl 1 v)) t x := by
  have z2 : (KSrc X 𝒜 h).toBase 2 0 = 0 := map_zero _
  have k₀ := Fch.isCompact_corr D₁ hf (v := 0) (by rw [z2]; exact h0) (by rw [z2]; exact (ScScale.mem_smooth_iff _).2 fun m => ⟨0, map_zero _⟩)
  rw [map_zero] at k₀
  have k₁ := Fch.isCompact_corr D₁ hf hv hs
  have e₀ : L = T - (Fch.fibRead D₁).corr 0 (f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 0)) := by rw [hT, hL]; exact (add_sub_cancel_right _ _).symm
  have e₁ : dShift f Fch.r Fch.𝓜 ((KSrc X 𝒜 h).incl 1 v) = Fch.floorOp D₁ f ((KSrc X 𝒜 h).incl 1 v) - (Fch.fibRead D₁).corr ((KSrc X 𝒜 h).incl 1 v) (f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 ((KSrc X 𝒜 h).incl 1 v))) := (add_sub_cancel_right _ _).symm
  rw [e₀, e₁, 𝔅.path_sub]
  have k := (k₀.smul (1 - t)).add (k₁.smul t)
  refine Eq.mpr (congrArg IsCompactOperator (funext fun x => ?_)) k
  exact sub_sub_cancel _ _

set_option maxHeartbeats 1600000 in
include hf in
/-- `BuildingNecks.eventually_goodAlong_addK` with the path as a variable `P`; it ends at the operator with the values of the Cauchy–Riemann section, and differs by compact operators from the path to the linearization in the chart. -/
theorem _root_.SFT.Filler.BuildingNecks.eventually_exists_path [DecidableEq (Pr X.B)] (𝔅 : BuildingNecks C f (trU Fch.r)) (h0 : (0 : (KSrc X 𝒜 h) 0) ∈ trU Fch.r)
    {T L : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (hT : T.1 = Fch.floorOp D₁ f 0) (hL : L.1 = dShift f Fch.r Fch.𝓜 0)
    {E' F' G A₀ K N N' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [CompleteSpace A₀] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N'] [CompleteSpace N']
    {T' : FredholmOp E' F'} {e : (KSrc X 𝒜 h) 0 ≃L[ℝ] (G × N)} {e' : E' ≃L[ℝ] (G × N')} {θ : ((mapBundle 𝒜 h).sp 2 le_rfl) 0 ≃L[ℝ] F'} (hTT : ∀ x, T'.1 (e'.symm (x, 0)) = θ (T.1 (e.symm (x, 0))))
    {𝒮 : Stab E' F' A₀ (K × N')} (h𝒮 : 𝒮.Good T') (hB : ∀ v, (𝒮.π v).2 = (e' v).2)
    {I : Type*} {l : Filter I} {v : I → (KSrc X 𝒜 h) 2} (hv : Tendsto v l (𝓝 0)) (hvs : ∀ᶠ i in l, (KSrc X 𝒜 h).toBase 2 (v i) ∈ (KSrc X 𝒜 h).smooth) (hvr : ∀ᶠ i in l, (KSrc X 𝒜 h).incl 1 (v i) ∈ rayPts (trU Fch.r)) {ϖ : I → G →L[ℝ] K} (hϖ : ∀ x, Tendsto (fun i => ϖ i x) l (𝓝 0)) {M : ℝ} (hM : ∀ᶠ i in l, ‖ϖ i‖ ≤ M) :
    ∀ᶠ i in l, ∃ h₁ : (𝒮.addK e' (ϖ i)).Good T', (∀ o, Stab.read h₁ o = Stab.read h𝒮 o) ∧
      ∃ (P : C(unitInterval, FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0))) (k : (((𝒮.addK e' (ϖ i)).cutK e' θ).extK e).Good T), GoodAlong T P (((𝒮.addK e' (ϖ i)).cutK e' θ).extK e) k ∧
        (P 1).1 = Fch.floorOp D₁ f ((KSrc X 𝒜 h).incl 1 (v i)) ∧
        ∀ M : C(unitInterval, FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)), (∀ t : unitInterval, (M t).1 = 𝔅.path L.1 ((KSrc X 𝒜 h).incl 1 (v i)) (dShift f Fch.r Fch.𝓜 ((KSrc X 𝒜 h).incl 1 (v i))) t) → ∀ t, IsCompactOperator fun x => (P t).1 x - (M t).1 x := by
  filter_upwards [𝔅.eventually_goodAlong_addK Fch D₁ h0 hf hT hTT h𝒮 (ContinuousLinearEquiv.refl ℝ _) hB hv hvs hvr hϖ hM, hvs, hvr] with i ⟨h₁, a, k, hF, b⟩ d e
  refine ⟨h₁, a, _, k, b, ?_, fun M hM t => ?_⟩
  · change 𝔅.path _ _ _ ((1 : unitInterval) : ℝ) = _
    rw [Set.Icc.coe_one, 𝔅.path_one]
  · have key := 𝔅.isCompact_path_sub Fch D₁ hf h0 hT hL (v := v i) e.1 d (t : ℝ)
    rw [← hM t] at key
    exact key

end Paths

/-! ## 2. The value of the gluing map -/

namespace ChartData

set_option maxHeartbeats 1600000

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} [Fintype (endSystem δ X.hB).Γ] [∀ i, Fintype (X.floorPart.sys i).Γ] {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u}
  {ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u} {p : ∀ i, (X.floorPart.surf i).S}
  {𝒱 : DomainVar X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar} {hs : 𝒱.IsDivided X.floorPart}
  {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] {c : ConstraintCut ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₁}
  {X₂ X₃ : Type} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [CompleteSpace X₃] {c₂ : ConstraintCut (partConV 𝒜 h D₀ 𝒱 true) X₂} {c₁ : ConstraintCut (partConV 𝒜 h D₀ 𝒱 false) X₃}
  {pF : ∀ i, (X.floorPart.sys i).Γ → Prop} [∀ i, DecidablePred (pF i)] {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [∀ i, Unique {k // X.isUpper k = i}] [IsEmpty (FloorNode X.B)]
  -- the sections of the parts with the constants in `K`, and the operators in these variables
  {T : ∀ i, (PartSec 𝒜 h i × ({y // pF i y} → ℝ × ℝ)) ≃L[ℝ] (PartSec 𝒜 h i × K)} {R : ∀ i, FredholmOp (PartSec 𝒜 h i × K) (PartForm 𝒜 h i)}

variable {B₂ : (𝒱.partV X.floorPart true × ({x // ¬pF true x} → ℝ × ℝ)) →L[ℝ] PartForm 𝒜 h true} {B₁ : (𝒱.partV X.floorPart false × ({x // ¬pF false x} → ℝ × ℝ)) →L[ℝ] PartForm 𝒜 h false}
  (s₂ : ShiftSplit ((partCut T true c₂).op B₂ (R true)) ℝ (PartKer D₀ 𝒱 true c₂)) (s₁ : ShiftSplit ((partCut T false c₁).op B₁ (R false)) ℝ (PartKer D₀ 𝒱 false c₁))
  (hs₂ : ∀ x, s₂.toE x = (((partSplit ho p hs true c₂).toE x).1 default, ((partSplit ho p hs true c₂).toE x).2)) (hs₁ : ∀ x, s₁.toE x = (((partSplit ho p hs false c₁).toE x).1 default, ((partSplit ho p hs false c₁).toE x).2))


variable (X) in
/-- The space of the constraints on a part. -/
abbrev PartCond (i : Bool) : Type := ∀ z : {z : X.K.pts // X.isUpper (X.floorLev.fl z.1) = i}, RN (X.K.type z.1).d × (Fin (levN X z.1) → ℝ)

section Near

variable [DecidableEq (Pr X.B)] {hD : CutVanishes D₀ X.condPts} {ht : X.B.top = 1} {N : (KSrc X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0} {hN : ∀ q, N (N q) = 0} (hNp : ∀ q, (N q).1.1 = 0 ∧ (N q).2 = 0 ∧ SecSp.par (secO (N q)) = 0)
  {C : SecCoord X 𝒜 h} (hNd : ∀ q, ∀ y ∉ (endSystem δ X.hB).pts, dTot C (kcen X 𝒜 h) y q = fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y (X.lamOp 𝒜 h (q + N q)).2)
  (hR : ∀ i v, (floorExt 𝒜 (X.floorPart.restr_map h i) (X.floorPart.restr_ends ho i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (pF i)).1 ((T i).symm v) = (R i).1 v)
  (hpF : ∀ i (y : (X.floorPart.sys i).Γ), pF i y ↔ X.floorPart.val i y.1 ∉ X.B.neg ∪ X.B.pos) (ζK : K ≃L[ℝ] (IfacePair X.B → ℝ × ℝ))
  (hζ₂ : ∀ v z (y : {y // pF true y}), X.floorPart.val true y.1.1 = z.1.2 → ζK v.2 z = ((((T true).symm v).2 y).1, (((T true).symm v).2 y).2 * (X.floorPart.choice D₀ true y.1).A))
  (hζ₁ : ∀ v z (y : {y // pF false y}), X.floorPart.val false y.1.1 = z.1.1 → ζK v.2 z = ((((T false).symm v).2 y).1, (((T false).symm v).2 y).2 * (X.floorPart.choice D₀ false y.1).A))

  (hT0 : ∀ i v, (T i).symm (v, 0) = (v, 0))
  {Fc : FibreChange C} {D : X.CRData} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰) {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (D₁ : X.FormData) (𝔅 : BuildingNecks C f (trU Fch.r)) (h0 : (0 : (KSrc X 𝒜 h) 0) ∈ trU Fch.r)
  (hf : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trU Fch.r) fun q => f (kcen X 𝒜 h + q)) (hfs : ∀ p ∈ Fch.r.retract, f p = Fc.A (C.fwd (inclK p)) (D.s (C.fwd (inclK p))))
  {T₀ L₀ : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (hT₀ : T₀.1 = Fch.floorOp (cxData D₁ 𝒜) f 0) (hL₀ : L₀.1 = dShift f Fch.r Fch.𝓜 0)
  -- the splitting, and the stabilization at the building
  {𝒢 N₀ C₀ W : Type} [NormedAddCommGroup 𝒢] [NormedSpace ℝ 𝒢] [CompleteSpace 𝒢] [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] [FiniteDimensional ℝ N₀] [CompleteSpace N₀] [NormedAddCommGroup C₀] [NormedSpace ℝ C₀] [FiniteDimensional ℝ C₀] [CompleteSpace C₀] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [CompleteSpace W]
  (𝔰 : SliceSplit s₂ s₁ ((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)) 𝒢 N₀) {𝒮 : Stab ((PartSec 𝒜 h false × PartSec 𝒜 h true) × K) (PartForm 𝒜 h false × PartForm 𝒜 h true) C₀ (W × ((ℝ × ℝ) × (PartCond X true × PartCond X false)))}
  (h𝒮 : 𝒮.Good (matchOp (R false) (R true))) (hB : ∀ m, (𝒮.π m).2 = (𝔰.e' m).2)

include hs₂ hs₁ hNp hNd hR hpF hζ₂ hζ₁ hf hfs hT₀ in
/-- The operators agree on the common subspace. -/
theorem matchOp_common {y : PartKer D₀ 𝒱 true c₂ × PartKer D₀ 𝒱 false c₁} (hy : IsCommon s₂ s₁ 0 0 y) :
    (matchOp (R false) (R true)).1 (twoSec s₂ s₁ 0 0 y) = valE (twoFloorsF 𝒜 h) (T₀.1 (((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)).symm (0, y))) :=
  (floorOp_common s₂ s₁ hs₂ hs₁ hNp hNd hR hpF ζK hζ₂ hζ₁ Fch D₁ hf hfs hy).trans (congrArg (fun L : (KSrc X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0 => valE (twoFloorsF 𝒜 h) (L (((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)).symm (0, y)))) hT₀.symm)

include hs₂ hs₁ hNp hNd hR hpF hζ₂ hζ₁ h0 hf hfs hT₀ hL₀ hB in
/-- **The path near a building with two floors.** Let `v_i → 0` be smooth points with positive gluing parameters and `ϖ_i` bounded changes of the conditions at points, which tend to `0` at each vector. Finally the changed stabilization is good at the building, with the same readings, and the transport along the path to the operator at `v_i` is the one
through it. This path and the path to the linearization in the chart differ by compact operators. -/
theorem eventually_neckData {I : Type*} {l : Filter I} {v : I → (KSrc X 𝒜 h) 2} (hv : Tendsto v l (𝓝 0)) (hvs : ∀ᶠ i in l, (KSrc X 𝒜 h).toBase 2 (v i) ∈ (KSrc X 𝒜 h).smooth) (hvr : ∀ᶠ i in l, (KSrc X 𝒜 h).incl 1 (v i) ∈ rayPts (trU Fch.r)) {ϖ : I → 𝒢 →L[ℝ] W} (hϖ : ∀ x, Tendsto (fun i => ϖ i x) l (𝓝 0)) {Mb : ℝ} (hMb : ∀ᶠ i in l, ‖ϖ i‖ ≤ Mb) :
    ∀ᶠ i in l, ∃ h₁ : (𝒮.addK 𝔰.e' (ϖ i)).Good (matchOp (R false) (R true)), (∀ o, Stab.read h₁ o = Stab.read h𝒮 o) ∧
      ∃ (P : C(unitInterval, FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0))) (k : (((𝒮.addK 𝔰.e' (ϖ i)).cutK 𝔰.e' (valE (twoFloorsF 𝒜 h))).extK 𝔰.e).Good T₀), GoodAlong T₀ P (((𝒮.addK 𝔰.e' (ϖ i)).cutK 𝔰.e' (valE (twoFloorsF 𝒜 h))).extK 𝔰.e) k ∧
        (P 1).1 = Fch.floorOp (cxData D₁ 𝒜) f ((KSrc X 𝒜 h).incl 1 (v i)) ∧
        ∀ M : C(unitInterval, FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)), (∀ t : unitInterval, (M t).1 = 𝔅.path L₀.1 ((KSrc X 𝒜 h).incl 1 (v i)) (dShift f Fch.r Fch.𝓜 ((KSrc X 𝒜 h).incl 1 (v i))) t) → ∀ t, IsCompactOperator fun x => (P t).1 x - (M t).1 x := by
  have hTT : ∀ x, (matchOp (R false) (R true)).1 (𝔰.e'.symm (x, 0)) = valE (twoFloorsF 𝒜 h) (T₀.1 (𝔰.e.symm (x, 0))) := fun x =>
    ((congrArg (matchOp (R false) (R true)).1 (𝔰.e'_eq x)).trans (matchOp_common s₂ s₁ hs₂ hs₁ hNp hNd hR hpF ζK hζ₂ hζ₁ Fch D₁ hf hfs hT₀ (𝔰.common x))).trans (congrArg (fun q => valE (twoFloorsF 𝒜 h) (T₀.1 q)) (𝔰.e_eq x).symm)
  exact 𝔅.eventually_exists_path Fch (cxData D₁ 𝒜) hf h0 hT₀ hL₀ hTT h𝒮 hB hv hvs hvr hϖ hMb

variable {G H' G₀ H₀ V' N' X' X₀ L' R₀ R' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H'] [NormedSpace ℝ H'] [CompleteSpace H']
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N']
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [NormedAddCommGroup R₀] [NormedSpace ℝ R₀] [CompleteSpace R₀] [NormedAddCommGroup R'] [NormedSpace ℝ R'] [CompleteSpace R']
  {G₁ H₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [CompleteSpace G₁] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [CompleteSpace H₁]
  {S : FredholmOp G H'} {Φ : FredholmOp G₀ H₀} {e' : (V' × G) →L[ℝ] N'} {c' : ConstraintCut e' X'} {D' : FredholmOp X₀ H'} {Df : FredholmOp R₀ R'} {A : (KSrc X 𝒜 h) 0 ≃L[ℝ] (R₀ × G₀)} {Γ : ((mapBundle 𝒜 h).sp 2 le_rfl) 0 ≃L[ℝ] (R' × H₀)} {Θ : X' ≃L[ℝ] X₀} {a : R₀ ≃L[ℝ] L'} {g : R' ≃L[ℝ] H'}
  {lev : X₀ →L[ℝ] ℝ} {w : X₀ × G₀} {d : ShiftSplit D' ℝ L'}

include hs₂ hs₁ hNp hNd hR hpF hζ₂ hζ₁ hf hfs hT₀ hB in
/-- **The value of the gluing map on the orientations of the two floors**, at one point of the chart near the building. The path `P`, the change `ϖ` of the conditions and their properties `h₁`, `hϖ`, `hP`, `hM` are given by `eventually_neckData`, with `L_q` the operator at the point near the building. The other hypotheses concern the glued surface: the operator `S₀` of the glued map in the chart (`hN`, `hs`),
the forms and the conditions of its stabilization `𝒮₀` (`hc`, `hπK`, `hπL`, `hπN`), and the reading of the orientation (`hr`). -/
theorem map_floors_near {M : PathNear A Γ L₀ (SFT.Orientation.prodOp Df Φ)} {δN : (PartCond X true × PartCond X false) ≃L[ℝ] N'} (h₀ : IsIso Φ)
    {P : C(unitInterval, FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0))} (hM : ∀ t, IsCompactOperator fun x => (P t).1 x - (M.path t).1 x) {Lq : (KSrc X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (hP1 : (P 1).1 = Lq)
    {ϖ : 𝒢 →L[ℝ] W} (h₁ : (𝒮.addK 𝔰.e' ϖ).Good (matchOp (R false) (R true))) (hϖ : ∀ o, Stab.read h₁ o = Stab.read h𝒮 o) {k : (((𝒮.addK 𝔰.e' ϖ).cutK 𝔰.e' (valE (twoFloorsF 𝒜 h))).extK 𝔰.e).Good T₀} (hP : GoodAlong T₀ P (((𝒮.addK 𝔰.e' ϖ).cutK 𝔰.e' (valE (twoFloorsF 𝒜 h))).extK 𝔰.e) k)
    {S₀ : FredholmOp G₁ H₁} {𝔞 : G₁ ≃L[ℝ] G} {𝔤 : H₁ ≃L[ℝ] H'} (hN' : SFT.Orientation.Near 𝔞 𝔤 S₀ S)
    (hs' : ∀ y, IsCommon s₂ s₁ 0 0 y → ∀ z, 𝔞 z = gluedSec d ((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)) c' A Θ a y →
      𝔤 (S₀.1 z) = g (Γ (Lq (((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)).symm (0, y)))).1 ∧ Φ.1 (A (((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)).symm (0, y))).2 = (Γ (Lq (((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)).symm (0, y)))).2)
    {𝒮₀ : Stab G₁ H₁ C₀ (W × ((ℝ × ℝ) × (PartCond X true × PartCond X false)))} (hc : ∀ x, g (Γ ((valE (twoFloorsF 𝒜 h)).symm (𝒮.c x))).1 = 𝔤 (𝒮₀.c x) ∧ (Γ ((valE (twoFloorsF 𝒜 h)).symm (𝒮.c x))).2 = 0)
    (hπK : ∀ x z, 𝔞 z = gluedSec d ((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)) c' A Θ a (𝔰.y x) → (𝒮₀.π z).1 = (𝒮.π (twoSec s₂ s₁ 0 0 (𝔰.y x))).1 + ϖ x)
    (hπL : ∀ x : X₀, (c'.incl (Θ.symm x)).1 = 0 → ∀ z, 𝔞 z = (c'.incl (Θ.symm x)).2 → (𝒮₀.π z).2.1 = ((d.toE x).1 + lev x, (d.toE x).1)) (hπN : ∀ z, δN (𝒮₀.π z).2.2 = e' (0, 𝔞 z))
    {κK : Or (Orientation.zK K)} {q₂ : Or (R true)} {q₁ : Or (R false)} {r₀ : Or S₀} {Pm : ℕ → Prop} (hr : ∃ m : ℕ, Pm m ∧ ∀ h' : 𝒮₀.Good S₀, Stab.read h' (sgn m r₀) = Stab.read h𝒮 (stackMatchOr κK q₂ q₁)) {rS : Or S} (hrS : glue hN' r₀ = rS) :
    ∃ m : ℕ, Pm m ∧ ∀ (δv : (((𝒱.partV X.floorPart true × ({x // ¬pF true x} → ℝ × ℝ)) × (𝒱.partV X.floorPart false × ({x // ¬pF false x} → ℝ × ℝ))) × K) ≃L[ℝ] V') {A₀ : ((PartSec 𝒜 h false × PartSec 𝒜 h true) × K) ≃L[ℝ] (G × G₀)} {Γ₀ : (PartForm 𝒜 h false × PartForm 𝒜 h true) ≃L[ℝ] (H' × H₀)} (Q' : PathNear A₀ Γ₀ (matchOp (R false) (R true)) (SFT.Orientation.prodOp S Φ)),
      IsGluing s₂ s₁ d ((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)) (twoFloorsF 𝒜 h) c' M Q' Θ a g δv δN lev w → Q'.map (stackMatchOr κK q₂ q₁) = sgn m (sumRay rS (unitOr h₀)) := by
  subst hP1
  have hT : ∀ y : PartKer D₀ 𝒱 true c₂ × PartKer D₀ 𝒱 false c₁, IsCommon s₂ s₁ 0 0 y → (matchOp (R false) (R true)).1 (twoSec s₂ s₁ 0 0 y) = valE (twoFloorsF 𝒜 h) (T₀.1 (((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)).symm (0, y))) := fun y hy => matchOp_common s₂ s₁ hs₂ hs₁ hNp hNd hR hpF ζK hζ₂ hζ₁ Fch D₁ hf hfs hT₀ hy
  exact IsGluing.exists_map_near_addK h₀ 𝔰 hT hM h𝒮 hB h₁ hϖ hP hN' hs' hc hπK hπL hπN hr hrS

end Near

end ChartData

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["isCompact_corr", "isCompact_path_sub", "PartCond", "eventually_exists_path", "matchOp_common", "eventually_neckData", "map_floors_near"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
