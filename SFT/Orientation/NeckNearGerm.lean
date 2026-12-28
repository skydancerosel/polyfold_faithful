import SFT.Orientation.NeckNearFace
import SFT.Orientation.GermConstsInputs

/-!
# The data near a building with two floors, for the common choices at a floor germ

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The hypotheses of `CentreSetup.map_stack` on the building with two floors, for the choices `GermFace`, `GermFloors`, `GermNeck` and `GermConsts`, and a stabilization `𝒮` of the centre whose second conditions are the levels and the constraints of the two floors (`exists_good_centre_levels`).

* `GermFace.smooth_add`, `GermFace.eq_sec`, `GermFace.exists_floorOp_zero`: the filled section around the centre, and the operator with the values of the Cauchy–Riemann section at the centre.
* `GermFloors.coords`: the coordinates `(-ṙ, (ξ₂, ξ₁)) ∘ (1 + N)`, with `coords_symm_fst` and `coords_symm_one` for the component `ṙ`.
* `GermConsts.isEq_common`, `GermConsts.matchOp_common`, `GermConsts.centreStab_common`: the elements of the slices with equal constants at the interface.
* **`GermConsts.exists_centreSplit`**: the splitting by the common subspace.
* **`GermConsts.eventually_centreData`**: the path near the building and the change of the conditions at points.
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

open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop kerLoops)
open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation SFT.Orientation.NeckSurf Building Polyfold.SBLocalization ChartTriv

attribute [local instance 2000] completeSpace_kerLoops
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finParts Perturbation.marksFintype

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : a.S.A.Obj} {T : ChartTriv a x}
  {𝔠 : GermChart T 𝔉 hv hu M d d'} {hx : x ∈ a.S.A.X.PObj.smoothSet} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F}

/-! ## 1. The filled section around the centre -/

namespace GermFace

variable (𝔣 : GermFace 𝔠 hx hF)

/-- The filled section is smooth around the centre. -/
theorem smooth_add : IsScSmooth (E := KSrc T.i.X 𝔣.𝒜 𝔠.map) (F := (mapBundle 𝔣.𝒜 𝔠.map).sp 2 le_rfl) (trU 𝔣.Fch.r) fun q => 𝔣.f (kcen T.i.X 𝔣.𝒜 𝔠.map + q) := smooth_filled_add 𝔣.Fch 𝔣.filled 𝔣.sub

/-- On the retract the filled section is the Cauchy–Riemann section. -/
theorem eq_sec : ∀ p ∈ 𝔣.Fch.r.retract, 𝔣.f p = 𝔣.Fc.A (𝔣.C.fwd (inclK p)) (T.i.D.s (𝔣.C.fwd (inclK p))) := fun p hp => by
  have h1 := hp
  rw [𝔣.Fch.retract_eq] at h1
  exact 𝔣.filled.eq_sec p ⟨𝔣.sub (𝔣.Fch.dom_sub h1.1), h1.2⟩

theorem zero_mem : (0 : (KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) ∈ trU 𝔣.Fch.r := zero_mem_trU 𝔣.Fch

/-- The operator with the values of the Cauchy–Riemann section at the centre is a Fredholm operator. -/
theorem exists_floorOp_zero (D₁ : T.i.X.FormData) : ∃ T₀ : FredholmOp ((KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) (((mapBundle 𝔣.𝒜 𝔠.map).sp 2 le_rfl) 0), T₀.1 = 𝔣.Fch.floorOp D₁ 𝔣.f 0 := by
  have z2 : (KSrc T.i.X 𝔣.𝒜 𝔠.map).toBase 2 0 = 0 := map_zero _
  have k := 𝔣.Fch.isCompact_corr D₁ 𝔣.smooth_add (v := 0) (by rw [z2]; exact 𝔣.zero_mem) (by rw [z2]; exact (ScScale.mem_smooth_iff _).2 fun m => ⟨0, map_zero _⟩)
  rw [map_zero] at k
  have e : 𝔣.Fch.floorOp D₁ 𝔣.f 0 = 𝔣.L.1 + (𝔣.Fch.fibRead D₁).corr 0 (𝔣.f (kcen T.i.X 𝔣.𝒜 𝔠.map + (KSrc T.i.X 𝔣.𝒜 𝔠.map).toBase 1 0)) := by rw [𝔣.L_eq]; rfl
  have k2 : (𝔣.Fch.floorOp D₁ 𝔣.f 0).IsFredholm := by
    rw [e]; exact isFredholm_add_isCompactOperator 𝔣.L.2 k
  exact ⟨⟨_, k2⟩, rfl⟩

end GermFace

/-! ## 2. The two floors -/

variable {𝔣 : GermFace 𝔠 hx hF}

/-- **The coordinates of the variables at the building**: `-ṙ` and the elements of the two floors, after `1 + N`. -/
abbrev GermFloors.coords (𝔩 : GermFloors 𝔣) [IsEmpty (FloorNode T.i.X.B)] :=
  (unip 𝔩.N 𝔩.sq).trans (twoFloorsE 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔠.top)

/-- The elements of the two floors do not change the component `ṙ`. -/
theorem GermFloors.coords_symm_fst (𝔩 : GermFloors 𝔣) [IsEmpty (FloorNode T.i.X.B)] (y : PartKer 𝔩.D₀ 𝔩.𝒲 true (𝔩.b true) × PartKer 𝔩.D₀ 𝔩.𝒲 false (𝔩.b false)) (l : Fin T.i.X.B.top) : (𝔩.coords.symm (0, y)).1.1 l = 0 :=
  neckE_symm_fst 𝔩.par y l

/-- The first coordinate vector has `ṙ < 0`. -/
theorem GermFloors.coords_symm_one (𝔩 : GermFloors 𝔣) [IsEmpty (FloorNode T.i.X.B)] (l : Fin T.i.X.B.top) : (𝔩.coords.symm (1, 0)).1.1 l < 0 :=
  neckE_symm_one 𝔩.par l

namespace GermConsts

variable {𝔩 : GermFloors 𝔣} {𝔫 : GermNeck 𝔠 𝔣.𝒜} [IsEmpty (FloorNode T.i.X.B)] [∀ i, Unique {k // T.i.X.isUpper k = i}] {l : ∀ i, List (T.i.X.floorPart.sys i).Γ} {hl : ∀ i, (l i).Nodup} {hl' : ∀ i y, y ∈ l i} (𝔨 : GermConsts 𝔩 𝔫 hl hl')

set_option maxHeartbeats 1600000

/-- The direction of a pair of sections with equal constants has equal constants at the interface. -/
theorem isEq_common {y : PartKer 𝔩.D₀ 𝔩.𝒲 true (𝔩.b true) × PartKer 𝔩.D₀ 𝔩.𝒲 false (𝔩.b false)} (hy : IsCommon (𝔨.s true) (𝔨.s false) 0 0 y) : IsEq (𝔩.coords.symm (0, y)) :=
  ChartData.isEq_common (pF := T.i.X.floorIface) (T := 𝔨.S) (R := FloorConsts.rowPart 𝔨) (𝔨.s true) (𝔨.s false) (𝔨.s_eq true) (𝔨.s_eq false) 𝔩.par (fun _ _ => Iff.rfl) 𝔨.ζ 𝔨.ζ_upp 𝔨.ζ_low hy

/-- The operators agree on these elements. -/
theorem matchOp_common [DecidableEq (Pr T.i.X.B)] (D₁ : T.i.X.FormData) {T₀ : FredholmOp ((KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) (((mapBundle 𝔣.𝒜 𝔠.map).sp 2 le_rfl) 0)} (hT₀ : T₀.1 = 𝔣.Fch.floorOp (cxData D₁ 𝔣.𝒜) 𝔣.f 0)
    {y : PartKer 𝔩.D₀ 𝔩.𝒲 true (𝔩.b true) × PartKer 𝔩.D₀ 𝔩.𝒲 false (𝔩.b false)} (hy : IsCommon (𝔨.s true) (𝔨.s false) 0 0 y) :
    (matchOp (FloorConsts.rowPart 𝔨 false) (FloorConsts.rowPart 𝔨 true)).1 (twoSec (𝔨.s true) (𝔨.s false) 0 0 y) = valE (twoFloorsF 𝔣.𝒜 𝔠.map) (T₀.1 (𝔩.coords.symm (0, y))) :=
  ChartData.matchOp_common (pF := T.i.X.floorIface) (T := 𝔨.S) (R := FloorConsts.rowPart 𝔨) (𝔨.s true) (𝔨.s false) (𝔨.s_eq true) (𝔨.s_eq false) 𝔩.par 𝔩.tot 𝔨.op_eq (fun _ _ => Iff.rfl) 𝔨.ζ 𝔨.ζ_upp 𝔨.ζ_low 𝔣.Fch D₁ 𝔣.smooth_add 𝔣.eq_sec hT₀ hy

variable {A₀ W ι : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [CompleteSpace A₀] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [CompleteSpace W] [Fintype ι]
  {𝒮 : Stab (𝔫.K × FreeSec 𝔣.𝒜 𝔠.map) (((mapBundle 𝔣.𝒜 𝔠.map.free).sp 2 le_rfl) 0) A₀ (W × ((ℝ × ℝ) × (PartCond T.i.X true × PartCond T.i.X false)))} {z₀ : ι → T.i.X.Srf.S} {gc : ι → ℝ × (Fin T.i.X.N → ℝ) →L[ℝ] W × ((ℝ × ℝ) × (PartCond T.i.X true × PartCond T.i.X false))}
  (hπ : ∀ k ξ, 𝒮.π (k, ξ) = ∑ i, gc i (sev (isMatched_mapBundle 𝔣.𝒜 𝔠.map.free) (le_rfl.trans (Nat.le_succ 2)) 0 (z₀ i) ξ + 𝔫.b₀ (z₀ i) k))

include hπ in
/-- The conditions of these elements are the sums of the values of the directions at the building. -/
theorem centreStab_common (hz₀ : ∀ i, z₀ i ∉ (endSystem δ T.i.X.hB).pts) {y : PartKer 𝔩.D₀ 𝔩.𝒲 true (𝔩.b true) × PartKer 𝔩.D₀ 𝔩.𝒲 false (𝔩.b false)} (hy : IsCommon (𝔨.s true) (𝔨.s false) 0 0 y) :
    (centreStab 𝔨.α 𝒮).π (twoSec (𝔨.s true) (𝔨.s false) 0 0 y) = ∑ i, gc i (dTot 𝔣.C (kcen T.i.X 𝔣.𝒜 𝔠.map) (z₀ i) (𝔩.coords.symm (0, y))) :=
  ChartData.centreStab_common (pF := T.i.X.floorIface) (T := 𝔨.S) (R := FloorConsts.rowPart 𝔨) (𝔨.s true) (𝔨.s false) (𝔨.s_eq true) (𝔨.s_eq false) 𝔩.par 𝔩.tot 𝔨.reps 𝔨.α_eq hz₀ hπ hy

include hπ in
/-- **The splitting by the common subspace**, with the second conditions of `centreStab 𝔨.α 𝒮` as complement. -/
theorem exists_centreSplit {ju j : Fin (T.i.X.B.top + 1)} (hju : T.i.X.isUpper ju = true) (hj : T.i.X.isUpper j = false) (hgc : ∀ η : T.i.X.Srf.S → ℝ × (Fin T.i.X.N → ℝ), (∑ i, gc i (η (z₀ i))).2 = T.i.X.centCond 𝔣.𝒜 ju j T.i.X.upperPt η) :
    ∃ (d : ℕ) (𝔰 : SliceSplit (𝔨.s true) (𝔨.s false) 𝔩.coords (LinearMap.ker ((neckLevels (D₀ := 𝔩.D₀) 𝔨.S).prod (conE (partE 𝔩.D₀ 𝔩.𝒲 𝔨.S true) (partE 𝔩.D₀ 𝔩.𝒲 𝔨.S false))).toLinearMap) (Fin d → ℝ)), ∀ m, ((centreStab 𝔨.α 𝒮).π m).2 = (𝔰.e' m).2 :=
  ChartData.exists_centreSplit (pF := T.i.X.floorIface) (T := 𝔨.S) (R := FloorConsts.rowPart 𝔨) 𝔨.reps 𝔨.α_eq hπ hju hj hgc (𝔨.s true) (𝔨.s false) (𝔨.s_eq true) (𝔨.s_eq false) 𝔨.S_zero _

variable [DecidableEq (Pr T.i.X.B)] {𝒢 N₀ : Type} [NormedAddCommGroup 𝒢] [NormedSpace ℝ 𝒢] [CompleteSpace 𝒢] [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] [FiniteDimensional ℝ N₀] [CompleteSpace N₀]

set_option maxHeartbeats 6400000 in
-- the statement contains the spaces of sections and forms of both floors with all their instances
/-- **The path near the building, for the choices at the floor germ.** Let `w_i → 0` be smooth points with positive gluing parameters. Finally the stabilization `centreStab 𝔨.α 𝒮`, with the change `condDiff` of the conditions at points, is good at the building with the same readings, and the transport along the path to the operator at `w_i` is the one through it.
This path and the path to the linearization in the chart differ by compact operators. -/
theorem eventually_centreData (D₁ : T.i.X.FormData) {T₀ : FredholmOp ((KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) (((mapBundle 𝔣.𝒜 𝔠.map).sp 2 le_rfl) 0)} (hT₀ : T₀.1 = 𝔣.Fch.floorOp (cxData D₁ 𝔣.𝒜) 𝔣.f 0)
    (𝔰 : SliceSplit (𝔨.s true) (𝔨.s false) 𝔩.coords 𝒢 N₀) (hB : ∀ m, ((centreStab 𝔨.α 𝒮).π m).2 = (𝔰.e' m).2) (h𝒮 : (centreStab 𝔨.α 𝒮).Good (matchOp (FloorConsts.rowPart 𝔨 false) (FloorConsts.rowPart 𝔨 true))) (hz₀ : ∀ i, z₀ i ∉ (endSystem δ T.i.X.hB).pts)
    {I : Type*} {F : Filter I} {w : I → (KSrc T.i.X 𝔣.𝒜 𝔠.map) 2} (hw : Tendsto w F (𝓝 0)) (hws : ∀ᶠ i in F, (KSrc T.i.X 𝔣.𝒜 𝔠.map).toBase 2 (w i) ∈ (KSrc T.i.X 𝔣.𝒜 𝔠.map).smooth) (hwr : ∀ᶠ i in F, (KSrc T.i.X 𝔣.𝒜 𝔠.map).incl 1 (w i) ∈ rayPts (trU 𝔣.Fch.r)) :
    ∀ᶠ i in F, ∀ ϖ : 𝒢 →L[ℝ] W, ϖ = CentreSetup.condDiff 𝔣.Fch z₀ (fun i => .fst ℝ W _ ∘L gc i) ((𝔩.coords.symm : (ℝ × (PartKer 𝔩.D₀ 𝔩.𝒲 true (𝔩.b true) × PartKer 𝔩.D₀ 𝔩.𝒲 false (𝔩.b false))) →L[ℝ] (KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) ∘L (.inr ℝ ℝ (PartKer 𝔩.D₀ 𝔩.𝒲 true (𝔩.b true) × PartKer 𝔩.D₀ 𝔩.𝒲 false (𝔩.b false))) ∘L 𝔰.y) ((KSrc T.i.X 𝔣.𝒜 𝔠.map).incl 1 (w i)) →
      ∃ h₁ : ((centreStab 𝔨.α 𝒮).addK 𝔰.e' ϖ).Good (matchOp (FloorConsts.rowPart 𝔨 false) (FloorConsts.rowPart 𝔨 true)), (∀ o, Stab.read h₁ o = Stab.read h𝒮 o) ∧
      ∃ (P : C(unitInterval, FredholmOp ((KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) (((mapBundle 𝔣.𝒜 𝔠.map).sp 2 le_rfl) 0))) (k : ((((centreStab 𝔨.α 𝒮).addK 𝔰.e' ϖ).cutK 𝔰.e' (valE (twoFloorsF 𝔣.𝒜 𝔠.map))).extK 𝔰.e).Good T₀), GoodAlong T₀ P ((((centreStab 𝔨.α 𝒮).addK 𝔰.e' ϖ).cutK 𝔰.e' (valE (twoFloorsF 𝔣.𝒜 𝔠.map))).extK 𝔰.e) k ∧
        (P 1).1 = 𝔣.Fch.floorOp (cxData D₁ 𝔣.𝒜) 𝔣.f ((KSrc T.i.X 𝔣.𝒜 𝔠.map).incl 1 (w i)) ∧
        ∀ M : C(unitInterval, FredholmOp ((KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) (((mapBundle 𝔣.𝒜 𝔠.map).sp 2 le_rfl) 0)), (∀ t : unitInterval, (M t).1 = 𝔣.necks.path 𝔣.L.1 ((KSrc T.i.X 𝔣.𝒜 𝔠.map).incl 1 (w i)) (dShift 𝔣.f 𝔣.Fch.r 𝔣.Fch.𝓜 ((KSrc T.i.X 𝔣.𝒜 𝔠.map).incl 1 (w i))) t) → ∀ t, IsCompactOperator fun x => (P t).1 x - (M t).1 x :=
  ChartData.eventually_centreData (pF := T.i.X.floorIface) (T := 𝔨.S) (R := FloorConsts.rowPart 𝔨) 𝔩.par (𝔨.s true) (𝔨.s false) (𝔨.s_eq true) (𝔨.s_eq false) 𝔩.tot 𝔨.op_eq (fun _ _ => Iff.rfl) 𝔨.ζ 𝔨.ζ_upp 𝔨.ζ_low 𝔣.Fch D₁ 𝔣.necks 𝔣.zero_mem 𝔣.smooth_add 𝔣.eq_sec hT₀ 𝔣.L_eq 𝔰 hB h𝒮 hz₀ hw hws hwr

end GermConsts

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["smooth_add", "exists_floorOp_zero", "coords", "coords_symm_fst", "coords_symm_one", "isEq_common", "matchOp_common", "centreStab_common", "exists_centreSplit", "eventually_centreData"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
