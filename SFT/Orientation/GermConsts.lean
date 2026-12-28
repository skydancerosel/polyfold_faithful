import SFT.Orientation.GermNeck

/-!
# The constants at the interface of a floor germ, on both floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

* `PartShift`: the splitting of the operator of one floor by the shift, with the constants of the necks as variables, and the orientation of the floor in this form.
* `FloorConsts`: the columns of the constants of the necks on both floors, the coordinates `(v, k)` of the sections on the floors with the same constants `k` on both of them, the coordinates of the constants at the interface, and the splittings `PartShift`.
* `GermConsts`: these data over the common choices `GermFloors` and `GermNeck` at a floor germ. The fields are used as `𝔨.S`, `𝔨.ζ`, …, `𝔨.s`, `𝔨.or_eq`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option genInjectivity false
set_option genSizeOf false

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
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The constants on the two floors -/

section Floors

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} [IsEmpty (FloorNode X.B)] {m : ℕ}

set_option maxHeartbeats 20000000 in
-- the statement contains the spaces of sections and forms of a floor with all their instances
/-- **The conditions on a splitting `s` of the operator of the part `i` by the shift of its floor**, for coordinates `S₁` of the sections with the constants of the necks as variables and the forms `c₁` of these constants: `s` splits the operator by the same map as `partSplit`; `τ` is the orientation of the shift which `ℝ^I ≅ ℝ` carries to `lineK`; and `or_eq` is the orientation of the floor in this form, for the order `l i` of the ends. -/
structure IsPartShift [∀ i, Unique {k // X.isUpper k = i}] {𝒪 : OrbitData (endSystem δ X.hB).free J X.B.a X.B.u} {d : WeightSelector J} {𝔉 : OrbitFrames d 2} (hU : ∀ i, (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).Uses 𝔉 0)
    {L : Fin m → SmLoop (SumV (GWMemoir.StdE (n - 1)))} [∀ j, FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (L j).1)] {L₀ : Fin m → SmLoop (GWMemoir.StdE (n - 1))} (hL : L = fun j => sumSmLoop (L₀ j)) (h0 : ∀ j, (0 : ℝ) ∉ SFT.specSet (SFT.Fredholm.asymOp (stdCS (n - 1)) (L₀ j).1))
    (D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u) {𝒲 : DomainVar X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar} (hs : 𝒲.IsDivided X.floorPart) (p : ∀ i, (X.floorPart.surf i).S)
    {Y : Bool → Type} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)] (cc : ∀ i, ConstraintCut (partConV 𝒜 h D₀ 𝒲 i) (Y i)) {l : ∀ i, List (X.floorPart.sys i).Γ} (hl : ∀ i, (l i).Nodup) (hl' : ∀ i y, y ∈ l i) (i : Bool)
    (S₁ : (PartSec 𝒜 h i × ({y // X.floorIface i y} → ℝ × ℝ)) ≃L[ℝ] (PartSec 𝒜 h i × Csts (fun _ => sumCS (stdCS (n - 1))) L)) (c₁ : Csts (fun _ => sumCS (stdCS (n - 1))) L →L[ℝ] PartForm 𝒜 h i)
    (s : ShiftSplit ((floorCut 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (X.floorIface i) (X.partCon 𝒜 i) S₁ (cc i)).op (endVar 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 (X.floorIface i) (partVar p hs i) (pts_part X.floorPart pts_subset_markedB i))
    (rowOp c₁ (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).hasOrbitEnds (le_refl 2) 0))) ℝ (PartKer D₀ 𝒲 i (cc i)))
    (τ : Or (Orientation.zK ({k // X.isUpper k = i} → ℝ))) (ext : IsExt (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).hasOrbitEnds (le_refl 2) 0) (rowOp c₁ (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).hasOrbitEnds (le_refl 2) 0))) : Prop where
  s_op : ∀ y, s.op.1 (ContinuousLinearEquiv.refl ℝ _ y) = ContinuousLinearEquiv.refl ℝ _ ((partSplit (𝒪.ofEq (endSystem_free_eq X)).hasOrbitEnds p hs i (cc i)).op.1 y)
  s_eq : ∀ x, s.toE x = (((partSplit (𝒪.ofEq (endSystem_free_eq X)).hasOrbitEnds p hs i (cc i)).toE x).1 default, ((partSplit (𝒪.ofEq (endSystem_free_eq X)).hasOrbitEnds p hs i (cc i)).toE x).2)
  τ_eq : conjOr (ContinuousLinearEquiv.funUnique {k // X.isUpper k = i} ℝ ℝ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) τ = Orientation.lineK
  or_eq : conjOr (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) s_op (floorSurfOr 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (partVar p hs i) (X.partCon 𝒜 i) (pts_part X.floorPart pts_subset_markedB i)
      ((X.pointCon 𝒜).isTransversal_restr 𝒜 h X.floorPart X.mem_floorPart (X.pointCon_isTransversal 𝒜 h) i) (cc i) τ (hU i) (hl i) (hl' i)) =
    levelOr s (conjOr (ContinuousLinearEquiv.funUnique {k // X.isUpper k = i} ℝ ℝ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) τ)
      (constrOr _ (endVar 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 (X.floorIface i) (partVar p hs i) (pts_part X.floorPart pts_subset_markedB i)) (sumK (vcx (partVar p hs i).rot_rot) (vcx (partRot_sq (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).hasOrbitEnds (X.floorPart.choice D₀ i) fun x => ¬X.floorIface i x)))
        ((X.partCon 𝒜 i).conOr ((X.pointCon 𝒜).isTransversal_restr 𝒜 h X.floorPart X.mem_floorPart (X.pointCon_isTransversal 𝒜 h) i))
        (extOr ext (mapOr 𝒜 (X.floorPart.restr_map h i) (le_refl 2) (hU i) (hl i) (hl' i)) (cstsOr hL h0)))

set_option maxHeartbeats 20000000 in
/-- **A splitting of the operator of the part `i` by the shift of its floor**, with the conditions `IsPartShift`. -/
structure PartShift [∀ i, Unique {k // X.isUpper k = i}] {𝒪 : OrbitData (endSystem δ X.hB).free J X.B.a X.B.u} {d : WeightSelector J} {𝔉 : OrbitFrames d 2} (hU : ∀ i, (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).Uses 𝔉 0)
    {L : Fin m → SmLoop (SumV (GWMemoir.StdE (n - 1)))} [∀ j, FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (L j).1)] {L₀ : Fin m → SmLoop (GWMemoir.StdE (n - 1))} (hL : L = fun j => sumSmLoop (L₀ j)) (h0 : ∀ j, (0 : ℝ) ∉ SFT.specSet (SFT.Fredholm.asymOp (stdCS (n - 1)) (L₀ j).1))
    (D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u) {𝒲 : DomainVar X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar} (hs : 𝒲.IsDivided X.floorPart) (p : ∀ i, (X.floorPart.surf i).S)
    {Y : Bool → Type} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)] (cc : ∀ i, ConstraintCut (partConV 𝒜 h D₀ 𝒲 i) (Y i)) {l : ∀ i, List (X.floorPart.sys i).Γ} (hl : ∀ i, (l i).Nodup) (hl' : ∀ i y, y ∈ l i) (i : Bool)
    (S₁ : (PartSec 𝒜 h i × ({y // X.floorIface i y} → ℝ × ℝ)) ≃L[ℝ] (PartSec 𝒜 h i × Csts (fun _ => sumCS (stdCS (n - 1))) L)) (c₁ : Csts (fun _ => sumCS (stdCS (n - 1))) L →L[ℝ] PartForm 𝒜 h i) where
  s : ShiftSplit ((floorCut 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (X.floorIface i) (X.partCon 𝒜 i) S₁ (cc i)).op (endVar 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 (X.floorIface i) (partVar p hs i) (pts_part X.floorPart pts_subset_markedB i))
    (rowOp c₁ (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).hasOrbitEnds (le_refl 2) 0))) ℝ (PartKer D₀ 𝒲 i (cc i))
  τ : Or (Orientation.zK ({k // X.isUpper k = i} → ℝ))
  ext : IsExt (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).hasOrbitEnds (le_refl 2) 0) (rowOp c₁ (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).hasOrbitEnds (le_refl 2) 0))
  is : IsPartShift hU hL h0 D₀ hs p cc hl hl' i S₁ c₁ s τ ext

set_option maxHeartbeats 3200000 in
-- the statement contains the spaces of sections and forms of both floors with all their instances
/-- **The constants of the necks on the two floors.** Given are a chart `X` at a building with two floors, the orbit data `𝒪`, the constants `b₀ k` of the necks on the building with the forms `c₀ k`, the cut-off fields `D₀`, divided variations `𝒲`, and coordinates `cc i` of the constraints of the parts.
`pts i j` is the puncture of the pair `j` on the part `i`; `c i` are the forms of the constants on the part `i`. In the coordinates `S i` of the part `i` the pair `(v, k)` stands for the section `v + b₀ k`, with the same `b₀` and `k` on both parts. `ζ` are the coordinates of the constants at the interface: `ζ k z = ζ` if the constant loop at the pair `z` is `(ζ, 0)`. `split i` is the splitting of the operator of the part `i`, in these coordinates, by the shift of its floor (`PartShift`), for the orders `l i` of the ends. `α` puts the sections of the two parts together. -/
structure FloorConsts [∀ i, Unique {k // X.isUpper k = i}] {𝒪 : OrbitData (endSystem δ X.hB).free J X.B.a X.B.u} {d : WeightSelector J} {𝔉 : OrbitFrames d 2} (hU : ∀ i, (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).Uses 𝔉 0)
    (e : Fin m ≃ Pr X.B) {L : Fin m → SmLoop (SumV (GWMemoir.StdE (n - 1)))} [∀ j, FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (L j).1)] (Θ : Bool → Fin m → (mapBundle 𝒜 h.free).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 X.B.a X.B.u))
    {L₀ : Fin m → SmLoop (GWMemoir.StdE (n - 1))} (hL : L = fun j => sumSmLoop (L₀ j)) (h0 : ∀ j, (0 : ℝ) ∉ SFT.specSet (SFT.Fredholm.asymOp (stdCS (n - 1)) (L₀ j).1))
    (b₀ : X.Srf.S → Csts (fun _ => sumCS (stdCS (n - 1))) L →ₗ[ℝ] ℝ × (Fin X.N → ℝ)) (c₀ : Csts (fun _ => sumCS (stdCS (n - 1))) L →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0)
    (D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u) {𝒲 : DomainVar X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar} (hs : 𝒲.IsDivided X.floorPart) (p : ∀ i, (X.floorPart.surf i).S)
    {Y : Bool → Type} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)] (cc : ∀ i, ConstraintCut (partConV 𝒜 h D₀ 𝒲 i) (Y i)) {l : ∀ i, List (X.floorPart.sys i).Γ} (hl : ∀ i, (l i).Nodup) (hl' : ∀ i y, y ∈ l i) where
  pts : ∀ i, Fin m → (X.floorPart.sys i).Γ
  c : ∀ i, Csts (fun _ => sumCS (stdCS (n - 1))) L →L[ℝ] PartForm 𝒜 h i
  inj : ∀ i, Injective (pts i)
  mem : ∀ i y, X.floorIface i y ↔ ∃ j, pts i j = y
  val : ∀ i j, X.floorPart.val i (pts i j).1 = (nbΓ e (!i) j).1
  form : ∀ i k z, (mapBundle 𝒜 (X.floorPart.restr_map h i)).ev le_rfl 0 z (c i k) = (mapBundle 𝒜 h.free).ev le_rfl 0 (X.floorPart.val i z) (c₀ k)
  centre : IsCentreCsts 𝒪 Θ pts b₀ c
  S : ∀ i, (PartSec 𝒜 h i × ({y // X.floorIface i y} → ℝ × ℝ)) ≃L[ℝ] (PartSec 𝒜 h i × Csts (fun _ => sumCS (stdCS (n - 1))) L)
  ζ : Csts (fun _ => sumCS (stdCS (n - 1))) L ≃L[ℝ] (IfacePair X.B → ℝ × ℝ)
  coord : IsIfaceCoord e ζ
  S_zero : ∀ i v, (S i).symm (v, 0) = (v, 0)
  reps : ∀ i v, Reps 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2) ((endSplit (X.floorIface i)).symm (0, ((S i).symm v).2), ((S i).symm v).1)
    fun z => sev (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (Nat.le_succ 2) 0 z v.1 + b₀ (X.floorPart.val i z) v.2
  ζ_upp : ∀ v z (y : {y // X.floorIface true y}), X.floorPart.val true y.1.1 = z.1.2 → ζ v.2 z = ((((S true).symm v).2 y).1, (((S true).symm v).2 y).2 * (X.floorPart.choice D₀ true y.1).A)
  ζ_low : ∀ v z (y : {y // X.floorIface false y}), X.floorPart.val false y.1.1 = z.1.1 → ζ v.2 z = ((((S false).symm v).2 y).1, (((S false).symm v).2 y).2 * (X.floorPart.choice D₀ false y.1).A)
  ζ_or : conjOr ζ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv ζ) (cstsOr hL h0) = vcx (rotK_sq (IfacePair X.B))
  op_eq : ∀ i v, (floorExt 𝒜 (X.floorPart.restr_map h i) (X.floorPart.restr_ends (𝒪.ofEq (endSystem_free_eq X)).hasOrbitEnds i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (X.floorIface i)).1 ((S i).symm v) =
    (rowOp (c i) (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).hasOrbitEnds (le_refl 2) 0)).1 v
  split : ∀ i, PartShift hU hL h0 D₀ hs p cc hl hl' i (S i) (c i)
  α : (PartSec 𝒜 h true × PartSec 𝒜 h false) ≃L[ℝ] FreeSec 𝒜 h
  α_eq : ∀ (w : ∀ i, PartSec 𝒜 h i) i z, sev (isMatched_mapBundle 𝒜 h.free) (le_rfl.trans (Nat.le_succ 2)) 0 (X.floorPart.val i z) (α (w true, w false)) = sev (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (Nat.le_succ 2) 0 z (w i)

namespace FloorConsts

variable [∀ i, Unique {k // X.isUpper k = i}] {𝒪 : OrbitData (endSystem δ X.hB).free J X.B.a X.B.u} {d : WeightSelector J} {𝔉 : OrbitFrames d 2} {hU : ∀ i, (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).Uses 𝔉 0}
    {e : Fin m ≃ Pr X.B} {L : Fin m → SmLoop (SumV (GWMemoir.StdE (n - 1)))} [∀ j, FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (L j).1)] {Θ : Bool → Fin m → (mapBundle 𝒜 h.free).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 X.B.a X.B.u)}
    {L₀ : Fin m → SmLoop (GWMemoir.StdE (n - 1))} {hL : L = fun j => sumSmLoop (L₀ j)} {h0 : ∀ j, (0 : ℝ) ∉ SFT.specSet (SFT.Fredholm.asymOp (stdCS (n - 1)) (L₀ j).1)}
    {b₀ : X.Srf.S → Csts (fun _ => sumCS (stdCS (n - 1))) L →ₗ[ℝ] ℝ × (Fin X.N → ℝ)} {c₀ : Csts (fun _ => sumCS (stdCS (n - 1))) L →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0}
    {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u} {𝒲 : DomainVar X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar} {hs : 𝒲.IsDivided X.floorPart} {p : ∀ i, (X.floorPart.surf i).S}
    {Y : Bool → Type} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)] {cc : ∀ i, ConstraintCut (partConV 𝒜 h D₀ 𝒲 i) (Y i)} {l : ∀ i, List (X.floorPart.sys i).Γ} {hl : ∀ i, (l i).Nodup} {hl' : ∀ i y, y ∈ l i}
  (𝔨 : FloorConsts hU e Θ hL h0 b₀ c₀ D₀ hs p cc hl hl')

/-- The splitting of the operator of the part `i` by the shift of its floor. -/
abbrev s (i : Bool) := (𝔨.split i).s

/-- The orientation of the shift of the floor `i`. -/
abbrev τ (i : Bool) : Or (Orientation.zK ({k // X.isUpper k = i} → ℝ)) := (𝔨.split i).τ

theorem ext (i : Bool) : IsExt (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).hasOrbitEnds (le_refl 2) 0) (rowOp (𝔨.c i) (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).hasOrbitEnds (le_refl 2) 0)) := (𝔨.split i).ext

theorem τ_eq (i : Bool) : conjOr (ContinuousLinearEquiv.funUnique {k // X.isUpper k = i} ℝ ℝ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (𝔨.τ i) = Orientation.lineK := (𝔨.split i).is.τ_eq

set_option maxHeartbeats 20000000 in
theorem s_op (i : Bool) : ∀ y, (𝔨.s i).op.1 (ContinuousLinearEquiv.refl ℝ _ y) = ContinuousLinearEquiv.refl ℝ _ ((partSplit (𝒪.ofEq (endSystem_free_eq X)).hasOrbitEnds p hs i (cc i)).op.1 y) := (𝔨.split i).is.s_op

set_option maxHeartbeats 20000000 in
theorem s_eq (i : Bool) : ∀ x, (𝔨.s i).toE x = (((partSplit (𝒪.ofEq (endSystem_free_eq X)).hasOrbitEnds p hs i (cc i)).toE x).1 default, ((partSplit (𝒪.ofEq (endSystem_free_eq X)).hasOrbitEnds p hs i (cc i)).toE x).2) := (𝔨.split i).is.s_eq

set_option maxHeartbeats 20000000 in
/-- **The orientation of the floor `i` in the form for the gluing**: that of its shift, its variations and constraints, and its sections with the constants of the necks. -/
theorem or_eq (i : Bool) : conjOr (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) (𝔨.s_op i) (floorSurfOr 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (partVar p hs i) (X.partCon 𝒜 i) (pts_part X.floorPart pts_subset_markedB i)
      ((X.pointCon 𝒜).isTransversal_restr 𝒜 h X.floorPart X.mem_floorPart (X.pointCon_isTransversal 𝒜 h) i) (cc i) (𝔨.τ i) (hU i) (hl i) (hl' i)) =
    levelOr (𝔨.s i) Orientation.lineK
      (constrOr _ (endVar 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 (X.floorIface i) (partVar p hs i) (pts_part X.floorPart pts_subset_markedB i)) (sumK (vcx (partVar p hs i).rot_rot) (vcx (partRot_sq (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).hasOrbitEnds (X.floorPart.choice D₀ i) fun x => ¬X.floorIface i x)))
        ((X.partCon 𝒜 i).conOr ((X.pointCon 𝒜).isTransversal_restr 𝒜 h X.floorPart X.mem_floorPart (X.pointCon_isTransversal 𝒜 h) i))
        (extOr (𝔨.ext i) (mapOr 𝒜 (X.floorPart.restr_map h i) (le_refl 2) (hU i) (hl i) (hl' i)) (cstsOr hL h0))) :=
  (𝔨.split i).is.or_eq.trans (congrArg (fun o => levelOr (𝔨.s i) o _) (𝔨.τ_eq i))

end FloorConsts

end Floors

/-! ## 2. The common choice at a floor germ -/

variable {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : a.S.A.Obj} {T : ChartTriv a x}
  {𝔠 : GermChart T 𝔉 hv hu M d d'} {hx : x ∈ a.S.A.X.PObj.smoothSet} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F}

set_option maxHeartbeats 20000000 in
/-- **The constants of the necks on the two floors, for the common choice at a floor germ**: the data `FloorConsts` for the chart of `𝔠`, the ambient structure of `𝔣`, the cut-off fields, variations and constraints of `𝔩`, and the frames and constants of `𝔫`. `l i` are orders of the ends of the floors. -/
abbrev GermConsts {𝔣 : GermFace 𝔠 hx hF} (𝔩 : GermFloors 𝔣) (𝔫 : GermNeck 𝔠 𝔣.𝒜) [IsEmpty (FloorNode T.i.X.B)] [∀ i, Unique {k // T.i.X.isUpper k = i}] {l : ∀ i, List (T.i.X.floorPart.sys i).Γ} (hl : ∀ i, (l i).Nodup) (hl' : ∀ i y, y ∈ l i) : Type :=
  FloorConsts (h := 𝔠.map) (𝒪 := 𝔠.𝒪) 𝔠.orb_uses 𝔫.e (nbF 𝔫.e 𝔫.F) 𝔫.loops_eq 𝔫.zero_notMem 𝔫.b₀ 𝔫.c₀ 𝔩.D₀ 𝔩.div 𝔩.pt 𝔩.b hl hl'

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["IsPartShift", "PartShift", "FloorConsts", "GermConsts", "s_op", "s_eq", "or_eq", "τ_eq", "ext", "s", "τ", "mk", "rec", "recOn", "casesOn"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
