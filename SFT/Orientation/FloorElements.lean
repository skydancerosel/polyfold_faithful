import SFT.Orientation.FloorConstants
import SFT.Orientation.NeckCentreValue
import SFT.Orientation.ChartFloorForm
import SFT.Orientation.UnionConst
import SFT.Orientation.VariationsFaceTan

/-!
# The elements of the two floors and the directions at the building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1.

Let `X` be a chart centred at a building with two floors, `e` a vector of variables at the centre, and `(y₂, y₁)` its parts on the two floors in the coordinates `twoFloorsE`. For real numbers `t₂`, `t₁` let `x₂`, `x₁` be the elements of the floors with the slices `y₂`, `y₁` and the shifts `t₂`, `t₁`.

* `ChartData.derMap_part`: the values of the parts of `e + N e` are the derivative of the maps in the direction which corresponds to `e`. `N` is the map of `SecCoord.exists_unip_floors`.
* `ChartData.const_part`: the constants of the parts do not change under `N`.
* **`ChartData.exists_isPartDir`**: so the constants of `x₂`, `x₁`, with suitable sections, correspond to the direction of `e` with the shifts `t₂`, `t₁` in the sense of `IsPartDir`.
* **`ChartData.floors_const_centre`**: the relations `hz`, `hf₂`, `hf₁` of `CentreSetup.NearFaceCon.isFloorGluing` for the elements `x₂`, `x₁`, if the component `-ṙ` of `e` is `κ (t₂ - t₁)` with `κ φ'(r) = -1`, `φ` the gluing profile.
* **`CentreSetup.dtrG_face_read`**: the direction at an object near the building which corresponds to `e` has the same `c' - c`, `ϑ` and constants at the free ends as `e`, the same `ṙ` and the same variation of the domain.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- **The elements of `ker e` as a shift and an element of `{e = 0, ℓ = 0}`.** -/
theorem Orientation.incl_cutSplit {E F V N X L₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup L₀] [NormedSpace ℝ L₀] [FiniteDimensional ℝ L₀] [CompleteSpace L₀] {e : (V × E) →L[ℝ] N} (c : ConstraintCut e X) (B : V →L[ℝ] F) {D : FredholmOp E F} (s : L₀ →L[ℝ] E) (l : E →L[ℝ] L₀)
    (hs : ∀ w, D.1 (s w) = 0) (hl : ∀ w, l (s w) = w) (he : ∀ w, e (0, s w) = 0) (x : X) : c.incl x = (0, s ((cutSplit c B s l hs hl he).toE x).1) + c.incl (((cutSplit c B s l hs hl he).toE x).2 : X) := by
  have h1 := congrArg c.incl ((cutSplit c B s l hs hl he).shift_add_incl x)
  rw [map_add, cutSplit_shift, incl_cutShift c s he, show (cutSplit c B s l hs hl he).incl ((cutSplit c B s l hs hl he).toE x).2 = (((cutSplit c B s l hs hl he).toE x).2 : X) from ShiftSplit.ofLevel_incl ..] at h1
  exact h1.symm

section Centre

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

namespace ChartData

/-! ## 1. The parts of a vector of variables at the centre -/

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} [Fintype (endSystem δ X.hB).Γ] [∀ i, Fintype (X.floorPart.sys i).Γ] {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u}
  (ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u) (p : ∀ i, (X.floorPart.surf i).S)
  {𝒱 : DomainVar X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar} (hs : 𝒱.IsDivided X.floorPart)
  {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₁)
  {X₂ X₃ : Type} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [CompleteSpace X₃] (c₂ : ConstraintCut (partConV 𝒜 h D₀ 𝒱 true) X₂) (c₁ : ConstraintCut (partConV 𝒜 h D₀ 𝒱 false) X₃)
  [IsEmpty (FloorNode X.B)] {C : SecCoord X 𝒜 h}

/-- **The parts of `e` on the two floors**: a variation of the domain, constants and a section on each of them. -/
def partsOf (hD : CutVanishes D₀ X.condPts) (e : (KSrc X 𝒜 h) 0) : ∀ i, 𝒱.partV X.floorPart i × Dom ((X.floorPart.sys i).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (le_refl 2) :=
  pairAt 𝒜 h (le_refl 2) 0 X.floorPart (c₂.incl ((twoPartsIso ho p hs c c₂ c₁ (bldIso c hD e).2).1 : X₂), c₁.incl ((twoPartsIso ho p hs c c₂ c₁ (bldIso c hD e).2).2 : X₃))

theorem pairS_partsOf (hD : CutVanishes D₀ X.condPts) (e : (KSrc X 𝒜 h) 0) :
    pairS 𝒜 h ho D₀ (le_refl 2) 0 X.floorPart (DomainVar.partE hs) (c₂.incl ((twoPartsIso ho p hs c c₂ c₁ (bldIso c hD e).2).1 : X₂), c₁.incl ((twoPartsIso ho p hs c c₂ c₁ (bldIso c hD e).2).2 : X₃)) = X.lamOp 𝒜 h e :=
  (CutPair.incl_iso _ c c₂ c₁ _).trans (incl_bldIso c hD e)

/-- **The variations of the parts of `e`** together are the variation of `e`. -/
theorem var_part (hD : CutVanishes D₀ X.condPts) (e : (KSrc X 𝒜 h) 0) : DomainVar.partE hs (fun i => (partsOf ho p hs c c₂ c₁ hD e i).1) = e.2 :=
  (pairS_fst 𝒜 h ho D₀ (le_refl 2) 0 X.floorPart (DomainVar.partE hs) _).symm.trans (congrArg Prod.fst (pairS_partsOf ho p hs c c₂ c₁ hD e))

/-- **The values of the parts of `e + N e`** are the derivative of the maps of the chart in the direction which corresponds to `e`. -/
theorem derMap_part (hD : CutVanishes D₀ X.condPts) {N : (KSrc X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0}
    (hN : ∀ q, ∀ y ∉ (endSystem δ X.hB).pts, dTot C (kcen X 𝒜 h) y q = fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y (X.lamOp 𝒜 h (q + N q)).2) (e : (KSrc X 𝒜 h) 0) (i : Bool) {y : (X.floorPart.surf i).S} (hy : X.floorPart.val i y ∉ (endSystem δ X.hB).pts) :
    cvT X.N (fullEv 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2) y (partsOf ho p hs c c₂ c₁ hD (e + N e) i).2) = derMap X.𝓕.𝔅 X.L X.v₀ (X.floorPart.val i y) (C.tanB e).1.2.2 := by
  have hy' : y ∉ (X.floorPart.sys i).pts := fun h1 => hy ((pts_restr (X.floorPart.sat i)).1 h1)
  have h1 : fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) (X.floorPart.val i y) (X.lamOp 𝒜 h (e + N e)).2 = fullEv 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2) y (partsOf ho p hs c c₂ c₁ hD (e + N e) i).2 :=
    (congrArg (fun w : DomX X 𝒜 h => fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) (X.floorPart.val i y) w.2) (pairS_partsOf ho p hs c c₂ c₁ hD (e + N e))).symm.trans (pairS_apply 𝒜 h ho D₀ (le_refl 2) 0 X.floorPart (DomainVar.partE hs) _ i hy')
  have h2 : fldA X.𝓕.𝔅 X.L X.v₀ (C.tanB e).1.2.2 (X.floorPart.val i y) = _ := (fldA_tanB C hy e).trans ((hN e _ hy).trans h1)
  exact (congrArg (cvT X.N) h2.symm).trans ((cvT X.N).apply_symm_apply _)

/-- **The constants of the parts** are determined by the constants of `e`. -/
theorem const_part (hD : CutVanishes D₀ X.condPts) {e e' : (KSrc X 𝒜 h) 0} (he : secPar e = secPar e') (i : Bool) : (partsOf ho p hs c c₂ c₁ hD e i).2.1 = (partsOf ho p hs c c₂ c₁ hD e' i).2.1 := by
  have key : ∀ e, (X.floorPart.constE.symm fun i => (partsOf ho p hs c c₂ c₁ hD e i).2.1) = X.constEquiv (secPar e) := fun e => by
    have h1 := congrArg (fun w => w.2.1) (pairS_partsOf ho p hs c c₂ c₁ hD e)
    refine Eq.trans ?_ h1
    refine Eq.trans ?_ (domS_eq 𝒜 h ho D₀ (le_refl 2) 0 X.floorPart _).symm
    exact congrArg _ (funext fun i => by cases i <;> rfl)
  exact congrFun (X.floorPart.constE.symm.injective ((key e).trans ((congrArg _ he).trans (key e').symm))) i

/-! ## 2. The elements with the shifts -/

/-- **The elements of a floor correspond to a direction.** Let `w` be the part of `e` on the part `i` with the shift `τ` of its floors. Its constants, with a suitable section, correspond to the direction of `e` with these shifts. -/
theorem exists_isPartDir (C : SecCoord X 𝒜 h) (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hD : CutVanishes D₀ X.condPts) (e : (KSrc X 𝒜 h) 0) (i : Bool) (τ : {k // X.isUpper k = i} → ℝ) {s : Fin (X.B.top + 1) → ℝ} (hsτ : ∀ k, s k.1 = τ k) :
    ∃ σ, IsPartDir 𝒜 h D₀ i ((floorShiftMap 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (X.floorLev.restr (𝒰 := X.floorPart) (ϖ := X.isUpper) X.mem_floorPart i) τ + (partsOf ho p hs c c₂ c₁ hD e i).2).1, σ) (C.tanB e).1.2.2 s := by
  obtain ⟨N, -, -, hN0, hN⟩ := C.exists_unip_floors hB ho hD
  let S := floorShiftMap 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (X.floorLev.restr (𝒰 := X.floorPart) (ϖ := X.isUpper) X.mem_floorPart i) τ
  have h0 : secPar (e + N e) = secPar e := by
    rw [map_add]; exact (congrArg (_ + ·) (hN0 e).2.2).trans (add_zero _)
  refine ⟨(S + (partsOf ho p hs c c₂ c₁ hD (e + N e) i).2).2, fun y hy => ?_⟩
  have h1 : (((S + (partsOf ho p hs c c₂ c₁ hD e i).2).1, (S + (partsOf ho p hs c c₂ c₁ hD (e + N e) i).2).2) : Dom ((X.floorPart.sys i).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (le_refl 2)) = S + (partsOf ho p hs c c₂ c₁ hD (e + N e) i).2 :=
    Prod.ext (congrArg (S.1 + ·) (const_part ho p hs c c₂ c₁ hD h0.symm i)) rfl
  have hy' : y ∉ (X.floorPart.sys i).pts := fun h1 => hy ((pts_restr (X.floorPart.sat i)).1 h1)
  have h2 := reps_floorShift 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (X.floorLev.restr (𝒰 := X.floorPart) (ϖ := X.isUpper) X.mem_floorPart i) τ y hy'
  rw [h1, map_add, map_add, derMap_part ho p hs c c₂ c₁ hD hN e i hy, h2, add_comm]
  refine congrArg (_ + ·) ?_
  rw [cvT_apply]
  exact Prod.ext (hsτ _).symm (map_zero _)

/-! ## 3. The constants of the two floors -/

/-- An element of a floor is its slice with the shift of the floor. -/
theorem incl_floorElt (i : Bool) {X' : Type} [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] (c' : ConstraintCut (partConV 𝒜 h D₀ 𝒱 i) X') (x : X') :
    (c'.incl x).2 = floorShiftMap 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (X.floorLev.restr (𝒰 := X.floorPart) (ϖ := X.isUpper) X.mem_floorPart i) ((partSplit ho p hs i c').toE x).1 + (c'.incl (((partSplit ho p hs i c').toE x).2 : X')).2 :=
  congrArg Prod.snd (Orientation.incl_cutSplit c' _ _ _ (floorOp_shift 𝒜 (X.floorPart.restr_map h i) (X.floorPart.restr_ends ho i) (X.floorPart.choice D₀ i) (le_refl 2) 0 _) (lev_floorShift 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 _) (conV_shift 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (X.partCon 𝒜 i)) x)

/-- The direction which corresponds to `e` has the parameters of `e`. -/
theorem par_tanB (C : SecCoord X 𝒜 h) (e : (KSrc X 𝒜 h) 0) : ZSp.par (C.tanB e).1.2.2 = secPar e := (C.M.scDeriv_spec X.h₀ (kerIncl X 𝒜 h 0 e.1.2.2)).1

section Floors

variable {pF : ∀ i, (X.floorPart.sys i).Γ → Prop} [∀ i, DecidablePred (pF i)] (hpF : ∀ i (y : (X.floorPart.sys i).Γ), pF i y ↔ X.floorPart.val i y.1 ∉ X.B.neg ∪ X.B.pos)
  {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] (θ : ∀ i, K ≃L[ℝ] ({y // pF i y} → ℝ × ℝ)) (ζK : K ≃L[ℝ] (IfacePair X.B → ℝ × ℝ))

set_option maxHeartbeats 800000 in
/-- **An element of a floor corresponds to a direction**: `x` has the shift `τ`, and its slice is the part `i` of `e`. -/
theorem exists_isPartDir_elt (C : SecCoord X 𝒜 h) (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hD : CutVanishes D₀ X.condPts) (e : (KSrc X 𝒜 h) 0) (i : Bool) {X' : Type} [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] (c' : ConstraintCut (partConV 𝒜 h D₀ 𝒱 i) X') (x : X')
    (hx : (partsOf ho p hs c c₂ c₁ hD e i).2 = (c'.incl (((partSplit ho p hs i c').toE x).2 : X')).2) {s : Fin (X.B.top + 1) → ℝ} (hsτ : ∀ k : {k // X.isUpper k = i}, s k.1 = ((partSplit ho p hs i c').toE x).1 k) {b : (X.floorPart.sys i).Γ → ℝ × ℝ} (hb : (c'.incl x).2.1 = b) :
    ∃ σ, IsPartDir 𝒜 h D₀ i (b, σ) (C.tanB e).1.2.2 s := by
  obtain ⟨σ, h1⟩ := exists_isPartDir ho p hs c c₂ c₁ C hB hD e i _ hsτ
  have h2 := (congrArg Prod.fst ((congrArg (_ + ·) hx).trans (incl_floorElt ho p hs i c' x).symm)).trans hb
  exact ⟨σ, Eq.subst (motive := fun b => IsPartDir 𝒜 h D₀ i (b, σ) (C.tanB e).1.2.2 s) h2 h1⟩

set_option maxHeartbeats 800000 in
/-- **The constants of the elements `x₂`, `x₁` of the two floors, compared with a direction `t`** at a point `p₀` of the chart with positive gluing parameters: the relations `hz`, `hf₂`, `hf₁` of `CentreSetup.NearFaceCon.isFloorGluing`, with `j = 0` and the shift `t₁` of the lowest floor as the level.
`x₂`, `x₁` have the shifts `t₂`, `t₁` and the slices `y₂`, `y₁` (`hx₂`, `hx₁`), `e` is the vector of variables at the centre with the parameters `(κ (t₂ - t₁), (y₂, y₁))` (`hx`), and `κ φ'(r) = -1`. The direction `t` has the same `ṙ`, `c' - c`, `ϑ` and constants at the free ends as `e` (see `CentreSetup.dtrG_face_read`). -/
theorem floors_const_centre (C : SecCoord X 𝒜 h) (ht : X.B.top = 1) (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hD : CutVanishes D₀ X.condPts)
    (hζ₂ : ∀ k z (y : {y // pF true y}), X.floorPart.val true y.1.1 = z.1.2 → ζK k z = ((θ true k y).1, (θ true k y).2 * (X.floorPart.choice D₀ true y.1).A))
    (hζ₁ : ∀ k z (y : {y // pF false y}), X.floorPart.val false y.1.1 = z.1.1 → ζK k z = ((θ false k y).1, (θ false k y).2 * (X.floorPart.choice D₀ false y.1).A))
    {p₀ t : X.Sp 0} (hr : ∀ l, p₀.1.1 l ≠ 0) {e : (KSrc X 𝒜 h) 0} (htr : t.1.1 = e.1.1) (hte : endRead (ZSp.par t.1.2.2) = endRead (secPar e)) {κ : ℝ} (hκ : ∀ l, κ * deriv Neck.expProfile (p₀.1.1 l) = -1) {x₂ : X₂} {x₁ : X₃} {t₂ t₁ : ℝ} {y₂ y₁}
    (hx₂ : (oneSplit ho p hs ht true c₂).toE x₂ = (t₂, y₂)) (hx₁ : (oneSplit ho p hs ht false c₁).toE x₁ = (t₁, y₁)) (hx : twoFloorsE ho p hs c c₂ c₁ hD ht e = (κ * (t₂ - t₁), (y₂, y₁)))
    {k₂ k₁ : K} {q₂ : {y // ¬pF true y} → ℝ × ℝ} {q₁ : {y // ¬pF false y} → ℝ × ℝ} (hc₂ : (c₂.incl x₂).2.1 = (endSplit (pF true)).symm (q₂, θ true k₂)) (hc₁ : (c₁.incl x₁).2.1 = (endSplit (pF false)).symm (q₁, θ false k₁)) :
    (∀ z, ζK (k₂ - k₁) z = (deriv Neck.expProfile (p₀.1.1 (ifaceIdx X.hB z)) * t.1.1 (ifaceIdx X.hB z) + ((ifPar X.hB z t.1.2.2).2.1 - (ifPar X.hB z t.1.2.2).1), perOf X.B z.1.1 * (ifPar X.hB z t.1.2.2).2.2.2)) ∧
      (∀ y, q₂ y = freeCst hpF 0 p₀ t true y + (t₁, 0)) ∧ ∀ y, q₁ y = freeCst hpF 0 p₀ t false y + (t₁, 0) := by
  have hlt : ∀ l : Fin X.B.top, l = ⟨0, by omega⟩ := fun l => Fin.ext (by have := l.2; change l.1 = 0; omega)
  let l₀ : Fin X.B.top := ⟨0, by omega⟩
  -- the shifts of the floors
  let s : Fin (X.B.top + 1) → ℝ := fun k => bif X.isUpper k then t₂ else t₁
  have e0 : t.1.1 l₀ = -(κ * (t₂ - t₁)) := by
    have h1 : -(e.1.1 l₀) = κ * (t₂ - t₁) := congrArg Prod.fst hx
    rw [htr, ← h1, neg_neg]
  have hs' : ∀ k, s k = X.shDer p₀.1.1 k t.1.1 - X.shDer p₀.1.1 0 t.1.1 + t₁ := fun k => by
    have h1 := X.shDer_succ hr l₀ t.1.1
    have h2 : X.shDer p₀.1.1 l₀.succ t.1.1 - X.shDer p₀.1.1 0 t.1.1 = t₂ - t₁ := by
      refine h1.trans ?_
      rw [e0]; linear_combination -(t₂ - t₁) * hκ l₀
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨l, rfl⟩
    · rw [sub_self, zero_add]; rfl
    · rw [hlt l]
      change t₂ = X.shDer p₀.1.1 l₀.succ t.1.1 - X.shDer p₀.1.1 0 t.1.1 + t₁
      rw [h2]; ring
  -- the elements of the floors
  have hy₂ : (twoPartsIso ho p hs c c₂ c₁ (bldIso c hD e).2).1 = y₂ := congrArg (fun w => w.2.1) hx
  have hy₁ : (twoPartsIso ho p hs c c₂ c₁ (bldIso c hD e).2).2 = y₁ := congrArg (fun w => w.2.2) hx
  have a₂ : X.partLevE ht true ((partSplit ho p hs true c₂).toE x₂).1 = t₂ := congrArg Prod.fst hx₂
  have a₁ : X.partLevE ht false ((partSplit ho p hs false c₁).toE x₁).1 = t₁ := congrArg Prod.fst hx₁
  have b₂ : ((partSplit ho p hs true c₂).toE x₂).2 = y₂ := congrArg Prod.snd hx₂
  have b₁ : ((partSplit ho p hs false c₁).toE x₁).2 = y₁ := congrArg Prod.snd hx₁
  have u : ∀ (i : Bool) (τ : {k // X.isUpper k = i} → ℝ) (k : {k // X.isUpper k = i}), τ k = X.partLevE ht i τ := fun i τ k => congrArg τ ((X.uniqueUpper ht i).uniq k)
  have v₂ : ∀ k : {k // X.isUpper k = true}, s k.1 = ((partSplit ho p hs true c₂).toE x₂).1 k := fun k =>
    (congrArg (fun b => bif b then t₂ else t₁) k.2).trans (a₂.symm.trans (u true _ k).symm)
  have v₁ : ∀ k : {k // X.isUpper k = false}, s k.1 = ((partSplit ho p hs false c₁).toE x₁).1 k := fun k =>
    (congrArg (fun b => bif b then t₂ else t₁) k.2).trans (a₁.symm.trans (u false _ k).symm)
  obtain ⟨σ₂, h₂⟩ := exists_isPartDir_elt ho p hs c c₂ c₁ C hB hD e true c₂ x₂ (congrArg (fun y : X₂ => (c₂.incl y).2) (congrArg Subtype.val (hy₂.trans b₂.symm))) v₂ hc₂
  obtain ⟨σ₁, h₁⟩ := exists_isPartDir_elt ho p hs c c₂ c₁ C hB hD e false c₁ x₁ (congrArg (fun y : X₃ => (c₁.incl y).2) (congrArg Subtype.val (hy₁.trans b₁.symm))) v₁ hc₁
  exact floors_const hpF θ ζK ht hB hζ₂ hζ₁ hr (hte.trans (congrArg endRead (par_tanB C e)).symm) hs' h₂ h₁

end Floors

end ChartData

/-! ## 4. The direction at an object near the building -/

namespace CentreSetup

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x y : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet} {S : CentreSetup a 𝔉 bp hy}
  {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u}
  {C₁ : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C₁} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C₁ Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V')
  (hyT : y ∈ T.V) (hyN : (T.pt y).1 ∈ Fch.N) {A : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (d : FillData A) (hp : d.p = (ChartTriv.faceData Fch hV hyT hy hyN).param.dr)
  {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y).1 (T.pt y).2)} (C : Perturbation.Change S.T.i.X T.i.X (T.pt y).2 Φ₀) (hI : S.IsIdOf hyT Φ₀)

include hp in
/-- The projection of `e` is the first component of `d.totA e`. -/
theorem totA_face (e : (KSrc T.i.X 𝒜 h) 0) : (d.totA e).1.1 = (ChartTriv.faceData Fch hV hyT hy hyN).param.dr e :=
  congrArg (fun L : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] (KSrc T.i.X 𝒜 h) 0 => L e) hp

include hI in
/-- **The direction `t` at `y` which corresponds to `e`**: it belongs, in the chart `T`, to the component of `d.totA e` in the image of the projection. It has the `ṙ`, the variation of the domain, and `c' - c`, `ϑ` and the constants at the free ends of `e`. -/
theorem dtrG_face_read (e : (KSrc T.i.X 𝒜 h) 0) {t : T.i.X.Sp 0} (ht : t = S.dtrG C (S.Dgc (Reads.tanChange (p' := S.T.centrePt S.T.mem hy) (faceTan Fch hV hyT hyN d hp) S.M.tan (d.totA e).1))) :
    t.1.1 = e.1.1 ∧ t.2 = e.2 ∧ endRead (ZSp.par t.1.2.2) = endRead (secPar e) := by
  have hz := (ChartTriv.faceData Fch hV hyT hy hyN).param.cen_memU
  have h1 := totA_face Fch hV hyT hyN d hp e
  have h2 := ht.trans (dtrG_face Fch hV hyT hyN d hp C hI (d.totA e).1)
  subst h2
  refine ⟨(Fch.scDeriv_par_r hz _).trans ?_, (Fch.scDeriv_par_v hz _).trans ?_, (Fch.endRead_scDeriv hz _).trans ?_⟩
  · exact (congrArg (fun q : (KSrc T.i.X 𝒜 h) 0 => q.1.1) h1).trans (Fch.dr_r hz e)
  · exact (congrArg (fun q : (KSrc T.i.X 𝒜 h) 0 => q.2) h1).trans (Fch.dr_v hz e)
  · exact congrArg endRead ((congrArg secPar h1).trans (Fch.secPar_dr hz e))

end CentreSetup

end Centre

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["incl_cutSplit", "partsOf", "pairS_partsOf", "var_part", "derMap_part", "const_part", "exists_isPartDir", "incl_floorElt", "par_tanB", "exists_isPartDir_elt", "floors_const_centre", "totA_face", "dtrG_face_read"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
