import SFT.Orientation.NeckCentreValue
import SFT.Orientation.ChartFloorForm
import SFT.Orientation.UnionConst
import SFT.Orientation.VariationsPar
import SFT.Orientation.MatchClose
import SFT.Orientation.FloorConstants

/-!
# The operator at a building with two floors on the sections with equal constants, in the form for the gluing

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `X` be a chart centred at a building with two floors and without nodes. The variables of the chart are, in the coordinates `s = twoFloorsE ∘ (1 + N)`, the gluing parameter and the elements of the slices of the two floors. The operators `T₂`, `T₁` of the floors have as variables a decaying section and the constants `k ∈ K` at the interface, on both floors the same space `K`.
An element `y` of the slices without variations, with the constants `0` at the free ends and with equal constants at the interface is a pair of sections of the floors which can be glued.

* `floorExt_of_reps`: the operator with the constants at the interface in other coordinates, from the sections for which the elements stand.
* **`ChartData.isEq_of_common`**: the direction `s⁻¹ (0, y)` changes neither the gluing parameter nor the domain, and has equal constants at the interface.
* **`ChartData.floorOp_of_common`**: the linearization at the centre takes `s⁻¹ (0, y)` to the values of `T₂`, `T₁`, without a compact term.
* **`ChartData.dTot_of_common`**: the field of `s⁻¹ (0, y)` on a floor is the section of this floor.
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

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. One floor -/

section Floor

variable {X : NodedSurface} {W : EndSystem X} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (ho : HasOrbitEnds W J a u) (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  (p : W.Γ → Prop) [DecidablePred p]

/-- The operator with the constants at the interface is `floorMapOp` with the constants `0` at the free ends. -/
theorem floorMapOp_endSplit (w : ((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × ({x // p x} → ℝ × ℝ)) :
    (floorMapOp 𝒜 h ho D₀ hℓ m).1 ((endSplit p).symm (0, w.2), w.1) = (floorExt 𝒜 h ho D₀ hℓ m p).1 w := by
  obtain ⟨y, k⟩ := w
  rw [floorExt_apply]
  exact (floorMapOp_eq 𝒜 h ho D₀ hℓ m _).trans (add_comm _ _)

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]

/-- **The operator with the constants `k ∈ K`**, `(w, k) ↦ D w + c₀ k`, is `floorExt` in the coordinates `e`, if `e (w, k)` stands for `w + ξ k` and `c₀ k` is the form of `ξ k`. -/
theorem floorExt_of_reps {ξ : K →ₗ[ℝ] X.S → ℝ × (ι → ℝ)} {c₀ : K →L[ℝ] (mapBundle 𝒜 h).sp ℓ hℓ m} (hξ : ∀ k, ∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) ∞ (ξ k) y) (hc : ∀ k y, (mapBundle 𝒜 h).ev hℓ m y (c₀ k) = (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (ξ k) y)
    (e : (((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × K) ≃L[ℝ] (((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × ({x // p x} → ℝ × ℝ)))
    (he : ∀ v, Reps m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ ((endSplit p).symm (0, (e v).2), (e v).1) fun y => sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y v.1 + ξ v.2 y) (v) :
    (floorExt 𝒜 h ho D₀ hℓ m p).1 (e v) = (rowOp c₀ (floorSec 𝒜 h ho hℓ m)).1 v := by
  rw [← floorMapOp_endSplit, show v = (v.1, v.2) from rfl, rowOp_apply]
  refine (mapBundle 𝒜 h).ev_inj (hℓ := hℓ) fun y => ?_
  rw [map_add, hc]
  refine ((D₀.fields 𝒜 h).crFull_ev (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m _ _ y).trans ?_
  have h1 : (floorSec 𝒜 h ho hℓ m).1 v.1 = (crF m (isMatched_mapBundle 𝒜 h) hℓ (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h ho)).1 v.1 := rfl
  rw [h1, crF_apply]
  have h2 : ∀ y ∉ W.pts, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) (fun y => sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y v.1) y := fun y hy => mdiff_sev (isMatched_mapBundle 𝒜 h) hℓ (hℓ.trans (Nat.le_succ ℓ)) m v.1 hy
  refine (congrFun (cr_congr_off fun z hz => he v z hz) y).trans ?_
  exact cr_add _ h2 (fun y hy => (hξ v.2 y hy).mdifferentiableAt (by simp)) y

end Floor

attribute [local instance] fintypeFreeX

/-! ## 2. Two floors -/

namespace ChartData

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}

variable [Fintype (endSystem δ X.hB).Γ] [∀ i, Fintype (X.floorPart.sys i).Γ]

variable (𝒜 h) in
/-- The decaying sections on a part of the building. -/
abbrev PartSec (i : Bool) : Type := (sec (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (2 + 1) (Nat.le_succ 2)) 0

variable (𝒜 h) in
/-- The forms on a part of the building. -/
abbrev PartForm (i : Bool) : Type := ((mapBundle 𝒜 (X.floorPart.restr_map h i)).sp 2 (le_refl 2)) 0

variable {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u}
  {ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u} {p : ∀ i, (X.floorPart.surf i).S}
  {𝒱 : DomainVar X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar} {hs : 𝒱.IsDivided X.floorPart}
  {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] {c : ConstraintCut ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₁}
  {X₂ X₃ : Type} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [CompleteSpace X₃] {c₂ : ConstraintCut (partConV 𝒜 h D₀ 𝒱 true) X₂} {c₁ : ConstraintCut (partConV 𝒜 h D₀ 𝒱 false) X₃}
  {pF : ∀ i, (X.floorPart.sys i).Γ → Prop} [∀ i, DecidablePred (pF i)] {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  -- the sections of the parts with the constants in `K`
  (e : ∀ i, (PartSec 𝒜 h i × K) ≃L[ℝ] (PartSec 𝒜 h i × ({y // pF i y} → ℝ × ℝ)))

variable (D₀) in
/-- The element of the part `i` with the constants `0` at the free ends, for a section and the constants `k` at the interface. -/
def partElt (i : Bool) (w : PartSec 𝒜 h i × K) : Dom ((X.floorPart.sys i).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (le_refl 2) := ((endSplit (pF i)).symm (0, (e i w).2), (e i w).1)

variable [IsEmpty (FloorNode X.B)]

section Common

set_option maxHeartbeats 1600000

variable {hD : CutVanishes D₀ X.condPts} {ht : X.B.top = 1} {N : (KSrc X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0} {hN : ∀ q, N (N q) = 0}
  {q : (KSrc X 𝒜 h) 0} {y : CutPair.Ker c₂ ((X.floorLev.restr (𝒰 := X.floorPart) (ϖ := X.isUpper) X.mem_floorPart true).lev 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h true)) ((X.floorPart.choice D₀ true).fields 𝒜 (X.floorPart.restr_map h true)) (le_refl 2)) ×
    CutPair.Ker c₁ ((X.floorLev.restr (𝒰 := X.floorPart) (ϖ := X.isUpper) X.mem_floorPart false).lev 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h false)) ((X.floorPart.choice D₀ false).fields 𝒜 (X.floorPart.restr_map h false)) (le_refl 2))}
  (hq : (unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht) q = (0, y)) {w : ∀ i, PartSec 𝒜 h i × K} (h₂ : c₂.incl (y.1 : X₂) = (0, partElt e true (w true))) (h₁ : c₁.incl (y.2 : X₃) = (0, partElt e false (w false)))

include hq in
/-- The gluing parameter does not change. -/
theorem common_r : (q + N q).1.1 = 0 := by
  have h1 : X.paramE ht (bldIso c hD (q + N q)).1 = 0 := congrArg Prod.fst hq
  exact (X.paramE ht).map_eq_zero_iff.1 h1

include hq in
/-- The variables of the direction, and the elements of the floors. -/
theorem lamOp_common : pairS 𝒜 h ho D₀ (le_refl 2) 0 X.floorPart (DomainVar.partE hs) (c₂.incl (y.1 : X₂), c₁.incl (y.2 : X₃)) = X.lamOp 𝒜 h (q + N q) := by
  have h1 : twoPartsIso ho p hs c c₂ c₁ (bldIso c hD (q + N q)).2 = y := congrArg Prod.snd hq
  rw [← h1]
  exact ((cutPair_floors 𝒜 h ho D₀ (le_refl 2) 0 X.floorPart p 𝒱 (DomainVar.partE hs) (DomainVar.partE_val _) pts_subset_markedB (X.pointCon 𝒜) (ϖ := X.isUpper) X.mem_floorPart).incl_iso c c₂ c₁ _).trans (incl_bldProj c hD _)

include hq h₂ h₁ in
theorem lamOp_common' : X.lamOp 𝒜 h (q + N q) = (0, domS X.floorPart 𝒜 h ho D₀ (le_refl 2) 0 fun i => partElt e i (w i)) := by
  rw [← lamOp_common hq, h₂, h₁]
  refine Prod.ext ?_ ?_
  · rw [pairS_fst]
    exact (congrArg (DomainVar.partE hs) (funext fun i => by cases i <;> rfl)).trans (map_zero _)
  · exact congrArg (domS X.floorPart 𝒜 h ho D₀ (le_refl 2) 0) (funext fun i => by cases i <;> rfl)

variable (hNp : ∀ q, (N q).1.1 = 0 ∧ (N q).2 = 0 ∧ SecSp.par (secO (N q)) = 0)

include hq h₂ h₁ hNp in
/-- **The field of the direction on a floor** is the section of this floor. -/
theorem dTot_of_common {C : SecCoord X 𝒜 h} (hNd : ∀ q, ∀ y ∉ (endSystem δ X.hB).pts, dTot C (kcen X 𝒜 h) y q = fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y (X.lamOp 𝒜 h (q + N q)).2) (i : Bool) {z : (X.floorPart.surf i).S} (hz : z ∉ (X.floorPart.sys i).pts) :
    dTot C (kcen X 𝒜 h) (X.floorPart.val i z) q = fullEv 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2) z (partElt e i (w i)) := by
  rw [hNd q _ fun h1 => hz ((pts_restr (X.floorPart.sat i)).2 h1), lamOp_common' e hq h₂ h₁]
  exact domS_apply X.floorPart 𝒜 h ho D₀ (le_refl 2) 0 _ i hz

variable {T : ∀ i, FredholmOp (PartSec 𝒜 h i × K) (PartForm 𝒜 h i)} (hT : ∀ i v, (floorExt 𝒜 (X.floorPart.restr_map h i) (X.floorPart.restr_ends ho i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (pF i)).1 (e i v) = (T i).1 v)

include hq h₂ h₁ hT in
/-- The operator of the floors on the variables of the direction. -/
theorem floorMapOp_common : twoPartsForm (𝒜 := 𝒜) (h := h) ((floorMapOp 𝒜 h ho D₀ (le_refl 2) 0).1 (X.lamOp 𝒜 h (q + N q)).2) = ((T true).1 (w true), (T false).1 (w false)) := by
  have h3 : (isSplit_map 𝒜 h X.floorPart).formU (le_refl 2) 0 ((T true).1 (w true), (T false).1 (w false)) = (floorMapOp 𝒜 h ho D₀ (le_refl 2) 0).1 (domS X.floorPart 𝒜 h ho D₀ (le_refl 2) 0 fun i => partElt e i (w i)) := by
    have h4 : (fun i => partElt e i (w i)) = boolE (fun i => Dom ((X.floorPart.sys i).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (le_refl 2)) (partElt e true (w true), partElt e false (w false)) := funext fun i => by cases i <;> rfl
    rw [h4, ← hT, ← hT, ← floorMapOp_endSplit, ← floorMapOp_endSplit]
    exact (floorMapOp_pairDom 𝒜 h ho D₀ (le_refl 2) 0 X.floorPart (partElt e true (w true), partElt e false (w false))).symm
  rw [lamOp_common' e hq h₂ h₁, twoPartsForm, ← h3]
  exact ContinuousLinearEquiv.symm_apply_apply _ _

/-! ## 3. The constants at the interface -/

variable (hpF : ∀ i (y : (X.floorPart.sys i).Γ), pF i y ↔ X.floorPart.val i y.1 ∉ X.B.neg ∪ X.B.pos) (ζK : K ≃L[ℝ] (IfacePair X.B → ℝ × ℝ)) (hww : (w true).2 = (w false).2)
  (hζ₂ : ∀ v z (y : {y // pF true y}), X.floorPart.val true y.1.1 = z.1.2 → ζK v.2 z = (((e true v).2 y).1, ((e true v).2 y).2 * (X.floorPart.choice D₀ true y.1).A))
  (hζ₁ : ∀ v z (y : {y // pF false y}), X.floorPart.val false y.1.1 = z.1.1 → ζK v.2 z = (((e false v).2 y).1, ((e false v).2 y).2 * (X.floorPart.choice D₀ false y.1).A))

include hq h₂ h₁ hNp hpF hζ₂ hζ₁ hww in
/-- **The direction of a pair of sections which can be glued** changes neither the gluing parameter nor the domain, and has equal constants at the interface. The number of the necks is arbitrary. -/
theorem isEq_of_common : IsEq q := by
  have hl := lamOp_common' e hq h₂ h₁
  have hv : (q + N q).2 = 0 := congrArg Prod.fst hl
  have hpar : SecSp.par (secO (q + N q)) = SecSp.par (secO q) := by
    have h3 : secO (q + N q) = secO q + secO (N q) := map_add (kerIncl X 𝒜 h 0) _ _
    rw [h3]
    exact (congrArg (SecSp.par (secO q) + ·) (hNp q).2.2).trans (add_zero _)
  have hc : ∀ (i : Bool) (y : {y // pF i y}) (ed : PEnd X.B), X.floorPart.val i y.1.1 = ed.pt → endConst (SecSp.par (secO q)) ed = (e i (w i)).2 y := fun i y ed he => by
    have k1 : X.constEquiv (SecSp.par (secO q)) = X.floorPart.constE.symm fun i => (partElt e i (w i)).1 := by
      rw [← domS_eq 𝒜 h ho D₀ (le_refl 2) 0 X.floorPart, ← hpar]
      exact congrArg (fun z => z.2.1) hl
    have k2 : X.floorPart.constE (X.constEquiv (SecSp.par (secO q))) i y.1 = (partElt e i (w i)).1 y.1 := by
      rw [k1]
      exact congrFun (congrFun (X.floorPart.constE.apply_symm_apply _) i) y.1
    have k3 : X.floorPart.constE (X.constEquiv (SecSp.par (secO q))) i y.1 = endConst (SecSp.par (secO q)) ed :=
      congrArg (endConst (SecSp.par (secO q))) (X.endAt_eq he.symm)
    rw [← k3, k2]
    exact congrFun (congrArg Prod.snd ((endSplit (pF i)).apply_symm_apply (0, (e i (w i)).2))) y
  have key : ∀ z : IfacePair X.B, (endConst (SecSp.par (secO q)) (.inr (.inl z))).1 = (endConst (SecSp.par (secO q)) (.inl z)).1 ∧ (endConst (SecSp.par (secO q)) (.inr (.inl z))).2 = -(endConst (SecSp.par (secO q)) (.inl z)).2 := fun z => by
    obtain ⟨⟨y₂, k₂⟩, ⟨y₁, k₁⟩⟩ := X.exists_ifaceEnds ht hpF z
    have eT : perOf X.B z.1.2 = perOf X.B z.1.1 := by rw [perOf, perOf, X.hB.orbit_iface _ _ z.2]
    have a₂ : (X.floorPart.choice D₀ true y₂.1).A = -1 * perOf X.B z.1.1 := by
      have h3 : (⟨X.floorPart.val true y₂.1.1, y₂.1.2⟩ : (endSystem δ X.hB).Γ) = ⟨PEnd.pt (B := X.B) (.inr (.inl z)), PEnd.pt_mem (.inr (.inl z))⟩ := Subtype.ext k₂
      refine ((congrArg (fun z => (D₀ z).A) h3).trans (X.slope_centre D₀ _)).trans ?_
      rw [X.endAt_eq (e := .inr (.inl z)) rfl]
      exact congrArg (-1 * ·) eT
    have a₁ : (X.floorPart.choice D₀ false y₁.1).A = 1 * perOf X.B z.1.1 := by
      have h3 : (⟨X.floorPart.val false y₁.1.1, y₁.1.2⟩ : (endSystem δ X.hB).Γ) = ⟨PEnd.pt (B := X.B) (.inl z), PEnd.pt_mem (.inl z)⟩ := Subtype.ext k₁
      refine ((congrArg (fun z => (D₀ z).A) h3).trans (X.slope_centre D₀ _)).trans ?_
      rw [X.endAt_eq (e := .inl z) rfl]; rfl
    have h4 := (hζ₂ (w true) z y₂ k₂).symm.trans ((congrArg (fun k => ζK k z) hww).trans (hζ₁ (w false) z y₁ k₁))
    rw [hc true y₂ (.inr (.inl z)) k₂, hc false y₁ (.inl z) k₁]
    have hT0 := (perOf_pos (B := X.B) z.1.1).ne'
    refine ⟨(congrArg Prod.fst h4 :), mul_right_cancel₀ hT0 ?_⟩
    have h5 := congrArg Prod.snd h4
    dsimp only at h5
    rw [a₂, a₁] at h5
    linarith
  have hr : (q + N q).1.1 = q.1.1 := (congrArg (q.1.1 + ·) (hNp q).1).trans (add_zero _)
  have hv' : (q + N q).2 = q.2 := (congrArg (q.2 + ·) (hNp q).2.1).trans (add_zero _)
  refine ⟨hr.symm.trans (common_r hq), Subsingleton.elim _ _, hv'.symm.trans hv, fun z => ?_, fun z => ?_⟩
  · exact sub_eq_zero.1 ((phaseDiff_eq (SecSp.par (secO q)) z (X.hB.covOf_eq z)).1.trans (sub_eq_zero.2 (key z).1))
  · refine (phaseDiff_eq (SecSp.par (secO q)) z (X.hB.covOf_eq z)).2.trans ?_
    rw [(key z).2, neg_neg, sub_self]

/-! ## 4. The linearization at the centre -/

include hq h₂ h₁ hNp hpF hζ₂ hζ₁ hww hT in
/-- **The linearization at the centre on a pair of sections which can be glued**: its values are those of the operators of the two floors. -/
theorem floorOp_of_common {C : SecCoord X 𝒜 h} (hNd : ∀ q, ∀ y ∉ (endSystem δ X.hB).pts, dTot C (kcen X 𝒜 h) y q = fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y (X.lamOp 𝒜 h (q + N q)).2)
    {Fc : FibreChange C} {D : X.CRData} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰) {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (D₁ : X.FormData)
    (hf : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trU Fch.r) fun q => f (kcen X 𝒜 h + q)) (hfs : ∀ p ∈ Fch.r.retract, f p = Fc.A (C.fwd (inclK p)) (D.s (C.fwd (inclK p)))) :
    valE (twoFloorsF 𝒜 h) (Fch.floorOp (cxData D₁ 𝒜) f 0 q) = ((T false).1 (w false), (T true).1 (w true)) := by
  rw [Fch.floorOp_centre ho D₁ hf hfs hNd (isEq_of_common e hq h₂ h₁ hNp hpF ζK hww hζ₂ hζ₁)]
  have h3 := floorMapOp_common e hq h₂ h₁ hT
  exact Prod.ext (congrArg Prod.snd h3) (congrArg Prod.fst h3)

end Common

end ChartData

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["common_r", "lamOp_common", "lamOp_common'", "dTot_of_common", "floorMapOp_common", "isEq_of_common", "floorOp_of_common"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
