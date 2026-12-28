import SFT.Orientation.CurveRelation
import SFT.Orientation.JoinWords

/-!
# The floors of the building at the centre of a chart as their curves

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8 and Proposition 1.7.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 15 and §18.3–18.4.

The building at the centre of a chart has two parts, the lowest floor and the floors above it. On each part the operator is the operator of the curves plus an isomorphism over the trivial cylinders, and the orientation is the one of the curves up to the Koszul sign which moves the ends of the cylinders behind the ends of the curves.

* `ChartData.IsSplitWord`: the word in which the ends of the curves come first and then, in pairs, the ends of the trivial cylinders.
* `Building.IsLetters.isSplitWord_upp`, `Building.IsLetters.isSplitWord_low`: the words `uppSplit` and `lowSplit` of a joined building are such words.
* **`ChartData.hasFactor_part`**: the statement for a part, with any data on the curves and in the coordinates of any operator which is isomorphic to the one of the curves.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks CylEnd NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition ChartData SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] Classical.propDecidable
attribute [local instance] ChartData.finEnds

/-! ## 1. The words -/

namespace ChartData

variable (X : ChartData δ)

/-- **`w` is the word of the part `i` with the trivial cylinders split off**: `val` are the points of the curves in the order `lA`, and for every numbering `pp`, `nn` of the ends of the trivial cylinders of the part there is an order `lC` of the cylinders for which `w` consists of `lA` and of the pairs of ends of the cylinders. `ψ` takes the points of the building to letters. -/
def IsSplitWord {S : Type} (ψ : X.Srf.S → S) (i : Bool) {A : Type} (val : A → X.Srf.S) (lA : List A) (w : List S) : Prop :=
  ∀ {C B : Type} (iB : B → X.Srf.S) (pp nn : C → B), (Injective fun c => iB (pp c)) → (∀ c, X.B.IsCylPair (iB (nn c)) (iB (pp c)) ∧ iB (pp c) ∈ X.floorPart.U i) → (∀ q r, X.B.IsCylPair q r → r ∈ X.floorPart.U i → ∃ c, iB (pp c) = r) →
    ∃ lC : List C, lC.Nodup ∧ (∀ c, c ∈ lC) ∧ lA.map (fun x => ψ (val x)) ++ (pairList pp nn lC).map (fun x => ψ (iB x)) = w

variable {X}

/-- In a building with two floors the upper part is the floor `1` and the lower part the floor `0`. -/
theorem mem_floorPart_iff (ht : X.B.top = 1) (x : X.Srf.S) : (x ∈ X.floorPart.U true ↔ X.B.floor x = 1) ∧ (x ∈ X.floorPart.U false ↔ X.B.floor x = 0) := by
  have h1 : X.B.floor x ≤ 1 := ht ▸ X.hB.floor_le x
  have e : ∀ i, x ∈ X.floorPart.U i ↔ decide (0 < X.B.floor x) = i := fun i => Iff.rfl
  rw [e, e, decide_eq_true_iff, decide_eq_false_iff_not]
  omega

end ChartData

namespace Building.IsLetters

open Weyl

variable {X : ChartData δ} {bp : orbits H → Q} {v u β : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {f : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β} {d : Deco bp v} {d' : Deco bp u}
  {φ : CylLetter (v.dom.S ⊕ u.dom.S) → β.dom.S} {ψ : X.Srf.S → β.dom.S} (hψ : Bijective ψ) (hc : ∀ q r, β.data.IsCylPair (ψ q) (ψ r) ↔ X.B.IsCylPair q r) (hf : ∀ x, β.data.floor (ψ x) = X.B.floor x) (ht : X.B.top = 1)

include hψ hc hf ht

/-- **The word of the upper floor.** -/
theorem isSplitWord_upp (h : IsLetters f d d' φ) (nu : ∀ y, ¬ u.data.IsTrivialCyl y) {A : Type} {val : A → X.Srf.S} {lA : List A} (hA : lA.map (fun x => ψ (val x)) = d'.ends.map fun y => f.φ.φ (joinUpp hv hu M y)) :
    X.IsSplitWord ψ true val lA ((uppSplit M d d').map φ) := by
  intro C B iB pp nn h1 h2 h3
  obtain ⟨lC, a, b, e⟩ := h.exists_split_upp nu (pt := ψ) (iA := val) (iB := iB) hA (pp := pp) (nn := nn) (fun c c' e => h1 (hψ.1 e)) (fun c => ⟨(hc _ _).2 (h2 c).1, (hf _).trans (((mem_floorPart_iff ht _).1).1 (h2 c).2)⟩) fun q r hqr hr => by
    obtain ⟨q, rfl⟩ := hψ.2 q
    obtain ⟨r, rfl⟩ := hψ.2 r
    obtain ⟨c, hc'⟩ := h3 q r ((hc _ _).1 hqr) (((mem_floorPart_iff ht _).1).2 ((hf r).symm.trans hr))
    exact ⟨c, congrArg ψ hc'⟩
  refine ⟨lC, a, b, ?_⟩
  rw [← e, List.map_append, List.map_map, List.map_map]; rfl

/-- **The word of the lower floor.** -/
theorem isSplitWord_low (h : IsLetters f d d' φ) (nv : ∀ y, ¬ v.data.IsTrivialCyl y) {A : Type} {val : A → X.Srf.S} {lA : List A} (hA : lA.map (fun x => ψ (val x)) = d.ends.map fun y => f.φ.φ (joinLow hv hu M y)) :
    X.IsSplitWord ψ false val lA ((lowSplit M d d').map φ) := by
  intro C B iB pp nn h1 h2 h3
  obtain ⟨lC, a, b, e⟩ := h.exists_split_low nv (pt := ψ) (iA := val) (iB := iB) hA (pp := pp) (nn := nn) (fun c c' e => h1 (hψ.1 e)) (fun c => ⟨(hc _ _).2 (h2 c).1, (hf _).trans (((mem_floorPart_iff ht _).2).1 (h2 c).2)⟩) fun q r hqr hr => by
    obtain ⟨q, rfl⟩ := hψ.2 q
    obtain ⟨r, rfl⟩ := hψ.2 r
    obtain ⟨c, hc'⟩ := h3 q r ((hc _ _).1 hqr) (((mem_floorPart_iff ht _).2).2 ((hf r).symm.trans hr))
    exact ⟨c, congrArg ψ hc'⟩
  refine ⟨lC, a, b, ?_⟩
  rw [← e, List.map_append, List.map_map, List.map_map]; rfl

end Building.IsLetters

/-! ## 2. The parts of the building -/

namespace ChartData

variable {X : ChartData δ} {𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u}

variable (X) in
/-- The levels of a part. -/
abbrev partLev (i : Bool) := X.floorLev.restr (𝒰 := X.floorPart) (ϖ := X.isUpper) X.mem_floorPart i

set_option maxHeartbeats 2000000 in
/-- **A part of the building is its curves plus an isomorphism over the trivial cylinders**, for any data on the curves: levels `𝓁'` with other anchors, points `𝒦'`, coordinates `D'` at the punctures, variations `𝒱'`, a description `c'` of the constraints and an order `lA` of the punctures. The operator of the curves may be replaced by any operator `T'` which is
isomorphic to it by `nc`; then the orientation of `T'` is `glue nc (floorSurfOr …)`. `S₀` is the operator of the part, possibly with another splitting of the shifts, with the orientation `o₀`. The order `l₁` of the punctures of the part is the word `w`, and the exponent of the sign is the Koszul exponent from `l₀` to `l₁`. -/
theorem hasFactor_part (𝒜 : Ambient J (SFT.Filler.emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u) [∀ i, Fintype (X.floorPart.sys i).Γ] (i : Bool) [∀ j, Fintype ((X.partLev i).cylPart.sys j).Γ]
    {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (hU : 𝒪.Uses 𝔉 0) {ray : X.Srf.S → E2} (hm : 𝒪.Marked ray) (hO : ∀ y : (endSystem δ X.hB).Γ, X.B.orbit y.1 = some (𝒪.at_ y)) (ho : ∀ q p, X.B.IsCylPair q p → X.B.IsOrbitCyl p q) (hr : ∀ q p, X.B.IsCylPair q p → (ray q, ray p) ∈ X.Srf.cylAngle q p) (ht0 : 0 < X.B.top)
    -- the variations and the constraints of the part
    {V₁ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] (𝒱₁ : DomainVar (X.floorPart.surf i).j (X.floorPart.val i ⁻¹' {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z}) V₁) (hW₁ : (X.floorPart.sys i).pts ⊆ (X.floorPart.val i ⁻¹' {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z}))
    (ht : (X.partCon 𝒜 i).IsTransversal (SFT.Filler.emC X.L) (fun y => X.B.a (X.floorPart.val i y)) (fun y => X.B.u (X.floorPart.val i y))) {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut ((X.partCon 𝒜 i).conV 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 V₁) X₁)
    (τ : Orientation.Or (Orientation.zK ({k // X.isUpper k = i} → ℝ)))
    -- the data on the curves
    {𝓁' : FloorLevels ((X.partLev i).cylPart.sys true) {k // X.isUpper k = i}} (hfl : 𝓁'.fl = ((X.partLev i).onPart (X.partLev i).anchor_cylPart).fl) (hcyl : 𝓁'.cyl = ((X.partLev i).onPart (X.partLev i).anchor_cylPart).cyl) {P' : Type} [Fintype P'] {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)] [∀ p, CompleteSpace (N' p)]
    {𝒦' : PointCon 𝓁' (Fin X.N) P' N'} (D' : PunctChoice ((X.partLev i).cylPart.sys true) J (fun y => X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val true y))) (fun y => X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val true y)))) {Z' : Set ((X.partLev i).cylPart.surf true).S} {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V'] (𝒱' : DomainVar ((X.partLev i).cylPart.surf true).j Z' V')
    (hW' : ((X.partLev i).cylPart.sys true).pts ⊆ Z') (ht' : 𝒦'.IsTransversal (SFT.Filler.emC X.L) (fun y => X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val true y))) (fun y => X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val true y)))) {X₄ : Type} [NormedAddCommGroup X₄] [NormedSpace ℝ X₄] [CompleteSpace X₄] (c' : ConstraintCut (𝒦'.conV 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) D' (le_refl 2) 0 V') X₄)
    (hZ' : Z' = (X.partLev i).cylPart.val true ⁻¹' (X.floorPart.val i ⁻¹' X.B.special) ∪ range 𝒦'.pt) (hP' : ∀ p, 𝒦'.pt p ∉ (X.partLev i).cylPart.val true ⁻¹' (X.floorPart.val i ⁻¹' X.B.special)) (hol' : holFields ((X.partLev i).cylPart.surf true).j Z' = ⊥)
    -- the operator to which the one of the curves is isomorphic
    {E₂ F₂ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] {T' : FredholmOp E₂ F₂}
    {α : LinearMap.ker (cutLevel c' (𝓁'.lev 0 (isMatched_mapBundle 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true)) (D'.fields 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true)) (le_refl 2)) : X₄ →ₗ[ℝ] {k // X.isUpper k = i} → ℝ) ≃L[ℝ] E₂} {γ : (mapBundle 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true)).sp 2 (le_refl 2) 0 ≃L[ℝ] F₂}
    (nc : Orientation.Near α γ (floorSplit 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) ((X.partLev i).cylPart.orbits (X.floorPart.orbits 𝒪 i) true).hasOrbitEnds D' (le_refl 2) 0 𝒱' 𝒦' hW' c').op T') {l₀ : List (X.floorPart.sys i).Γ} (hl : l₀.Nodup) (hl' : ∀ x, x ∈ l₀) {lA : List ((X.partLev i).cylPart.sys true).Γ} (hA : lA.Nodup) (hA' : ∀ x, x ∈ lA)
    -- the operator of the part and the word
    {S₀ : FredholmOp (LinearMap.ker (cutLevel c ((X.partLev i).lev 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2)) : X₁ →ₗ[ℝ] {k // X.isUpper k = i} → ℝ)) ((mapBundle 𝒜 (X.floorPart.restr_map h i)).sp 2 (le_refl 2) 0)}
    (k : ∀ y, S₀.1 (ContinuousLinearEquiv.refl ℝ _ y) = ContinuousLinearEquiv.refl ℝ _ ((floorSplit 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 𝒱₁ (X.partCon 𝒜 i) hW₁ c).op.1 y))
    {o₀ : Orientation.Or S₀} (ho₀ : conjOr (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) k (floorSurfOr 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 𝒱₁ (X.partCon 𝒜 i) hW₁ ht c τ (hU.part i) hl hl') = o₀)
    {S : Type} {ψ : X.Srf.S → S} {w : List S} (hw : X.IsSplitWord ψ i (fun x : ((X.partLev i).cylPart.sys true).Γ => X.floorPart.val i ((X.partLev i).cylPart.val true x.1)) lA w) :
    ∃ l₁ : List (X.floorPart.sys i).Γ, l₁.map (fun x => ψ (X.floorPart.val i x.1)) = w ∧ l₁.Perm l₀ ∧
      Orientation.HasFactor S₀ T' o₀ (glue nc (floorSurfOr 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) D' (le_refl 2) 0 𝒱' 𝒦' hW' ht' c' τ ((hU.part i).part true) hA hA')) (Weyl.koszulExp (ptPr (X.floorPart.orbits 𝒪 i) 𝔉) l₀ l₁)
        (fun x z => IsRelatedOnPart 𝒜 (X.floorPart.restr_map h i) (X.partLev i).cylPart true (X.floorPart.choice D₀ i) D' (le_refl 2) 0 (X.floorPart.val i ⁻¹' X.B.special) 𝒱₁ 𝒱' (X.partLev i) (c.incl ((floorSplit 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 𝒱₁ (X.partCon 𝒜 i) hW₁ c).incl x)) (c'.incl ((floorSplit 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) ((X.partLev i).cylPart.orbits (X.floorPart.orbits 𝒪 i) true).hasOrbitEnds D' (le_refl 2) 0 𝒱' 𝒦' hW' c').incl (α.symm z))))
        (fun f g => ∀ y ∉ ((X.partLev i).cylPart.sys true).pts, ∀ v, (mapBundle 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true)).ev (le_refl 2) 0 y (γ.symm g) v = (mapBundle 𝒜 (X.floorPart.restr_map h i)).ev (le_refl 2) 0 ((X.partLev i).cylPart.val true y) f v) (IsHolAmb ((X.partLev i).cylPart.sys false) 𝒜 (fun y => X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val false y))) (fun y => X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val false y)))) := by
  refine Classical.byContradiction fun hG => ?_
  have fin : ∀ l₁ : List (X.floorPart.sys i).Γ, l₁.map (fun x => ψ (X.floorPart.val i x.1)) = w → l₁.Perm l₀ → ¬ (Orientation.HasFactor S₀ T' o₀ (glue nc (floorSurfOr 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) D' (le_refl 2) 0 𝒱' 𝒦' hW' ht' c' τ ((hU.part i).part true) hA hA')) (Weyl.koszulExp (ptPr (X.floorPart.orbits 𝒪 i) 𝔉) l₀ l₁)
        (fun x z => IsRelatedOnPart 𝒜 (X.floorPart.restr_map h i) (X.partLev i).cylPart true (X.floorPart.choice D₀ i) D' (le_refl 2) 0 (X.floorPart.val i ⁻¹' X.B.special) 𝒱₁ 𝒱' (X.partLev i) (c.incl ((floorSplit 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 𝒱₁ (X.partCon 𝒜 i) hW₁ c).incl x)) (c'.incl ((floorSplit 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) ((X.partLev i).cylPart.orbits (X.floorPart.orbits 𝒪 i) true).hasOrbitEnds D' (le_refl 2) 0 𝒱' 𝒦' hW' c').incl (α.symm z))))
        (fun f g => ∀ y ∉ ((X.partLev i).cylPart.sys true).pts, ∀ v, (mapBundle 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true)).ev (le_refl 2) 0 y (γ.symm g) v = (mapBundle 𝒜 (X.floorPart.restr_map h i)).ev (le_refl 2) 0 ((X.partLev i).cylPart.val true y) f v) (IsHolAmb ((X.partLev i).cylPart.sys false) 𝒜 (fun y => X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val false y))) (fun y => X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val false y))))) := fun l₁ a b c => hG ⟨l₁, a, b, c⟩
  clear hG
  have p₀ : ∀ i, (X.floorPart.surf i).S := fun i => (X.nonempty_floorPart ht0 i).some
  have : Nonempty (X.floorPart.surf i).S := ⟨p₀ i⟩
  have : Nonempty {k // X.isUpper k = i} := by
    obtain ⟨y⟩ := this
    exact ⟨⟨_, (X.mem_floorPart _ i).1 (pval_mem y)⟩⟩
  obtain ⟨z1, z2, z3, z4, z5⟩ := points_part (X := X) X.mem_floorPart i 𝒜 p₀
  have hi : ∀ j, Injective (Partition.IsSplit.pt (X.partLev i).cylPart j) := fun j x y e => Subtype.ext (pval_injective (hU := (X.partLev i).cylPart.closed j) (congrArg (fun w : (X.floorPart.sys i).Γ => w.1) e))
  rcases eq_empty_or_nonempty (X.partLev i).cyl with h0 | hne
  · -- without trivial cylinders
    obtain ⟨lC, -, -, e⟩ := hw (C := Empty) (B := Empty) (fun b => b.elim) (fun b => b.elim) (fun b => b.elim) (fun b => b.elim) (fun b => b.elim) fun q r hqr hrU => by
      obtain ⟨y, rfl⟩ := exists_pval (hU := X.floorPart.closed i) hrU
      exact (h0.subset (show y ∈ (X.partLev i).cyl from (BuildingData.isTrivialCyl_congr (connectedComponent_eq hqr.2.2.1)).1 hqr.2.2.2)).elim
    have hC0 : lC = [] := List.eq_nil_iff_forall_not_mem.2 fun x => x.elim
    subst hC0
    have hx : ∀ x, x ∈ (X.partLev i).cylPart.U true := fun x => (X.partLev i).mem_cylPart_true.2 (h0 ▸ notMem_empty x)
    have hp : (lA.map (Partition.IsSplit.pt (X.partLev i).cylPart true)).Perm l₀ := (List.perm_ext_iff_of_nodup (hA.map (hi true)) hl).2 fun x => ⟨fun _ => hl' x, fun _ => by
      obtain ⟨y, hy⟩ := exists_pval (hU := (X.partLev i).cylPart.closed true) (hx x.1)
      exact List.mem_map.2 ⟨⟨y, show (X.partLev i).cylPart.val true y ∈ (X.floorPart.sys i).Γ by rw [show (X.partLev i).cylPart.val true y = x.1 from hy]; exact x.2⟩, hA' _, Subtype.ext hy⟩⟩
    have key := hasFactor_curves_of_empty 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (hU.part i) 𝒱₁ hW₁ ht c τ hfl hcyl D' 𝒱' hW' ht' c' nc hl hl' hA hA' h0 z5 z1 z2 z3 z4 hZ' hP' hol' k hp
    refine fin (lA.map (Partition.IsSplit.pt (X.partLev i).cylPart true)) ?_ hp (key.congr_or ho₀)
    rw [← e, List.map_map]
    exact (List.append_nil _).symm
  · have hsc := special_cyl_part (X := X) X.mem_floorPart i
    obtain ⟨s, hs, hs', ⟨p⟩, ⟨d, 𝒱, hd, hsub⟩, pp, nn, hC, hC'⟩ := exists_cylinderChoice (𝒪 := (X.floorPart.orbits 𝒪 i)) (𝒦 := X.partCon 𝒜 i) hne z1 z3 hsc (exists_pt_cyl_part X.mem_floorPart i 𝒜)
      (R := fun p n' => X.B.IsCylPair (X.floorPart.val i n'.1) (X.floorPart.val i p.1)) fun y hy => exists_isCylOf_part X.mem_floorPart i hm hO ho hr y hy
    obtain ⟨lC, hn, hm', e⟩ := hw (fun x : ((X.partLev i).cylPart.sys false).Γ => X.floorPart.val i ((X.partLev i).cylPart.val false x.1)) pp nn (fun q q' e => by
        have e1 := pval_injective (hU := (X.partLev i).cylPart.closed false) (pval_injective (hU := X.floorPart.closed i) e)
        exact hC.disj q q' (e1 ▸ mem_connectedComponent)) (fun q => ⟨(hC' q).2.1, pval_mem (hU := X.floorPart.closed i) _⟩)
      fun q' r hqr hrU => exists_eq_pos X.mem_floorPart i hC (fun q => (hC' q).2.1) hqr hrU
    have hp := perm_curveCylinders hl hl' hA hA' hC hn hm'
    have key := hasFactor_curves 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (hU.part i) 𝒱₁ hW₁ ht c τ hfl hcyl D' 𝒱' hW' ht' c' nc hl hl' hA hA' 𝒱 hd p z5 z1 z2 z3 z4 hsc hs hs' hZ' hP' hol' k hC hn hm' hp
    refine fin (lA.map (Partition.IsSplit.pt (X.partLev i).cylPart true) ++ (pairList pp nn lC).map (Partition.IsSplit.pt (X.partLev i).cylPart false)) ?_ hp (key.congr_or ho₀)
    rw [← e, List.map_append, List.map_map, List.map_map]
    exact congrArg₂ (· ++ ·) (List.map_congr_left fun _ _ => rfl) (List.map_congr_left fun _ _ => rfl)

end ChartData

end SFT

/-! The statement of `hasFactor_part` is long. It is left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["hasFactor_part", "partLev", "IsSplitWord"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
