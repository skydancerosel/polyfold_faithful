import SFT.Orientation.CurveCylinderOr
import SFT.Orientation.DividedVariations

/-!
# The orientation of a floor which is a disjoint union

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4 and Lecture 17.

A floor is divided into a part `true`, which contains all anchors, and any other part `false`, without a condition on its curves. The operator of the floor on `{e = 0, ℓ = 0}` is the direct sum of the operator of the part `true` on `{e = 0, ℓ = 0}` and of the operator of the part `false` on `{e = 0}`, where the shift of this
part is one of the variables: the part `false` is placed at any height relative to the anchors.

* `partOr`: the orientation of the operator of a part without anchors on `{e = 0}`.
* **`glue_levelOr_union`**, **`glue_floorLevelOr_union`**: the orientation of the floor is the sum of the two orientations, up to the Koszul sign for the order (punctures of the part `true`, punctures of the part `false`).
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

open NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} [Fintype W.Γ]

section Pair

variable (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) {𝒪 : OrbitData W J a u} (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hU : 𝒪.Uses 𝔉 m)
  (𝒰 : W.Partition Bool) [∀ i, Fintype (𝒰.sys i).Γ] [DecidableEq W.Γ] [∀ i, DecidableEq (𝒰.sys i).Γ] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {V' : Bool → Type} [∀ i, NormedAddCommGroup (V' i)] [∀ i, NormedSpace ℝ (V' i)] [∀ i, FiniteDimensional ℝ (V' i)] [∀ i, CompleteSpace (V' i)]
  {Z : Set X.S} (p : ∀ i, (𝒰.surf i).S) (𝒱 : DomainVar X.j Z V) (κ : (∀ i, V' i) ≃L[ℝ] V) (hκ : ∀ v i (y : (𝒰.surf i).S), (𝒱.A (κ v)).val (𝒰.val i y) = (𝒱.A (κ (Pi.single i (v i)))).val (𝒰.val i y)) (hW : W.pts ⊆ Z)
  {K : Type} [Fintype K] {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] {𝓁 : FloorLevels W K} (𝒦 : PointCon 𝓁 ι P N) (hΥ : ∀ k, ∀ x ∈ 𝓁.Υ k, x ∈ 𝒰.U true)


attribute [local instance] Classical.propDecidable

variable {X₀ X₂ X₁ : Type} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  {lA : List (𝒰.sys true).Γ} (hA : lA.Nodup) (hA' : ∀ x, x ∈ lA) {lB : List (𝒰.sys false).Γ} (hB : lB.Nodup) (hB' : ∀ x, x ∈ lB) {l₀ : List W.Γ} (hl : l₀.Nodup) (hl' : ∀ x, x ∈ l₀)
  (hp : (lA.map (Partition.IsSplit.pt 𝒰 true) ++ lB.map (Partition.IsSplit.pt 𝒰 false)).Perm l₀)

/-- **The orientation of a part without anchors**, on the space `{e = 0}` of the variations of `j`, the constants and the sections. The shift of the part is one of the variables. -/
def partOr (ht : 𝒦.IsTransversal Φ a u) (c₁ : ConstraintCut (cylConV 𝒜 h D₀ hℓ m 𝒰 V' 𝒦) X₁) (o : Or (floorSec 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds hℓ m)) :
    Or (c₁.op (varCol 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ false) (pts_part 𝒰 hW false)) (floorMapOp 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) hℓ m)) :=
  constrOr c₁ _ (vcx (DomainVar.restr 𝒰 p 𝒱 κ hκ false).rot_rot) (ptNormalOr (𝒦.isPtTransversal_ptAt 𝒜 h 𝒰 ht false)) (floorConstOr 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) hℓ m o)

set_option maxHeartbeats 1000000 in
include hl hl' hp in
/-- **The orientation of a floor and of its two parts, for given splittings of the shifts.** The levels have values in any space `Λ` from which the levels of the floors can be read by `σ`. `A` is any isomorphism over the same variables. -/
theorem glue_levelOr_union (ht : 𝒦.IsTransversal Φ a u)
    {c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₀} {c₂ : ConstraintCut ((𝒦.onPart hΥ).conV 𝒜 (𝒰.restr_map h true) (𝒰.choice D₀ true) hℓ m (V' true)) X₂} {c₁ : ConstraintCut (cylConV 𝒜 h D₀ hℓ m 𝒰 V' 𝒦) X₁}
    {Λ L₀ L₂ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup L₀] [NormedSpace ℝ L₀] [CompleteSpace L₀] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂]
    (s : ShiftSplit (c.op (varCol 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 hW) (floorMapOp 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m)) Λ L₀)
    (s₂ : ShiftSplit (c₂.op (varCol 𝒜 (𝒰.restr_map h true) (𝒰.orbits 𝒪 true).hasOrbitEnds (𝒰.choice D₀ true) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ true) (pts_part 𝒰 hW true)) (floorMapOp 𝒜 (𝒰.restr_map h true) (𝒰.orbits 𝒪 true).hasOrbitEnds (𝒰.choice D₀ true) hℓ m)) Λ L₂)
    {lev : (V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) →L[ℝ] Λ} {lev₂ : (V' true × Dom ((𝒰.sys true).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) hℓ) →L[ℝ] Λ}
    (hs : ∀ x, (s.toE x).1 = lev (c.incl x)) (hs₂ : ∀ x, (s₂.toE x).1 = lev₂ (c₂.incl x)) (hlev : ∀ w, lev (pairS 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰 κ w) = lev₂ w.1)
    (σ : Λ →L[ℝ] (K → ℝ)) (hσ : ∀ w, σ (lev₂ w) = (𝓁.onPart hΥ).lev m (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) ((𝒰.choice D₀ true).fields 𝒜 (𝒰.restr_map h true)) hℓ w.2)
    {A : L₀ ≃L[ℝ] (L₂ × X₁)} {G : (mapBundle 𝒜 h).sp ℓ hℓ m ≃L[ℝ] ((mapBundle 𝒜 (𝒰.restr_map h true)).sp ℓ hℓ m × (mapBundle 𝒜 (𝒰.restr_map h false)).sp ℓ hℓ m)}
    (hAi : ∀ y, c.incl (s.incl y) = pairS 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰 κ (c₂.incl (s₂.incl (A y).1), c₁.incl (A y).2)) (hG : ∀ f, G f = ((isSplit_map 𝒜 h 𝒰).formU hℓ m).symm f)
    (nA : Orientation.Near A G s.op (Orientation.prodOp s₂.op (c₁.op (varCol 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ false) (pts_part 𝒰 hW false)) (floorMapOp 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) hℓ m))))
    (τ : Or (zK Λ)) :
    glue nA (levelOr s τ (floorOr 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW ht c (floorConstOr 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m (mapOr 𝒜 h hℓ hU hl hl')))) =
      sgZ (Weyl.koszulExp (ptPr 𝒪 𝔉) l₀ (lA.map (Partition.IsSplit.pt 𝒰 true) ++ lB.map (Partition.IsSplit.pt 𝒰 false)))
        (sumRay (levelOr s₂ τ (floorOr 𝒜 (𝒰.restr_map h true) (𝒰.orbits 𝒪 true).hasOrbitEnds (𝒰.choice D₀ true) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ true) (𝒦.onPart hΥ) (pts_part 𝒰 hW true) (𝒦.isTransversal_onPart 𝒰 𝒜 h hΥ ht) c₂
          (floorConstOr 𝒜 (𝒰.restr_map h true) (𝒰.orbits 𝒪 true).hasOrbitEnds (𝒰.choice D₀ true) hℓ m (mapOr 𝒜 (𝒰.restr_map h true) hℓ (hU.part true) hA hA'))))
          (partOr (𝒪 := 𝒪) 𝒜 h D₀ hℓ m 𝒰 p 𝒱 κ hκ hW 𝒦 ht c₁ (mapOr 𝒜 (𝒰.restr_map h false) hℓ (hU.part false) hB hB'))) := by
  -- the operators, variations and constraints
  have eS := floorMapOp_pairDom 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰
  have hS := near_of_eq eS
  have he : ∀ w : (V' true × V' false) × (Dom ((𝒰.sys true).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) hℓ × Dom ((𝒰.sys false).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h false)) hℓ),
      𝒦.conV 𝒜 h D₀ hℓ m V (varPair κ w.1, pairDom 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰 w.2) = conPair 𝒰 𝒦 N ((𝒦.onPart hΥ).conV 𝒜 (𝒰.restr_map h true) (𝒰.choice D₀ true) hℓ m (V' true) (w.1.1, w.2.1), cylConV 𝒜 h D₀ hℓ m 𝒰 V' 𝒦 (w.1.2, w.2.2)) +
        (conShift 𝒰 𝒦 ∘L σ) (lev₂ (w.1.1, w.2.1)) := fun w =>
    (con_pairS_eq 𝒜 h D₀ hℓ m 𝒰 κ 𝒦 hΥ 𝒪.hasOrbitEnds ((w.1.1, w.2.1), (w.1.2, w.2.2))).trans (congrArg (_ + ·) (congrArg (conShift 𝒰 𝒦) (hσ (w.1.1, w.2.1)).symm))
  have hV : Even (finrank ℝ (V' false)) := (DomainVar.restr 𝒰 p 𝒱 κ hκ false).even_finrank
  have hN := even_finrank_of_transversal (𝒦.isPtTransversal_ptAt 𝒜 h 𝒰 ht false)
  have key := glue_levelOr_constrOr_pair s₂ s hs₂ hs hS (varPair κ) (conPair 𝒰 𝒦 N) (conShift 𝒰 𝒦 ∘L σ) he (fun w => hlev ((w.1.1, w.2.1), (w.1.2, w.2.2))) hAi hG nA hV hN
    (vcx (DomainVar.restr 𝒰 p 𝒱 κ hκ true).rot_rot) (vcx (DomainVar.restr 𝒰 p 𝒱 κ hκ false).rot_rot) ((𝒦.onPart hΥ).conOr (𝒦.isTransversal_onPart 𝒰 𝒜 h hΥ ht)) (ptNormalOr (𝒦.isPtTransversal_ptAt 𝒜 h 𝒰 ht false)) τ
    (floorConstOr 𝒜 (𝒰.restr_map h true) (𝒰.orbits 𝒪 true).hasOrbitEnds (𝒰.choice D₀ true) hℓ m (mapOr 𝒜 (𝒰.restr_map h true) hℓ (hU.part true) hA hA'))
    (floorConstOr 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) hℓ m (mapOr 𝒜 (𝒰.restr_map h false) hℓ (hU.part false) hB hB'))
  rw [conjOr_varPair 𝒰 p 𝒱 κ hκ, conjOr_conPair 𝒰 𝒦 𝒜 h hΥ ht, glue_eq_conjOr hS eS, floorConstOr_union (𝒪 := 𝒪) 𝒜 h D₀ hℓ m 𝒰] at key
  -- the order of the punctures
  let l : ∀ i, List (𝒰.sys i).Γ := fun i => match i with
    | true => lA
    | false => lB
  have n1 : ∀ i, (l i).Nodup := fun i => by cases i <;> assumption
  have n2 : ∀ i x, x ∈ l i := fun i => by cases i <;> assumption
  have k1 := mapOr_union_perm (𝒜 := 𝒜) (h := h) 𝒰 hℓ hU n1 n2 hp hl hl'
  rw [koszulExp_reverse _ hp (hp.nodup_iff.2 hl), Weyl.koszulExp_comm _ hp (hp.nodup_iff.2 hl)] at k1
  rw [k1, sgZ, floorConstOr_sgn, floorOr, constrOr_sgn, levelOr_sgn, glue_sgn, sgZ]
  exact congrArg (sgn _) key

include hl hl' hp in
/-- **The orientation of a disjoint union on a floor.** The part `true` contains the anchors; the part `false` is arbitrary, and it can be empty. In the coordinates of `near_curveCylinders` the orientation of the floor is the sum of the one of the part `true` and of `partOr`, up to the Koszul sign for the order (punctures of the part `true`, punctures of the part `false`). -/
theorem glue_floorLevelOr_union [DecidableEq K] (ht : 𝒦.IsTransversal Φ a u)
    (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₀) (c₂ : ConstraintCut ((𝒦.onPart hΥ).conV 𝒜 (𝒰.restr_map h true) (𝒰.choice D₀ true) hℓ m (V' true)) X₂) (c₁ : ConstraintCut (cylConV 𝒜 h D₀ hℓ m 𝒰 V' 𝒦) X₁) (τ : Or (zK (K → ℝ))) :
    glue (near_curveCylinders 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰 p 𝒱 κ hκ hW 𝒦 hΥ c c₂ c₁) (floorLevelOr 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW ht c τ (floorConstOr 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m (mapOr 𝒜 h hℓ hU hl hl'))) =
      sgZ (Weyl.koszulExp (ptPr 𝒪 𝔉) l₀ (lA.map (Partition.IsSplit.pt 𝒰 true) ++ lB.map (Partition.IsSplit.pt 𝒰 false)))
        (sumRay (floorLevelOr 𝒜 (𝒰.restr_map h true) (𝒰.orbits 𝒪 true).hasOrbitEnds (𝒰.choice D₀ true) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ true) (𝒦.onPart hΥ) (pts_part 𝒰 hW true) (𝒦.isTransversal_onPart 𝒰 𝒜 h hΥ ht) c₂ τ
          (floorConstOr 𝒜 (𝒰.restr_map h true) (𝒰.orbits 𝒪 true).hasOrbitEnds (𝒰.choice D₀ true) hℓ m (mapOr 𝒜 (𝒰.restr_map h true) hℓ (hU.part true) hA hA')))
          (partOr (𝒪 := 𝒪) 𝒜 h D₀ hℓ m 𝒰 p 𝒱 κ hκ hW 𝒦 ht c₁ (mapOr 𝒜 (𝒰.restr_map h false) hℓ (hU.part false) hB hB'))) := by
  let s := floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c
  let s₂ := floorSplit 𝒜 (𝒰.restr_map h true) (𝒰.orbits 𝒪 true).hasOrbitEnds (𝒰.choice D₀ true) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ true) (𝒦.onPart hΥ) (pts_part 𝒰 hW true) c₂
  have i1 : ∀ y, s.incl y = (y : X₀) := fun y => (congrArg (· + (y : X₀)) (map_zero (cutShift c (floorShiftMap 𝒜 h D₀ hℓ m 𝓁)))).trans (zero_add _)
  have i2 : ∀ y, s₂.incl y = (y : X₂) := fun y => (congrArg (· + (y : X₂)) (map_zero (cutShift c₂ (floorShiftMap 𝒜 (𝒰.restr_map h true) (𝒰.choice D₀ true) hℓ m (𝓁.onPart hΥ))))).trans (zero_add _)
  refine glue_levelOr_union 𝒜 h D₀ hℓ m hU 𝒰 p 𝒱 κ hκ hW 𝒦 hΥ hA hA' hB hB' hl hl' hp ht s s₂ (lev := 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ ∘L .snd ℝ _ _)
    (lev₂ := (𝓁.onPart hΥ).lev m (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) ((𝒰.choice D₀ true).fields 𝒜 (𝒰.restr_map h true)) hℓ ∘L .snd ℝ _ _) (fun _ => rfl) (fun _ => rfl)
    (fun w => funext fun k => lev_pairS_true 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰 κ hΥ w k) (.id ℝ _) (fun _ => rfl) (fun y => ?_) (fun _ => rfl) (near_curveCylinders 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰 p 𝒱 κ hκ hW 𝒦 hΥ c c₂ c₁) τ
  rw [i1, i2]
  exact ((jointPair_floor 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰 p 𝒱 κ hκ hW 𝒦 hΥ).incl_iso c c₂ c₁ y).symm

end Pair

end SFT
