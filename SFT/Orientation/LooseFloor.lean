import SFT.Orientation.RelatedPush
import SFT.Orientation.UnionFloorOr

/-!
# The orientation of a floor together with its shift

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §13.6 and §18.3–18.4.

On the space `{e = 0}` the shifts of a floor are variables. The operator of a floor on this space occurs for a part of a disjoint union which contains no anchors (`UnionFloorOr.lean`). Here its orientation is compared for two surfaces.

* `Orientation.exists_glue_of_levels`: an isomorphism which commutes with the shifts is compatible with the orientations if the induced isomorphism of the spaces `{ℓ = 0}` is.
* `IsRelatedStrict`: two elements describe the same variation up to a vector field, without a shift.
* `IsRelatedStrict.eq`: on a floor without trivial cylinders such an element of `{e = 0}` is unique.
* **`exists_glue_loose`**: a continuous linear map between the spaces `{e = 0}` for two surfaces and any two choices of the data, which maps every element to a strictly related one, is an isomorphism and preserves the orientations `floorOr`.
* **`exists_loose_map`**: such a map exists.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

/-! ## 1. Isomorphisms which commute with the shifts -/

namespace Orientation

variable {F F' W X X' L L' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']
  {T : FredholmOp X F} {T' : FredholmOp X' F'} (d : ShiftSplit T W L) (d' : ShiftSplit T' W L')

theorem levelOr_injective (τ : Or (zK W)) : Injective (levelOr d τ) := fun r r' e => conjOr_injective _ _ d.intertwines (by rw [← levelOr_spec, ← levelOr_spec, e])

variable {d d'}

/-- **The orientation of the whole space from the one of the slice.** -/
theorem exists_glue_of_levels {φ : X ≃L[ℝ] X'} {Γ : F ≃L[ℝ] F'} (hs : ∀ w, φ (d.shift w) = d'.shift w) {M : L ≃L[ℝ] L'} (hM : ∀ y, M y = (d'.toE (φ (d.incl y))).2) (n : Near M Γ d.op d'.op) {τ : Or (zK W)} {r : Or T} {r' : Or T'}
    (e : glue n (levelOr d τ r) = levelOr d' τ r') : ∃ h : Near φ Γ T T', glue h r = r' := by
  have h : Near φ Γ T T' := by
    refine near_of_isCompact ?_
    have e1 : T'.1 ∘L (φ : X →L[ℝ] X') - (Γ : F →L[ℝ] F') ∘L T.1 = (d'.op.1 ∘L (M : L →L[ℝ] L') - (Γ : F →L[ℝ] F') ∘L d.op.1) ∘L (.snd ℝ W L ∘L (d.toE : X →L[ℝ] (W × L))) := ContinuousLinearMap.ext fun x => by
      have h1 : T'.1 (φ x) = d'.op.1 (M (d.toE x).2) := by
        conv_lhs => rw [← d.shift_add_incl x, map_add, hs, map_add, show T'.1 (d'.shift (d.toE x).1) = 0 from d'.zero _, zero_add, ← d'.apply_incl]
        rw [hM]; rfl
      change T'.1 (φ x) - Γ (T.1 x) = d'.op.1 (M (d.toE x).2) - Γ (T.1 (d.incl (d.toE x).2))
      rw [h1, d.apply_incl]
    rw [e1]
    exact (n.isCompact).comp_clm _
  obtain ⟨Θ, hN, h1, h2⟩ := levelOr_carry d d' φ Γ h hs
  refine ⟨h, levelOr_injective d' τ ?_⟩
  rw [← h2, ← e]
  exact glue_congr _ _ (fun y => (h1 y).trans (hM y).symm) (fun _ => rfl) _

end Orientation

open EndSystem EndSystem.EndBundle SFT.Orientation SFT.Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {Φ : Q → ι → ℝ} {Φ' : Q → ι' → ℝ}

section Two

variable (𝒜 : Ambient J Φ) (𝒜' : Ambient J Φ')
  {X Y : NodedSurface} (e : X.Iso Y) {W : EndSystem X} {W' : EndSystem Y} (hc : CompatOn e W W') {a : X.S → ℝ} {u : X.S → Q} {a' : Y.S → ℝ} {u' : Y.S → Q} {c : X.S → ℝ}
  (hl : IsLocallyConstant c) (ha : ∀ y ∉ W.pts, a y = a' (e.φ y) + c y) (hu : ∀ y ∉ W.pts, u y = u' (e.φ y)) (h : W.IsSmoothCylMap J.Jtilde a u) (h' : W'.IsSmoothCylMap J.Jtilde a' u') [Fintype W.Γ] [Fintype W'.Γ]
  (D₀ : PunctChoice W J a u) (D₁ : PunctChoice W' J a' u') {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) {I : Type} [Fintype I] [DecidableEq I]
  [Nonempty X.S] [Nonempty Y.S] {Z₀ Z : Set X.S} {Z₀' Z' : Set Y.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
  (𝒱 : DomainVar X.j Z V) (𝒱' : DomainVar Y.j Z' V')

variable (Z₀) in
/-- **The variables `w` on `X` and `w'` on `Y` describe the same variation**, up to a vector field `η` with zeros in `Z₀`; there is no shift. -/
def IsRelatedStrict (w : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) (w' : V' × Dom (W'.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜' h') hℓ) : Prop :=
  ∃ η : X.S → E2, SmoothVectorField η ∧ (∀ x ∈ Z₀, η x = 0) ∧ IsDbar X.j η ((Complex.I / 2) • (𝒱.A w.1 - (isoHol e).pullΩ (𝒱'.A w'.1))).val ∧
    ∀ y ∉ W.pts, fullEv m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (e.φ y) w'.2 = tanG e 𝒜 𝒜' u' y (fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w.2 + tanField Φ a u η y)

variable {𝓁 : FloorLevels W I} {𝓁' : FloorLevels W' I} {P P' : Type} [Fintype P] [Fintype P']
  {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)] [∀ p, CompleteSpace (N' p)]

variable {𝒜 𝒜' e h h' D₀ D₁ hℓ m 𝒱 𝒱'}

/-- A relation without a shift, after the levels are changed by `r` on `X` and by `r'` on `Y`. -/
theorem IsRelatedStrict.along (hfl : ∀ y, 𝓁'.fl (e.φ y) = 𝓁.fl y) {w : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w' : V' × Dom (W'.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜' h') hℓ}
    (hw : IsRelatedStrict 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' w w') (hc : CompatOn e W W') (r : I → ℝ) : IsRelatedAlong 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' 𝓁 w (w' - (0, floorShiftMap 𝒜' h' D₁ hℓ m 𝓁' r)) 0 := by
  obtain ⟨η, h1, h2, h3, h4⟩ := hw
  refine ⟨-r, η, h1, h2, ?_, fun y hy => ?_⟩
  · rw [Prod.fst_sub, sub_zero]; exact h3
  · have hy' : e.φ y ∉ W'.pts := fun h => hy ((hc.pts y).2 h)
    have e1 : tanG e 𝒜 𝒜' u' y (𝓁.shiftF ι r y) = 𝓁'.shiftF ι' r (e.φ y) := (tanG_one 𝒜 𝒜' y _).trans (Prod.ext (congrArg r (hfl y).symm) rfl)
    rw [Prod.snd_sub, map_sub, h4 y hy, reps_floorShift 𝒜' h' D₁ hℓ m 𝓁' r _ hy', zero_smul, sub_zero, map_neg (𝓁.shiftF ι), Pi.neg_apply, ← add_assoc, map_add _ _ (-(𝓁.shiftF ι r y)), map_neg, e1, sub_eq_add_neg]

variable (e 𝒱 𝒱') in
/-- The variation `(i/2) (A v - e^* A' v')` as a linear map. -/
def relB : V × V' →ₗ[ℝ] Omega01 X.j := (Complex.I / 2) • ((𝒱.A : V →ₗ[ℝ] Omega01 X.j) ∘ₗ LinearMap.fst ℝ V V' - ((isoHol e).pullΩ.restrictScalars ℝ) ∘ₗ (𝒱'.A : V' →ₗ[ℝ] Omega01 Y.j) ∘ₗ LinearMap.snd ℝ V V')

omit [CompleteSpace V] [CompleteSpace V'] in
/-- The relation is linear. -/
theorem IsRelatedStrict.add_smul {w₁ w₂ : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w₁' w₂' : V' × Dom (W'.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜' h') hℓ} (h1 : IsRelatedStrict 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' w₁ w₁') (t : ℝ) (h2 : IsRelatedStrict 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' w₂ w₂') :
    IsRelatedStrict 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' (w₁ + t • w₂) (w₁' + t • w₂') := by
  obtain ⟨η, k1, k2, k3, k4⟩ := h1
  obtain ⟨η', k1', k2', k3', k4'⟩ := h2
  have m1 : ((w₁.1, w₁'.1), η) ∈ velSub Z₀ (relB e 𝒱 𝒱') := ⟨k1, k2, k3⟩
  have m2 : ((w₂.1, w₂'.1), η') ∈ velSub Z₀ (relB e 𝒱 𝒱') := ⟨k1', k2', k3'⟩
  obtain ⟨n1, n2, n3⟩ := (velSub Z₀ (relB e 𝒱 𝒱')).add_mem m1 ((velSub Z₀ (relB e 𝒱 𝒱')).smul_mem t m2)
  refine ⟨η + t • η', n1, n2, n3, fun y hy => ?_⟩
  have e1 : tanField Φ a u (η + t • η') y = tanField Φ a u η y + t • tanField Φ a u η' y := by
    change X.d (ambMap Φ a u) y (η y + t • η' y) = X.d (ambMap Φ a u) y (η y) + t • X.d (ambMap Φ a u) y (η' y)
    rw [map_add, map_smul]
  have e2 : fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y (w₁ + t • w₂).2 = fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w₁.2 + t • fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w₂.2 := by
    rw [Prod.snd_add, Prod.smul_snd, map_add, map_smul]
  have e3 : fullEv m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (e.φ y) (w₁' + t • w₂').2 = fullEv m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (e.φ y) w₁'.2 + t • fullEv m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (e.φ y) w₂'.2 := by
    rw [Prod.snd_add, Prod.smul_snd, map_add, map_smul]
  rw [e1, e2, e3, k4 y hy, k4' y hy]
  rw [← map_smul, ← map_add]
  refine congrArg (tanG e 𝒜 𝒜' u' y) ?_
  rw [smul_add]; abel

variable {𝒦 : PointCon 𝓁 ι P N} {𝒦' : PointCon 𝓁' ι' P' N'}

theorem splitsOff_of_empty {Z : Set X.S} {𝒱 : DomainVar X.j Z V} {S : Set X.S} (hS : S = ∅) : 𝒱.SplitsOff S := fun v => ⟨v, fun y hy => absurd hy (hS ▸ notMem_empty y), fun _ _ => rfl⟩

include hc hl ha hu in
/-- **An element of `{e = 0}` which is strictly related to a given one is unique**, if there are no trivial cylinders. -/
theorem IsRelatedStrict.eq (ho : HasOrbitEnds W' J a' u') (hcyl' : 𝓁'.cyl = ∅) (hZZ : e.φ ⁻¹' Z₀' = Z₀) (hfl : ∀ y, 𝓁'.fl (e.φ y) = 𝓁.fl y) (hZ' : Z' = Z₀' ∪ range 𝒦'.pt) (hol' : holFields Y.j Z' = ⊥) (ht' : 𝒦'.IsTransversal Φ' a' u')
    {w₁ : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w w' : V' × Dom (W'.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜' h') hℓ} (e1 : 𝒦'.conV 𝒜' h' D₁ hℓ m V' w = 0) (e2 : 𝒦'.conV 𝒜' h' D₁ hℓ m V' w' = 0)
    (h1 : IsRelatedStrict 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' w₁ w) (h2 : IsRelatedStrict 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' w₁ w') : w = w' := by
  have hs' : 𝒱'.SplitsOff 𝓁'.cyl := splitsOff_of_empty hcyl'
  have hn : ∀ y, y ∉ 𝓁'.cyl := fun y => hcyl' ▸ notMem_empty y
  let lv : V' × Dom (W'.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜' h') hℓ → I → ℝ := fun w => 𝓁'.lev m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ w.2
  let sh : (I → ℝ) → V' × Dom (W'.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜' h') hℓ := fun r => (0, floorShiftMap 𝒜' h' D₁ hℓ m 𝓁' r)
  have lsh : ∀ w r, lv (w - sh r) = lv w - r := fun w r => by
    change 𝓁'.lev m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (w.2 - _) = _
    rw [map_sub, lev_floorShift]
  have csh : ∀ {w}, 𝒦'.conV 𝒜' h' D₁ hℓ m V' w = 0 → ∀ r, 𝒦'.conV 𝒜' h' D₁ hℓ m V' (w - sh r) = 0 := fun h r => by rw [map_sub, h, conV_shift, sub_zero]
  -- the levels are equal
  have hlev : lv w' - lv w = 0 := by
    obtain ⟨η, k1, k2, k3, k4⟩ := h1
    obtain ⟨η', k1', k2', k3', k4'⟩ := h2
    obtain ⟨ζ, z1, z2, z3, z4⟩ := exists_push (𝒜 := 𝒜) (𝒜' := 𝒜') hc hl ha hu (h := h) (h' := h') hZZ k1 k2 k3 k1' k2' k3'
    have a1 : 𝒦'.conV 𝒜' h' D₁ hℓ m V' ((w' - w) - sh (lv (w' - w))) = 0 := csh (by rw [map_sub, e1, e2, sub_zero]) _
    have a2 : lv ((w' - w) - sh (lv (w' - w))) = 0 := by rw [lsh, sub_self]
    have a3 := off_cyl (w := (w' - w) - sh (lv (w' - w))) (r := -lv (w' - w)) hs' hZ' hol' ht' a1 a2 z1 z2 z3 (fun y _ => by
      have k : (𝒱'.A ((w' - w) - sh (lv (w' - w))).1 : Omega01 Y.j) = 𝒱'.A w'.1 - 𝒱'.A w.1 := by
        change 𝒱'.A (w'.1 - w.1 - 0) = _
        rw [sub_zero, map_sub]
      rw [k, ← neg_sub, smul_neg]; rfl) fun y hy _ => by
        obtain ⟨x, rfl⟩ : ∃ x, e.φ x = y := e.φ.surjective y
        have hx : x ∉ W.pts := fun h => hy ((hc.pts x).1 h)
        change fullEv m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (e.φ x) (w'.2 - w.2 - floorShiftMap 𝒜' h' D₁ hℓ m 𝓁' (lv (w' - w))) = _
        rw [map_sub, map_sub, k4 x hx, k4' x hx, reps_floorShift 𝒜' h' D₁ hℓ m 𝓁' _ _ hy, z4 x hx, map_add, map_add, add_sub_add_left_eq_sub, sub_eq_add_neg]
        refine congrArg₂ (· + ·) rfl ?_
        refine Prod.ext ?_ ?_
        · rfl
        · exact neg_zero
    have a4 : lv (w' - w) = 0 := neg_eq_zero.1 a3.1
    have a5 : lv (w' - w) = lv w' - lv w := map_sub (𝓁'.lev m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ) w'.2 w.2
    rw [← a5, a4]
  have b := IsRelatedAlong.eq hc hl ha hu ho hs' hZZ hfl hZ' hol' ht' (csh e1 (lv w)) (csh e2 (lv w)) (by change lv _ = 0; rw [lsh, sub_self]) (by change lv _ = 0; rw [lsh, hlev]) (h1.along (𝓁 := 𝓁) hfl hc (lv w)) (h2.along (𝓁 := 𝓁) hfl hc (lv w))
  exact sub_left_injective b

variable (𝒦 𝒦') (hW : W.pts ⊆ Z) (hW' : W'.pts ⊆ Z') (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ' a' u')
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] (c₁ : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁) (c₂ : ConstraintCut (𝒦'.conV 𝒜' h' D₁ hℓ m V') X₂)
  [DecidableEq W.Γ] [DecidableEq W'.Γ] {𝒪 : OrbitData W J a u} {𝒪' : OrbitData W' J a' u'} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hU : 𝒪.Uses 𝔉 m) (hU' : 𝒪'.Uses 𝔉 m)

set_option maxHeartbeats 1600000 in
include hc hl ha hu ht ht' in
/-- **The orientation of a floor with its shift does not depend on the choices, and it is natural.** `S` maps every element of `{e = 0}` on `X` to a strictly related one on `Y`. -/
theorem exists_glue_loose (τ : Or (Orientation.zK (I → ℝ))) (hcyl : 𝓁.cyl = ∅) (hcyl' : 𝓁'.cyl = ∅) (hfl : ∀ y, 𝓁'.fl (e.φ y) = 𝓁.fl y) (hZ₀ : Z₀.Finite) (hWZ : W.pts ⊆ Z₀) (hZZ : e.φ ⁻¹' Z₀' = Z₀)
    (hZ : Z = Z₀ ∪ range 𝒦.pt) (hZ' : Z' = Z₀' ∪ range 𝒦'.pt) (hP : ∀ p, 𝒦.pt p ∉ Z₀) (hP' : ∀ p, 𝒦'.pt p ∉ Z₀') (hol : holFields X.j Z = ⊥) (hol' : holFields Y.j Z' = ⊥)
    {l : List W.Γ} (hn : l.Nodup) (hn' : ∀ x, x ∈ l) {l' : List W'.Γ} (e₁ : l' = l.map (along_map hc 𝒜 hl ha hu h h').pt) (hm : l'.Nodup) (hm' : ∀ x, x ∈ l') (hϑ : ∀ x, Angle (𝒪.φ x) (e.chart (𝒪'.φ ((along_map hc 𝒜 hl ha hu h h').pt x))) 0)
    (S : X₁ →L[ℝ] X₂) (hS : ∀ x, IsRelatedStrict 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' (c₁.incl x) (c₂.incl (S x))) :
    ∃ (Θ : X₁ ≃L[ℝ] X₂) (T : (mapBundle 𝒜 h).sp ℓ hℓ m ≃L[ℝ] (mapBundle 𝒜' h').sp ℓ hℓ m)
      (hN : Orientation.Near Θ T (c₁.op (varCol 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 hW) (floorMapOp 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m)) (c₂.op (varCol 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m 𝒱' hW') (floorMapOp 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m))),
      (∀ x, Θ x = S x) ∧ (∀ ζ, ∀ y ∉ W.pts, ∀ v, (mapBundle 𝒜' h').ev hℓ m (e.φ y) (T ζ) (e.D y v) = tanG e 𝒜 𝒜' u' y ((mapBundle 𝒜 h).ev hℓ m y ζ v)) ∧
        glue hN (floorOr 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW ht c₁ (floorConstOr 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m (mapOr 𝒜 h hℓ hU hn hn'))) =
          floorOr 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m 𝒱' 𝒦' hW' ht' c₂ (floorConstOr 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m (mapOr 𝒜' h' hℓ hU' hm hm')) := by
  have q1 : 𝒱.SplitsOff 𝓁.cyl := splitsOff_of_empty hcyl
  have q2 : 𝒱'.SplitsOff 𝓁'.cyl := splitsOff_of_empty hcyl'
  have q3 : ∀ y, e.φ y ∈ 𝓁'.cyl ↔ y ∈ 𝓁.cyl := fun y => by rw [hcyl, hcyl']; exact Iff.rfl
  obtain ⟨M, hM⟩ := exists_iso_relatedAlong 𝒜 𝒜' e hc hl ha hu h h' D₀ D₁ hℓ m 𝒱 𝒱' 𝒦 𝒦' hW hW' ht ht' c₁ c₂ (𝒪 := 𝒪) hU' τ hfl q3 q1 q2 hZ₀ hWZ hZZ hZ hZ' hP hP' hol hol' hn hn' e₁ hm hm'
  obtain ⟨T, hN, hT, hor⟩ := floorSurfOr_transfer 𝒜 𝒜' e hc hl ha hu h h' D₀ D₁ hℓ m 𝒱 𝒱' 𝒦 𝒦' hW hW' ht ht' c₁ c₂ hU hU' τ hfl q3 q1 q2 hZ₀ hWZ hZZ hZ hZ' hP hP' hol hol' hn hn' e₁ hm hm' hϑ M hM
  let s := floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c₁
  let s' := floorSplit 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m 𝒱' 𝒦' hW' c₂
  have i1 : ∀ w, c₁.incl (s.shift w) = (0, floorShiftMap 𝒜 h D₀ hℓ m 𝓁 w) := fun w => (congrArg c₁.incl (cutSplit_shift ..)).trans (incl_cutShift c₁ _ (conV_shift 𝒜 h D₀ hℓ m 𝒦) w)
  have i2 : ∀ w, c₂.incl (s'.shift w) = (0, floorShiftMap 𝒜' h' D₁ hℓ m 𝓁' w) := fun w => (congrArg c₂.incl (cutSplit_shift ..)).trans (incl_cutShift c₂ _ (conV_shift 𝒜' h' D₁ hℓ m 𝒦') w)
  -- the shifts
  have hs : ∀ w, S (s.shift w) = s'.shift w := fun w => c₂.incl_injective <| by
    refine IsRelatedStrict.eq hc hl ha hu 𝒪'.hasOrbitEnds hcyl' hZZ hfl hZ' hol' ht' (c₂.e_incl _) (c₂.e_incl _) (hS _) ⟨0, (holFields X.j Z₀).zero_mem.1.1, fun _ _ => rfl, ?_, fun y hy => ?_⟩
    · rw [i1, i2]
      have k : (Complex.I / 2) • (𝒱.A 0 - (isoHol e).pullΩ (𝒱'.A 0)) = 0 := by rw [map_zero, map_zero, map_zero, sub_zero, smul_zero]
      rw [k]; exact (holFields X.j Z₀).zero_mem.2
    · have hy' : e.φ y ∉ W'.pts := fun h => hy ((hc.pts y).2 h)
      rw [i1, i2, reps_floorShift 𝒜' h' D₁ hℓ m 𝓁' w _ hy', reps_floorShift 𝒜 h D₀ hℓ m 𝓁 w _ hy]
      have k : tanField Φ a u 0 y = 0 := map_zero _
      rw [k, add_zero]
      have k5 : tanG e 𝒜 𝒜' u' y (𝓁.shiftF ι w y) = 𝓁'.shiftF ι' w (e.φ y) := (tanG_one 𝒜 𝒜' y _).trans (Prod.ext (congrArg w (hfl y).symm) rfl)
      exact k5.symm
  -- the slices
  have hM' : ∀ z, (s'.toE (S (s.incl z))).2 = M z := fun z => by
    have k0 : s'.incl (s'.toE (S (s.incl z))).2 = S (s.incl z) - s'.shift (s'.toE (S (s.incl z))).1 := eq_sub_of_add_eq' (s'.shift_add_incl _)
    have k1 := (hS (s.incl z)).along (𝓁 := 𝓁) (𝓁' := 𝓁') hfl hc (s'.toE (S (s.incl z))).1
    have k2 := IsRelatedAlong.eq hc hl ha hu 𝒪'.hasOrbitEnds q2 hZZ hfl hZ' hol' ht' (w := c₂.incl (s'.incl (s'.toE (S (s.incl z))).2)) (c₂.e_incl _) (c₂.e_incl _) (lev_floorSplit 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m 𝒱' 𝒦' hW' c₂ _)
      (lev_floorSplit 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m 𝒱' 𝒦' hW' c₂ _) (by rw [k0, map_sub, i2]; exact k1) (hM z)
    have k3 := congrArg s'.toE (c₂.incl_injective k2)
    rw [s'.toE_incl] at k3
    exact (congrArg Prod.snd k3).trans (congrArg Prod.snd (s'.toE_incl (M z)))
  have bij : Bijective S := by
    constructor
    · refine (injective_iff_map_eq_zero S).2 fun x hx => ?_
      have k1 : s'.shift (s.toE x).1 + S (s.incl (s.toE x).2) = 0 := by rw [← hs, ← map_add, s.shift_add_incl, hx]
      have k2 : (s.toE x).2 = 0 := M.injective (by
        have := congrArg (fun v => (s'.toE v).2) k1
        simp only [map_add, map_zero, s'.toE_shift, Prod.snd_add, zero_add, hM'] at this
        rw [this, map_zero]; rfl)
      rw [k2, map_zero, map_zero, add_zero] at k1
      have k3 : (s.toE x).1 = 0 := by
        have := congrArg (fun v => (s'.toE v).1) k1
        rw [s'.toE_shift, map_zero] at this
        exact this
      exact s.toE.injective ((Prod.ext k3 k2).trans (map_zero s.toE).symm)
    · intro x'
      obtain ⟨z, hz⟩ := M.surjective (s'.toE x').2
      refine ⟨s.shift ((s'.toE x').1 - (s'.toE (S (s.incl z))).1) + s.incl z, s'.toE.injective ?_⟩
      rw [map_add, hs, map_add, s'.toE_shift]
      exact Prod.ext (sub_add_cancel _ _) ((zero_add _).trans ((hM' z).trans hz))
  let Θ : X₁ ≃L[ℝ] X₂ := ContinuousLinearEquiv.ofBijective S (LinearMap.ker_eq_bot.2 bij.1) (LinearMap.range_eq_top.2 bij.2)
  obtain ⟨hh, h3⟩ := exists_glue_of_levels (d := s) (d' := s') (φ := Θ) hs (fun z => (hM' z).symm) hN hor
  exact ⟨Θ, T, hh, fun _ => rfl, hT, h3⟩

set_option maxHeartbeats 1600000 in
include hc hl ha hu ht ht' hW hW' hU hU' in
/-- **The isomorphism of the variables with their shifts**: every element of `{e = 0}` on `X` is strictly related to exactly one on `Y`. -/
theorem exists_loose_map (τ : Or (Orientation.zK (I → ℝ))) (hcyl : 𝓁.cyl = ∅) (hcyl' : 𝓁'.cyl = ∅) (hfl : ∀ y, 𝓁'.fl (e.φ y) = 𝓁.fl y) (hZ₀ : Z₀.Finite) (hWZ : W.pts ⊆ Z₀) (hZZ : e.φ ⁻¹' Z₀' = Z₀)
    (hZ : Z = Z₀ ∪ range 𝒦.pt) (hZ' : Z' = Z₀' ∪ range 𝒦'.pt) (hP : ∀ p, 𝒦.pt p ∉ Z₀) (hP' : ∀ p, 𝒦'.pt p ∉ Z₀') (hol : holFields X.j Z = ⊥) (hol' : holFields Y.j Z' = ⊥)
    {l : List W.Γ} (hn : l.Nodup) (hn' : ∀ x, x ∈ l) {l' : List W'.Γ} (e₁ : l' = l.map (along_map hc 𝒜 hl ha hu h h').pt) (hm : l'.Nodup) (hm' : ∀ x, x ∈ l') :
    ∃ S : X₁ ≃L[ℝ] X₂, ∀ x, IsRelatedStrict 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' (c₁.incl x) (c₂.incl (S x)) := by
  have q1 : 𝒱.SplitsOff 𝓁.cyl := splitsOff_of_empty hcyl
  have q2 : 𝒱'.SplitsOff 𝓁'.cyl := splitsOff_of_empty hcyl'
  have q3 : ∀ y, e.φ y ∈ 𝓁'.cyl ↔ y ∈ 𝓁.cyl := fun y => by rw [hcyl, hcyl']; exact Iff.rfl
  obtain ⟨M, hM⟩ := exists_iso_relatedAlong 𝒜 𝒜' e hc hl ha hu h h' D₀ D₁ hℓ m 𝒱 𝒱' 𝒦 𝒦' hW hW' ht ht' c₁ c₂ (𝒪 := 𝒪) hU' τ hfl q3 q1 q2 hZ₀ hWZ hZZ hZ hZ' hP hP' hol hol' hn hn' e₁ hm hm'
  let s := floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c₁
  let s' := floorSplit 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m 𝒱' 𝒦' hW' c₂
  have i1 : ∀ w, c₁.incl (s.shift w) = (0, floorShiftMap 𝒜 h D₀ hℓ m 𝓁 w) := fun w => (congrArg c₁.incl (cutSplit_shift ..)).trans (incl_cutShift c₁ _ (conV_shift 𝒜 h D₀ hℓ m 𝒦) w)
  have i2 : ∀ w, c₂.incl (s'.shift w) = (0, floorShiftMap 𝒜' h' D₁ hℓ m 𝓁' w) := fun w => (congrArg c₂.incl (cutSplit_shift ..)).trans (incl_cutShift c₂ _ (conV_shift 𝒜' h' D₁ hℓ m 𝒦') w)
  have r0 : IsRelatedStrict 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' (c₁.incl 0) (c₂.incl 0) := by
    refine ⟨0, (holFields X.j Z₀).zero_mem.1.1, fun _ _ => rfl, ?_, fun y hy => ?_⟩
    · rw [map_zero, map_zero]
      have k : (Complex.I / 2) • (𝒱.A 0 - (isoHol e).pullΩ (𝒱'.A 0)) = 0 := by rw [map_zero, map_zero, map_zero, sub_zero, smul_zero]
      rw [show (0 : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ).1 = 0 from rfl, show (0 : V' × Dom (W'.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜' h') hℓ).1 = 0 from rfl, k]
      exact (holFields X.j Z₀).zero_mem.2
    · rw [map_zero, map_zero, Prod.snd_zero, Prod.snd_zero, map_zero, map_zero, show tanField Φ a u 0 y = 0 from map_zero _, add_zero, map_zero]
  -- the shifts are related
  have rs : ∀ w, IsRelatedStrict 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' (c₁.incl (s.shift w)) (c₂.incl (s'.shift w)) := fun w => by
    refine ⟨0, (holFields X.j Z₀).zero_mem.1.1, fun _ _ => rfl, ?_, fun y hy => ?_⟩
    · rw [i1, i2]
      have k : (Complex.I / 2) • (𝒱.A 0 - (isoHol e).pullΩ (𝒱'.A 0)) = 0 := by rw [map_zero, map_zero, map_zero, sub_zero, smul_zero]
      rw [k]; exact (holFields X.j Z₀).zero_mem.2
    · have hy' : e.φ y ∉ W'.pts := fun h => hy ((hc.pts y).2 h)
      rw [i1, i2, reps_floorShift 𝒜' h' D₁ hℓ m 𝓁' w _ hy', reps_floorShift 𝒜 h D₀ hℓ m 𝓁 w _ hy]
      have k : tanField Φ a u 0 y = 0 := map_zero _
      rw [k, add_zero]
      have k5 : tanG e 𝒜 𝒜' u' y (𝓁.shiftF ι w y) = 𝓁'.shiftF ι' w (e.φ y) := (tanG_one 𝒜 𝒜' y _).trans (Prod.ext (congrArg w (hfl y).symm) rfl)
      exact k5.symm
  -- the slices are related up to a shift
  have rm : ∀ z, ∃ r, IsRelatedStrict 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' (c₁.incl (s.incl z)) (c₂.incl (s'.incl (M z) + s'.shift r)) := fun z => by
    obtain ⟨r, η, k1, k2, k3, k4⟩ := hM z
    refine ⟨-r, η, k1, k2, ?_, fun y hy => ?_⟩
    · rw [map_add, i2, Prod.fst_add, add_zero]; exact k3
    · have hy' : e.φ y ∉ W'.pts := fun h => hy ((hc.pts y).2 h)
      have k5 : tanG e 𝒜 𝒜' u' y (𝓁.shiftF ι r y) = 𝓁'.shiftF ι' r (e.φ y) := (tanG_one 𝒜 𝒜' y _).trans (Prod.ext (congrArg r (hfl y).symm) rfl)
      rw [map_add, i2, Prod.snd_add, map_add, reps_floorShift 𝒜' h' D₁ hℓ m 𝓁' _ _ hy', k4 y hy, zero_smul, sub_zero, ← add_assoc, map_add, k5, map_neg (𝓁'.shiftF ι'), Pi.neg_apply, add_neg_cancel_right]
  have ex : ∀ w z, ∃ r, IsRelatedStrict 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' (c₁.incl (s.shift w + s.incl z)) (c₂.incl (s'.shift (w + r) + s'.incl (M z))) := fun w z => by
    obtain ⟨r, hr⟩ := rm z
    have h1 := hr.add_smul 1 (rs w)
    rw [one_smul, one_smul, ← map_add, ← map_add] at h1
    refine ⟨r, ?_⟩
    rw [add_comm (s.shift w), show s'.shift (w + r) + s'.incl (M z) = s'.incl (M z) + s'.shift r + s'.shift w from by rw [map_add, add_comm (s'.shift w), add_comm, add_assoc]]
    exact h1
  have un : ∀ {x y y'}, IsRelatedStrict 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' (c₁.incl x) (c₂.incl y) → IsRelatedStrict 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' (c₁.incl x) (c₂.incl y') → y = y' := fun a1 a2 =>
    c₂.incl_injective (IsRelatedStrict.eq hc hl ha hu 𝒪'.hasOrbitEnds hcyl' hZZ hfl hZ' hol' ht' (c₂.e_incl _) (c₂.e_incl _) a1 a2)
  let G : Submodule ℝ (X₁ × X₂) :=
    { carrier := {p | IsRelatedStrict 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' (c₁.incl p.1) (c₂.incl p.2)}
      zero_mem' := r0
      add_mem' := fun {p q} hp hq => by
        have h1 := IsRelatedStrict.add_smul hp 1 hq
        rw [one_smul, one_smul, ← map_add, ← map_add] at h1
        exact h1
      smul_mem' := fun t p hp => by
        have h1 := IsRelatedStrict.add_smul r0 t hp
        rw [← map_smul, ← map_smul, ← map_add, ← map_add, zero_add, zero_add] at h1
        exact h1 }
  have hG : IsClosed (G : Set (X₁ × X₂)) := by
    refine isClosed_of_closure_subset fun p hp => ?_
    let S : Set G.topologicalClosure := {z | (z : X₁ × X₂) ∈ G}
    have hS : Dense S := by
      rw [Subtype.dense_iff]
      intro z hz
      refine closure_mono (fun w hw => ?_) hz
      exact ⟨⟨w, subset_closure hw⟩, hw, rfl⟩
    let F₁ : G.topologicalClosure →L[ℝ] V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ := c₁.incl ∘L (.fst ℝ X₁ X₂) ∘L G.topologicalClosure.subtypeL
    let F₂ : G.topologicalClosure →L[ℝ] V' × Dom (W'.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜' h') hℓ := c₂.incl ∘L (.snd ℝ X₁ X₂) ∘L G.topologicalClosure.subtypeL
    let cc : {y // y ∉ W.pts} → (X.S → E2) →ₗ[ℝ] ℝ × (ι' → ℝ) := fun y => (tanG e 𝒜 𝒜' u' y : (ℝ × (ι → ℝ)) →ₗ[ℝ] ℝ × (ι' → ℝ)) ∘ₗ (X.d (ambMap Φ a u) y : E2 →ₗ[ℝ] ℝ × (ι → ℝ)) ∘ₗ LinearMap.proj (y : X.S)
    let dd : {y // y ∉ W.pts} → G.topologicalClosure →L[ℝ] ℝ × (ι' → ℝ) := fun y =>
      fullEv m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (e.φ y) ∘L (ContinuousLinearMap.snd ℝ V' _) ∘L F₂ - (tanG e 𝒜 𝒜' u' y : (ℝ × (ι → ℝ)) →L[ℝ] ℝ × (ι' → ℝ)) ∘L fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y ∘L (ContinuousLinearMap.snd ℝ V _) ∘L F₁
    let v : G.topologicalClosure →L[ℝ] V × V' := ((ContinuousLinearMap.fst ℝ V _) ∘L F₁).prod ((ContinuousLinearMap.fst ℝ V' _) ∘L F₂)
    obtain ⟨_, η, ⟨k1, k2, k3⟩, k4⟩ := exists_vel_of_dense (R := PUnit.{1}) (Z₀ := Z₀) (hZ ▸ hZ₀.union (finite_range _)) hol (relB e 𝒱 𝒱') cc (fun _ => 0) dd v hS (fun z hz => by
      obtain ⟨η, k1, k2, k3, k4⟩ := hz
      refine ⟨0, η, ⟨k1, k2, k3⟩, fun y => ?_⟩
      have h1 := k4 y y.2
      rw [map_add] at h1
      exact (sub_eq_iff_eq_add'.2 h1).trans (add_zero _).symm) ⟨p, hp⟩
    refine ⟨η, k1, k2, k3, fun y hy => ?_⟩
    rw [map_add]
    exact sub_eq_iff_eq_add'.1 ((k4 ⟨y, hy⟩).trans (add_zero _))
  have h0 : ∀ {y}, IsRelatedStrict 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' (c₁.incl 0) (c₂.incl y) → y = 0 := fun hy => un hy r0
  refine Orientation.exists_equiv_of_graph G hG (fun x => ?_) (fun y hy => h0 hy) (fun y => ?_) fun x hx => ?_
  · obtain ⟨r, hr⟩ := ex (s.toE x).1 (s.toE x).2
    rw [s.shift_add_incl] at hr
    exact ⟨_, hr⟩
  · obtain ⟨z, hz⟩ := M.surjective (s'.toE y).2
    obtain ⟨r, hr⟩ := rm z
    obtain ⟨r', hr'⟩ := ex ((s'.toE y).1 - r) z
    have e1 : r' = r := by
      have h1 := hr.add_smul 1 (rs ((s'.toE y).1 - r))
      rw [one_smul, one_smul, ← map_add, ← map_add, add_comm (s.incl z)] at h1
      have h2 := congrArg (fun v => (s'.toE v).1) (un hr' h1)
      simp only [map_add, s'.toE_shift, s'.toE_incl, Prod.fst_add, add_zero, zero_add, map_sub] at h2
      have h3 : (s'.toE y).1 - r + r' = r + ((s'.toE y).1 - r) := h2
      rw [add_comm r] at h3
      exact add_left_cancel h3
    rw [e1, sub_add_cancel, hz, s'.shift_add_incl] at hr'
    exact ⟨_, hr'⟩
  · have hx' : IsRelatedStrict 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' (c₁.incl x) (c₂.incl 0) := hx
    obtain ⟨r, hr⟩ := ex (s.toE x).1 (s.toE x).2
    rw [s.shift_add_incl] at hr
    have h1 := congrArg (fun v => (s'.toE v).2) (un hr hx')
    simp only [map_add, s'.toE_shift, s'.toE_incl, Prod.snd_add, zero_add, map_zero, Prod.snd_zero] at h1
    have h2 : (s.toE x).2 = 0 := M.injective (h1.trans (map_zero M).symm)
    have h3 := s.shift_add_incl x
    rw [h2, map_zero, add_zero] at h3
    have h4 := rs (s.toE x).1
    rw [h3] at h4
    have h5 := congrArg (fun v => (s'.toE v).1) (un h4 hx')
    simp only [s'.toE_shift, map_zero, Prod.fst_zero] at h5
    rw [← h3, h5, map_zero]

end Two

end SFT
