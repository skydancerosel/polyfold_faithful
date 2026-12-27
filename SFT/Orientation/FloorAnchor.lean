import SFT.Orientation.FloorCoord

/-!
# The orientation of a floor does not depend on the anchors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4 and Lecture 11.1.

The anchors `Υ_i` define the levels `ℓ_i`, the averages of the `ℝ`-component over `Υ_i`. The space `{e = 0, ℓ = 0}` depends on them in two ways: through the condition `ℓ = 0`, and through the constraints at the points on trivial cylinders, which are measured
relative to the levels. Let `ℓ`, `ℓ'` be the levels for two sets of anchors. The map `x ↦ x + (ℓ' - ℓ)(x) ∂_a`, where `∂_a` is the shift of the trivial cylinders alone, takes the constraints for `ℓ` to those for `ℓ'`. It is `1 + ν` with `ν² = 0`, and `ν`
takes values in the kernel of the operator.

* `unip`, **`glue_unip`**: an isomorphism `1 + ν` with `ν² = 0`, `D ν = 0` acts trivially on the orientations of `D`.
* `PointCon.relevel`: the same constraints for other anchors.
* `anchorE`: the map above. `fullEv_anchorE`: its values. `conV_anchorE`: it takes the constraints to the constraints.
* **`floorSecOr_anchor`**: the orientation does not depend on the anchors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

/-! ## 1. Unipotent maps -/

namespace SFT.Orientation

section Unip

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The isomorphism `1 + ν` for `ν² = 0`. -/
def unip (ν : E →L[ℝ] E) (hν : ∀ x, ν (ν x) = 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse (.id ℝ E + ν) (.id ℝ E - ν)
    (fun x => by change x + ν x - ν (x + ν x) = x; rw [map_add, hν, add_zero, add_sub_cancel_right])
    (fun x => by change x - ν x + ν (x - ν x) = x; rw [map_sub, hν, sub_zero, sub_add_cancel])

theorem unip_apply (ν : E →L[ℝ] E) (hν : ∀ x, ν (ν x) = 0) (x : E) : unip ν hν x = x + ν x := rfl

variable {D : FredholmOp E F} {ν : E →L[ℝ] E} (hν : ∀ x, ν (ν x) = 0) (hD : ∀ x, D.1 (ν x) = 0)

include hD in
theorem unip_op (x : E) : D.1 (unip ν hν x) = ContinuousLinearEquiv.refl ℝ F (D.1 x) := by rw [unip_apply, map_add, hD, add_zero]; rfl

/-- **`1 + ν` acts trivially on the orientations**, since it is the square of `1 + ν/2`. -/
theorem glue_unip (r : Or D) : conjOr (unip ν hν) (ContinuousLinearEquiv.refl ℝ F) (unip_op hν hD) r = r := by
  let μ : E →L[ℝ] E := (1 / 2 : ℝ) • ν
  have hμ : ∀ x, μ (μ x) = 0 := fun x => by
    change (1 / 2 : ℝ) • ν ((1 / 2 : ℝ) • ν x) = 0
    rw [map_smul, hν, smul_zero, smul_zero]
  have hμD : ∀ x, D.1 (μ x) = 0 := fun x => by
    change D.1 ((1 / 2 : ℝ) • ν x) = 0
    rw [map_smul, hD, smul_zero]
  have h0 : Near (ContinuousLinearEquiv.refl ℝ E) (ContinuousLinearEquiv.refl ℝ F) D D := near_of_eq fun _ => rfl
  have h1 : Near (unip ν hν) (ContinuousLinearEquiv.refl ℝ F) D D := near_of_eq (unip_op hν hD)
  have hm : Near (unip μ hμ) (ContinuousLinearEquiv.refl ℝ F) D D := near_of_eq (unip_op hμ hμD)
  have e := glue_eq_of_mid h0 h1 hm (fun v => by
    change v + ν v = unip μ hμ (unip μ hμ v)
    rw [unip_apply, unip_apply, map_add, hμ, add_zero, add_assoc]
    change v + ν v = v + ((1 / 2 : ℝ) • ν v + (1 / 2 : ℝ) • ν v)
    rw [← add_smul, add_halves, one_smul]) (fun _ => rfl) r
  rw [glue_refl, glue_eq_conjOr h1 (unip_op hν hD)] at e
  exact e.symm

end Unip

end SFT.Orientation

namespace SFT

open EndSystem EndSystem.EndBundle Orientation

/-! ## 2. Other anchors -/

section Levels

variable {X : NodedSurface} {W : EndSystem X} {ι : Type} [Fintype ι] {I : Type} [Fintype I] {𝓁 𝓁' : FloorLevels W I} (hfl : 𝓁'.fl = 𝓁.fl) (hcyl : 𝓁'.cyl = 𝓁.cyl)

include hfl in
theorem FloorLevels.shiftF_congr : 𝓁'.shiftF ι = 𝓁.shiftF ι := LinearMap.ext fun w => funext fun y => by
  change (w (𝓁'.fl y), (0 : ι → ℝ)) = (w (𝓁.fl y), 0); rw [hfl]

include hfl hcyl in
theorem FloorLevels.cylF_congr : 𝓁'.cylF ι = 𝓁.cylF ι := LinearMap.ext fun w => funext fun y => by
  by_cases hy : y ∈ 𝓁.cyl
  · rw [𝓁.cylF_mem w hy, 𝓁'.cylF_mem w (hcyl ▸ hy), hfl]
  · rw [𝓁.cylF_notMem w hy, 𝓁'.cylF_notMem w (hcyl ▸ hy)]

variable {P : Type} {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] (𝒦 : PointCon 𝓁 ι P N)

/-- **The same constraints**, measured relative to the levels for other anchors. -/
def PointCon.relevel (𝓁' : FloorLevels W I) (hcyl : 𝓁'.cyl = 𝓁.cyl) (hΥ : ∀ p i, 𝒦.pt p ∉ 𝓁'.Υ i) : PointCon 𝓁' ι P N where
  pt := 𝒦.pt
  inj := 𝒦.inj
  off := 𝒦.off
  anchor := hΥ
  L := 𝒦.L
  inv p hp := 𝒦.inv p (hcyl ▸ hp)

end Levels

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (ho : HasOrbitEnds W J a u) (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  {I : Type} [Fintype I] [DecidableEq I] (𝓁 𝓁' : FloorLevels W I)

/-! ## 3. The map -/

/-- The shifts of the trivial cylinders alone, as elements of `C × sec`. -/
def cylShiftMap : (I → ℝ) →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ := (𝓁.exists_cylShift (𝒜 := 𝒜) h m D₀ hℓ).choose

theorem reps_cylShift (w : I → ℝ) : Reps m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (cylShiftMap 𝒜 h D₀ hℓ m 𝓁 w) (𝓁.cylF ι w) := (𝓁.exists_cylShift (𝒜 := 𝒜) h m D₀ hℓ).choose_spec.1 w

theorem floorOp_cylShift (w : I → ℝ) : (floorMapOp 𝒜 h ho D₀ hℓ m).1 (cylShiftMap 𝒜 h D₀ hℓ m 𝓁 w) = 0 := (𝓁.exists_cylShift (𝒜 := 𝒜) h m D₀ hℓ).choose_spec.2 w

/-- `ν = (ℓ' - ℓ) ∂_a` on the trivial cylinders. -/
def anchorN : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ :=
  cylShiftMap 𝒜 h D₀ hℓ m 𝓁 ∘L (𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ - 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ)

variable {𝓁 𝓁'} (hfl : 𝓁'.fl = 𝓁.fl) (hcyl : 𝓁'.cyl = 𝓁.cyl)

theorem lev_cylShift (w : I → ℝ) : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (cylShiftMap 𝒜 h D₀ hℓ m 𝓁 w) = 0 := funext fun i => by
  rw [(reps_cylShift 𝒜 h D₀ hℓ m 𝓁 w).lev, 𝓁.lvl_cylF]; rfl

include hfl hcyl in
theorem lev_cylShift' (w : I → ℝ) : 𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (cylShiftMap 𝒜 h D₀ hℓ m 𝓁 w) = 0 := funext fun i => by
  rw [(reps_cylShift 𝒜 h D₀ hℓ m 𝓁 w).lev, ← FloorLevels.cylF_congr hfl hcyl, 𝓁'.lvl_cylF]; rfl

include hfl hcyl in
theorem anchorN_sq (x : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) : anchorN 𝒜 h D₀ hℓ m 𝓁 𝓁' (anchorN 𝒜 h D₀ hℓ m 𝓁 𝓁' x) = 0 := by
  have e : ∀ w, (𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ - 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) (cylShiftMap 𝒜 h D₀ hℓ m 𝓁 w) = 0 := fun w => by
    rw [_root_.sub_apply, lev_cylShift, lev_cylShift' 𝒜 h D₀ hℓ m hfl hcyl, sub_zero]
  exact (congrArg (cylShiftMap 𝒜 h D₀ hℓ m 𝓁) (e _)).trans (map_zero _)

/-- **The map `x ↦ x + (ℓ' - ℓ)(x) ∂_a`**, `∂_a` on the trivial cylinders. -/
def anchorE : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ ≃L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ := unip (anchorN 𝒜 h D₀ hℓ m 𝓁 𝓁') (anchorN_sq 𝒜 h D₀ hℓ m hfl hcyl)

/-- Its values. -/
theorem fullEv_anchorE (x : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) {y : X.S} (hy : y ∉ W.pts) :
    fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y (anchorE 𝒜 h D₀ hℓ m hfl hcyl x) = fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y x +
      𝓁.cylF ι (𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ x - 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ x) y := by
  rw [anchorE, unip_apply, map_add]
  exact congrArg (_ + ·) (reps_cylShift 𝒜 h D₀ hℓ m 𝓁 _ y hy)

/-- The levels for the new anchors do not change. -/
theorem lev_anchorE (x : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) :
    𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (anchorE 𝒜 h D₀ hℓ m hfl hcyl x) = 𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ x := by
  rw [anchorE, unip_apply, map_add]
  exact (congrArg (_ + ·) (lev_cylShift' 𝒜 h D₀ hℓ m hfl hcyl _)).trans (add_zero _)

/-- It intertwines the operators. -/
theorem floorOp_anchorE (x : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) : (floorMapOp 𝒜 h ho D₀ hℓ m).1 (anchorE 𝒜 h D₀ hℓ m hfl hcyl x) = ContinuousLinearEquiv.refl ℝ _ ((floorMapOp 𝒜 h ho D₀ hℓ m).1 x) :=
  unip_op (anchorN_sq 𝒜 h D₀ hℓ m hfl hcyl) (fun _ => floorOp_cylShift 𝒜 h ho D₀ hℓ m 𝓁 _) x

include ho in
/-- The shifts of the floors do not depend on the anchors. -/
theorem anchorE_shift (w : I → ℝ) : anchorE 𝒜 h D₀ hℓ m hfl hcyl (floorShiftMap 𝒜 h D₀ hℓ m 𝓁 w) = floorShiftMap 𝒜 h D₀ hℓ m 𝓁' w := by
  refine sub_eq_zero.1 (fullEv_injective (D₀ := D₀) ho fun y hy => ?_)
  have e1 : 𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (floorShiftMap 𝒜 h D₀ hℓ m 𝓁 w) = w := funext fun i => by
    rw [(reps_floorShift 𝒜 h D₀ hℓ m 𝓁 w).lev, ← FloorLevels.shiftF_congr hfl, 𝓁'.lvl_shiftF]
  rw [map_sub, fullEv_anchorE 𝒜 h D₀ hℓ m hfl hcyl _ hy, e1, lev_floorShift, sub_self, map_zero, reps_floorShift 𝒜 h D₀ hℓ m 𝓁 w y hy, reps_floorShift 𝒜 h D₀ hℓ m 𝓁' w y hy, FloorLevels.shiftF_congr hfl]
  exact (congrArg (· - _) (add_zero _)).trans (sub_self _)

/-! ## 4. The orientation -/

variable {Z : Set X.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar X.j Z V) {P : Type} [Fintype P]
  {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] (𝒦 : PointCon 𝓁 ι P N) (hΥ : ∀ p i, 𝒦.pt p ∉ 𝓁'.Υ i) (hW : W.pts ⊆ Z) (ht : 𝒦.IsTransversal Φ a u)
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  (c₁ : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁) (c₂ : ConstraintCut ((𝒦.relevel 𝓁' hcyl hΥ).conV 𝒜 h D₀ hℓ m V) X₂)

/-- **It takes the constraints for `ℓ` to those for `ℓ'`.** -/
theorem conV_anchorE (w : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) : (𝒦.relevel 𝓁' hcyl hΥ).conV 𝒜 h D₀ hℓ m V (w.1, anchorE 𝒜 h D₀ hℓ m hfl hcyl w.2) = 𝒦.conV 𝒜 h D₀ hℓ m V w := funext fun p => by
  let ev := fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (𝒦.pt p)
  let l := 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w.2
  let l' := 𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w.2
  change 𝒦.L p (ev (anchorE 𝒜 h D₀ hℓ m hfl hcyl w.2) - (𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (anchorE 𝒜 h D₀ hℓ m hfl hcyl w.2) (𝓁'.fl (𝒦.pt p)), 0)) = 𝒦.L p (ev w.2 - (l (𝓁.fl (𝒦.pt p)), 0))
  rw [lev_anchorE, hfl]
  have e1 : ev (anchorE 𝒜 h D₀ hℓ m hfl hcyl w.2) = ev w.2 + 𝓁.cylF ι (l' - l) (𝒦.pt p) := fullEv_anchorE 𝒜 h D₀ hℓ m hfl hcyl w.2 (𝒦.off p)
  rw [e1]
  by_cases hp : 𝒦.pt p ∈ 𝓁.cyl
  · rw [𝓁.cylF_mem _ hp]
    congr 1
    refine Prod.ext ?_ ?_
    · change (ev w.2).1 + (l' (𝓁.fl (𝒦.pt p)) - l (𝓁.fl (𝒦.pt p))) - l' (𝓁.fl (𝒦.pt p)) = (ev w.2).1 - l (𝓁.fl (𝒦.pt p)); ring
    · change (ev w.2).2 + 0 - 0 = (ev w.2).2 - 0; rw [add_zero]
  · have e2 : ∀ r : ℝ, 𝒦.L p (r, 0) = 0 := fun r => by
      have : ((r, 0) : ℝ × (ι → ℝ)) = r • ((1, 0) : ℝ × (ι → ℝ)) := Prod.ext (mul_one _).symm (smul_zero _).symm
      rw [this, map_smul, 𝒦.inv p hp, smul_zero]
    rw [𝓁.cylF_notMem _ hp, add_zero, map_sub, map_sub, e2, e2]

/-- **The orientation of a floor does not depend on the anchors.** `Θ x` has the same variation of `j` as `x`, and the same values up to shifts of the floors and of the trivial cylinders. -/
theorem floorSecOr_anchor (τ : Or (Orientation.zK (I → ℝ))) :
    ∃ (Θ : LinearMap.ker (cutLevel c₁ (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ) ≃L[ℝ] LinearMap.ker (cutLevel c₂ (𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₂ →ₗ[ℝ] I → ℝ))
      (hΘ : ∀ x, (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 (𝒦.relevel 𝓁' hcyl hΥ) hW c₂).op.1 (Θ x) = ContinuousLinearEquiv.refl ℝ _ ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c₁).op.1 x)),
      (∀ x, ∃ r : I → ℝ, c₂.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 (𝒦.relevel 𝓁' hcyl hΥ) hW c₂).incl (Θ x)) + (0, floorShiftMap 𝒜 h D₀ hℓ m 𝓁' r) =
        ((c₁.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c₁).incl x)).1, anchorE 𝒜 h D₀ hℓ m hfl hcyl (c₁.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c₁).incl x)).2)) ∧
      ∀ o : Or (floorSec 𝒜 h ho hℓ m), conjOr Θ (ContinuousLinearEquiv.refl ℝ _) hΘ (floorSecOr 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW ht c₁ τ o) = floorSecOr 𝒜 h ho D₀ hℓ m 𝒱 (𝒦.relevel 𝓁' hcyl hΥ) hW ht c₂ τ o := by
  have he := conV_anchorE 𝒜 h D₀ hℓ m hfl hcyl (V := V) 𝒦 hΥ
  have hT := floorOp_anchorE 𝒜 h ho D₀ hℓ m hfl hcyl
  let Θ := isoE c₁ c₂ he
  have h1 : ∀ x, c₂.incl (Θ x) = ((c₁.incl x).1, anchorE 𝒜 h D₀ hℓ m hfl hcyl (c₁.incl x).2) := incl_isoE c₁ c₂ he
  have hΘ := isoE_op (B := varCol 𝒜 h ho D₀ hℓ m 𝒱 hW) c₁ c₂ he hT
  let d₁ := floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c₁
  let d₂ := floorSplit 𝒜 h ho D₀ hℓ m 𝒱 (𝒦.relevel 𝓁' hcyl hΥ) hW c₂
  have s₁ : ∀ w, c₁.incl (d₁.shift w) = (0, floorShiftMap 𝒜 h D₀ hℓ m 𝓁 w) := fun w => by
    have e : d₁.shift w = cutShift c₁ _ w := cutSplit_shift ..
    rw [e]; exact incl_cutShift c₁ _ (conV_shift 𝒜 h D₀ hℓ m 𝒦) _
  have s₂ : ∀ w, c₂.incl (d₂.shift w) = (0, floorShiftMap 𝒜 h D₀ hℓ m 𝓁' w) := fun w => by
    have e : d₂.shift w = cutShift c₂ _ w := cutSplit_shift ..
    rw [e]; exact incl_cutShift c₂ _ (conV_shift 𝒜 h D₀ hℓ m (𝒦.relevel 𝓁' hcyl hΥ)) _
  have hs : ∀ w, Θ (d₁.shift w) = d₂.shift w := fun w => c₂.incl_injective (by rw [h1, s₁, s₂, anchorE_shift 𝒜 h ho D₀ hℓ m hfl hcyl])
  refine ⟨d₁.trans d₂ Θ hs, d₁.trans_op d₂ Θ hs hΘ, fun x => ⟨(d₂.toE (Θ (d₁.incl x))).1, ?_⟩, fun o => ?_⟩
  · rw [← h1, ← s₂, ← map_add]
    exact congrArg c₂.incl ((add_comm _ _).trans (d₂.shift_add_incl (Θ (d₁.incl x))))
  · have e := levelOr_natural d₁ d₂ Θ hs hΘ τ (floorOr 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW ht c₁ (floorConstOr 𝒜 h ho D₀ hℓ m o))
    have e2 := constrOr_iso (B := varCol 𝒜 h ho D₀ hℓ m 𝒱 hW) c₁ c₂ he hT (vcx 𝒱.rot_rot) (𝒦.conOr ht) (floorConstOr 𝒜 h ho D₀ hℓ m o)
    have e3 : conjOr (anchorE 𝒜 h D₀ hℓ m hfl hcyl) (ContinuousLinearEquiv.refl ℝ _) hT (floorConstOr 𝒜 h ho D₀ hℓ m o) = floorConstOr 𝒜 h ho D₀ hℓ m o :=
      glue_unip (anchorN_sq 𝒜 h D₀ hℓ m hfl hcyl) (fun _ => floorOp_cylShift 𝒜 h ho D₀ hℓ m 𝓁 _) _
    rw [e3] at e2
    exact e.trans (congrArg (levelOr d₂ τ) e2)

end SFT
