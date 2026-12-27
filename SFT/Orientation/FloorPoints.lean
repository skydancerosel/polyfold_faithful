import SFT.Orientation.ConstraintConj
import SFT.Orientation.ColumnOr
import SFT.Orientation.FloorConstraints
import SFT.Orientation.FloorKodaira
import SFT.Building.EnoughSectionsMap
import SFT.Orientation.ColumnChange

/-!
# The orientation of the operator of a floor

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4 and Lecture 11.1.

Let `(a, u)` be a smooth map of a floor, not necessarily holomorphic (or of a surface whose components are distributed over several floors), `D` its linearized operator on the sections with asymptotic constants, `V ≅ H¹(S, j, Z)` the variations of `j`, `z_p ∈ Z`
points with constraints to which the map is transversal, and `ℓ_i` the levels of the floors. The operator of the chart is `(v, ξ) ↦ D ξ + ½ J̃ T(a,u) A_v` on the space `{e = 0, ℓ = 0}`.

* `floorMapOp`, `varCol`: the operators `D` and `v ↦ ½ J̃ T(a,u) A_v`; `plusOp_varCol`: their sum is the operator of `DomainVar.exists_fullOp`.
* `PointCon.conOr`: the orientation of `∏ N_p` from the complex orientation of `∏ T_{z_p}S`.
* **`floorOr`**: the orientation of the operator on `{e = 0}` defined by an orientation of `D`, the complex orientation of `V`, and `conOr`.
* **`floorOr_points`**: it does not depend on the points: for `Z' = Z ∪ {z'_q}` with additional constraints at the points `z'_q` the isomorphism `(v, ξ) ↦ (π v, ξ + C v)` takes one orientation to the other. It intertwines the operators exactly if the map is holomorphic, and up to an operator of finite rank in general. Here `C v = T(a,u) X_v` up to shifts
  of the trivial cylinders, with vector fields `X_v`, which vanish on `Z` (`IsMoved`).
* **`floorLevelOr`**, `floorLevelOr_points`: the same on `{e = 0, ℓ = 0}`; the shifts are written first.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open EndSystem.EndBundle Orientation

/-! ## 1. Levels on the kernel of the constraints -/

section Levels

variable {E F V N X X' L₀ N' V' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup N'] [NormedSpace ℝ N']
  [FiniteDimensional ℝ N'] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup L₀] [NormedSpace ℝ L₀] [FiniteDimensional ℝ L₀] [CompleteSpace L₀]
variable {e : (V × E) →L[ℝ] N} (c : ConstraintCut e X) (B : V →L[ℝ] F) {D : FredholmOp E F} (s : L₀ →L[ℝ] E) (l : E →L[ℝ] L₀)

/-- The shifts as elements of `ker e`. -/
def cutShift : L₀ →L[ℝ] X := .snd ℝ N X ∘L (c.toE : (V × E) →L[ℝ] (N × X)) ∘L .inr ℝ V E ∘L s

theorem incl_cutShift (he : ∀ w, e (0, s w) = 0) (w : L₀) : c.incl (cutShift c s w) = (0, s w) := c.incl_snd (he w)

/-- The levels on `ker e`. -/
def cutLevel : X →L[ℝ] L₀ := l ∘L .snd ℝ V E ∘L c.incl

/-- **The splitting of `ker e` by the levels**, into the shifts and `{e = 0, ℓ = 0}`. -/
def cutSplit (hs : ∀ w, D.1 (s w) = 0) (hl : ∀ w, l (s w) = w) (he : ∀ w, e (0, s w) = 0) : ShiftSplit (c.op B D) L₀ (LinearMap.ker (cutLevel c l : X →ₗ[ℝ] L₀)) :=
  .ofLevel (c.op B D) (cutShift c s) (cutLevel c l) (fun w => by change l (c.incl (cutShift c s w)).2 = w; rw [incl_cutShift c s he, hl]) fun w => by
    rw [ConstraintCut.op_apply, incl_cutShift c s he, plusOp_apply, map_zero, zero_add, hs]

theorem cutSplit_shift (hs : ∀ w, D.1 (s w) = 0) (hl : ∀ w, l (s w) = w) (he : ∀ w, e (0, s w) = 0) (w : L₀) : (cutSplit c B s l hs hl he).shift w = cutShift c s w := ShiftSplit.ofLevel_shift ..

/-- An isomorphism of the kernels which fixes the elements `(0, x)` respects the shifts. -/
theorem cutShift_trans {e' : (V' × E) →L[ℝ] N'} (c' : ConstraintCut e' X') (he : ∀ w, e (0, s w) = 0) (he' : ∀ w, e' (0, s w) = 0) (Θ : X' ≃L[ℝ] X) (hΘ : ∀ x y, c'.incl x = (0, y) → c.incl (Θ x) = (0, y)) (w : L₀) :
    Θ (cutShift c' s w) = cutShift c s w := c.incl_injective (by rw [hΘ _ _ (incl_cutShift c' s he' w), incl_cutShift c s he])

end Levels

/-! ## 2. The operators -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (ho : HasOrbitEnds W J a u) (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)

/-- **The linearized operator of a floor** on the sections with asymptotic constants, on the level `m`. -/
def floorMapOp : FredholmOp (Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) ((mapBundle 𝒜 h).sp ℓ hℓ m) :=
  ⟨(D₀.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m, ((isScFredholm_crFull 𝒜 h ho D₀ hℓ).fredholmIndex_lvl m).1⟩

variable {Z Z' : Set X.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
  (𝒱 : DomainVar X.j Z V) (𝒱' : DomainVar X.j Z' V')

include ho D₀ in
theorem exists_varCol (hW : W.pts ⊆ Z) : ∃ B : V →L[ℝ] (mapBundle 𝒜 h).sp ℓ hℓ m, ∀ v y, (mapBundle 𝒜 h).ev hℓ m y (B v) = varForm 𝒜 a u (𝒱.A v).val y := by
  obtain ⟨T, hT, -, -⟩ := 𝒱.exists_fullOp 𝒜 h ho hW (D₀.fields 𝒜 h) hℓ
  refine ⟨T m ∘L .inl ℝ V _, fun v y => (hT m v 0 0 y).trans ?_⟩
  have h1 := (D₀.fields 𝒜 h).crFull_ev (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m 0 0 y
  have h2 : (D₀.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m (0, 0) = 0 := map_zero _
  rw [h2, map_zero] at h1
  exact (congrArg (· + _) h1.symm).trans (zero_add _)

/-- **The columns of the variations**, `v ↦ ½ J̃ T(a,u) A_v`. -/
def varCol (hW : W.pts ⊆ Z) : V →L[ℝ] (mapBundle 𝒜 h).sp ℓ hℓ m := (exists_varCol 𝒜 h ho D₀ hℓ m 𝒱 hW).choose

theorem ev_varCol (hW : W.pts ⊆ Z) (v : V) (y : X.S) : (mapBundle 𝒜 h).ev hℓ m y (varCol 𝒜 h ho D₀ hℓ m 𝒱 hW v) = varForm 𝒜 a u (𝒱.A v).val y := (exists_varCol 𝒜 h ho D₀ hℓ m 𝒱 hW).choose_spec v y

/-- **The sum is the operator of `DomainVar.exists_fullOp`.** -/
theorem plusOp_varCol (hW : W.pts ⊆ Z) (v : V) (c : W.Γ → ℝ × ℝ) (x : (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (y : X.S) :
    (mapBundle 𝒜 h).ev hℓ m y (plusOp (varCol 𝒜 h ho D₀ hℓ m 𝒱 hW) (floorMapOp 𝒜 h ho D₀ hℓ m) (v, (c, x))) =
      (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (fun z => sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m z x + (D₀.fields 𝒜 h).X c z) y + varForm 𝒜 a u (𝒱.A v).val y := by
  rw [plusOp_apply, map_add, ev_varCol, add_comm]
  exact congrArg (· + _) ((D₀.fields 𝒜 h).crFull_ev (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m c x y)

/-! ## 3. The orientation of the values of the constraints -/

variable {I : Type} [Fintype I] [DecidableEq I] {𝓁 : FloorLevels W I} {P P' : Type} [Fintype P] [Fintype P'] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)]
  {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)] [∀ p, CompleteSpace (N' p)] (𝒦 : PointCon 𝓁 ι P N) (𝒦' : PointCon 𝓁 ι P' N')

/-- `j` on `∏ T_{z_p}S`. -/
def tanRot (pt : P → X.S) : (P → E2) →L[ℝ] (P → E2) := ContinuousLinearMap.pi fun p => X.j.J (pt p) ∘L .proj p

theorem tanRot_sq (pt : P → X.S) (v : P → E2) : tanRot pt (tanRot pt v) = -v := funext fun p => GWMemoir.General.J_J X.j (pt p) (v p)

/-- **`∏ T_{z_p}S ≅ ∏ N_p`.** -/
def PointCon.tanE (ht : 𝒦.IsTransversal Φ a u) : (P → E2) ≃L[ℝ] (∀ p, N p) := ContinuousLinearEquiv.piCongrRight fun p => (LinearEquiv.ofBijective (𝒦.tan Φ a u p : E2 →ₗ[ℝ] N p) (ht p)).toContinuousLinearEquiv

theorem PointCon.tanE_apply (ht : 𝒦.IsTransversal Φ a u) (v : P → E2) (p : P) : 𝒦.tanE ht v p = 𝒦.L p (X.d (ambMap Φ a u) (𝒦.pt p) (v p)) := rfl

/-- **The orientation of `∏ N_p`**, the image of the complex orientation of `∏ T_{z_p}S`. -/
def PointCon.conOr (ht : 𝒦.IsTransversal Φ a u) : Or (zK (∀ p, N p)) := conjOr (𝒦.tanE ht) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (vcx (tanRot_sq 𝒦.pt))

variable (V) in
/-- The constraints on `V × (C × sec)`; they do not depend on `v ∈ V`. -/
def PointCon.conV : (V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) →L[ℝ] (∀ p, N p) := 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ ∘L .snd ℝ V _

/-- They are onto. -/
theorem PointCon.conV_surjective (ht : 𝒦.IsTransversal Φ a u) : Surjective (𝒦.conV 𝒜 h D₀ hℓ m V) := fun n => by
  obtain ⟨q, hq⟩ := 𝒦.con_surjective (m := m) h ht (D₀.fields 𝒜 h) hℓ n
  exact ⟨(0, q), hq⟩

/-! ## 4. The orientation -/

variable {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]

/-- **The orientation of the operator of a floor** on `{e = 0}`, defined by an orientation of `D`: the complex orientation of `V ≅ H¹(S, j, Z)` stands first, the orientation of `∏ N_p` is that of `∏ T_{z_p}S`. -/
def floorOr (hW : W.pts ⊆ Z) (ht : 𝒦.IsTransversal Φ a u) (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁) (o : Or (floorMapOp 𝒜 h ho D₀ hℓ m)) : Or (c.op (varCol 𝒜 h ho D₀ hℓ m 𝒱 hW) (floorMapOp 𝒜 h ho D₀ hℓ m)) :=
  constrOr c _ (vcx 𝒱.rot_rot) (𝒦.conOr ht) o

/-- The constraints at the additional points and at the old points. -/
def conV₂ : (V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) →L[ℝ] ((∀ p, N' p) × (∀ p, N p)) := (𝒦'.conV 𝒜 h D₀ hℓ m V').prod (𝒦.conV 𝒜 h D₀ hℓ m V')

/-- The orientation with the additional points. -/
def floorOr₂ (hW : W.pts ⊆ Z') (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ a u) (c : ConstraintCut (conV₂ (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦') X₂) (o : Or (floorMapOp 𝒜 h ho D₀ hℓ m)) :
    Or (c.op (varCol 𝒜 h ho D₀ hℓ m 𝒱' hW) (floorMapOp 𝒜 h ho D₀ hℓ m)) :=
  constrOr c _ (vcx 𝒱'.rot_rot) (sumK (𝒦'.conOr ht') (𝒦.conOr ht)) o

theorem omega_sub_apply {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k : AlmostComplexStructure E2 M} (A B : Omega01 k) (x : M) (v : E2) : (A - B).val x v = A.val x v - B.val x v := rfl

/-- **`w₂` is obtained from `w₁` by moving points**: there is a vector field `Y` with `Y = 0` on `Z₀` and `∂̄ Y = ½ i (A_{v₁} - A_{v₂})`, and the sections differ by `T(a,u) Y`, up to the shifts of the trivial cylinders which offset the change of
the levels. For two choices of the variations of `j`. -/
def IsMoved (Z₀ : Set X.S) (w₁ : V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) (w₂ : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) : Prop :=
  ∃ Y : X.S → E2, SmoothVectorField Y ∧ (∀ x ∈ Z₀, Y x = 0) ∧ IsDbar X.j Y ((Complex.I / 2) • (𝒱'.A w₁.1 - 𝒱.A w₂.1)).val ∧
    Reps m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (w₂.2 - w₁.2) (tanField Φ a u Y + 𝓁.cylF ι (𝓁.lvl (tanField Φ a u Y)))

/-- **The comparison map**: the sections `C v` which move the additional points. `Y_v` are the vector fields of `DomainVar.exists_fields`, `C v` stands for `T(a,u) (½ j Y_v)` plus shifts of the trivial cylinders. -/
theorem exists_moveCol [Nonempty X.S] (hW : W.pts ⊆ Z) (hW' : W.pts ⊆ Z') (hsub : Z ⊆ Z') (Y : V' →ₗ[ℝ] X.S → E2)
    (hY : ∀ v, SmoothVectorField (Y v) ∧ (∀ x ∈ Z, Y v x = 0) ∧ IsDbar X.j (Y v) (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val) (hP : ∀ p, 𝒦.pt p ∈ Z) :
    ∃ C : V' →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ,
      (IsHolAmb W 𝒜 a u → ∀ v, varCol 𝒜 h ho D₀ hℓ m 𝒱' hW' v = varCol 𝒜 h ho D₀ hℓ m 𝒱 hW (DomainVar.proj 𝒱 𝒱' v) + (floorMapOp 𝒜 h ho D₀ hℓ m).1 (C v)) ∧
      (∀ v, 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (C v) = 0) ∧
      (∀ v p, 𝒦'.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (C v) p = 𝒦'.L p (X.d (ambMap Φ a u) (𝒦'.pt p) ((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y v (𝒦'.pt p))))) ∧
      ∀ v q, IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱 𝒱' Z (v, q) (DomainVar.proj 𝒱 𝒱' v, q + C v) := by
  -- the vector fields `½ j Y_v`
  let XF : V' →ₗ[ℝ] X.S → E2 :=
    { toFun := fun v y => (1 / 2 : ℝ) • X.j.J y (Y v y)
      map_add' := fun v w => funext fun y => by rw [map_add, Pi.add_apply, map_add, smul_add]; rfl
      map_smul' := fun r v => funext fun y => by rw [map_smul, Pi.smul_apply, map_smul, smul_comm]; rfl }
  have hX1 : ∀ v, SmoothVectorField (XF v) := fun v => ((smoothField_J X.j).apply (hY v).1).smul _
  have hX2 : ∀ v, ∀ x ∈ Z, XF v x = 0 := fun v x hx => by change (1 / 2 : ℝ) • X.j.J x (Y v x) = 0; rw [(hY v).2.1 x hx, map_zero, smul_zero]
  have hX3 : ∀ v, IsDbar X.j (XF v) ((Complex.I / 2) • (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v))).val := fun v => by
    have h1 := (hY v).2.2.smul (hY v).1 (Complex.I / 2)
    have e1 : (Complex.I / 2).re = 0 := by simp
    have e2 : (Complex.I / 2).im = 1 / 2 := by simp
    simp only [e1, e2, zero_smul, zero_add] at h1
    refine (congrArg (fun B => IsDbar X.j (XF v) B) (funext fun y => ContinuousLinearMap.ext fun w => ?_)).mp h1
    rw [Omega01.smul_apply, e1, e2, zero_smul, zero_add]; rfl
  have hoff : ∀ v, ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val y = 0 := fun v x hx => by
    filter_upwards [𝒱'.off v x (hW' hx), 𝒱.off (DomainVar.proj 𝒱 𝒱' v) x (hW hx)] with y h1 h2
    refine ContinuousLinearMap.ext fun w => ?_
    rw [omega_sub_apply, h1, h2]; exact sub_self _
  have hoff' : ∀ v, ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, ((Complex.I / 2) • (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v))).val y = 0 := fun v x hx => (hoff v x hx).mono fun y h1 => ContinuousLinearMap.ext fun w => by
    rw [Omega01.smul_apply, h1]; simp
  -- representatives of `T(a,u) (½ j Y_v)`
  let ξ : V' →ₗ[ℝ] X.S → ℝ × (ι → ℝ) :=
    { toFun := fun v => tanField Φ a u (XF v)
      map_add' := fun v w => funext fun y => by change X.d (ambMap Φ a u) y (XF (v + w) y) = _; rw [map_add, Pi.add_apply, map_add]; rfl
      map_smul' := fun r v => funext fun y => by change X.d (ambMap Φ a u) y (XF (r • v) y) = _; rw [map_smul, Pi.smul_apply, map_smul]; rfl }
  obtain ⟨C₁, hC₁⟩ := exists_lift_reps (hB := isMatched_mapBundle 𝒜 h) (Z := D₀.fields 𝒜 h) (hℓ := hℓ) (m := m) ξ (finBasis ℝ V') fun i => by
    obtain ⟨c, hc⟩ := hasLimits_tanField (𝒜 := 𝒜) h (hX1 (finBasis ℝ V' i)) D₀ (hX3 _) (hoff' _) fun x hx => hX2 _ x (hW hx)
    obtain ⟨q, -, hq⟩ := exists_reps_map 𝒜 h D₀ hc hℓ m
    exact ⟨q, hq⟩
  obtain ⟨s, hs, hs0⟩ := 𝓁.exists_cylShift (𝒜 := 𝒜) h m D₀ hℓ
  let C := C₁ + s ∘L 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ ∘L C₁
  have hC : ∀ v, Reps m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (C v) (ξ v + 𝓁.cylF ι (𝓁.lvl (ξ v))) := fun v => by
    have e : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (C₁ v) = 𝓁.lvl (ξ v) := funext fun i => (hC₁ v).lev i
    have h1 := (hC₁ v).add (hs (𝓁.lvl (ξ v)))
    rw [← e] at h1 ⊢; exact h1
  refine ⟨C, fun hhol v => ?_, fun v => ?_, fun v p => ?_, fun v q => ⟨XF v, hX1 v, hX2 v, hX3 v, ?_⟩⟩
  · refine EndSystem.EndBundle.ev_inj (B := mapBundle 𝒜 h) fun y => ?_
    have h1 : (floorMapOp 𝒜 h ho D₀ hℓ m).1 (C v) = (floorMapOp 𝒜 h ho D₀ hℓ m).1 (C₁ v) := by
      change (floorMapOp 𝒜 h ho D₀ hℓ m).1 (C₁ v + s _) = _
      rw [map_add]; exact (congrArg (_ + ·) (hs0 _)).trans (add_zero _)
    have h2 : (mapBundle 𝒜 h).ev hℓ m y ((floorMapOp 𝒜 h ho D₀ hℓ m).1 (C₁ v)) = varForm 𝒜 a u (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val y :=
      ((hC₁ v).crFull (isZeroOrder_mapTerm 𝒜 h) y).trans (varForm_eq_cr h hhol (hX1 v) (hX3 v) (fun x hx => (hoff v x hx).self_of_nhds) y).symm
    rw [map_add, ev_varCol, ev_varCol, h1, h2, ← varForm_add]
    refine congrArg (fun A => varForm 𝒜 a u A y) (funext fun x => ContinuousLinearMap.ext fun w => ?_)
    change _ = (𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val x w + (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val x w
    rw [omega_sub_apply, add_sub_cancel]
  · rw [(hC v).con]
    funext p
    rw [𝒦.conF_correct]
    change 𝒦.L p (X.d (ambMap Φ a u) (𝒦.pt p) (XF v (𝒦.pt p))) = 0
    rw [hX2 v _ (hP p), map_zero, map_zero]
  · rw [(hC v).con, 𝒦'.conF_correct]; rfl
  · change Reps m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (q + C v - q) _
    rw [add_sub_cancel_left]; exact hC v

/-- **The orientation of a floor does not depend on the points.** Let `Z' = Z ∪ {z'_q}`, with constraints at the points `z'_q ∉ Z`, and suppose that there are no holomorphic vector fields which vanish on `Z`. The isomorphism
`(v, ξ) ↦ (π v, ξ + C v)` between the kernels of the constraints takes the orientation for `Z'` to the one for `Z`, for every orientation `o` of `D`. If the map is holomorphic, it intertwines the operators exactly; in general the difference has finite rank. -/
theorem floorOr_points [Nonempty X.S] (hW : W.pts ⊆ Z) (hW' : W.pts ⊆ Z') (hZ : Z.Finite) (hZ' : Z' = Z ∪ range 𝒦'.pt) (hP : ∀ p, 𝒦.pt p ∈ Z) (hP' : ∀ p, 𝒦'.pt p ∉ Z) (hol : holFields X.j Z = ⊥)
    (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ a u) (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁) (c' : ConstraintCut (conV₂ (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦') X₂) :
    ∃ (C : V' →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) (Θ : X₂ ≃L[ℝ] X₁)
      (hΘ : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ _) (c'.op (varCol 𝒜 h ho D₀ hℓ m 𝒱' hW') (floorMapOp 𝒜 h ho D₀ hℓ m)) (c.op (varCol 𝒜 h ho D₀ hℓ m 𝒱 hW) (floorMapOp 𝒜 h ho D₀ hℓ m))),
      (IsHolAmb W 𝒜 a u → ∀ x, (c.op (varCol 𝒜 h ho D₀ hℓ m 𝒱 hW) (floorMapOp 𝒜 h ho D₀ hℓ m)).1 (Θ x) = ContinuousLinearEquiv.refl ℝ _ ((c'.op (varCol 𝒜 h ho D₀ hℓ m 𝒱' hW') (floorMapOp 𝒜 h ho D₀ hℓ m)).1 x)) ∧
      (∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 𝒱' (c'.incl x).1, (c'.incl x).2 + C (c'.incl x).1)) ∧
      (∀ x, IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱 𝒱' Z (c'.incl x) (c.incl (Θ x))) ∧
      ∀ o : Or (floorMapOp 𝒜 h ho D₀ hℓ m), glue hΘ (floorOr₂ 𝒜 h ho D₀ hℓ m 𝒱' 𝒦 𝒦' hW' ht ht' c' o) = floorOr 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW ht c o := by
  have hsub : Z ⊆ Z' := hZ' ▸ subset_union_left
  let π := DomainVar.proj 𝒱 𝒱'
  obtain ⟨Y, hY, hY'⟩ := DomainVar.exists_fields (X := X.conn) (k := X.j) 𝒱 𝒱' (pt := 𝒦'.pt) hZ hZ' 𝒦'.inj hP'
  obtain ⟨hbij, hrot⟩ := hY' hol
  obtain ⟨C, hC1, hC2, hC3, hC4⟩ := exists_moveCol 𝒜 h ho D₀ hℓ m 𝒱 𝒱' 𝒦 𝒦' hW hW' hsub Y hY hP
  -- the splitting `V' ≅ K × V`
  let K := LinearMap.ker π
  haveI : CompleteSpace K := FiniteDimensional.complete ℝ K
  obtain ⟨σ, hσ, hσJ⟩ := DomainVar.exists_split (J := (𝒱.rot : V →ₗ[ℝ] V)) (J' := (𝒱'.rot : V' →ₗ[ℝ] V')) 𝒱.rot_rot 𝒱'.rot_rot (π := π) (DomainVar.proj_rot 𝒱 𝒱' hsub) (DomainVar.proj_surjective 𝒱 𝒱' hsub)
  have hσ' : ∀ v, σ (𝒱.rot v) = 𝒱'.rot (σ v) := hσJ
  let JK : K →L[ℝ] K := LinearMap.toContinuousLinearMap ((𝒱'.rot : V' →ₗ[ℝ] V').restrict (p := K) (q := K) fun v hv => LinearMap.mem_ker.2 ((DomainVar.proj_rot 𝒱 𝒱' hsub v).trans (by rw [LinearMap.mem_ker.1 hv, map_zero])))
  have hJK : ∀ v : K, ((JK v : K) : V') = 𝒱'.rot v := fun _ => rfl
  have hJK2 : ∀ v, JK (JK v) = -v := fun v => Subtype.ext (by rw [hJK, hJK]; exact 𝒱'.rot_rot v)
  let δ₀ : V' ≃ₗ[ℝ] K × V :=
    { toFun := fun v => (⟨v - σ (π v), LinearMap.mem_ker.2 (by rw [map_sub, hσ, sub_self])⟩, π v)
      map_add' := fun v w => Prod.ext (Subtype.ext (by change v + w - σ (π (v + w)) = v - σ (π v) + (w - σ (π w)); rw [map_add, map_add]; abel)) (map_add π v w)
      map_smul' := fun r v => Prod.ext (Subtype.ext (by change r • v - σ (π (r • v)) = r • (v - σ (π v)); rw [map_smul, map_smul, smul_sub])) (map_smul π r v)
      invFun := fun w => w.1 + σ w.2
      left_inv := fun v => sub_add_cancel _ _
      right_inv := fun w => by
        have h1 : π (w.1 + σ w.2) = w.2 := by rw [map_add, LinearMap.mem_ker.1 w.1.2, zero_add, hσ]
        exact Prod.ext (Subtype.ext (by change (w.1 : V') + σ w.2 - σ (π (w.1 + σ w.2)) = w.1; rw [h1, add_sub_cancel_right])) h1 }
  let δ : V' ≃L[ℝ] K × V := δ₀.toContinuousLinearEquiv
  have δ2 : ∀ v, (δ v).2 = π v := fun _ => rfl
  have δs : ∀ w : K × V, π (δ.symm w) = w.2 := fun w => by rw [← δ2, δ.apply_symm_apply]
  have δk : ∀ k : K, δ.symm (k, 0) = k := fun k => by
    change (k : V') + σ 0 = k; rw [map_zero, add_zero]
  have δJ : ∀ v, δ (𝒱'.rot v) = JK.prodMap 𝒱.rot (δ v) := fun v => Prod.ext (Subtype.ext (by
    change 𝒱'.rot v - σ (π (𝒱'.rot v)) = 𝒱'.rot (v - σ (π v))
    rw [DomainVar.proj_rot 𝒱 𝒱' hsub, hσ', map_sub])) (DomainVar.proj_rot 𝒱 𝒱' hsub v)
  -- the evaluation `K ≅ ∏ T_zS`
  let ev₀ : K →ₗ[ℝ] (P' → E2) :=
    { toFun := fun v p => -((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y v (𝒦'.pt p)))
      map_add' := fun v w => funext fun p => by
        change -((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y (v.1 + w.1) (𝒦'.pt p))) = -((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y v (𝒦'.pt p))) + -((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y w (𝒦'.pt p)))
        rw [map_add, show (Y v.1 + Y w.1) (𝒦'.pt p) = Y v (𝒦'.pt p) + Y w (𝒦'.pt p) from rfl, map_add, smul_add, neg_add]
      map_smul' := fun r v => funext fun p => by
        change -((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y (r • v.1) (𝒦'.pt p))) = r • -((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y v (𝒦'.pt p)))
        rw [map_smul, show (r • Y v.1) (𝒦'.pt p) = r • Y v (𝒦'.pt p) from rfl, map_smul, smul_neg, smul_comm] }
  have hJJ : ∀ p (x : E2), X.j.J (𝒦'.pt p) (X.j.J (𝒦'.pt p) x) = -x := fun p x => GWMemoir.General.J_J X.j (𝒦'.pt p) x
  have hev : Bijective ev₀ := by
    refine ⟨fun v w hvw => hbij.1 (funext fun p => ?_), fun t => ?_⟩
    · have h1 : -((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y v (𝒦'.pt p))) = -((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y w (𝒦'.pt p))) := congrFun hvw p
      have h2 := congrArg (X.j.J (𝒦'.pt p)) (smul_right_injective E2 (one_half_pos (α := ℝ)).ne' (neg_injective h1))
      rw [hJJ, hJJ] at h2
      exact neg_injective h2
    · obtain ⟨v, hv⟩ := hbij.2 fun p => (2 : ℝ) • X.j.J (𝒦'.pt p) (t p)
      refine ⟨v, funext fun p => ?_⟩
      change -((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y v (𝒦'.pt p))) = t p
      have h1 : Y v (𝒦'.pt p) = (2 : ℝ) • X.j.J (𝒦'.pt p) (t p) := congrFun hv p
      rw [h1, map_smul, hJJ, smul_smul, smul_neg, neg_neg]; norm_num
  let ev₁ : K ≃L[ℝ] (P' → E2) := (LinearEquiv.ofBijective ev₀ hev).toContinuousLinearEquiv
  have ev₁J : ∀ v, ev₁ (JK v) = tanRot 𝒦'.pt (ev₁ v) := fun v => funext fun p => by
    change -((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y (𝒱'.rot v) (𝒦'.pt p))) = X.j.J (𝒦'.pt p) (-((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y v (𝒦'.pt p))))
    have h1 : Y (𝒱'.rot v) (𝒦'.pt p) = X.j.J (𝒦'.pt p) (Y v (𝒦'.pt p)) := hrot v v.2 p
    rw [h1, map_neg, map_smul]
  let α : K ≃L[ℝ] (∀ p, N' p) := ev₁.trans (𝒦'.tanE ht')
  -- the columns for which `Θ` intertwines the operators exactly
  let B₁ : V' →L[ℝ] (mapBundle 𝒜 h).sp ℓ hℓ m := varCol 𝒜 h ho D₀ hℓ m 𝒱 hW ∘L LinearMap.toContinuousLinearMap π + (floorMapOp 𝒜 h ho D₀ hℓ m).1 ∘L C
  have hB₁ : ∀ v, B₁ v = varCol 𝒜 h ho D₀ hℓ m 𝒱 hW (DomainVar.proj 𝒱 𝒱' v) + (floorMapOp 𝒜 h ho D₀ hℓ m).1 (C v) := fun _ => rfl
  -- the data of `constrOr_points`
  let C' : (K × V) →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ := C ∘L (δ.symm : (K × V) →L[ℝ] V')
  let f : ((K × V) × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) →L[ℝ] (∀ p, N' p) := 𝒦'.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ ∘L .snd ℝ (K × V) _
  let e'' : ((K × V) × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) →L[ℝ] ((∀ p, N' p) × (∀ p, N p)) := f.prod (𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ ∘L .snd ℝ (K × V) _)
  let B'' : (K × V) →L[ℝ] (mapBundle 𝒜 h).sp ℓ hℓ m := B₁ ∘L (δ.symm : (K × V) →L[ℝ] V')
  have hα : ∀ k, α k = f ((k, 0), -C' (k, 0)) := fun k => funext fun p => by
    change 𝒦'.L p (X.d (ambMap Φ a u) (𝒦'.pt p) (-((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y k (𝒦'.pt p))))) = 𝒦'.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (-C (δ.symm (k, 0))) p
    rw [δk, map_neg (𝒦'.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ), Pi.neg_apply, hC3, map_neg, map_neg]; rfl
  have he'' : ∀ w, e'' w = (f w, 𝒦.conV 𝒜 h D₀ hℓ m V (moveL C' w)) := fun w => Prod.ext rfl (by
    change 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w.2 = 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (w.2 + C (δ.symm w.1))
    rw [map_add, hC2, add_zero])
  have hB'' : ∀ q, B'' q = varCol 𝒜 h ho D₀ hℓ m 𝒱 hW q.2 + (floorMapOp 𝒜 h ho D₀ hℓ m).1 (C' q) := fun q => by
    change B₁ (δ.symm q) = varCol 𝒜 h ho D₀ hℓ m 𝒱 hW q.2 + (floorMapOp 𝒜 h ho D₀ hℓ m).1 (C (δ.symm q))
    rw [hB₁, show DomainVar.proj 𝒱 𝒱' (δ.symm q) = q.2 from δs q]
  have he₂ : ∀ w : V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ, e'' (δ w.1, w.2) = ContinuousLinearEquiv.refl ℝ ((∀ p, N' p) × (∀ p, N p)) (conV₂ (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦' w) := fun _ => rfl
  have hB₂ : ∀ v, B'' (δ v) = B₁ v := fun v => congrArg B₁ (δ.symm_apply_apply v)
  let c₂ : ConstraintCut e'' X₂ := conjCut c' δ (ContinuousLinearEquiv.refl ℝ _) he₂
  let Θ₁ := conjE c' c₂ he₂
  let Θ₂ := pointsE c c₂ hα he''
  have o1 := conjE_op (D := floorMapOp 𝒜 h ho D₀ hℓ m) c' c₂ he₂ hB₂
  have o2 := pointsE_op (D := floorMapOp 𝒜 h ho D₀ hℓ m) c c₂ hα he'' hB''
  have o3 : ∀ x, (c.op (varCol 𝒜 h ho D₀ hℓ m 𝒱 hW) (floorMapOp 𝒜 h ho D₀ hℓ m)).1 ((Θ₁.trans Θ₂) x) = ContinuousLinearEquiv.refl ℝ _ ((c'.op B₁ (floorMapOp 𝒜 h ho D₀ hℓ m)).1 x) := fun x => (o2 (Θ₁ x)).trans (o1 x)
  have hincl : ∀ x, c.incl ((Θ₁.trans Θ₂) x) = (DomainVar.proj 𝒱 𝒱' (c'.incl x).1, (c'.incl x).2 + C (c'.incl x).1) := fun x => by
    have h1 : c.incl (Θ₂ (Θ₁ x)) = moveL C' (c₂.incl (Θ₁ x)) := incl_pointsE c c₂ hα he'' _
    have h2 : c₂.incl (Θ₁ x) = (δ (c'.incl x).1, (c'.incl x).2) := incl_conjE c' c₂ he₂ x
    refine h1.trans ?_
    rw [h2, moveL_apply]
    exact Prod.ext rfl (by change _ + C (δ.symm (δ _)) = _; rw [δ.symm_apply_apply])
  refine ⟨C, Θ₁.trans Θ₂, near_of_columns o3, fun hhol x => (o3 x).trans ?_, hincl, fun x => by rw [hincl]; exact hC4 _ _, fun o => ?_⟩
  · have e : varCol 𝒜 h ho D₀ hℓ m 𝒱' hW' = B₁ := ContinuousLinearMap.ext fun v => (hC1 hhol v).trans (hB₁ v).symm
    rw [e]
  -- the orientations of the finite-dimensional spaces
  have k1 : conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) (vcx 𝒱'.rot_rot) = sumK (vcx hJK2) (vcx 𝒱.rot_rot) := by
    rw [sumK_vcx]; exact conjOr_vcx _ _ δ δJ _
  have k2 : conjOr α (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv α) (vcx hJK2) = 𝒦'.conOr ht' := by
    rw [PointCon.conOr, ← conjOr_vcx hJK2 (tanRot_sq 𝒦'.pt) ev₁ ev₁J (zK_equiv ev₁)]
    exact (conjOr_conjOr_congr (zK_equiv ev₁) (zK_equiv (𝒦'.tanE ht')) (zK_equiv α) (fun _ => rfl) (fun _ => rfl) _).symm
  have r1 := constrOr_conj (D := floorMapOp 𝒜 h ho D₀ hℓ m) c' c₂ he₂ hB₂ (zK_equiv δ) (zK_equiv (ContinuousLinearEquiv.refl ℝ _)) (vcx 𝒱'.rot_rot) (sumK (𝒦'.conOr ht') (𝒦.conOr ht)) o
  have r2 := constrOr_points (D := floorMapOp 𝒜 h ho D₀ hℓ m) c c₂ hα he'' hB'' (zK_equiv α) (vcx hJK2) (vcx 𝒱.rot_rot) (𝒦.conOr ht) o
  rw [k1, conjOr_refl] at r1
  rw [k2, ← r1, conjOr_conjOr_congr o1 o2 o3 (fun _ => rfl) (fun _ => rfl)] at r2
  exact (glue_of_columns o3 _ _ o).trans r2

/-! ## 5. The levels -/

section Level

variable (𝓁)

/-- **The shifts `∂_a` of the floors**, as elements of `C × sec`. -/
def floorShiftMap : (I → ℝ) →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ := (𝓁.exists_shift h m D₀ hℓ).choose

theorem reps_floorShift (w : I → ℝ) : Reps m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (floorShiftMap 𝒜 h D₀ hℓ m 𝓁 w) (𝓁.shiftF ι w) := (𝓁.exists_shift h m D₀ hℓ).choose_spec.1 w

theorem floorOp_shift (w : I → ℝ) : (floorMapOp 𝒜 h ho D₀ hℓ m).1 (floorShiftMap 𝒜 h D₀ hℓ m 𝓁 w) = 0 := (𝓁.exists_shift h m D₀ hℓ).choose_spec.2 w

theorem lev_floorShift (w : I → ℝ) : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (floorShiftMap 𝒜 h D₀ hℓ m 𝓁 w) = w := funext fun i => by
  rw [(reps_floorShift 𝒜 h D₀ hℓ m 𝓁 w).lev, 𝓁.lvl_shiftF]

variable {𝓁}

theorem conV_shift (w : I → ℝ) : 𝒦.conV 𝒜 h D₀ hℓ m V (0, floorShiftMap 𝒜 h D₀ hℓ m 𝓁 w) = 0 := ((reps_floorShift 𝒜 h D₀ hℓ m 𝓁 w).con 𝒦).trans (funext fun p => 𝒦.conF_shiftF w p)

theorem conV₂_shift (w : I → ℝ) : conV₂ (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦' (0, floorShiftMap 𝒜 h D₀ hℓ m 𝓁 w) = 0 := Prod.ext (conV_shift 𝒜 h D₀ hℓ m 𝒦' w) (conV_shift 𝒜 h D₀ hℓ m 𝒦 w)

/-- The splitting of `{e = 0}` into the shifts and `{e = 0, ℓ = 0}`. -/
def floorSplit (hW : W.pts ⊆ Z) (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁) :
    ShiftSplit (c.op (varCol 𝒜 h ho D₀ hℓ m 𝒱 hW) (floorMapOp 𝒜 h ho D₀ hℓ m)) (I → ℝ) (LinearMap.ker (cutLevel c (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ)) :=
  cutSplit c _ (floorShiftMap 𝒜 h D₀ hℓ m 𝓁) _ (floorOp_shift 𝒜 h ho D₀ hℓ m 𝓁) (lev_floorShift 𝒜 h D₀ hℓ m 𝓁) (conV_shift 𝒜 h D₀ hℓ m 𝒦)

/-- The same with the additional points. -/
def floorSplit₂ (hW : W.pts ⊆ Z') (c : ConstraintCut (conV₂ (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦') X₂) :
    ShiftSplit (c.op (varCol 𝒜 h ho D₀ hℓ m 𝒱' hW) (floorMapOp 𝒜 h ho D₀ hℓ m)) (I → ℝ) (LinearMap.ker (cutLevel c (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₂ →ₗ[ℝ] I → ℝ)) :=
  cutSplit c _ (floorShiftMap 𝒜 h D₀ hℓ m 𝓁) _ (floorOp_shift 𝒜 h ho D₀ hℓ m 𝓁) (lev_floorShift 𝒜 h D₀ hℓ m 𝓁) (conV₂_shift 𝒜 h D₀ hℓ m 𝒦 𝒦')

/-- **The orientation of the operator of a floor on `{e = 0, ℓ = 0}`**, defined by an orientation of `D`. The shifts stand first, with the orientation `τ` of `ℝ^I`. -/
def floorLevelOr (hW : W.pts ⊆ Z) (ht : 𝒦.IsTransversal Φ a u) (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁) (τ : Or (zK (I → ℝ))) (o : Or (floorMapOp 𝒜 h ho D₀ hℓ m)) : Or (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).op :=
  levelOr _ τ (floorOr 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW ht c o)

/-- **It does not depend on the points.** -/
theorem floorLevelOr_points [Nonempty X.S] (hW : W.pts ⊆ Z) (hW' : W.pts ⊆ Z') (hZ : Z.Finite) (hZ' : Z' = Z ∪ range 𝒦'.pt) (hP : ∀ p, 𝒦.pt p ∈ Z) (hP' : ∀ p, 𝒦'.pt p ∉ Z) (hol : holFields X.j Z = ⊥)
    (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ a u) (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁) (c' : ConstraintCut (conV₂ (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦') X₂) :
    ∃ (Θ : LinearMap.ker (cutLevel c' (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₂ →ₗ[ℝ] I → ℝ) ≃L[ℝ] LinearMap.ker (cutLevel c (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ))
      (hΘ : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ _) (floorSplit₂ 𝒜 h ho D₀ hℓ m 𝒱' 𝒦 𝒦' hW' c').op (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).op),
      (IsHolAmb W 𝒜 a u → ∀ x, (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).op.1 (Θ x) = ContinuousLinearEquiv.refl ℝ _ ((floorSplit₂ 𝒜 h ho D₀ hℓ m 𝒱' 𝒦 𝒦' hW' c').op.1 x)) ∧
      (∀ x, ∃ r : I → ℝ, IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱 𝒱' Z (c'.incl ((floorSplit₂ 𝒜 h ho D₀ hℓ m 𝒱' 𝒦 𝒦' hW' c').incl x))
        (c.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).incl (Θ x)) + (0, floorShiftMap 𝒜 h D₀ hℓ m 𝓁 r))) ∧
      ∀ (τ : Or (zK (I → ℝ))) (o : Or (floorMapOp 𝒜 h ho D₀ hℓ m)),
        glue hΘ (levelOr (floorSplit₂ 𝒜 h ho D₀ hℓ m 𝒱' 𝒦 𝒦' hW' c') τ (floorOr₂ 𝒜 h ho D₀ hℓ m 𝒱' 𝒦 𝒦' hW' ht ht' c' o)) = floorLevelOr 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW ht c τ o := by
  obtain ⟨C, Θ, hΘ, h0, h1, h3, h2⟩ := floorOr_points 𝒜 h ho D₀ hℓ m 𝒱 𝒱' 𝒦 𝒦' hW hW' hZ hZ' hP hP' hol ht ht' c c'
  let d := floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c
  let d' := floorSplit₂ 𝒜 h ho D₀ hℓ m 𝒱' 𝒦 𝒦' hW' c'
  have hs : ∀ w, Θ (d'.shift w) = d.shift w := fun w => by
    have e1 : d'.shift w = cutShift c' _ w := cutSplit_shift ..
    have e2 : d.shift w = cutShift c _ w := cutSplit_shift ..
    rw [e1, e2]
    refine cutShift_trans c _ c' (conV_shift 𝒜 h D₀ hℓ m 𝒦) (conV₂_shift 𝒜 h D₀ hℓ m 𝒦 𝒦') Θ (fun x y hxy => ?_) w
    rw [h1, hxy, map_zero, map_zero, add_zero]
  refine ⟨d'.trans d Θ hs, near_trans d' d Θ hΘ hs, fun hhol => d'.trans_op d Θ hs (h0 hhol), fun x => ⟨(d.toE (Θ (d'.incl x))).1, ?_⟩, fun τ o => ?_⟩
  · have e1 : c.incl (d.shift (d.toE (Θ (d'.incl x))).1) = (0, floorShiftMap 𝒜 h D₀ hℓ m 𝓁 (d.toE (Θ (d'.incl x))).1) := by
      have e2 : d.shift (d.toE (Θ (d'.incl x))).1 = cutShift c _ (d.toE (Θ (d'.incl x))).1 := cutSplit_shift ..
      rw [e2]; exact incl_cutShift c _ (conV_shift 𝒜 h D₀ hℓ m 𝒦) _
    have e3 : c.incl (d.incl (d'.trans d Θ hs x)) + (0, floorShiftMap 𝒜 h D₀ hℓ m 𝓁 (d.toE (Θ (d'.incl x))).1) = c.incl (Θ (d'.incl x)) := by
      rw [← e1, ← map_add]; exact congrArg c.incl ((add_comm _ _).trans (d.shift_add_incl (Θ (d'.incl x))))
    exact (congrArg (IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱 𝒱' Z (c'.incl (d'.incl x))) e3).mpr (h3 (d'.incl x))
  rw [levelOr_near d' d Θ hΘ hs, h2]; rfl

end Level

end SFT
