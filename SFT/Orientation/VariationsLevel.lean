import SFT.Orientation.VariationsShort

/-!
# The variation at the glued building with points on the trivial cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

A trivial cylinder of the glued building consists of trivial cylinders of the floors above each other. One of the points on them is kept, the others are the points `z_q`, and all of them lie on the trivial cylinder. The shift of a floor in a related pair does not act on the trivial cylinders, so that the constraint at such a point `z_q`, which is taken relative to anchors on the other components, contains the shift.
If the two elements of the pair have the same level, the shift is given by the values of the vector field at the anchors of `𝓁`. So the statements of `VariationsAnchors` hold with one more term, and without a condition on the position of the points.

* `anchorShift`: the part of the constraint at `z_q` which comes from the values at the anchors, with the shift for the points on the trivial cylinders. It is `anchorVal` at the other points (`anchorShift_notMem`).
* `IsShiftMap`, `exists_shiftMap`: the linear map `S` which compensates `anchorShift`; `IsShiftMap.injective_of_small`: `1 + t S` is injective if `anchorShift` is small.
* **`IsRelated.fst_symm_shift`**, `IsRelated.exists_varConst_shift`, **`IsRelated.exists_glueDelta_shift`**: the variations and the constants are given by `glueDelta ((1 + S) ∘ γ) σ τ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open EndSystem.EndBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  {𝒜 : Ambient J Φ} {a : X.S → ℝ} {u : X.S → Q} {h : W.IsSmoothCylMap J.Jtilde a u} [Fintype W.Γ] {D₀ D₁ : PunctChoice W J a u} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}
  {Z Z' Z₀ T : Set X.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
  {𝒱 : DomainVar X.j Z V} {𝒱' : DomainVar X.j Z' V'}
  {I : Type} [Fintype I] [DecidableEq I] {𝓁 : FloorLevels W I} {P P' : Type} [Fintype P] [Fintype P'] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)]
  {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)] [∀ p, CompleteSpace (N' p)] {𝒦 : PointCon 𝓁 ι P N} {𝒦' : FreeCon W ι P' N'}
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]

/-! ## 1. The values at the anchors with the shift -/

open Classical in
variable (𝒦' 𝓁 Φ a u) in
/-- **The contribution of the anchors** to the constraint at `z_q`, for the field `½ j Y`. At a point on a trivial cylinder the shift of the floor is subtracted. -/
def anchorShift : (X.S → E2) →ₗ[ℝ] (∀ q, N' q) where
  toFun Y q := anchorVal 𝒦' Φ a u Y q - if 𝒦'.pt q ∈ 𝓁.cyl then 𝒦'.L q (levelVal 𝓁 Φ a u Y (𝓁.fl (𝒦'.pt q)), 0) else 0
  map_add' Y Y' := funext fun q => by
    rw [Pi.add_apply, anchorVal_add]
    by_cases hq : 𝒦'.pt q ∈ 𝓁.cyl
    · have e : ((levelVal 𝓁 Φ a u (Y + Y') (𝓁.fl (𝒦'.pt q)), 0) : ℝ × (ι → ℝ)) = (levelVal 𝓁 Φ a u Y (𝓁.fl (𝒦'.pt q)), 0) + (levelVal 𝓁 Φ a u Y' (𝓁.fl (𝒦'.pt q)), 0) := by
        rw [levelVal_add]; exact Prod.ext rfl (add_zero _).symm
      rw [if_pos hq, if_pos hq, if_pos hq, e, map_add]; abel
    · rw [if_neg hq, if_neg hq, if_neg hq]; abel
  map_smul' r Y := funext fun q => by
    rw [Pi.smul_apply, anchorVal_smul, RingHom.id_apply]
    by_cases hq : 𝒦'.pt q ∈ 𝓁.cyl
    · have e : ((levelVal 𝓁 Φ a u (r • Y) (𝓁.fl (𝒦'.pt q)), 0) : ℝ × (ι → ℝ)) = r • (levelVal 𝓁 Φ a u Y (𝓁.fl (𝒦'.pt q)), 0) := by
        rw [levelVal_smul]; exact Prod.ext rfl (smul_zero _).symm
      rw [if_pos hq, if_pos hq, e, map_smul, smul_sub]
    · rw [if_neg hq, if_neg hq, smul_sub, smul_zero]

theorem anchorShift_mem {Y : X.S → E2} {q : P'} (hq : 𝒦'.pt q ∈ 𝓁.cyl) : anchorShift Φ a u 𝓁 𝒦' Y q = anchorVal 𝒦' Φ a u Y q - 𝒦'.L q (levelVal 𝓁 Φ a u Y (𝓁.fl (𝒦'.pt q)), 0) := congrArg (anchorVal 𝒦' Φ a u Y q - ·) (if_pos hq)

theorem anchorShift_notMem {Y : X.S → E2} {q : P'} (hq : 𝒦'.pt q ∉ 𝓁.cyl) : anchorShift Φ a u 𝓁 𝒦' Y q = anchorVal 𝒦' Φ a u Y q := (congrArg (anchorVal 𝒦' Φ a u Y q - ·) (if_neg hq)).trans (sub_zero _)

/-- `S` **compensates the values** `anchorShift`: `S v` is a variation with `π (S v) = 0`, whose field at `z_q` has the constraint `- anchorShift`. -/
def IsShiftMap (𝒱 : DomainVar X.j Z V) (𝒱' : DomainVar X.j Z' V') (𝒦' : FreeCon W ι P' N') (𝓁 : FloorLevels W I) (Φ : Q → ι → ℝ) (a : X.S → ℝ) (u : X.S → Q) (S : V' →L[ℝ] V') : Prop :=
  ∀ v, DomainVar.proj 𝒱 𝒱' (S v) = 0 ∧ ∀ Y Y₁ : X.S → E2, SmoothVectorField Y → (∀ x ∈ Z, Y x = 0) → IsDbar X.j Y (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val →
    SmoothVectorField Y₁ → (∀ x ∈ Z, Y₁ x = 0) → IsDbar X.j Y₁ (𝒱'.A (S v) - 𝒱.A (DomainVar.proj 𝒱 𝒱' (S v))).val → ∀ q, 𝒦'.tan Φ a u q ((1 / 2 : ℝ) • X.j.J (𝒦'.pt q) (Y₁ (𝒦'.pt q))) = -anchorShift Φ a u 𝓁 𝒦' Y q

/-- Without points on the trivial cylinders this is `IsAnchorMap`. -/
theorem isShiftMap_iff (hc : ∀ q, 𝒦'.pt q ∉ 𝓁.cyl) {S : V' →L[ℝ] V'} : IsShiftMap 𝒱 𝒱' 𝒦' 𝓁 Φ a u S ↔ IsAnchorMap 𝒱 𝒱' 𝒦' Φ a u S := by
  unfold IsShiftMap IsAnchorMap
  simp only [anchorShift_notMem (hc _)]

/-- **The map `S` exists.** -/
theorem exists_shiftMap (hZf : Z.Finite) (hZ' : Z' = Z ∪ range 𝒦'.pt) (hoff : ∀ p, 𝒦'.pt p ∉ Z) (hol : holFields X.j Z = ⊥) (ht' : 𝒦'.IsTransversal Φ a u) : ∃ S : V' →L[ℝ] V', IsShiftMap 𝒱 𝒱' 𝒦' 𝓁 Φ a u S := by
  obtain ⟨Y, hY, hY'⟩ := exists_fieldsN 𝒱 𝒱' hZf hZ' 𝒦'.inj hoff
  obtain ⟨hb, -⟩ := hY' hol
  -- the constraints of the fields of `ker π` at the points `z_q`
  let R : LinearMap.ker (DomainVar.proj 𝒱 𝒱') →ₗ[ℝ] (∀ q, N' q) := LinearMap.pi fun q =>
    (𝒦'.tan Φ a u q : E2 →ₗ[ℝ] N' q) ∘ₗ ((1 / 2 : ℝ) • (X.j.J (𝒦'.pt q) : E2 →ₗ[ℝ] E2)) ∘ₗ LinearMap.proj (𝒦'.pt q) ∘ₗ Y ∘ₗ Submodule.subtype _
  have hR : ∀ v q, R v q = 𝒦'.tan Φ a u q ((1 / 2 : ℝ) • X.j.J (𝒦'.pt q) (Y v (𝒦'.pt q))) := fun _ _ => rfl
  have hJ : ∀ q (t : E2), X.j.J (𝒦'.pt q) (X.j.J (𝒦'.pt q) t) = -t := fun q t => congrArg (fun T : E2 →L[ℝ] E2 => T t) (X.j.sq (𝒦'.pt q))
  have hRs : Surjective R := fun n => by
    choose t ht using fun q => (ht' q).2 (n q)
    obtain ⟨v, hv⟩ := hb.2 fun q => -(2 : ℝ) • X.j.J (𝒦'.pt q) (t q)
    refine ⟨v, funext fun q => ?_⟩
    have e : Y v (𝒦'.pt q) = -(2 : ℝ) • X.j.J (𝒦'.pt q) (t q) := congrFun hv q
    rw [hR, e, ← ht q]
    refine congrArg _ ?_
    rw [(X.j.J (𝒦'.pt q)).map_smul, hJ, smul_smul, smul_neg, ← neg_smul]; norm_num
  obtain ⟨σ, hσ⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hRs)
  let μ : V' →ₗ[ℝ] (∀ q, N' q) := anchorShift Φ a u 𝓁 𝒦' ∘ₗ Y
  refine ⟨LinearMap.toContinuousLinearMap (-(Submodule.subtype _ ∘ₗ σ ∘ₗ μ)), fun v => ⟨?_, fun Y₀ Y₁ a1 a2 a3 b1 b2 b3 q => ?_⟩⟩
  · change DomainVar.proj 𝒱 𝒱' (-((σ (μ v) : LinearMap.ker (DomainVar.proj 𝒱 𝒱')) : V')) = 0
    rw [map_neg, LinearMap.mem_ker.1 (σ (μ v)).2, neg_zero]
  · obtain rfl : Y₀ = Y v := field_unique hol a1 a2 a3 (hY v).1 (hY v).2.1 (hY v).2.2
    have e1 : Y₁ = Y (-((σ (μ v) : LinearMap.ker (DomainVar.proj 𝒱 𝒱')) : V')) := field_unique hol b1 b2 b3 (hY _).1 (hY _).2.1 (hY _).2.2
    have e2 : R (σ (μ v)) q = anchorShift Φ a u 𝓁 𝒦' (Y v) q := congrFun (LinearMap.congr_fun hσ (μ v)) q
    rw [e1, ← e2, hR, map_neg, Pi.neg_apply, map_neg, smul_neg, map_neg]

/-- For the injectivity of `1 + t S` it suffices to look at `ker π`. -/
theorem IsShiftMap.injective_of_ker {S : V' →L[ℝ] V'} (hS : IsShiftMap 𝒱 𝒱' 𝒦' 𝓁 Φ a u S) {t : ℝ} (hk : ∀ v, DomainVar.proj 𝒱 𝒱' v = 0 → v + t • S v = 0 → v = 0) (v : V') (hv : v + t • S v = 0) : v = 0 := by
  refine hk v ?_ hv
  have e := congrArg (DomainVar.proj 𝒱 𝒱') hv
  rwa [map_add, map_smul, (hS v).1, smul_zero, add_zero, map_zero] at e

/-- **`1 + t S` is injective for `0 ≤ t ≤ 1`**, if for the fields of the variations with `π v = 0` the values `anchorShift` are at most half of the values at the points `z_q`. -/
theorem IsShiftMap.injective_of_small {S : V' →L[ℝ] V'} (hS : IsShiftMap 𝒱 𝒱' 𝒦' 𝓁 Φ a u S) (hZf : Z.Finite) (hZ' : Z' = Z ∪ range 𝒦'.pt) (hoff : ∀ p, 𝒦'.pt p ∉ Z) (ht' : 𝒦'.IsTransversal Φ a u)
    (hsm : ∀ v, DomainVar.proj 𝒱 𝒱' v = 0 → ∀ Y : X.S → E2, SmoothVectorField Y → (∀ x ∈ Z, Y x = 0) → IsDbar X.j Y (𝒱'.A v).val → ∀ T, 0 ≤ T → (∀ q, ‖𝒦'.tan Φ a u q ((1 / 2 : ℝ) • X.j.J (𝒦'.pt q) (Y (𝒦'.pt q)))‖ ≤ T) → ∀ q, ‖anchorShift Φ a u 𝓁 𝒦' Y q‖ ≤ T / 2)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (v : V') (hv : v + t • S v = 0) : v = 0 := by
  refine hS.injective_of_ker (t := t) (fun v hk hv => ?_) v hv
  obtain ⟨Y, hY, -⟩ := exists_fieldsN 𝒱 𝒱' hZf hZ' 𝒦'.inj hoff
  obtain ⟨b1, b2, b3⟩ := hY v
  obtain ⟨c1, c2, c3⟩ := hY (S v)
  have e1 := (hS v).2 (Y v) (Y (S v)) b1 b2 b3 c1 c2 c3
  -- the value at `z_q` is `t` times the value at the anchors
  have e2 : ∀ q, 𝒦'.tan Φ a u q ((1 / 2 : ℝ) • X.j.J (𝒦'.pt q) (Y v (𝒦'.pt q))) = t • anchorShift Φ a u 𝓁 𝒦' (Y v) q := fun q => by
    have h2 : v = (-t) • S v := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hv
    have h3 : Y v (𝒦'.pt q) = (-t) • Y (S v) (𝒦'.pt q) := congrFun ((congrArg Y h2).trans (map_smul Y (-t) (S v))) (𝒦'.pt q)
    have h4 : (1 / 2 : ℝ) • X.j.J (𝒦'.pt q) ((-t) • Y (S v) (𝒦'.pt q)) = (-t) • ((1 / 2 : ℝ) • X.j.J (𝒦'.pt q) (Y (S v) (𝒦'.pt q))) := by
      rw [show X.j.J (𝒦'.pt q) ((-t) • Y (S v) (𝒦'.pt q)) = (-t) • X.j.J (𝒦'.pt q) (Y (S v) (𝒦'.pt q)) from map_smul _ _ _, smul_comm]
    rw [h3, h4, (𝒦'.tan Φ a u q).map_smul, e1 q, smul_neg, neg_smul, neg_neg]
  rw [hk, map_zero, sub_zero] at b3
  set g : ∀ q, N' q := fun q => 𝒦'.tan Φ a u q ((1 / 2 : ℝ) • X.j.J (𝒦'.pt q) (Y v (𝒦'.pt q))) with hg
  have e3 : ‖g‖ ≤ ‖g‖ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q => by
    rw [hg]; dsimp only
    rw [e2, norm_smul, Real.norm_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hsm v hk (Y v) b1 b2 b3 _ (norm_nonneg g) (norm_le_pi_norm g) q)
  have e4 : ∀ q, g q = 0 := congrFun (norm_le_zero_iff.1 (by linarith))
  exact eq_zero_of_field hZ' hk b1 b2 (by rw [hk, map_zero, sub_zero]; exact b3) fun q => zero_of_tan ht' (e4 q)

/-! ## 2. The variation and the constants of `Θ⁻¹ x` -/

/-- **The variation of `Θ⁻¹ x` is `v + S v`**, where `v` is the variation of the glued element `w₁` and `S` the map of `exists_shiftMap`. The points may lie on the trivial cylinders; the levels of `w₁` and `x` are equal. -/
theorem IsRelated.fst_symm_shift {w₁ : V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {c : ConstraintCut (𝒦.conV 𝒜 h D₁ hℓ m V) X₁} {c' : ConstraintCut (conFree (V' := V') 𝒜 h D₁ hℓ m 𝒦 𝒦') X₂} {x₀ : X₁} (hr : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱' 𝒱 𝓁 w₁ (c.incl x₀) 1)
    (hZ : Z = Z₀ ∪ range 𝒦.pt) (hZf : Z.Finite) (hZ' : Z' = Z ∪ range 𝒦'.pt) (hoff : ∀ p, 𝒦'.pt p ∉ Z) (hol : holFields X.j Z = ⊥) (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ a u)
    (hl : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ (c.incl x₀).2 = 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2)
    (h₁ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 = 0) (h₁' : 𝒦'.con 𝒜 h D₀ hℓ m w₁.2 = 0) (hcyl' : ∀ p, ∀ x ∈ 𝒦'.Υ p, x ∉ 𝓁.cyl ∧ 𝓁.fl x = 𝓁.fl (𝒦'.pt p))
    {C : V' →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {Θ : X₂ ≃L[ℝ] X₁} (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 𝒱' (c'.incl x).1, (c'.incl x).2 + C (c'.incl x).1))
    (hC : ∀ v (Y : X.S → E2), SmoothVectorField Y → (∀ x ∈ Z, Y x = 0) → IsDbar X.j Y (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val → ∀ p, 𝒦'.con 𝒜 h D₁ hℓ m (C v) p = 𝒦'.tan Φ a u p ((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y (𝒦'.pt p))))
    {S : V' →L[ℝ] V'} (hS : IsShiftMap 𝒱 𝒱' 𝒦' 𝓁 Φ a u S) :
    (c'.incl (Θ.symm x₀)).1 = w₁.1 + S w₁.1 := by
  have h₂ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ (c.incl x₀).2 = 0 := c.e_incl x₀
  have hv := hr.fst_eq (𝒦 := 𝒦) (𝒦' := 𝒦') hZ hol ht hZf hZ' hoff (Or.inr hl) h₁ h₂
  obtain ⟨r, hYval⟩ := hr.exists_values (𝒦 := 𝒦) hZ hol ht (Or.inr hl) h₁ h₂
  rw [hv] at hYval
  obtain ⟨F, hF, -⟩ := exists_fieldsN 𝒱 𝒱' hZf hZ' 𝒦'.inj hoff
  obtain ⟨a1, a2, a4⟩ := hF w₁.1
  set Y := F w₁.1 with hYdef
  have hval : ∀ y ∉ W.pts, y ∉ 𝓁.cyl → fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y (c.incl x₀).2 = fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w₁.2 + (X.d (ambMap Φ a u) y ((1 / 2 : ℝ) • X.j.J y (Y y)) + (r (𝓁.fl y), 0)) := fun y hy hy' => by
    rw [hYval Y a1 a2 a4 y hy, 𝓁.shiftF_sub_cylF r hy']
  -- the shift is given by the values at the anchors of `𝓁`
  have hr0 : ∀ i, r i = -levelVal 𝓁 Φ a u Y i := fun i => by
    have b1 : ∀ x ∈ 𝓁.Υ i, fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ x (c.incl x₀).2 = ((fun y => fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w₁.2) + ((fun y => X.d (ambMap Φ a u) y ((1 / 2 : ℝ) • X.j.J y (Y y))) + 𝓁.shiftF ι r)) x := fun y hy => hval y (𝓁.off i y hy) (𝓁.cyl_anchor i y hy)
    have b2 := congrFun hl i
    rw [𝓁.lev_apply, 𝓁.lev_apply, 𝓁.lvl_congr b1, 𝓁.lvl_add, 𝓁.lvl_add, 𝓁.lvl_shiftF] at b2
    exact eq_neg_of_add_eq_zero_right (add_eq_left.1 b2)
  -- the constraints of `x` at the points `z_q`
  have e1 : ∀ p, 𝒦'.con 𝒜 h D₁ hℓ m (c.incl x₀).2 p = 𝒦'.tan Φ a u p ((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y (𝒦'.pt p))) - anchorShift Φ a u 𝓁 𝒦' Y p := fun p => by
    have b1 := congrFun h₁' p
    rw [FreeCon.con_apply] at b1 ⊢
    set A := ((𝒦'.Υ p).card : ℝ)⁻¹ * ∑ x ∈ 𝒦'.Υ p, (X.d (ambMap Φ a u) x ((1 / 2 : ℝ) • X.j.J x (Y x))).1 with hA
    have b2 : 𝒦'.lvl 𝒜 h D₁ hℓ m p (c.incl x₀).2 = 𝒦'.lvl 𝒜 h D₀ hℓ m p w₁.2 + (A + r (𝓁.fl (𝒦'.pt p))) := by
      have h0 : ((𝒦'.Υ p).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (𝒦'.nonempty p))
      have b3 : ∀ y ∈ 𝒦'.Υ p, (fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y (c.incl x₀).2).1 = (fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w₁.2).1 + ((X.d (ambMap Φ a u) y ((1 / 2 : ℝ) • X.j.J y (Y y))).1 + r (𝓁.fl (𝒦'.pt p))) := fun y hy => by
        rw [hval y (𝒦'.offΥ p y hy) (hcyl' p y hy).1, (hcyl' p y hy).2]; rfl
      rw [FreeCon.lvl_apply, FreeCon.lvl_apply, Finset.sum_congr rfl b3, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, mul_add, inv_mul_cancel_left₀ h0]
    rw [b2]
    by_cases hp : 𝒦'.pt p ∈ 𝓁.cyl
    · have b5 : fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ (𝒦'.pt p) (c.incl x₀).2 = fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (𝒦'.pt p) w₁.2 + X.d (ambMap Φ a u) (𝒦'.pt p) ((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y (𝒦'.pt p))) := by
        rw [hYval Y a1 a2 a4 _ (𝒦'.off p), one_smul, 𝓁.cylF_mem r hp]
        exact congrArg _ ((congrArg _ (sub_self _)).trans (add_zero _))
      have b4 : ∀ x y : ℝ × (ι → ℝ), ∀ l s t : ℝ, x + y - (l + (t + -s), 0) = (x - (l, 0)) + (y - ((t, 0) - (s, 0))) := fun x y l s t => by
        refine Prod.ext ?_ (funext fun i => ?_)
        · change x.1 + y.1 - (l + (t + -s)) = x.1 - l + (y.1 - (t - s)); ring
        · change x.2 i + y.2 i - 0 = x.2 i - 0 + (y.2 i - (0 - 0)); ring
      rw [b5, hr0, b4, map_add, b1, Pi.zero_apply, zero_add, map_sub, map_sub, anchorShift_mem hp]; rfl
    · have b4 : ∀ x y : ℝ × (ι → ℝ), ∀ l s t : ℝ, x + (y + (s, 0)) - (l + (t + s), 0) = (x - (l, 0)) + (y - (t, 0)) := fun x y l s t => by
        refine Prod.ext ?_ (funext fun i => ?_)
        · change x.1 + (y.1 + s) - (l + (t + s)) = x.1 - l + (y.1 - t); ring
        · change x.2 i + (y.2 i + 0) - 0 = x.2 i - 0 + (y.2 i - 0); ring
      rw [hval _ (𝒦'.off p) hp, b4, map_add, b1, Pi.zero_apply, zero_add, map_sub, anchorShift_notMem hp]; rfl
  -- the difference of the variations
  set x' := Θ.symm x₀ with hx'
  have e2 : c.incl x₀ = (DomainVar.proj 𝒱 𝒱' (c'.incl x').1, (c'.incl x').2 + C (c'.incl x').1) := by rw [← hΘ, hx', Θ.apply_symm_apply]
  obtain ⟨s0, s1⟩ := hS w₁.1
  obtain ⟨g1, g2, g3⟩ := hF (S w₁.1)
  have e3 : ∀ p, 𝒦'.con 𝒜 h D₁ hℓ m (C ((c'.incl x').1 - (w₁.1 + S w₁.1))) p = 0 := fun p => by
    have b1 : 𝒦'.con 𝒜 h D₁ hℓ m (c'.incl x').2 = 0 := congrArg Prod.fst (c'.e_incl x')
    have b2 := e1 p
    have b3 : 𝒦'.con 𝒜 h D₁ hℓ m (C (S w₁.1)) p = -anchorShift Φ a u 𝓁 𝒦' Y p := (hC _ _ g1 g2 g3 p).trans (s1 Y _ a1 a2 a4 g1 g2 g3 p)
    rw [e2, map_add, b1, zero_add, ← hC w₁.1 Y a1 a2 a4 p] at b2
    rw [map_sub, map_add, map_sub, map_add, Pi.sub_apply, Pi.add_apply, b2, b3]; abel
  have e4 : DomainVar.proj 𝒱 𝒱' ((c'.incl x').1 - (w₁.1 + S w₁.1)) = 0 := by
    rw [map_sub, map_add, s0, add_zero, ← hv, e2, sub_self]
  obtain ⟨b1, b2, b4⟩ := hF ((c'.incl x').1 - (w₁.1 + S w₁.1))
  exact sub_eq_zero.1 (eq_zero_of_field hZ' e4 b1 b2 b4 fun p => zero_of_tan ht' ((hC _ _ b1 b2 b4 p).symm.trans (e3 p)))

/-- **The variation and the constants of `Θ⁻¹ x`** for a linear family of glued elements, also with points on the trivial cylinders. -/
theorem IsRelated.exists_varConst_shift (ho : HasOrbitEnds W J a u) {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (G : Y →ₗ[ℝ] V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) {c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁} {c' : ConstraintCut (conFree (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦') X₂} (ξ : Y →ₗ[ℝ] X₁)
    (hr : ∀ y, IsRelated 𝒜 h D₀ D₀ hℓ m Z₀ 𝒱' 𝒱 𝓁 (G y) (c.incl (ξ y)) 1)
    (hZ : Z = Z₀ ∪ range 𝒦.pt) (hZf : Z.Finite) (hZ' : Z' = Z ∪ range 𝒦'.pt) (hoff : ∀ p, 𝒦'.pt p ∉ Z) (hol : holFields X.j Z = ⊥) (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ a u)
    (hl : ∀ y, 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (c.incl (ξ y)).2 = 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (G y).2)
    (h₁ : ∀ y, 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (G y).2 = 0) (h₁' : ∀ y, 𝒦'.con 𝒜 h D₀ hℓ m (G y).2 = 0) (hcyl' : ∀ p, ∀ x ∈ 𝒦'.Υ p, x ∉ 𝓁.cyl ∧ 𝓁.fl x = 𝓁.fl (𝒦'.pt p))
    {C : V' →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {Θ : X₂ ≃L[ℝ] X₁} (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 𝒱' (c'.incl x).1, (c'.incl x).2 + C (c'.incl x).1))
    (hC : ∀ v (Y : X.S → E2), SmoothVectorField Y → (∀ x ∈ Z, Y x = 0) → IsDbar X.j Y (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val → ∀ p, 𝒦'.con 𝒜 h D₀ hℓ m (C v) p = 𝒦'.tan Φ a u p ((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y (𝒦'.pt p))))
    {S : V' →L[ℝ] V'} (hS : IsShiftMap 𝒱 𝒱' 𝒦' 𝓁 Φ a u S) :
    ∃ τ : V' →L[ℝ] (W.Γ → ℝ × ℝ), ∀ y, (c'.incl (Θ.symm (ξ y))).1 = (G y).1 + S (G y).1 ∧ (c'.incl (Θ.symm (ξ y))).2.1 = (G y).2.1 + τ (G y).1 := by
  have e1 : ∀ y, (c'.incl (Θ.symm (ξ y))).1 = (G y).1 + S (G y).1 := fun y => (hr y).fst_symm_shift hZ hZf hZ' hoff hol ht ht' (hl y) (h₁ y) (h₁' y) hcyl' hΘ hC hS
  let f : Y →ₗ[ℝ] V' := LinearMap.fst ℝ _ _ ∘ₗ G
  let κ : (V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) →ₗ[ℝ] (W.Γ → ℝ × ℝ) := LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _
  let g : Y →ₗ[ℝ] (W.Γ → ℝ × ℝ) := κ ∘ₗ ((c'.incl : X₂ →ₗ[ℝ] _) ∘ₗ (Θ.symm : X₁ →L[ℝ] X₂).toLinearMap ∘ₗ ξ - G)
  have hg : ∀ y, g y = (c'.incl (Θ.symm (ξ y))).2.1 - (G y).2.1 := fun _ => rfl
  have key : ∀ y, f y = 0 → g y = 0 := fun y hy => by
    have hy : (G y).1 = 0 := hy
    have h₂ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (c.incl (ξ y)).2 = 0 := c.e_incl (ξ y)
    have b4 : (c.incl (ξ y)).2 = (G y).2 := (hr y).snd_eq_of_zero ho hZ hol ht (hl y) (h₁ y) h₂ ((hr y).fst_eq (𝒦 := 𝒦) (𝒦' := 𝒦') hZ hol ht hZf hZ' hoff (Or.inr (hl y)) (h₁ y) h₂) hy
    have b5 := hΘ (Θ.symm (ξ y))
    rw [Θ.apply_symm_apply, e1 y, hy, map_zero, add_zero, map_zero, map_zero, add_zero] at b5
    rw [hg, ← b4, b5, sub_self]
  obtain ⟨τ, hτ⟩ := exists_factor f g key
  refine ⟨LinearMap.toContinuousLinearMap τ, fun y => ⟨e1 y, ?_⟩⟩
  exact (sub_eq_iff_eq_add'.1 ((hg y).symm.trans (hτ y)))

/-! ## 3. The isomorphism `δ` -/

variable {U₁ U₂ C₁ C₂ : Type} [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [FiniteDimensional ℝ U₁] [CompleteSpace U₁] [NormedAddCommGroup U₂] [NormedSpace ℝ U₂] [FiniteDimensional ℝ U₂] [CompleteSpace U₂]
  [NormedAddCommGroup C₁] [NormedSpace ℝ C₁] [FiniteDimensional ℝ C₁] [CompleteSpace C₁] [NormedAddCommGroup C₂] [NormedSpace ℝ C₂] [FiniteDimensional ℝ C₂] [CompleteSpace C₂]
  {κ : Type} [Fintype κ] {per cov : κ → ℝ} (hper : ∀ z, 0 < per z) (hcov : ∀ z, 0 < cov z)

/-- **The variations and the constants of the glued elements in the chart with fewer points**, also with points on the trivial cylinders. -/
theorem IsRelated.exists_glueDelta_shift (ho : HasOrbitEnds W J a u) {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (G : Y →ₗ[ℝ] V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) {c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁} {c' : ConstraintCut (conFree (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦') X₂} (ξ : Y →ₗ[ℝ] X₁)
    (hr : ∀ y, IsRelated 𝒜 h D₀ D₀ hℓ m Z₀ 𝒱' 𝒱 𝓁 (G y) (c.incl (ξ y)) 1)
    (hZ : Z = Z₀ ∪ range 𝒦.pt) (hZf : Z.Finite) (hZ' : Z' = Z ∪ range 𝒦'.pt) (hoff : ∀ p, 𝒦'.pt p ∉ Z) (hol : holFields X.j Z = ⊥) (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ a u)
    (hl : ∀ y, 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (c.incl (ξ y)).2 = 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (G y).2)
    (h₁ : ∀ y, 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (G y).2 = 0) (h₁' : ∀ y, 𝒦'.con 𝒜 h D₀ hℓ m (G y).2 = 0) (hcyl' : ∀ p, ∀ x ∈ 𝒦'.Υ p, x ∉ 𝓁.cyl ∧ 𝓁.fl x = 𝓁.fl (𝒦'.pt p))
    {C : V' →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {Θ : X₂ ≃L[ℝ] X₁} (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 𝒱' (c'.incl x).1, (c'.incl x).2 + C (c'.incl x).1))
    (hC : ∀ v (Y : X.S → E2), SmoothVectorField Y → (∀ x ∈ Z, Y x = 0) → IsDbar X.j Y (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val → ∀ p, 𝒦'.con 𝒜 h D₀ hℓ m (C v) p = 𝒦'.tan Φ a u p ((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y (𝒦'.pt p))))
    {S : V' →L[ℝ] V'} (hS : IsShiftMap 𝒱 𝒱' 𝒦' 𝓁 Φ a u S) (hi : ∀ v, v + S v = 0 → v = 0)
    (p : W.Γ → Prop) [DecidablePred p] (q : Y → ((U₁ × C₁) × (U₂ × C₂)) × (κ → ℝ × ℝ)) (γ : ((U₁ × U₂) × (κ → ℝ × ℝ)) ≃L[ℝ] V') (σ : (C₁ × C₂) ≃L[ℝ] ({x // ¬p x} → ℝ × ℝ))
    (hγ : ∀ y, (G y).1 = γ (((q y).1.1.1, (q y).1.2.1), neckScale per cov hper hcov (q y).2)) (hσ : ∀ y, (endSplit p (G y).2.1).1 = σ ((q y).1.1.2, (q y).1.2.2)) :
    ∃ τ : V' →L[ℝ] ({x // ¬p x} → ℝ × ℝ), ∀ y, (endSort 𝒜 h hℓ m p V' (c'.incl (Θ.symm (ξ y)))).1 = glueDelta hper hcov (γ.trans (addOne S hi)) σ τ (q y) := by
  obtain ⟨τ₀, hτ⟩ := IsRelated.exists_varConst_shift ho G ξ hr hZ hZf hZ' hoff hol ht ht' hl h₁ h₁' hcyl' hΘ hC hS
  -- the constants as a function of `v + S v`
  let τ₁ : V' →L[ℝ] (W.Γ → ℝ × ℝ) := τ₀ ∘L ((addOne S hi).symm : V' →L[ℝ] V')
  have hτ₁ : ∀ v, τ₁ (v + S v) = τ₀ v := fun v => congrArg τ₀ ((addOne S hi).symm_apply_apply v)
  refine ⟨ContinuousLinearMap.fst ℝ _ _ ∘L ((endSplit p).toContinuousLinearMap) ∘L τ₁, fun y => ?_⟩
  obtain ⟨e1, e2⟩ := hτ y
  have e3 : (γ.trans (addOne S hi)) (((q y).1.1.1, (q y).1.2.1), neckScale per cov hper hcov (q y).2) = (G y).1 + S (G y).1 := by rw [hγ]; rfl
  rw [glueDelta_apply, e3, ← hσ]
  refine Prod.ext e1 ?_
  change (endSplit p (c'.incl (Θ.symm (ξ y))).2.1).1 = (endSplit p (G y).2.1).1 + (endSplit p (τ₁ ((G y).1 + S (G y).1))).1
  rw [e2, hτ₁, map_add]; rfl

end SFT
