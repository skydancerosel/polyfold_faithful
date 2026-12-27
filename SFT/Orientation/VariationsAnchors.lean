import SFT.Orientation.VariationsGlue

/-!
# The variation at the glued building when the fields do not vanish at the anchors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

In `VariationsRemove` the vector fields between the glued family and the family for fewer points vanish at the anchors. This holds if the coordinates of the discs on the trivial cylinders are linear for the translation. For other coordinates the field which translates a trivial cylinder has a part which crosses the neck, and its values at the anchors enter the constraints at the points `z_q`, since these are taken relative to the anchors.
Here nothing is assumed on the values at the anchors.

* `anchorVal`: the part of the constraint at `z_q` which comes from the values of the field at the anchors.
* `exists_anchorMap`: the linear map `S : V' → ker π` which compensates `anchorVal`; `IsAnchorMap.eq_zero`: `S = 0` if the fields vanish at the anchors.
* **`IsRelated.fst_symm_anchor`**: `Θ⁻¹ x` has the variation `v + S v`, where `v` is the variation of the glued element.
* `IsLevelMap`, `exists_levelMap`, **`IsRelated.lev_sub_levelMap`**: the linear map `μ`.
* `levelVal`, **`IsRelated.lev_sub_anchor`**: the difference of two levels changes by a linear function of the variation.
* **`IsRelated.exists_glueDelta_anchor`**: the variations and the constants are given by `glueDelta (M ∘ γ) σ τ`, `M = 1 + S`; **`conjOr_glueDelta_anchor`**: it takes the complex orientations to the complex orientation, if `1 + t S` is injective for `0 ≤ t ≤ 1`.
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

/-! ## 1. The values at the anchors -/

/-- The vector fields of the variations (`DomainVar.exists_fields`), for a surface with several components. -/
theorem exists_fieldsN (𝒱 : DomainVar X.j Z V) (𝒱' : DomainVar X.j Z' V') {pt : P' → X.S} (hZ : Z.Finite) (hZ' : Z' = Z ∪ range pt) (hpt : Injective pt) (hoff : ∀ p, pt p ∉ Z) :
    ∃ Y : V' →ₗ[ℝ] X.S → E2, (∀ v, SmoothVectorField (Y v) ∧ (∀ x ∈ Z, Y v x = 0) ∧ IsDbar X.j (Y v) (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val) ∧
      (holFields X.j Z = ⊥ → (Bijective fun (v : LinearMap.ker (DomainVar.proj 𝒱 𝒱')) (p : P') => Y v (pt p)) ∧ ∀ v ∈ LinearMap.ker (DomainVar.proj 𝒱 𝒱'), ∀ p, Y (𝒱'.rot v) (pt p) = X.j.J (pt p) (Y v (pt p))) := by
  rcases isEmpty_or_nonempty X.S with hX | hX
  · have hP : IsEmpty P' := ⟨fun p => hX.elim (pt p)⟩
    have hV : ∀ v : V', v = 0 := fun v => 𝒱'.cls.injective (congrArg (General.H1.mk X.j Z') (Omega01.ext fun x => hX.elim x))
    exact ⟨0, fun v => ⟨fun x => hX.elim x, fun x => hX.elim x, fun _ _ x => hX.elim x⟩, fun _ => ⟨⟨fun v w _ => Subtype.ext ((hV v).trans (hV w).symm), fun t => ⟨0, funext fun p => hP.elim p⟩⟩, fun _ _ p => hP.elim p⟩⟩
  · exact DomainVar.exists_fields (m := 0) (X := X.conn) (pt := pt) 𝒱 𝒱' hZ hZ' hpt hoff


variable (𝒦') in
/-- **The contribution of the anchors** to the constraint at `z_q`, for the field `½ j Y`. -/
def anchorVal (Φ : Q → ι → ℝ) (a : X.S → ℝ) (u : X.S → Q) (Y : X.S → E2) (q : P') : N' q :=
  𝒦'.L q (((𝒦'.Υ q).card : ℝ)⁻¹ * ∑ x ∈ 𝒦'.Υ q, (X.d (ambMap Φ a u) x ((1 / 2 : ℝ) • X.j.J x (Y x))).1, 0)

theorem anchorVal_eq_zero {Y : X.S → E2} {q : P'} (hY : ∀ x ∈ 𝒦'.Υ q, Y x = 0) : anchorVal 𝒦' Φ a u Y q = 0 := by
  have h1 : ∑ x ∈ 𝒦'.Υ q, (X.d (ambMap Φ a u) x ((1 / 2 : ℝ) • X.j.J x (Y x))).1 = 0 := Finset.sum_eq_zero fun x hx => by rw [hY x hx, map_zero, smul_zero, map_zero]; rfl
  rw [anchorVal, h1, mul_zero]; exact map_zero _

theorem anchorVal_add (Y Y' : X.S → E2) (q : P') : anchorVal 𝒦' Φ a u (Y + Y') q = anchorVal 𝒦' Φ a u Y q + anchorVal 𝒦' Φ a u Y' q := by
  have h1 : ∀ x, (X.d (ambMap Φ a u) x ((1 / 2 : ℝ) • X.j.J x ((Y + Y') x))).1 = (X.d (ambMap Φ a u) x ((1 / 2 : ℝ) • X.j.J x (Y x))).1 + (X.d (ambMap Φ a u) x ((1 / 2 : ℝ) • X.j.J x (Y' x))).1 := fun x => by
    rw [Pi.add_apply, map_add, smul_add, map_add]; rfl
  rw [anchorVal, Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib, mul_add, anchorVal, anchorVal, ← map_add]
  exact congrArg _ (Prod.ext rfl (add_zero _).symm)

theorem anchorVal_smul (r : ℝ) (Y : X.S → E2) (q : P') : anchorVal 𝒦' Φ a u (r • Y) q = r • anchorVal 𝒦' Φ a u Y q := by
  have h1 : ∀ x, (X.d (ambMap Φ a u) x ((1 / 2 : ℝ) • X.j.J x ((r • Y) x))).1 = r * (X.d (ambMap Φ a u) x ((1 / 2 : ℝ) • X.j.J x (Y x))).1 := fun x => by
    rw [Pi.smul_apply, show X.j.J x (r • Y x) = r • X.j.J x (Y x) from map_smul _ _ _, smul_comm (1 / 2 : ℝ) r, map_smul]; rfl
  rw [anchorVal, Finset.sum_congr rfl fun x _ => h1 x, ← Finset.mul_sum, anchorVal, ← map_smul]
  exact congrArg _ (Prod.ext (by change _ = r * _; ring) (smul_zero _).symm)

/-- `S` **compensates the values at the anchors**: `S v` is a variation with `π (S v) = 0`, whose field at `z_q` has the constraint `- anchorVal`. -/
def IsAnchorMap (𝒱 : DomainVar X.j Z V) (𝒱' : DomainVar X.j Z' V') (𝒦' : FreeCon W ι P' N') (Φ : Q → ι → ℝ) (a : X.S → ℝ) (u : X.S → Q) (S : V' →L[ℝ] V') : Prop :=
  ∀ v, DomainVar.proj 𝒱 𝒱' (S v) = 0 ∧ ∀ Y Y₁ : X.S → E2, SmoothVectorField Y → (∀ x ∈ Z, Y x = 0) → IsDbar X.j Y (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val →
    SmoothVectorField Y₁ → (∀ x ∈ Z, Y₁ x = 0) → IsDbar X.j Y₁ (𝒱'.A (S v) - 𝒱.A (DomainVar.proj 𝒱 𝒱' (S v))).val → ∀ q, 𝒦'.tan Φ a u q ((1 / 2 : ℝ) • X.j.J (𝒦'.pt q) (Y₁ (𝒦'.pt q))) = -anchorVal 𝒦' Φ a u Y q

/-- Fields which vanish on `Z` are determined by `∂̄`. -/
theorem field_unique (hol : holFields X.j Z = ⊥) {Y Y' : X.S → E2} {A : Omega01 X.j} (h1 : SmoothVectorField Y) (h2 : ∀ x ∈ Z, Y x = 0) (h3 : IsDbar X.j Y A.val) (h1' : SmoothVectorField Y') (h2' : ∀ x ∈ Z, Y' x = 0) (h3' : IsDbar X.j Y' A.val) : Y = Y' :=
  holFields_unique hol h1 h2 h3 h1' h2' h3'

/-- A tangent vector at `z_q` with constraint `0` is `0`. -/
theorem zero_of_tan (ht' : 𝒦'.IsTransversal Φ a u) {q : P'} {t : E2} (h : 𝒦'.tan Φ a u q ((1 / 2 : ℝ) • X.j.J (𝒦'.pt q) t) = 0) : t = 0 := by
  have d2 := (ht' q).1 (h.trans (map_zero (𝒦'.tan Φ a u q)).symm)
  have d3 := (smul_eq_zero.1 d2).resolve_left (by norm_num)
  have d4 : X.j.J (𝒦'.pt q) (X.j.J (𝒦'.pt q) t) = -t := congrArg (fun T : E2 →L[ℝ] E2 => T t) (X.j.sq (𝒦'.pt q))
  rw [d3, map_zero] at d4
  exact neg_eq_zero.1 d4.symm

/-- **A variation with `π v = 0` whose field vanishes at the points `z_q` is `0`.** -/
theorem eq_zero_of_field (hZ' : Z' = Z ∪ range 𝒦'.pt) {v : V'} (h0 : DomainVar.proj 𝒱 𝒱' v = 0) {Y : X.S → E2} (b1 : SmoothVectorField Y) (b2 : ∀ x ∈ Z, Y x = 0) (b4 : IsDbar X.j Y (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val) (e5 : ∀ q, Y (𝒦'.pt q) = 0) : v = 0 := by
  have e6 : General.H1.mk X.j Z' (𝒱'.A v) = 0 := by
    refine General.H1.mk_eq_zero.2 ⟨Y, ⟨b1, fun y hy => ?_⟩, ?_⟩
    · rw [hZ'] at hy
      rcases hy with hy | ⟨p, rfl⟩
      exacts [b2 y hy, e5 p]
    · rw [h0, map_zero, sub_zero] at b4; exact b4
  exact 𝒱'.cls.injective (e6.trans (map_zero 𝒱'.cls).symm)

/-- **The map `S` exists.** -/
theorem exists_anchorMap (hZf : Z.Finite) (hZ' : Z' = Z ∪ range 𝒦'.pt) (hoff : ∀ p, 𝒦'.pt p ∉ Z) (hol : holFields X.j Z = ⊥) (ht' : 𝒦'.IsTransversal Φ a u) : ∃ S : V' →L[ℝ] V', IsAnchorMap 𝒱 𝒱' 𝒦' Φ a u S := by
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
  let μ : V' →ₗ[ℝ] (∀ q, N' q) :=
    { toFun := fun v q => anchorVal 𝒦' Φ a u (Y v) q
      map_add' := fun v w => funext fun q => by rw [map_add, anchorVal_add]; rfl
      map_smul' := fun r v => funext fun q => by rw [map_smul, anchorVal_smul]; rfl }
  refine ⟨LinearMap.toContinuousLinearMap (-(Submodule.subtype _ ∘ₗ σ ∘ₗ μ)), fun v => ⟨?_, fun Y₀ Y₁ a1 a2 a3 b1 b2 b3 q => ?_⟩⟩
  · change DomainVar.proj 𝒱 𝒱' (-((σ (μ v) : LinearMap.ker (DomainVar.proj 𝒱 𝒱')) : V')) = 0
    rw [map_neg, LinearMap.mem_ker.1 (σ (μ v)).2, neg_zero]
  · obtain rfl : Y₀ = Y v := field_unique hol a1 a2 a3 (hY v).1 (hY v).2.1 (hY v).2.2
    have e1 : Y₁ = Y (-((σ (μ v) : LinearMap.ker (DomainVar.proj 𝒱 𝒱')) : V')) := field_unique hol b1 b2 b3 (hY _).1 (hY _).2.1 (hY _).2.2
    have e2 : R (σ (μ v)) q = anchorVal 𝒦' Φ a u (Y v) q := congrFun (LinearMap.congr_fun hσ (μ v)) q
    rw [e1, ← e2, hR, map_neg, Pi.neg_apply, map_neg, smul_neg, map_neg]

/-- If the fields vanish at the anchors, then `S = 0`. -/
theorem IsAnchorMap.eq_zero {S : V' →L[ℝ] V'} (hS : IsAnchorMap 𝒱 𝒱' 𝒦' Φ a u S) (hZ' : Z' = Z ∪ range 𝒦'.pt) (ht' : 𝒦'.IsTransversal Φ a u) (hT : FieldsVanish 𝒱 𝒱' T) (hΥ' : ∀ p, (𝒦'.Υ p : Set X.S) ⊆ T) : S = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨Y, a1, a2, a3, a4⟩ := hT v
  obtain ⟨Y₁, b1, b2, -, b4⟩ := hT (S v)
  obtain ⟨h0, h1⟩ := hS v
  refine eq_zero_of_field hZ' h0 b1 b2 b4 fun q => ?_
  have e := h1 Y Y₁ a1 a2 a4 b1 b2 b4 q
  rw [anchorVal_eq_zero fun x hx => a3 x (hΥ' q hx), neg_zero] at e
  exact zero_of_tan ht' e

/-- For the injectivity of `1 + t S` it suffices to look at `ker π`. -/
theorem IsAnchorMap.injective_of_ker {S : V' →L[ℝ] V'} (hS : IsAnchorMap 𝒱 𝒱' 𝒦' Φ a u S) {t : ℝ} (hk : ∀ v, DomainVar.proj 𝒱 𝒱' v = 0 → v + t • S v = 0 → v = 0) (v : V') (hv : v + t • S v = 0) : v = 0 := by
  refine hk v ?_ hv
  have e := congrArg (DomainVar.proj 𝒱 𝒱') hv
  rwa [map_add, map_smul, (hS v).1, smul_zero, add_zero, map_zero] at e

/-! ## 2. The variation and the constants of `Θ⁻¹ x` -/

/-- The variation of a related element of the chart is `π v`. -/
theorem IsRelated.fst_eq {w₁ : V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w₂ : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} (hr : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱' 𝒱 𝓁 w₁ w₂ 1) (hZ : Z = Z₀ ∪ range 𝒦.pt) (hol : holFields X.j Z = ⊥) (ht : 𝒦.IsTransversal Φ a u)
    (hZf : Z.Finite) (hZ' : Z' = Z ∪ range 𝒦'.pt) (hoff : ∀ p, 𝒦'.pt p ∉ Z)
    (hl : (∀ p, 𝒦.pt p ∉ 𝓁.cyl) ∨ 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₂.2 = 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2)
    (h₁ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 = 0) (h₂ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₂.2 = 0) : w₂.1 = DomainVar.proj 𝒱 𝒱' w₁.1 := by
  -- the fields vanish on the empty set of anchors
  obtain ⟨Y, hY, -⟩ := exists_fieldsN 𝒱 𝒱' hZf hZ' 𝒦'.inj hoff
  exact (hr.values_eq (𝒦 := 𝒦) (T := ∅) hZ hol ht (fun v => ⟨Y v, (hY v).1, (hY v).2.1, fun _ hx => hx.elim, (hY v).2.2⟩) hl h₁ h₂).1

/-- **For the variation `0` related elements with the same levels are equal.** -/
theorem IsRelated.snd_eq_of_zero (ho : HasOrbitEnds W J a u) {w₁ : V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w₂ : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} (hr : IsRelated 𝒜 h D₀ D₀ hℓ m Z₀ 𝒱' 𝒱 𝓁 w₁ w₂ 1) (hZ : Z = Z₀ ∪ range 𝒦.pt) (hol : holFields X.j Z = ⊥) (ht : 𝒦.IsTransversal Φ a u)
    (hl : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₂.2 = 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2)
    (h₁ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 = 0) (h₂ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₂.2 = 0) (hv : w₂.1 = DomainVar.proj 𝒱 𝒱' w₁.1) (hy : w₁.1 = 0) : w₂.2 = w₁.2 := by
  obtain ⟨r, hr'⟩ := hr.exists_values (𝒦 := 𝒦) hZ hol ht (Or.inr hl) h₁ h₂
  rw [hv, hy, map_zero, map_zero, map_zero, sub_zero] at hr'
  have b1 := hr' (fun _ => 0) smoothVectorField_zero (fun _ _ => rfl) isDbar_zero
  have b2 : ∀ y' ∉ W.pts, fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y' w₂.2 = fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y' w₁.2 + (𝓁.shiftF ι r y' - (1 : ℝ) • 𝓁.cylF ι r y') := fun y' hy' => by
    rw [b1 y' hy', map_zero, smul_zero, map_zero, zero_add]
  -- the shift is zero
  have b3 : r = 0 := funext fun i => by
    have e3 : ∀ x ∈ 𝓁.Υ i, fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ x w₂.2 = ((fun y' => fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y' w₁.2) + 𝓁.shiftF ι r) x := fun x hx => by
      rw [b2 x (𝓁.off i x hx), 𝓁.shiftF_sub_cylF r (𝓁.cyl_anchor i x hx)]; rfl
    have e4 := congrFun hl i
    rw [𝓁.lev_apply, 𝓁.lev_apply, 𝓁.lvl_congr e3, 𝓁.lvl_add, 𝓁.lvl_shiftF] at e4
    exact add_eq_left.1 e4
  exact sub_eq_zero.1 (fullEv_injective (D₀ := D₀) ho fun y' hy' => by
    rw [map_sub, b2 y' hy', b3, map_zero, map_zero, Pi.zero_apply, smul_zero, sub_zero, add_zero, sub_self])

/-- **The variation of `Θ⁻¹ x` is `v + S v`**, where `v` is the variation of the glued element `w₁` and `S` the map of `exists_anchorMap`. Nothing is assumed on the values of the fields at the anchors. -/
theorem IsRelated.fst_symm_anchor {w₁ : V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {c : ConstraintCut (𝒦.conV 𝒜 h D₁ hℓ m V) X₁} {c' : ConstraintCut (conFree (V' := V') 𝒜 h D₁ hℓ m 𝒦 𝒦') X₂} {x : X₁} (hr : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱' 𝒱 𝓁 w₁ (c.incl x) 1)
    (hZ : Z = Z₀ ∪ range 𝒦.pt) (hZf : Z.Finite) (hZ' : Z' = Z ∪ range 𝒦'.pt) (hoff : ∀ p, 𝒦'.pt p ∉ Z) (hol : holFields X.j Z = ⊥) (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ a u)
    (hl : (∀ p, 𝒦.pt p ∉ 𝓁.cyl) ∨ 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ (c.incl x).2 = 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2)
    (h₁ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 = 0) (h₁' : 𝒦'.con 𝒜 h D₀ hℓ m w₁.2 = 0) (hcyl : ∀ p, 𝒦'.pt p ∉ 𝓁.cyl) (hcyl' : ∀ p, ∀ x ∈ 𝒦'.Υ p, x ∉ 𝓁.cyl ∧ 𝓁.fl x = 𝓁.fl (𝒦'.pt p))
    {C : V' →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {Θ : X₂ ≃L[ℝ] X₁} (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 𝒱' (c'.incl x).1, (c'.incl x).2 + C (c'.incl x).1))
    (hC : ∀ v (Y : X.S → E2), SmoothVectorField Y → (∀ x ∈ Z, Y x = 0) → IsDbar X.j Y (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val → ∀ p, 𝒦'.con 𝒜 h D₁ hℓ m (C v) p = 𝒦'.tan Φ a u p ((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y (𝒦'.pt p))))
    {S : V' →L[ℝ] V'} (hS : IsAnchorMap 𝒱 𝒱' 𝒦' Φ a u S) :
    (c'.incl (Θ.symm x)).1 = w₁.1 + S w₁.1 := by
  have h₂ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ (c.incl x).2 = 0 := c.e_incl x
  have hv := hr.fst_eq (𝒦 := 𝒦) (𝒦' := 𝒦') hZ hol ht hZf hZ' hoff hl h₁ h₂
  obtain ⟨r, hYval⟩ := hr.exists_values (𝒦 := 𝒦) hZ hol ht hl h₁ h₂
  rw [hv] at hYval
  obtain ⟨F, hF, -⟩ := exists_fieldsN 𝒱 𝒱' hZf hZ' 𝒦'.inj hoff
  obtain ⟨a1, a2, a4⟩ := hF w₁.1
  set Y := F w₁.1 with hYdef
  have hval : ∀ y ∉ W.pts, y ∉ 𝓁.cyl → fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y (c.incl x).2 = fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w₁.2 + (X.d (ambMap Φ a u) y ((1 / 2 : ℝ) • X.j.J y (Y y)) + (r (𝓁.fl y), 0)) := fun y hy hy' => by
    rw [hYval Y a1 a2 a4 y hy, 𝓁.shiftF_sub_cylF r hy']
  -- the constraints of `x` at the points `z_q`
  have e1 : ∀ p, 𝒦'.con 𝒜 h D₁ hℓ m (c.incl x).2 p = 𝒦'.tan Φ a u p ((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y (𝒦'.pt p))) - anchorVal 𝒦' Φ a u Y p := fun p => by
    have b1 := congrFun h₁' p
    rw [FreeCon.con_apply] at b1 ⊢
    set A := ((𝒦'.Υ p).card : ℝ)⁻¹ * ∑ x ∈ 𝒦'.Υ p, (X.d (ambMap Φ a u) x ((1 / 2 : ℝ) • X.j.J x (Y x))).1 with hA
    have b2 : 𝒦'.lvl 𝒜 h D₁ hℓ m p (c.incl x).2 = 𝒦'.lvl 𝒜 h D₀ hℓ m p w₁.2 + (A + r (𝓁.fl (𝒦'.pt p))) := by
      have h0 : ((𝒦'.Υ p).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (𝒦'.nonempty p))
      have b3 : ∀ y ∈ 𝒦'.Υ p, (fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y (c.incl x).2).1 = (fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w₁.2).1 + ((X.d (ambMap Φ a u) y ((1 / 2 : ℝ) • X.j.J y (Y y))).1 + r (𝓁.fl (𝒦'.pt p))) := fun y hy => by
        rw [hval y (𝒦'.offΥ p y hy) (hcyl' p y hy).1, (hcyl' p y hy).2]; rfl
      rw [FreeCon.lvl_apply, FreeCon.lvl_apply, Finset.sum_congr rfl b3, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, mul_add, inv_mul_cancel_left₀ h0]
    rw [hval _ (𝒦'.off p) (hcyl p), b2]
    have b4 : ∀ x y : ℝ × (ι → ℝ), ∀ l s t : ℝ, x + (y + (s, 0)) - (l + (t + s), 0) = (x - (l, 0)) + (y - (t, 0)) := fun x y l s t => by
      refine Prod.ext ?_ (funext fun i => ?_)
      · change x.1 + (y.1 + s) - (l + (t + s)) = x.1 - l + (y.1 - t); ring
      · change x.2 i + (y.2 i + 0) - 0 = x.2 i - 0 + (y.2 i - 0); ring
    rw [b4, map_add, b1, Pi.zero_apply, zero_add, map_sub]; rfl
  -- the difference of the variations
  set x' := Θ.symm x with hx'
  have e2 : c.incl x = (DomainVar.proj 𝒱 𝒱' (c'.incl x').1, (c'.incl x').2 + C (c'.incl x').1) := by rw [← hΘ, hx', Θ.apply_symm_apply]
  obtain ⟨s0, s1⟩ := hS w₁.1
  obtain ⟨g1, g2, g3⟩ := hF (S w₁.1)
  have e3 : ∀ p, 𝒦'.con 𝒜 h D₁ hℓ m (C ((c'.incl x').1 - (w₁.1 + S w₁.1))) p = 0 := fun p => by
    have b1 : 𝒦'.con 𝒜 h D₁ hℓ m (c'.incl x').2 = 0 := congrArg Prod.fst (c'.e_incl x')
    have b2 := e1 p
    have b3 : 𝒦'.con 𝒜 h D₁ hℓ m (C (S w₁.1)) p = -anchorVal 𝒦' Φ a u Y p := (hC _ _ g1 g2 g3 p).trans (s1 Y _ a1 a2 a4 g1 g2 g3 p)
    rw [e2, map_add, b1, zero_add, ← hC w₁.1 Y a1 a2 a4 p] at b2
    rw [map_sub, map_add, map_sub, map_add, Pi.sub_apply, Pi.add_apply, b2, b3]; abel
  have e4 : DomainVar.proj 𝒱 𝒱' ((c'.incl x').1 - (w₁.1 + S w₁.1)) = 0 := by
    rw [map_sub, map_add, s0, add_zero, ← hv, e2, sub_self]
  obtain ⟨b1, b2, b4⟩ := hF ((c'.incl x').1 - (w₁.1 + S w₁.1))
  exact sub_eq_zero.1 (eq_zero_of_field hZ' e4 b1 b2 b4 fun p => zero_of_tan ht' ((hC _ _ b1 b2 b4 p).symm.trans (e3 p)))

/-- **The variation and the constants of `Θ⁻¹ x`** for a linear family of glued elements, without a condition at the anchors. -/
theorem IsRelated.exists_varConst_anchor (ho : HasOrbitEnds W J a u) {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (G : Y →ₗ[ℝ] V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) {c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁} {c' : ConstraintCut (conFree (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦') X₂} (ξ : Y →ₗ[ℝ] X₁)
    (hr : ∀ y, IsRelated 𝒜 h D₀ D₀ hℓ m Z₀ 𝒱' 𝒱 𝓁 (G y) (c.incl (ξ y)) 1)
    (hZ : Z = Z₀ ∪ range 𝒦.pt) (hZf : Z.Finite) (hZ' : Z' = Z ∪ range 𝒦'.pt) (hoff : ∀ p, 𝒦'.pt p ∉ Z) (hol : holFields X.j Z = ⊥) (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ a u)
    (hPc : ∀ p, 𝒦.pt p ∉ 𝓁.cyl) (hl : ∀ y, (G y).1 = 0 → 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (c.incl (ξ y)).2 = 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (G y).2)
    (h₁ : ∀ y, 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (G y).2 = 0) (h₁' : ∀ y, 𝒦'.con 𝒜 h D₀ hℓ m (G y).2 = 0) (hcyl : ∀ p, 𝒦'.pt p ∉ 𝓁.cyl) (hcyl' : ∀ p, ∀ x ∈ 𝒦'.Υ p, x ∉ 𝓁.cyl ∧ 𝓁.fl x = 𝓁.fl (𝒦'.pt p))
    {C : V' →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {Θ : X₂ ≃L[ℝ] X₁} (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 𝒱' (c'.incl x).1, (c'.incl x).2 + C (c'.incl x).1))
    (hC : ∀ v (Y : X.S → E2), SmoothVectorField Y → (∀ x ∈ Z, Y x = 0) → IsDbar X.j Y (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val → ∀ p, 𝒦'.con 𝒜 h D₀ hℓ m (C v) p = 𝒦'.tan Φ a u p ((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y (𝒦'.pt p))))
    {S : V' →L[ℝ] V'} (hS : IsAnchorMap 𝒱 𝒱' 𝒦' Φ a u S) :
    ∃ τ : V' →L[ℝ] (W.Γ → ℝ × ℝ), ∀ y, (c'.incl (Θ.symm (ξ y))).1 = (G y).1 + S (G y).1 ∧ (c'.incl (Θ.symm (ξ y))).2.1 = (G y).2.1 + τ (G y).1 := by
  have e1 : ∀ y, (c'.incl (Θ.symm (ξ y))).1 = (G y).1 + S (G y).1 := fun y => (hr y).fst_symm_anchor hZ hZf hZ' hoff hol ht ht' (Or.inl hPc) (h₁ y) (h₁' y) hcyl hcyl' hΘ hC hS
  let f : Y →ₗ[ℝ] V' := LinearMap.fst ℝ _ _ ∘ₗ G
  let κ : (V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) →ₗ[ℝ] (W.Γ → ℝ × ℝ) := LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _
  let g : Y →ₗ[ℝ] (W.Γ → ℝ × ℝ) := κ ∘ₗ ((c'.incl : X₂ →ₗ[ℝ] _) ∘ₗ (Θ.symm : X₁ →L[ℝ] X₂).toLinearMap ∘ₗ ξ - G)
  have hg : ∀ y, g y = (c'.incl (Θ.symm (ξ y))).2.1 - (G y).2.1 := fun _ => rfl
  have key : ∀ y, f y = 0 → g y = 0 := fun y hy => by
    have hy : (G y).1 = 0 := hy
    have h₂ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (c.incl (ξ y)).2 = 0 := c.e_incl (ξ y)
    have b4 : (c.incl (ξ y)).2 = (G y).2 := (hr y).snd_eq_of_zero ho hZ hol ht (hl y hy) (h₁ y) h₂ ((hr y).fst_eq (𝒦 := 𝒦) (𝒦' := 𝒦') hZ hol ht hZf hZ' hoff (Or.inl hPc) (h₁ y) h₂) hy
    have b5 := hΘ (Θ.symm (ξ y))
    rw [Θ.apply_symm_apply, e1 y, hy, map_zero, add_zero, map_zero, map_zero, add_zero] at b5
    rw [hg, ← b4, b5, sub_self]
  obtain ⟨τ, hτ⟩ := exists_factor f g key
  refine ⟨LinearMap.toContinuousLinearMap τ, fun y => ⟨e1 y, ?_⟩⟩
  exact (sub_eq_iff_eq_add'.1 ((hg y).symm.trans (hτ y)))

/-- **The part of the level** `ℓ_i` which comes from the values of the field at the anchors of `𝓁'`. -/
def levelVal (𝓁' : FloorLevels W I) (Φ : Q → ι → ℝ) (a : X.S → ℝ) (u : X.S → Q) (Y : X.S → E2) : I → ℝ :=
  𝓁'.lvl fun y => X.d (ambMap Φ a u) y ((1 / 2 : ℝ) • X.j.J y (Y y))

/-- **Two levels of related pairs**: `ℓ_u - ℓ_v` changes by `levelVal 𝓁₁ Y - levelVal 𝓁₂ Y`, a linear function of the variation of `w₁`, where `Y` is its field. Nothing is assumed on the values of `Y` at the anchors. -/
theorem IsRelated.lev_sub_anchor {w₁ : V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w₂ : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} (hr : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱' 𝒱 𝓁 w₁ w₂ 1) (hZ : Z = Z₀ ∪ range 𝒦.pt) (hol : holFields X.j Z = ⊥) (ht : 𝒦.IsTransversal Φ a u)
    (hl : (∀ p, 𝒦.pt p ∉ 𝓁.cyl) ∨ 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₂.2 = 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2)
    (h₁ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 = 0) (h₂ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₂.2 = 0)
    {𝓁₁ 𝓁₂ : FloorLevels W I} (hfl₁ : 𝓁₁.fl = 𝓁.fl) (hfl₂ : 𝓁₂.fl = 𝓁.fl) (hc₁ : 𝓁₁.cyl = 𝓁.cyl) (hc₂ : 𝓁₂.cyl = 𝓁.cyl)
    {Y : X.S → E2} (a1 : SmoothVectorField Y) (a2 : ∀ x ∈ Z, Y x = 0) (a3 : IsDbar X.j Y (𝒱'.A w₁.1 - 𝒱.A w₂.1).val) :
    𝓁₁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₂.2 - 𝓁₂.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₂.2 =
      𝓁₁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 - 𝓁₂.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 + (levelVal 𝓁₁ Φ a u Y - levelVal 𝓁₂ Φ a u Y) := by
  obtain ⟨r, e⟩ := hr.exists_values (𝒦 := 𝒦) hZ hol ht hl h₁ h₂
  have key : ∀ 𝓁' : FloorLevels W I, 𝓁'.fl = 𝓁.fl → 𝓁'.cyl = 𝓁.cyl → 𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₂.2 = 𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 + (levelVal 𝓁' Φ a u Y + r) := fun 𝓁' hfl hc => funext fun i => by
    have e3 : ∀ x ∈ 𝓁'.Υ i, fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ x w₂.2 = ((fun y => fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w₁.2) + ((fun y => X.d (ambMap Φ a u) y ((1 / 2 : ℝ) • X.j.J y (Y y))) + 𝓁'.shiftF ι r)) x := fun x hx => by
      rw [e Y a1 a2 a3 x (𝓁'.off i x hx), 𝓁.shiftF_sub_cylF r (hc ▸ 𝓁'.cyl_anchor i x hx), ← hfl]; rfl
    rw [Pi.add_apply, Pi.add_apply, 𝓁'.lev_apply, 𝓁'.lev_apply, 𝓁'.lvl_congr e3, 𝓁'.lvl_add, 𝓁'.lvl_add, 𝓁'.lvl_shiftF]; rfl
  rw [key 𝓁₁ hfl₁ hc₁, key 𝓁₂ hfl₂ hc₂]
  abel

theorem levelVal_add (𝓁' : FloorLevels W I) (Y Y' : X.S → E2) : levelVal 𝓁' Φ a u (Y + Y') = levelVal 𝓁' Φ a u Y + levelVal 𝓁' Φ a u Y' := funext fun i => by
  rw [Pi.add_apply, levelVal, levelVal, levelVal, ← 𝓁'.lvl_add]
  refine 𝓁'.lvl_congr fun x _ => ?_
  rw [Pi.add_apply, Pi.add_apply, map_add, smul_add, map_add]

theorem levelVal_smul (𝓁' : FloorLevels W I) (r : ℝ) (Y : X.S → E2) : levelVal 𝓁' Φ a u (r • Y) = r • levelVal 𝓁' Φ a u Y := funext fun i => by
  rw [Pi.smul_apply, smul_eq_mul, levelVal, levelVal, ← 𝓁'.lvl_smul]
  refine 𝓁'.lvl_congr fun x _ => ?_
  rw [Pi.smul_apply, Pi.smul_apply, show X.j.J x (r • Y x) = r • X.j.J x (Y x) from map_smul _ _ _, smul_comm (1 / 2 : ℝ) r, map_smul]

/-- `μ v` **is the change of `ℓ_u - ℓ_v`** for the field of the variation `v`. -/
def IsLevelMap (𝒱 : DomainVar X.j Z V) (𝒱' : DomainVar X.j Z' V') (𝓁₁ 𝓁₂ : FloorLevels W I) (Φ : Q → ι → ℝ) (a : X.S → ℝ) (u : X.S → Q) (μ : V' →L[ℝ] (I → ℝ)) : Prop :=
  ∀ v (Y : X.S → E2), SmoothVectorField Y → (∀ x ∈ Z, Y x = 0) → IsDbar X.j Y (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val → μ v = levelVal 𝓁₁ Φ a u Y - levelVal 𝓁₂ Φ a u Y

/-- **The map `μ` exists.** -/
theorem exists_levelMap (𝓁₁ 𝓁₂ : FloorLevels W I) (hZf : Z.Finite) (hZ' : Z' = Z ∪ range 𝒦'.pt) (hoff : ∀ p, 𝒦'.pt p ∉ Z) (hol : holFields X.j Z = ⊥) : ∃ μ : V' →L[ℝ] (I → ℝ), IsLevelMap 𝒱 𝒱' 𝓁₁ 𝓁₂ Φ a u μ := by
  obtain ⟨Y, hY, -⟩ := exists_fieldsN 𝒱 𝒱' hZf hZ' 𝒦'.inj hoff
  let μ : V' →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun v => levelVal 𝓁₁ Φ a u (Y v) - levelVal 𝓁₂ Φ a u (Y v)
      map_add' := fun v w => by rw [map_add, levelVal_add, levelVal_add]; abel
      map_smul' := fun r v => by rw [map_smul, levelVal_smul, levelVal_smul, RingHom.id_apply, smul_sub] }
  refine ⟨LinearMap.toContinuousLinearMap μ, fun v Y' b1 b2 b3 => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hY v
  rw [field_unique hol b1 b2 b3 a1 a2 a3]; rfl

/-- **Two levels of related pairs**, with the map `μ`: `(ℓ_u - ℓ_v)(w₂) = (ℓ_u - ℓ_v)(w₁) + μ v`, where `v` is the variation of `w₁`. -/
theorem IsRelated.lev_sub_levelMap {w₁ : V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w₂ : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} (hr : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱' 𝒱 𝓁 w₁ w₂ 1) (hZ : Z = Z₀ ∪ range 𝒦.pt) (hol : holFields X.j Z = ⊥) (ht : 𝒦.IsTransversal Φ a u)
    (hZf : Z.Finite) (hZ' : Z' = Z ∪ range 𝒦'.pt) (hoff : ∀ p, 𝒦'.pt p ∉ Z)
    (hl : (∀ p, 𝒦.pt p ∉ 𝓁.cyl) ∨ 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₂.2 = 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2)
    (h₁ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 = 0) (h₂ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₂.2 = 0)
    {𝓁₁ 𝓁₂ : FloorLevels W I} (hfl₁ : 𝓁₁.fl = 𝓁.fl) (hfl₂ : 𝓁₂.fl = 𝓁.fl) (hc₁ : 𝓁₁.cyl = 𝓁.cyl) (hc₂ : 𝓁₂.cyl = 𝓁.cyl) {μ : V' →L[ℝ] (I → ℝ)} (hμ : IsLevelMap 𝒱 𝒱' 𝓁₁ 𝓁₂ Φ a u μ) :
    𝓁₁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₂.2 - 𝓁₂.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₂.2 =
      𝓁₁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 - 𝓁₂.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 + μ w₁.1 := by
  obtain ⟨Y, hY, -⟩ := exists_fieldsN 𝒱 𝒱' hZf hZ' 𝒦'.inj hoff
  obtain ⟨a1, a2, a3⟩ := hY w₁.1
  have hv := hr.fst_eq (𝒦 := 𝒦) (𝒦' := 𝒦') hZ hol ht hZf hZ' hoff hl h₁ h₂
  rw [hμ w₁.1 _ a1 a2 a3]
  exact hr.lev_sub_anchor (𝒦 := 𝒦) hZ hol ht hl h₁ h₂ hfl₁ hfl₂ hc₁ hc₂ a1 a2 (by rw [hv]; exact a3)

/-! ## 3. The isomorphism `δ` -/

variable {U₁ U₂ C₁ C₂ : Type} [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [FiniteDimensional ℝ U₁] [CompleteSpace U₁] [NormedAddCommGroup U₂] [NormedSpace ℝ U₂] [FiniteDimensional ℝ U₂] [CompleteSpace U₂]
  [NormedAddCommGroup C₁] [NormedSpace ℝ C₁] [FiniteDimensional ℝ C₁] [CompleteSpace C₁] [NormedAddCommGroup C₂] [NormedSpace ℝ C₂] [FiniteDimensional ℝ C₂] [CompleteSpace C₂]
  {κ : Type} [Fintype κ] {per cov : κ → ℝ} (hper : ∀ z, 0 < per z) (hcov : ∀ z, 0 < cov z)

/-- `1 + S` as an isomorphism. -/
def addOne (S : V' →L[ℝ] V') (hi : ∀ v, v + S v = 0 → v = 0) : V' ≃L[ℝ] V' :=
  (LinearEquiv.ofInjectiveEndo (LinearMap.id + (S : V' →ₗ[ℝ] V')) (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 hi))).toContinuousLinearEquiv

theorem addOne_apply (S : V' →L[ℝ] V') (hi : ∀ v, v + S v = 0 → v = 0) (v : V') : addOne S hi v = v + S v := rfl

/-- `1 + S` keeps the orientations, if `1 + t S` is injective for `0 ≤ t ≤ 1`. -/
theorem conjOr_addOne (S : V' →L[ℝ] V') (hi : ∀ t : unitInterval, ∀ v, v + (t : ℝ) • S v = 0 → v = 0) (hi' : ∀ v, v + S v = 0 → v = 0) (o : Or (Orientation.zK V')) :
    conjOr (addOne S hi') (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) o = o := by
  have h := conjOr_of_path (fun t => addOne ((t : ℝ) • S) (hi t)) (continuous_clm_of_apply fun v => by
    change Continuous fun t : unitInterval => v + (t : ℝ) • S v
    fun_prop) (fun v => by
      rw [addOne_apply]
      change v + (0 : ℝ) • S v = v; rw [zero_smul, add_zero]) o
  refine (conjOr_congr (fun v => ?_) (fun _ => rfl) _ _ _).trans h
  rw [addOne_apply, addOne_apply]
  change v + S v = v + (1 : ℝ) • S v; rw [one_smul]

/-- **The variations and the constants of the glued elements in the chart with fewer points**, without a condition at the anchors. -/
theorem IsRelated.exists_glueDelta_anchor (ho : HasOrbitEnds W J a u) {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (G : Y →ₗ[ℝ] V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) {c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁} {c' : ConstraintCut (conFree (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦') X₂} (ξ : Y →ₗ[ℝ] X₁)
    (hr : ∀ y, IsRelated 𝒜 h D₀ D₀ hℓ m Z₀ 𝒱' 𝒱 𝓁 (G y) (c.incl (ξ y)) 1)
    (hZ : Z = Z₀ ∪ range 𝒦.pt) (hZf : Z.Finite) (hZ' : Z' = Z ∪ range 𝒦'.pt) (hoff : ∀ p, 𝒦'.pt p ∉ Z) (hol : holFields X.j Z = ⊥) (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ a u)
    (hPc : ∀ p, 𝒦.pt p ∉ 𝓁.cyl) (hl : ∀ y, (G y).1 = 0 → 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (c.incl (ξ y)).2 = 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (G y).2)
    (h₁ : ∀ y, 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (G y).2 = 0) (h₁' : ∀ y, 𝒦'.con 𝒜 h D₀ hℓ m (G y).2 = 0) (hcyl : ∀ p, 𝒦'.pt p ∉ 𝓁.cyl) (hcyl' : ∀ p, ∀ x ∈ 𝒦'.Υ p, x ∉ 𝓁.cyl ∧ 𝓁.fl x = 𝓁.fl (𝒦'.pt p))
    {C : V' →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {Θ : X₂ ≃L[ℝ] X₁} (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 𝒱' (c'.incl x).1, (c'.incl x).2 + C (c'.incl x).1))
    (hC : ∀ v (Y : X.S → E2), SmoothVectorField Y → (∀ x ∈ Z, Y x = 0) → IsDbar X.j Y (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val → ∀ p, 𝒦'.con 𝒜 h D₀ hℓ m (C v) p = 𝒦'.tan Φ a u p ((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y (𝒦'.pt p))))
    {S : V' →L[ℝ] V'} (hS : IsAnchorMap 𝒱 𝒱' 𝒦' Φ a u S) (hi : ∀ v, v + S v = 0 → v = 0)
    (p : W.Γ → Prop) [DecidablePred p] (q : Y → ((U₁ × C₁) × (U₂ × C₂)) × (κ → ℝ × ℝ)) (γ : ((U₁ × U₂) × (κ → ℝ × ℝ)) ≃L[ℝ] V') (σ : (C₁ × C₂) ≃L[ℝ] ({x // ¬p x} → ℝ × ℝ))
    (hγ : ∀ y, (G y).1 = γ (((q y).1.1.1, (q y).1.2.1), neckScale per cov hper hcov (q y).2)) (hσ : ∀ y, (endSplit p (G y).2.1).1 = σ ((q y).1.1.2, (q y).1.2.2)) :
    ∃ τ : V' →L[ℝ] ({x // ¬p x} → ℝ × ℝ), ∀ y, (endSort 𝒜 h hℓ m p V' (c'.incl (Θ.symm (ξ y)))).1 = glueDelta hper hcov (γ.trans (addOne S hi)) σ τ (q y) := by
  obtain ⟨τ₀, hτ⟩ := IsRelated.exists_varConst_anchor ho G ξ hr hZ hZf hZ' hoff hol ht ht' hPc hl h₁ h₁' hcyl hcyl' hΘ hC hS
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

/-- **`δ` takes the complex orientations to the complex orientation**, also with `1 + S`, if `1 + t S` is injective for `0 ≤ t ≤ 1`. -/
theorem conjOr_glueDelta_anchor {C' : Type} [NormedAddCommGroup C'] [NormedSpace ℝ C'] [FiniteDimensional ℝ C'] [CompleteSpace C'] {J₁ : U₁ →L[ℝ] U₁} {J₂ : U₂ →L[ℝ] U₂} {J' : V' →L[ℝ] V'} {I₁ : C₁ →L[ℝ] C₁} {I₂ : C₂ →L[ℝ] C₂} {I' : C' →L[ℝ] C'}
    (h₁ : ∀ v, J₁ (J₁ v) = -v) (h₂ : ∀ v, J₂ (J₂ v) = -v) (h' : ∀ v, J' (J' v) = -v) (i₁ : ∀ v, I₁ (I₁ v) = -v) (i₂ : ∀ v, I₂ (I₂ v) = -v) (i' : ∀ v, I' (I' v) = -v)
    (γ : ((U₁ × U₂) × (κ → ℝ × ℝ)) ≃L[ℝ] V') (hγ : ∀ v w x, γ ((J₁ v, J₂ w), rotK κ x) = J' (γ ((v, w), x))) (σ : (C₁ × C₂) ≃L[ℝ] C') (hσ : ∀ v w, σ (I₁ v, I₂ w) = I' (σ (v, w))) (τ : V' →L[ℝ] C')
    (S : V' →L[ℝ] V') (hi : ∀ t : unitInterval, ∀ v, v + (t : ℝ) • S v = 0 → v = 0) (hi' : ∀ v, v + S v = 0 → v = 0) :
    conjOr (glueDelta hper hcov (γ.trans (addOne S hi')) σ τ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (sumK (sumK (sumK (vcx h₁) (vcx i₁)) (sumK (vcx h₂) (vcx i₂))) (vcx (rotK_sq κ))) = sumK (vcx h') (vcx i') := by
  let M := (addOne S hi').prodCongr (ContinuousLinearEquiv.refl ℝ C')
  let τ₁ : V' →L[ℝ] C' := τ ∘L (addOne S hi' : V' →L[ℝ] V')
  have e1 := conjOr_glueDelta hper hcov h₁ h₂ h' i₁ i₂ i' γ hγ σ hσ τ₁
  have e2 : conjOr M (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv M) (sumK (vcx h') (vcx i')) = sumK (vcx h') (vcx i') := by
    rw [conjOr_sumK, conjOr_addOne S hi hi']
    exact congrArg (sumK (vcx h')) (conjOr_refl _ _)
  rw [← conjOr_conjOr_congr (zK_equiv (glueDelta hper hcov γ σ τ₁)) (zK_equiv M) (zK_equiv (glueDelta hper hcov (γ.trans (addOne S hi')) σ τ)) (fun _ => rfl) (fun _ => rfl), e1, e2]

end SFT
