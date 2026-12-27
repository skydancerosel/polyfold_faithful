import SFT.Orientation.FreePoints

/-!
# Points with constraints on the old trivial cylinders can be left out, for all families of variations

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `Z' = Z ∪ {z_q}`, let `𝒱`, `𝒱'` be **any** families of variations of the complex structure for `Z` and for `Z'`, and `T` a finite set which contains the anchors and none of the points `z_q`. In `floorOr_freePoints` the two families have to differ by `∂̄` of vector fields which vanish on `T`. This can be arranged by another choice of the forms of
`𝒱'` in their classes, with vector fields concentrated at the points `z_q`; and `floorOrFree` depends only on the classes.

So nothing has to be known about the coordinates on the necks at a trivial cylinder, nor about vector fields on the cylinder: the parameters of its necks are replaced by the variations which move `z_q`.

* `DomainVar.exists_off`: a linear family of forms is changed by `∂̄` of vector fields which vanish on a finite set, such that the forms vanish near this set.
* `DomainVar.exists_class`: the family in the classes of `𝒱'` which differs from `𝒱` by `∂̄` of vector fields which vanish on `Z` and on `T`.
* **`exists_removePoints`**: the comparison of the orientations. No sign appears. The surface need not be connected, and any of the points may be kept (they are then points of `𝒦`).
* `conFree_surjective`, `exists_cutFree`: the constraints are onto and have a `ConstraintCut`.
* `PointCon.free`: points with constraints relative to the level of their floor, as an example of `FreeCon`.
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

/-! ## 1. The forms -/

namespace DomainVar

section Fields

variable {X : NodalSurface 0} {k : AlmostComplexStructure E2 X.S} {Z Z' : Set X.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']

/-- **A linear family of forms can be made to vanish near a finite set** by adding `∂̄` of vector fields which vanish on this set. -/
theorem exists_off {S : Set X.S} (hS : S.Finite) (F : V →ₗ[ℝ] Omega01 X.j) :
    ∃ (F' : V →ₗ[ℝ] Omega01 X.j) (η : V →ₗ[ℝ] vfSub X), (∀ v, F' v = F v + GWMemoir.General.dbarL X.j (η v)) ∧ (∀ v, ∀ x ∈ S, (η v).1 x = 0) ∧ ∀ v, ∀ x ∈ S, ∀ᶠ y in 𝓝 x, (F' v).val y = 0 := by
  let b := finBasis ℝ V
  have h1 : ∀ i, ∃ ξ : vfSub X, (∀ x ∈ S, ξ.1 x = 0) ∧ ∀ x ∈ S, ∀ᶠ y in 𝓝 x, (F (b i) + GWMemoir.General.dbarL X.j ξ).val y = 0 := fun i => by
    obtain ⟨B, h2, h3⟩ := exists_rep_off hS (F (b i))
    have h4 : General.H1.mk X.j S (B - F (b i)) = 0 := by rw [mk_sub, h2, sub_self]
    obtain ⟨ξ, h5, h6⟩ := mk_eq_zero_iff_dbarL.1 h4
    exact ⟨ξ, h5, by rw [h6, add_sub_cancel]; exact h3⟩
  choose ξ h2 h3 using h1
  let η : V →ₗ[ℝ] vfSub X := b.constr ℝ ξ
  have hη : ∀ i, η (b i) = ξ i := fun i => b.constr_basis ℝ ξ i
  refine ⟨F + GWMemoir.General.dbarL X.j ∘ₗ η, η, fun _ => rfl, fun v x hx => ?_, fun v x hx => ?_⟩
  · let ev : V →ₗ[ℝ] E2 := LinearMap.proj x ∘ₗ (vfSub X).subtype ∘ₗ η
    have e : ev = 0 := b.ext fun i => by change (η (b i)).1 x = 0; rw [hη]; exact h2 i x hx
    exact congrArg (fun T : V →ₗ[ℝ] E2 => T v) e
  · have h4 : ∀ᶠ y in 𝓝 x, ∀ i, (F (b i) + GWMemoir.General.dbarL X.j (ξ i)).val y = 0 := eventually_all.2 fun i => h3 i x hx
    filter_upwards [h4] with y hy
    have hadd : ∀ A B : Omega01 X.j, (A + B).val y = A.val y + B.val y := fun A B => ContinuousLinearMap.ext fun w => Omega01.add_apply A B y w
    let ev : V →ₗ[ℝ] E2 →L[ℝ] E2 :=
      { toFun := fun v => ((F + GWMemoir.General.dbarL X.j ∘ₗ η) v).val y
        map_add' := fun v w => by rw [map_add]; exact hadd _ _
        map_smul' := fun r v => by rw [map_smul]; exact congrFun (val_smul r _) y }
    have e : ev = 0 := b.ext fun i => by
      change (F (b i) + GWMemoir.General.dbarL X.j (η (b i))).val y = 0
      rw [hη]; exact hy i
    exact congrArg (fun T : V →ₗ[ℝ] E2 →L[ℝ] E2 => T v) e

/-- **A family in the classes of `𝒱'` which differs from `𝒱` by `∂̄` of fields which vanish on `Z` and on `T`**, where `T` is a finite set without the additional points. -/
theorem exists_class (𝒱 : DomainVar X.j Z V) (𝒱' : DomainVar X.j Z' V') {P : Type} [Fintype P] {pt : P → X.S} (hZ : Z.Finite) (hZ' : Z' = Z ∪ range pt) (hpt : Injective pt) (hoff : ∀ p, pt p ∉ Z) {T : Set X.S} (hT : T.Finite) (hpT : ∀ p, pt p ∉ T) :
    ∃ 𝒱'' : DomainVar X.j Z' V', (∀ v, General.H1.mk X.j Z' (𝒱''.A v) = General.H1.mk X.j Z' (𝒱'.A v)) ∧ (∀ v, proj 𝒱 𝒱'' v = proj 𝒱 𝒱' v) ∧
      ∀ v, ∃ Y : X.S → E2, SmoothVectorField Y ∧ (∀ x ∈ Z, Y x = 0) ∧ (∀ x ∈ T, Y x = 0) ∧ IsDbar X.j Y (𝒱''.A v - 𝒱.A (proj 𝒱 𝒱'' v)).val := by
  have hsub : Z ⊆ Z' := hZ' ▸ subset_union_left
  obtain ⟨Y, hY, -⟩ := exists_fields 𝒱 𝒱' hZ hZ' hpt hoff
  obtain ⟨L, hL⟩ := exists_field_values hpt (hZ.union hT)
  have hL0 : ∀ t, ∀ x ∈ Z ∪ T, (L t).1 x = 0 := fun t x hx => (hL t).2 x hx fun ⟨p, hp⟩ => by
    subst hp; exact hx.elim (hoff p) (hpT p)
  -- the values of the fields `Y_v` at the points
  let ev : V' →ₗ[ℝ] P → E2 := LinearMap.pi fun p => LinearMap.proj (pt p) ∘ₗ Y
  let F : V' →ₗ[ℝ] Omega01 X.j := 𝒱.A ∘ₗ proj 𝒱 𝒱' + GWMemoir.General.dbarL X.j ∘ₗ L ∘ₗ ev
  obtain ⟨F', η, h1, h2, h3⟩ := exists_off ((hZ.union hT).union (finite_range pt)) F
  have hF' : ∀ v, F' v = 𝒱.A (proj 𝒱 𝒱' v) + GWMemoir.General.dbarL X.j (L (ev v) + η v) := fun v => by
    rw [h1, map_add, ← add_assoc]; rfl
  have hc : ∀ v, General.H1.mk X.j Z' (F' v) = General.H1.mk X.j Z' (𝒱'.A v) := fun v => by
    let Yv : vfSub X := ⟨Y v, (hY v).1⟩
    have e1 : GWMemoir.General.dbarL X.j Yv = 𝒱'.A v - 𝒱.A (proj 𝒱 𝒱' v) := dbarL_eq (hY v).2.2
    have e2 : F' v - 𝒱'.A v = GWMemoir.General.dbarL X.j (L (ev v) + η v - Yv) := by rw [hF', map_sub, e1]; abel
    rw [← sub_eq_zero, ← mk_sub, e2]
    refine mk_dbarL_eq_zero fun x hx => ?_
    change (L (ev v)).1 x + (η v).1 x - Y v x = 0
    rw [hZ'] at hx
    rcases hx with hx | ⟨p, rfl⟩
    · rw [hL0 _ x (Or.inl hx), h2 v x (Or.inl (Or.inl hx)), (hY v).2.1 x hx, add_zero, sub_zero]
    · rw [(hL _).1 p, h2 v _ (Or.inr ⟨p, rfl⟩), add_zero]; exact sub_self _
  let 𝒱'' : DomainVar X.j Z' V' :=
    { A := F'
      off := fun v x hx => h3 v x (by
        rw [hZ'] at hx
        exact hx.elim (fun h => Or.inl (Or.inl h)) Or.inr)
      bij := (funext hc : (fun v => General.H1.mk X.j Z' (F' v)) = fun v => General.H1.mk X.j Z' (𝒱'.A v)) ▸ 𝒱'.bij }
  have hp : ∀ v, proj 𝒱 𝒱'' v = proj 𝒱 𝒱' v := fun v => 𝒱.cls.injective (by
    rw [cls_proj, cls_proj, ← sub_eq_zero, ← mk_sub]
    refine mk_mono hsub ?_
    rw [mk_sub]; exact sub_eq_zero.2 (hc v))
  refine ⟨𝒱'', hc, hp, fun v => ⟨(L (ev v) + η v).1, (L (ev v) + η v).2, fun x hx => ?_, fun x hx => ?_, ?_⟩⟩
  · change (L (ev v)).1 x + (η v).1 x = 0
    rw [hL0 _ x (Or.inl hx), h2 v x (Or.inl (Or.inl hx)), add_zero]
  · change (L (ev v)).1 x + (η v).1 x = 0
    rw [hL0 _ x (Or.inr hx), h2 v x (Or.inl (Or.inr hx)), add_zero]
  · have e : 𝒱''.A v - 𝒱.A (proj 𝒱 𝒱'' v) = GWMemoir.General.dbarL X.j (L (ev v) + η v) := by
      rw [hp]; exact (congrArg (· - 𝒱.A (proj 𝒱 𝒱' v)) (hF' v)).trans (add_sub_cancel_left _ _)
    rw [e]; exact isDbar_dbarL X.j _

end Fields

end DomainVar

/-- If `A'` and `A` have the same class and `∂̄ Y = A - C`, then `∂̄ (Y + ζ) = A' - C` for a field `ζ` which is `0` on `Z`. -/
theorem exists_isDbar_of_mk {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k : AlmostComplexStructure E2 M} {Z : Set M} {A A' C : Omega01 k} (h : General.H1.mk k Z A' = General.H1.mk k Z A) {Y : M → E2} (hY : SmoothVectorField Y) (hd : IsDbar k Y (A - C).val) :
    ∃ ζ ∈ Gamma0 Z, IsDbar k (fun x => Y x + ζ x) (A' - C).val := by
  have b0 : General.H1.mk k Z (A' - A) = 0 := (map_sub (General.imDbar k Z).mkQ A' A).trans (sub_eq_zero.2 h)
  obtain ⟨ζ, b1, b2⟩ := General.H1.mk_eq_zero.1 b0
  refine ⟨ζ, b1, ?_⟩
  have e : A' - C = (A - C) + (A' - A) := by abel
  rw [e]; exact hd.add hY b1.1 b2

/-! ## 2. The comparison -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (ho : HasOrbitEnds W J a u) (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  {Z Z' : Set X.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
  (𝒱 : DomainVar X.j Z V) (𝒱' : DomainVar X.j Z' V')
  {I : Type} [Fintype I] [DecidableEq I] {𝓁 : FloorLevels W I} {P P' : Type} [Fintype P] [Fintype P'] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)]
  {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)] [∀ p, CompleteSpace (N' p)] (𝒦 : PointCon 𝓁 ι P N) (𝒦' : FreeCon W ι P' N')
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]

/-- **The points `z_q` can be left out, for any two families of variations.** Let `Z' = Z ∪ {z_q}`, let there be no holomorphic vector fields which vanish on `Z`, and let `T` be a finite set which contains all anchors and none of the points `z_q`. There is an isomorphism `Θ (v, ξ) = (π v, ξ + C v)` between the kernels of the constraints,
`π` the map of the classes `H¹(S, j, Z') → H¹(S, j, Z)`, for which the operators differ by a compact operator. It takes the orientation with the points `z_q` to the one without them. It keeps the shift, the values at the points of `T` and all levels with anchors in `T`.
The value of `C v` at `z_q` is `T(a,u) (½ j Y (z_q))`, for the vector field `Y` with `Y = 0` on `Z` and `∂̄ Y = A'_v - A_{π v}`. So the variation `v'` of `Θ⁻¹ (v, ξ)` is the one with `π v' = v` for which `ξ - C v'` satisfies the constraints at the points `z_q`. -/
theorem exists_removePoints [Nonempty X.S] [Unique I] (hW : W.pts ⊆ Z) (hW' : W.pts ⊆ Z') (hZ : Z.Finite) (hZ' : Z' = Z ∪ range 𝒦'.pt) (hP : ∀ p, 𝒦.pt p ∈ Z) (hP' : ∀ p, 𝒦'.pt p ∉ Z) (hol : holFields X.j Z = ⊥)
    {T : Set X.S} (hT : T.Finite) (hPT : ∀ p, 𝒦'.pt p ∉ T) (hΥ : ∀ i, (𝓁.Υ i : Set X.S) ⊆ T) (hΥ' : ∀ p, (𝒦'.Υ p : Set X.S) ⊆ T)
    (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ a u) (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁) (c' : ConstraintCut (conFree (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦') X₂) :
    ∃ (C : V' →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) (Θ : X₂ ≃L[ℝ] X₁)
      (hΘ : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ _) (c'.op (varCol 𝒜 h ho D₀ hℓ m 𝒱' hW') (floorMapOp 𝒜 h ho D₀ hℓ m)) (c.op (varCol 𝒜 h ho D₀ hℓ m 𝒱 hW) (floorMapOp 𝒜 h ho D₀ hℓ m))),
      (∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 𝒱' (c'.incl x).1, (c'.incl x).2 + C (c'.incl x).1)) ∧
      (∀ w, Θ (cutShift c' (floorShiftMap 𝒜 h D₀ hℓ m 𝓁) w) = cutShift c (floorShiftMap 𝒜 h D₀ hℓ m 𝓁) w) ∧
      (∀ x, ∀ y ∈ T, y ∉ W.pts → fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y (c.incl (Θ x)).2 = fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y (c'.incl x).2) ∧
      (∀ 𝓁' : FloorLevels W I, (∀ i, (𝓁'.Υ i : Set X.S) ⊆ T) → ∀ x, 𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (c.incl (Θ x)).2 = 𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (c'.incl x).2) ∧
      (∀ v (Y : X.S → E2), SmoothVectorField Y → (∀ x ∈ Z, Y x = 0) → IsDbar X.j Y (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val → ∀ p, fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (𝒦'.pt p) (C v) = X.d (ambMap Φ a u) (𝒦'.pt p) ((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y (𝒦'.pt p))) ∧
        𝒦'.con 𝒜 h D₀ hℓ m (C v) p = 𝒦'.tan Φ a u p ((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y (𝒦'.pt p)))) ∧
      ∀ o : Or (floorMapOp 𝒜 h ho D₀ hℓ m), glue hΘ (floorOrFree 𝒜 h ho D₀ hℓ m 𝒱' 𝒦 𝒦' hW' ht ht' c' o) = floorOr 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW ht c o := by
  obtain ⟨𝒱'', hc, hp, hY⟩ := DomainVar.exists_class (X := X.conn) 𝒱 𝒱' hZ hZ' 𝒦'.inj hP' hT hPT
  obtain ⟨C, Θ, hΘ, h1, -, h2, -, h4, h3⟩ := floorOr_freePoints 𝒜 h ho D₀ hℓ m 𝒱 𝒱'' 𝒦 𝒦' hW hW' hZ hZ' hP hP' hol hY hΥ hΥ' ht ht' c c'
  have n1 := near_columns c' (varCol 𝒜 h ho D₀ hℓ m 𝒱' hW') (varCol 𝒜 h ho D₀ hℓ m 𝒱'' hW') (floorMapOp 𝒜 h ho D₀ hℓ m)
  have e2 : ∀ x, (c.incl (Θ x)).2 = (c'.incl x).2 + C (c'.incl x).1 := fun x => by rw [h2]
  refine ⟨C, Θ, near_congr (near_comp n1 hΘ) (fun _ => rfl) fun _ => rfl, fun x => (h2 x).trans (Prod.ext (hp _) rfl), fun w => ?_, fun x y hy hy' => ?_, fun 𝓁' hT' x => ?_, fun v Y a1 a2 a3 p => ?_, fun o => ?_⟩
  · refine cutShift_trans c _ c' (conV_shift 𝒜 h D₀ hℓ m 𝒦) (conFree_shift 𝒜 h D₀ hℓ m 𝒦 𝒦') Θ (fun x y hxy => ?_) w
    rw [h2, hxy, map_zero, map_zero, add_zero]
  · rw [e2, map_add, h1 _ y hy hy', add_zero]
  · rw [e2]; exact lev_add_of_vanish 𝒜 h D₀ hℓ m hT' (h1 _)
  · -- the field for the new family has the same values at the points `z_q`
    have a3' : ∀ v, DomainVar.proj 𝒱 𝒱'' v = DomainVar.proj 𝒱 𝒱' v → IsDbar X.j Y (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val → IsDbar X.j Y (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱'' v)).val := fun v e h => by rw [e]; exact h
    obtain ⟨ζ, b1, b3⟩ := exists_isDbar_of_mk (C := 𝒱.A (DomainVar.proj 𝒱 𝒱'' v)) (hc v) a1 (a3' v (hp v) a3)
    have b4 := h4 v _ (a1.add b1.1) (fun x hx => by change Y x + ζ x = 0; rw [a2 x hx, b1.2 x (hZ' ▸ Or.inl hx), add_zero]) b3 _ (𝒦'.off p)
    have b5 : fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (𝒦'.pt p) (C v) = X.d (ambMap Φ a u) (𝒦'.pt p) ((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y (𝒦'.pt p))) := by
      refine b4.trans ?_
      change X.d (ambMap Φ a u) (𝒦'.pt p) ((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y (𝒦'.pt p) + ζ (𝒦'.pt p))) = _
      rw [b1.2 _ (hZ' ▸ Or.inr ⟨p, rfl⟩), add_zero]
    refine ⟨b5, ?_⟩
    rw [FreeCon.con_apply, 𝒦'.lvl_const 𝒜 h D₀ hℓ m (r := 0) fun x hx => by rw [h1 v x (hΥ' p hx) (𝒦'.offΥ p x hx)]; rfl, b5]
    exact congrArg (𝒦'.L p) (sub_zero _)
  · rw [← h3, ← floorOrFree_class 𝒜 h ho D₀ hℓ m 𝒦 𝒦' (𝒱' := 𝒱') (𝒱'' := 𝒱'') hc hW' ht ht' c' o, ← glue_comp n1 hΘ]
    exact Orientation.glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

/-! ## 3. The constraints are onto -/

/-- **The constraints at the points `z_q` and at the old points are onto** together. -/
theorem conFree_surjective (hZ : Z.Finite) (hP : ∀ p, 𝒦.pt p ∈ Z) (hP' : ∀ p, 𝒦'.pt p ∉ Z) {T : Set X.S} (hT : T.Finite) (hPT : ∀ p, 𝒦'.pt p ∉ T) (hΥ : ∀ i, (𝓁.Υ i : Set X.S) ⊆ T) (hΥ' : ∀ p, (𝒦'.Υ p : Set X.S) ⊆ T)
    (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ a u) : Surjective (conFree (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦') := fun n => by
  classical
  obtain ⟨⟨v₀, q₀⟩, hq₀⟩ := 𝒦.conV_surjective (V := V') 𝒜 h D₀ hℓ m ht n.2
  have hq₀' : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ q₀ = n.2 := hq₀
  choose t ht₂ using fun p => (ht' p).2 (n.1 p - 𝒦'.con 𝒜 h D₀ hℓ m q₀ p)
  let w : P' → ℝ × (ι → ℝ) := fun p => X.d (ambMap Φ a u) (𝒦'.pt p) (t p)
  have hw : ∀ p, (mapBundle 𝒜 h).P (𝒦'.pt p) (w p) = w p := fun p => by
    have h1 := h.smooth _ (𝒦'.off p)
    exact aP_d_ambMap 𝒜 (h1.1.mdifferentiableAt (by simp)) (h1.2.mdifferentiableAt (by simp)) (t p)
  let S : P' → Set X.S := fun p => (𝒦'.pt '' {p' | p' ≠ p}) ∪ (Z ∪ T)
  have hS : ∀ p, (S p)ᶜ ∈ 𝓝 (𝒦'.pt p) := fun p => by
    refine (((toFinite _).image _).union (hZ.union hT)).isClosed.isOpen_compl.mem_nhds ?_
    rintro (⟨p', h1, h2⟩ | h1 | h1)
    · exact h1 (𝒦'.inj h2)
    · exact hP' p h1
    · exact hPT p h1
  choose q hq hq' using fun p => exists_bump (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ m (𝒦'.off p) (hS p) (hw p)
  have e1 : ∀ p, fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (𝒦'.pt p) (∑ p', q p') = w p := fun p => by
    rw [map_sum, Finset.sum_eq_single p (fun p' _ h' => hq' p' _ fun h2 => h2 (Or.inl ⟨p, h'.symm, rfl⟩)) fun h' => absurd (Finset.mem_univ _) h', hq]
  have e2 : ∀ x ∈ Z ∪ T, fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ x (∑ p', q p') = 0 := fun x hx => by
    rw [map_sum]; exact Finset.sum_eq_zero fun p' _ => hq' p' x fun h2 => h2 (Or.inr hx)
  have e3 : ∀ i, 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (∑ p', q p') i = 0 := fun i => by
    rw [𝓁.lev_apply]
    exact 𝓁.lvl_const fun x hx => by rw [e2 x (Or.inr (hΥ i hx))]; rfl
  have e4 : ∀ p, 𝒦'.con 𝒜 h D₀ hℓ m (∑ p', q p') p = n.1 p - 𝒦'.con 𝒜 h D₀ hℓ m q₀ p := fun p => by
    rw [FreeCon.con_apply, e1, 𝒦'.lvl_const 𝒜 h D₀ hℓ m (r := 0) fun x hx => by rw [e2 x (Or.inr (hΥ' p hx))]; rfl]
    exact (congrArg (𝒦'.L p) (sub_zero _)).trans (ht₂ p)
  have e5 : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (∑ p', q p') = 0 := funext fun p => by
    rw [𝒦.con_apply, e2 _ (Or.inl (hP p)), e3]
    exact (congrArg (𝒦.L p) (sub_self _)).trans (map_zero _)
  refine ⟨(0, q₀ + ∑ p', q p'), Prod.ext (funext fun p => ?_) ?_⟩
  · change 𝒦'.con 𝒜 h D₀ hℓ m (q₀ + ∑ p', q p') p = n.1 p
    rw [map_add, Pi.add_apply, e4, add_sub_cancel]
  · change 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (q₀ + ∑ p', q p') = n.2
    rw [map_add, e5, add_zero, hq₀']

/-- **A `ConstraintCut` for all points exists**, with the kernel of the constraints as space of variables. -/
theorem exists_cutFree (hZ : Z.Finite) (hP : ∀ p, 𝒦.pt p ∈ Z) (hP' : ∀ p, 𝒦'.pt p ∉ Z) {T : Set X.S} (hT : T.Finite) (hPT : ∀ p, 𝒦'.pt p ∉ T) (hΥ : ∀ i, (𝓁.Υ i : Set X.S) ⊆ T) (hΥ' : ∀ p, (𝒦'.Υ p : Set X.S) ⊆ T)
    (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ a u) : ∃ c' : ConstraintCut (conFree (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦') (LinearMap.ker (conFree (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦' : (V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) →ₗ[ℝ] ((∀ p, N' p) × (∀ p, N p)))),
      ∀ x, c'.incl x = (x : V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) :=
  ConstraintCut.exists_ofKer (conFree_surjective 𝒜 h D₀ hℓ m 𝒦 𝒦' hZ hP hP' hT hPT hΥ hΥ' ht ht')

omit [Fintype P] [Fintype I] [DecidableEq I] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] in
/-- Points with constraints relative to the level of their floor, as points with anchors of their own. -/
def PointCon.free : FreeCon W ι P N where
  pt := 𝒦.pt
  inj := 𝒦.inj
  off := 𝒦.off
  Υ p := 𝓁.Υ (𝓁.fl (𝒦.pt p))
  nonempty _ := 𝓁.nonempty _
  offΥ _ := 𝓁.off _
  L := 𝒦.L

end SFT
