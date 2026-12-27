import SFT.Orientation.FloorPoints

/-!
# Additional points with constraints which are not invariant under the shift

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4 and Lecture 11.1; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

At a building with two floors a trivial cylinder has a point `z` with a constraint of codimension two in `ℝ × Q`, relative to the level of its floor. If the floors are glued, the cylinder becomes a part of a component which is not a trivial cylinder, and the constraint at `z` is not invariant
under the shift: `PointCon.inv` does not hold. This file shows that such points can be left out as well, without a sign.

* `FreeCon`: points `z_q` with the constraints `e_q (ξ) = L_q (ξ (z_q) - λ_q (ξ) (1, 0))`, `L_q` any linear map, `λ_q` the average of the `ℝ`-component over a set of anchors which belongs to `q`.
* `holFields_unique`: vector fields which vanish on `Z` are determined by `∂̄`, if there are no holomorphic ones.
* **`floorOr_freePoints`**: let `Z' = Z ∪ {z_q}`, and suppose that the variations `A'_v - A_{π v}` are `∂̄` of vector fields which vanish on `Z` and at all anchors. Then `(v, ξ) ↦ (π v, ξ + C v)`, `C v = T(a,u) (½ j Y_v)`, takes the orientation of the operator on
  `{e = 0}` for the points `Z'` to the one for `Z`. It keeps the values of the sections at all points at which the fields vanish, hence the levels.
* `DomainVar.ofFields`, `fieldsVanish_ofFields`: if a part `K` of the parameters consists of `∂̄` of vector fields which move the points `z_q`, the other parameters are a family of variations for `Z`, and the hypothesis holds.
* `freeCon_shift`, `conFree_shift`: the shift of the whole surface satisfies the constraints.
* **`exists_freePoints`**: the same if only the classes in `H¹(S, j, Z')` of these variations are those of `∂̄` of the fields. This is the form for the parameters of the necks at the trivial cylinders: their class is that of `∂̄` of the translation of the cylinder, cut off in the neck.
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

/-! ## 1. The points -/

/-- **Points `z_q` with constraints relative to anchors of their own.** The maps `L_q` need not vanish on the shift. -/
structure FreeCon {X : NodedSurface} (W : EndSystem X) (ι : Type) [Fintype ι] (P : Type) (N : P → Type) [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] where
  pt : P → X.S
  inj : Injective pt
  off : ∀ p, pt p ∉ W.pts
  /-- the anchors which belong to the point -/
  Υ : P → Finset X.S
  nonempty : ∀ p, (Υ p).Nonempty
  offΥ : ∀ p, ∀ x ∈ Υ p, x ∉ W.pts
  L : ∀ p, (ℝ × (ι → ℝ)) →L[ℝ] N p

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (ho : HasOrbitEnds W J a u) (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)

namespace FreeCon

variable {P' : Type} [Fintype P'] {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] (𝓕 : FreeCon W ι P' N')

variable (Φ a u) in
/-- `T_{z_q}S → N_q`. -/
def tan (p : P') : E2 →L[ℝ] N' p := 𝓕.L p ∘L (X.d (ambMap Φ a u) (𝓕.pt p) : E2 →L[ℝ] ℝ × (ι → ℝ))

variable (Φ a u) in
/-- **The map is transversal to the constraints.** -/
def IsTransversal : Prop := ∀ p, Bijective (𝓕.tan Φ a u p)

/-- The level `λ_q`. -/
def lvl (p : P') : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ →L[ℝ] ℝ := ((𝓕.Υ p).card : ℝ)⁻¹ • ∑ x ∈ 𝓕.Υ p, .fst ℝ ℝ (ι → ℝ) ∘L fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ x

theorem lvl_apply (p : P') (q : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) : 𝓕.lvl 𝒜 h D₀ hℓ m p q = ((𝓕.Υ p).card : ℝ)⁻¹ * ∑ x ∈ 𝓕.Υ p, (fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ x q).1 := by
  change (((𝓕.Υ p).card : ℝ)⁻¹ • ∑ x ∈ 𝓕.Υ p, .fst ℝ ℝ (ι → ℝ) ∘L fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ x) q = _
  rw [_root_.smul_apply, ContinuousLinearMap.sum_apply]; rfl

theorem lvl_const {p : P'} {q : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {r : ℝ} (hq : ∀ x ∈ 𝓕.Υ p, (fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ x q).1 = r) : 𝓕.lvl 𝒜 h D₀ hℓ m p q = r := by
  have h0 : ((𝓕.Υ p).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (𝓕.nonempty p))
  rw [lvl_apply, Finset.sum_congr rfl hq, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ h0]

/-- **The constraints** `ξ ↦ (L_q (ξ (z_q) - λ_q (ξ) (1, 0)))_q`. -/
def con : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ →L[ℝ] (∀ p, N' p) :=
  ContinuousLinearMap.pi fun p => 𝓕.L p ∘L (fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (𝓕.pt p) - .inl ℝ ℝ (ι → ℝ) ∘L 𝓕.lvl 𝒜 h D₀ hℓ m p)

theorem con_apply (q : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) (p : P') :
    𝓕.con 𝒜 h D₀ hℓ m q p = 𝓕.L p (fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (𝓕.pt p) q - (𝓕.lvl 𝒜 h D₀ hℓ m p q, 0)) := rfl

variable [∀ p, FiniteDimensional ℝ (N' p)] [∀ p, CompleteSpace (N' p)]

/-- **`∏ T_{z_q}S ≅ ∏ N_q`.** -/
def tanE (ht : 𝓕.IsTransversal Φ a u) : (P' → E2) ≃L[ℝ] (∀ p, N' p) := ContinuousLinearEquiv.piCongrRight fun p => (LinearEquiv.ofBijective (𝓕.tan Φ a u p : E2 →ₗ[ℝ] N' p) (ht p)).toContinuousLinearEquiv

/-- **The orientation of `∏ N_q`**, the image of the complex orientation of `∏ T_{z_q}S`. -/
def conOr (ht : 𝓕.IsTransversal Φ a u) : Or (zK (∀ p, N' p)) := conjOr (𝓕.tanE ht) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (vcx (tanRot_sq 𝓕.pt))

end FreeCon

/-! ## 2. The fields -/

/-- **Vector fields which vanish on `Z` are determined by `∂̄`**, if there are no holomorphic ones. -/
theorem holFields_unique {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k : AlmostComplexStructure E2 M} {Z : Set M} (hol : holFields k Z = ⊥) {Y Y' : M → E2} {A : Omega01 k} (h1 : SmoothVectorField Y) (h2 : ∀ x ∈ Z, Y x = 0)
    (h3 : IsDbar k Y A.val) (h1' : SmoothVectorField Y') (h2' : ∀ x ∈ Z, Y' x = 0) (h3' : IsDbar k Y' A.val) : Y = Y' := by
  have b := IsDbar.smul h1' h3' ((-1 : ℝ) : ℂ)
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero] at b
  have c := IsDbar.add h1 (h1'.smul (-1)) h3 b
  have e : (fun x => Y x + (-1 : ℝ) • Y' x) ∈ holFields k Z := by
    refine ⟨⟨h1.add (h1'.smul (-1)), fun x hx => by change Y x + (-1 : ℝ) • Y' x = 0; rw [h2 x hx, h2' x hx, smul_zero, add_zero]⟩, ?_⟩
    refine (congrArg (IsDbar k fun x => Y x + (-1 : ℝ) • Y' x) (funext fun x => ContinuousLinearMap.ext fun w => ?_)).mp c
    change A.val x w + (-1 : ℝ) • A.val x w = 0
    rw [neg_one_smul, add_neg_cancel]
  rw [hol] at e
  refine funext fun x => ?_
  have h := congrFun ((Submodule.mem_bot ℝ).1 e) x
  change Y x + (-1 : ℝ) • Y' x = 0 at h
  rwa [neg_one_smul, add_neg_eq_zero] at h

/-! ## 3. The comparison -/

variable {Z Z' : Set X.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
  (𝒱 : DomainVar X.j Z V) (𝒱' : DomainVar X.j Z' V')
  {I : Type} [Fintype I] [DecidableEq I] {𝓁 : FloorLevels W I} {P P' : Type} [Fintype P] [Fintype P'] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)]
  {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)] [∀ p, CompleteSpace (N' p)] (𝒦 : PointCon 𝓁 ι P N) (𝒦' : FreeCon W ι P' N')
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]

/-- The constraints at the points `z_q` and at the old points. -/
def conFree : (V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) →L[ℝ] ((∀ p, N' p) × (∀ p, N p)) := (𝒦'.con 𝒜 h D₀ hℓ m ∘L .snd ℝ V' _).prod (𝒦.conV 𝒜 h D₀ hℓ m V')

/-- The orientation with the points `z_q`. -/
def floorOrFree (hW : W.pts ⊆ Z') (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ a u) (c : ConstraintCut (conFree (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦') X₂) (o : Or (floorMapOp 𝒜 h ho D₀ hℓ m)) :
    Or (c.op (varCol 𝒜 h ho D₀ hℓ m 𝒱' hW) (floorMapOp 𝒜 h ho D₀ hℓ m)) :=
  constrOr c _ (vcx 𝒱'.rot_rot) (sumK (𝒦'.conOr ht') (𝒦.conOr ht)) o

/-- **The difference of the two families of variations is `∂̄` of fields which vanish on `Z` and on `T`.** -/
def FieldsVanish (T : Set X.S) : Prop := ∀ v, ∃ Y : X.S → E2, SmoothVectorField Y ∧ (∀ x ∈ Z, Y x = 0) ∧ (∀ x ∈ T, Y x = 0) ∧ IsDbar X.j Y (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val

/-- **The points `z_q` can be left out.** Let `Z' = Z ∪ {z_q}`, let there be no holomorphic vector fields which vanish on `Z`, and let the variations differ by `∂̄` of vector fields which vanish on `Z` and on a set `T` which contains all anchors. The isomorphism
`(v, ξ) ↦ (π v, ξ + C v)` between the kernels of the constraints takes the orientation for `Z'` to the one for `Z`, for every orientation `o` of `D`. The sections `C v` vanish on `T`; `C v` stands for `T(a,u) (½ j Y)`, where `Y` is the vector field with `Y = 0` on `Z` and `∂̄ Y = A'_v - A_{π v}`. If the map is holomorphic, the operators are intertwined exactly; in general the difference has finite rank. -/
theorem floorOr_freePoints [Nonempty X.S] (hW : W.pts ⊆ Z) (hW' : W.pts ⊆ Z') (hZ : Z.Finite) (hZ' : Z' = Z ∪ range 𝒦'.pt) (hP : ∀ p, 𝒦.pt p ∈ Z) (hP' : ∀ p, 𝒦'.pt p ∉ Z) (hol : holFields X.j Z = ⊥)
    {T : Set X.S} (hT : FieldsVanish 𝒱 𝒱' T) (hΥ : ∀ i, (𝓁.Υ i : Set X.S) ⊆ T) (hΥ' : ∀ p, (𝒦'.Υ p : Set X.S) ⊆ T)
    (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ a u) (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁) (c' : ConstraintCut (conFree (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦') X₂) :
    ∃ (C : V' →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) (Θ : X₂ ≃L[ℝ] X₁)
      (hΘ : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ _) (c'.op (varCol 𝒜 h ho D₀ hℓ m 𝒱' hW') (floorMapOp 𝒜 h ho D₀ hℓ m)) (c.op (varCol 𝒜 h ho D₀ hℓ m 𝒱 hW) (floorMapOp 𝒜 h ho D₀ hℓ m))),
      (∀ v, ∀ y ∈ T, y ∉ W.pts → fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y (C v) = 0) ∧
      (IsHolAmb W 𝒜 a u → ∀ x, (c.op (varCol 𝒜 h ho D₀ hℓ m 𝒱 hW) (floorMapOp 𝒜 h ho D₀ hℓ m)).1 (Θ x) = ContinuousLinearEquiv.refl ℝ _ ((c'.op (varCol 𝒜 h ho D₀ hℓ m 𝒱' hW') (floorMapOp 𝒜 h ho D₀ hℓ m)).1 x)) ∧
      (∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 𝒱' (c'.incl x).1, (c'.incl x).2 + C (c'.incl x).1)) ∧
      (∀ x, IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱 𝒱' Z (c'.incl x) (c.incl (Θ x))) ∧
      (∀ v (Y : X.S → E2), SmoothVectorField Y → (∀ x ∈ Z, Y x = 0) → IsDbar X.j Y (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val → Reps m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (C v) (tanField Φ a u fun y => (1 / 2 : ℝ) • X.j.J y (Y y))) ∧
      ∀ o : Or (floorMapOp 𝒜 h ho D₀ hℓ m), glue hΘ (floorOrFree 𝒜 h ho D₀ hℓ m 𝒱' 𝒦 𝒦' hW' ht ht' c' o) = floorOr 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW ht c o := by
  have hsub : Z ⊆ Z' := hZ' ▸ subset_union_left
  let π := DomainVar.proj 𝒱 𝒱'
  obtain ⟨Y, hY, hY'⟩ := DomainVar.exists_fields (X := X.conn) (k := X.j) 𝒱 𝒱' (pt := 𝒦'.pt) hZ hZ' 𝒦'.inj hP'
  obtain ⟨hbij, hrot⟩ := hY' hol
  have hYT : ∀ v, ∀ y ∈ T, Y v y = 0 := fun v y hy => by
    obtain ⟨Y₁, a1, a2, a3, a4⟩ := hT v
    rw [holFields_unique hol (hY v).1 (hY v).2.1 (hY v).2.2 a1 a2 a4]; exact a3 y hy
  -- the sections `C v`
  let 𝒦₀ : PointCon 𝓁 ι PEmpty.{1} fun _ => ℝ := ⟨fun p => p.elim, fun p => p.elim, fun p => p.elim, fun p => p.elim, fun p => p.elim, fun p => p.elim⟩
  obtain ⟨C, hC1, hC2, -, hC4⟩ := exists_moveCol 𝒜 h ho D₀ hℓ m 𝒱 𝒱' 𝒦 𝒦₀ hW hW' hsub Y hY hP
  have hCr : ∀ v, Reps m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (C v) (tanField Φ a u fun y => (1 / 2 : ℝ) • X.j.J y (Y v y)) := fun v => by
    obtain ⟨Y₂, b1, b2, b3, b4⟩ := hC4 v 0
    have d1 : SmoothVectorField fun y => (1 / 2 : ℝ) • X.j.J y (Y v y) := ((smoothField_J X.j).apply (hY v).1).smul _
    have d3 : IsDbar X.j (fun y => (1 / 2 : ℝ) • X.j.J y (Y v y)) ((Complex.I / 2) • (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v))).val := by
      have h1 := (hY v).2.2.smul (hY v).1 (Complex.I / 2)
      have e1 : (Complex.I / 2).re = 0 := by simp
      have e2 : (Complex.I / 2).im = 1 / 2 := by simp
      simp only [e1, e2, zero_smul, zero_add] at h1
      refine (congrArg (fun B => IsDbar X.j (fun y => (1 / 2 : ℝ) • X.j.J y (Y v y)) B) (funext fun y => ContinuousLinearMap.ext fun w => ?_)).mp h1
      rw [Omega01.smul_apply, e1, e2, zero_smul, zero_add]; rfl
    have d2 : ∀ x ∈ Z, (1 / 2 : ℝ) • X.j.J x (Y v x) = 0 := fun x hx => by rw [(hY v).2.1 x hx, map_zero, smul_zero]
    have e : Y₂ = fun y => (1 / 2 : ℝ) • X.j.J y (Y v y) := holFields_unique hol b1 b2 b3 d1 d2 d3
    subst e
    have l0 : 𝓁.lvl (tanField Φ a u fun y => (1 / 2 : ℝ) • X.j.J y (Y v y)) = 0 := funext fun i => 𝓁.lvl_const fun x hx => by
      change (X.d (ambMap Φ a u) x ((1 / 2 : ℝ) • X.j.J x (Y v x))).1 = 0
      rw [hYT v x (hΥ i hx), map_zero, smul_zero, map_zero]; rfl
    intro y hy
    have b5 := b4 y hy
    rw [l0, map_zero, add_zero] at b5
    have b6 : ((DomainVar.proj 𝒱 𝒱' v, (0 : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) + C v).2 - (v, (0 : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ)).2) = C v := by
      change 0 + C v - 0 = C v; rw [zero_add, sub_zero]
    rwa [b6] at b5
  have hC0 : ∀ v, ∀ y ∈ T, y ∉ W.pts → fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y (C v) = 0 := fun v y hy hy' => by
    rw [hCr v y hy']
    change X.d (ambMap Φ a u) y ((1 / 2 : ℝ) • X.j.J y (Y v y)) = 0
    rw [hYT v y hy, map_zero, smul_zero, map_zero]
  have hC3 : ∀ v p, 𝒦'.con 𝒜 h D₀ hℓ m (C v) p = 𝒦'.L p (X.d (ambMap Φ a u) (𝒦'.pt p) ((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y v (𝒦'.pt p)))) := fun v p => by
    rw [FreeCon.con_apply, 𝒦'.lvl_const 𝒜 h D₀ hℓ m (r := 0) fun x hx => by rw [hC0 v x (hΥ' p hx) (𝒦'.offΥ p x hx)]; rfl, hCr v _ (𝒦'.off p)]
    exact congrArg (𝒦'.L p) (sub_zero _)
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
  let f : ((K × V) × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) →L[ℝ] (∀ p, N' p) := 𝒦'.con 𝒜 h D₀ hℓ m ∘L .snd ℝ (K × V) _
  let e'' : ((K × V) × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) →L[ℝ] ((∀ p, N' p) × (∀ p, N p)) := f.prod (𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ ∘L .snd ℝ (K × V) _)
  let B'' : (K × V) →L[ℝ] (mapBundle 𝒜 h).sp ℓ hℓ m := B₁ ∘L (δ.symm : (K × V) →L[ℝ] V')
  have hα : ∀ k, α k = f ((k, 0), -C' (k, 0)) := fun k => funext fun p => by
    change 𝒦'.L p (X.d (ambMap Φ a u) (𝒦'.pt p) (-((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y k (𝒦'.pt p))))) = 𝒦'.con 𝒜 h D₀ hℓ m (-C (δ.symm (k, 0))) p
    rw [δk, map_neg (𝒦'.con 𝒜 h D₀ hℓ m), Pi.neg_apply, hC3, map_neg, map_neg]
  have he'' : ∀ w, e'' w = (f w, 𝒦.conV 𝒜 h D₀ hℓ m V (moveL C' w)) := fun w => Prod.ext rfl (by
    change 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w.2 = 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (w.2 + C (δ.symm w.1))
    rw [map_add, hC2, add_zero])
  have hB'' : ∀ q, B'' q = varCol 𝒜 h ho D₀ hℓ m 𝒱 hW q.2 + (floorMapOp 𝒜 h ho D₀ hℓ m).1 (C' q) := fun q => by
    change B₁ (δ.symm q) = varCol 𝒜 h ho D₀ hℓ m 𝒱 hW q.2 + (floorMapOp 𝒜 h ho D₀ hℓ m).1 (C (δ.symm q))
    rw [hB₁, show DomainVar.proj 𝒱 𝒱' (δ.symm q) = q.2 from δs q]
  have he₂ : ∀ w : V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ, e'' (δ w.1, w.2) = ContinuousLinearEquiv.refl ℝ ((∀ p, N' p) × (∀ p, N p)) (conFree (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦' w) := fun _ => rfl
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
  refine ⟨C, Θ₁.trans Θ₂, near_of_columns o3, hC0, fun hhol x => (o3 x).trans ?_, hincl, fun x => by rw [hincl]; exact hC4 _ _, fun v Y₁ a1 a2 a3 => holFields_unique hol (hY v).1 (hY v).2.1 (hY v).2.2 a1 a2 a3 ▸ hCr v, fun o => ?_⟩
  · have e : varCol 𝒜 h ho D₀ hℓ m 𝒱' hW' = B₁ := ContinuousLinearMap.ext fun v => (hC1 hhol v).trans (hB₁ v).symm
    rw [e]
  -- the orientations of the finite-dimensional spaces
  have k1 : conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) (vcx 𝒱'.rot_rot) = sumK (vcx hJK2) (vcx 𝒱.rot_rot) := by
    rw [sumK_vcx]; exact conjOr_vcx _ _ δ δJ _
  have k2 : conjOr α (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv α) (vcx hJK2) = 𝒦'.conOr ht' := by
    rw [FreeCon.conOr, ← conjOr_vcx hJK2 (tanRot_sq 𝒦'.pt) ev₁ ev₁J (zK_equiv ev₁)]
    exact (conjOr_conjOr_congr (zK_equiv ev₁) (zK_equiv (𝒦'.tanE ht')) (zK_equiv α) (fun _ => rfl) (fun _ => rfl) _).symm
  have r1 := constrOr_conj (D := floorMapOp 𝒜 h ho D₀ hℓ m) c' c₂ he₂ hB₂ (zK_equiv δ) (zK_equiv (ContinuousLinearEquiv.refl ℝ _)) (vcx 𝒱'.rot_rot) (sumK (𝒦'.conOr ht') (𝒦.conOr ht)) o
  have r2 := constrOr_points (D := floorMapOp 𝒜 h ho D₀ hℓ m) c c₂ hα he'' hB'' (zK_equiv α) (vcx hJK2) (vcx 𝒱.rot_rot) (𝒦.conOr ht) o
  rw [k1, conjOr_refl] at r1
  rw [k2, ← r1, conjOr_conjOr_congr o1 o2 o3 (fun _ => rfl) (fun _ => rfl)] at r2
  exact (glue_of_columns o3 _ _ o).trans r2

/-! ## 4. The family of variations without the parameters which move the points -/

/-- **The variations without the parameters which move the points.** Let `V' = K ⊕ V`, and let `A'_k`, `k ∈ K`, be `∂̄` of vector fields `Y_k`, which vanish on `Z`, such that `k ↦ (Y_k (z_q))_q` is an isomorphism. Then the `A'_v`, `v ∈ V`, are a family of variations for `Z`. -/
def DomainVar.ofFields {pt : P' → X.S} (hZ' : Z' = Z ∪ range pt) {K : Type} [AddCommGroup K] [Module ℝ K] (δ : (K × V) ≃ₗ[ℝ] V') (Y : K → X.S → E2) (hY : ∀ k, SmoothVectorField (Y k) ∧ (∀ x ∈ Z, Y k x = 0) ∧ IsDbar X.j (Y k) (𝒱'.A (δ (k, 0))).val)
    (hs : ∀ t : P' → E2, ∃ k, ∀ p, Y k (pt p) = t p) : DomainVar X.j Z V where
  A := 𝒱'.A ∘ₗ (δ : (K × V) →ₗ[ℝ] V') ∘ₗ LinearMap.inr ℝ K V
  off v x hx := 𝒱'.off _ x (hZ' ▸ Or.inl hx)
  bij := by
    have hsub : Z ⊆ Z' := hZ' ▸ subset_union_left
    have hK : ∀ k, General.H1.mk X.j Z (𝒱'.A (δ (k, 0))) = 0 := fun k => General.H1.mk_eq_zero.2 ⟨Y k, ⟨(hY k).1, (hY k).2.1⟩, (hY k).2.2⟩
    have hdec : ∀ w : K × V, 𝒱'.A (δ w) = 𝒱'.A (δ (w.1, 0)) + 𝒱'.A (δ (0, w.2)) := fun w => by
      rw [← map_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have hadd : ∀ A B : Omega01 X.j, General.H1.mk X.j Z (A + B) = General.H1.mk X.j Z A + General.H1.mk X.j Z B := fun A B => map_add (imDbar X.j Z).mkQ A B
    constructor
    · intro v v' e
      have e0 : General.H1.mk X.j Z (𝒱'.A (δ (0, v - v'))) = 0 := by
        have e1 : 𝒱'.A (δ (0, v - v')) = 𝒱'.A (δ (0, v)) - 𝒱'.A (δ (0, v')) := by rw [← map_sub, ← map_sub, Prod.mk_sub_mk, sub_zero]
        rw [e1, DomainVar.mk_sub]; exact sub_eq_zero.2 e
      obtain ⟨ξ, h1, h2⟩ := General.H1.mk_eq_zero.1 e0
      obtain ⟨k, hk⟩ := hs fun p => ξ (pt p)
      have b := IsDbar.smul (hY k).1 (hY k).2.2 ((-1 : ℝ) : ℂ)
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero] at b
      have c := IsDbar.add h1.1 ((hY k).1.smul (-1)) h2 b
      have e2 : General.H1.mk X.j Z' (𝒱'.A (δ (-k, v - v'))) = 0 := by
        refine General.H1.mk_eq_zero.2 ⟨fun x => ξ x + (-1 : ℝ) • Y k x, ⟨h1.1.add ((hY k).1.smul (-1)), fun x hx => ?_⟩, ?_⟩
        · change ξ x + (-1 : ℝ) • Y k x = 0
          rw [hZ'] at hx
          rcases hx with hx | ⟨p, rfl⟩
          · rw [h1.2 x hx, (hY k).2.1 x hx, smul_zero, add_zero]
          · rw [hk p, neg_one_smul, add_neg_cancel]
        · refine (congrArg (IsDbar X.j fun x => ξ x + (-1 : ℝ) • Y k x) ?_).mp c
          have e3 : δ (-k, (0 : V)) = (-1 : ℝ) • δ (k, 0) := by rw [← map_smul, Prod.smul_mk, neg_one_smul, smul_zero]
          rw [hdec (-k, v - v'), e3, map_smul, add_comm]
          exact congrArg (fun F => fun x => (𝒱'.A (δ (0, v - v'))).val x + F x) (DomainVar.val_smul (-1) _).symm
      have e4 : δ (-k, v - v') = 0 := 𝒱'.cls.injective (e2.trans (map_zero 𝒱'.cls).symm)
      have e5 := congrArg Prod.snd (δ.map_eq_zero_iff.1 e4)
      exact sub_eq_zero.1 e5
    · intro t
      obtain ⟨A, rfl⟩ := (imDbar X.j Z).mkQ_surjective t
      obtain ⟨v', hv'⟩ := 𝒱'.bij.2 (General.H1.mk X.j Z' A)
      have e1 : General.H1.mk X.j Z (𝒱'.A v') = General.H1.mk X.j Z A := by
        rw [← sub_eq_zero, ← DomainVar.mk_sub]
        refine DomainVar.mk_mono hsub ?_
        rw [DomainVar.mk_sub]; exact sub_eq_zero.2 hv'
      refine ⟨(δ.symm v').2, Eq.trans ?_ e1⟩
      have e2 := hdec (δ.symm v')
      rw [δ.apply_symm_apply] at e2
      rw [e2, hadd, hK, zero_add]; rfl

/-- **For this family the hypothesis of `floorOr_freePoints` holds**, if the fields `Y_k` vanish on `T`. -/
theorem fieldsVanish_ofFields {pt : P' → X.S} (hZ' : Z' = Z ∪ range pt) {K : Type} [AddCommGroup K] [Module ℝ K] (δ : (K × V) ≃ₗ[ℝ] V') (Y : K → X.S → E2) (hY : ∀ k, SmoothVectorField (Y k) ∧ (∀ x ∈ Z, Y k x = 0) ∧ IsDbar X.j (Y k) (𝒱'.A (δ (k, 0))).val)
    (hs : ∀ t : P' → E2, ∃ k, ∀ p, Y k (pt p) = t p) {T : Set X.S} (hT : ∀ k, ∀ x ∈ T, Y k x = 0) : FieldsVanish (𝒱'.ofFields hZ' δ Y hY hs) 𝒱' T := fun v' => by
  let 𝒱 := 𝒱'.ofFields hZ' δ Y hY hs
  have hA : ∀ v, 𝒱.A v = 𝒱'.A (δ (0, v)) := fun _ => rfl
  have e1 : 𝒱'.A v' = 𝒱'.A (δ ((δ.symm v').1, 0)) + 𝒱.A (δ.symm v').2 := by
    rw [hA, ← map_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact congrArg 𝒱'.A (δ.apply_symm_apply v').symm
  have e2 : DomainVar.proj 𝒱 𝒱' v' = (δ.symm v').2 := 𝒱.cls.injective (by
    rw [DomainVar.cls_proj, DomainVar.cls_apply, ← sub_eq_zero, ← DomainVar.mk_sub, e1, add_sub_cancel_right]
    exact General.H1.mk_eq_zero.2 ⟨Y _, ⟨(hY _).1, (hY _).2.1⟩, (hY _).2.2⟩)
  refine ⟨Y (δ.symm v').1, (hY _).1, (hY _).2.1, hT _, ?_⟩
  rw [e2, e1, add_sub_cancel_right]
  exact (hY _).2.2

/-! ## 5. The levels and the shift -/

section Level

/-- The constraints at the points `z_q` vanish on the shift of the whole surface, if the surface has one floor. -/
theorem freeCon_shift [Unique I] (w : I → ℝ) : 𝒦'.con 𝒜 h D₀ hℓ m (floorShiftMap 𝒜 h D₀ hℓ m 𝓁 w) = 0 := funext fun p => by
  have e : ∀ y ∉ W.pts, fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y (floorShiftMap 𝒜 h D₀ hℓ m 𝓁 w) = (w default, 0) := fun y hy => by
    rw [reps_floorShift 𝒜 h D₀ hℓ m 𝓁 w y hy]
    exact Prod.ext (congrArg w (Subsingleton.elim _ _)) rfl
  rw [FreeCon.con_apply, 𝒦'.lvl_const 𝒜 h D₀ hℓ m (r := w default) fun x hx => by rw [e x (𝒦'.offΥ p x hx)], e _ (𝒦'.off p), sub_self, map_zero]; rfl

theorem conFree_shift [Unique I] (w : I → ℝ) : conFree (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦' (0, floorShiftMap 𝒜 h D₀ hℓ m 𝓁 w) = 0 := Prod.ext (freeCon_shift 𝒜 h D₀ hℓ m 𝒦' w) (conV_shift 𝒜 h D₀ hℓ m 𝒦 w)

/-- **The levels do not change**, for any anchors in `T`. -/
theorem lev_add_of_vanish {𝓁' : FloorLevels W I} {T : Set X.S} (hΥ : ∀ i, (𝓁'.Υ i : Set X.S) ⊆ T) {q r : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ}
    (hr : ∀ y ∈ T, y ∉ W.pts → fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y r = 0) : 𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (q + r) = 𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ q := by
  have e : 𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ r = 0 := funext fun i => by
    rw [𝓁'.lev_apply]; exact 𝓁'.lvl_const fun x hx => by rw [hr x (hΥ i hx) (𝓁'.off i x hx)]; rfl
  rw [map_add, e, add_zero]

end Level

/-! ## 6. Only the classes of the variations matter -/

/-- The complex structure of the space of variations depends only on the classes. -/
theorem DomainVar.rot_congr {𝒱' 𝒱'' : DomainVar X.j Z' V'} (hcl : ∀ v, General.H1.mk X.j Z' (𝒱''.A v) = General.H1.mk X.j Z' (𝒱'.A v)) (v : V') : 𝒱''.rot v = 𝒱'.rot v := by
  have e : ∀ w, 𝒱''.cls w = 𝒱'.cls w := hcl
  refine 𝒱''.cls.injective ?_
  rw [DomainVar.cls_rot, e, e, DomainVar.cls_rot]

/-- **Another choice of the forms in the classes** changes the columns only; the identity takes one orientation to the other. -/
theorem floorOrFree_class {𝒱' 𝒱'' : DomainVar X.j Z' V'} (hcl : ∀ v, General.H1.mk X.j Z' (𝒱''.A v) = General.H1.mk X.j Z' (𝒱'.A v)) (hW : W.pts ⊆ Z') (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ a u)
    (c : ConstraintCut (conFree (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦') X₂) (o : Or (floorMapOp 𝒜 h ho D₀ hℓ m)) :
    glue (near_columns c (varCol 𝒜 h ho D₀ hℓ m 𝒱' hW) (varCol 𝒜 h ho D₀ hℓ m 𝒱'' hW) (floorMapOp 𝒜 h ho D₀ hℓ m)) (floorOrFree 𝒜 h ho D₀ hℓ m 𝒱' 𝒦 𝒦' hW ht ht' c o) = floorOrFree 𝒜 h ho D₀ hℓ m 𝒱'' 𝒦 𝒦' hW ht ht' c o := by
  have e : vcx 𝒱'.rot_rot = vcx 𝒱''.rot_rot := by
    have h1 := conjOr_vcx 𝒱'.rot_rot 𝒱''.rot_rot (ContinuousLinearEquiv.refl ℝ V') (fun v => (DomainVar.rot_congr hcl v).symm) (zK_equiv _)
    rwa [conjOr_refl] at h1
  rw [floorOrFree, floorOrFree, constrOr_columns, e]

/-- **The points `z_q` can be left out, if the classes of a part of the variations are those of `∂̄` of vector fields which move the points.** Let `V' = K ⊕ V`, and let the class of `A'_k`, `k ∈ K`, in `H¹(S, j, Z')` be that of `∂̄ Y_k`, where the vector fields `Y_k` vanish on `Z` and on a set `T` which contains
all anchors, and `k ↦ (Y_k (z_q))_q` is onto. Then the other variations are a family for `Z`, and there is an isomorphism `Θ` of the kernels of the constraints which takes the orientation with the points `z_q` to the one without them, keeps the shift and all levels with anchors in `T`. No sign appears. -/
theorem exists_freePoints [Nonempty X.S] [Unique I] (hW : W.pts ⊆ Z) (hW' : W.pts ⊆ Z') (hZ : Z.Finite) (hZ' : Z' = Z ∪ range 𝒦'.pt) (hP : ∀ p, 𝒦.pt p ∈ Z) (hP' : ∀ p, 𝒦'.pt p ∉ Z) (hol : holFields X.j Z = ⊥)
    {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] (δ : (K × V) ≃ₗ[ℝ] V') (B : K →ₗ[ℝ] Omega01 X.j) (hB : ∀ k, ∀ x ∈ Z', ∀ᶠ y in 𝓝 x, (B k).val y = 0) (hcl : ∀ k, General.H1.mk X.j Z' (𝒱'.A (δ (k, 0))) = General.H1.mk X.j Z' (B k))
    (Y : K → X.S → E2) (hY : ∀ k, SmoothVectorField (Y k) ∧ (∀ x ∈ Z, Y k x = 0) ∧ IsDbar X.j (Y k) (B k).val) (hs : ∀ t : P' → E2, ∃ k, ∀ p, Y k (𝒦'.pt p) = t p)
    {T : Set X.S} (hT : ∀ k, ∀ x ∈ T, Y k x = 0) (hΥ : ∀ i, (𝓁.Υ i : Set X.S) ⊆ T) (hΥ' : ∀ p, (𝒦'.Υ p : Set X.S) ⊆ T)
    (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ a u) (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁) (c' : ConstraintCut (conFree (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦') X₂) :
    ∃ (𝒱 : DomainVar X.j Z V) (Θ : X₂ ≃L[ℝ] X₁)
      (hΘ : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ _) (c'.op (varCol 𝒜 h ho D₀ hℓ m 𝒱' hW') (floorMapOp 𝒜 h ho D₀ hℓ m)) (c.op (varCol 𝒜 h ho D₀ hℓ m 𝒱 hW) (floorMapOp 𝒜 h ho D₀ hℓ m))),
      (∀ v, 𝒱.A v = 𝒱'.A (δ (0, v))) ∧
      (∀ w, Θ (cutShift c' (floorShiftMap 𝒜 h D₀ hℓ m 𝓁) w) = cutShift c (floorShiftMap 𝒜 h D₀ hℓ m 𝓁) w) ∧
      (∀ x, ∀ y ∈ T, y ∉ W.pts → fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y (c.incl (Θ x)).2 = fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y (c'.incl x).2) ∧
      (∀ 𝓁' : FloorLevels W I, (∀ i, (𝓁'.Υ i : Set X.S) ⊆ T) → ∀ x, 𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (c.incl (Θ x)).2 = 𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (c'.incl x).2) ∧
      ∀ o : Or (floorMapOp 𝒜 h ho D₀ hℓ m), glue hΘ (floorOrFree 𝒜 h ho D₀ hℓ m 𝒱' 𝒦 𝒦' hW' ht ht' c' o) = floorOr 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW ht c o := by
  have hcl' : ∀ w : K × V, General.H1.mk X.j Z' (B w.1 + 𝒱'.A (δ (0, w.2))) = General.H1.mk X.j Z' (𝒱'.A (δ w)) := fun w => by
    have h1 : δ w = δ (w.1, 0) + δ (0, w.2) := by rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have hadd : ∀ A B : Omega01 X.j, General.H1.mk X.j Z' (A + B) = General.H1.mk X.j Z' A + General.H1.mk X.j Z' B := fun A B => map_add (imDbar X.j Z').mkQ A B
    rw [h1, map_add, hadd, hadd, hcl]
  -- the family with the forms `B_k`
  let A'' : V' →ₗ[ℝ] Omega01 X.j := B ∘ₗ LinearMap.fst ℝ K V ∘ₗ (δ.symm : V' →ₗ[ℝ] K × V) + 𝒱'.A ∘ₗ (δ : (K × V) →ₗ[ℝ] V') ∘ₗ LinearMap.inr ℝ K V ∘ₗ LinearMap.snd ℝ K V ∘ₗ (δ.symm : V' →ₗ[ℝ] K × V)
  have hA'' : ∀ w, A'' (δ w) = B w.1 + 𝒱'.A (δ (0, w.2)) := fun w => by
    change B (δ.symm (δ w)).1 + 𝒱'.A (δ (0, (δ.symm (δ w)).2)) = _
    rw [δ.symm_apply_apply]
  have hc'' : ∀ v, General.H1.mk X.j Z' (A'' v) = General.H1.mk X.j Z' (𝒱'.A v) := fun v => by
    rw [← δ.apply_symm_apply v, hA'', hcl']
  let 𝒱'' : DomainVar X.j Z' V' :=
    { A := A''
      off := fun v x hx => by
        filter_upwards [hB (δ.symm v).1 x hx, 𝒱'.off (δ (0, (δ.symm v).2)) x hx] with y h1 h2
        change (B (δ.symm v).1).val y + (𝒱'.A (δ (0, (δ.symm v).2))).val y = 0
        rw [h1, h2, add_zero]
      bij := (funext hc'' : (fun v => General.H1.mk X.j Z' (A'' v)) = fun v => General.H1.mk X.j Z' (𝒱'.A v)) ▸ 𝒱'.bij }
  have hA0 : ∀ k, 𝒱''.A (δ (k, 0)) = B k := fun k => (hA'' (k, 0)).trans (by
    change B k + 𝒱'.A (δ (0, 0)) = B k
    rw [show ((0, 0) : K × V) = 0 from rfl, map_zero, map_zero, add_zero])
  have hY'' : ∀ k, SmoothVectorField (Y k) ∧ (∀ x ∈ Z, Y k x = 0) ∧ IsDbar X.j (Y k) (𝒱''.A (δ (k, 0))).val := fun k => by rw [hA0]; exact hY k
  let 𝒱 := 𝒱''.ofFields hZ' δ Y hY'' hs
  obtain ⟨C, Θ, hΘ, h1, -, h2, -, -, h3⟩ := floorOr_freePoints 𝒜 h ho D₀ hℓ m 𝒱 𝒱'' 𝒦 𝒦' hW hW' hZ hZ' hP hP' hol (fieldsVanish_ofFields 𝒱'' hZ' δ Y hY'' hs hT) hΥ hΥ' ht ht' c c'
  have n1 := near_columns c' (varCol 𝒜 h ho D₀ hℓ m 𝒱' hW') (varCol 𝒜 h ho D₀ hℓ m 𝒱'' hW') (floorMapOp 𝒜 h ho D₀ hℓ m)
  have e2 : ∀ x, (c.incl (Θ x)).2 = (c'.incl x).2 + C (c'.incl x).1 := fun x => by rw [h2]
  refine ⟨𝒱, Θ, near_congr (near_comp n1 hΘ) (fun _ => rfl) fun _ => rfl, fun v => ?_, fun w => ?_, fun x y hy hy' => ?_, fun 𝓁' hT' x => ?_, fun o => ?_⟩
  · exact (hA'' (0, v)).trans (by change B 0 + _ = _; rw [map_zero, zero_add])
  · refine cutShift_trans c _ c' (conV_shift 𝒜 h D₀ hℓ m 𝒦) (conFree_shift 𝒜 h D₀ hℓ m 𝒦 𝒦') Θ (fun x y hxy => ?_) w
    rw [h2, hxy, map_zero, map_zero, add_zero]
  · rw [e2, map_add, h1 _ y hy hy', add_zero]
  · rw [e2]; exact lev_add_of_vanish 𝒜 h D₀ hℓ m hT' (h1 _)
  · rw [← h3, ← floorOrFree_class 𝒜 h ho D₀ hℓ m 𝒦 𝒦' (𝒱' := 𝒱') (𝒱'' := 𝒱'') hc'' hW' ht ht' c' o, ← glue_comp n1 hΘ]
    exact Orientation.glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

end SFT
