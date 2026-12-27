import SFT.Orientation.BreakLevels

/-!
# The variation at the glued building in terms of a glued element

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

At a glued building the variations come from the floors and from the necks, and the chart at the glued building uses fewer points. The two descriptions of the same tangent vector are related by an infinitesimal reparametrization.

* `IsRelated.exists_values`: the values of related pairs at all points off the punctures.
* **`IsRelated.fst_symm`**: if `w₁` satisfies the constraints at all points and `x` in the chart for fewer points is related to `w₁`, then `Θ⁻¹ x` has the variation of `w₁`, where `Θ` is the map of `exists_removePoints`.
* `exists_factor`: a linear map which vanishes on the kernel of `f` is a function of `f`.
* **`IsRelated.exists_varConst`**: for a linear family of such elements the constants of `Θ⁻¹ x` are those of `w₁` up to a linear function of the variation.

The hypothesis `FieldsVanish 𝒱 𝒱' T` says that the vector fields between the two families vanish at the anchors.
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

open EndSystem.EndBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  {𝒜 : Ambient J Φ} {a : X.S → ℝ} {u : X.S → Q} {h : W.IsSmoothCylMap J.Jtilde a u} [Fintype W.Γ] {D₀ D₁ : PunctChoice W J a u} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}
  {Z Z' Z₀ T : Set X.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
  {𝒱 : DomainVar X.j Z V} {𝒱' : DomainVar X.j Z' V'}
  {I : Type} [Fintype I] [DecidableEq I] {𝓁 : FloorLevels W I} {P P' : Type} [Fintype P] [Fintype P'] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)]
  {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)] [∀ p, CompleteSpace (N' p)] {𝒦 : PointCon 𝓁 ι P N} {𝒦' : FreeCon W ι P' N'}
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]

/-- **The values of related pairs at all points.** Let `w₁`, `w₂` be related and satisfy the constraints at the points of `𝒦`. If `Y = 0` on `Z` and `∂̄ Y = A'_{v₁} - A_{v₂}`, then the values of `w₂` are those of `w₁` plus `T(a,u) (½ j Y)`, with a shift `r` off the trivial cylinders. -/
theorem IsRelated.exists_values {w₁ : V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w₂ : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} (hr : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱' 𝒱 𝓁 w₁ w₂ 1)
    (hZ : Z = Z₀ ∪ range 𝒦.pt) (hol : holFields X.j Z = ⊥) (ht : 𝒦.IsTransversal Φ a u)
    (hl : (∀ p, 𝒦.pt p ∉ 𝓁.cyl) ∨ 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₂.2 = 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2)
    (h₁ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 = 0) (h₂ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₂.2 = 0) :
    ∃ r : I → ℝ, ∀ Y : X.S → E2, SmoothVectorField Y → (∀ x ∈ Z, Y x = 0) → IsDbar X.j Y (𝒱'.A w₁.1 - 𝒱.A w₂.1).val → ∀ y ∉ W.pts,
      fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y w₂.2 = fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w₁.2 + (X.d (ambMap Φ a u) y ((1 / 2 : ℝ) • X.j.J y (Y y)) + (𝓁.shiftF ι r y - (1 : ℝ) • 𝓁.cylF ι r y)) := by
  obtain ⟨r, Y, a1, a2, a3, a4⟩ := hr
  -- the levels
  have hlev : ∀ i, 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₂.2 i = 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 i + (𝓁.lvl (tanField Φ a u Y) i + r i) := fun i => by
    have e3 : ∀ x ∈ 𝓁.Υ i, fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ x w₂.2 = ((fun y => fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w₁.2) + (tanField Φ a u Y + 𝓁.shiftF ι r)) x := fun x hx => by
      rw [a4 x (𝓁.off i x hx), 𝓁.shiftF_sub_cylF r (𝓁.cyl_anchor i x hx)]; rfl
    rw [𝓁.lev_apply, 𝓁.lev_apply, 𝓁.lvl_congr e3, 𝓁.lvl_add, 𝓁.lvl_add, 𝓁.lvl_shiftF]
  -- `Y` vanishes at the points with constraints
  have hY0 : ∀ p, Y (𝒦.pt p) = 0 := fun p => (ht p).1 (by
    have c1 := congrFun h₁ p
    have c2 := congrFun h₂ p
    rw [𝒦.con_apply] at c1 c2
    rw [a4 _ (𝒦.off p), hlev] at c2
    set s := 𝓁.lvl (tanField Φ a u Y) (𝓁.fl (𝒦.pt p)) + r (𝓁.fl (𝒦.pt p)) with hs
    set l := 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 (𝓁.fl (𝒦.pt p)) with hl'
    have e0 : ((l + s, 0) : ℝ × (ι → ℝ)) = (l, 0) + (s, 0) := Prod.ext rfl (add_zero _).symm
    have e1 : ∀ x y c l s : ℝ × (ι → ℝ), x + (y + c) - (l + s) = (x - l) + (y + (c - s)) := fun x y c l s => by abel
    have c4 : 𝒦.L p ((𝓁.shiftF ι r (𝒦.pt p) - (1 : ℝ) • 𝓁.cylF ι r (𝒦.pt p)) - (s, 0)) = 0 := by
      by_cases hc : 𝒦.pt p ∈ 𝓁.cyl
      · have hs0 : s = 0 := by
          have e := congrFun (hl.resolve_left fun h => h p hc) (𝓁.fl (𝒦.pt p))
          rw [hlev] at e
          exact add_eq_left.1 e
        have e : 𝓁.cylF ι r (𝒦.pt p) = 𝓁.shiftF ι r (𝒦.pt p) := if_pos hc
        rw [e, hs0, one_smul, sub_self, zero_sub]
        exact (map_neg _ _).trans (neg_eq_zero.2 (map_zero (𝒦.L p)))
      · have e : 𝓁.shiftF ι r (𝒦.pt p) - (1 : ℝ) • 𝓁.cylF ι r (𝒦.pt p) - (s, 0) = (r (𝓁.fl (𝒦.pt p)) - s) • ((1, 0) : ℝ × (ι → ℝ)) := by
          rw [𝓁.shiftF_sub_cylF r hc]
          exact Prod.ext (mul_one _).symm ((sub_zero _).trans (smul_zero _).symm)
        rw [e, map_smul, 𝒦.inv p hc, smul_zero]
    rw [e0, e1, map_add, c1, Pi.zero_apply, zero_add, map_add, c4, add_zero] at c2
    exact c2.trans (map_zero (𝒦.tan Φ a u p)).symm)
  have hYZ : ∀ x ∈ Z, Y x = 0 := fun x hx => by
    rw [hZ] at hx
    rcases hx with hx | ⟨p, rfl⟩
    exacts [a2 x hx, hY0 p]
  refine ⟨r, fun Y' b1 b2 b4 y hy => ?_⟩
  have hY : Y = fun x => (Complex.I / 2).re • Y' x + (Complex.I / 2).im • X.j.J x (Y' x) :=
    holFields_unique hol a1 hYZ a3 ((b1.smul _).add (((smoothField_J X.j).apply b1).smul _)) (fun x hx => by rw [b2 x hx, map_zero, smul_zero, smul_zero, add_zero]) (IsDbar.smul b1 b4 (Complex.I / 2))
  have hYy : Y y = (1 / 2 : ℝ) • X.j.J y (Y' y) := by
    rw [hY]
    have e1 : (Complex.I / 2).re = 0 := by norm_num
    have e2 : (Complex.I / 2).im = 1 / 2 := by norm_num
    change (Complex.I / 2).re • Y' y + (Complex.I / 2).im • X.j.J y (Y' y) = _
    rw [e1, e2, zero_smul, zero_add]
  rw [a4 y hy]
  change _ + (X.d (ambMap Φ a u) y (Y y) + _) = _
  rw [hYy]

/-- **The variation of `Θ⁻¹ x` is the one of the glued element.** Let `w₁` be an element of the glued family `𝒱'` which satisfies the constraints at the points of `𝒦` and at the points `z_q` of `𝒦'`, let `x` be an element of the chart for the points `Z`, related to `w₁`, and let `Θ (v, ξ) = (π v, ξ + C v)`
with the values of `C v` at the points `z_q` as in `exists_removePoints`. Then `Θ⁻¹ x` has the variation of `w₁`. -/
theorem IsRelated.fst_symm {w₁ : V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {c : ConstraintCut (𝒦.conV 𝒜 h D₁ hℓ m V) X₁} {c' : ConstraintCut (conFree (V' := V') 𝒜 h D₁ hℓ m 𝒦 𝒦') X₂} {x : X₁} (hr : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱' 𝒱 𝓁 w₁ (c.incl x) 1)
    (hZ : Z = Z₀ ∪ range 𝒦.pt) (hZ' : Z' = Z ∪ range 𝒦'.pt) (hol : holFields X.j Z = ⊥) (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ a u) (hT : FieldsVanish 𝒱 𝒱' T)
    (hl : (∀ p, 𝒦.pt p ∉ 𝓁.cyl) ∨ 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ (c.incl x).2 = 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2)
    (h₁ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 = 0) (h₁' : 𝒦'.con 𝒜 h D₀ hℓ m w₁.2 = 0)
    (hΥ' : ∀ p, (𝒦'.Υ p : Set X.S) ⊆ T) (hcyl : ∀ p, 𝒦'.pt p ∉ 𝓁.cyl) (hcyl' : ∀ p, ∀ x ∈ 𝒦'.Υ p, x ∉ 𝓁.cyl ∧ 𝓁.fl x = 𝓁.fl (𝒦'.pt p))
    {C : V' →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {Θ : X₂ ≃L[ℝ] X₁} (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 𝒱' (c'.incl x).1, (c'.incl x).2 + C (c'.incl x).1))
    (hC : ∀ v (Y : X.S → E2), SmoothVectorField Y → (∀ x ∈ Z, Y x = 0) → IsDbar X.j Y (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val → ∀ p, 𝒦'.con 𝒜 h D₁ hℓ m (C v) p = 𝒦'.tan Φ a u p ((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y (𝒦'.pt p)))) :
    (c'.incl (Θ.symm x)).1 = w₁.1 := by
  have h₂ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ (c.incl x).2 = 0 := c.e_incl x
  obtain ⟨hv, -⟩ := hr.values_eq (𝒦 := 𝒦) hZ hol ht hT hl h₁ h₂
  obtain ⟨r, hYval⟩ := hr.exists_values (𝒦 := 𝒦) hZ hol ht hl h₁ h₂
  rw [hv] at hYval
  have hYval : ∀ Y : X.S → E2, SmoothVectorField Y → (∀ x ∈ Z, Y x = 0) → IsDbar X.j Y (𝒱'.A w₁.1 - 𝒱.A (DomainVar.proj 𝒱 𝒱' w₁.1)).val → ∀ y ∉ W.pts, y ∉ 𝓁.cyl →
      fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y (c.incl x).2 = fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w₁.2 + (X.d (ambMap Φ a u) y ((1 / 2 : ℝ) • X.j.J y (Y y)) + (r (𝓁.fl y), 0)) := fun Y b1 b2 b3 y hy hy' => by
    rw [hYval Y b1 b2 b3 y hy, 𝓁.shiftF_sub_cylF r hy']
  obtain ⟨Y, a1, a2, a3, a4⟩ := hT w₁.1
  -- the constraints of `x` at the points `z_q`
  have e1 : ∀ p, 𝒦'.con 𝒜 h D₁ hℓ m (c.incl x).2 p = 𝒦'.tan Φ a u p ((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y (𝒦'.pt p))) := fun p => by
    have b1 := congrFun h₁' p
    rw [FreeCon.con_apply] at b1 ⊢
    have b2 : 𝒦'.lvl 𝒜 h D₁ hℓ m p (c.incl x).2 = 𝒦'.lvl 𝒜 h D₀ hℓ m p w₁.2 + r (𝓁.fl (𝒦'.pt p)) := by
      have h0 : ((𝒦'.Υ p).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (𝒦'.nonempty p))
      have b3 : ∀ y ∈ 𝒦'.Υ p, (fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y (c.incl x).2).1 = (fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w₁.2).1 + r (𝓁.fl (𝒦'.pt p)) := fun y hy => by
        rw [hYval Y a1 a2 a4 y (𝒦'.offΥ p y hy) (hcyl' p y hy).1, a3 y (hΥ' p hy), map_zero, smul_zero, map_zero, zero_add, (hcyl' p y hy).2]; rfl
      rw [FreeCon.lvl_apply, FreeCon.lvl_apply, Finset.sum_congr rfl b3, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ h0]
    rw [hYval Y a1 a2 a4 _ (𝒦'.off p) (hcyl p), b2]
    have b4 : ∀ x y : ℝ × (ι → ℝ), ∀ l s : ℝ, x + (y + (s, 0)) - (l + s, 0) = (x - (l, 0)) + y := fun x y l s => by
      refine Prod.ext ?_ (funext fun i => ?_)
      · change x.1 + (y.1 + s) - (l + s) = x.1 - l + y.1; ring
      · change x.2 i + (y.2 i + 0) - 0 = x.2 i - 0 + y.2 i; ring
    rw [b4, map_add, b1, Pi.zero_apply, zero_add]; rfl
  -- the difference of the variations
  set x' := Θ.symm x with hx'
  have e2 : c.incl x = (DomainVar.proj 𝒱 𝒱' (c'.incl x').1, (c'.incl x').2 + C (c'.incl x').1) := by rw [← hΘ, hx', Θ.apply_symm_apply]
  have e3 : ∀ p, 𝒦'.con 𝒜 h D₁ hℓ m (C ((c'.incl x').1 - w₁.1)) p = 0 := fun p => by
    have b1 : 𝒦'.con 𝒜 h D₁ hℓ m (c'.incl x').2 = 0 := congrArg Prod.fst (c'.e_incl x')
    have b2 := e1 p
    rw [e2, map_add, b1, zero_add, ← hC w₁.1 Y a1 a2 a4 p] at b2
    rw [map_sub, map_sub, Pi.sub_apply, b2, sub_self]
  have e4 : DomainVar.proj 𝒱 𝒱' ((c'.incl x').1 - w₁.1) = 0 := by
    rw [map_sub, ← hv, e2, sub_self]
  obtain ⟨Y', b1, b2, -, b4⟩ := hT ((c'.incl x').1 - w₁.1)
  have e5 : ∀ p, Y' (𝒦'.pt p) = 0 := fun p => by
    have d1 := (hC _ Y' b1 b2 b4 p).symm.trans (e3 p)
    have d2 := (ht' p).1 (d1.trans (map_zero (𝒦'.tan Φ a u p)).symm)
    have d3 := (smul_eq_zero.1 d2).resolve_left (by norm_num)
    have d4 : X.j.J (𝒦'.pt p) (X.j.J (𝒦'.pt p) (Y' (𝒦'.pt p))) = -Y' (𝒦'.pt p) := congrArg (fun T : E2 →L[ℝ] E2 => T (Y' (𝒦'.pt p))) (X.j.sq (𝒦'.pt p))
    rw [d3, map_zero] at d4
    exact neg_eq_zero.1 d4.symm
  have e6 : General.H1.mk X.j Z' (𝒱'.A ((c'.incl x').1 - w₁.1)) = 0 := by
    refine General.H1.mk_eq_zero.2 ⟨Y', ⟨b1, fun y hy => ?_⟩, ?_⟩
    · rw [hZ'] at hy
      rcases hy with hy | ⟨p, rfl⟩
      exacts [b2 y hy, e5 p]
    · rw [e4, map_zero, sub_zero] at b4; exact b4
  exact sub_eq_zero.1 (𝒱'.cls.injective (e6.trans (map_zero 𝒱'.cls).symm))

/-- A linear map which vanishes on the kernel of `f` is a function of `f`. -/
theorem exists_factor {Y V C : Type*} [AddCommGroup Y] [Module ℝ Y] [AddCommGroup V] [Module ℝ V] [AddCommGroup C] [Module ℝ C] (f : Y →ₗ[ℝ] V) (g : Y →ₗ[ℝ] C) (hg : ∀ y, f y = 0 → g y = 0) : ∃ τ : V →ₗ[ℝ] C, ∀ y, g y = τ (f y) := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 f.surjective_rangeRestrict)
  obtain ⟨τ, hτ⟩ := (g ∘ₗ s).exists_extend
  refine ⟨τ, fun y => ?_⟩
  have h1 : τ (f y) = g (s (f.rangeRestrict y)) := LinearMap.congr_fun hτ (f.rangeRestrict y)
  have h2 : f (y - s (f.rangeRestrict y)) = 0 := by
    have := congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict y))
    change f (s (f.rangeRestrict y)) = f y at this
    rw [map_sub, this, sub_self]
  rw [h1]; exact sub_eq_zero.1 ((map_sub g _ _).symm.trans (hg _ h2))

/-- **The variation and the constants of `Θ⁻¹ x` for a linear family of glued elements.** Let `G y` be glued elements which satisfy all constraints, related to the elements `ξ y` of the chart, with the same levels. Then `Θ⁻¹ (ξ y)` has the variation of `G y`, and its constants are those of `G y` up to a linear function `τ` of the variation. -/
theorem IsRelated.exists_varConst (ho : HasOrbitEnds W J a u) {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (G : Y →ₗ[ℝ] V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) {c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁} {c' : ConstraintCut (conFree (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦') X₂} (ξ : Y →ₗ[ℝ] X₁)
    (hr : ∀ y, IsRelated 𝒜 h D₀ D₀ hℓ m Z₀ 𝒱' 𝒱 𝓁 (G y) (c.incl (ξ y)) 1)
    (hZ : Z = Z₀ ∪ range 𝒦.pt) (hZ' : Z' = Z ∪ range 𝒦'.pt) (hol : holFields X.j Z = ⊥) (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ a u) (hT : FieldsVanish 𝒱 𝒱' T)
    (hl : ∀ y, 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (c.incl (ξ y)).2 = 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (G y).2)
    (h₁ : ∀ y, 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (G y).2 = 0) (h₁' : ∀ y, 𝒦'.con 𝒜 h D₀ hℓ m (G y).2 = 0)
    (hΥ' : ∀ p, (𝒦'.Υ p : Set X.S) ⊆ T) (hcyl : ∀ p, 𝒦'.pt p ∉ 𝓁.cyl) (hcyl' : ∀ p, ∀ x ∈ 𝒦'.Υ p, x ∉ 𝓁.cyl ∧ 𝓁.fl x = 𝓁.fl (𝒦'.pt p))
    {C : V' →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {Θ : X₂ ≃L[ℝ] X₁} (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 𝒱' (c'.incl x).1, (c'.incl x).2 + C (c'.incl x).1))
    (hC : ∀ v (Y : X.S → E2), SmoothVectorField Y → (∀ x ∈ Z, Y x = 0) → IsDbar X.j Y (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val → ∀ p, 𝒦'.con 𝒜 h D₀ hℓ m (C v) p = 𝒦'.tan Φ a u p ((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y (𝒦'.pt p)))) :
    ∃ τ : V' →L[ℝ] (W.Γ → ℝ × ℝ), ∀ y, (c'.incl (Θ.symm (ξ y))).1 = (G y).1 ∧ (c'.incl (Θ.symm (ξ y))).2.1 = (G y).2.1 + τ (G y).1 := by
  have e1 : ∀ y, (c'.incl (Θ.symm (ξ y))).1 = (G y).1 := fun y => (hr y).fst_symm hZ hZ' hol ht ht' hT (Or.inr (hl y)) (h₁ y) (h₁' y) hΥ' hcyl hcyl' hΘ hC
  let f : Y →ₗ[ℝ] V' := LinearMap.fst ℝ _ _ ∘ₗ G
  let κ : (V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) →ₗ[ℝ] (W.Γ → ℝ × ℝ) := LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _
  let g : Y →ₗ[ℝ] (W.Γ → ℝ × ℝ) := κ ∘ₗ ((c'.incl : X₂ →ₗ[ℝ] _) ∘ₗ (Θ.symm : X₁ →L[ℝ] X₂).toLinearMap ∘ₗ ξ - G)
  have hg : ∀ y, g y = (c'.incl (Θ.symm (ξ y))).2.1 - (G y).2.1 := fun _ => rfl
  have key : ∀ y, f y = 0 → g y = 0 := fun y hy => by
    have hy : (G y).1 = 0 := hy
    have h₂ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (c.incl (ξ y)).2 = 0 := c.e_incl (ξ y)
    obtain ⟨hv, -⟩ := (hr y).values_eq (𝒦 := 𝒦) hZ hol ht hT (Or.inr (hl y)) (h₁ y) h₂
    obtain ⟨r, hr'⟩ := (hr y).exists_values (𝒦 := 𝒦) hZ hol ht (Or.inr (hl y)) (h₁ y) h₂
    rw [hv, hy, map_zero, map_zero, map_zero, sub_zero] at hr'
    have b1 := hr' (fun _ => 0) smoothVectorField_zero (fun _ _ => rfl) isDbar_zero
    have b2 : ∀ y' ∉ W.pts, fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y' (c.incl (ξ y)).2 = fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y' (G y).2 + (𝓁.shiftF ι r y' - (1 : ℝ) • 𝓁.cylF ι r y') := fun y' hy' => by
      rw [b1 y' hy', map_zero, smul_zero, map_zero, zero_add]
    -- the shift is zero
    have b3 : r = 0 := funext fun i => by
      have e3 : ∀ x ∈ 𝓁.Υ i, fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ x (c.incl (ξ y)).2 = ((fun y' => fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y' (G y).2) + 𝓁.shiftF ι r) x := fun x hx => by
        rw [b2 x (𝓁.off i x hx), 𝓁.shiftF_sub_cylF r (𝓁.cyl_anchor i x hx)]; rfl
      have e4 := congrFun (hl y) i
      rw [𝓁.lev_apply, 𝓁.lev_apply, 𝓁.lvl_congr e3, 𝓁.lvl_add, 𝓁.lvl_shiftF] at e4
      exact add_eq_left.1 e4
    have b4 : (c.incl (ξ y)).2 = (G y).2 := sub_eq_zero.1 (fullEv_injective (D₀ := D₀) ho fun y' hy' => by
      rw [map_sub, b2 y' hy', b3, map_zero, map_zero, Pi.zero_apply, smul_zero, sub_zero, add_zero, sub_self])
    have b5 := hΘ (Θ.symm (ξ y))
    rw [Θ.apply_symm_apply, e1 y, hy, map_zero, map_zero, add_zero] at b5
    rw [hg, ← b4, b5, sub_self]
  obtain ⟨τ, hτ⟩ := exists_factor f g key
  refine ⟨LinearMap.toContinuousLinearMap τ, fun y => ⟨e1 y, ?_⟩⟩
  exact (sub_eq_iff_eq_add'.1 ((hg y).symm.trans (hτ y)))

end SFT
