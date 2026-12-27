import SFT.Orientation.BreakPoints
import SFT.Orientation.RemovePoints

/-!
# The levels under the change to a chart at the glued building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Near a building with two floors the glued building `α'` has one floor. The family of variations glued from those of the two floors vanishes at a set `Z'` with more points than are needed at `α'`: the points on the trivial cylinders. The difference `ℓ_u - ℓ_v` of the levels at the anchors of the two floors
is compared for the glued sections and for the sections in a chart at `α'`. These differ by a shift and by `T(a,u) Y` for a vector field `Y`, which need not be `0` at the anchors.

* **`DomainVar.exists_restrict`**: if the glued variations with the class `0` in `H¹ (Z)` are `∂̄` of fields which vanish at the anchors, then the glued family can be restricted to a family for `Z`, for which all these fields `Y` vanish at the anchors (`FieldsVanish`).
* **`IsRelated.values_eq`**: for such a family the values at the anchors of related pairs which satisfy the constraints differ by one common shift.
* **`IsRelated.lev_sub_eq`**: so they have the same difference `ℓ_u - ℓ_v`.

The points with constraints lie off the trivial cylinders of `α'`, or the two pairs have the same level. The second case is needed if a component of `α'` is a trivial cylinder; then one point on it is kept.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler SecCoord RetractBundle SFT.Orientation

/-! ## 1. The restriction of a family -/

variable {X : NodedSurface} {Z Z' : Set X.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']

/-- **The restriction of a family for `Z'` to a family for `Z ⊆ Z'`.** Suppose that every variation of `𝒱'` with the class `0` in `H¹ (S, j, Z)` is `∂̄` of a field which vanishes on `Z` and on `T`. Then `𝒱'`, restricted to a complement of these variations, is a family for `Z`, and
the difference of the two families is `∂̄` of fields which vanish on `Z` and on `T`. -/
theorem DomainVar.exists_restrict (𝒱' : DomainVar X.j Z' V') (hZ : Z ⊆ Z') {T : Set X.S}
    (hk : ∀ v, General.H1.mk X.j Z (𝒱'.A v) = 0 → ∃ Y : X.S → E2, SmoothVectorField Y ∧ (∀ x ∈ Z, Y x = 0) ∧ (∀ x ∈ T, Y x = 0) ∧ IsDbar X.j Y (𝒱'.A v).val) :
    ∃ (C : Submodule ℝ V') (𝒱 : DomainVar X.j Z C), (∀ c : C, 𝒱.A c = 𝒱'.A c) ∧ (∀ c : C, DomainVar.proj 𝒱 𝒱' c = c) ∧ FieldsVanish 𝒱 𝒱' T := by
  let φ : V' →ₗ[ℝ] General.H1 X.j Z := ((imDbar X.j Z).mkQ.restrictScalars ℝ) ∘ₗ 𝒱'.A
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker φ)
  have hdec : ∀ v, ∃ (k : V') (c : C), φ k = 0 ∧ v = k + c := fun v => by
    obtain ⟨k, hk', c, hc, e⟩ := Submodule.mem_sup.1 ((hC.sup_eq_top ▸ Submodule.mem_top : v ∈ LinearMap.ker φ ⊔ C))
    exact ⟨k, ⟨c, hc⟩, hk', e.symm⟩
  let 𝒱 : DomainVar X.j Z C :=
    { A := 𝒱'.A ∘ₗ C.subtype
      off := fun v x hx => 𝒱'.off v x (hZ hx)
      bij := by
        refine ⟨fun c c' h => ?_, fun q => ?_⟩
        · have h1 : φ ((c : V') - c') = 0 := by rw [map_sub, sub_eq_zero]; exact h
          have h2 : ((c : V') - c') ∈ LinearMap.ker φ ⊓ C := ⟨h1, C.sub_mem c.2 c'.2⟩
          rw [hC.inf_eq_bot] at h2
          exact Subtype.ext (sub_eq_zero.1 ((Submodule.mem_bot ℝ).1 h2))
        · obtain ⟨B, rfl⟩ := (imDbar X.j Z).mkQ_surjective q
          obtain ⟨v, hv⟩ := 𝒱'.bij.2 (General.H1.mk X.j Z' B)
          obtain ⟨k, c, h1, h2⟩ := hdec v
          have h3 : General.H1.mk X.j Z' (𝒱'.A v - B) = 0 := (DomainVar.mk_sub _ _).trans (sub_eq_zero.2 hv)
          have h4 : φ v = General.H1.mk X.j Z B := sub_eq_zero.1 ((DomainVar.mk_sub _ _).symm.trans (DomainVar.mk_mono hZ h3))
          refine ⟨c, Eq.trans ?_ h4⟩
          change φ c = φ v
          rw [h2, map_add, h1, zero_add] }
  have hA : ∀ c : C, 𝒱.A c = 𝒱'.A c := fun _ => rfl
  have hp : ∀ c : C, DomainVar.proj 𝒱 𝒱' c = c := fun c => 𝒱.cls.injective (DomainVar.cls_proj 𝒱 𝒱' c)
  refine ⟨C, 𝒱, hA, hp, fun v => ?_⟩
  obtain ⟨k, c, h1, h2⟩ := hdec v
  obtain ⟨Y, a1, a2, a3, a4⟩ := hk k h1
  have h3 : DomainVar.proj 𝒱 𝒱' v = c := 𝒱.cls.injective ((DomainVar.cls_proj 𝒱 𝒱' v).trans (by
    change φ v = φ c
    rw [h2, map_add, h1, zero_add]))
  have h4 : 𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v) = 𝒱'.A k := by rw [h3, hA, h2, map_add, add_sub_cancel_right]
  exact ⟨Y, a1, a2, a3, by rw [h4]; exact a4⟩

/-! ## 2. Related pairs -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  {𝒜 : Ambient J Φ} {a : X.S → ℝ} {u : X.S → Q} {h : W.IsSmoothCylMap J.Jtilde a u} [Fintype W.Γ] {D₀ D₁ : PunctChoice W J a u} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}
  {𝒱 : DomainVar X.j Z V} {𝒱' : DomainVar X.j Z' V'}
  {I : Type} [Fintype I] [DecidableEq I] {𝓁 : FloorLevels W I} {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] {𝒦 : PointCon 𝓁 ι P N}
  {w₁ : V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w₂ : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {Z₀ T : Set X.S}

/-- Off the trivial cylinders the shift is `r ∂_a`. -/
theorem FloorLevels.shiftF_sub_cylF (𝓁 : FloorLevels W I) (r : I → ℝ) {y : X.S} (hy : y ∉ 𝓁.cyl) : 𝓁.shiftF ι r y - (1 : ℝ) • 𝓁.cylF ι r y = (r (𝓁.fl y), 0) := by
  rw [𝓁.cylF_notMem r hy, smul_zero, sub_zero]; rfl

/-- **The values of related pairs at the anchors differ by one common shift.** Let `w₁` belong to the family `𝒱'`, `w₂` to `𝒱`, let both satisfy the constraints at the points `P`, and let the difference of the families be `∂̄` of fields which vanish on `Z = Z₀ ∪ P` and on `T`. Let the points `P` lie off the trivial cylinders, or let `w₁`, `w₂` have the same levels.
Then `w₂` has the variation `π v'`, and at the points of `T` the values of `w₂` are those of `w₁` with a shift `r`. -/
theorem IsRelated.values_eq (hr : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱' 𝒱 𝓁 w₁ w₂ 1) (hZ : Z = Z₀ ∪ range 𝒦.pt) (hol : holFields X.j Z = ⊥) (ht : 𝒦.IsTransversal Φ a u) (hT : FieldsVanish 𝒱 𝒱' T)
    (hl : (∀ p, 𝒦.pt p ∉ 𝓁.cyl) ∨ 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₂.2 = 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2)
    (h₁ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 = 0) (h₂ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₂.2 = 0) :
    w₂.1 = DomainVar.proj 𝒱 𝒱' w₁.1 ∧ ∃ r : I → ℝ, ∀ y ∈ T, y ∉ W.pts → fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y w₂.2 = fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w₁.2 + (𝓁.shiftF ι r y - (1 : ℝ) • 𝓁.cylF ι r y) := by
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
  -- the variations have the same class
  have hcls : General.H1.mk X.j Z ((Complex.I / 2) • (𝒱'.A w₁.1 - 𝒱.A w₂.1)) = 0 := General.H1.mk_eq_zero.2 ⟨Y, ⟨a1, hYZ⟩, a3⟩
  have hv : w₂.1 = DomainVar.proj 𝒱 𝒱' w₁.1 := 𝒱.cls.injective (by
    rw [DomainVar.mk_smul, DomainVar.mk_sub] at hcls
    have e := (smul_eq_zero.1 hcls).resolve_left (by simp)
    exact ((DomainVar.cls_proj 𝒱 𝒱' w₁.1).trans (sub_eq_zero.1 e)).symm)
  refine ⟨hv, r, fun y hy hy' => ?_⟩
  obtain ⟨Y', b1, b2, b3, b4⟩ := hT w₁.1
  rw [← hv] at b4
  have hY : Y = fun x => (Complex.I / 2).re • Y' x + (Complex.I / 2).im • X.j.J x (Y' x) :=
    holFields_unique hol a1 hYZ a3 ((b1.smul _).add (((smoothField_J X.j).apply b1).smul _)) (fun x hx => by rw [b2 x hx, map_zero, smul_zero, smul_zero, add_zero]) (IsDbar.smul b1 b4 (Complex.I / 2))
  have e : tanField Φ a u Y y = 0 := by
    change X.d (ambMap Φ a u) y (Y y) = 0
    rw [hY]
    change X.d (ambMap Φ a u) y ((Complex.I / 2).re • Y' y + (Complex.I / 2).im • X.j.J y (Y' y)) = 0
    rw [b3 y hy, map_zero, smul_zero, smul_zero, add_zero, map_zero]
  rw [a4 y hy', e, zero_add]

/-- **Related pairs have the same difference of two levels** with anchors in `T`, on the same floors: `ℓ_u - ℓ_v` does not change. -/
theorem IsRelated.lev_sub_eq (hr : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱' 𝒱 𝓁 w₁ w₂ 1) (hZ : Z = Z₀ ∪ range 𝒦.pt) (hol : holFields X.j Z = ⊥) (ht : 𝒦.IsTransversal Φ a u) (hT : FieldsVanish 𝒱 𝒱' T)
    (hl : (∀ p, 𝒦.pt p ∉ 𝓁.cyl) ∨ 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₂.2 = 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2)
    (h₁ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 = 0) (h₂ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₂.2 = 0)
    {𝓁₁ 𝓁₂ : FloorLevels W I} (hfl₁ : 𝓁₁.fl = 𝓁.fl) (hfl₂ : 𝓁₂.fl = 𝓁.fl) (hc₁ : 𝓁₁.cyl = 𝓁.cyl) (hc₂ : 𝓁₂.cyl = 𝓁.cyl) (hT₁ : ∀ i, (𝓁₁.Υ i : Set X.S) ⊆ T) (hT₂ : ∀ i, (𝓁₂.Υ i : Set X.S) ⊆ T) :
    𝓁₁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₂.2 - 𝓁₂.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₂.2 =
      𝓁₁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 - 𝓁₂.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 := by
  obtain ⟨-, r, e⟩ := hr.values_eq (𝒦 := 𝒦) hZ hol ht hT hl h₁ h₂
  have key : ∀ 𝓁' : FloorLevels W I, 𝓁'.fl = 𝓁.fl → 𝓁'.cyl = 𝓁.cyl → (∀ i, (𝓁'.Υ i : Set X.S) ⊆ T) → 𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₂.2 = 𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 + r := fun 𝓁' hfl hc hT' => funext fun i => by
    have e3 : ∀ x ∈ 𝓁'.Υ i, fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ x w₂.2 = ((fun y => fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w₁.2) + 𝓁'.shiftF ι r) x := fun x hx => by
      rw [e x (hT' i hx) (𝓁'.off i x hx), 𝓁.shiftF_sub_cylF r (hc ▸ 𝓁'.cyl_anchor i x hx), ← hfl]; rfl
    rw [Pi.add_apply, 𝓁'.lev_apply, 𝓁'.lev_apply, 𝓁'.lvl_congr e3, 𝓁'.lvl_add, 𝓁'.lvl_shiftF]
  rw [key 𝓁₁ hfl₁ hc₁ hT₁, key 𝓁₂ hfl₂ hc₂ hT₂, add_sub_add_right_eq_sub]

end SFT
