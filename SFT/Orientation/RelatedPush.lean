import SFT.Orientation.RelatedIso
import SFT.Orientation.CentreGlue

/-!
# Related variables on two surfaces: existence and uniqueness

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §13.6 and §18.3.

`e : X → Y` is an isomorphism of surfaces and `(a, u)`, `(a', u')` are cylindrical maps on `X` and `Y` which correspond to each other. The relation `IsRelatedAlong` between the variables of a floor on `X` and on `Y` allows a vector field `η` on `X`.

* `exists_push`: the field `e_* η` on `Y`; `T(a', u') (e_* η) = g (T(a, u) η)`.
* **`IsRelatedAlong.exists_of_values`**: if `w₁` has a related element on `Y`, then all values which differ from those of `w₁` by a field and a shift, with a variation `v'`, are the values of an element with the variation `v'`.
* **`IsRelatedAlong.eq`**: two elements on `Y` which are related to the same element, satisfy the constraints and have the levels `0` are equal.
* `exists_iso_relatedAlong_fin`, `exists_of_values_fin`, `IsRelatedAlong.eq_fin`: the statements for one floor, where the floors of `X` and `Y` have different index sets.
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

open EndSystem EndSystem.EndBundle SFT.Orientation SFT.Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {Φ : Q → ι → ℝ} {Φ' : Q → ι' → ℝ}

section General

variable {𝒜 : Ambient J Φ} {𝒜' : Ambient J Φ'}
  {X Y : NodedSurface} {e : X.Iso Y} {W : EndSystem X} {W' : EndSystem Y} (hc : CompatOn e W W') {a : X.S → ℝ} {u : X.S → Q} {a' : Y.S → ℝ} {u' : Y.S → Q} {c : X.S → ℝ}
  (hl : IsLocallyConstant c) (ha : ∀ y ∉ W.pts, a y = a' (e.φ y) + c y) (hu : ∀ y ∉ W.pts, u y = u' (e.φ y)) {h : W.IsSmoothCylMap J.Jtilde a u} {h' : W'.IsSmoothCylMap J.Jtilde a' u'} [Fintype W.Γ] [Fintype W'.Γ]
  {D₀ : PunctChoice W J a u} {D₁ : PunctChoice W' J a' u'} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  {Z₀ Z : Set X.S} {Z₀' Z' : Set Y.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {𝒱 : DomainVar X.j Z V} {𝒱' : DomainVar Y.j Z' V'} {𝓁 : FloorLevels W I} {𝓁' : FloorLevels W' I}

variable [Nonempty X.S] [Nonempty Y.S]

include hc hl ha hu h h' in
/-- **The difference of two fields for the same variation on `X`**, moved to `Y`. -/
theorem exists_push (hZZ : e.φ ⁻¹' Z₀' = Z₀) {A : Omega01 X.j} {η η' : X.S → E2} {v v' : V'} (h1 : SmoothVectorField η) (h2 : ∀ x ∈ Z₀, η x = 0) (h3 : IsDbar X.j η ((Complex.I / 2) • (A - (isoHol e).pullΩ (𝒱'.A v))).val)
    (h1' : SmoothVectorField η') (h2' : ∀ x ∈ Z₀, η' x = 0) (h3' : IsDbar X.j η' ((Complex.I / 2) • (A - (isoHol e).pullΩ (𝒱'.A v'))).val) :
    ∃ ζ : Y.S → E2, SmoothVectorField ζ ∧ (∀ y ∈ Z₀', ζ y = 0) ∧ IsDbar Y.j ζ ((Complex.I / 2) • (𝒱'.A v - 𝒱'.A v')).val ∧
      ∀ y ∉ W.pts, tanField Φ' a' u' ζ (e.φ y) = tanG e 𝒜 𝒜' u' y (tanField Φ a u η' y) - tanG e 𝒜 𝒜' u' y (tanField Φ a u η y) := by
  let f := isoHol e.symm
  let ξ : X.S → E2 := fun x => η' x - η x
  have k1 : SmoothVectorField ξ := by
    have k0 := h1'.add (h1.smul (-1))
    simpa only [neg_one_smul, ← sub_eq_add_neg] using k0
  have k2 : ξ ∈ Gamma0 Z₀ := ⟨k1, fun x hx => by change η' x - η x = 0; rw [h2 x hx, h2' x hx, sub_zero]⟩
  have k3 : IsDbar X.j ξ ((isoHol e).pullΩ ((Complex.I / 2) • (𝒱'.A v - 𝒱'.A v'))).val := by
    have k4 := isDbar_sub h1' h1 h3' h3
    have k5 : (isoHol e).pullΩ ((Complex.I / 2) • (𝒱'.A v - 𝒱'.A v')) = (Complex.I / 2) • (A - (isoHol e).pullΩ (𝒱'.A v')) - (Complex.I / 2) • (A - (isoHol e).pullΩ (𝒱'.A v)) := by
      rw [map_smul, map_sub, ← smul_sub]; congr 1; abel
    rw [k5]; exact k4
  refine ⟨f.pullV ξ, (f.pullV_mem (Z := Z₀) (Z' := Z₀') (fun y hy => ?_) k2).1, (f.pullV_mem (Z := Z₀) (Z' := Z₀') (fun y hy => ?_) k2).2, ?_, fun y hy => ?_⟩
  · rw [← hZZ]; change e.φ (e.φ.symm y) ∈ Z₀'; rwa [e.φ.apply_symm_apply]
  · rw [← hZZ]; change e.φ (e.φ.symm y) ∈ Z₀'; rwa [e.φ.apply_symm_apply]
  · have k4 := f.isDbar_pull (X := X.conn) (X' := Y.conn) k1 k3
    have k5 : f.pullΩ ((isoHol e).pullΩ ((Complex.I / 2) • (𝒱'.A v - 𝒱'.A v'))) = (Complex.I / 2) • (𝒱'.A v - 𝒱'.A v') :=
      ((isoHol e).pullΩ_comp f _).symm.trans (((isoHol e).comp f).pullΩ_of_id (fun y => e.φ.apply_symm_apply y) _)
    exact (congrArg (fun B : Omega01 Y.j => IsDbar Y.j (f.pullV ξ) B.val) k5).mp k4
  · have k4 := f.tf_tg (e.φ y) (ξ (f.f (e.φ y)))
    have hy' : e.φ y ∉ W'.pts := fun h => hy ((hc.pts y).2 h)
    have k5 : e.D y (ξ y) = f.pullV ξ (e.φ y) := by
      have k6 : tf f.g (f.f (e.φ y)) (ξ (f.f (e.φ y))) = f.pullV ξ (e.φ y) := rfl
      rw [← k6, show f.f (e.φ y) = y from e.φ.symm_apply_apply y]; rfl
    refine Eq.trans ?_ (map_sub (tanG e 𝒜 𝒜' u' y) _ _)
    have k7 : tanField Φ a u η' y - tanField Φ a u η y = X.d (ambMap Φ a u) y (ξ y) := (map_sub (X.d (ambMap Φ a u) y) _ _).symm
    rw [k7, tanG_d 𝒜 𝒜' hl ha hu h' hy hy' (ξ y), k5]; rfl

include hc hl ha hu in
/-- **The values of the derivative of a transition** are values of variables on `Y`. If `w` is related to `w₁`, then for a variation `v'`, a shift `r'` and a field `η'` for `v'` there is an element `w'` with the variation `v'` and the values `g (w₁ + T(a, u) η' + r' ∂_a)`. -/
theorem IsRelatedAlong.exists_of_values (hZZ : e.φ ⁻¹' Z₀' = Z₀) (hW : W'.pts ⊆ Z₀') (hW' : W'.pts ⊆ Z') (hfl : ∀ y, 𝓁'.fl (e.φ y) = 𝓁.fl y) {w₁ : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w : V' × Dom (W'.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜' h') hℓ}
    (hw : IsRelatedAlong 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' 𝓁 w₁ w 0) (v' : V') (r' : I → ℝ) {η' : X.S → E2} (h1' : SmoothVectorField η') (h2' : ∀ x ∈ Z₀, η' x = 0) (h3' : IsDbar X.j η' ((Complex.I / 2) • (𝒱.A w₁.1 - (isoHol e).pullΩ (𝒱'.A v'))).val) :
    ∃ w' : V' × Dom (W'.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜' h') hℓ, w'.1 = v' ∧ ∀ y ∉ W.pts, fullEv m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (e.φ y) w'.2 =
      tanG e 𝒜 𝒜' u' y (fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w₁.2 + (tanField Φ a u η' y + 𝓁.shiftF ι r' y)) := by
  obtain ⟨r, η, h1, h2, h3, h4⟩ := hw
  obtain ⟨ζ, z1, z2, z3, z4⟩ := exists_push (𝒜 := 𝒜) (𝒜' := 𝒜') hc hl ha hu (h := h) (h' := h') hZZ h1 h2 h3 h1' h2' h3'
  obtain ⟨q, hq⟩ := exists_reps_tanField (𝒜 := 𝒜') (h := h') (hℓ := hℓ) (m := m) D₁ hW' hW' hW z1 z2 z3
  refine ⟨(v', w.2 + (q + floorShiftMap 𝒜' h' D₁ hℓ m 𝓁' (r' - r))), rfl, fun y hy => ?_⟩
  have hy' : e.φ y ∉ W'.pts := fun h => hy ((hc.pts y).2 h)
  have e1 : tanG e 𝒜 𝒜' u' y (𝓁.shiftF ι r' y) = 𝓁'.shiftF ι' r' (e.φ y) := (tanG_one 𝒜 𝒜' y _).trans (Prod.ext (congrArg r' (hfl y).symm) rfl)
  have e2 : tanG e 𝒜 𝒜' u' y (𝓁.shiftF ι r y) = 𝓁'.shiftF ι' r (e.φ y) := (tanG_one 𝒜 𝒜' y _).trans (Prod.ext (congrArg r (hfl y).symm) rfl)
  change fullEv m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (e.φ y) (w.2 + (q + floorShiftMap 𝒜' h' D₁ hℓ m 𝓁' (r' - r))) = _
  rw [map_add, map_add, h4 y hy, hq _ hy', reps_floorShift 𝒜' h' D₁ hℓ m 𝓁' (r' - r) _ hy', z4 y hy, zero_smul, sub_zero, map_sub (𝓁'.shiftF ι'), Pi.sub_apply, map_add, map_add, map_add, map_add, e1, e2]
  abel

variable {P' : Type} [Fintype P'] {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)] {𝒦' : PointCon 𝓁' ι' P' N'}

include hc hl ha hu in
/-- **Two elements which are related to the same element**, satisfy the constraints and have the levels `0` are equal. -/
theorem IsRelatedAlong.eq (ho : HasOrbitEnds W' J a' u') (hs' : 𝒱'.SplitsOff 𝓁'.cyl) (hZZ : e.φ ⁻¹' Z₀' = Z₀) (hfl : ∀ y, 𝓁'.fl (e.φ y) = 𝓁.fl y) (hZ' : Z' = Z₀' ∪ range 𝒦'.pt) (hol' : holFields Y.j Z' = ⊥) (ht' : 𝒦'.IsTransversal Φ' a' u')
    {w₁ : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w w' : V' × Dom (W'.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜' h') hℓ} (e1 : 𝒦'.conV 𝒜' h' D₁ hℓ m V' w = 0) (e2 : 𝒦'.conV 𝒜' h' D₁ hℓ m V' w' = 0)
    (l1 : 𝓁'.lev m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ w.2 = 0) (l2 : 𝓁'.lev m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ w'.2 = 0)
    (h1 : IsRelatedAlong 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' 𝓁 w₁ w 0) (h2 : IsRelatedAlong 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' 𝓁 w₁ w' 0) : w = w' := by
  obtain ⟨r, η, k1, k2, k3, k4⟩ := h1
  obtain ⟨r', η', k1', k2', k3', k4'⟩ := h2
  obtain ⟨ζ, z1, z2, z3, z4⟩ := exists_push (𝒜 := 𝒜) (𝒜' := 𝒜') hc hl ha hu (h := h) (h' := h') hZZ k1 k2 k3 k1' k2' k3'
  refine IsRelated.eq (t := 0) (D₀ := D₁) (𝒱₁ := 𝒱') (𝓁 := 𝓁') ho hs' hZ' hol' ht' e1 e2 l1 l2 (w₁ := w) ⟨0, isRelatedBy_of_values rfl fun y _ => ?_⟩ ⟨r' - r, ζ, z1, z2, z3, fun y' hy' => ?_⟩
  · rw [map_zero, Pi.zero_apply, zero_smul, sub_zero, add_zero]
  · obtain ⟨y, rfl⟩ : ∃ y, e.φ y = y' := e.φ.surjective y'
    have hy : y ∉ W.pts := fun h => hy' ((hc.pts y).1 h)
    have e1 : tanG e 𝒜 𝒜' u' y (𝓁.shiftF ι r' y) = 𝓁'.shiftF ι' r' (e.φ y) := (tanG_one 𝒜 𝒜' y _).trans (Prod.ext (congrArg r' (hfl y).symm) rfl)
    have e2 : tanG e 𝒜 𝒜' u' y (𝓁.shiftF ι r y) = 𝓁'.shiftF ι' r (e.φ y) := (tanG_one 𝒜 𝒜' y _).trans (Prod.ext (congrArg r (hfl y).symm) rfl)
    rw [k4 y hy, k4' y hy, z4 y hy, zero_smul, zero_smul, zero_smul, sub_zero, sub_zero, sub_zero, map_sub (𝓁'.shiftF ι'), Pi.sub_apply, map_add, map_add, map_add, map_add, e1, e2]
    abel

end General

/-! ## Surfaces with one floor -/

section Fin

variable (𝒜 : Ambient J Φ) (𝒜' : Ambient J Φ')
  {X Y : NodedSurface} (e : X.Iso Y) {W : EndSystem X} {W' : EndSystem Y} (hc : CompatOn e W W') {a : X.S → ℝ} {u : X.S → Q} {a' : Y.S → ℝ} {u' : Y.S → Q} {c : X.S → ℝ}
  (hl : IsLocallyConstant c) (ha : ∀ y ∉ W.pts, a y = a' (e.φ y) + c y) (hu : ∀ y ∉ W.pts, u y = u' (e.φ y)) (h : W.IsSmoothCylMap J.Jtilde a u) (h' : W'.IsSmoothCylMap J.Jtilde a' u') [Fintype W.Γ] [Fintype W'.Γ]
  (D₀ : PunctChoice W J a u) (D₁ : PunctChoice W' J a' u') {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) {k k' : ℕ} [IsEmpty (Fin k)] [IsEmpty (Fin k')]
  [Nonempty X.S] [Nonempty Y.S] {Z₀ Z : Set X.S} {Z₀' Z' : Set Y.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
  (𝒱 : DomainVar X.j Z V) (𝒱' : DomainVar Y.j Z' V') {𝓁 : FloorLevels W (Fin (k + 1))} {𝓁' : FloorLevels W' (Fin (k' + 1))} {P P' : Type} [Fintype P] [Fintype P']
  {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)] [∀ p, CompleteSpace (N' p)]
  (𝒦 : PointCon 𝓁 ι P N) (𝒦' : PointCon 𝓁' ι' P' N') (hW : W.pts ⊆ Z) (hW' : W'.pts ⊆ Z') (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ' a' u')
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] (c₁ : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁) (c₂ : ConstraintCut (𝒦'.conV 𝒜' h' D₁ hℓ m V') X₂)
  [DecidableEq W.Γ] [DecidableEq W'.Γ] {𝒪 : OrbitData W J a u} {𝒪' : OrbitData W' J a' u'} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hU : 𝒪.Uses 𝔉 m) (hU' : 𝒪'.Uses 𝔉 m)

include hc hl ha hu ht ht' hU' in
/-- `exists_iso_relatedAlong` for one floor. -/
theorem exists_iso_relatedAlong_fin (hcyl : ∀ y, e.φ y ∈ 𝓁'.cyl ↔ y ∈ 𝓁.cyl) (hs : 𝒱.SplitsOff 𝓁.cyl) (hs' : 𝒱'.SplitsOff 𝓁'.cyl) (hZ₀ : Z₀.Finite) (hWZ : W.pts ⊆ Z₀) (hZZ : e.φ ⁻¹' Z₀' = Z₀)
    (hZ : Z = Z₀ ∪ range 𝒦.pt) (hZ' : Z' = Z₀' ∪ range 𝒦'.pt) (hP : ∀ p, 𝒦.pt p ∉ Z₀) (hP' : ∀ p, 𝒦'.pt p ∉ Z₀') (hol : holFields X.j Z = ⊥) (hol' : holFields Y.j Z' = ⊥)
    {l : List W.Γ} (hn : l.Nodup) (hn' : ∀ x, x ∈ l) {l' : List W'.Γ} (e₁ : l' = l.map (along_map hc 𝒜 hl ha hu h h').pt) (hm : l'.Nodup) (hm' : ∀ x, x ∈ l') :
    ∃ M : LinearMap.ker (cutLevel c₁ (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] Fin (k + 1) → ℝ) ≃L[ℝ] LinearMap.ker (cutLevel c₂ (𝓁'.lev m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ) : X₂ →ₗ[ℝ] Fin (k' + 1) → ℝ),
      ∀ x, IsRelatedAlong 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' 𝓁 (c₁.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c₁).incl x)) (c₂.incl ((floorSplit 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m 𝒱' 𝒦' hW' c₂).incl (M x))) 0 := by
  have key : ∀ k : ℕ, IsEmpty (Fin k) → k = 0 := fun k hk => by by_contra h0; exact hk.false ⟨0, Nat.pos_of_ne_zero h0⟩
  obtain rfl : k = k' := (key k inferInstance).trans (key k' inferInstance).symm
  have := uniqueFloor k
  exact exists_iso_relatedAlong 𝒜 𝒜' e hc hl ha hu h h' D₀ D₁ hℓ m 𝒱 𝒱' 𝒦 𝒦' hW hW' ht ht' c₁ c₂ (𝒪 := 𝒪) hU' (oneFloorOr k) (fun _ => Subsingleton.elim _ _) hcyl hs hs' hZ₀ hWZ hZZ hZ hZ' hP hP' hol hol' hn hn' e₁ hm hm'

variable {𝒜 𝒜' e h h' D₀ D₁ hℓ m 𝒱 𝒱' 𝒦'}

include hc hl ha hu in
/-- `IsRelatedAlong.exists_of_values` for one floor. -/
theorem exists_of_values_fin (𝓁' : FloorLevels W' (Fin (k' + 1))) (hZZ : e.φ ⁻¹' Z₀' = Z₀) (hW : W'.pts ⊆ Z₀') (hW' : W'.pts ⊆ Z') {w₁ : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w : V' × Dom (W'.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜' h') hℓ}
    (hw : IsRelatedAlong 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' 𝓁 w₁ w 0) (v' : V') (r' : ℝ) {η' : X.S → E2} (h1' : SmoothVectorField η') (h2' : ∀ x ∈ Z₀, η' x = 0) (h3' : IsDbar X.j η' ((Complex.I / 2) • (𝒱.A w₁.1 - (isoHol e).pullΩ (𝒱'.A v'))).val) :
    ∃ w' : V' × Dom (W'.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜' h') hℓ, w'.1 = v' ∧ ∀ y ∉ W.pts, fullEv m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (e.φ y) w'.2 =
      tanG e 𝒜 𝒜' u' y (fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w₁.2 + (tanField Φ a u η' y + (r', 0))) := by
  have key : ∀ k : ℕ, IsEmpty (Fin k) → k = 0 := fun k hk => by by_contra h0; exact hk.false ⟨0, Nat.pos_of_ne_zero h0⟩
  obtain rfl : k = k' := (key k inferInstance).trans (key k' inferInstance).symm
  have := uniqueFloor k
  exact hw.exists_of_values hc hl ha hu (𝓁' := 𝓁') hZZ hW hW' (fun _ => Subsingleton.elim _ _) v' (fun _ => r') h1' h2' h3'

include hc hl ha hu in
/-- `IsRelatedAlong.eq` for one floor. -/
theorem IsRelatedAlong.eq_fin (ho : HasOrbitEnds W' J a' u') (hs' : 𝒱'.SplitsOff 𝓁'.cyl) (hZZ : e.φ ⁻¹' Z₀' = Z₀) (hZ' : Z' = Z₀' ∪ range 𝒦'.pt) (hol' : holFields Y.j Z' = ⊥) (ht' : 𝒦'.IsTransversal Φ' a' u')
    {w₁ : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w w' : V' × Dom (W'.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜' h') hℓ} (e1 : 𝒦'.conV 𝒜' h' D₁ hℓ m V' w = 0) (e2 : 𝒦'.conV 𝒜' h' D₁ hℓ m V' w' = 0)
    (l1 : 𝓁'.lev m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ w.2 = 0) (l2 : 𝓁'.lev m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ w'.2 = 0)
    (h1 : IsRelatedAlong 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' 𝓁 w₁ w 0) (h2 : IsRelatedAlong 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' 𝓁 w₁ w' 0) : w = w' := by
  have key : ∀ k : ℕ, IsEmpty (Fin k) → k = 0 := fun k hk => by by_contra h0; exact hk.false ⟨0, Nat.pos_of_ne_zero h0⟩
  obtain rfl : k = k' := (key k inferInstance).trans (key k' inferInstance).symm
  have := uniqueFloor k
  exact IsRelatedAlong.eq hc hl ha hu ho hs' hZZ (fun _ => Subsingleton.elim _ _) hZ' hol' ht' e1 e2 l1 l2 h1 h2

end Fin

end SFT
