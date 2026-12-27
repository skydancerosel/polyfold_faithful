import SFT.Orientation.FloorTransit

/-!
# The orientation of the operator of a floor is natural

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4 and Lecture 11.1.

The orientation of the operator of a floor (`floorSecOr`) is made from an orientation of the operator `D` on the sections which decay at the punctures, in four steps: the constants at the punctures, the variations of `j` and the constraints, the levels. Here two floors on two surfaces are
considered, with isomorphisms of the domains and of the targets of the operators which intertwine the operators up to compact operators. The target may change.

* `constrOr_carry`: the step with the constraints, for isomorphisms of all the spaces.
* `levelOr_carry`: the step with the levels.
* **`floorSecOr_carry`**: all steps. The isomorphism on the sections with constants is `(c, s) ↦ (γ c, S s + L c)`, with `γ` complex linear; it respects the constraints, the levels and the shifts of the floors. The columns do not matter.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

/-! ## 1. The steps -/

namespace SFT.Orientation

section Carry

variable {E E' F F' V V' N N' X X' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N'] [CompleteSpace N']
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
  {e : (V × E) →L[ℝ] N} {e' : (V' × E') →L[ℝ] N'} (c : ConstraintCut e X) (c' : ConstraintCut e' X') {D : FredholmOp E F} {D' : FredholmOp E' F'} (T : E ≃L[ℝ] E') {Γ : F ≃L[ℝ] F'} (δ : V ≃L[ℝ] V') (η : N ≃L[ℝ] N')

theorem near_congr₂ {A A' : E ≃L[ℝ] E'} {Γ Γ' : F ≃L[ℝ] F'} (h : Near A Γ D D') (hA : ∀ v, A v = A' v) (hΓ : ∀ v, Γ v = Γ' v) : Near A' Γ' D D' := by
  obtain rfl : A = A' := ContinuousLinearEquiv.ext (funext hA)
  obtain rfl : Γ = Γ' := ContinuousLinearEquiv.ext (funext hΓ)
  exact h

/-- The description of `ker e'` by the space `X` of `ker e`. -/
def carryCut (he : ∀ w : V × E, e' (δ w.1, T w.2) = η (e w)) : ConstraintCut e' X where
  toE := (δ.prodCongr T).symm.trans (c.toE.trans (η.prodCongr (ContinuousLinearEquiv.refl ℝ X)))
  fst_eq w := by
    change η (c.toE (δ.symm w.1, T.symm w.2)).1 = e' w
    rw [c.fst_eq, ← he]
    exact congrArg e' (Prod.ext (δ.apply_symm_apply w.1) (T.apply_symm_apply w.2))

/-- **The isomorphism `ker e ≃ ker e'`**, `(v, x) ↦ (δ v, T x)`. -/
def carryE (he : ∀ w : V × E, e' (δ w.1, T w.2) = η (e w)) : X ≃L[ℝ] X' := (carryCut c T δ η he).change c'

variable {T δ η}

theorem incl_carryCut (he : ∀ w : V × E, e' (δ w.1, T w.2) = η (e w)) (x : X) : (carryCut c T δ η he).incl x = (δ (c.incl x).1, T (c.incl x).2) := by
  change (δ.prodCongr T) (c.toE.symm (η.symm 0, x)) = _
  rw [map_zero]; rfl

theorem incl_carryE (he : ∀ w : V × E, e' (δ w.1, T w.2) = η (e w)) (x : X) : c'.incl (carryE c c' T δ η he x) = (δ (c.incl x).1, T (c.incl x).2) := by
  rw [carryE, ConstraintCut.incl_change, incl_carryCut]

/-- The isomorphism intertwines the operators up to a compact operator, for arbitrary columns. -/
theorem near_of_incl (hT : Near T Γ D D') (B : V →L[ℝ] F) (B' : V' →L[ℝ] F') {Θ : X ≃L[ℝ] X'} (h : ∀ x, c'.incl (Θ x) = (δ (c.incl x).1, T (c.incl x).2)) : Near Θ Γ (c.op B D) (c'.op B' D') := by
  refine near_of_isCompact ?_
  have h1 : IsCompactOperator ((D'.1 - (conjOp T Γ D).1) ∘L ((T : E →L[ℝ] E') ∘L .snd ℝ V E ∘L c.incl)) := IsCompactOperator.comp_clm hT _
  have h2 : IsCompactOperator ((B' ∘L (δ : V →L[ℝ] V') - (Γ : F →L[ℝ] F') ∘L B) ∘L (.fst ℝ V E ∘L c.incl)) :=
    (isCompactOperator_of_locallyCompactSpace_dom (.fst ℝ V E ∘L c.incl)).clm_comp (B' ∘L (δ : V →L[ℝ] V') - (Γ : F →L[ℝ] F') ∘L B)
  refine (congrArg IsCompactOperator (funext fun x => ?_)).mp (h1.add h2)
  change D'.1 (T (c.incl x).2) - (conjOp T Γ D).1 (T (c.incl x).2) + (B' (δ (c.incl x).1) - Γ (B (c.incl x).1)) = plusOp B' D' (c'.incl (Θ x)) - Γ (plusOp B D (c.incl x))
  rw [h, conjOp_spec, plusOp_apply, plusOp_apply, map_add]; abel

/-- **`constrOr` is natural in all the spaces**, up to compact operators and for arbitrary columns. -/
theorem constrOr_carry (hT : Near T Γ D D') (B : V →L[ℝ] F) (B' : V' →L[ℝ] F') (he : ∀ w : V × E, e' (δ w.1, T w.2) = η (e w)) (κ : Or (zK V)) (ν : Or (zK N)) (o : Or D) :
    glue (near_of_incl c c' hT B B' (incl_carryE c c' he)) (constrOr c B κ ν o) =
      constrOr c' B' (conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) κ) (conjOr η (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv η) ν) (glue hT o) := by
  let c₁ := carryCut c T δ η he
  have n1 : Near (ContinuousLinearEquiv.refl ℝ X) Γ (c.op B D) (c₁.op B' D') := near_of_incl c c₁ hT B B' (incl_carryCut c he)
  have k0 : Near η (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK N) (zK N') := near_of_eq (zK_equiv η)
  have k1 : Near δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK V) (zK V') := near_of_eq (zK_equiv δ)
  have key : glue n1 (constrOr c B κ ν o) = constrOr c₁ B' (conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) κ) (conjOr η (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv η) ν) (glue hT o) := by
    refine (constrOr_eq_of ?_).symm
    rw [← glue_eq_conjOr k0 (zK_equiv η), ← glue_eq_conjOr k1 (zK_equiv δ), ← glue_sum k0 n1 (k0.sum n1), ← glue_sum k1 hT (k1.sum hT), constrOr_spec, glue_glue _ _ ((c.near B D).trans (k0.sum n1)), glue_glue _ _ ((k1.sum hT).trans (c₁.near B' D'))]
    refine glue_congr _ _ (fun w => ?_) (fun _ => rfl) _
    change (η (c.toE w).1, (c.toE w).2) = (η (c.toE (δ.symm (δ w.1), T.symm (T w.2))).1, (c.toE (δ.symm (δ w.1), T.symm (T w.2))).2)
    rw [δ.symm_apply_apply, T.symm_apply_apply]
  have h3 := constrOr_change c₁ c' B' (conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) κ) (conjOr η (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv η) ν) (glue hT o)
  have n2 : Near (c₁.change c') (ContinuousLinearEquiv.refl ℝ F') (c₁.op B' D') (c'.op B' D') := near_of_eq (c₁.change_op c' B' D')
  rw [← h3, ← key, ← glue_eq_conjOr n2, glue_glue n1 n2 (n1.trans n2)]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

end Carry

section Levels

variable {F F' W X X' L L' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']
  {T : FredholmOp X F} {T' : FredholmOp X' F'} (d : ShiftSplit T W L) (d' : ShiftSplit T' W L') (φ : X ≃L[ℝ] X') (Γ : F ≃L[ℝ] F')

/-- The splitting `d'` as a splitting for the operator `Γ⁻¹ T'`. -/
def ShiftSplit.back : ShiftSplit (conjOp (ContinuousLinearEquiv.refl ℝ X') Γ.symm T') W L' where
  toE := d'.toE
  zero w := (congrArg Γ.symm (d'.zero w)).trans (map_zero _)

variable (h : Near φ Γ T T')

/-- **The orientation on the slice is natural**; the target of the operators may change. -/
theorem levelOr_carry (hs : ∀ w, φ (d.shift w) = d'.shift w) :
    ∃ (Θ : L ≃L[ℝ] L') (hN : Near Θ Γ d.op d'.op), (∀ y, Θ y = (d'.toE (φ (d.incl y))).2) ∧ ∀ (τ : Or (zK W)) (r : Or T), glue hN (levelOr d τ r) = levelOr d' τ (glue h r) := by
  let d₁ := d'.back Γ
  -- from `Γ⁻¹ T'` to `T'`
  have e1 : ∀ v, T'.1 (ContinuousLinearEquiv.refl ℝ X' v) = Γ ((conjOp (ContinuousLinearEquiv.refl ℝ X') Γ.symm T').1 v) := fun v => (Γ.apply_symm_apply _).symm
  have e2 : ∀ v, d'.op.1 (ContinuousLinearEquiv.refl ℝ L' v) = Γ (d₁.op.1 v) := fun v => (Γ.apply_symm_apply _).symm
  have e3 : ∀ v, (prodOp (zK W) d'.op).1 ((ContinuousLinearEquiv.refl ℝ W).prodCongr (ContinuousLinearEquiv.refl ℝ L') v) = (ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr Γ ((prodOp (zK W) d₁.op).1 v) := fun v => Prod.ext rfl (e2 v.2)
  have h1 : ∀ (τ : Or (zK W)) r, conjOr (ContinuousLinearEquiv.refl ℝ L') Γ e2 (levelOr d₁ τ r) = levelOr d' τ (conjOr (ContinuousLinearEquiv.refl ℝ X') Γ e1 r) := fun τ r => by
    refine (levelOr_eq_of ?_).symm
    have s1 := conj_sumRay _ _ (zK_equiv (ContinuousLinearEquiv.refl ℝ W)) _ _ e2 e3 τ (levelOr d₁ τ r)
    rw [conjOr_refl] at s1
    have e4 : ∀ v, (prodOp (zK W) d'.op).1 (d'.toE v) = (Γ.trans (punitE F')) ((conjOp (ContinuousLinearEquiv.refl ℝ X') Γ.symm T').1 v) := fun v => (d'.intertwines v).trans (congrArg (punitE F') (e1 v))
    rw [← s1, levelOr_spec, conjOr_conjOr_congr d₁.intertwines e3 e4 (fun _ => rfl) (fun _ => rfl), conjOr_conjOr_congr e1 d'.intertwines e4 (fun _ => rfl) (fun _ => rfl)]
  -- from `T` to `Γ⁻¹ T'`
  have n1 : Near φ (ContinuousLinearEquiv.refl ℝ F) T (conjOp (ContinuousLinearEquiv.refl ℝ X') Γ.symm T') :=
    near_congr₂ (h.trans (near_of_eq (conjOp_spec (ContinuousLinearEquiv.refl ℝ X') Γ.symm T'))) (fun _ => rfl) fun v => Γ.symm_apply_apply v
  have h2 := levelOr_near d d₁ φ n1 hs
  have m1 := near_trans d d₁ φ n1 hs
  have m2 : Near (ContinuousLinearEquiv.refl ℝ L') Γ d₁.op d'.op := near_of_eq e2
  have hN : Near (d.trans d₁ φ hs) Γ d.op d'.op := near_congr₂ (m1.trans m2) (fun _ => rfl) fun _ => rfl
  refine ⟨d.trans d₁ φ hs, hN, fun y => rfl, fun τ r => ?_⟩
  have n2 : Near (ContinuousLinearEquiv.refl ℝ X') Γ (conjOp (ContinuousLinearEquiv.refl ℝ X') Γ.symm T') T' := near_of_eq e1
  have e5 : glue h r = conjOr (ContinuousLinearEquiv.refl ℝ X') Γ e1 (glue n1 r) := by
    rw [← glue_eq_conjOr n2 e1, glue_glue n1 n2 (n1.trans n2)]
    exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _
  rw [e5, ← h1, ← h2, ← glue_eq_conjOr m2 e2, glue_glue m1 m2 (m1.trans m2)]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

end Levels

end SFT.Orientation

/-! ## 2. Floors -/

namespace SFT

section Cut

open Orientation

variable {E E' F F' V V' N N' X X' L₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N'] [CompleteSpace N']
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup L₀] [NormedSpace ℝ L₀] [FiniteDimensional ℝ L₀] [CompleteSpace L₀]
  {e : (V × E) →L[ℝ] N} {e' : (V' × E') →L[ℝ] N'} (c : ConstraintCut e X) (c' : ConstraintCut e' X') {D : FredholmOp E F} {D' : FredholmOp E' F'} {T : E ≃L[ℝ] E'} {Γ : F ≃L[ℝ] F'} {δ : V ≃L[ℝ] V'} {η : N ≃L[ℝ] N'}

/-- **The step with the constraints and the step with the levels**, for isomorphisms of all the spaces which respect the constraints, the levels `l` and the shifts `s`. -/
theorem cutLevelOr_carry (hT : Orientation.Near T Γ D D') (B : V →L[ℝ] F) (B' : V' →L[ℝ] F') (he : ∀ w : V × E, e' (δ w.1, T w.2) = η (e w)) {s : L₀ →L[ℝ] E} {l : E →L[ℝ] L₀} {s' : L₀ →L[ℝ] E'} {l' : E' →L[ℝ] L₀}
    (a1 : ∀ w, D.1 (s w) = 0) (a2 : ∀ w, l (s w) = w) (a3 : ∀ w, e (0, s w) = 0) (b1 : ∀ w, D'.1 (s' w) = 0) (b2 : ∀ w, l' (s' w) = w) (b3 : ∀ w, e' (0, s' w) = 0) (hs : ∀ w, T (s w) = s' w) (hl : ∀ x, l' (T x) = l x) :
    ∃ (Θ : LinearMap.ker (cutLevel c l : X →ₗ[ℝ] L₀) ≃L[ℝ] LinearMap.ker (cutLevel c' l' : X' →ₗ[ℝ] L₀)) (hΘ : Orientation.Near Θ Γ (cutSplit c B s l a1 a2 a3).op (cutSplit c' B' s' l' b1 b2 b3).op),
      (∀ x, c'.incl ((cutSplit c' B' s' l' b1 b2 b3).incl (Θ x)) = (δ (c.incl ((cutSplit c B s l a1 a2 a3).incl x)).1, T (c.incl ((cutSplit c B s l a1 a2 a3).incl x)).2)) ∧
      ∀ (κ : Or (zK V)) (ν : Or (zK N)) (τ : Or (zK L₀)) (o : Or D), glue hΘ (levelOr (cutSplit c B s l a1 a2 a3) τ (constrOr c B κ ν o)) =
        levelOr (cutSplit c' B' s' l' b1 b2 b3) τ (constrOr c' B' (conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) κ) (conjOr η (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv η) ν) (glue hT o)) := by
  let Θ₀ := carryE c c' T δ η he
  have hΘ₀ := incl_carryE c c' he
  have n0 : Orientation.Near Θ₀ Γ (c.op B D) (c'.op B' D') := near_of_incl c c' hT B B' hΘ₀
  let d₁ := cutSplit c B s l a1 a2 a3
  let d₂ := cutSplit c' B' s' l' b1 b2 b3
  have s₁ : ∀ w, c.incl (d₁.shift w) = (0, s w) := fun w => by
    have e : d₁.shift w = cutShift c s w := cutSplit_shift ..
    rw [e]; exact incl_cutShift c s a3 w
  have s₂ : ∀ w, c'.incl (d₂.shift w) = (0, s' w) := fun w => by
    have e : d₂.shift w = cutShift c' s' w := cutSplit_shift ..
    rw [e]; exact incl_cutShift c' s' b3 w
  have hs' : ∀ w, Θ₀ (d₁.shift w) = d₂.shift w := fun w => c'.incl_injective (by
    rw [hΘ₀, s₁, s₂]
    exact Prod.ext (map_zero δ) (hs w))
  obtain ⟨Θ, hΘ, h1, h2⟩ := levelOr_carry d₁ d₂ Θ₀ Γ n0 hs'
  refine ⟨Θ, hΘ, fun x => ?_, fun κ ν τ o => (h2 τ _).trans (congrArg (levelOr d₂ τ) (constrOr_carry c c' hT B B' he κ ν o))⟩
  have e0 : cutLevel c' l' (Θ₀ (d₁.incl x)) = 0 := by
    change l' (c'.incl (Θ₀ (d₁.incl x))).2 = 0
    rw [hΘ₀]
    exact (hl _).trans (congrArg Prod.fst (d₁.toE_incl x))
  have e1 : (d₂.toE (Θ₀ (d₁.incl x))).1 = 0 := e0
  have e2 := d₂.shift_add_incl (Θ₀ (d₁.incl x))
  rw [e1, map_zero, zero_add, ← h1] at e2
  exact (congrArg c'.incl e2).trans (hΘ₀ _)

end Cut

open EndSystem EndSystem.EndBundle Orientation SFT.Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {X : NodedSurface} {W : EndSystem X} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (ho : HasOrbitEnds W J a u) (D₀ : PunctChoice W J a u)
  {Y : NodedSurface} {W' : EndSystem Y} {ι' : Type} [Fintype ι'] [DecidableEq ι'] {Φ' : Q → ι' → ℝ} (𝒜' : Ambient J Φ') {a' : Y.S → ℝ} {u' : Y.S → Q} (h' : W'.IsSmoothCylMap J.Jtilde a' u') [Fintype W'.Γ] (ho' : HasOrbitEnds W' J a' u') (D₁ : PunctChoice W' J a' u')
  {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  {S : (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m ≃L[ℝ] (sec (isMatched_mapBundle 𝒜' h') (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {T : (mapBundle 𝒜 h).sp ℓ hℓ m ≃L[ℝ] (mapBundle 𝒜' h').sp ℓ hℓ m}
  (hN : Orientation.Near S T (floorSec 𝒜 h ho hℓ m) (floorSec 𝒜' h' ho' hℓ m)) (γ : (W.Γ → ℝ × ℝ) ≃L[ℝ] (W'.Γ → ℝ × ℝ)) (L : (W.Γ → ℝ × ℝ) →L[ℝ] (sec (isMatched_mapBundle 𝒜' h') (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)

theorem near_floorMapOp (D : PunctChoice W J a u) : Orientation.Near (ContinuousLinearEquiv.refl ℝ (Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ)) (ContinuousLinearEquiv.refl ℝ _) (colsOp (constCol 𝒜 h ho D hℓ m) (floorSec 𝒜 h ho hℓ m)) (floorMapOp 𝒜 h ho D hℓ m) :=
  near_of_eq (floorMapOp_eq 𝒜 h ho D hℓ m)

include hN in
/-- The isomorphism with the constants intertwines the operators up to a compact operator. -/
theorem near_constCarry : Orientation.Near (triE γ S L : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ ≃L[ℝ] Dom (W'.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜' h') hℓ) T (floorMapOp 𝒜 h ho D₀ hℓ m) (floorMapOp 𝒜' h' ho' D₁ hℓ m) :=
  near_congr₂ (((near_floorMapOp 𝒜 h ho hℓ m D₀).symm.trans (near_cols_tri γ hN L (constCol 𝒜 h ho D₀ hℓ m) (constCol 𝒜' h' ho' D₁ hℓ m))).trans (near_floorMapOp 𝒜' h' ho' hℓ m D₁)) (fun _ => rfl) fun _ => rfl

/-- **The orientation with the constants is natural.** -/
theorem floorConstOr_carry (hγ : ∀ c, γ (constRot D₀ c) = constRot D₁ (γ c)) (o : Or (floorSec 𝒜 h ho hℓ m)) :
    glue (near_constCarry 𝒜 h ho D₀ 𝒜' h' ho' D₁ hℓ m hN γ L) (floorConstOr 𝒜 h ho D₀ hℓ m o) = floorConstOr 𝒜' h' ho' D₁ hℓ m (glue hN o) := by
  have h1 := glue_cols_tri γ hN L (constCol 𝒜 h ho D₀ hℓ m) (constCol 𝒜' h' ho' D₁ hℓ m) (vcx (constRot_sq ho D₀)) o
  rw [conjOr_vcx (constRot_sq ho D₀) (constRot_sq ho' D₁) γ hγ (zK_equiv _)] at h1
  have n1 := near_floorMapOp 𝒜 h ho hℓ m D₀
  have n2 := near_cols_tri γ hN L (constCol 𝒜 h ho D₀ hℓ m) (constCol 𝒜' h' ho' D₁ hℓ m)
  have n3 := near_floorMapOp 𝒜' h' ho' hℓ m D₁
  rw [floorConstOr, floorConstOr, ← h1, ← glue_eq_conjOr n1, ← glue_eq_conjOr n3, glue_glue n1 _ (n1.trans (near_constCarry 𝒜 h ho D₀ 𝒜' h' ho' D₁ hℓ m hN γ L)), glue_glue n2 n3 (n2.trans n3)]
  exact Orientation.glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

variable {Z : Set X.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar X.j Z V) {Z' : Set Y.S} {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
  (𝒱' : DomainVar Y.j Z' V') {I : Type} [Fintype I] [DecidableEq I] {𝓁 : FloorLevels W I} {𝓁' : FloorLevels W' I} {P : Type} [Fintype P]
  {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] (𝒦 : PointCon 𝓁 ι P N) (𝒦' : PointCon 𝓁' ι' P N) (hW : W.pts ⊆ Z) (hW' : W'.pts ⊆ Z') (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ' a' u')
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁) (c' : ConstraintCut (𝒦'.conV 𝒜' h' D₁ hℓ m V') X₂)

/-- **The orientation of the operator of a floor is natural.** `(S, T)` are isomorphisms of the domains and the targets of the operators on the sections which decay at the punctures, `(c, s) ↦ (γ c, S s + L c)` the isomorphism on the sections with constants, `δ : V ≃ V'`. They respect the complex
structures of the constants and of the variations of `j`, the constraints, the levels and the shifts. The columns of the variations do not matter. -/
theorem floorSecOr_carry (hγ : ∀ c, γ (constRot D₀ c) = constRot D₁ (γ c)) (δ : V ≃L[ℝ] V') (hδ : ∀ v, δ (𝒱.rot v) = 𝒱'.rot (δ v)) (hν : 𝒦.conOr ht = 𝒦'.conOr ht')
    (he : ∀ q, 𝒦'.con m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (triE γ S L q) = 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ q)
    (hl : ∀ q, 𝓁'.lev m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (triE γ S L q) = 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ q)
    (hs : ∀ w, triE γ S L (floorShiftMap 𝒜 h D₀ hℓ m 𝓁 w) = floorShiftMap 𝒜' h' D₁ hℓ m 𝓁' w) (τ : Or (Orientation.zK (I → ℝ))) :
    ∃ (Θ : LinearMap.ker (cutLevel c (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ) ≃L[ℝ] LinearMap.ker (cutLevel c' (𝓁'.lev m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ) : X₂ →ₗ[ℝ] I → ℝ))
      (hΘ : Orientation.Near Θ T (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).op (floorSplit 𝒜' h' ho' D₁ hℓ m 𝒱' 𝒦' hW' c').op),
      (∀ x, c'.incl ((floorSplit 𝒜' h' ho' D₁ hℓ m 𝒱' 𝒦' hW' c').incl (Θ x)) = (δ (c.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).incl x)).1, triE γ S L (c.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).incl x)).2)) ∧
      ∀ o : Or (floorSec 𝒜 h ho hℓ m), glue hΘ (floorSecOr 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW ht c τ o) = floorSecOr 𝒜' h' ho' D₁ hℓ m 𝒱' 𝒦' hW' ht' c' τ (glue hN o) := by
  have hT := near_constCarry 𝒜 h ho D₀ 𝒜' h' ho' D₁ hℓ m hN γ L
  have he' : ∀ w : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ, 𝒦'.conV 𝒜' h' D₁ hℓ m V' (δ w.1, (triE γ S L : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ ≃L[ℝ] Dom (W'.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜' h') hℓ) w.2) =
      ContinuousLinearEquiv.refl ℝ (∀ p, N p) (𝒦.conV 𝒜 h D₀ hℓ m V w) := fun w => he w.2
  obtain ⟨Θ, hΘ, h1, h2⟩ := cutLevelOr_carry c c' hT (varCol 𝒜 h ho D₀ hℓ m 𝒱 hW) (varCol 𝒜' h' ho' D₁ hℓ m 𝒱' hW') he' (floorOp_shift 𝒜 h ho D₀ hℓ m 𝓁) (lev_floorShift 𝒜 h D₀ hℓ m 𝓁) (conV_shift 𝒜 h D₀ hℓ m 𝒦)
    (floorOp_shift 𝒜' h' ho' D₁ hℓ m 𝓁') (lev_floorShift 𝒜' h' D₁ hℓ m 𝓁') (conV_shift 𝒜' h' D₁ hℓ m 𝒦') hs hl
  refine ⟨Θ, hΘ, h1, fun o => ?_⟩
  have e := h2 (vcx 𝒱.rot_rot) (𝒦.conOr ht) τ (floorConstOr 𝒜 h ho D₀ hℓ m o)
  rw [conjOr_refl, conjOr_vcx 𝒱.rot_rot 𝒱'.rot_rot δ hδ (zK_equiv _), hν, floorConstOr_carry 𝒜 h ho D₀ 𝒜' h' ho' D₁ hℓ m hN γ L hγ] at e
  have e0 : floorSecOr 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW ht c τ o = levelOr (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c) τ (constrOr c (varCol 𝒜 h ho D₀ hℓ m 𝒱 hW) (vcx 𝒱.rot_rot) (𝒦.conOr ht) (floorConstOr 𝒜 h ho D₀ hℓ m o)) := rfl
  rw [e0, hν]
  exact e

end SFT
