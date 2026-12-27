import SFT.Orientation.StabNeck

/-!
# The localization of the comparison to a neck

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3–4.5; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.1. The filled operators on a surface with long necks differ from the operator on the broken surface only in the necks, and there
the operator is the one of a cylinder. This file compares the surface with the cylinder; the two operators act on different spaces.

`T : E → F` is the operator on the surface, `T₀ : E₀ → F₀` the model, `j : E₀ → E`, `j' : F₀ → F` the extension by a cut-off function which is `1` in the neck, and `κ_i = j' κ⁰_i x_i` the change in the neck, `x_i : E → E₀` the restriction to the neck.

* `UnitTr.swap`: for `a : F → F₀` compact and `b : F₀ → F` the operators `1 + b a` and `1 + a b` have the same sign.
* `Stab.unitTr_iff`: the sign of `(T + κ)^♯` against `T^♯` is the sign of `1 + κ G`, `G` the first component of `(T^♯)⁻¹`.
* `LocPert`: the hypotheses for one `i`; **`LocPert.eventually_unitTr`**: if the transport from `T₀^♯` to `(T₀ + κ⁰_i)^♯` takes `1 ⊗ 1*` to `1 ⊗ 1*`, then so does the one from `T^♯` to `(T + κ_i)^♯`, for large `i`.
* **`LocPert.eventually_move_eq_tr`**: then the transport through the stabilized operators is the one along compact perturbations.

The model `T₀` is any Fredholm operator with a stabilization, so the case of a degenerate loop, where `T₀` is not an isomorphism, is included. A direct sum of models gives several necks at the same time.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {E F E₀ F₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace E₀] [CompleteSpace F₀]

/-! ## 1. Sums with an isomorphism -/

/-- An isomorphism can be cancelled in a direct sum. -/
theorem UnitTr.cancel {S S₁ : FredholmOp E F} {S' : FredholmOp E₀ F₀} (h : IsIso S) (h₁ : IsIso S₁) (h' : IsIso S') (k : Cpt S S₁) (u : UnitTr (prodOp S S') (prodOp S₁ S')) : UnitTr S S₁ := by
  obtain ⟨a, a', l, e⟩ := u
  refine ⟨h, h₁, k, ?_⟩
  have e1 := tr_sum k (Cpt.refl S') l (unitOr h) (unitOr h')
  rw [tr_self, sumRay_unitOr h h', e, ← sumRay_unitOr h₁ h'] at e1
  exact (exists_unique_sumRay (unitOr h') (sumRay (unitOr h₁) (unitOr h'))).unique e1.symm rfl

theorem isIso_one : IsIso (oneAdd (0 : F →L[ℝ] F) isCompactOperator_zero) := by
  have : ⇑(oneAdd (0 : F →L[ℝ] F) isCompactOperator_zero).1 = id := funext fun x => add_zero x
  change Function.Bijective _
  rw [this]; exact Function.bijective_id

/-! ## 2. `1 + b a` and `1 + a b` -/

theorem isIso_swap {a : F →L[ℝ] F₀} {b : F₀ →L[ℝ] F} (h1 : IsCompactOperator (b ∘L a)) (h2 : IsCompactOperator (a ∘L b)) (h : IsIso (oneAdd (b ∘L a) h1)) : IsIso (oneAdd (a ∘L b) h2) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    have hy' : y + a (b y) = 0 := hy
    have h3 : (oneAdd (b ∘L a) h1).1 (b y) = 0 := by change b y + b (a (b y)) = 0; rw [← map_add, hy', map_zero]
    have h4 : b y = 0 := (injective_iff_map_eq_zero _).1 h.1 _ h3
    rwa [h4, map_zero, add_zero] at hy'
  · intro y
    obtain ⟨x, hx⟩ := h.2 (b y)
    have hx' : x + b (a x) = b y := hx
    refine ⟨y - a x, ?_⟩
    change y - a x + a (b (y - a x)) = y
    rw [map_sub, ← hx', add_sub_cancel_right]; abel

/-- The path from `(1 + b a) ⊕ 1` to `1 ⊕ (1 + a b)`. -/
def swapL (a : F →L[ℝ] F₀) (b : F₀ →L[ℝ] F) (t : ℝ) : F × F₀ →L[ℝ] F × F₀ :=
  (1 - t) • (ContinuousLinearMap.inl ℝ F F₀ ∘L (b ∘L a) ∘L (ContinuousLinearMap.fst ℝ F F₀ + b ∘L ContinuousLinearMap.snd ℝ F F₀)) +
    (t • (ContinuousLinearMap.inr ℝ F F₀ ∘L (a ∘L b) ∘L ContinuousLinearMap.snd ℝ F F₀) -
      (t * (1 - t)) • (ContinuousLinearMap.inr ℝ F F₀ ∘L (a ∘L b ∘L a) ∘L (ContinuousLinearMap.fst ℝ F F₀ + b ∘L ContinuousLinearMap.snd ℝ F F₀)))

theorem swapL_apply (a : F →L[ℝ] F₀) (b : F₀ →L[ℝ] F) (t : ℝ) (v : F × F₀) :
    swapL a b t v = ((1 - t) • b (a (v.1 + b v.2)), t • a (b v.2) - (t * (1 - t)) • a (b (a (v.1 + b v.2)))) := by
  refine Prod.ext ?_ ?_
  · change (1 - t) • b (a (v.1 + b v.2)) + (t • (0 : F) - (t * (1 - t)) • (0 : F)) = _
    rw [smul_zero, smul_zero, sub_zero, add_zero]
  · change (1 - t) • (0 : F₀) + (t • a (b v.2) - (t * (1 - t)) • a (b (a (v.1 + b v.2)))) = _
    rw [smul_zero, zero_add]

theorem isCompact_swapL {a : F →L[ℝ] F₀} (ha : IsCompactOperator a) (b : F₀ →L[ℝ] F) (t : ℝ) : IsCompactOperator (swapL a b t) := by
  have k1 : IsCompactOperator (ContinuousLinearMap.inl ℝ F F₀ ∘L (b ∘L a) ∘L (ContinuousLinearMap.fst ℝ F F₀ + b ∘L ContinuousLinearMap.snd ℝ F F₀)) := (((ha.clm_comp b).comp_clm (ContinuousLinearMap.fst ℝ F F₀ + b ∘L ContinuousLinearMap.snd ℝ F F₀)).clm_comp (ContinuousLinearMap.inl ℝ F F₀) :)
  have k2 : IsCompactOperator (ContinuousLinearMap.inr ℝ F F₀ ∘L (a ∘L b) ∘L ContinuousLinearMap.snd ℝ F F₀) := (((ha.comp_clm b).comp_clm (ContinuousLinearMap.snd ℝ F F₀)).clm_comp (ContinuousLinearMap.inr ℝ F F₀) :)
  have k3 : IsCompactOperator (ContinuousLinearMap.inr ℝ F F₀ ∘L (a ∘L b ∘L a) ∘L (ContinuousLinearMap.fst ℝ F F₀ + b ∘L ContinuousLinearMap.snd ℝ F F₀)) := (((ha.comp_clm (b ∘L a)).comp_clm (ContinuousLinearMap.fst ℝ F F₀ + b ∘L ContinuousLinearMap.snd ℝ F F₀)).clm_comp (ContinuousLinearMap.inr ℝ F F₀) :)
  exact (k1.smul (1 - t)).add ((k2.smul t).sub (k3.smul (t * (1 - t))))

theorem continuous_swapL (a : F →L[ℝ] F₀) (b : F₀ →L[ℝ] F) : Continuous fun t : I => swapL a b (t : ℝ) := by
  have c : Continuous fun t : I => (t : ℝ) := continuous_subtype_val
  exact ((continuous_const.sub c).smul continuous_const).add ((c.smul continuous_const).sub ((c.mul (continuous_const.sub c)).smul continuous_const))

theorem isIso_swapL {a : F →L[ℝ] F₀} (ha : IsCompactOperator a) (b : F₀ →L[ℝ] F) (h : IsIso (oneAdd (b ∘L a) (ha.clm_comp b))) (t : ℝ) : IsIso (oneAdd (swapL a b t) (isCompact_swapL ha b t)) := by
  have hv : ∀ v : F × F₀, (oneAdd (swapL a b t) (isCompact_swapL ha b t)).1 v = (v.1 + (1 - t) • b (a (v.1 + b v.2)), v.2 + (t • a (b v.2) - (t * (1 - t)) • a (b (a (v.1 + b v.2))))) := fun v => by
    rw [oneAdd_apply, swapL_apply]; rfl
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun v h0 => ?_
    have h0' := (hv v).symm.trans h0
    have e1 : v.1 + (1 - t) • b (a (v.1 + b v.2)) = 0 := congrArg Prod.fst h0'
    have e2 : v.2 + (t • a (b v.2) - (t * (1 - t)) • a (b (a (v.1 + b v.2)))) = 0 := congrArg Prod.snd h0'
    have e3 : (oneAdd (b ∘L a) (ha.clm_comp b)).1 (v.1 + b v.2) = 0 := by
      have e4 := congrArg b e2
      have e5 := congrArg (fun x => t • b (a x)) e1
      simp only [map_add, map_sub, map_smul, map_zero, smul_zero] at e4 e5 e1
      change v.1 + b v.2 + b (a (v.1 + b v.2)) = 0
      simp only [map_add]
      refine Eq.trans ?_ ((congrArg₂ (· + ·) (congrArg₂ (· + ·) e1 e4) e5).trans (by rw [add_zero, add_zero]))
      module
    have e6 : v.1 + b v.2 = 0 := (injective_iff_map_eq_zero _).1 h.1 _ e3
    rw [e6] at e1 e2
    simp only [map_zero, smul_zero, add_zero, sub_zero] at e1 e2
    rw [e1, zero_add] at e6
    rw [e6, map_zero, smul_zero, add_zero] at e2
    exact Prod.ext e1 e2
  · rintro ⟨p, q⟩
    obtain ⟨w, hw⟩ := h.2 (p + b (q + t • a p))
    have hw' : w + b (a w) = p + b (q + t • a p) := hw
    refine ⟨(w - b (q + t • a p - t • a w), q + t • a p - t • a w), (hv _).trans ?_⟩
    have e0 : w - b (q + t • a p - t • a w) + b (q + t • a p - t • a w) = w := sub_add_cancel _ _
    have hb : b (a w) = p + b q + t • b (a p) - w := by rw [eq_sub_iff_add_eq', hw', map_add, map_smul]; abel
    refine Prod.ext ?_ ?_
    · change w - b (q + t • a p - t • a w) + (1 - t) • b (a (w - b (q + t • a p - t • a w) + b (q + t • a p - t • a w))) = p
      rw [e0]; simp only [map_add, map_sub, map_smul]; rw [hb]; module
    · change q + t • a p - t • a w + (t • a (b (q + t • a p - t • a w)) - (t * (1 - t)) • a (b (a (w - b (q + t • a p - t • a w) + b (q + t • a p - t • a w))))) = q
      rw [e0]
      have h3 := congrArg (fun x => t • a x) hb
      simp only [map_add, map_sub, map_smul] at h3 ⊢
      rw [show a (b (a w)) = a p + a (b q) + t • a (b (a p)) - a w from by rw [hb]; simp only [map_add, map_sub, map_smul]]
      module

/-- `(x, y) ↦ (x - b y, y)`. -/
def shear (b : F₀ →L[ℝ] F) : (F × F₀) ≃L[ℝ] (F × F₀) :=
  ContinuousLinearEquiv.equivOfInverse ((ContinuousLinearMap.fst ℝ F F₀ - b ∘L ContinuousLinearMap.snd ℝ F F₀).prod (ContinuousLinearMap.snd ℝ F F₀)) ((ContinuousLinearMap.fst ℝ F F₀ + b ∘L ContinuousLinearMap.snd ℝ F F₀).prod (ContinuousLinearMap.snd ℝ F F₀))
    (fun v => Prod.ext (sub_add_cancel v.1 (b v.2)) rfl) (fun v => Prod.ext (add_sub_cancel_right v.1 (b v.2)) rfl)

theorem shear_apply (b : F₀ →L[ℝ] F) (v : F × F₀) : shear b v = (v.1 - b v.2, v.2) := rfl

/-- **`1 + b a` and `1 + a b` have the same sign**, for a compact `a`. -/
theorem UnitTr.swap_iff {a : F →L[ℝ] F₀} (ha : IsCompactOperator a) (b : F₀ →L[ℝ] F) :
    UnitTr (oneAdd (0 : F →L[ℝ] F) isCompactOperator_zero) (oneAdd (b ∘L a) (ha.clm_comp b)) ↔ UnitTr (oneAdd (0 : F₀ →L[ℝ] F₀) isCompactOperator_zero) (oneAdd (a ∘L b) (ha.comp_clm b)) := by
  -- the two ends of the path
  have key : ∀ (h : IsIso (oneAdd (b ∘L a) (ha.clm_comp b))), UnitTr (oneAdd (swapL a b 0) (isCompact_swapL ha b 0)) (prodOp (oneAdd (0 : F →L[ℝ] F) isCompactOperator_zero) (oneAdd (a ∘L b) (ha.comp_clm b))) := fun h => by
    have u := UnitTr.of_path (fun t : I => oneAdd (swapL a b (t : ℝ)) (isCompact_swapL ha b t)) (Continuous.subtype_mk (continuous_const.add (continuous_swapL a b)) _) (fun t => isIso_swapL ha b h t) (fun t => cpt_oneAdd _ _)
    have e1 : oneAdd (swapL a b ((1 : I) : ℝ)) (isCompact_swapL ha b _) = prodOp (oneAdd (0 : F →L[ℝ] F) isCompactOperator_zero) (oneAdd (a ∘L b) (ha.comp_clm b)) := Subtype.ext (ContinuousLinearMap.ext fun v => by
      change v + swapL a b (1 : ℝ) v = (v.1 + 0, v.2 + a (b v.2))
      rw [swapL_apply]
      refine Prod.ext ?_ ?_
      · change v.1 + (1 - (1 : ℝ)) • _ = _; rw [sub_self, zero_smul]
      · change v.2 + ((1 : ℝ) • _ - ((1 : ℝ) * (1 - 1)) • _) = _; rw [sub_self, mul_zero, zero_smul, sub_zero, one_smul])
    rw [e1] at u; exact u
  have one : ∀ v : F × F₀, (prodOp (oneAdd (0 : F →L[ℝ] F) isCompactOperator_zero) (oneAdd (0 : F₀ →L[ℝ] F₀) isCompactOperator_zero)).1 v = v := fun v => Prod.ext (add_zero _) (add_zero _)
  have cj1 : ∀ v, (prodOp (oneAdd (0 : F →L[ℝ] F) isCompactOperator_zero) (oneAdd (0 : F₀ →L[ℝ] F₀) isCompactOperator_zero)).1 (shear b v) = shear b ((prodOp (oneAdd (0 : F →L[ℝ] F) isCompactOperator_zero) (oneAdd (0 : F₀ →L[ℝ] F₀) isCompactOperator_zero)).1 v) := fun v => by
    rw [one, one]
  have cj2 : ∀ v, (oneAdd (swapL a b 0) (isCompact_swapL ha b 0)).1 (shear b v) = shear b ((prodOp (oneAdd (b ∘L a) (ha.clm_comp b)) (oneAdd (0 : F₀ →L[ℝ] F₀) isCompactOperator_zero)).1 v) := fun v => by
    rw [oneAdd_apply, swapL_apply, shear_apply]
    change (v.1 - b v.2 + (1 - (0 : ℝ)) • b (a (v.1 - b v.2 + b v.2)), v.2 + ((0 : ℝ) • _ - ((0 : ℝ) * (1 - 0)) • _)) = ((v.1 + b (a v.1)) - b (v.2 + 0), v.2 + 0)
    rw [sub_add_cancel, zero_mul, zero_smul, zero_smul, sub_zero, sub_zero, one_smul, add_zero]
    exact Prod.ext (by change v.1 - b v.2 + b (a v.1) = v.1 + b (a v.1) - b v.2; abel) rfl
  have inv : ∀ {S S' : FredholmOp (F × F₀) (F × F₀)}, (∀ v, S'.1 (shear b v) = shear b (S.1 v)) → ∀ v, S.1 ((shear b).symm v) = (shear b).symm (S'.1 v) := fun e v => by
    have := e ((shear b).symm v)
    rw [(shear b).apply_symm_apply] at this
    rw [this, (shear b).symm_apply_apply]
  have k0 : Cpt (oneAdd (0 : F₀ →L[ℝ] F₀) isCompactOperator_zero) (oneAdd (a ∘L b) (ha.comp_clm b)) := cpt_oneAdd _ _
  have k1 : Cpt (oneAdd (0 : F →L[ℝ] F) isCompactOperator_zero) (oneAdd (b ∘L a) (ha.clm_comp b)) := cpt_oneAdd _ _
  have cm : ∀ {S S' : FredholmOp F₀ F₀} (_ : UnitTr (prodOp (oneAdd (0 : F →L[ℝ] F) isCompactOperator_zero) S) (prodOp (oneAdd (0 : F →L[ℝ] F) isCompactOperator_zero) S')), UnitTr (prodOp S (oneAdd (0 : F →L[ℝ] F) isCompactOperator_zero)) (prodOp S' (oneAdd (0 : F →L[ℝ] F) isCompactOperator_zero)) :=
    fun u => u.conj (A := ContinuousLinearEquiv.prodComm ℝ F F₀) (Γ := ContinuousLinearEquiv.prodComm ℝ F F₀) (fun _ => rfl) (fun _ => rfl)
  constructor
  · intro u
    have hi : IsIso (oneAdd (b ∘L a) (ha.clm_comp b)) := u.choose_spec.choose
    have u1 := (u.sum (UnitTr.refl (isIso_one (F := F₀)))).conj (A := shear b) (Γ := shear b) cj1 cj2
    exact UnitTr.cancel isIso_one (isIso_swap (ha.clm_comp b) (ha.comp_clm b) hi) isIso_one k0 (cm (u1.trans (key hi)))
  · intro u
    have hi : IsIso (oneAdd (b ∘L a) (ha.clm_comp b)) := isIso_swap (ha.comp_clm b) (ha.clm_comp b) u.choose_spec.choose
    have u1 := ((UnitTr.refl (isIso_one (F := F))).sum u).trans (key hi).symm
    exact UnitTr.cancel isIso_one hi isIso_one k1 (u1.conj (A := (shear b).symm) (Γ := (shear b).symm) (inv cj1) (inv cj2))

/-! ## 3. The sign of a stabilized operator -/

variable {C K C₀ K₀ : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup C₀] [NormedSpace ℝ C₀] [FiniteDimensional ℝ C₀] [NormedAddCommGroup K₀] [NormedSpace ℝ K₀] [FiniteDimensional ℝ K₀]

/-- `(f, k) ↦ (f + X f + t Y k, k)`. -/
def triL (X : F →L[ℝ] F) (Y : K →L[ℝ] F) (t : ℝ) : F × K →L[ℝ] F × K := ContinuousLinearMap.inl ℝ F K ∘L X ∘L ContinuousLinearMap.fst ℝ F K + t • (ContinuousLinearMap.inl ℝ F K ∘L Y ∘L ContinuousLinearMap.snd ℝ F K)

theorem triL_apply (X : F →L[ℝ] F) (Y : K →L[ℝ] F) (t : ℝ) (v : F × K) : triL X Y t v = (X v.1 + t • Y v.2, 0) := Prod.ext rfl (by change (0 : K) + t • (0 : K) = 0; rw [smul_zero, add_zero])

theorem isCompact_triL {X : F →L[ℝ] F} (hX : IsCompactOperator X) (Y : K →L[ℝ] F) (t : ℝ) : IsCompactOperator (triL X Y t) := by
  have k1 : IsCompactOperator (ContinuousLinearMap.inl ℝ F K ∘L X ∘L ContinuousLinearMap.fst ℝ F K) := ((hX.comp_clm (ContinuousLinearMap.fst ℝ F K)).clm_comp (ContinuousLinearMap.inl ℝ F K) :)
  have k2 : IsCompactOperator (ContinuousLinearMap.inl ℝ F K ∘L Y ∘L ContinuousLinearMap.snd ℝ F K) := (((isCompactOperator_of_locallyCompactSpace_rng Y).comp_clm (ContinuousLinearMap.snd ℝ F K)).clm_comp (ContinuousLinearMap.inl ℝ F K) :)
  exact k1.add (k2.smul t)

theorem isIso_triL_iff {X : F →L[ℝ] F} (hX : IsCompactOperator X) (Y : K →L[ℝ] F) (t : ℝ) : IsIso (oneAdd (triL X Y t) (isCompact_triL hX Y t)) ↔ IsIso (oneAdd X hX) := by
  have hv : ∀ v : F × K, (oneAdd (triL X Y t) (isCompact_triL hX Y t)).1 v = (v.1 + X v.1 + t • Y v.2, v.2) := fun v => by
    rw [oneAdd_apply, triL_apply]; exact Prod.ext (add_assoc _ _ _).symm (add_zero _)
  constructor
  · intro h
    refine ⟨fun x y e => ?_, fun f => ?_⟩
    · have e' : x + X x = y + X y := e
      have : (oneAdd (triL X Y t) (isCompact_triL hX Y t)).1 (x, 0) = (oneAdd (triL X Y t) (isCompact_triL hX Y t)).1 (y, 0) := by
        rw [hv, hv]; exact Prod.ext (congrArg (· + t • Y 0) e') rfl
      exact congrArg Prod.fst (h.1 this)
    · obtain ⟨v, e⟩ := h.2 (f, 0)
      have e' := (hv v).symm.trans e
      have e2 : v.2 = 0 := congrArg Prod.snd e'
      have e1 : v.1 + X v.1 + t • Y v.2 = f := congrArg Prod.fst e'
      rw [e2, map_zero, smul_zero, add_zero] at e1
      exact ⟨v.1, e1⟩
  · intro h
    refine ⟨fun v w e => ?_, fun p => ?_⟩
    · have e' := (hv v).symm.trans (e.trans (hv w))
      have e2 : v.2 = w.2 := (Prod.ext_iff.1 e').2
      have e1 : v.1 + X v.1 + t • Y v.2 = w.1 + X w.1 + t • Y w.2 := (Prod.ext_iff.1 e').1
      rw [e2] at e1
      exact Prod.ext (h.1 (add_right_cancel e1)) e2
    · obtain ⟨x, hx⟩ := h.2 (p.1 - t • Y p.2)
      have hx' : x + X x = p.1 - t • Y p.2 := hx
      exact ⟨(x, p.2), (hv _).trans (Prod.ext (by change x + X x + t • Y p.2 = p.1; rw [hx', sub_add_cancel]) rfl)⟩

theorem unitTr_triL {X : F →L[ℝ] F} (hX : IsCompactOperator X) (Y : K →L[ℝ] F) (h : IsIso (oneAdd X hX)) :
    UnitTr (prodOp (oneAdd X hX) (oneAdd (0 : K →L[ℝ] K) isCompactOperator_zero)) (oneAdd (triL X Y 1) (isCompact_triL hX Y 1)) := by
  have u := UnitTr.of_path (fun t : I => oneAdd (triL X Y (t : ℝ)) (isCompact_triL hX Y t)) (Continuous.subtype_mk (continuous_const.add (continuous_const.add (continuous_subtype_val.smul continuous_const))) _)
    (fun t => (isIso_triL_iff hX Y t).2 h) (fun t => cpt_oneAdd _ _)
  have e0 : oneAdd (triL X Y ((0 : I) : ℝ)) (isCompact_triL hX Y _) = prodOp (oneAdd X hX) (oneAdd (0 : K →L[ℝ] K) isCompactOperator_zero) := Subtype.ext (ContinuousLinearMap.ext fun v => by
    change v + triL X Y (0 : ℝ) v = (v.1 + X v.1, v.2 + 0)
    rw [triL_apply, zero_smul, add_zero]; rfl)
  rw [e0] at u; exact u

/-- **The sign of `S^♯` against `T^♯`** for `S = T + κ` is the sign of `1 + κ G`. -/
theorem Stab.unitTr_iff {𝒮 : Stab E F C K} {T S : FredholmOp E F} (h : 𝒮.Good T) {κ : E →L[ℝ] F} (hκ : IsCompactOperator κ) (hS : ∀ e, S.1 e = T.1 e + κ e) :
    UnitTr (𝒮.op T) (𝒮.op S) ↔ UnitTr (oneAdd (0 : F →L[ℝ] F) isCompactOperator_zero) (oneAdd (κ ∘L Stab.G h) (hκ.comp_clm _)) := by
  have hc := hκ.comp_clm (Stab.G h)
  have b1 : ∀ v, (prodOp (oneAdd (0 : F →L[ℝ] F) isCompactOperator_zero) (oneAdd (0 : K →L[ℝ] K) isCompactOperator_zero)).1 (Stab.inv h v) = ContinuousLinearEquiv.refl ℝ (F × K) ((𝒮.op T).1 v) := fun v => Prod.ext (add_zero _) (add_zero _)
  have b2 : ∀ v, (oneAdd (triL (κ ∘L Stab.G h) (κ ∘L Stab.H h) 1) (isCompact_triL hc _ 1)).1 (Stab.inv h v) = ContinuousLinearEquiv.refl ℝ (F × K) ((𝒮.op S).1 v) := fun v => by
    have e := Stab.inv_fst h (Stab.inv h v)
    rw [(Stab.inv h).symm_apply_apply] at e
    rw [oneAdd_apply, triL_apply, one_smul]
    change Stab.inv h v + (κ (Stab.G h (Stab.inv h v).1) + κ (Stab.H h (Stab.inv h v).2), 0) = (𝒮.op S).1 v
    rw [← map_add, ← e, Stab.op_apply, hS]
    refine Prod.ext ?_ (add_zero _)
    change T.1 v.1 + 𝒮.c v.2 + κ v.1 = T.1 v.1 + κ v.1 + 𝒮.c v.2; abel
  have inv : ∀ {S : FredholmOp (E × C) (F × K)} {S' : FredholmOp (F × K) (F × K)}, (∀ v, S'.1 (Stab.inv h v) = ContinuousLinearEquiv.refl ℝ (F × K) (S.1 v)) → ∀ v, S.1 ((Stab.inv h).symm v) = (ContinuousLinearEquiv.refl ℝ (F × K)) (S'.1 v) := fun e v => by
    have := e ((Stab.inv h).symm v)
    rw [(Stab.inv h).apply_symm_apply] at this
    exact this.symm
  constructor
  · intro u
    have u1 := u.conj (A := Stab.inv h) (Γ := ContinuousLinearEquiv.refl ℝ (F × K)) b1 b2
    have hi := (isIso_triL_iff hc (κ ∘L Stab.H h) 1).1 u1.choose_spec.choose
    exact UnitTr.cancel isIso_one hi isIso_one (cpt_oneAdd _ _) (u1.trans (unitTr_triL hc _ hi).symm)
  · intro u
    have hi := u.choose_spec.choose
    exact ((u.sum (UnitTr.refl isIso_one)).trans (unitTr_triL hc (κ ∘L Stab.H h) hi)).conj (A := (Stab.inv h).symm) (Γ := ContinuousLinearEquiv.refl ℝ (F × K)) (inv b1) (inv b2)

/-- The resolvent identity `G_S = G_T - G_T κ G_S`. -/
theorem Stab.G_resolvent {𝒮 : Stab E F C K} {T S : FredholmOp E F} (h : 𝒮.Good T) (h' : 𝒮.Good S) {κ : E →L[ℝ] F} (hS : ∀ e, S.1 e = T.1 e + κ e) (f : F) : Stab.G h' f = Stab.G h f - Stab.G h (κ (Stab.G h' f)) := by
  have e1 := Stab.T_G h' f
  have e2 := Stab.G_T h (Stab.G h' f)
  have e3 : 𝒮.π (Stab.G h' f) = 0 := congrArg Prod.snd ((Stab.inv h').apply_symm_apply (f, 0))
  have e5 : Stab.inv h (Stab.G h' f, Stab.g h' f) = (f - κ (Stab.G h' f), 0) := Prod.ext (by
    change T.1 (Stab.G h' f) + 𝒮.c (Stab.g h' f) = f - κ (Stab.G h' f)
    rw [hS] at e1
    rw [eq_sub_iff_add_eq]
    exact (add_right_comm _ _ _).trans e1) e3
  have e6 := congrArg Prod.fst (congrArg (Stab.inv h).symm e5)
  rw [(Stab.inv h).symm_apply_apply] at e6
  have e7 : ((Stab.inv h).symm (f - κ (Stab.G h' f), 0)).1 = Stab.G h (f - κ (Stab.G h' f)) := rfl
  rw [e7, map_sub] at e6
  exact e6

/-! ## 4. The localization -/

/-- **An operator which is changed in a neck**, compared with a model `T₀` on another space; all bounds are by `M`. -/
structure LocPert (𝒮₀ : Stab E₀ F₀ C₀ K₀) (T : FredholmOp E F) (T₀ : FredholmOp E₀ F₀) (j : E₀ →L[ℝ] E) (j' : F₀ →L[ℝ] F) (M : ℝ) (κ₀ : E₀ →L[ℝ] F₀) (x : E →L[ℝ] E₀) (c : F₀ →L[ℝ] F₀) (S : FredholmOp E F) : Prop where
  isCompact : IsCompactOperator κ₀
  op : ∀ e, S.1 e = T.1 e + j' (κ₀ (x e))
  right : ∀ e, κ₀ (x (j e)) = κ₀ e
  left : ∀ e, c (κ₀ e) = κ₀ e
  norm_κ : ‖κ₀‖ ≤ M
  norm_x : ‖x‖ ≤ M
  norm_c : ‖c‖ ≤ M
  /-- The comparison for the model, and the bound of the inverse in the neck. -/
  unit : ∃ (S₀ : FredholmOp E₀ F₀) (h₀ : 𝒮₀.Good S₀), (∀ e, S₀.1 e = T₀.1 e + κ₀ e) ∧ UnitTr (𝒮₀.op T₀) (𝒮₀.op S₀) ∧ ‖(κ₀ ∘L Stab.G h₀) ∘L c‖ ≤ M

variable {𝒮₀ : Stab E₀ F₀ C₀ K₀} {T : FredholmOp E F} {T₀ : FredholmOp E₀ F₀} {j : E₀ →L[ℝ] E} {j' : F₀ →L[ℝ] F}

theorem LocPert.isCompact' {M : ℝ} {κ₀ : E₀ →L[ℝ] F₀} {x : E →L[ℝ] E₀} {c : F₀ →L[ℝ] F₀} {S : FredholmOp E F} (h : LocPert 𝒮₀ T T₀ j j' M κ₀ x c S) : IsCompactOperator (j' ∘L κ₀ ∘L x) := (h.isCompact.comp_clm x).clm_comp j'

theorem LocPert.cpt {M : ℝ} {κ₀ : E₀ →L[ℝ] F₀} {x : E →L[ℝ] E₀} {c : F₀ →L[ℝ] F₀} {S : FredholmOp E F} (h : LocPert 𝒮₀ T T₀ j j' M κ₀ x c S) : Cpt T S := by
  have : S.1 - T.1 = j' ∘L κ₀ ∘L x := ContinuousLinearMap.ext fun e => by rw [_root_.sub_apply, h.op, add_sub_cancel_left]; rfl
  change IsCompactOperator (S.1 - T.1); rw [this]; exact h.isCompact'

/-- The difference of the inverses in the neck. -/
theorem LocPert.diff {𝒮 : Stab E F C K} (h : 𝒮.Good T) (h₀ : 𝒮₀.Good T₀) (hj : ∀ y, j' (𝒮₀.c y) = 0) {κ₀ : E₀ →L[ℝ] F₀} {x : E →L[ℝ] E₀} {c : F₀ →L[ℝ] F₀} (hr : ∀ e, κ₀ (x (j e)) = κ₀ e) :
    κ₀ ∘L x ∘L Stab.G h ∘L j' ∘L c - κ₀ ∘L Stab.G h₀ ∘L c = -(κ₀ ∘L ((x ∘L Stab.G h ∘L (T.1 ∘L j - j' ∘L T₀.1) ∘L Stab.G h₀ ∘L c) + (x ∘L Stab.H h) ∘L (𝒮.π ∘L j ∘L Stab.G h₀) ∘L c)) := ContinuousLinearMap.ext fun f => by
  change κ₀ (x (Stab.G h (j' (c f)))) - κ₀ (Stab.G h₀ (c f)) = -κ₀ (x (Stab.G h (T.1 (j (Stab.G h₀ (c f))) - j' (T₀.1 (Stab.G h₀ (c f))))) + x (Stab.H h (𝒮.π (j (Stab.G h₀ (c f))))))
  have e1 := Stab.G_T h (j (Stab.G h₀ (c f)))
  have e2 : j' (T₀.1 (Stab.G h₀ (c f))) = j' (c f) := by
    have := congrArg j' (Stab.T_G h₀ (c f))
    rwa [map_add, hj, add_zero] at this
  have q := congrArg (fun z => κ₀ (x z)) e1
  simp only [map_add] at q
  rw [← hr (Stab.G h₀ (c f)), e2, ← q]
  simp only [map_add, map_sub]; abel

/-- **The sign in a neck is the sign of the model.** -/
theorem LocPert.eventually_unitTr {𝒮 : Stab E F C K} (h : 𝒮.Good T) (h₀ : 𝒮₀.Good T₀) (hj : ∀ y, j' (𝒮₀.c y) = 0) {ι : Type*} {l : Filter ι} {M : ℝ} {κ₀ : ι → E₀ →L[ℝ] F₀} {x : ι → E →L[ℝ] E₀} {c : ι → F₀ →L[ℝ] F₀} {S : ι → FredholmOp E F}
    (hN : ∀ᶠ i in l, LocPert 𝒮₀ T T₀ j j' M (κ₀ i) (x i) (c i) (S i)) (hx : ∀ e, Tendsto (fun i => x i e) l (𝓝 0)) (hm : Tendsto (fun i => ‖(T.1 ∘L j - j' ∘L T₀.1) ∘L Stab.G h₀ ∘L c i‖) l (𝓝 0)) :
    ∀ᶠ i in l, UnitTr (𝒮.op T) (𝒮.op (S i)) := by
  set B := 1 + |M|
  have hB : 0 < B := by positivity
  have t1 := tendsto_comp_finite hx (Stab.H h)
  have t3 : Tendsto (fun i => B * (|M| * (|M| * (‖Stab.G h‖ * ‖(T.1 ∘L j - j' ∘L T₀.1) ∘L Stab.G h₀ ∘L c i‖) + ‖x i ∘L Stab.H h‖ * (‖𝒮.π ∘L j ∘L Stab.G h₀‖ * |M|)))) l (𝓝 0) := by
    have := ((((hm.const_mul ‖Stab.G h‖).const_mul |M|).add (t1.mul_const (‖𝒮.π ∘L j ∘L Stab.G h₀‖ * |M|))).const_mul |M|).const_mul B
    simpa using this
  filter_upwards [hN, t3.eventually_lt_const one_pos] with i hi hlt
  obtain ⟨S₀, g₀, s1, s2, s3⟩ := hi.unit
  have a1 : ‖κ₀ i‖ ≤ |M| := hi.norm_κ.trans (le_abs_self M)
  have a2 : ‖x i‖ ≤ |M| := hi.norm_x.trans (le_abs_self M)
  have a3 : ‖c i‖ ≤ |M| := hi.norm_c.trans (le_abs_self M)
  have kc := hi.isCompact
  -- the model
  have u1 := (Stab.unitTr_iff h₀ kc s1).1 s2
  have e1 : c i ∘L (κ₀ i ∘L Stab.G h₀) = κ₀ i ∘L Stab.G h₀ := ContinuousLinearMap.ext fun f => hi.left _
  have u2 : UnitTr (oneAdd (0 : F₀ →L[ℝ] F₀) isCompactOperator_zero) (oneAdd (c i ∘L (κ₀ i ∘L Stab.G h₀)) ((kc.comp_clm _).clm_comp _)) := by
    have : oneAdd (c i ∘L (κ₀ i ∘L Stab.G h₀)) ((kc.comp_clm _).clm_comp _) = oneAdd (κ₀ i ∘L Stab.G h₀) (kc.comp_clm _) := Subtype.ext (congrArg (1 + ·) e1)
    rw [this]; exact u1
  have u3 := (UnitTr.swap_iff (kc.comp_clm (Stab.G h₀)) (c i)).1 u2
  -- the inverse for the model
  let X : F₀ →L[ℝ] F₀ := 1 + (κ₀ i ∘L Stab.G h₀) ∘L c i
  let W : F₀ →L[ℝ] F₀ := 1 - (κ₀ i ∘L Stab.G g₀) ∘L c i
  have w1 : X * W = 1 := ContinuousLinearMap.ext fun f => by
    change f - κ₀ i (Stab.G g₀ (c i f)) + κ₀ i (Stab.G h₀ (c i (f - κ₀ i (Stab.G g₀ (c i f))))) = f
    have r := congrArg (κ₀ i) (Stab.G_resolvent h₀ g₀ s1 (c i f))
    rw [map_sub (c i), hi.left, map_sub (Stab.G h₀), ← Stab.G_resolvent h₀ g₀ s1 (c i f)]; abel
  have w2 : W * X = 1 := by
    have hX : Function.Bijective X := u3.choose_spec.choose
    refine ContinuousLinearMap.ext fun f => hX.1 ?_
    exact DFunLike.congr_fun w1 (X f)
  have hW : ‖W‖ ≤ B := (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le (s3.trans (le_abs_self M)))
  -- the difference
  let D : F₀ →L[ℝ] F₀ := κ₀ i ∘L x i ∘L Stab.G h ∘L j' ∘L c i - κ₀ i ∘L Stab.G h₀ ∘L c i
  have hD : ‖W‖ * ‖D‖ < 1 := by
    refine lt_of_le_of_lt (mul_le_mul hW ?_ (norm_nonneg _) hB.le) hlt
    change ‖κ₀ i ∘L x i ∘L Stab.G h ∘L j' ∘L c i - κ₀ i ∘L Stab.G h₀ ∘L c i‖ ≤ _
    rw [LocPert.diff h h₀ hj hi.right, norm_neg]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul a1 ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) (abs_nonneg M))
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul a2 (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (abs_nonneg M))
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left a3 (norm_nonneg _))) (norm_nonneg _))
  have cD : IsCompactOperator D := (kc.comp_clm (x i ∘L Stab.G h ∘L j' ∘L c i)).sub (kc.comp_clm (Stab.G h₀ ∘L c i))
  have cX : ∀ t : I, IsCompactOperator ((κ₀ i ∘L Stab.G h₀) ∘L c i + (t : ℝ) • D) := fun t => ((kc.comp_clm _).comp_clm _).add (cD.smul (t : ℝ))
  have iso : ∀ t : I, IsIso (oneAdd ((κ₀ i ∘L Stab.G h₀) ∘L c i + (t : ℝ) • D) (cX t)) := fun t => by
    refine isIso_of_isUnit ?_
    have e2 : (oneAdd ((κ₀ i ∘L Stab.G h₀) ∘L c i + (t : ℝ) • D) (cX t)).1 = X * (1 + W * ((t : ℝ) • D)) := by
      rw [mul_add, mul_one, ← mul_assoc, w1, one_mul]; exact (add_assoc _ _ _).symm
    have hn : ‖W * ((t : ℝ) • D)‖ < 1 := by
      refine lt_of_le_of_lt ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg W))) hD
      rw [norm_smul, Real.norm_of_nonneg t.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
    have v1 : IsUnit (1 + W * ((t : ℝ) • D)) := by
      have := (Units.oneSub (-(W * ((t : ℝ) • D))) (by rwa [norm_neg])).isUnit
      rwa [Units.val_oneSub, sub_neg_eq_add] at this
    rw [e2]; exact IsUnit.mul ⟨⟨X, W, w1, w2⟩, rfl⟩ v1
  have u4 := UnitTr.of_path (fun t : I => oneAdd ((κ₀ i ∘L Stab.G h₀) ∘L c i + (t : ℝ) • D) (cX t)) (Continuous.subtype_mk (continuous_const.add (continuous_const.add (continuous_subtype_val.smul continuous_const))) _) iso (fun t => cpt_oneAdd _ _)
  have c4 : IsCompactOperator (κ₀ i ∘L x i ∘L Stab.G h) := kc.comp_clm _
  have b0 : oneAdd ((κ₀ i ∘L Stab.G h₀) ∘L c i + (((0 : I) : ℝ)) • D) (cX 0) = oneAdd ((κ₀ i ∘L Stab.G h₀) ∘L c i) ((kc.comp_clm _).comp_clm _) := Subtype.ext (by
    change 1 + ((κ₀ i ∘L Stab.G h₀) ∘L c i + (0 : ℝ) • D) = 1 + (κ₀ i ∘L Stab.G h₀) ∘L c i; rw [zero_smul, add_zero])
  have b1 : oneAdd ((κ₀ i ∘L Stab.G h₀) ∘L c i + (((1 : I) : ℝ)) • D) (cX 1) = oneAdd ((κ₀ i ∘L x i ∘L Stab.G h) ∘L (j' ∘L c i)) (c4.comp_clm _) := Subtype.ext (by
    change 1 + ((κ₀ i ∘L Stab.G h₀) ∘L c i + (1 : ℝ) • D) = 1 + (κ₀ i ∘L x i ∘L Stab.G h) ∘L (j' ∘L c i)
    rw [one_smul]; exact congrArg (1 + ·) (add_sub_cancel _ _))
  rw [b0, b1] at u4
  -- back to the surface
  have u5 := (UnitTr.swap_iff c4 (j' ∘L c i)).2 (u3.trans u4)
  refine (Stab.unitTr_iff h hi.isCompact' hi.op).2 ?_
  have e3 : (j' ∘L c i) ∘L (κ₀ i ∘L x i ∘L Stab.G h) = (j' ∘L κ₀ i ∘L x i) ∘L Stab.G h := ContinuousLinearMap.ext fun f => congrArg j' (hi.left _)
  have e4 : oneAdd ((j' ∘L c i) ∘L (κ₀ i ∘L x i ∘L Stab.G h)) (c4.clm_comp (j' ∘L c i)) = oneAdd ((j' ∘L κ₀ i ∘L x i) ∘L Stab.G h) (hi.isCompact'.comp_clm _) := Subtype.ext (congrArg (1 + ·) e3)
  rw [e4] at u5; exact u5

/-- **The transport through the stabilized operators is the one along compact perturbations** if this holds for the model in the neck. -/
theorem LocPert.eventually_move_eq_tr {𝒮 : Stab E F C K} (h : 𝒮.Good T) (h₀ : 𝒮₀.Good T₀) (hj : ∀ y, j' (𝒮₀.c y) = 0) {ι : Type*} {l : Filter ι} {M : ℝ} {κ₀ : ι → E₀ →L[ℝ] F₀} {x : ι → E →L[ℝ] E₀} {c : ι → F₀ →L[ℝ] F₀} {S : ι → FredholmOp E F}
    (hN : ∀ᶠ i in l, LocPert 𝒮₀ T T₀ j j' M (κ₀ i) (x i) (c i) (S i)) (hx : ∀ e, Tendsto (fun i => x i e) l (𝓝 0)) (hm : Tendsto (fun i => ‖(T.1 ∘L j - j' ∘L T₀.1) ∘L Stab.G h₀ ∘L c i‖) l (𝓝 0)) :
    ∀ᶠ i in l, ∃ (h' : 𝒮.Good (S i)) (k : Cpt T (S i)), ∀ r, Stab.move h h' r = tr k r := by
  filter_upwards [hN, LocPert.eventually_unitTr h h₀ hj hN hx hm] with i hi u
  exact ⟨u.choose_spec.choose, hi.cpt, fun r => Stab.move_eq_tr hi.cpt u h _ r⟩

end SFT.Orientation
