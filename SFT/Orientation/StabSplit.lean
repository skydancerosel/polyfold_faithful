import SFT.Orientation.StabFamily
import SFT.Orientation.EndExchange
import SFT.Orientation.GlueLaws
import SFT.Orientation.FrameComplex

/-!
# Stabilizations and gluing maps

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.4–6.6; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

A gluing map `(A, Γ)` takes `T` to `S ⊕ Φ`, `Φ` an isomorphism. Let `(c, π)` be data of a stabilization for `T` which the gluing map does not see: `Γ c = (c', 0)` and `π = π' ∘ pr₁ ∘ A`, for instance `c` with values supported off the necks and `π` given by values off the necks. Then the orientation of `S` is determined by the
one of `T` through `(c', π')` alone. So two gluing maps which are different on the necks give the same orientation.

* **`Stab.good_split`**: `(c, π)` stabilizes `T` if and only if `(c', π')` stabilizes `S`.
* **`Stab.read_split`**, `Stab.read_totGlueOr`: `o ↦ o' ⊕ (1 ⊗ 1*)` with the same reading in the two stabilizations.
* **`Stab.read_near`**: the reading does not change under small perturbations of `(c, π)` and of the operator, if the operators differ by a compact one.
* **`Stab.tr_totGlueOr_eq`**: two gluing maps of one operator, with near stabilizations of `S` and `S₁`, give the same orientation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {E F G H G₀ H₀ G₁ H₁ C K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [CompleteSpace G₁] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

namespace Stab

/-! ## 1. Stabilizations which are compatible with a gluing map -/

/-- **The stabilization is not seen by the gluing map**: `Γ c = (c', 0)`, `π = π' ∘ pr₁ ∘ A`. -/
structure Compat (A : E ≃L[ℝ] (G × G₀)) (Γ : F ≃L[ℝ] (H × H₀)) (𝒮 : Stab E F C K) (𝒮' : Stab G H C K) : Prop where
  c_eq : ∀ x, Γ (𝒮.c x) = (𝒮'.c x, 0)
  π_eq : ∀ v, 𝒮.π v = 𝒮'.π (A v).1

variable (C) in
/-- `(v, x) ↦ ((pr₁ A v, x), pr₂ A v)`. -/
def splitE (A : E ≃L[ℝ] (G × G₀)) : (E × C) ≃L[ℝ] ((G × C) × G₀) := (A.prodCongr (ContinuousLinearEquiv.refl ℝ C)).trans (permE G G₀ C)

section Split

variable {A : E ≃L[ℝ] (G × G₀)} {Γ : F ≃L[ℝ] (H × H₀)} {T : FredholmOp E F} {S : FredholmOp G H} {Φ : FredholmOp G₀ H₀} {𝒮 : Stab E F C K} {𝒮' : Stab G H C K}

theorem Compat.intertwines (s : Compat A Γ 𝒮 𝒮') (e : ∀ v, (prodOp S Φ).1 (A v) = Γ (T.1 v)) (w : E × C) : (prodOp (𝒮'.op S) Φ).1 (splitE C A w) = splitE K Γ ((𝒮.op T).1 w) := by
  have h1 : Γ (T.1 w.1 + 𝒮.c w.2) = (S.1 (A w.1).1 + 𝒮'.c w.2, Φ.1 (A w.1).2) := by
    rw [map_add, s.c_eq, ← e]; exact Prod.ext rfl (add_zero _)
  change ((S.1 (A w.1).1 + 𝒮'.c w.2, 𝒮'.π (A w.1).1), Φ.1 (A w.1).2) = (((Γ (T.1 w.1 + 𝒮.c w.2)).1, 𝒮.π w.1), (Γ (T.1 w.1 + 𝒮.c w.2)).2)
  rw [h1, s.π_eq]

/-- **`(c, π)` stabilizes `T` if and only if `(c', π')` stabilizes `S`.** -/
theorem good_split (s : Compat A Γ 𝒮 𝒮') (e : ∀ v, (prodOp S Φ).1 (A v) = Γ (T.1 v)) (hΦ : IsIso Φ) : 𝒮.Good T ↔ 𝒮'.Good S := by
  constructor
  · intro h
    have h1 : IsIso (prodOp (𝒮'.op S) Φ) := h.conj (s.intertwines e)
    exact ⟨fun a b hab => congrArg Prod.fst (h1.1 (show (prodOp (𝒮'.op S) Φ).1 (a, 0) = (prodOp (𝒮'.op S) Φ).1 (b, 0) from Prod.ext hab rfl)), fun y => by
      obtain ⟨w, hw⟩ := h1.2 (y, 0)
      exact ⟨w.1, congrArg Prod.fst hw⟩⟩
  · intro h
    refine IsIso.conj (A := (splitE C A).symm) (Γ := (splitE K Γ).symm) (h.sum hΦ) fun w => (splitE K Γ).injective ?_
    rw [← s.intertwines e, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- **The orientation of `S` read in `(c', π')`** is the one of `T` read in `(c, π)`. There is no sign. -/
theorem read_split (s : Compat A Γ 𝒮 𝒮') (e : ∀ v, (prodOp S Φ).1 (A v) = Γ (T.1 v)) (hΦ : IsIso Φ) (h : 𝒮.Good T) (h' : 𝒮'.Good S) {o : Or T} {o' : Or S} (ho : conjOr A Γ e o = sumRay o' (unitOr hΦ)) : read h' o' = read h o := by
  set q := read h o with hq
  refine read_eq_of h' (sumRay_left_cancel (r₀ := unitOr hΦ) ?_)
  -- the operator without the stabilization
  have e0 : ∀ w, (prodOp (prodOp S (zeroCK C K)) Φ).1 (splitE C A w) = splitE K Γ ((prodOp T (zeroCK C K)).1 w) := fun w => by
    change ((S.1 (A w.1).1, (0 : K)), Φ.1 (A w.1).2) = (((Γ (T.1 w.1)).1, (0 : K)), (Γ (T.1 w.1)).2)
    rw [← e]; rfl
  have e1 : ∀ w, (prodOp (prodOp S Φ) (zeroCK C K)).1 (A.prodCongr (ContinuousLinearEquiv.refl ℝ C) w) = Γ.prodCongr (ContinuousLinearEquiv.refl ℝ K) ((prodOp T (zeroCK C K)).1 w) := fun w => Prod.ext (e w.1) rfl
  have k1 : Cpt (prodOp (prodOp S (zeroCK C K)) Φ) (prodOp (𝒮'.op S) Φ) := (𝒮'.cpt_op S).sum (Cpt.refl Φ)
  have a1 : conjOr (splitE C A) (splitE K Γ) e0 (sumRay o q) = sumRay (sumRay o' q) (unitOr hΦ) := by
    have e2 : ∀ x, (zeroCK C K).1 (ContinuousLinearEquiv.refl ℝ C x) = ContinuousLinearEquiv.refl ℝ K ((zeroCK C K).1 x) := fun _ => rfl
    have b1 := conj_sumRay A Γ e (ContinuousLinearEquiv.refl ℝ C) (ContinuousLinearEquiv.refl ℝ K) (S' := zeroCK C K) e2 e1 o q
    rw [ho, conjOr_refl e2] at b1
    have b2 := conjOr_perm (T := S) (S := Φ) (R := zeroCK C K) (fun _ => rfl) o' (unitOr hΦ) q
    rw [hΦ.par, Nat.zero_mul, sgn_of_even Even.zero, ← b1] at b2
    exact (conjOr_conjOr _ _ e1 _ _ (fun _ => rfl) e0 _).symm.trans b2
  have a2 := tr_conj (splitE C A) (splitE K Γ) e0 (s.intertwines e) (𝒮.cpt_op T) k1 (sumRay o q)
  rw [a1, hq, read_spec, conjOr_unitOr h (h'.sum hΦ), ← sumRay_unitOr h' hΦ, tr_sum (𝒮'.cpt_op S) (Cpt.refl Φ), tr_self] at a2
  exact a2

/-- The same for the orientation given by the gluing map. -/
theorem read_totGlueOr (s : Compat A Γ 𝒮 𝒮') (e : ∀ v, (prodOp S Φ).1 (A v) = Γ (T.1 v)) (hΦ : IsIso Φ) (h : 𝒮.Good T) (h' : 𝒮'.Good S) (o : Or T) : read h' (totGlueOr (near_of_eq e) hΦ o) = read h o :=
  read_split s e hΦ h h' (by rw [sumRay_totGlueOr, glue_eq_conjOr _ e])

end Split

/-! ## 2. Small perturbations -/

section Small

variable {T S : FredholmOp E F} {𝒮 𝒮₁ : Stab E F C K}

/-- **The reading does not change under a small perturbation**: `S - T` is compact, and `S^♯`, for `(c₁, π₁)`, is near to `T^♯`, for `(c, π)`. -/
theorem read_near (k : Cpt T S) (h : 𝒮.Good T) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ w, ‖w‖ ≤ M * ‖(𝒮.op T).1 w‖) (hn : ‖(𝒮₁.op S).1 - (𝒮.op T).1‖ * M < 1) : ∃ h₁ : 𝒮₁.Good S, ∀ o, read h₁ (tr k o) = read h o := by
  let U : (E × C) ≃L[ℝ] (F × K) := ContinuousLinearEquiv.ofBijective (𝒮.op T).1 (LinearMap.ker_eq_bot.2 h.1) (LinearMap.range_eq_top.2 h.2)
  have hU : (U : (E × C) →L[ℝ] (F × K)) = (𝒮.op T).1 := ContinuousLinearMap.ext fun _ => rfl
  have h1 : ‖(U.symm : (F × K) →L[ℝ] (E × C))‖ ≤ M := ContinuousLinearMap.opNorm_le_bound _ hM0 fun y => by
    have := hM (U.symm y)
    rwa [← hU, ContinuousLinearEquiv.coe_coe, U.apply_symm_apply] at this
  obtain ⟨a, a1, a2, a3⟩ := exists_segE U (𝒮₁.op S).1 (lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (hU ▸ hn))
  have kU : Cpt (𝒮.op T) (𝒮₁.op S) := (𝒮.cpt_op T).symm.trans ((k.sum (Cpt.refl (zeroCK C K))).trans (𝒮₁.cpt_op S))
  have b1 : ∀ (t : I), ((a t : (E × C) ≃L[ℝ] (F × K)) : (E × C) →L[ℝ] (F × K)) = (𝒮.op T).1 + (t : ℝ) • ((𝒮₁.op S).1 - (𝒮.op T).1) := fun t => by
    rw [← hU]; exact ContinuousLinearMap.ext fun v => a1 t v
  let P : I → FredholmOp (E × C) (F × K) := fun t => ⟨(𝒮.op T).1 + (t : ℝ) • ((𝒮₁.op S).1 - (𝒮.op T).1), isFredholm_add_isCompactOperator (𝒮.op T).2 (IsCompactOperator.smul (show IsCompactOperator _ from kU) (t : ℝ))⟩
  have p0 : P 0 = 𝒮.op T := Subtype.ext (by change _ + (0 : ℝ) • _ = _; rw [zero_smul, add_zero])
  have p1 : P 1 = 𝒮₁.op S := Subtype.ext (by change _ + (1 : ℝ) • _ = _; rw [one_smul, add_sub_cancel])
  have u : UnitTr (P 0) (P 1) := by
    refine UnitTr.of_path P (Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.smul continuous_const)) _) (fun t => ?_) fun t => ?_
    · change Function.Bijective ⇑((𝒮.op T).1 + (t : ℝ) • ((𝒮₁.op S).1 - (𝒮.op T).1))
      rw [← b1]; exact (a t).bijective
    · rw [p0]
      have h3 : (P t).1 - (𝒮.op T).1 = (t : ℝ) • ((𝒮₁.op S).1 - (𝒮.op T).1) := add_sub_cancel_left _ _
      unfold Cpt; rw [h3]; exact IsCompactOperator.smul (show IsCompactOperator _ from kU) (t : ℝ)
  rw [p0, p1] at u
  obtain ⟨u1, u2, u3, u4⟩ := u
  refine ⟨u2, fun o => read_eq_of u2 ?_⟩
  have k0 := Cpt.refl (zeroCK C K)
  have e1 := tr_sum k k0 (k.sum k0) o (read h o)
  rw [tr_self] at e1
  have e2 := tr_trans (𝒮.cpt_op T) u3 ((𝒮.cpt_op T).trans u3) (sumRay o (read h o))
  have e3 := tr_trans (k.sum k0) (𝒮₁.cpt_op S) ((𝒮.cpt_op T).trans u3) (sumRay o (read h o))
  rw [← e1, e3, ← e2, read_spec h o]
  exact u4

end Small

/-! ## 3. Two gluing maps -/

section Two

variable {A : E ≃L[ℝ] (G × G₀)} {Γ : F ≃L[ℝ] (H × H₀)} {A₁ : E ≃L[ℝ] (G × G₁)} {Γ₁ : F ≃L[ℝ] (H × H₁)} {T T₁ : FredholmOp E F} {S S₁ : FredholmOp G H} {Φ : FredholmOp G₀ H₀} {Φ₁ : FredholmOp G₁ H₁} {𝒮 : Stab E F C K} {𝒮' 𝒮₁ : Stab G H C K}

/-- **Two gluing maps give the same orientation.** `(A, Γ)` takes `T` to `S ⊕ Φ`, `(A₁, Γ₁)` takes `T₁` to `S₁ ⊕ Φ₁`, `S₁ - S` is compact, and `(c, π)` is seen by both maps as data `(c', π')`, `(c₁, π₁)` for which the stabilized operators of `S` and `S₁` are near. If `o₁` is the transport of `o` by the stabilization `(c, π)`, then
the orientations of `S` and `S₁` given by `o` and `o₁` are transported to each other. -/
theorem tr_totGlueOr_eq (s : Compat A Γ 𝒮 𝒮') (s₁ : Compat A₁ Γ₁ 𝒮 𝒮₁) (e : ∀ v, (prodOp S Φ).1 (A v) = Γ (T.1 v)) (e₁ : ∀ v, (prodOp S₁ Φ₁).1 (A₁ v) = Γ₁ (T₁.1 v)) (hΦ : IsIso Φ) (hΦ₁ : IsIso Φ₁) (h : 𝒮.Good T) (h₁ : 𝒮.Good T₁) (k : Cpt S S₁)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ w, ‖w‖ ≤ M * ‖(𝒮'.op S).1 w‖) (hn : ‖(𝒮₁.op S₁).1 - (𝒮'.op S).1‖ * M < 1) (o : Or T) : tr k (totGlueOr (near_of_eq e) hΦ o) = totGlueOr (near_of_eq e₁) hΦ₁ (move h h₁ o) := by
  have g := (good_split s e hΦ).1 h
  obtain ⟨g₁, h2⟩ := read_near (𝒮₁ := 𝒮₁) k g hM0 hM hn
  exact (read_bijective g₁).1 (by rw [h2, read_totGlueOr s e hΦ h g, read_totGlueOr s₁ e₁ hΦ₁ h₁ g₁, read_move])

end Two

end Stab

end SFT.Orientation
