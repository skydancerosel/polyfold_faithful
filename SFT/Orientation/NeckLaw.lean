import SFT.Orientation.ColumnOr
import SFT.Orientation.SurfaceOr
import SFT.Orientation.TotGlueComm

/-!
# Orientations at the interface of two floors: the neck law

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (coherent orientations); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15.

At an interface of two floors the operators of the ends `z⁻`, `z⁺` have the same loop, and the orientation at `z⁻` is defined by the condition that the two ends glue to the complex orientation. The neck law says that then the operators of two floors glue to the complex orientation as well, if all other ends have
the loop `0`. There are two ways from `T ⊕ U` to `G ⊕ A ⊕ Z`, `T` the operator with the loops `0`, `U` the ends, `Z` the ends with the loops `0`, `G` the glued operator, `A` the isomorphism on the infinite cylinder: first the ends are put on, and then the neck is glued; or first the ends are glued to an operator `V`
on the cylinder, and then `T` and `V` are exchanged. The second map is complex linear.

* **`totGlueOr_of_square`**: if the two ways agree, the total gluing takes the orientation of `T'` to the one of `G`. No sign appears, and no operator with the loop `0` has to be an isomorphism.
* `piF`, `piOr`: the direct sum of finitely many operators and of their orientations; `glue_piOr_sum`: maps between two direct sums.
* **`glue_simE`**: the exchanges at finitely many places, one after the other, as one map; `exists_constE`: together with the constants at the necks.
* **`totGlueOr_of_squares`**: the neck law for finitely many necks, with constants.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Module Polyfold

noncomputable section

namespace SFT.Orientation

open SFT.Fredholm

/-! ## 1. The square -/

section Square

variable {X X' G P Q V₁ A₁ Y Y' G' P' Q' V₂ A₂ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [CompleteSpace V₁] [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [CompleteSpace A₁]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y'] [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G'] [NormedAddCommGroup P'] [NormedSpace ℝ P'] [CompleteSpace P']
  [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] [CompleteSpace Q'] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [CompleteSpace V₂] [NormedAddCommGroup A₂] [NormedSpace ℝ A₂] [CompleteSpace A₂]

/-- **The two ways agree**: `E` puts on the ends, `N` glues the neck; `n` glues the two ends, `M` exchanges. -/
def IsSquare (E : (X × P) ≃L[ℝ] (X' × Q)) (N : X' ≃L[ℝ] (G × A₁)) (n : P ≃L[ℝ] (V₁ × A₁)) (M : (X × V₁) ≃L[ℝ] (G × Q)) : Prop :=
  ∀ x p, M (x, (n p).1) = ((N (E (x, p)).1).1, (E (x, p)).2) ∧ (n p).2 = (N (E (x, p)).1).2

variable {T : FredholmOp X Y} {T' : FredholmOp X' Y'} {S : FredholmOp G G'} {U : FredholmOp P P'} {Z : FredholmOp Q Q'} {V : FredholmOp V₁ V₂} {A : FredholmOp A₁ A₂}
  {E : (X × P) ≃L[ℝ] (X' × Q)} {E' : (Y × P') ≃L[ℝ] (Y' × Q')} {N : X' ≃L[ℝ] (G × A₁)} {N' : Y' ≃L[ℝ] (G' × A₂)} {n : P ≃L[ℝ] (V₁ × A₁)} {n' : P' ≃L[ℝ] (V₂ × A₂)} {M : (X × V₁) ≃L[ℝ] (G × Q)} {M' : (Y × V₂) ≃L[ℝ] (G' × Q')}

/-- **The neck law, abstractly.** `T ⊕ U` goes to `T' ⊕ Z` and `T'` to `S ⊕ A`; `U` goes to `V ⊕ A` and `T ⊕ V` to `S ⊕ Z`, with the orientations `c ⊕ u ↦ r ⊕ z`, `u ↦ v ⊕ 1`, `c ⊕ v ↦ g ⊕ z`. If the two ways from `T ⊕ U` to `S ⊕ A ⊕ Z` agree, then `r ↦ g ⊕ 1`. -/
theorem totGlueOr_of_square (sq : IsSquare E N n M) (sq' : IsSquare E' N' n' M') (hE : Near E E' (prodOp T U) (prodOp T' Z)) (hN : Near N N' T' (prodOp S A)) (hn : Near n n' U (prodOp V A)) (hM : Near M M' (prodOp T V) (prodOp S Z)) (h₀ : IsIso A)
    {c : Or T} {u : Or U} {r : Or T'} {z : Or Z} {v : Or V} {g : Or S} (e₁ : glue hE (sumRay c u) = sumRay r z) (e₂ : glue hn u = sumRay v (unitOr h₀)) (e₃ : glue hM (sumRay c v) = sumRay g z) : totGlueOr hN h₀ r = g := by
  have a1 := hN.sum (near_id Z)
  have a2 := hE.trans a1
  have a3 := a2.trans (near_perm S A Z)
  have b1 := (near_id T).sum hn
  have b2 := b1.trans (near_assoc T V A).symm
  have b3 := hM.sum (near_id A)
  have b4 := b2.trans b3
  have key : glue a3 (sumRay c u) = glue b4 (sumRay c u) := by
    refine glue_congr _ _ (fun ⟨x, p⟩ => ?_) (fun ⟨x, p⟩ => ?_) _
    · obtain ⟨h1, h2⟩ := sq x p
      change (((N (E (x, p)).1).1, (E (x, p)).2), (N (E (x, p)).1).2) = (M (x, (n p).1), (n p).2)
      rw [h1, h2]
    · obtain ⟨h1, h2⟩ := sq' x p
      change (((N' (E' (x, p)).1).1, (E' (x, p)).2), (N' (E' (x, p)).1).2) = (M' (x, (n' p).1), (n' p).2)
      rw [h1, h2]
  have L : glue a3 (sumRay c u) = sumRay (sumRay (totGlueOr hN h₀ r) z) (unitOr h₀) := by
    rw [← glue_glue a2 (near_perm S A Z) a3, ← glue_glue hE a1 a2, e₁, glue_sum hN (near_id Z) a1, glue_refl, ← sumRay_totGlueOr hN h₀ r, glue_perm, h₀.par, sgn_of_even (by simp)]
  have R : glue b4 (sumRay c u) = sumRay (sumRay g z) (unitOr h₀) := by
    rw [← glue_glue b2 b3 b4, ← glue_glue b1 (near_assoc T V A).symm b2, glue_sum (near_id T) hn b1, glue_refl, e₂, glue_assoc_symm, glue_sum hM (near_id A) b3, glue_refl, e₃]
  rw [L, R] at key
  exact sumRay_left_cancel (sumRay_left_cancel key)

end Square

/-! ## 2. Finite direct sums -/

section Pi

section Cons

variable {m : ℕ} (P : Fin (m + 1) → Type*) [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)]

/-- `P₀ × ∏ P_{i+1} ≃ ∏ P_i`. -/
def consE : (P 0 × ∀ i : Fin m, P i.succ) ≃L[ℝ] ∀ i, P i :=
  ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.pi (Fin.cases (ContinuousLinearMap.fst ℝ _ _) fun i : Fin m => ContinuousLinearMap.proj (φ := fun i : Fin m => P i.succ) i ∘L ContinuousLinearMap.snd ℝ (P 0) (∀ i : Fin m, P i.succ)))
    ((ContinuousLinearMap.proj (R := ℝ) (φ := P) 0).prod (ContinuousLinearMap.pi fun i : Fin m => ContinuousLinearMap.proj (R := ℝ) (φ := P) i.succ)) (fun _ => rfl) fun f => funext fun i => by cases i using Fin.cases <;> rfl

@[simp] theorem consE_zero (p : P 0 × ∀ i : Fin m, P i.succ) : consE P p 0 = p.1 := rfl
@[simp] theorem consE_succ (p : P 0 × ∀ i : Fin m, P i.succ) (i : Fin m) : consE P p i.succ = p.2 i := rfl
theorem consE_symm (f : ∀ i, P i) : (consE P).symm f = (f 0, fun i : Fin m => f i.succ) := rfl

end Cons

universe u₁ u₂ v₁ v₂ w₁ w₂

/-- **The direct sum of finitely many operators.** -/
def piF : ∀ {m : ℕ} {P : Fin m → Type u₁} {R : Fin m → Type u₂} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)] [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)] [∀ i, CompleteSpace (R i)], (∀ i, FredholmOp (P i) (R i)) → FredholmOp (∀ i, P i) (∀ i, R i)
  | 0, _, _, _, _, _, _, _, _, _ => ⟨0, isFredholm_of_finiteDimensional _⟩
  | _ + 1, P, R, _, _, _, _, _, _, T => conjOp (consE P) (consE R) (prodOp (T 0) (piF fun i => T i.succ))

theorem piF_apply : ∀ {m : ℕ} {P : Fin m → Type u₁} {R : Fin m → Type u₂} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)] [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)] [∀ i, CompleteSpace (R i)] (T : ∀ i, FredholmOp (P i) (R i)) (v : ∀ i, P i) (i : Fin m),
    (piF T).1 v i = (T i).1 (v i)
  | 0, _, _, _, _, _, _, _, _, _, _, i => i.elim0
  | m + 1, P, R, _, _, _, _, _, _, T, v, i => by
    have h := conjOp_spec (consE P) (consE R) (prodOp (T 0) (piF fun i => T i.succ)) ((consE P).symm v)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    refine (congrFun h i).trans ?_
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact piF_apply (fun i => T i.succ) (fun i => v i.succ) i

/-- **The orientation of a direct sum**, in the order of the numbers. -/
def piOr : ∀ {m : ℕ} {P : Fin m → Type u₁} {R : Fin m → Type u₂} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)] [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)] [∀ i, CompleteSpace (R i)] {T : ∀ i, FredholmOp (P i) (R i)}, (∀ i, Or (T i)) → Or (piF T)
  | 0, _, _, _, _, _, _, _, _, T, _ => unitOr (T₀ := piF T) ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  | _ + 1, P, R, _, _, _, _, _, _, T, r => conjOr (consE P) (consE R) (conjOp_spec (consE P) (consE R) (prodOp (T 0) (piF fun i => T i.succ))) (sumRay (r 0) (piOr fun i => r i.succ))

theorem isIso_piF {m : ℕ} {P : Fin m → Type u₁} {R : Fin m → Type u₂} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)] [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)] [∀ i, CompleteSpace (R i)] {T : ∀ i, FredholmOp (P i) (R i)}
    (h : ∀ i, IsIso (T i)) : IsIso (piF T) :=
  ⟨fun v w e => funext fun i => (h i).1 (by rw [← piF_apply, ← piF_apply, e]), fun w => ⟨fun i => ((h i).2 (w i)).choose, funext fun i => (piF_apply _ _ _).trans ((h i).2 (w i)).choose_spec⟩⟩

section Cons2

variable {m : ℕ} {P : Fin (m + 1) → Type u₁} {R : Fin (m + 1) → Type u₂} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)] [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)] [∀ i, CompleteSpace (R i)]

theorem near_cons (T : ∀ i, FredholmOp (P i) (R i)) : Near (consE P) (consE R) (prodOp (T 0) (piF fun i => T i.succ)) (piF T) := near_of_eq (conjOp_spec (consE P) (consE R) (prodOp (T 0) (piF fun i => T i.succ)))

theorem glue_cons {T : ∀ i, FredholmOp (P i) (R i)} (r : ∀ i, Or (T i)) : glue (near_cons T) (sumRay (r 0) (piOr fun i => r i.succ)) = piOr r := glue_eq_conjOr _ _ _

theorem glue_cons_symm {T : ∀ i, FredholmOp (P i) (R i)} (r : ∀ i, Or (T i)) : glue (near_cons T).symm (piOr r) = sumRay (r 0) (piOr fun i => r i.succ) := by rw [← glue_cons, glue_symm_glue]

theorem glue_cons_unit {T : ∀ i, FredholmOp (P i) (R i)} (h : ∀ i, IsIso (T i)) : glue (near_cons T) (sumRay (unitOr (h 0)) (unitOr (isIso_piF fun i => h i.succ))) = unitOr (isIso_piF h) := by
  rw [sumRay_unitOr]
  exact (glue_eq_conjOr _ (conjOp_spec (consE P) (consE R) (prodOp (T 0) (piF fun i => T i.succ))) _).trans (conjOr_unitOr _ _ _)

end Cons2

theorem even_par_piF : ∀ {m : ℕ} {P : Fin m → Type u₁} {R : Fin m → Type u₂} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)] [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)] [∀ i, CompleteSpace (R i)] {T : ∀ i, FredholmOp (P i) (R i)},
    (∀ i, Even (par (T i))) → Even (par (piF T))
  | 0, _, _, _, _, _, _, _, _, T, _ => by
    have h : IsIso (piF T) := isIso_piF fun i => i.elim0
    rw [h.par]; exact Even.zero
  | _ + 1, P, R, _, _, _, _, _, _, T, h => by
    have h1 := (near_cons T).even_par
    rw [par_sum] at h1
    have h2 := (h 0).add (even_par_piF fun i => h i.succ)
    exact (Nat.even_add.1 h1).2 h2

/-- `∏ (V_i × A_i) ≃ ∏ V_i × ∏ A_i` after maps in each component. -/
def pairE {m : ℕ} {P V A : Fin m → Type*} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℝ (A i)] (n : ∀ i, P i ≃L[ℝ] (V i × A i)) :
    (∀ i, P i) ≃L[ℝ] ((∀ i, V i) × ∀ i, A i) :=
  ContinuousLinearEquiv.equivOfInverse ((ContinuousLinearMap.pi fun i => ContinuousLinearMap.fst ℝ (V i) (A i) ∘L (n i : P i →L[ℝ] V i × A i) ∘L ContinuousLinearMap.proj i).prod (ContinuousLinearMap.pi fun i => ContinuousLinearMap.snd ℝ (V i) (A i) ∘L (n i : P i →L[ℝ] V i × A i) ∘L ContinuousLinearMap.proj i))
    (ContinuousLinearMap.pi fun i => ((n i).symm : V i × A i →L[ℝ] P i) ∘L ((ContinuousLinearMap.proj i ∘L ContinuousLinearMap.fst ℝ (∀ i, V i) (∀ i, A i)).prod (ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd ℝ (∀ i, V i) (∀ i, A i))))
    (fun p => funext fun i => (n i).symm_apply_apply (p i)) fun q => Prod.ext (funext fun i => congrArg Prod.fst ((n i).apply_symm_apply (q.1 i, q.2 i))) (funext fun i => congrArg Prod.snd ((n i).apply_symm_apply (q.1 i, q.2 i)))

theorem pairE_apply {m : ℕ} {P V A : Fin m → Type*} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℝ (A i)] (n : ∀ i, P i ≃L[ℝ] (V i × A i)) (p : ∀ i, P i) :
    pairE n p = (fun i => (n i (p i)).1, fun i => (n i (p i)).2) := rfl

section Shuffle

variable {E₁ E₂ E₃ E₄ F₁ F₂ F₃ F₄ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [CompleteSpace E₃] [NormedAddCommGroup E₄] [NormedSpace ℝ E₄] [CompleteSpace E₄]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [CompleteSpace F₃] [NormedAddCommGroup F₄] [NormedSpace ℝ F₄] [CompleteSpace F₄]

/-- The exchange of the two middle terms, if one of them is even. -/
theorem exists_shuffle (T₁ : FredholmOp E₁ F₁) (T₂ : FredholmOp E₂ F₂) (T₃ : FredholmOp E₃ F₃) (T₄ : FredholmOp E₄ F₄) (he : Even (par T₂ * par T₃)) :
    ∃ (B : ((E₁ × E₂) × (E₃ × E₄)) ≃L[ℝ] ((E₁ × E₃) × (E₂ × E₄))) (B' : ((F₁ × F₂) × (F₃ × F₄)) ≃L[ℝ] ((F₁ × F₃) × (F₂ × F₄))) (h : Near B B' (prodOp (prodOp T₁ T₂) (prodOp T₃ T₄)) (prodOp (prodOp T₁ T₃) (prodOp T₂ T₄))),
      (∀ v, B v = ((v.1.1, v.2.1), (v.1.2, v.2.2))) ∧ (∀ v, B' v = ((v.1.1, v.2.1), (v.1.2, v.2.2))) ∧ ∀ r₁ r₂ r₃ r₄, glue h (sumRay (sumRay r₁ r₂) (sumRay r₃ r₄)) = sumRay (sumRay r₁ r₃) (sumRay r₂ r₄) := by
  have a1 := (near_assoc (prodOp T₁ T₂) T₃ T₄).symm
  have a2 := (near_perm T₁ T₂ T₃).sum (near_id T₄)
  have a3 := a1.trans a2
  have a4 := a3.trans (near_assoc (prodOp T₁ T₃) T₂ T₄)
  refine ⟨_, _, a4, fun _ => rfl, fun _ => rfl, fun r₁ r₂ r₃ r₄ => ?_⟩
  rw [← glue_glue a3 (near_assoc (prodOp T₁ T₃) T₂ T₄) a4, ← glue_glue a1 a2 a3, glue_assoc_symm, glue_sum (near_perm T₁ T₂ T₃) (near_id T₄) a2, glue_perm, glue_refl, sgn_of_even he, glue_assoc]

end Shuffle

/-- **Maps between two direct sums**: `u_i ↦ v_i ⊕ q_i` for all `i` gives `u ↦ v ⊕ q`, if the operators `Q_i` are even. -/
theorem glue_piOr_sum : ∀ {m : ℕ} {P : Fin m → Type u₁} {V : Fin m → Type v₁} {A : Fin m → Type w₁} {P' : Fin m → Type u₂} {V' : Fin m → Type v₂} {A' : Fin m → Type w₂} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)] [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] [∀ i, CompleteSpace (V i)]
    [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℝ (A i)] [∀ i, CompleteSpace (A i)] [∀ i, NormedAddCommGroup (P' i)] [∀ i, NormedSpace ℝ (P' i)] [∀ i, CompleteSpace (P' i)] [∀ i, NormedAddCommGroup (V' i)] [∀ i, NormedSpace ℝ (V' i)] [∀ i, CompleteSpace (V' i)]
    [∀ i, NormedAddCommGroup (A' i)] [∀ i, NormedSpace ℝ (A' i)] [∀ i, CompleteSpace (A' i)] {U : ∀ i, FredholmOp (P i) (P' i)} {W : ∀ i, FredholmOp (V i) (V' i)} {Q : ∀ i, FredholmOp (A i) (A' i)} {n : ∀ i, P i ≃L[ℝ] (V i × A i)} {n' : ∀ i, P' i ≃L[ℝ] (V' i × A' i)}
    (hn : ∀ i, Near (n i) (n' i) (U i) (prodOp (W i) (Q i))) (h₀ : ∀ i, Even (par (Q i))) {u : ∀ i, Or (U i)} {v : ∀ i, Or (W i)} {q : ∀ i, Or (Q i)} (_ : ∀ i, glue (hn i) (u i) = sumRay (v i) (q i)),
    ∃ h : Near (pairE n) (pairE n') (piF U) (prodOp (piF W) (piF Q)), glue h (piOr u) = sumRay (piOr v) (piOr q)
  | 0, P, V, A, P', V', A', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, U, W, Q, n, n', _, _, u, v, q, _ => by
    have e0 : ∀ p, (prodOp (piF W) (piF Q)).1 (pairE n p) = pairE n' ((piF U).1 p) := fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    refine ⟨near_of_eq e0, ?_⟩
    have i1 : IsIso (piF U) := isIso_piF fun i => i.elim0
    have i2 : IsIso (piF W) := isIso_piF fun i => i.elim0
    have i4 : IsIso (piF Q) := isIso_piF fun i => i.elim0
    have i3 : IsIso (prodOp (piF W) (piF Q)) := i2.sum i4
    change glue _ (unitOr i1) = sumRay (unitOr i2) (unitOr i4)
    rw [glue_eq_conjOr _ e0, conjOr_unitOr i1 i3, sumRay_unitOr i2 i4]
  | m + 1, P, V, A, P', V', A', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, U, W, Q, n, n', hn, h₀, u, v, q, hu => by
    obtain ⟨h, e⟩ := glue_piOr_sum (fun i : Fin m => hn i.succ) (fun i => h₀ i.succ) fun i => hu i.succ
    have a1 := (near_cons U).symm
    have a2 := (hn 0).sum h
    obtain ⟨B, B', k, b1, b2, b3⟩ := exists_shuffle (W 0) (Q 0) (piF fun i => W i.succ) (piF fun i => Q i.succ) ((h₀ 0).mul_right _)
    have a3 := (near_cons W).sum (near_cons Q)
    have c1 := a1.trans a2
    have c2 := c1.trans k
    have c3 := c2.trans a3
    have t : ∀ p, ((consE V).prodCongr (consE A)) (B (n 0 (p 0), pairE (fun i : Fin m => n i.succ) fun i => p i.succ)) = pairE n p := fun p => by
      rw [b1]
      exact Prod.ext (funext fun i => by cases i using Fin.cases <;> rfl) (funext fun i => by cases i using Fin.cases <;> rfl)
    have t' : ∀ p, ((consE V').prodCongr (consE A')) (B' (n' 0 (p 0), pairE (fun i : Fin m => n' i.succ) fun i => p i.succ)) = pairE n' p := fun p => by
      rw [b2]
      exact Prod.ext (funext fun i => by cases i using Fin.cases <;> rfl) (funext fun i => by cases i using Fin.cases <;> rfl)
    have c4 := c3.congr t t'
    refine ⟨c4, ?_⟩
    rw [← glue_congr c3 c4 t t', ← glue_glue c2 a3 c3, ← glue_glue c1 k c2, ← glue_glue a1 a2 c1, glue_cons_symm, glue_sum (hn 0) h a2, hu 0, e, b3, glue_sum (near_cons W) (near_cons Q) a3, glue_cons, glue_cons]

/-! ## 3. Exchanges at finitely many places -/

theorem piOr_unit : ∀ {m : ℕ} {P : Fin m → Type u₁} {R : Fin m → Type u₂} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)] [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)] [∀ i, CompleteSpace (R i)] {T : ∀ i, FredholmOp (P i) (R i)}
    (h : ∀ i, IsIso (T i)), piOr (fun i => unitOr (h i)) = unitOr (isIso_piF h)
  | 0, _, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, P, R, _, _, _, _, _, _, T, h => by rw [← glue_cons, piOr_unit fun i => h i.succ, glue_cons_unit]

/-- **The exchanges `e_0, e_1, …`**, one after the other, each at its own place. -/
def simE {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] : ∀ {m : ℕ} {P : Fin m → Type u₁} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)], (∀ i, (X × P i) ≃L[ℝ] (X × P i)) → ((X × ∀ i, P i) ≃L[ℝ] (X × ∀ i, P i))
  | 0, _, _, _, _ => ContinuousLinearEquiv.refl ℝ _
  | _ + 1, P, _, _, e =>
    let g := ((ContinuousLinearEquiv.refl ℝ X).prodCongr (consE P)).symm.trans (ContinuousLinearEquiv.prodAssoc ℝ X _ _).symm
    ((((g.trans ((e 0).prodCongr (ContinuousLinearEquiv.refl ℝ _))).trans (permE _ _ _)).trans ((simE fun i => e i.succ).prodCongr (ContinuousLinearEquiv.refl ℝ _))).trans (permE _ _ _)).trans g.symm

theorem simE_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Fin 0 → Type u₁} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] (e : ∀ i, (X × P i) ≃L[ℝ] (X × P i)) (v : X × ∀ i, P i) : simE e v = v := rfl

theorem simE_succ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} {P : Fin (m + 1) → Type u₁} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] (e : ∀ i, (X × P i) ≃L[ℝ] (X × P i)) (x : X) (p : ∀ i, P i) :
    simE e (x, p) = ((simE (fun i => e i.succ) ((e 0 (x, p 0)).1, fun i => p i.succ)).1, consE P ((e 0 (x, p 0)).2, (simE (fun i => e i.succ) ((e 0 (x, p 0)).1, fun i => p i.succ)).2)) := rfl

/-- **The exchanges at finitely many places and the orientations.** `T_0, …, T_m` are the operators in between; the exchange at the place `i` takes `r_i ⊕ u_i` to `r_{i+1} ⊕ z_i`, and the operators `Z_i` are even. Then all exchanges together take `r_0 ⊕ u` to `r_m ⊕ z`. -/
theorem glue_simE {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] : ∀ {m : ℕ} {P : Fin m → Type u₁} {R : Fin m → Type u₂} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)]
    [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)] [∀ i, CompleteSpace (R i)] {U Z : ∀ i, FredholmOp (P i) (R i)} {T : Fin (m + 1) → FredholmOp X Y} {e : ∀ i, (X × P i) ≃L[ℝ] (X × P i)} {e' : ∀ i, (Y × R i) ≃L[ℝ] (Y × R i)}
    (he : ∀ i, Near (e i) (e' i) (prodOp (T i.castSucc) (U i)) (prodOp (T i.succ) (Z i))) (_ : ∀ i, Even (par (Z i))) {r : ∀ j, Or (T j)} {u : ∀ i, Or (U i)} {z : ∀ i, Or (Z i)} (_ : ∀ i, glue (he i) (sumRay (r i.castSucc) (u i)) = sumRay (r i.succ) (z i)),
    ∃ h : Near (simE e) (simE e') (prodOp (T 0) (piF U)) (prodOp (T (Fin.last m)) (piF Z)), glue h (sumRay (r 0) (piOr u)) = sumRay (r (Fin.last m)) (piOr z)
  | 0, P, R, _, _, _, _, _, _, U, Z, T, e, e', _, _, r, u, z, _ => by
    have e0 : ∀ v, (prodOp (T 0) (piF Z)).1 (simE e v) = simE e' ((prodOp (T 0) (piF U)).1 v) := fun v => Prod.ext rfl (Subsingleton.elim _ _)
    have e1 : ∀ v, (piF Z).1 (ContinuousLinearEquiv.refl ℝ _ v) = ContinuousLinearEquiv.refl ℝ _ ((piF U).1 v) := fun v => Subsingleton.elim _ _
    have n1 := near_of_eq e1
    refine ⟨near_of_eq e0, ?_⟩
    refine (glue_congr _ ((near_id (T 0)).sum n1) (fun _ => rfl) (fun _ => rfl) _).trans ?_
    rw [glue_sum (near_id (T 0)) n1, glue_refl]
    exact congrArg (sumRay (r 0)) ((glue_eq_conjOr n1 e1 _).trans (conjOr_unitOr (isIso_piF fun i => i.elim0) (isIso_piF fun i => i.elim0) e1))
  | m + 1, P, R, _, _, _, _, _, _, U, Z, T, e, e', he, hZ, r, u, z, hr => by
    obtain ⟨h, h1⟩ := glue_simE (T := fun j => T j.succ) (r := fun j => r j.succ) (fun i : Fin m => he i.succ) (fun i => hZ i.succ) fun i => hr i.succ
    have he0 : Near (e 0) (e' 0) (prodOp (T 0) (U 0)) (prodOp (T 1) (Z 0)) := he 0
    have h0 : glue he0 (sumRay (r 0) (u 0)) = sumRay (r 1) (z 0) := hr 0
    have hs : Near (simE fun i : Fin m => e i.succ) (simE fun i : Fin m => e' i.succ) (prodOp (T 1) (piF fun i : Fin m => U i.succ)) (prodOp (T (Fin.last (m + 1))) (piF fun i : Fin m => Z i.succ)) := h
    have h2 : glue hs (sumRay (r 1) (piOr fun i => u i.succ)) = sumRay (r (Fin.last (m + 1))) (piOr fun i => z i.succ) := h1
    have a1 := ((near_id (T 0)).sum (near_cons U)).symm
    have a2 := (near_assoc (T 0) (U 0) (piF fun i => U i.succ)).symm
    have a3 := he0.sum (near_id (piF fun i => U i.succ))
    have a4 := near_perm (T 1) (Z 0) (piF fun i => U i.succ)
    have a5 := hs.sum (near_id (Z 0))
    have a6 := near_perm (T (Fin.last (m + 1))) (piF fun i => Z i.succ) (Z 0)
    have a7 := near_assoc (T (Fin.last (m + 1))) (Z 0) (piF fun i => Z i.succ)
    have a8 := (near_id (T (Fin.last (m + 1)))).sum (near_cons Z)
    have c1 := a1.trans a2
    have c2 := c1.trans a3
    have c3 := c2.trans a4
    have c4 := c3.trans a5
    have c5 := c4.trans a6
    have c6 := c5.trans a7
    have c7 := c6.trans a8
    have c8 : Near (simE e) (simE e') (prodOp (T 0) (piF U)) (prodOp (T (Fin.last (m + 1))) (piF Z)) := c7.congr (fun _ => rfl) fun _ => rfl
    refine ⟨c8, ?_⟩
    have b1 : glue a1 (sumRay (r 0) (piOr u)) = sumRay (r 0) (sumRay (u 0) (piOr fun i => u i.succ)) := by
      rw [← glue_cons u, ← glue_refl (near_id (T 0)) (r 0), ← glue_sum (near_id (T 0)) (near_cons U) ((near_id (T 0)).sum (near_cons U)), glue_symm_glue, glue_refl]
    have ez : ∀ k, Even (par (Z 0) * k) := fun k => (hZ 0).mul_right k
    rw [← glue_congr c7 c8 (fun _ => rfl) (fun _ => rfl), ← glue_glue c6 a8 c7, ← glue_glue c5 a7 c6, ← glue_glue c4 a6 c5, ← glue_glue c3 a5 c4, ← glue_glue c2 a4 c3, ← glue_glue c1 a3 c2, ← glue_glue a1 a2 c1, b1, glue_assoc_symm, glue_sum he0 (near_id _) a3, glue_refl, h0,
      glue_perm, sgn_of_even (ez _), glue_sum hs (near_id (Z 0)) a5, glue_refl, h2, glue_perm, sgn_of_even (by rw [mul_comm]; exact ez _), glue_assoc, glue_sum (near_id _) (near_cons Z) a8, glue_refl, glue_cons]

/-! ## 4. The neck law with constants -/

section OneK

variable {K₀ X Y P₀ R₀ : Type*} [NormedAddCommGroup K₀] [NormedSpace ℝ K₀] [FiniteDimensional ℝ K₀] [CompleteSpace K₀] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [CompleteSpace P₀] [NormedAddCommGroup R₀] [NormedSpace ℝ R₀] [CompleteSpace R₀] {T T' : FredholmOp X Y} {U₀ Z₀ : FredholmOp P₀ R₀} {e : (X × P₀) ≃L[ℝ] (X × P₀)} {e' : (Y × R₀) ≃L[ℝ] (Y × R₀)}

theorem comm_zK (T : FredholmOp X Y) (v : X × K₀) : (prodOp (zK K₀) T).1 (ContinuousLinearEquiv.prodComm ℝ X K₀ v) = ContinuousLinearEquiv.prodComm ℝ Y PUnit.{1} ((prodOp T (zK K₀)).1 v) := rfl

/-- The constants pass the operator `T`, without a sign since their dimension is even. -/
theorem exists_pass (hK : Even (finrank ℝ K₀)) (T : FredholmOp X Y) (U₀ : FredholmOp P₀ R₀) (κ : Or (zK K₀)) (r : Or T) (u : Or U₀) :
    ∃ (E : (X × (K₀ × P₀)) ≃L[ℝ] (K₀ × (X × P₀))) (E' : (Y × (PUnit.{1} × R₀)) ≃L[ℝ] (PUnit.{1} × (Y × R₀))) (hE : Near E E' (prodOp T (prodOp (zK K₀) U₀)) (prodOp (zK K₀) (prodOp T U₀))),
      (∀ v, E v = (v.2.1, v.1, v.2.2)) ∧ (∀ v, E' v = (v.2.1, v.1, v.2.2)) ∧ glue hE (sumRay r (sumRay κ u)) = sumRay κ (sumRay r u) := by
  have a2 := (near_assoc T (zK K₀) U₀).symm
  have n3 : Near (ContinuousLinearEquiv.prodComm ℝ X K₀) (ContinuousLinearEquiv.prodComm ℝ Y PUnit.{1}) (prodOp T (zK K₀)) (prodOp (zK K₀) T) := near_of_eq (comm_zK T)
  have a3 := n3.sum (near_id U₀)
  have a4 := near_assoc (zK K₀) T U₀
  have c3 := a2.trans a3
  have c4 := c3.trans a4
  refine ⟨_, _, c4, fun _ => rfl, fun _ => rfl, ?_⟩
  have eK : Even (par (zK K₀)) := by rw [par_zK]; exact hK
  rw [← glue_glue c3 a4 c4, ← glue_glue a2 a3 c3, glue_assoc_symm, glue_sum n3 (near_id U₀) a3, glue_refl, glue_eq_conjOr n3 (comm_zK T), sumRay_swap, sgn_of_even (eK.mul_left _), glue_assoc]

/-- The exchange with one space of constants. -/
theorem exists_exchK (h : Near e e' (prodOp T U₀) (prodOp T' Z₀)) (B' : K₀ →L[ℝ] Y) (L : K₀ →L[ℝ] X × P₀) {r : Or T} {r' : Or T'} {u : Or U₀} {z : Or Z₀} (κ : Or (zK K₀)) (hr : glue h (sumRay r u) = sumRay r' z) :
    ∃ (E : (K₀ × (X × P₀)) ≃L[ℝ] ((K₀ × X) × P₀)) (E' : (PUnit.{1} × (Y × R₀)) ≃L[ℝ] (Y × R₀)) (hE : Near E E' (prodOp (zK K₀) (prodOp T U₀)) (prodOp (colsOp B' T') Z₀)),
      (∀ v, E v = ((v.1, (e v.2 + L v.1).1), (e v.2 + L v.1).2)) ∧ (∀ v, E' v = e' v.2) ∧ glue hE (sumRay κ (sumRay r u)) = sumRay (colsOr B' κ r') z := by
  have a5 := near_triE (ContinuousLinearEquiv.refl ℝ K₀) h L
  have a6 := (near_assoc (zK K₀) T' Z₀).symm
  have a7 := (near_cols B' T').sum (near_id Z₀)
  have c6 := a5.trans a6
  have c7 := c6.trans a7
  refine ⟨_, _, c7, fun _ => rfl, fun _ => rfl, ?_⟩
  have k1 : conjOr (ContinuousLinearEquiv.refl ℝ K₀) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv (ContinuousLinearEquiv.refl ℝ K₀)) κ = κ := conjOr_refl _ _
  rw [← glue_glue c6 a7 c7, ← glue_glue a5 a6 c6, glue_triangular _ h L κ, k1, hr, glue_assoc_symm, glue_sum (near_cols B' T') (near_id Z₀) a7, glue_refl]
  rfl

end OneK

section Const

variable {m : ℕ} {K : Fin m → Type v₁} [∀ i, NormedAddCommGroup (K i)] [∀ i, NormedSpace ℝ (K i)] [∀ i, FiniteDimensional ℝ (K i)]

/-- `∏ 0 ≃ 0`. -/
def unitsE (m : ℕ) : (Fin m → PUnit.{u₂ + 1}) ≃L[ℝ] PUnit.{1} := ContinuousLinearEquiv.equivOfInverse 0 0 (fun _ => rfl) fun _ => rfl

theorem near_piK [∀ i, CompleteSpace (K i)] : Near (ContinuousLinearEquiv.refl ℝ (∀ i, K i)) (unitsE m) (piF fun i => zK (K i)) (zK (∀ i, K i)) := near_of_eq fun _ => rfl

/-- The orientation of `∏ K_i`, in the order of the numbers. -/
def piK [∀ i, CompleteSpace (K i)] (κ : ∀ i, Or (zK (K i))) : Or (zK (∀ i, K i)) := glue near_piK (piOr κ)

variable {X Y G G' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G']
  [∀ i, CompleteSpace (K i)] {P : Fin m → Type u₁} {R : Fin m → Type u₂} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)] [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)] [∀ i, CompleteSpace (R i)]
  {T T' : FredholmOp X Y} {U Z : ∀ i, FredholmOp (P i) (R i)} {e : (X × ∀ i, P i) ≃L[ℝ] (X × ∀ i, P i)} {e' : (Y × ∀ i, R i) ≃L[ℝ] (Y × ∀ i, R i)}

/-- The constants of all ends are collected. -/
theorem exists_collect (hU : ∀ i, Even (par (U i))) (B : ∀ i, K i →L[ℝ] R i) (u : ∀ i, Or (U i)) (κ : ∀ i, Or (zK (K i))) :
    ∃ (E : (∀ i, K i × P i) ≃L[ℝ] ((∀ i, K i) × ∀ i, P i)) (E' : (∀ i, R i) ≃L[ℝ] (PUnit.{1} × ∀ i, R i)) (hE : Near E E' (piF fun i => colsOp (B i) (U i)) (prodOp (zK (∀ i, K i)) (piF U))),
      (∀ v, E v = (fun i => (v i).1, fun i => (v i).2)) ∧ (∀ v, (E' v).2 = v) ∧ glue hE (piOr fun i => colsOr (B i) (κ i) (u i)) = sumRay (piK κ) (piOr u) := by
  have n1 : ∀ i, Near (ContinuousLinearEquiv.refl ℝ (K i × P i)) (punitE (R i)) (colsOp (B i) (U i)) (prodOp (zK (K i)) (U i)) := fun i => (near_cols (B i) (U i)).symm.congr (fun _ => rfl) fun _ => rfl
  have g1 : ∀ i, glue (n1 i) (colsOr (B i) (κ i) (u i)) = sumRay (κ i) (u i) := fun i => (glue_congr (n1 i) (near_cols (B i) (U i)).symm (fun _ => rfl) (fun _ => rfl) _).trans (glue_symm_glue _ _)
  obtain ⟨p1, q1⟩ := glue_piOr_sum n1 hU g1
  have p2 := (near_piK (K := K)).sum (near_id (piF U))
  have p3 := p1.trans p2
  refine ⟨_, _, p3, fun _ => rfl, fun _ => rfl, ?_⟩
  rw [← glue_glue p1 p2 p3, q1, glue_sum near_piK (near_id (piF U)) p2, glue_refl]
  rfl

/-- **The exchanges and the constants.** The constants `k_i ∈ K_i` of the ends become those of `T'`; the columns `B_i`, `B'` are arbitrary, and so is `L`, the change of the functions which belong to the constants. -/
theorem exists_constE (h : Near e e' (prodOp T (piF U)) (prodOp T' (piF Z))) (hK : ∀ i, Even (finrank ℝ (K i))) (hU : ∀ i, Even (par (U i))) (B : ∀ i, K i →L[ℝ] R i) (B' : (∀ i, K i) →L[ℝ] Y) (L : (∀ i, K i) →L[ℝ] X × ∀ i, P i)
    {r : Or T} {r' : Or T'} {u : ∀ i, Or (U i)} {z : ∀ i, Or (Z i)} (κ : ∀ i, Or (zK (K i))) (hr : glue h (sumRay r (piOr u)) = sumRay r' (piOr z)) :
    ∃ (E : (X × ∀ i, K i × P i) ≃L[ℝ] (((∀ i, K i) × X) × ∀ i, P i)) (E' : (Y × ∀ i, R i) ≃L[ℝ] (Y × ∀ i, R i)) (hE : Near E E' (prodOp T (piF fun i => colsOp (B i) (U i))) (prodOp (colsOp B' T') (piF Z))),
      (∀ x q, E (x, q) = ((fun i => (q i).1, (e (x, fun i => (q i).2) + L fun i => (q i).1).1), (e (x, fun i => (q i).2) + L fun i => (q i).1).2)) ∧ (∀ v, E' v = e' v) ∧
      glue hE (sumRay r (piOr fun i => colsOr (B i) (κ i) (u i))) = sumRay (colsOr B' (piK κ) r') (piOr z) := by
  obtain ⟨E₁, E₁', h₁, s1, s1', o1⟩ := exists_collect hU B u κ
  have eK : Even (finrank ℝ (∀ i, K i)) := by
    rw [Module.finrank_pi_fintype]; exact Finset.even_sum _ fun i _ => hK i
  obtain ⟨E₂, E₂', h₂, s2, s2', o2⟩ := exists_pass eK T (piF U) (piK κ) r (piOr u)
  obtain ⟨E₃, E₃', h₃, s3, s3', o3⟩ := exists_exchK h B' L (piK κ) hr
  have a1 := (near_id T).sum h₁
  have c2 := a1.trans h₂
  have c3 := c2.trans h₃
  refine ⟨_, _, c3, fun x q => ?_, fun v => ?_, ?_⟩
  · change E₃ (E₂ (x, E₁ q)) = _
    rw [s1, s2, s3]
  · change E₃' (E₂' (v.1, E₁' v.2)) = _
    rw [s3', s2', s1']
  · rw [← glue_glue c2 h₃ c3, ← glue_glue a1 h₂ c2, glue_sum (near_id T) h₁ a1, glue_refl, o1, o2, o3]

variable {V : Fin m → Type v₁} {A : Fin m → Type w₁} {V' : Fin m → Type v₂} {A' : Fin m → Type w₂} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] [∀ i, CompleteSpace (V i)] [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℝ (A i)] [∀ i, CompleteSpace (A i)]
  [∀ i, NormedAddCommGroup (V' i)] [∀ i, NormedSpace ℝ (V' i)] [∀ i, CompleteSpace (V' i)] [∀ i, NormedAddCommGroup (A' i)] [∀ i, NormedSpace ℝ (A' i)] [∀ i, CompleteSpace (A' i)]
  {W : ∀ i, FredholmOp (V i) (V' i)} {Q : ∀ i, FredholmOp (A i) (A' i)} {S : FredholmOp G G'}
  {n : ∀ i, (K i × P i) ≃L[ℝ] (V i × A i)} {n' : ∀ i, R i ≃L[ℝ] (V' i × A' i)} {N : ((∀ i, K i) × X) ≃L[ℝ] (G × ∀ i, A i)} {N' : Y ≃L[ℝ] (G' × ∀ i, A' i)} {M : (X × ∀ i, V i) ≃L[ℝ] (G × ∀ i, P i)} {M' : (Y × ∀ i, V' i) ≃L[ℝ] (G' × ∀ i, R i)}

/-- **The neck law for finitely many necks, with constants.** `e` puts on the ends, for all necks, and takes `r ⊕ u` to `r' ⊕ z`. At each neck the two ends with a common constant glue to `V_i`, `κ_i ∧ u_i ↦ v_i ⊕ 1`; `M` exchanges, `r ⊕ v ↦ g ⊕ z`. If the two ways from `T ⊕ ⨁ U_i`, with the constants, to `S ⊕ ⨁ Q_i ⊕ ⨁ Z_i` agree,
then the total gluing `N` takes the orientation `κ ∧ r'` of `T'` with the constants to `g`. There is no sign. -/
theorem totGlueOr_of_squares (h : Near e e' (prodOp T (piF U)) (prodOp T' (piF Z))) (hK : ∀ i, Even (finrank ℝ (K i))) (hU : ∀ i, Even (par (U i))) (B : ∀ i, K i →L[ℝ] R i) (B' : (∀ i, K i) →L[ℝ] Y) (L : (∀ i, K i) →L[ℝ] X × ∀ i, P i)
    (hN : Near N N' (colsOp B' T') (prodOp S (piF Q))) (hn : ∀ i, Near (n i) (n' i) (colsOp (B i) (U i)) (prodOp (W i) (Q i))) (hM : Near M M' (prodOp T (piF W)) (prodOp S (piF Z))) (h₀ : ∀ i, IsIso (Q i))
    (sq : ∀ x k p, M (x, fun i => (n i (k i, p i)).1) = ((N (k, (e (x, p) + L k).1)).1, (e (x, p) + L k).2) ∧ ∀ i, (n i (k i, p i)).2 = (N (k, (e (x, p) + L k).1)).2 i)
    (sq' : ∀ y q, M' (y, fun i => (n' i (q i)).1) = ((N' (e' (y, q)).1).1, (e' (y, q)).2) ∧ ∀ i, (n' i (q i)).2 = (N' (e' (y, q)).1).2 i)
    {r : Or T} {r' : Or T'} {u : ∀ i, Or (U i)} {z : ∀ i, Or (Z i)} {κ : ∀ i, Or (zK (K i))} {v : ∀ i, Or (W i)} {g : Or S} (e₁ : glue h (sumRay r (piOr u)) = sumRay r' (piOr z)) (e₂ : ∀ i, glue (hn i) (colsOr (B i) (κ i) (u i)) = sumRay (v i) (unitOr (h₀ i)))
    (e₃ : glue hM (sumRay r (piOr v)) = sumRay g (piOr z)) : totGlueOr hN (isIso_piF h₀) (colsOr B' (piK κ) r') = g := by
  obtain ⟨E, E', hE, t1, t2, t3⟩ := exists_constE h hK hU B B' L κ e₁
  obtain ⟨p, q⟩ := glue_piOr_sum hn (fun i => by rw [(h₀ i).par]; exact Even.zero) e₂
  rw [piOr_unit] at q
  refine totGlueOr_of_square (fun x w => ?_) (fun y w => ?_) hE hN p hM (isIso_piF h₀) t3 q e₃
  · obtain ⟨s1, s2⟩ := sq x (fun i => (w i).1) fun i => (w i).2
    rw [t1, pairE_apply]
    exact ⟨s1, funext s2⟩
  · obtain ⟨s1, s2⟩ := sq' y w
    rw [t2, pairE_apply]
    exact ⟨s1, funext s2⟩

end Const

end Pi

end SFT.Orientation
