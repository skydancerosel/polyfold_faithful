import SFT.Orientation.NeckLaw
import SFT.Orientation.ComplexSign
import SFT.Orientation.UnionSurf

/-!
# The neck law for maps which are local in the neck

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4.

`E` puts two ends with the loop `S` on an operator `T` with the loops `0`, `N` is the total gluing map of the neck between them, and `n` is the total gluing map of the two operators on the cylinder which have been put on. In the middle of the neck the functions are those of the two cylinders. So two properties can be read off from the formulas:

* the anti-glued part of `N E` is the anti-glued part of `n`;
* if the glued part of `n(q)` is `0`, then the glued part of `N E (0, q)` is `0`, and `E(0, q)` has no part at the ends of the two cylinders with the loop `0`.

They are enough:

* `exists_exch`: then the exchange `M` in the neck law exists, it is an isomorphism, and it is determined; `near_exch`: it carries the operators to each other up to compact operators.
* `exists_square_of_local`: the two squares of the neck law.
* `piOr_cplxOr`: the sum of finitely many complex orientations.
* **`totGlueOr_of_local`**: the neck law, if the operators with the loops `0` have their complex orientations and the maps are complex linear on the glued parts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Module Polyfold

noncomputable section

namespace SFT.Orientation

open SFT.Fredholm

/-! ## 1. The exchange -/

section Exch

variable {X V R A Q : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- **The exchange `M` exists**, if `F` is local: its second part is the one of `n`, and its first part depends only on `x` and on the first part of `n`. -/
theorem exists_exch (F : (X × Q) ≃L[ℝ] (R × A)) (n : Q ≃L[ℝ] (V × A)) (hA : ∀ x q, (F (x, q)).2 = (n q).2) (hB : ∀ q, (n q).1 = 0 → (F (0, q)).1 = 0) :
    ∃ M : (X × V) ≃L[ℝ] R, ∀ x q, M (x, (n q).1) = (F (x, q)).1 := by
  let f : (X × V) →L[ℝ] R := ContinuousLinearMap.fst ℝ R A ∘L (F : X × Q →L[ℝ] R × A) ∘L (ContinuousLinearMap.fst ℝ X V).prod ((n.symm : V × A →L[ℝ] Q) ∘L (ContinuousLinearMap.snd ℝ X V).prod 0)
  let g : R →L[ℝ] (X × V) := (ContinuousLinearMap.fst ℝ X Q ∘L (F.symm : R × A →L[ℝ] X × Q) ∘L ContinuousLinearMap.inl ℝ R A).prod (ContinuousLinearMap.fst ℝ V A ∘L (n : Q →L[ℝ] V × A) ∘L ContinuousLinearMap.snd ℝ X Q ∘L (F.symm : R × A →L[ℝ] X × Q) ∘L ContinuousLinearMap.inl ℝ R A)
  have hf : ∀ x v, f (x, v) = (F (x, n.symm (v, 0))).1 := fun _ _ => rfl
  have hg : ∀ r, g r = ((F.symm (r, 0)).1, (n (F.symm (r, 0)).2).1) := fun _ => rfl
  have h1 : LeftInverse g f := fun ⟨x, v⟩ => by
    have e : ((F (x, n.symm (v, 0))).1, (0 : A)) = F (x, n.symm (v, 0)) := Prod.ext rfl (by rw [hA, n.apply_symm_apply])
    rw [hf, hg, e, F.symm_apply_apply, n.apply_symm_apply]
  have h2 : RightInverse g f := fun r => by
    have e : ((n (F.symm (r, 0)).2).1, (0 : A)) = n (F.symm (r, 0)).2 := Prod.ext rfl (by rw [← hA (F.symm (r, 0)).1, Prod.mk.eta, F.apply_symm_apply])
    rw [hg, hf, e, n.symm_apply_apply, Prod.mk.eta, F.apply_symm_apply]
  refine ⟨.equivOfInverse f g h1 h2, fun x q => ?_⟩
  change f _ = _
  have e : (x, n.symm ((n q).1, 0)) = (x, q) + (0, n.symm ((n q).1, 0) - q) := Prod.ext (add_zero x).symm (add_sub_cancel _ _).symm
  rw [hf, e, map_add, Prod.fst_add, hB, add_zero]
  rw [map_sub, n.apply_symm_apply, Prod.fst_sub, sub_self]

variable [CompleteSpace X] [CompleteSpace V] [CompleteSpace R] [CompleteSpace A] [CompleteSpace Q] {X' V' R' A' Q' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [CompleteSpace V'] [NormedAddCommGroup R'] [NormedSpace ℝ R'] [CompleteSpace R']
  [NormedAddCommGroup A'] [NormedSpace ℝ A'] [CompleteSpace A'] [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] [CompleteSpace Q'] {F : (X × Q) ≃L[ℝ] (R × A)} {n : Q ≃L[ℝ] (V × A)} {F' : (X' × Q') ≃L[ℝ] (R' × A')} {n' : Q' ≃L[ℝ] (V' × A')}
  {T : FredholmOp X X'} {U : FredholmOp Q Q'} {W : FredholmOp V V'} {S : FredholmOp R R'} {B : FredholmOp A A'} {M : (X × V) ≃L[ℝ] R} {M' : (X' × V') ≃L[ℝ] R'}

theorem Near.isCompact {E G E' G' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G']
    {T : FredholmOp E E'} {S : FredholmOp G G'} {A : E ≃L[ℝ] G} {Γ : E' ≃L[ℝ] G'} (h : Near A Γ T S) : IsCompactOperator (S.1 ∘L (A : E →L[ℝ] G) - (Γ : E' →L[ℝ] G') ∘L T.1) := by
  have h2 : IsCompactOperator ((S.1 - (conjOp A Γ T).1) ∘L (A : E →L[ℝ] G)) := IsCompactOperator.comp_clm h (A : E →L[ℝ] G)
  refine (congrArg (fun f : E →L[ℝ] G' => IsCompactOperator f) (ContinuousLinearMap.ext fun x => ?_)).mp h2
  change S.1 (A x) - (conjOp A Γ T).1 (A x) = S.1 (A x) - Γ (T.1 x)
  rw [conjOp_spec]

/-- **The exchange carries the operators to each other up to compact operators.** -/
theorem near_exch (hF : Near F F' (prodOp T U) (prodOp S B)) (hn : Near n n' U (prodOp W B)) (h : ∀ x q, M (x, (n q).1) = (F (x, q)).1) (h' : ∀ x q, M' (x, (n' q).1) = (F' (x, q)).1) : Near M M' (prodOp T W) S := by
  refine near_of_isCompact ?_
  let j : (X × V) →L[ℝ] Q := (n.symm : V × A →L[ℝ] Q) ∘L (ContinuousLinearMap.snd ℝ X V).prod 0
  have c1 := ((hF.isCompact).comp_clm ((ContinuousLinearMap.fst ℝ X V).prod j)).clm_comp (ContinuousLinearMap.fst ℝ R' A')
  have c2 := ((hn.isCompact).comp_clm j).clm_comp ((M' : X' × V' →L[ℝ] R') ∘L ContinuousLinearMap.inr ℝ X' V' ∘L ContinuousLinearMap.fst ℝ V' A')
  refine (congrArg (fun f : X × V → R' => IsCompactOperator f) (funext fun v => ?_)).mp (c1.sub c2)
  obtain ⟨x, v⟩ := v
  have hj : n (n.symm (v, 0)) = (v, 0) := n.apply_symm_apply _
  change (S.1 (F (x, n.symm (v, 0))).1 - (F' (T.1 x, U.1 (n.symm (v, 0)))).1) - M' (0, W.1 (n (n.symm (v, 0))).1 - (n' (U.1 (n.symm (v, 0)))).1) = S.1 (M (x, v)) - M' (T.1 x, W.1 v)
  have e1 : M (x, v) = (F (x, n.symm (v, 0))).1 := by rw [← h, hj]
  have e2 : (T.1 x, W.1 v) = (T.1 x, (n' (U.1 (n.symm (v, 0)))).1) + (0, W.1 v - (n' (U.1 (n.symm (v, 0)))).1) := Prod.ext (add_zero _).symm (add_sub_cancel _ _).symm
  rw [hj, e1, e2, map_add, h', sub_add_eq_sub_sub]

end Exch

/-! ## 2. The squares -/

section Square

variable {X X' G P Q V₁ A₁ Y Y' G' P' Q' V₂ A₂ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [CompleteSpace V₁] [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [CompleteSpace A₁]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y'] [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G'] [NormedAddCommGroup P'] [NormedSpace ℝ P'] [CompleteSpace P']
  [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] [CompleteSpace Q'] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [CompleteSpace V₂] [NormedAddCommGroup A₂] [NormedSpace ℝ A₂] [CompleteSpace A₂]

/-- **The maps are local in the neck**: the anti-glued part is that of the two cylinders, and if the glued part of the two cylinders is `0`, they give nothing to the other two parts. -/
structure IsNeckLocal (E : (X × P) ≃L[ℝ] (X' × Q)) (N : X' ≃L[ℝ] (G × A₁)) (n : P ≃L[ℝ] (V₁ × A₁)) : Prop where
  anti : ∀ x p, (N (E (x, p)).1).2 = (n p).2
  glued : ∀ p, (n p).1 = 0 → (N (E (0, p)).1).1 = 0
  rest : ∀ p, (n p).1 = 0 → (E (0, p)).2 = 0

variable {T : FredholmOp X Y} {T' : FredholmOp X' Y'} {S : FredholmOp G G'} {U : FredholmOp P P'} {Z : FredholmOp Q Q'} {V : FredholmOp V₁ V₂} {A : FredholmOp A₁ A₂}
  {E : (X × P) ≃L[ℝ] (X' × Q)} {E' : (Y × P') ≃L[ℝ] (Y' × Q')} {N : X' ≃L[ℝ] (G × A₁)} {N' : Y' ≃L[ℝ] (G' × A₂)} {n : P ≃L[ℝ] (V₁ × A₁)} {n' : P' ≃L[ℝ] (V₂ × A₂)}

theorem IsNeckLocal.exists_exch (h : IsNeckLocal E N n) : ∃ M : (X × V₁) ≃L[ℝ] (G × Q), ∀ x p, M (x, (n p).1) = ((N (E (x, p)).1).1, (E (x, p)).2) :=
  Orientation.exists_exch ((E.trans (N.prodCongr (.refl ℝ Q))).trans (permE G A₁ Q)) n h.anti fun p hp => Prod.ext (h.glued p hp) (h.rest p hp)

/-- **The squares of the neck law**, for local maps. -/
theorem exists_square_of_local (hE : Near E E' (prodOp T U) (prodOp T' Z)) (hN : Near N N' T' (prodOp S A)) (hn : Near n n' U (prodOp V A)) (h : IsNeckLocal E N n) (h' : IsNeckLocal E' N' n') :
    ∃ (M : (X × V₁) ≃L[ℝ] (G × Q)) (M' : (Y × V₂) ≃L[ℝ] (G' × Q')) (_ : Near M M' (prodOp T V) (prodOp S Z)), IsSquare E N n M ∧ IsSquare E' N' n' M' := by
  obtain ⟨M, hM⟩ := h.exists_exch
  obtain ⟨M', hM'⟩ := h'.exists_exch
  have c1 := hE.trans (hN.sum (near_id Z))
  have c2 := c1.trans (near_perm S A Z)
  exact ⟨M, M', near_exch c2 hn hM hM', fun x p => ⟨hM x p, (h.anti x p).symm⟩, fun x p => ⟨hM' x p, (h'.anti x p).symm⟩⟩

end Square

/-! ## 3. Finite sums of complex orientations -/

universe u₁ u₂ v₁ v₂ w₁ w₂

section Pi

/-- `J_i` in every component. -/
def piJ {m : ℕ} {P : Fin m → Type*} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] (J : ∀ i, P i →L[ℝ] P i) : (∀ i, P i) →L[ℝ] ∀ i, P i := ContinuousLinearMap.pi fun i => J i ∘L ContinuousLinearMap.proj i

theorem piJ_apply {m : ℕ} {P : Fin m → Type*} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] (J : ∀ i, P i →L[ℝ] P i) (v : ∀ i, P i) (i : Fin m) : piJ J v i = J i (v i) := rfl

theorem piJ_sq {m : ℕ} {P : Fin m → Type*} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] {J : ∀ i, P i →L[ℝ] P i} (h : ∀ i v, J i (J i v) = -v) (v : ∀ i, P i) : piJ J (piJ J v) = -v := funext fun i => h i (v i)

/-- **The sum of the complex orientations** of finitely many operators is the complex orientation. -/
theorem piOr_cplxOr : ∀ {m : ℕ} {P : Fin m → Type u₁} {R : Fin m → Type u₂} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)] [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)] [∀ i, CompleteSpace (R i)] {T : ∀ i, FredholmOp (P i) (R i)}
    {J : ∀ i, P i →L[ℝ] P i} {J' : ∀ i, R i →L[ℝ] R i} (h : ∀ i v, J i (J i v) = -v) (h' : ∀ i v, J' i (J' i v) = -v) (hc : ∀ i, IsCompactOperator ((T i).1 ∘L J i - J' i ∘L (T i).1)),
    ∃ k : IsCompactOperator ((piF T).1 ∘L piJ J - piJ J' ∘L (piF T).1), piOr (fun i => cplxOr (h i) (h' i) (hc i)) = cplxOr (piJ_sq h) (piJ_sq h') k
  | 0, P, R, _, _, _, _, _, _, T, J, J', h, h', _ => by
    have e : ∀ v, (piF T).1 (piJ J v) = piJ J' ((piF T).1 v) := fun v => Subsingleton.elim _ _
    have e0 : (piF T).1 ∘L piJ J - piJ J' ∘L (piF T).1 = 0 := ContinuousLinearMap.ext fun v => Subsingleton.elim _ _
    have k : IsCompactOperator ((piF T).1 ∘L piJ J - piJ J' ∘L (piF T).1) := by rw [e0]; exact isCompactOperator_zero
    refine ⟨k, ?_⟩
    rw [cplxOr_of_complex _ _ k e]
    exact (p1ohDet_isIso (isIso_piF fun i => i.elim0) (piJ_sq h) (piJ_sq h') e).symm
  | m + 1, P, R, _, _, _, _, _, _, T, J, J', h, h', hc => by
    obtain ⟨k₁, e₁⟩ := piOr_cplxOr (fun i : Fin m => h i.succ) (fun i => h' i.succ) fun i => hc i.succ
    have k₂ := isCompactOperator_prodJ (hc 0) k₁
    have g : ∀ v, consE P ((J 0).prodMap (piJ fun i : Fin m => J i.succ) v) = piJ J (consE P v) := fun v => funext fun i => by cases i using Fin.cases <;> rfl
    have g' : ∀ v, consE R ((J' 0).prodMap (piJ fun i : Fin m => J' i.succ) v) = piJ J' (consE R v) := fun v => funext fun i => by cases i using Fin.cases <;> rfl
    have s := conjOp_spec (consE P) (consE R) (prodOp (T 0) (piF fun i => T i.succ))
    have k : IsCompactOperator ((piF T).1 ∘L piJ J - piJ J' ∘L (piF T).1) := by
      refine (congrArg (fun f : (∀ i, P i) → ∀ i, R i => IsCompactOperator f) (funext fun v => ?_)).mp ((k₂.comp_clm ((consE P).symm : (∀ i, P i) →L[ℝ] _)).clm_comp ((consE R : _ →L[ℝ] ∀ i, R i)))
      obtain ⟨w, rfl⟩ := (consE P).surjective v
      change consE R ((prodOp (T 0) (piF fun i => T i.succ)).1 ((J 0).prodMap (piJ fun i : Fin m => J i.succ) ((consE P).symm (consE P w))) - (J' 0).prodMap (piJ fun i : Fin m => J' i.succ) ((prodOp (T 0) (piF fun i => T i.succ)).1 ((consE P).symm (consE P w)))) = (piF T).1 (piJ J (consE P w)) - piJ J' ((piF T).1 (consE P w))
      rw [(consE P).symm_apply_apply, map_sub, ← g, g', ← s, ← s]; rfl
    refine ⟨k, ?_⟩
    rw [← glue_cons, e₁, sumRay_cplxOr]
    exact glue_cplxOr _ _ _ _ _ _ _ g g'

end Pi

/-! ## 4. The neck law -/

section Main

variable {m : ℕ} {K : Fin m → Type v₁} {X Y G G' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G']
  [∀ i, NormedAddCommGroup (K i)] [∀ i, NormedSpace ℝ (K i)] [∀ i, FiniteDimensional ℝ (K i)] [∀ i, CompleteSpace (K i)] {P : Fin m → Type u₁} {R : Fin m → Type u₂} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)] [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)] [∀ i, CompleteSpace (R i)]
  {T T' : FredholmOp X Y} {U Z : ∀ i, FredholmOp (P i) (R i)} {e : (X × ∀ i, P i) ≃L[ℝ] (X × ∀ i, P i)} {e' : (Y × ∀ i, R i) ≃L[ℝ] (Y × ∀ i, R i)}
  {V : Fin m → Type v₁} {A : Fin m → Type w₁} {V' : Fin m → Type v₂} {A' : Fin m → Type w₂} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] [∀ i, CompleteSpace (V i)] [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℝ (A i)] [∀ i, CompleteSpace (A i)]
  [∀ i, NormedAddCommGroup (V' i)] [∀ i, NormedSpace ℝ (V' i)] [∀ i, CompleteSpace (V' i)] [∀ i, NormedAddCommGroup (A' i)] [∀ i, NormedSpace ℝ (A' i)] [∀ i, CompleteSpace (A' i)]
  {W : ∀ i, FredholmOp (V i) (V' i)} {Q : ∀ i, FredholmOp (A i) (A' i)} {S : FredholmOp G G'}
  {n : ∀ i, (K i × P i) ≃L[ℝ] (V i × A i)} {n' : ∀ i, R i ≃L[ℝ] (V' i × A' i)} {N : ((∀ i, K i) × X) ≃L[ℝ] (G × ∀ i, A i)} {N' : Y ≃L[ℝ] (G' × ∀ i, A' i)}
  {JX : X →L[ℝ] X} {JY : Y →L[ℝ] Y} {JG : G →L[ℝ] G} {JG' : G' →L[ℝ] G'} {JK : ∀ i, K i →L[ℝ] K i} {JP : ∀ i, P i →L[ℝ] P i} {JR : ∀ i, R i →L[ℝ] R i} {JV : ∀ i, V i →L[ℝ] V i} {JV' : ∀ i, V' i →L[ℝ] V' i}

/-- **The neck law for local maps.** As in `totGlueOr_of_squares`; the operators `T`, `W_i`, `S`, `Z_i` with the loops `0` are complex linear up to compact operators and have their complex orientations. Instead of the exchange `M` and the squares one has the properties of `e`, `N`, `n_i` in the neck, and that `e`, `n_i` and `N` are complex linear on the parts which are used.
Then the total gluing `N` takes the orientation `κ ∧ r'` of `T'` with the constants to the complex orientation of `S`. There is no sign. -/
theorem totGlueOr_of_local (h : Near e e' (prodOp T (piF U)) (prodOp T' (piF Z))) (hK : ∀ i, Even (finrank ℝ (K i))) (hU : ∀ i, Even (par (U i))) (B : ∀ i, K i →L[ℝ] R i) (B' : (∀ i, K i) →L[ℝ] Y) (L : (∀ i, K i) →L[ℝ] X × ∀ i, P i)
    (hN : Near N N' (colsOp B' T') (prodOp S (piF Q))) (hn : ∀ i, Near (n i) (n' i) (colsOp (B i) (U i)) (prodOp (W i) (Q i))) (h₀ : ∀ i, IsIso (Q i))
    (anti : ∀ x k p i, (N (k, (e (x, p) + L k).1)).2 i = (n i (k i, p i)).2) (glued : ∀ k p, (∀ i, (n i (k i, p i)).1 = 0) → (N (k, (e (0, p) + L k).1)).1 = 0 ∧ (e (0, p) + L k).2 = 0)
    (anti' : ∀ y q i, (N' (e' (y, q)).1).2 i = (n' i (q i)).2) (glued' : ∀ q, (∀ i, (n' i (q i)).1 = 0) → (N' (e' (0, q)).1).1 = 0 ∧ (e' (0, q)).2 = 0)
    (hX : ∀ v, JX (JX v) = -v) (hY : ∀ v, JY (JY v) = -v) (hG : ∀ v, JG (JG v) = -v) (hG' : ∀ v, JG' (JG' v) = -v) (hP : ∀ i v, JP i (JP i v) = -v) (hR : ∀ i v, JR i (JR i v) = -v) (hV : ∀ i v, JV i (JV i v) = -v) (hV' : ∀ i v, JV' i (JV' i v) = -v)
    (cT : IsCompactOperator (T.1 ∘L JX - JY ∘L T.1)) (cS : IsCompactOperator (S.1 ∘L JG - JG' ∘L S.1)) (cZ : ∀ i, IsCompactOperator ((Z i).1 ∘L JP i - JR i ∘L (Z i).1)) (cW : ∀ i, IsCompactOperator ((W i).1 ∘L JV i - JV' i ∘L (W i).1))
    (jn : ∀ i k p, (n i (JK i k, JP i p)).1 = JV i (n i (k, p)).1) (jn' : ∀ i q, (n' i (JR i q)).1 = JV' i (n' i q).1)
    (jN : ∀ x k p, (N (piJ JK k, (e (JX x, piJ JP p) + L (piJ JK k)).1)).1 = JG (N (k, (e (x, p) + L k).1)).1) (je : ∀ x k p, (e (JX x, piJ JP p) + L (piJ JK k)).2 = piJ JP (e (x, p) + L k).2)
    (jN' : ∀ y q, (N' (e' (JY y, piJ JR q)).1).1 = JG' (N' (e' (y, q)).1).1) (je' : ∀ y q, (e' (JY y, piJ JR q)).2 = piJ JR (e' (y, q)).2)
    {r' : Or T'} {u : ∀ i, Or (U i)} {κ : ∀ i, Or (zK (K i))} (e₁ : glue h (sumRay (cplxOr hX hY cT) (piOr u)) = sumRay r' (piOr fun i => cplxOr (hP i) (hR i) (cZ i))) (e₂ : ∀ i, glue (hn i) (colsOr (B i) (κ i) (u i)) = sumRay (cplxOr (hV i) (hV' i) (cW i)) (unitOr (h₀ i))) :
    totGlueOr hN (isIso_piF h₀) (colsOr B' (piK κ) r') = cplxOr hG hG' cS := by
  obtain ⟨E, E', hE, t1, t2, t3⟩ := exists_constE h hK hU B B' L κ e₁
  obtain ⟨p, q⟩ := glue_piOr_sum hn (fun i => by rw [(h₀ i).par]; exact Even.zero) e₂
  rw [piOr_unit] at q
  obtain ⟨M, M', hM, s, s'⟩ := exists_square_of_local hE hN p
    ⟨fun x w => by rw [t1, pairE_apply]; exact funext fun i => anti x _ _ i, fun w hw => by rw [t1]; exact (glued _ _ fun i => congrFun hw i).1, fun w hw => by rw [t1]; exact (glued (fun i => (w i).1) _ fun i => congrFun hw i).2⟩
    ⟨fun y w => by rw [t2, pairE_apply]; exact funext fun i => anti' y _ i, fun w hw => by rw [t2]; exact (glued' _ fun i => congrFun hw i).1, fun w hw => by rw [t2]; exact (glued' _ fun i => congrFun hw i).2⟩
  obtain ⟨k₁, f₁⟩ := piOr_cplxOr hV hV' cW
  obtain ⟨k₂, f₂⟩ := piOr_cplxOr hP hR cZ
  refine totGlueOr_of_square s s' hE hN p hM (isIso_piF h₀) t3 q ?_
  rw [f₁, f₂, sumRay_cplxOr, sumRay_cplxOr]
  refine glue_cplxOr _ _ _ _ _ _ _ (fun v => ?_) fun v => ?_
  · obtain ⟨x, v⟩ := v
    obtain ⟨w, hw⟩ := (pairE n).surjective (v, 0)
    have a1 : (pairE n w).1 = v := congrArg Prod.fst hw
    have a2 : (pairE n fun i => (JK i (w i).1, JP i (w i).2)).1 = piJ JV v := by rw [← a1]; exact funext fun i => jn i _ _
    have b1 := (s x w).1
    have b2 := (s (JX x) fun i => (JK i (w i).1, JP i (w i).2)).1
    rw [a1, t1] at b1
    rw [a2, t1] at b2
    change M (JX x, piJ JV v) = (JG (M (x, v)).1, piJ JP (M (x, v)).2)
    rw [b1, b2]
    exact Prod.ext (jN x _ _) (je x _ _)
  · obtain ⟨x, v⟩ := v
    obtain ⟨w, hw⟩ := (pairE n').surjective (v, 0)
    have a1 : (pairE n' w).1 = v := congrArg Prod.fst hw
    have a2 : (pairE n' (piJ JR w)).1 = piJ JV' v := by rw [← a1]; exact funext fun i => jn' i _
    have b1 := (s' x w).1
    have b2 := (s' (JY x) (piJ JR w)).1
    rw [a1, t2] at b1
    rw [a2, t2] at b2
    change M' (JY x, piJ JV' v) = (JG' (M' (x, v)).1, piJ JR (M' (x, v)).2)
    rw [b1, b2]
    exact Prod.ext (jN' x _) (je' x _)

end Main

end SFT.Orientation
