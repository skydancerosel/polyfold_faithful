import SFT.Orientation.EndExchange
import SFT.Orientation.NeckLaw
import SFT.Orientation.GlueHat
import SFT.Orientation.MatchConst

/-!
# The exchange at pairs of ends

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*.

The ends of an operator are given in pairs, a negative and a positive end of one orbit. The ends of a pair are exchanged one after the other, the negative end first, and the pairs one after the other.

* `glue_near_hat`: the exchange at one end, by the total gluing map, without a sign.
* `pairX`: the exchange at the two ends of a pair; **`glue_pairX`**: its action on orientations.
* `IsAt`: an exchange which acts only at the points of a set `D`; `pairX_local`, **`simE_local`**: the values of the exchange at all pairs.
* `pairList`: the order of the ends, the last one first; **`EndExchange.Glued.pairs`**: the exchange at all pairs takes `c ⊕ ⨁ (u⁻_i ⊕ u⁺_i)` to `r ⊕ ⨁ (z⁻_i ⊕ z⁺_i)`, `r` the orientation for this order.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Module Polyfold

noncomputable section

namespace SFT.Orientation

open SFT.Fredholm

/-! ## 1. One end -/

section One

variable {X₁ X₂ X₃ X₀ Y₁ Y₂ Y₃ Y₀ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [CompleteSpace X₃] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃] [CompleteSpace Y₃] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [CompleteSpace Y₀]

/-- **The exchange at one end through the total gluing map has no sign**, if the operator `T₀` is even. -/
theorem glue_near_hat {R : Splice X₁ X₂ X₃ X₀} {R' : Splice Y₁ Y₂ Y₃ Y₀} {T₁ : FredholmOp X₁ Y₁} {T₂ : FredholmOp X₂ Y₂} {T₃ : FredholmOp X₃ Y₃} {T₀ : FredholmOp X₀ Y₀} (h : SpliceCpt R R' T₁ T₂ T₃ T₀) (h0 : Even (par T₀)) {r : Or T₁} {r' : Or T₂} {q : Or T₃} {z : Or T₀}
    (e : spliceOr h r r' = sumRay q z) : glue h.near_hat (sumRay r r') = sumRay q z := by
  have e1 := glue_glue (near_of_eq (flipLast_comm T₁ T₂)) h.near ((near_of_eq (flipLast_comm T₁ T₂)).trans h.near) (sumRay r r')
  have e2 := glue_glue ((near_of_eq (flipLast_comm T₁ T₂)).trans h.near) (near_of_eq (flipLast_comm T₃ T₀)) h.near_hat (sumRay r r')
  rw [← e1] at e2
  refine e2.symm.trans ?_
  have a1 : glue (near_of_eq (flipLast_comm T₁ T₂)) (sumRay r r') = sgn (par T₂) (sumRay r r') := (glue_eq_conjOr _ (flipLast_comm T₁ T₂) _).trans (conjOr_neg_right _ r r')
  have a2 : glue (near_of_eq (flipLast_comm T₃ T₀)) (sumRay q z) = sumRay q z := (glue_eq_conjOr _ (flipLast_comm T₃ T₀) _).trans ((conjOr_neg_right _ q z).trans (sgn_of_even h0 _))
  rw [a1, glue_sgn, show sgn (par T₂) (glue h.near (sumRay r r')) = sumRay q z from e, a2]

end One

/-! ## 2. The two ends of a pair -/

section Pair

variable {X P Q : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- **The exchanges `e₀` and then `e₁`**, each at its own place. -/
def pairX (e₀ : (X × P) ≃L[ℝ] (X × P)) (e₁ : (X × Q) ≃L[ℝ] (X × Q)) : (X × (P × Q)) ≃L[ℝ] (X × (P × Q)) :=
  ((((ContinuousLinearEquiv.prodAssoc ℝ X P Q).symm.trans (e₀.prodCongr (ContinuousLinearEquiv.refl ℝ Q))).trans (permE X P Q)).trans ((e₁.prodCongr (ContinuousLinearEquiv.refl ℝ P)).trans (permE X Q P))).trans (ContinuousLinearEquiv.prodAssoc ℝ X P Q)

theorem pairX_apply (e₀ : (X × P) ≃L[ℝ] (X × P)) (e₁ : (X × Q) ≃L[ℝ] (X × Q)) (x : X) (p : P) (q : Q) : pairX e₀ e₁ (x, (p, q)) = ((e₁ ((e₀ (x, p)).1, q)).1, ((e₀ (x, p)).2, (e₁ ((e₀ (x, p)).1, q)).2)) := rfl

variable [CompleteSpace X] [CompleteSpace P] [CompleteSpace Q] {Y P' Q' : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup P'] [NormedSpace ℝ P'] [CompleteSpace P'] [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] [CompleteSpace Q']
  {e₀ : (X × P) ≃L[ℝ] (X × P)} {e₁ : (X × Q) ≃L[ℝ] (X × Q)} {e₀' : (Y × P') ≃L[ℝ] (Y × P')} {e₁' : (Y × Q') ≃L[ℝ] (Y × Q')} {T T₁ T₂ : FredholmOp X Y} {U Z : FredholmOp P P'} {U' Z' : FredholmOp Q Q'}

/-- **The exchange at a pair and the orientations.** There is no sign, if the operators `Z`, `Z'` are even. -/
theorem glue_pairX (h₀ : Near e₀ e₀' (prodOp T U) (prodOp T₁ Z)) (h₁ : Near e₁ e₁' (prodOp T₁ U') (prodOp T₂ Z')) (hZ : Even (par Z)) {r : Or T} {r₁ : Or T₁} {r₂ : Or T₂} {u : Or U} {u' : Or U'} {z : Or Z} {z' : Or Z'}
    (g₀ : glue h₀ (sumRay r u) = sumRay r₁ z) (g₁ : glue h₁ (sumRay r₁ u') = sumRay r₂ z') :
    ∃ h : Near (pairX e₀ e₁) (pairX e₀' e₁') (prodOp T (prodOp U U')) (prodOp T₂ (prodOp Z Z')), glue h (sumRay r (sumRay u u')) = sumRay r₂ (sumRay z z') := by
  have a1 := (near_assoc T U U').symm
  have a2 := h₀.sum (near_id U')
  have a3 := near_perm T₁ Z U'
  have a4 := h₁.sum (near_id Z)
  have a5 := near_perm T₂ Z' Z
  have a6 := near_assoc T₂ Z Z'
  have c2 := a1.trans a2
  have c3 := c2.trans a3
  have c4 := c3.trans a4
  have c5 := c4.trans a5
  have c6 := c5.trans a6
  have c7 : Near (pairX e₀ e₁) (pairX e₀' e₁') (prodOp T (prodOp U U')) (prodOp T₂ (prodOp Z Z')) := c6.congr (fun _ => rfl) fun _ => rfl
  refine ⟨c7, ?_⟩
  rw [← glue_congr c6 c7 (fun _ => rfl) (fun _ => rfl), ← glue_glue c5 a6 c6, ← glue_glue c4 a5 c5, ← glue_glue c3 a4 c4, ← glue_glue c2 a3 c3, ← glue_glue a1 a2 c2, glue_assoc_symm, glue_sum h₀ (near_id U') a2, glue_refl, g₀, glue_perm, sgn_of_even (hZ.mul_right _),
    glue_sum h₁ (near_id Z) a4, glue_refl, g₁, glue_perm, sgn_of_even (hZ.mul_left _), glue_assoc]

end Pair

/-! ## 3. The values -/

section Values

universe u₁

variable {X Y F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **The exchange `e` acts only at the points of `D`**; `v y x` is the value of `x` at `y`. -/
structure IsAt (v : Y → X → F) (D : Set Y) {P : Type*} (e : X × P → X × P) : Prop where
  off : ∀ x p, ∀ y ∉ D, v y (e (x, p)).1 = v y x
  dep : ∀ x x' p, (∀ y ∈ D, v y x = v y x') → (e (x, p)).2 = (e (x', p)).2 ∧ ∀ y ∈ D, v y (e (x, p)).1 = v y (e (x', p)).1

variable {v : Y → X → F}

section

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] {D₀ D₁ : Set Y} {e₀ : (X × P) ≃L[ℝ] (X × P)} {e₁ : (X × Q) ≃L[ℝ] (X × Q)}

/-- The values of the exchange at a pair. -/
theorem pairX_local (h₀ : IsAt v D₀ e₀) (h₁ : IsAt v D₁ e₁) (hd : Disjoint D₀ D₁) (x : X) (p : P) (q : Q) :
    (pairX e₀ e₁ (x, (p, q))).2 = ((e₀ (x, p)).2, (e₁ (x, q)).2) ∧ (∀ y ∈ D₀, v y (pairX e₀ e₁ (x, (p, q))).1 = v y (e₀ (x, p)).1) ∧ ∀ y ∈ D₁, v y (pairX e₀ e₁ (x, (p, q))).1 = v y (e₁ (x, q)).1 := by
  have h := h₁.dep (e₀ (x, p)).1 x q fun y hy => h₀.off _ _ y (hd.notMem_of_mem_right hy)
  rw [pairX_apply]
  exact ⟨Prod.ext rfl h.1, fun y hy => h₁.off _ _ y (hd.notMem_of_mem_left hy), h.2⟩

theorem IsAt.pair (h₀ : IsAt v D₀ e₀) (h₁ : IsAt v D₁ e₁) (hd : Disjoint D₀ D₁) : IsAt v (D₀ ∪ D₁) (pairX e₀ e₁) where
  off x p y hy := by
    rw [mem_union, not_or] at hy
    exact (h₁.off _ _ y hy.2).trans (h₀.off _ _ y hy.1)
  dep x x' p hx := by
    obtain ⟨p, q⟩ := p
    obtain ⟨a1, a2, a3⟩ := pairX_local h₀ h₁ hd x p q
    obtain ⟨b1, b2, b3⟩ := pairX_local h₀ h₁ hd x' p q
    have c0 := h₀.dep x x' p fun y hy => hx y (Or.inl hy)
    have c1 := h₁.dep x x' q fun y hy => hx y (Or.inr hy)
    refine ⟨by rw [a1, b1, c0.1, c1.1], fun y hy => ?_⟩
    rcases hy with hy | hy
    · rw [a2 y hy, b2 y hy, c0.2 y hy]
    · rw [a3 y hy, b3 y hy, c1.2 y hy]

end

/-- **The values of the exchange at all places**, if the sets `D_i` are disjoint. -/
theorem simE_local : ∀ {m : ℕ} {P : Fin m → Type u₁} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] {D : Fin m → Set Y} {e : ∀ i, (X × P i) ≃L[ℝ] (X × P i)} (_ : ∀ i, IsAt v (D i) (e i)) (_ : ∀ i j, i ≠ j → Disjoint (D i) (D j)) (x : X) (p : ∀ i, P i),
    (∀ i, (simE e (x, p)).2 i = (e i (x, p i)).2) ∧ (∀ i, ∀ y ∈ D i, v y (simE e (x, p)).1 = v y (e i (x, p i)).1) ∧ ∀ y, (∀ i, y ∉ D i) → v y (simE e (x, p)).1 = v y x
  | 0, _, _, _, _, _, _, _, _, _ => ⟨fun i => i.elim0, fun i => i.elim0, fun _ _ => rfl⟩
  | m + 1, P, _, _, D, e, he, hd, x, p => by
    obtain ⟨h1, h2, h3⟩ := simE_local (fun i : Fin m => he i.succ) (fun i j hij => hd i.succ j.succ fun h => hij (Fin.succ_injective _ h)) (e 0 (x, p 0)).1 fun i => p i.succ
    have k : ∀ i : Fin m, _ := fun i => (he i.succ).dep (e 0 (x, p 0)).1 x (p i.succ) fun y hy => (he 0).off _ _ y ((hd 0 i.succ (Fin.succ_ne_zero i).symm).notMem_of_mem_right hy)
    rw [simE_succ]
    refine ⟨fun i => ?_, fun i y hy => ?_, fun y hy => (h3 y fun i => hy i.succ).trans ((he 0).off _ _ y (hy 0))⟩
    · cases i using Fin.cases with
      | zero => rfl
      | succ i => exact (h1 i).trans (k i).1
    · cases i using Fin.cases with
      | zero => exact h3 y fun i => (hd 0 i.succ (Fin.succ_ne_zero i).symm).notMem_of_mem_left hy
      | succ i => exact (h2 i y hy).trans ((k i).2 y hy)

end Values

/-! ## 4. The order of the ends -/

section Order

variable {ι : Type*}

/-- **The order of the ends of the pairs**, the last one first: `x⁺_{n-1}, x⁻_{n-1}, …, x⁺_0, x⁻_0`. Here `x⁺_i` is `x true i` and `x⁻_i` is `x false i`. -/
def pairList : ∀ {n : ℕ}, (Bool → Fin n → ι) → List ι
  | 0, _ => []
  | n + 1, x => x true (Fin.last n) :: x false (Fin.last n) :: pairList fun b (i : Fin n) => x b i.castSucc

theorem mem_pairList : ∀ {n : ℕ} {x : Bool → Fin n → ι} {y : ι}, y ∈ pairList x ↔ ∃ b i, x b i = y
  | 0, x, y => ⟨fun h => absurd h (List.not_mem_nil), fun ⟨_, i, _⟩ => i.elim0⟩
  | n + 1, x, y => by
    rw [pairList, List.mem_cons, List.mem_cons, mem_pairList]
    constructor
    · rintro (h | h | ⟨b, i, h⟩)
      · exact ⟨_, _, h.symm⟩
      · exact ⟨_, _, h.symm⟩
      · exact ⟨_, _, h⟩
    · rintro ⟨b, i, h⟩
      cases i using Fin.lastCases with
      | last => cases b
                · exact Or.inr (Or.inl h.symm)
                · exact Or.inl h.symm
      | cast i => exact Or.inr (Or.inr ⟨b, i, h⟩)

theorem nodup_pairList : ∀ {n : ℕ} {x : Bool → Fin n → ι} (_ : ∀ b i b' i', x b i = x b' i' → b = b' ∧ i = i'), (pairList x).Nodup
  | 0, _, _ => List.nodup_nil
  | n + 1, x, hx => by
    have h1 : ∀ b, x b (Fin.last n) ∉ pairList fun b (i : Fin n) => x b i.castSucc := fun b h => by
      obtain ⟨b', i, h2⟩ := mem_pairList.1 h
      exact (Fin.castSucc_lt_last i).ne (hx _ _ _ _ h2).2
    refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_cons.2 ⟨h1 false, nodup_pairList fun b i b' i' h => ?_⟩⟩
    · rcases List.mem_cons.1 h with h | h
      · exact Bool.noConfusion (hx _ _ _ _ h).1
      · exact h1 true h
    · exact ⟨(hx _ _ _ _ h).1, Fin.castSucc_injective _ (hx _ _ _ _ h).2⟩

universe u₁ u₂

variable [DecidableEq ι] {E F : Type*} {P R : ι → Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)] [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)] [∀ i, CompleteSpace (R i)] {D : EndExchange ι E F P R} {𝔬 : D.Start}

set_option maxHeartbeats 1000000 in
/-- **The exchange at all pairs.** `e_{b,i}` is the exchange at the end `x_{b,i}` in the coordinates of the pair, for all sets of ends which have been exchanged before. -/
theorem EndExchange.Glued.pairs {n : ℕ} {x : Bool → Fin n → ι} (hx : ∀ b i b' i', x b i = x b' i' → b = b' ∧ i = i') {Q : Fin n → Type u₁} {Q' : Fin n → Type u₂} [∀ i, NormedAddCommGroup (Q i)] [∀ i, NormedSpace ℝ (Q i)] [∀ i, CompleteSpace (Q i)] [∀ i, NormedAddCommGroup (Q' i)] [∀ i, NormedSpace ℝ (Q' i)]
    [∀ i, CompleteSpace (Q' i)] {U Z : Bool → ∀ i, FredholmOp (Q i) (Q' i)} {e : Bool → ∀ i, (E × Q i) ≃L[ℝ] (E × Q i)} {e' : Bool → ∀ i, (F × Q' i) ≃L[ℝ] (F × Q' i)} {u : ∀ b i, Or (U b i)} {z : ∀ b i, Or (Z b i)} (hZ : ∀ b i, Even (par (Z b i)))
    (H : ∀ b i s s' (hi : x b i ∉ s) (hs : insert (x b i) s = s'), ∃ h : Near (e b i) (e' b i) (prodOp (D.T s) (U b i)) (prodOp (D.T s') (Z b i)), ∀ r r', spliceOr (D.cpt s s' (x b i) hi hs) r (𝔬.u (x b i)) = sumRay r' (𝔬.z (x b i)) → glue h (sumRay r (u b i)) = sumRay r' (z b i))
    {s : Finset ι} {r : Or (D.T s)} (hr : EndExchange.Glued 𝔬 (pairList x) s r) :
    ∃ h : Near (simE (P := fun i => Q i × Q i) fun i => pairX (e false i) (e true i)) (simE (P := fun i => Q' i × Q' i) fun i => pairX (e' false i) (e' true i))
        (prodOp (D.T ∅) (piF (P := fun i => Q i × Q i) (R := fun i => Q' i × Q' i) fun i => prodOp (U false i) (U true i))) (prodOp (D.T s) (piF (P := fun i => Q i × Q i) (R := fun i => Q' i × Q' i) fun i => prodOp (Z false i) (Z true i))),
      glue h (sumRay 𝔬.c (piOr (P := fun i => Q i × Q i) (R := fun i => Q' i × Q' i) fun i => sumRay (u false i) (u true i))) = sumRay r (piOr (P := fun i => Q i × Q i) (R := fun i => Q' i × Q' i) fun i => sumRay (z false i) (z true i)) := by
  let L : Fin (n + 1) → List ι := fun j => pairList fun b (i : Fin j.1) => x b (i.castLE (Nat.lt_succ_iff.1 j.2))
  have hL : ∀ i : Fin n, L i.succ = x true i :: x false i :: L i.castSucc := fun i => rfl
  have nd : ∀ j, (L j).Nodup := fun j => nodup_pairList fun b i b' i' h => ⟨(hx _ _ _ _ h).1, Fin.castLE_injective _ (hx _ _ _ _ h).2⟩
  choose ρ hρ _ using fun j => exists_unique_glued 𝔬 (nd j) (s := (L j).toFinset) rfl
  have step : ∀ i : Fin n, ∃ h : Near (pairX (e false i) (e true i)) (pairX (e' false i) (e' true i)) (prodOp (D.T (L i.castSucc).toFinset) (prodOp (U false i) (U true i))) (prodOp (D.T (L i.succ).toFinset) (prodOp (Z false i) (Z true i))),
      glue h (sumRay (ρ i.castSucc) (sumRay (u false i) (u true i))) = sumRay (ρ i.succ) (sumRay (z false i) (z true i)) := fun i => by
    have h1 : EndExchange.Glued 𝔬 (x true i :: x false i :: L i.castSucc) (L i.succ).toFinset (ρ i.succ) := hρ i.succ
    obtain ⟨s₁, i₁, e₁, r₁, ⟨s₀, i₀, e₀, r₀, h2, g₀⟩, g₁⟩ := h1
    obtain rfl : (L i.castSucc).toFinset = s₀ := h2.mem.2
    obtain rfl := h2.unique (hρ i.castSucc)
    obtain ⟨k₀, l₀⟩ := H false i _ _ i₀ e₀
    obtain ⟨k₁, l₁⟩ := H true i _ _ i₁ e₁
    exact glue_pairX k₀ k₁ (hZ false i) (l₀ _ _ g₀) (l₁ _ _ g₁)
  choose N hN using step
  obtain ⟨h, g⟩ := glue_simE (P := fun i => Q i × Q i) (R := fun i => Q' i × Q' i) (T := fun j => D.T (L j).toFinset) N (fun i => by rw [par_sum]; exact (hZ _ _).add (hZ _ _)) (r := ρ) hN
  obtain rfl : (L (Fin.last n)).toFinset = s := hr.mem.2
  have e1 : ρ (Fin.last n) = r := (hρ (Fin.last n)).unique hr
  have e0 : ρ 0 = 𝔬.c := (hρ 0).unique ⟨rfl, rfl⟩
  refine ⟨h, ?_⟩
  rw [← e0, ← e1]; exact g

end Order

end SFT.Orientation
