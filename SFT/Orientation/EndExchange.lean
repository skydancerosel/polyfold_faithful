import SFT.Orientation.SpliceLaws
import SFT.Algebra.Koszul

/-!
# The orientation of an operator with several ends

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (coherent orientations, Theorem 1.8.6 and the change of the numbering of the punctures); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.

An operator on a surface with cylindrical ends has at each end an asymptotic loop. For a set `s` of ends let `T_s` be the operator which has the given loops at the ends in `s`, and the loop `0` at the other ends. The operators `U_i` and `Z_i` belong to one end, with the given loop and with the loop `0`. The rotation of the cut-off maps at the end `i` takes `T_s ⊕ U_i` to `T_{s ∪ i} ⊕ Z_i`, up to compact operators. So the orientation of `T_∅`, and those of `U_i` and `Z_i`, give an orientation of `T_s` for each order of the ends of `s`: `o(T_∅) ⊗ o_{x_1} ⊗ … ⊗ o_{x_n}`.

* `EndExchange`: these data, without a surface.
* `EndExchange.Glued l s r`: `r` is the orientation of `T_s` for the order `l`; the end which comes last stands first in `l`.
* **`EndExchange.exists_unique_glued`**: existence and uniqueness.
* `EndExchange.Glued.change`: other orientations at the ends.
* **`EndExchange.Glued.perm`**: another order of the ends changes the orientation by the Koszul sign.
* **`EndExchange.Glued.map`**: maps between two such systems which are compatible with the exchanges preserve the orientations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module Polyfold Topology SFT.Fredholm

noncomputable section

namespace SFT.Orientation

/-! ## 1. Signs in `ℤ/2` -/

section Sign

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {T : FredholmOp E F}

/-- The sign `(-1)^a` for `a ∈ ℤ/2`. -/
def sgZ (a : ZMod 2) (r : Or T) : Or T := sgn a.val r

theorem sgZ_cast (n : ℕ) (r : Or T) : sgZ (n : ZMod 2) r = sgn n r := by
  refine sgn_congr ?_ r
  rw [ZMod.val_natCast, Nat.even_add]
  exact Nat.even_iff.trans ((by rw [Nat.mod_mod] : n % 2 % 2 = 0 ↔ n % 2 = 0).trans Nat.even_iff.symm)

theorem sgZ_zero (r : Or T) : sgZ 0 r = r := sgn_of_even (by simp) r

theorem sgZ_sgZ (a b : ZMod 2) (r : Or T) : sgZ a (sgZ b r) = sgZ (a + b) r := by
  obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective a
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective b
  rw [sgZ_cast, sgZ_cast, sgn_sgn, ← Nat.cast_add, sgZ_cast]

end Sign

/-- The Koszul sign for words read from the end. -/
theorem koszulExp_reverse {L : Type*} (π : L → ZMod 2) {a b : List L} (h : a.Perm b) (ha : a.Nodup) : Weyl.koszulExp π a.reverse b.reverse = Weyl.koszulExp π a b := by
  induction h with
  | nil => rfl
  | @cons x a b h ih =>
    have h1 := ih (List.nodup_cons.1 ha).2
    have e1 := Weyl.koszulExp_append π [] [x] ((List.reverse_perm a).trans (h.trans (List.reverse_perm b).symm)) (by simpa using (List.nodup_reverse.2 ha))
    have e2 := Weyl.koszulExp_append π [x] [] h (by simpa using ha)
    simp only [List.nil_append, List.append_nil, List.singleton_append] at e1 e2
    rw [List.reverse_cons, List.reverse_cons, e1, h1, e2]
  | swap x y l =>
    have p : ([y] ++ [x]).Perm ([x] ++ [y]) := List.perm_append_comm
    have e1 := Weyl.koszulExp_append π l.reverse [] p.symm (by simpa using (List.nodup_reverse.2 ha))
    have e2 := Weyl.koszulExp_append π [] l p (by simpa using ha)
    have n1 : ([y] ++ [x]).Nodup := by
      have := (List.nodup_cons.1 ha).1
      simp only [List.mem_cons, not_or] at this
      simpa using this.1
    simp only [List.nil_append, List.append_nil] at e1 e2
    rw [show (y :: x :: l).reverse = l.reverse ++ ([x] ++ [y]) by simp, show (x :: y :: l).reverse = l.reverse ++ ([y] ++ [x]) by simp, e1]
    exact (Weyl.koszulExp_comm π p.symm (p.nodup_iff.1 n1)).trans e2.symm
  | trans h1 h2 i1 i2 =>
    have hb := h1.nodup_iff.1 ha
    rw [Weyl.koszulExp_trans π ((List.reverse_perm _).trans (h1.trans (List.reverse_perm _).symm)) ((List.reverse_perm _).trans (h2.trans (List.reverse_perm _).symm)) (List.nodup_reverse.2 ha), i1 ha, i2 hb, Weyl.koszulExp_trans π h1 h2 ha]

/-! ## 2. The exchange at one end -/

section One

variable {X₁ X₂ X₃ X₀ Y₁ Y₂ Y₃ Y₀ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace X₃] [CompleteSpace X₀] [CompleteSpace Y₁] [CompleteSpace Y₂] [CompleteSpace Y₃] [CompleteSpace Y₀]
  {R : Splice X₁ X₂ X₃ X₀} {R' : Splice Y₁ Y₂ Y₃ Y₀} {T₁ : FredholmOp X₁ Y₁} {T₂ : FredholmOp X₂ Y₂} {T₃ : FredholmOp X₃ Y₃} {T₀ : FredholmOp X₀ Y₀}

theorem spliceOr_sgn_left (h : SpliceCpt R R' T₁ T₂ T₃ T₀) (n : ℕ) (r : Or T₁) (r' : Or T₂) : spliceOr h (sgn n r) r' = sgn n (spliceOr h r r') := by
  rw [spliceOr, spliceOr, sumRay_sgn_left, glue_sgn, sgn_sgn, sgn_sgn, add_comm]

theorem spliceOr_sgZ_left (h : SpliceCpt R R' T₁ T₂ T₃ T₀) (n : ZMod 2) (r : Or T₁) (r' : Or T₂) : spliceOr h (sgZ n r) r' = sgZ n (spliceOr h r r') := by
  unfold sgZ; rw [spliceOr, spliceOr, sumRay_sgn_left, glue_sgn, sgn_sgn, sgn_sgn, add_comm]

theorem spliceOr_sgZ_right (h : SpliceCpt R R' T₁ T₂ T₃ T₀) (n : ZMod 2) (r : Or T₁) (r' : Or T₂) : spliceOr h r (sgZ n r') = sgZ n (spliceOr h r r') := by
  unfold sgZ; rw [spliceOr, spliceOr, sumRay_sgn_right, glue_sgn, sgn_sgn, sgn_sgn, add_comm]

theorem sumRay_sgZ_left (n : ZMod 2) (r : Or T₃) (r' : Or T₀) : sumRay (sgZ n r) r' = sgZ n (sumRay r r') := sumRay_sgn_left _ _ _

theorem sumRay_left_cancel {r r₁ : Or T₃} {r₀ : Or T₀} (h : sumRay r r₀ = sumRay r₁ r₀) : r = r₁ := (exists_unique_sumRay r₀ _).unique h rfl

/-- The operators which `glue` compares have the same parity. -/
theorem Near.even_par {A : X₁ ≃L[ℝ] X₂} {Γ : Y₁ ≃L[ℝ] Y₂} (h : Near A Γ T₁ T₂) : Even (par T₂ + par T₁) := by
  have e1 : fredholmIndex (conjOp A Γ T₁).1 = fredholmIndex T₁.1 := (isFredholm_equiv_comp_equiv T₁.2 A.symm Γ).2
  have e2 := fredholmIndex_add_isCompactOperator (conjOp A Γ T₁).2 h
  rw [add_sub_cancel, e1] at e2
  obtain ⟨a, ha⟩ := even_par_add_index T₁
  obtain ⟨b, hb⟩ := even_par_add_index T₂
  rw [Nat.even_iff]; omega

end One

section Two

variable {X P Q X₁ P' X₂ Q' X' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup P'] [NormedSpace ℝ P']
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] [NormedAddCommGroup X'] [NormedSpace ℝ X']
  {Y R S Y₁ R' Y₂ S' Y' : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup R'] [NormedSpace ℝ R']
  [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [NormedAddCommGroup S'] [NormedSpace ℝ S'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [CompleteSpace X] [CompleteSpace P] [CompleteSpace Q] [CompleteSpace X₁] [CompleteSpace P'] [CompleteSpace X₂] [CompleteSpace Q'] [CompleteSpace X']
  [CompleteSpace Y] [CompleteSpace R] [CompleteSpace S] [CompleteSpace Y₁] [CompleteSpace R'] [CompleteSpace Y₂] [CompleteSpace S'] [CompleteSpace Y']
  {A : Splice X P X₁ P'} {B : Splice X₁ Q X' Q'} {B₁ : Splice X Q X₂ Q'} {A₁ : Splice X₂ P X' P'} {A' : Splice Y R Y₁ R'} {B' : Splice Y₁ S Y' S'} {B₁' : Splice Y S Y₂ S'} {A₁' : Splice Y₂ R Y' R'}
  {T : FredholmOp X Y} {U : FredholmOp P R} {V : FredholmOp Q S} {T₁ : FredholmOp X₁ Y₁} {U' : FredholmOp P' R'} {T₂ : FredholmOp X₂ Y₂} {V' : FredholmOp Q' S'} {T' : FredholmOp X' Y'}

theorem glue_of_spliceOr {A : Splice X P X₁ P'} {A' : Splice Y R Y₁ R'} (h : SpliceCpt A A' T U T₁ U') {r : Or T} {a : Or U} {r₁ : Or T₁} {a' : Or U'} (e : spliceOr h r a = sumRay r₁ a') (n : ℕ) :
    glue h.near (sumRay (sgn n r) a) = sumRay (sgn (n + par U) r₁) a' := by
  rw [sumRay_sgn_left, glue_sgn, sumRay_sgn_left, ← sgn_sgn, ← e, spliceOr, sgn_sgn (par U), sgn_of_even (Even.add_self _)]

/-- The exchanges at two ends commute up to the sign `(-1)^{ind U · ind V}`, if `ind U'`, `ind V'` are even. -/
theorem spliceOr_comm (hX : SpliceComm A B B₁ A₁) (hY : SpliceComm A' B' B₁' A₁') (hA : SpliceCpt A A' T U T₁ U') (hB : SpliceCpt B B' T₁ V T' V') (hB₁ : SpliceCpt B₁ B₁' T V T₂ V') (hA₁ : SpliceCpt A₁ A₁' T₂ U T' U') (hU : Even (par U')) (hV : Even (par V'))
    {r : Or T} {a : Or U} {b : Or V} {a' : Or U'} {b' : Or V'} {r₁ : Or T₁} {r₂ : Or T₂} {q q' : Or T'} (e₁ : spliceOr hA r a = sumRay r₁ a') (e₂ : spliceOr hB r₁ b = sumRay q b')
    (f₁ : spliceOr hB₁ r b = sumRay r₂ b') (f₂ : spliceOr hA₁ r₂ a = sumRay q' a') : q' = sgn (par U * par V) q := by
  have key := glue_comm hX hY hA hB hB₁ hA₁ (glue_of_spliceOr hA e₁ 0) (glue_of_spliceOr hB e₂ _) (glue_of_spliceOr hB₁ f₁ 0) (glue_of_spliceOr hA₁ f₂ _)
  have := congrArg (sgn (0 + par V + par U)) key
  rw [sgn_sgn, sgn_of_even (Even.add_self _), sgn_sgn, sgn_sgn] at this
  rw [this]
  refine sgn_congr ?_ q
  have h : ((0 + par V + par U + (par U + par U') * (par V + par V') + (0 + par U + par V) + par U * par V : ℕ) : ZMod 2) = 0 := by
    have h1 : (par U' : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff_even).2 hU
    have h2 : (par V' : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff_even).2 hV
    push_cast
    rw [h1, h2]
    generalize (par U : ZMod 2) = x
    generalize (par V : ZMod 2) = y
    revert x y; decide
  exact (ZMod.natCast_eq_zero_iff_even).1 h

end Two

/-! ## 3. Several ends -/

/-- **An operator with ends** `i ∈ ι`. `T s`: the operator with the given loops at the ends of `s` and `0` at the others; `U i`, `Z i`: the operators of the end `i` with the given loop and with `0`; `A i`, `A' i`: the cut-off maps at the end `i`, on the sections and on the values. The operators `Z i` have even index. The cut-off maps of different ends commute. -/
structure EndExchange (ι : Type*) [DecidableEq ι] (E F : Type*) (P R : ι → Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)] [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)] [∀ i, CompleteSpace (R i)] where
  T : Finset ι → FredholmOp E F
  U : ∀ i, FredholmOp (P i) (R i)
  Z : ∀ i, FredholmOp (P i) (R i)
  A : ∀ i, Splice E (P i) E (P i)
  A' : ∀ i, Splice F (R i) F (R i)
  cpt : ∀ s s' i, i ∉ s → insert i s = s' → SpliceCpt (A i) (A' i) (T s) (U i) (T s') (Z i)
  comm : ∀ i j, i ≠ j → SpliceComm (A i) (A j) (A j) (A i)
  comm' : ∀ i j, i ≠ j → SpliceComm (A' i) (A' j) (A' j) (A' i)
  even : ∀ i, Even (par (Z i))

namespace EndExchange

variable {ι : Type*} [DecidableEq ι] {E F : Type*} {P R : ι → Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)] [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)] [∀ i, CompleteSpace (R i)]
  (D : EndExchange ι E F P R)

/-- **The orientations from which one starts**: of the operator with the loops `0`, and at the ends. -/
structure Start where
  c : Or (D.T ∅)
  u : ∀ i, Or (D.U i)
  z : ∀ i, Or (D.Z i)

variable {D} (𝔬 : D.Start)

/-- **`r` is the orientation of `T_s` for the order `l`** of the ends of `s`, the last end first. -/
def Glued : List ι → ∀ s : Finset ι, Or (D.T s) → Prop
  | [], s, r => ∃ h : ∅ = s, h ▸ 𝔬.c = r
  | i :: l, s, r => ∃ (s₀ : Finset ι) (hi : i ∉ s₀) (e : insert i s₀ = s) (r' : Or (D.T s₀)), Glued l s₀ r' ∧ spliceOr (D.cpt s₀ s i hi e) r' (𝔬.u i) = sumRay r (𝔬.z i)

/-- The exchange at one end. -/
theorem exists_unique_step {s₀ s : Finset ι} {i : ι} (hi : i ∉ s₀) (e : insert i s₀ = s) (r' : Or (D.T s₀)) : ∃! r : Or (D.T s), spliceOr (D.cpt s₀ s i hi e) r' (𝔬.u i) = sumRay r (𝔬.z i) := by
  obtain ⟨r, h, h1⟩ := exists_unique_sumRay (𝔬.z i) (spliceOr (D.cpt s₀ s i hi e) r' (𝔬.u i))
  exact ⟨r, h.symm, fun q hq => h1 q hq.symm⟩

variable {𝔬}

theorem Glued.mem {l : List ι} : ∀ {s : Finset ι} {r : Or (D.T s)}, Glued 𝔬 l s r → l.Nodup ∧ l.toFinset = s := by
  induction l with
  | nil => rintro s r ⟨h, -⟩; exact ⟨List.nodup_nil, h⟩
  | cons i l ih =>
    rintro s r ⟨s₀, hi, rfl, r', h, -⟩
    obtain ⟨h1, rfl⟩ := ih h
    exact ⟨List.nodup_cons.2 ⟨fun h3 => hi (List.mem_toFinset.2 h3), h1⟩, List.toFinset_cons⟩

theorem Glued.unique {l : List ι} : ∀ {s : Finset ι} {r q : Or (D.T s)}, Glued 𝔬 l s r → Glued 𝔬 l s q → r = q := by
  induction l with
  | nil => rintro s r q ⟨h, h1⟩ ⟨_, h2⟩; exact h1.symm.trans h2
  | cons i l ih =>
    rintro s r q ⟨s₀, hi, e, r', h, h1⟩ ⟨s₁, hi', e', q', h', h2⟩
    obtain rfl : s₀ = s₁ := h.mem.2.symm.trans h'.mem.2
    obtain rfl := ih h h'
    exact (exists_unique_step 𝔬 hi e r').unique h1 h2

variable (𝔬) in
/-- **Existence and uniqueness** of the orientation of `T_s` for an order of the ends of `s`. -/
theorem exists_unique_glued {l : List ι} (hl : l.Nodup) {s : Finset ι} (hs : l.toFinset = s) : ∃! r : Or (D.T s), Glued 𝔬 l s r := by
  have key : ∀ (l : List ι), l.Nodup → ∃ r : Or (D.T l.toFinset), Glued 𝔬 l l.toFinset r := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨𝔬.c, rfl, rfl⟩
    | cons i l ih =>
      intro hl
      obtain ⟨r', h1⟩ := ih (List.nodup_cons.1 hl).2
      have hi : i ∉ l.toFinset := fun h => (List.nodup_cons.1 hl).1 (List.mem_toFinset.1 h)
      have e : insert i l.toFinset = (i :: l).toFinset := List.toFinset_cons.symm
      obtain ⟨r, h3, -⟩ := exists_unique_step 𝔬 hi e r'
      exact ⟨r, _, hi, e, r', h1, h3⟩
  subst hs
  obtain ⟨r, h⟩ := key l hl
  exact ⟨r, h, fun q hq => hq.unique h⟩

/-! ## 4. Other orientations at the ends -/

/-- The signs `ε` for the operator with the loops `0` and `n_i` at the ends. -/
def Start.sg (𝔬 : D.Start) (ε : ZMod 2) (n : ι → ZMod 2) : D.Start := ⟨sgZ ε 𝔬.c, fun i => sgZ (n i) (𝔬.u i), 𝔬.z⟩

/-- **Other orientations at the ends** change the orientation of `T_s` by the product of the signs. -/
theorem Glued.change (ε : ZMod 2) (n : ι → ZMod 2) {l : List ι} : ∀ {s : Finset ι} {r : Or (D.T s)}, Glued 𝔬 l s r → Glued (𝔬.sg ε n) l s (sgZ (ε + (l.map n).sum) r) := by
  induction l with
  | nil => rintro s r ⟨rfl, rfl⟩; exact ⟨rfl, by rw [List.map_nil, List.sum_nil, add_zero]; rfl⟩
  | cons i l ih =>
    rintro s r ⟨s₀, hi, e, r', h, h1⟩
    refine ⟨s₀, hi, e, _, ih h, ?_⟩
    change spliceOr _ (sgZ _ r') (sgZ _ (𝔬.u i)) = sumRay (sgZ _ r) (𝔬.z i)
    rw [spliceOr_sgZ_left, spliceOr_sgZ_right, h1, sumRay_sgZ_left, sgZ_sgZ, List.map_cons, List.sum_cons, add_assoc, add_comm (n i)]

/-! ## 5. The order of the ends -/

/-- The parity of the end `i`. -/
def pr (D : EndExchange ι E F P R) (i : ι) : ZMod 2 := (par (D.U i) : ZMod 2)

/-- The exchange of the last two ends. -/
theorem Glued.swap {i j : ι} {l : List ι} {s : Finset ι} {r : Or (D.T s)} (h : Glued 𝔬 (j :: i :: l) s r) : Glued 𝔬 (i :: j :: l) s (sgZ (D.pr i * D.pr j) r) := by
  obtain ⟨s₁, hj, e, r₁, ⟨s₀, hi, e₁, r₀, h0, h1⟩, h2⟩ := h
  have hij : i ≠ j := fun h => hj (h ▸ e₁ ▸ Finset.mem_insert_self i s₀)
  have hj0 : j ∉ s₀ := fun h => hj (e₁ ▸ Finset.mem_insert_of_mem h)
  have hi2 : i ∉ insert j s₀ := fun h => (Finset.mem_insert.1 h).elim hij hi
  have e2 : insert i (insert j s₀) = s := by rw [Finset.insert_comm, e₁, e]
  obtain ⟨r₂, f1, -⟩ := exists_unique_step 𝔬 hj0 rfl r₀
  obtain ⟨q, f2, -⟩ := exists_unique_step 𝔬 hi2 e2 r₂
  have hq : Glued 𝔬 (i :: j :: l) s q := ⟨_, hi2, e2, r₂, ⟨s₀, hj0, rfl, r₀, h0, f1⟩, f2⟩
  have e5 : q = sgZ (D.pr i * D.pr j) r := by
    rw [pr, pr, ← Nat.cast_mul, sgZ_cast]
    exact spliceOr_comm (D.comm i j hij) (D.comm' i j hij) (D.cpt s₀ s₁ i hi e₁) (D.cpt s₁ s j hj e) (D.cpt s₀ _ j hj0 rfl) (D.cpt _ s i hi2 e2) (D.even i) (D.even j) h1 h2 f1 f2
  rwa [← e5]

/-- **Another order of the ends** changes the orientation by the Koszul sign. -/
theorem Glued.perm {l l' : List ι} (hp : l.Perm l') : ∀ {s : Finset ι} {r : Or (D.T s)}, Glued 𝔬 l s r → Glued 𝔬 l' s (sgZ (Weyl.koszulExp D.pr l l') r) := by
  induction hp with
  | nil => intro s r h; rwa [Weyl.koszulExp_self _ List.nodup_nil, sgZ_zero]
  | @cons i l l' hp ih =>
    rintro s r h0
    have hn := h0.mem.1
    obtain ⟨s₀, hi, e, r', h, h1⟩ := h0
    refine ⟨s₀, hi, e, _, ih h, ?_⟩
    have e2 := Weyl.koszulExp_append D.pr [i] [] hp (by simpa using hn)
    simp only [List.append_nil, List.singleton_append] at e2
    rw [spliceOr_sgZ_left, h1, sumRay_sgZ_left, e2]
  | swap i j l =>
    intro s r h
    have hn := h.mem.1
    have n1 : ([j] ++ [i]).Nodup := by
      have := (List.nodup_cons.1 hn).1
      simp only [List.mem_cons, not_or] at this
      simpa using this.1
    have e2 := Weyl.koszulExp_append D.pr [] l (a := [j] ++ [i]) (b := [i] ++ [j]) List.perm_append_comm (by simpa using hn)
    simp only [List.nil_append] at e2
    change Glued 𝔬 _ s (sgZ (Weyl.koszulExp D.pr ([j] ++ [i] ++ l) ([i] ++ [j] ++ l)) r)
    rw [e2, Weyl.koszulExp_swap D.pr n1]
    have := h.swap
    rwa [mul_comm, show D.pr j * D.pr i = Weyl.wpar D.pr [j] * Weyl.wpar D.pr [i] by simp] at this
  | @trans a b c h1 h2 i1 i2 =>
    intro s r h
    have := i2 (i1 h)
    rwa [sgZ_sgZ, add_comm, ← Weyl.koszulExp_trans D.pr h1 h2 h.mem.1] at this

/-! ## 6. Maps between two systems -/

section Map

variable {G H : Type*} {P₁ R₁ : ι → Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [∀ i, NormedAddCommGroup (P₁ i)] [∀ i, NormedSpace ℝ (P₁ i)] [∀ i, CompleteSpace (P₁ i)] [∀ i, NormedAddCommGroup (R₁ i)] [∀ i, NormedSpace ℝ (R₁ i)] [∀ i, CompleteSpace (R₁ i)]
  {D₁ : EndExchange ι G H P₁ R₁} {𝔬₁ : D₁.Start} {B : E ≃L[ℝ] G} {B' : F ≃L[ℝ] H} {b : ∀ i, P i ≃L[ℝ] P₁ i} {b' : ∀ i, R i ≃L[ℝ] R₁ i}

/-- **Maps between two systems with the same ends.** `B`, `B'` take the operators `T_s` to each other, `b_i`, `b'_i` those of the ends, up to compact operators, and the orientations from which one starts. If the two gluing maps `T_s ⊕ U_i → T'_{s ∪ i} ⊕ Z'_i`, first exchange and then map, or first map and then exchange, agree on orientations, then `B`, `B'` take the orientations of `T_s` to those of `T'_s`. -/
theorem Glued.map (hT : ∀ s, Near B B' (D.T s) (D₁.T s)) (hU : ∀ i, Near (b i) (b' i) (D.U i) (D₁.U i)) (hZ : ∀ i, Near (b i) (b' i) (D.Z i) (D₁.Z i)) (hc : glue (hT ∅) 𝔬.c = 𝔬₁.c) (hu : ∀ i, glue (hU i) (𝔬.u i) = 𝔬₁.u i) (hz : ∀ i, glue (hZ i) (𝔬.z i) = 𝔬₁.z i)
    (hA : ∀ s s' i (hi : i ∉ s) (e : insert i s = s') (q : Or (prodOp (D.T s) (D.U i))), glue ((D.cpt s s' i hi e).near.trans ((hT s').sum (hZ i))) q = glue (((hT s).sum (hU i)).trans (D₁.cpt s s' i hi e).near) q)
    {l : List ι} : ∀ {s : Finset ι} {r : Or (D.T s)}, Glued 𝔬 l s r → Glued 𝔬₁ l s (glue (hT s) r) := by
  induction l with
  | nil => rintro s r ⟨rfl, rfl⟩; exact ⟨rfl, hc.symm⟩
  | cons i l ih =>
    rintro s r ⟨s₀, hi, e, r', h, h1⟩
    refine ⟨s₀, hi, e, _, ih h, ?_⟩
    have par_eq : Even (par (D₁.U i) + par (D.U i)) := (hU i).even_par
    have k := hA s₀ s i hi e (sumRay r' (𝔬.u i))
    rw [← glue_glue (D.cpt s₀ s i hi e).near ((hT s).sum (hZ i)), ← glue_glue ((hT s₀).sum (hU i)) (D₁.cpt s₀ s i hi e).near, glue_sum (hT s₀) (hU i), hu] at k
    rw [spliceOr, ← k, sgn_congr par_eq, ← glue_sgn]
    change glue ((hT s).sum (hZ i)) (spliceOr (D.cpt s₀ s i hi e) r' (𝔬.u i)) = _
    rw [h1, glue_sum (hT s) (hZ i), hz]

end Map

end EndExchange

end SFT.Orientation
