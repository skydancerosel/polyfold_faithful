import Polyfold.Chapter4.ScFormsWedgeAssociativity

/-!
Eliashberg–Givental–Hofer, *Introduction to symplectic field theory* (GAFA 2000, Special volume), 1.7 and 2.2: the
correlators `⟨Θ_{i₁}, …, Θ_{i_r}⟩` are integrals of the products `ev₁^*Θ_{i₁} ∧ … ∧ ev_r^*Θ_{i_r}` of forms pulled back by the
evaluations at the marked points. This file contains the algebra at one point of the space of solutions.

# Sums over all numberings of a finite set of marked points

* `altGSemiring`, `altGAlgebra`: the alternating forms on a real vector space are a graded algebra under `∧`
  (`ofAlt_mul_ofAlt`, `ofAlt_comm`).
* `wordSum a w S`: for a word `w = i₁ … i_r`, a finite set `S` and elements `a i y` of an algebra, the sum over the numberings
  `σ` of `S` of `a i₁ σ(1) ⋯ a i_r σ(r)` (**`wordSum_eq_sum_equiv`**). It is defined by recursion and it is `0` if `r ≠ #S`
  (`wordSum_eq_zero_of_length`).
* `wordSum_swap`: the exchange of two neighbours `i`, `j` gives the sign `(-1)^(deg i * deg j)`;
  **`wordSum_eq_zero_of_odd`**: the sum is `0` if a letter of odd degree occurs twice.
* **`wordSum_union`**: for a disjoint union `S ⊔ T` the sum is `∑ ± wordSum w' S * wordSum w'' T` over all splittings of `w` in
  two subwords, with the shuffle sign.
* `altWord`: the same sum as an alternating form of degree `∑ deg i_j`; `ofAlt_altWord`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Polyfold

noncomputable section

namespace SFT

/-! ## 1. The graded algebra of the alternating forms -/

section Algebra

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {k l : ℕ}

theorem mk_domDomCongr {k k' : ℕ} (h : k = k') (a : M [⋀^Fin k]→ₗ[ℝ] ℝ) :
    (GradedMonoid.mk k' (a.domDomCongr (finCongr h)) : GradedMonoid fun k => M [⋀^Fin k]→ₗ[ℝ] ℝ) = GradedMonoid.mk k a := by
  subst h; rfl

instance altGMul : GradedMonoid.GMul fun k => M [⋀^Fin k]→ₗ[ℝ] ℝ := ⟨fun a b => altWedge a b⟩

instance altGOne : GradedMonoid.GOne fun k => M [⋀^Fin k]→ₗ[ℝ] ℝ := ⟨altOne⟩

/-- **The alternating forms on `M` are a graded semiring** under `∧`. -/
instance altGSemiring : DirectSum.GSemiring fun k => M [⋀^Fin k]→ₗ[ℝ] ℝ where
  mul_zero a := (altWedgeₗ a).map_zero
  zero_mul b := LinearMap.map_zero₂ altWedgeₗ b
  mul_add a b c := altWedge_add_right a b c
  add_mul a b c := altWedge_add_left a b c
  one_mul := by
    rintro ⟨i, a⟩
    exact (mk_domDomCongr (Nat.zero_add i) _).symm.trans (congrArg (GradedMonoid.mk i) (altWedge_altOne_left a))
  mul_one := by
    rintro ⟨i, a⟩
    exact congrArg (GradedMonoid.mk i) (altWedge_altOne a)
  mul_assoc := by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨r, c⟩
    exact (congrArg (GradedMonoid.mk (i + j + r)) (altWedge_assoc a b c)).trans (mk_domDomCongr (Nat.add_assoc i j r).symm (altWedge a (altWedge b c)))
  natCast n := n • altOne
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ n

theorem mk_smul_altOne_wedge (r : ℝ) (x : M [⋀^Fin l]→ₗ[ℝ] ℝ) :
    (GradedMonoid.mk (0 + l) (altWedge (r • altOne) x) : GradedMonoid fun k => M [⋀^Fin k]→ₗ[ℝ] ℝ) = GradedMonoid.mk l (r • x) := by
  rw [altWedge_smul_left, ← mk_domDomCongr (Nat.zero_add l)]
  exact congrArg (GradedMonoid.mk l) (congrArg (r • ·) (altWedge_altOne_left x))

/-- **The alternating forms on `M` are a graded `ℝ`-algebra** under `∧`. -/
instance altGAlgebra : DirectSum.GAlgebra ℝ fun k => M [⋀^Fin k]→ₗ[ℝ] ℝ where
  toFun := (LinearMap.toSpanSingleton ℝ _ (altOne : M [⋀^Fin 0]→ₗ[ℝ] ℝ)).toAddMonoidHom
  map_one := one_smul ℝ _
  map_mul r s := by
    refine Eq.trans ?_ (mk_smul_altOne_wedge r (s • altOne)).symm
    exact congrArg (GradedMonoid.mk 0) (mul_smul r s _)
  commutes r := by
    rintro ⟨i, x⟩
    refine (mk_smul_altOne_wedge r x).trans (congrArg (GradedMonoid.mk i) ?_)
    exact ((altWedge_smul_right r x altOne).trans (congrArg (r • ·) (altWedge_altOne x))).symm
  smul_def r := by
    rintro ⟨i, x⟩
    exact (mk_smul_altOne_wedge r x).symm

variable (M) in
/-- `⊕ₖ Λᵏ M^*`. -/
abbrev AltAlg : Type _ := DirectSum ℕ fun k => M [⋀^Fin k]→ₗ[ℝ] ℝ

/-- An alternating form as an element of the algebra. -/
abbrev ofAlt (k : ℕ) : (M [⋀^Fin k]→ₗ[ℝ] ℝ) →ₗ[ℝ] AltAlg M := DirectSum.lof ℝ ℕ (fun k => M [⋀^Fin k]→ₗ[ℝ] ℝ) k

theorem ofAlt_injective (k : ℕ) : Injective (ofAlt (M := M) k) := DirectSum.of_injective k

theorem ofAlt_mul_ofAlt (a : M [⋀^Fin k]→ₗ[ℝ] ℝ) (b : M [⋀^Fin l]→ₗ[ℝ] ℝ) : ofAlt k a * ofAlt l b = ofAlt (k + l) (altWedge a b) := by
  rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.lof_eq_of]
  exact DirectSum.of_mul_of (A := fun k => M [⋀^Fin k]→ₗ[ℝ] ℝ) a b

theorem ofAlt_domDomCongr {k k' : ℕ} (h : k = k') (a : M [⋀^Fin k]→ₗ[ℝ] ℝ) : ofAlt k' (a.domDomCongr (finCongr h)) = ofAlt k a := by
  subst h; rfl

theorem ofAlt_altOne : ofAlt 0 (altOne : M [⋀^Fin 0]→ₗ[ℝ] ℝ) = 1 := rfl

theorem ofAlt_comm (a : M [⋀^Fin k]→ₗ[ℝ] ℝ) (b : M [⋀^Fin l]→ₗ[ℝ] ℝ) : ofAlt k a * ofAlt l b = (-1 : ℝ) ^ (k * l) • (ofAlt l b * ofAlt k a) := by
  rw [ofAlt_mul_ofAlt, ofAlt_mul_ofAlt, altWedge_comm, map_smul, ofAlt_domDomCongr]

end Algebra

/-! ## 2. Words -/

section Words

variable {ι : Type*} (d : ι → ℕ)

/-- **The degree of a word.** -/
def wordDeg (w : List ι) : ℕ := (w.map d).sum

@[simp] theorem wordDeg_nil : wordDeg d [] = 0 := rfl

@[simp] theorem wordDeg_cons (i : ι) (w : List ι) : wordDeg d (i :: w) = d i + wordDeg d w := rfl

/-- The subword of the letters of the colour `b`, for a colouring `c` of the places of `w`. -/
def subword : (w : List ι) → (Fin w.length → Bool) → Bool → List ι
  | [], _, _ => []
  | i :: w, c, b => if c 0 = b then i :: subword w (fun j => c j.succ) b else subword w (fun j => c j.succ) b

/-- **The exponent of the shuffle sign** which moves the letters of the colour `true` to the left: the sum of `d a * d b` over the
pairs of places `a < b`, `a` of the colour `false` and `b` of the colour `true`. -/
def shuffleExp : (w : List ι) → (Fin w.length → Bool) → ℕ
  | [], _ => 0
  | i :: w, c => (if c 0 = true then 0 else d i * wordDeg d (subword w (fun j => c j.succ) true)) + shuffleExp w fun j => c j.succ

theorem wordDeg_subword_add : ∀ (w : List ι) (c : Fin w.length → Bool), wordDeg d (subword w c true) + wordDeg d (subword w c false) = wordDeg d w
  | [], _ => rfl
  | i :: w, c => by
    have h := wordDeg_subword_add w fun j => c j.succ
    cases hc : c 0 <;> simp only [subword, hc, if_true, wordDeg_cons, reduceCtorEq, if_false] <;> omega

end Words

/-! ## 3. The sum over the numberings -/

section WordSum

variable {ι : Type*} {Y : Type*} [DecidableEq Y] {R : Type*} [Semiring R] [Algebra ℝ R] {d : ι → ℕ}

/-- **The sum over the numberings `σ` of the finite set `S` of `a i₁ σ(1) ⋯ a i_r σ(r)`**, for a word `w = i₁ … i_r`, by recursion:
the first letter is put on a point `y ∈ S`, the other letters on `S ∖ {y}`. See `wordSum_eq_sum_equiv`. -/
def wordSum (a : ι → Y → R) : List ι → Finset Y → R
  | [], S => if S = ∅ then 1 else 0
  | i :: w, S => ∑ y ∈ S, a i y * wordSum a w (S.erase y)

variable (a : ι → Y → R)

theorem wordSum_nil (S : Finset Y) : wordSum a [] S = if S = ∅ then 1 else 0 := rfl

theorem wordSum_cons (i : ι) (w : List ι) (S : Finset Y) : wordSum a (i :: w) S = ∑ y ∈ S, a i y * wordSum a w (S.erase y) := rfl

/-- The sum is `0` if the number of letters is not the number of points. -/
theorem wordSum_eq_zero_of_length : ∀ (w : List ι) (S : Finset Y), w.length ≠ S.card → wordSum a w S = 0
  | [], S, h => if_neg fun h' => h (by rw [h']; rfl)
  | i :: w, S, h => Finset.sum_eq_zero fun y hy => by
    rw [wordSum_eq_zero_of_length w _ fun h' => h ?_, mul_zero]
    rw [List.length_cons, h', Finset.card_erase_add_one hy]

/-- The sum is `0` if a letter with values `0` occurs. -/
theorem wordSum_eq_zero_of_mem : ∀ (w : List ι) (S : Finset Y), (∃ i ∈ w, ∀ y, a i y = 0) → wordSum a w S = 0
  | [], _, h => by simp at h
  | i :: w, S, ⟨j, hj, h⟩ => Finset.sum_eq_zero fun y _ => by
    rcases List.mem_cons.1 hj with rfl | hj
    · rw [h, zero_mul]
    · rw [wordSum_eq_zero_of_mem w _ ⟨j, hj, h⟩, mul_zero]

theorem wordSum_congr {a a' : ι → Y → R} : ∀ (w : List ι) (S : Finset Y), (∀ i, ∀ y ∈ S, a i y = a' i y) → wordSum a w S = wordSum a' w S
  | [], _, _ => rfl
  | i :: w, S, h => Finset.sum_congr rfl fun y hy => by
    rw [h i y hy, wordSum_congr w _ fun j z hz => h j z (Finset.mem_of_mem_erase hz)]

/-- **The sum does not depend on the names of the points.** -/
theorem wordSum_map {Y' : Type*} [DecidableEq Y'] (τ : Y' ↪ Y) : ∀ (w : List ι) (S : Finset Y'), wordSum a w (S.map τ) = wordSum (fun i y => a i (τ y)) w S
  | [], S => by simp only [wordSum_nil, Finset.map_eq_empty]
  | i :: w, S => by
    rw [wordSum_cons, wordSum_cons, Finset.sum_map]
    refine Finset.sum_congr rfl fun y _ => congrArg _ ?_
    rw [← wordSum_map τ w, Finset.map_erase]

theorem wordSum_univ_equiv {Y' : Type*} [DecidableEq Y'] [Fintype Y] [Fintype Y'] (τ : Y' ≃ Y) (w : List ι) :
    wordSum a w Finset.univ = wordSum (fun i y => a i (τ y)) w Finset.univ := by
  rw [← Finset.map_univ_equiv τ, wordSum_map]
  rfl

/-- **The words with other letters**: the letters `f j` with the values of `a`. -/
theorem wordSum_map_letters {ι' : Type*} (f : ι' → ι) : ∀ (w : List ι') (S : Finset Y), wordSum a (w.map f) S = wordSum (fun j => a (f j)) w S
  | [], _ => rfl
  | i :: w, S => by
    rw [List.map_cons, wordSum_cons, wordSum_cons]
    exact Finset.sum_congr rfl fun y _ => by rw [wordSum_map_letters f w]

/-! ### The sum over the bijections -/

theorem wordSum_eq_sum_filter [Fintype Y] : ∀ (w : List ι) (S : Finset Y),
    wordSum a w S = ∑ f : Fin w.length → Y with Injective f ∧ Finset.univ.image f = S, (List.ofFn fun j => a (w.get j) (f j)).prod
  | [], S => by
    by_cases h : S = ∅
    · subst h
      rw [wordSum_nil, if_pos rfl, Finset.filter_true_of_mem fun f _ => ⟨fun x => x.elim0, by simp⟩]
      refine (Fintype.sum_unique (ι := Fin 0 → Y) fun _ => (List.ofFn fun j : Fin 0 => a (([] : List ι).get j) ((default : Fin 0 → Y) j)).prod).symm

    · rw [wordSum_nil, if_neg h, Finset.filter_false_of_mem fun f _ h' => h (by rw [← h'.2]; simp), Finset.sum_empty]
  | i :: w, S => by
    rw [wordSum_cons]
    calc _ = ∑ y ∈ S, ∑ f : Fin w.length → Y with Injective f ∧ Finset.univ.image f = S.erase y, a i y * (List.ofFn fun j => a (w.get j) (f j)).prod :=
          Finset.sum_congr rfl fun y _ => by rw [wordSum_eq_sum_filter w, Finset.mul_sum]
      _ = _ := by
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => (Fin.cons p.1 p.2 : Fin (w.length + 1) → Y)) ?_ ?_ ?_ ?_
        · rintro ⟨y, f⟩ h
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
          have hy : y ∉ Set.range f := fun ⟨j, hj⟩ => Finset.notMem_erase y S (h.2.2 ▸ hj ▸ Finset.mem_image_of_mem f (Finset.mem_univ j))
          refine ⟨Fin.cons_injective_iff.2 ⟨hy, h.2.1⟩, ?_⟩
          rw [← Finset.insert_erase h.1, ← h.2.2]
          ext z
          simp [Fin.exists_fin_succ, eq_comm]
        · rintro ⟨y, f⟩ _ ⟨z, g⟩ _ h
          obtain ⟨h1, h2⟩ := Fin.cons_inj.1 h
          subst h1; subst h2; rfl
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
          have hf1 : Injective f ∧ Finset.univ.image f = S := hf
          refine ⟨⟨f 0, Fin.tail f⟩, ?_, Fin.cons_self_tail f⟩
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hf1.2 ▸ Finset.mem_image_of_mem f (Finset.mem_univ _), hf1.1.comp (Fin.succ_injective _), ?_⟩
          ext z
          rw [Finset.mem_erase, ← hf1.2]
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.tail]
          constructor
          · rintro ⟨j, rfl⟩
            exact ⟨fun h => Fin.succ_ne_zero j (hf1.1 h), ⟨_, rfl⟩⟩
          · rintro ⟨h0, j, rfl⟩
            obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 fun h => h0 (congrArg f h)
            exact ⟨j', rfl⟩
        · rintro ⟨y, f⟩ _
          exact ((congrArg List.prod (List.ofFn_succ (f := fun j : Fin (w.length + 1) => a ((i :: w).get j) ((Fin.cons y f : Fin (w.length + 1) → Y) j)))).trans List.prod_cons).symm

/-- **The sum over the numberings**: `∑_σ a i₁ σ(1) ⋯ a i_r σ(r)` over all bijections `σ` from `{1, …, r}` onto the finite set `Y`. -/
theorem wordSum_eq_sum_equiv [Fintype Y] (w : List ι) :
    wordSum a w Finset.univ = ∑ σ : Fin w.length ≃ Y, (List.ofFn fun j => a (w.get j) (σ j)).prod := by
  rw [wordSum_eq_sum_filter]
  symm
  refine Finset.sum_bij (fun (σ : Fin w.length ≃ Y) _ => (σ : Fin w.length → Y)) (fun σ _ => ?_) (fun σ _ τ _ h => Equiv.ext fun j => congrFun h j) (fun f hf => ?_) fun σ _ => rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, σ.injective, Finset.image_univ_equiv σ⟩
  · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hf
    exact ⟨Equiv.ofBijective f ⟨h1, fun y => (Finset.mem_image.1 (h2.symm ▸ Finset.mem_univ y : y ∈ Finset.univ.image f)).elim fun j hj => ⟨j, hj.2⟩⟩, Finset.mem_univ _, rfl⟩

/-! ### The signs -/

variable {a} (hc : ∀ i j y z, a i y * a j z = (-1 : ℝ) ^ (d i * d j) • (a j z * a i y))
include hc

theorem mul_wordSum (i : ι) (y : Y) : ∀ (w : List ι) (S : Finset Y), a i y * wordSum a w S = (-1 : ℝ) ^ (d i * wordDeg d w) • (wordSum a w S * a i y)
  | [], S => by
    rw [wordDeg_nil, mul_zero, pow_zero, one_smul, wordSum_nil]
    split_ifs <;> simp
  | j :: w, S => by
    rw [wordSum_cons, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_assoc, hc i j y z, smul_mul_assoc, mul_assoc, mul_wordSum i y w, mul_smul_comm, smul_smul, ← mul_assoc, ← pow_add, wordDeg_cons, mul_add]

/-- **The exchange of two neighbours.** -/
theorem wordSum_swap (i j : ι) (w' : List ι) : ∀ (w : List ι) (S : Finset Y),
    wordSum a (w ++ i :: j :: w') S = (-1 : ℝ) ^ (d i * d j) • wordSum a (w ++ j :: i :: w') S
  | [], S => by
    simp only [List.nil_append, wordSum_cons, Finset.mul_sum, Finset.smul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · rintro ⟨y, z⟩ h
      simp only [Finset.mem_sigma, Finset.mem_erase] at h ⊢
      exact ⟨h.2.2, h.2.1.symm, h.1⟩
    · rintro ⟨y, z⟩ h
      simp only [Finset.mem_sigma, Finset.mem_erase] at h ⊢
      exact ⟨h.2.2, h.2.1.symm, h.1⟩
    · rintro ⟨y, z⟩ _
      change a i y * (a j z * _) = _ • (a j z * (a i y * _))
      rw [← mul_assoc, hc i j y z, smul_mul_assoc, mul_assoc, Finset.erase_right_comm]
  | k :: w, S => by
    simp only [List.cons_append, wordSum_cons, Finset.smul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [wordSum_swap i j w' w, mul_smul_comm]

/-- **A letter of odd degree which occurs twice gives `0`.** -/
theorem wordSum_eq_zero_of_odd {i : ι} (hi : Odd (d i)) (w₃ : List ι) : ∀ (w₂ w₁ : List ι) (S : Finset Y), wordSum a (w₁ ++ i :: (w₂ ++ i :: w₃)) S = 0
  | [], w₁, S => by
    have h := wordSum_swap hc i i w₃ w₁ S
    rw [(hi.mul hi).neg_one_pow] at h
    have h2 : (2 : ℝ) • wordSum a (w₁ ++ i :: i :: w₃) S = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h]
      nth_rewrite 1 [← one_smul ℝ (wordSum a (w₁ ++ i :: i :: w₃) S)]
      rw [← add_smul, add_neg_cancel, zero_smul]
    have h3 := congrArg (fun x => (2 : ℝ)⁻¹ • x) h2
    simpa [smul_smul] using h3
  | j :: w₂, w₁, S => by
    rw [List.cons_append, wordSum_swap hc i j (w₂ ++ i :: w₃) w₁ S]
    have h := wordSum_eq_zero_of_odd hi w₃ w₂ (w₁ ++ [j]) S
    rw [List.append_assoc, List.singleton_append] at h
    rw [h, smul_zero]

/-! ### Two sets of points -/

/-- **The marked points on two floors.** For a disjoint union `S ⊔ T` the sum is the sum over all splittings of the word in two
subwords, the first on `S`, the second on `T`, with the shuffle sign. With `S` the marked points on the upper floor and `T` those on
the lower floor this is the formula at a face with the upper floor on the left; `S` and `T` may be exchanged. -/
theorem wordSum_union : ∀ (w : List ι) {S T : Finset Y}, Disjoint S T →
    wordSum a w (S ∪ T) = ∑ c : Fin w.length → Bool, (-1 : ℝ) ^ shuffleExp d w c • (wordSum a (subword w c true) S * wordSum a (subword w c false) T)
  | [], S, T, _ => by
    refine Eq.trans ?_ (Fintype.sum_unique (ι := Fin 0 → Bool) fun c => (-1 : ℝ) ^ shuffleExp d [] c • (wordSum a (subword [] c true) S * wordSum a (subword [] c false) T)).symm
    simp only [shuffleExp, subword, wordSum_nil, pow_zero, one_smul, Finset.union_eq_empty]
    by_cases h1 : S = ∅ <;> by_cases h2 : T = ∅ <;> simp [h1, h2]
  | i :: w, S, T, h => by
    have e1 : ∀ y ∈ S, (S ∪ T).erase y = S.erase y ∪ T := fun y hy => by
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_left.1 h hy)]
    have e2 : ∀ y ∈ T, (S ∪ T).erase y = S ∪ T.erase y := fun y hy => by
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_right.1 h hy)]
    rw [wordSum_cons, Finset.sum_union h, Finset.sum_congr rfl fun y hy => by rw [e1 y hy, wordSum_union w (h.mono_left (Finset.erase_subset y S))],
      Finset.sum_congr (s₁ := T) rfl fun y hy => by rw [e2 y hy, wordSum_union w (h.mono_right (Finset.erase_subset y T))]]
    refine Eq.trans ?_ (Equiv.sum_comp (Fin.consEquiv fun _ : Fin (w.length + 1) => Bool) fun c : Fin (w.length + 1) → Bool =>
      (-1 : ℝ) ^ shuffleExp d (i :: w) c • (wordSum a (subword (i :: w) c true) S * wordSum a (subword (i :: w) c false) T))
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      change _ = (-1 : ℝ) ^ (0 + shuffleExp d w c) • (wordSum a (i :: subword w c true) S * wordSum a (subword w c false) T)
      rw [zero_add, wordSum_cons, Finset.sum_mul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [mul_smul_comm, mul_assoc]
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      change _ = (-1 : ℝ) ^ (d i * wordDeg d (subword w c true) + shuffleExp d w c) • (wordSum a (subword w c true) S * wordSum a (i :: subword w c false) T)
      rw [wordSum_cons, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mul_smul_comm, ← mul_assoc, mul_wordSum hc i y, smul_mul_assoc, smul_smul, mul_assoc, ← pow_add, add_comm]

omit hc

/-! ### The sum with one letter replaced -/

/-- The sum in which one letter `i` is replaced by its partner with the values `a'`, with the sign `(-1)^k`, `k` the degree of the
letters before it; by recursion. See `wordSumD_eq_sum`. -/
def wordSumD (d : ι → ℕ) (a a' : ι → Y → R) : List ι → Finset Y → R
  | [], _ => 0
  | i :: w, S => ∑ y ∈ S, (a' i y * wordSum a w (S.erase y) + (-1 : ℝ) ^ d i • (a i y * wordSumD d a a' w (S.erase y)))

/-- The word with the letter at the place `j` replaced by its partner; the letters are `inl i`, the partners `inr i`. -/
def replaceAt (w : List ι) (j : Fin w.length) : List (ι ⊕ ι) := (w.map Sum.inl).set j (Sum.inr (w.get j))

theorem wordSumD_eq_sum (a a' : ι → Y → R) : ∀ (w : List ι) (S : Finset Y),
    wordSumD d a a' w S = ∑ j : Fin w.length, (-1 : ℝ) ^ wordDeg d (w.take j) • wordSum (Sum.elim a a') (replaceAt w j) S
  | [], _ => (Finset.sum_empty (ι := Fin 0)).symm
  | i :: w, S => by
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := w.length) fun j => (-1 : ℝ) ^ wordDeg d ((i :: w).take j) • wordSum (Sum.elim a a') (replaceAt (i :: w) j) S).symm
    rw [wordSumD, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · change _ = (-1 : ℝ) ^ wordDeg d [] • wordSum (Sum.elim a a') (Sum.inr i :: w.map Sum.inl) S
      rw [wordDeg_nil, pow_zero, one_smul, wordSum_cons]
      exact Finset.sum_congr rfl fun y _ => by rw [wordSum_map_letters]; rfl
    · simp only [wordSumD_eq_sum a a' w, Finset.mul_sum, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      change _ = (-1 : ℝ) ^ wordDeg d (i :: w.take j) • wordSum (Sum.elim a a') (Sum.inl i :: replaceAt w j) S
      rw [wordDeg_cons, wordSum_cons, Finset.smul_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [mul_smul_comm, smul_smul, ← pow_add]; rfl

end WordSum

/-! ## 4. The sum as an alternating form -/

section AltWord

variable {ι : Type*} {Y : Type*} [DecidableEq Y] {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N] {d : ι → ℕ}

/-- **`∑_σ a i₁ σ(1) ∧ … ∧ a i_r σ(r)`** as an alternating form of degree `deg w`, for alternating forms `a i y` of degree `d i`. -/
def altWord (a : ∀ i, Y → M [⋀^Fin (d i)]→ₗ[ℝ] ℝ) : (w : List ι) → Finset Y → M [⋀^Fin (wordDeg d w)]→ₗ[ℝ] ℝ
  | [], S => if S = ∅ then altOne else 0
  | i :: w, S => ∑ y ∈ S, altWedge (a i y) (altWord a w (S.erase y))

variable (a : ∀ i, Y → M [⋀^Fin (d i)]→ₗ[ℝ] ℝ)

theorem ofAlt_altWord : ∀ (w : List ι) (S : Finset Y), ofAlt (wordDeg d w) (altWord a w S) = wordSum (fun i y => ofAlt (d i) (a i y)) w S
  | [], S => by
    change ofAlt 0 (if S = ∅ then altOne else 0) = if S = ∅ then 1 else 0
    split_ifs
    · rfl
    · exact map_zero _
  | i :: w, S => by
    change ofAlt (d i + wordDeg d w) (∑ y ∈ S, altWedge (a i y) (altWord a w (S.erase y))) = _
    rw [map_sum, wordSum_cons]
    exact Finset.sum_congr rfl fun y _ => by rw [← ofAlt_altWord w, ofAlt_mul_ofAlt]

theorem ofAlt_comm' (i j : ι) (y z : Y) : ofAlt (d i) (a i y) * ofAlt (d j) (a j z) = (-1 : ℝ) ^ (d i * d j) • (ofAlt (d j) (a j z) * ofAlt (d i) (a i y)) :=
  ofAlt_comm _ _

theorem altWord_compLinearMap (L : N →ₗ[ℝ] M) : ∀ (w : List ι) (S : Finset Y), (altWord a w S).compLinearMap L = altWord (fun i y => (a i y).compLinearMap L) w S
  | [], S => by
    change (if S = ∅ then altOne else 0 : M [⋀^Fin 0]→ₗ[ℝ] ℝ).compLinearMap L = if S = ∅ then altOne else 0
    split_ifs <;> rfl
  | i :: w, S => by
    change (∑ y ∈ S, altWedge (a i y) (altWord a w (S.erase y))).compLinearMap L = ∑ y ∈ S, altWedge ((a i y).compLinearMap L) (altWord (fun i y => (a i y).compLinearMap L) w (S.erase y))
    have h : ∀ T : Finset Y, (∑ y ∈ T, altWedge (a i y) (altWord a w (S.erase y))).compLinearMap L = ∑ y ∈ T, (altWedge (a i y) (altWord a w (S.erase y))).compLinearMap L := fun T => by
      induction T using Finset.cons_induction with
      | empty => rfl
      | cons z T hz ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
    rw [h]
    exact Finset.sum_congr rfl fun y _ => by rw [altWedge_compLinearMap, altWord_compLinearMap L w]

theorem altWord_eq_zero_of_length (w : List ι) (S : Finset Y) (h : w.length ≠ S.card) : altWord a w S = 0 :=
  ofAlt_injective _ (by rw [ofAlt_altWord, wordSum_eq_zero_of_length _ w S h, map_zero])

/-- **A letter of odd degree which occurs twice gives the form `0`.** -/
theorem altWord_eq_zero_of_odd {i : ι} (hi : Odd (d i)) (w₁ w₂ w₃ : List ι) (S : Finset Y) : altWord a (w₁ ++ i :: (w₂ ++ i :: w₃)) S = 0 :=
  ofAlt_injective _ (by rw [ofAlt_altWord, wordSum_eq_zero_of_odd (ofAlt_comm' a) hi, map_zero])

theorem altWord_univ_equiv {Y' : Type*} [DecidableEq Y'] [Fintype Y] [Fintype Y'] (τ : Y' ≃ Y) (w : List ι) :
    altWord a w Finset.univ = altWord (fun i y => a i (τ y)) w Finset.univ :=
  ofAlt_injective _ (by rw [ofAlt_altWord, ofAlt_altWord, wordSum_univ_equiv _ τ])

end AltWord

end SFT
