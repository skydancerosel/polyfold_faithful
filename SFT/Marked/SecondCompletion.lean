import SFT.Algebra.MarkedZero
import SFT.Invariance.GeometricInverse

/-!
# The second completion with coefficients in a field

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, arXiv math/0010059, 2.2, 2.3 and 2.5. The integrals of closed forms are real numbers, so the series of the curves in a cobordism with marked points has coefficients in a field `𝕜` of characteristic `0`. It has infinitely many negative powers of `ħ`, so it lies in the second completion of `CompletedHat`.

* `LocFinOver`, `osum`: sums of families of series with coefficients in `𝕜`; `mul_osum_apply`, `osum_mul_apply`; **`unitOfPowOver`**: `1 - x` is invertible if the powers of `x` can be summed.
* `Vars.HatOver V K 𝕜`: the second completion over `𝕜`; `parityOver`: its parity.
* **`noPartner V K 𝕜 s`**: for a set `s` of letters, the subring of the series which do not contain `q_o` for `o ∈ s`. For the letters `t_i` of closed forms, the partners of `t_i` do not occur in the algebra of the source, and this subring is that algebra; in the bigger ring the letters `t_i` do not commute in the graded sense with their partners.
* **`HatOver.central_mul`**: in this subring a series in the letters `p_o`, `o ∈ s`, in `ħ` and in `T` commutes in the graded sense with all series.
* `HasFactorsOver`, **`geomUnitOver`**: `1 + N` is invertible if the monomials of `N` are joined from at least one monomial of an elementary set; **`geomUnitOn`**: the inverse lies in the subring if `N` does.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function
open scoped NNReal

/-! ## 1. Sums of series, and the geometric series -/

section Series

variable {I ι : Type*} {D : ProductData I} {𝕜 : Type*} [Field 𝕜]

/-- A family of series with coefficients in `𝕜` which can be summed coefficientwise. -/
structure LocFinOver (f : ι → D.over 𝕜) : Prop where
  supp : ∃ S, D.Adm S ∧ ∀ i, support (f i).1 ⊆ S
  fin : ∀ m, {i | (f i).1 m ≠ 0}.Finite

/-- **The sum of a family of series.** -/
def osum (f : ι → D.over 𝕜) (h : LocFinOver f) : D.over 𝕜 :=
  ⟨fun m => ∑ᶠ i, (f i).1 m, by
    obtain ⟨S, hS, h1⟩ := h.supp
    refine D.adm_mono (fun m hm => ?_) hS
    obtain ⟨i, hi⟩ := not_forall.1 fun h' => hm (finsum_eq_zero_of_forall_eq_zero h')
    exact h1 i hi⟩

theorem osum_apply (f : ι → D.over 𝕜) (h : LocFinOver f) (m : I) : (osum f h).1 m = ∑ᶠ i, (f i).1 m := rfl

theorem osum_support {f : ι → D.over 𝕜} {S : Set I} (h : LocFinOver f) (h1 : ∀ i, support (f i).1 ⊆ S) : support (osum f h).1 ⊆ S := fun m hm => by
  obtain ⟨i, hi⟩ := not_forall.1 fun h' => hm (finsum_eq_zero_of_forall_eq_zero h')
  exact h1 i hi

variable [CharZero 𝕜]

/-- The coefficients of a product, as a sum over a given finite set. -/
theorem over_mul_apply_eq {S T : Set I} (hS : D.Adm S) (hT : D.Adm T) {f g : D.over 𝕜} (hf : support f.1 ⊆ S) (hg : support g.1 ⊆ T) (n : I) :
    (f * g).1 n = ∑ p ∈ (D.pair_finite hS hT n).toFinset, f.1 p.1 * g.1 p.2 * (D.c p.1 p.2 n : 𝕜) := by
  rw [ProductData.over_mul_apply]
  refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
  simp only [mem_support, ne_eq, mul_eq_zero, Rat.cast_eq_zero, not_or] at hp
  simpa using ⟨hf hp.1.1, hg hp.1.2, hp.2⟩

theorem mul_osum_apply (x : D.over 𝕜) {f : ι → D.over 𝕜} (h : LocFinOver f) (n : I) : (x * osum f h).1 n = ∑ᶠ i, (x * f i).1 n := by
  obtain ⟨S, hS, h1⟩ := h.supp
  have e : ∀ i, (x * f i).1 n = _ := fun i => over_mul_apply_eq x.2 hS subset_rfl (h1 i) n
  rw [over_mul_apply_eq x.2 hS subset_rfl (osum_support h h1) n, finsum_congr e, finsum_sum_comm]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [osum_apply, mul_right_comm, ← smul_eq_mul (_ * _), smul_finsum]
    exact finsum_congr fun i => by rw [smul_eq_mul]; ring
  · exact fun p _ => (h.fin p.2).subset fun i hi => right_ne_zero_of_mul (left_ne_zero_of_mul hi)

theorem osum_mul_apply (x : D.over 𝕜) {f : ι → D.over 𝕜} (h : LocFinOver f) (n : I) : (osum f h * x).1 n = ∑ᶠ i, (f i * x).1 n := by
  obtain ⟨S, hS, h1⟩ := h.supp
  have e : ∀ i, (f i * x).1 n = _ := fun i => over_mul_apply_eq hS x.2 (h1 i) subset_rfl n
  rw [over_mul_apply_eq hS x.2 (osum_support h h1) subset_rfl n, finsum_congr e, finsum_sum_comm]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [osum_apply, mul_assoc, mul_comm, ← smul_eq_mul (_ * _), smul_finsum]
    exact finsum_congr fun i => by rw [smul_eq_mul]; ring
  · exact fun p _ => (h.fin p.1).subset fun i hi => left_ne_zero_of_mul (left_ne_zero_of_mul hi)

omit [CharZero 𝕜] in
theorem finsum_nat_succ_over {g : ℕ → 𝕜} (h : (support g).Finite) : ∑ᶠ k, g k = g 0 + ∑ᶠ k, g (k + 1) := by
  obtain ⟨M, hM⟩ := h.bddAbove
  have h1 : support g ⊆ ↑(Finset.range (M + 2)) := fun k hk => by
    have := hM hk
    simp only [Finset.coe_range, Set.mem_Iio]; omega
  have h2 : (support fun k => g (k + 1)) ⊆ ↑(Finset.range (M + 1)) := fun k hk => by
    have := hM (show k + 1 ∈ support g from hk)
    simp only [Finset.coe_range, Set.mem_Iio]; omega
  rw [finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h2, Finset.sum_range_succ', add_comm]

theorem osum_pow_succ {x : D.over 𝕜} (h : LocFinOver fun k : ℕ => x ^ k) (n : I) :
    (osum _ h).1 n = (1 : D.over 𝕜).1 n + ∑ᶠ k : ℕ, (x ^ (k + 1)).1 n := by
  rw [osum_apply, finsum_nat_succ_over (h.fin n), pow_zero]

/-- `∑ x^k = 1 + x ∑ x^k`. -/
theorem osum_pow_eq {x : D.over 𝕜} (h : LocFinOver fun k : ℕ => x ^ k) : osum _ h = 1 + x * osum _ h :=
  Subtype.ext (funext fun n => (osum_pow_succ h n).trans (congrArg _ (by
    rw [mul_osum_apply]; exact finsum_congr fun k => by rw [pow_succ'])))

theorem osum_pow_eq' {x : D.over 𝕜} (h : LocFinOver fun k : ℕ => x ^ k) : osum _ h = 1 + osum _ h * x :=
  Subtype.ext (funext fun n => (osum_pow_succ h n).trans (congrArg _ (by
    rw [osum_mul_apply]; exact finsum_congr fun k => by rw [pow_succ])))

/-- **`1 - x` is invertible if the powers of `x` can be summed.** -/
def unitOfPowOver (x : D.over 𝕜) (h : LocFinOver fun k : ℕ => x ^ k) : (D.over 𝕜)ˣ where
  val := 1 - x
  inv := osum _ h
  val_inv := by rw [sub_mul, one_mul]; exact sub_eq_of_eq_add (osum_pow_eq h)
  inv_val := by rw [mul_sub, mul_one]; exact sub_eq_of_eq_add (osum_pow_eq' h)

end Series

/-! ## 2. The second completion over `𝕜` -/

variable {O : Type*} (V : Vars O) (K : ℝ≥0) (𝕜 : Type*) [Field 𝕜]

/-- **The second completion of the Weyl algebra with coefficients in `𝕜`.** -/
abbrev Vars.HatOver : Submodule 𝕜 (Mon O → 𝕜) := (V.dataHat K).over 𝕜

variable {V K 𝕜}

namespace HatOver

theorem ext {f g : V.HatOver K 𝕜} (h : ∀ n, f.1 n = g.1 n) : f = g := Subtype.ext (funext h)

theorem isReduced (f : V.HatOver K 𝕜) {m : Mon O} (h : f.1 m ≠ 0) : m.IsReduced V := f.2.1 m h

theorem neg_apply (f : V.HatOver K 𝕜) (m : Mon O) : (-f).1 m = -f.1 m := rfl

/-- `(-1)^{|f|}` on homogeneous elements. -/
def grade (f : V.HatOver K 𝕜) : V.HatOver K 𝕜 := ⟨fun m => (χ (V.mpar m) : 𝕜) * f.1 m, (V.dataHat K).adm_mono (fun _ hm => right_ne_zero_of_mul hm) f.2⟩

theorem grade_apply (f : V.HatOver K 𝕜) (m : Mon O) : (grade f).1 m = (χ (V.mpar m) : 𝕜) * f.1 m := rfl

variable [CharZero 𝕜]

theorem mul_apply (f g : V.HatOver K 𝕜) (n : Mon O) : (f * g).1 n = ∑ᶠ p : Mon O × Mon O, f.1 p.1 * g.1 p.2 * (V.c p.1 p.2 n : 𝕜) := rfl

omit [CharZero 𝕜] in
open Classical in
theorem one_apply (m : Mon O) : (1 : V.HatOver K 𝕜).1 m = if m = 0 then 1 else 0 := by
  change (((V.dataHat K).basis (V.dataHat K).one).1 m : 𝕜) = _
  rw [ProductData.basis_apply (V.dataHat K).one_mem]
  change ((if m = 0 then 1 else 0 : ℚ) : 𝕜) = _
  split_ifs <;> simp

/-- A monomial of a product comes from a contraction of monomials of the factors. -/
theorem exists_of_mul_ne {f g : V.HatOver K 𝕜} {n : Mon O} (h : (f * g).1 n ≠ 0) : ∃ m m', f.1 m ≠ 0 ∧ g.1 m' ≠ 0 ∧ Contr m m' n := by
  obtain ⟨m, hm, m', hm', hc⟩ := ProductData.support_mulOver_subset (D := V.dataHat K) f.1 g.1 h
  exact ⟨m, m', hm, hm', Vars.exists_contraction hc⟩

theorem grade_grade (f : V.HatOver K 𝕜) : grade (grade f) = f := ext fun m => by
  rw [grade_apply, grade_apply, ← mul_assoc, χ_cast_mul_self, one_mul]

theorem grade_mul (f g : V.HatOver K 𝕜) : grade (f * g) = grade f * grade g := by
  refine ext fun n => ?_
  rw [grade_apply, mul_apply, mul_apply, ← smul_eq_mul, smul_finsum]
  refine finsum_congr fun p => ?_
  rw [grade_apply, grade_apply, smul_eq_mul]
  by_cases h : V.c p.1 p.2 n = 0
  · simp [h]
  · rw [mpar_of_c h, χ_add]; push_cast; ring

theorem grade_one : grade (1 : V.HatOver K 𝕜) = 1 := by
  calc grade (1 : V.HatOver K 𝕜) = grade 1 * grade (grade 1) := by rw [grade_grade, mul_one]
    _ = grade (1 * grade 1) := (grade_mul _ _).symm
    _ = 1 := by rw [one_mul, grade_grade]

omit [CharZero 𝕜] in
/-- A series whose monomials have the parity `a`. -/
theorem grade_of_parity {f : V.HatOver K 𝕜} {a : ZMod 2} (h : ∀ m, f.1 m ≠ 0 → V.mpar m = a) : grade f = (χ a : 𝕜) • f := ext fun m => by
  change _ = (χ a : 𝕜) * f.1 m
  rw [grade_apply]
  by_cases h0 : f.1 m = 0
  · rw [h0, mul_zero, mul_zero]
  · rw [h m h0]

end HatOver

variable [CharZero 𝕜]

variable (V K 𝕜) in
/-- **The parity of the second completion over `𝕜`.** -/
def parityOver : Parity (V.HatOver K 𝕜) where
  σ :=
    { toFun := HatOver.grade
      map_one' := HatOver.grade_one
      map_mul' := HatOver.grade_mul
      map_zero' := HatOver.ext fun _ => mul_zero _
      map_add' := fun _ _ => HatOver.ext fun _ => mul_add _ _ _ }
  invol := HatOver.grade_grade

/-! ## 3. The series without the partners of some letters -/

variable (V K 𝕜) in
/-- **The series which do not contain the letters `q_o` for `o ∈ s`**, a subring. -/
def noPartner (s : Set O) : Subring (V.HatOver K 𝕜) where
  carrier := {f | ∀ m, f.1 m ≠ 0 → ∀ o ∈ s, m.q o = 0}
  zero_mem' := fun _ h => absurd rfl h
  one_mem' := fun m h o _ => by
    classical
    rw [HatOver.one_apply] at h
    rw [show m = 0 from by_contra fun h3 => h (if_neg h3)]; rfl
  add_mem' := fun {f g} hf hg m h o ho => by
    by_cases h1 : f.1 m = 0
    · refine hg m (fun h2 => h ?_) o ho
      change f.1 m + g.1 m = 0
      rw [h1, h2, add_zero]
    · exact hf m h1 o ho
  neg_mem' := fun {f} hf m h => hf m fun h1 => h (by rw [HatOver.neg_apply, h1, neg_zero])
  mul_mem' := fun {f g} hf hg n h o ho => by
    obtain ⟨m, m', h1, h2, Z, h3, -⟩ := HatOver.exists_of_mul_ne h
    have h4 := congrArg (fun q : O →₀ ℕ => q o) h3
    simp only [Finsupp.add_apply, hf _ h1 o ho, hg _ h2 o ho] at h4
    omega

theorem mem_noPartner {s : Set O} {f : V.HatOver K 𝕜} : f ∈ noPartner V K 𝕜 s ↔ ∀ m, f.1 m ≠ 0 → ∀ o ∈ s, m.q o = 0 := Iff.rfl

theorem grade_mem_noPartner {s : Set O} {f : V.HatOver K 𝕜} (h : f ∈ noPartner V K 𝕜 s) : HatOver.grade f ∈ noPartner V K 𝕜 s :=
  fun m hm => h m (right_ne_zero_of_mul hm)

variable (V K 𝕜) in
/-- **The parity of this subring.** -/
def parityOn (s : Set O) : Parity (noPartner V K 𝕜 s) where
  σ := ((parityOver V K 𝕜).σ.comp (noPartner V K 𝕜 s).subtype).codRestrict _ fun f => grade_mem_noPartner f.2
  invol f := Subtype.ext (HatOver.grade_grade f.1)

theorem parityOn_σ {s : Set O} (f : noPartner V K 𝕜 s) : (((parityOn V K 𝕜 s).σ f : noPartner V K 𝕜 s) : V.HatOver K 𝕜) = HatOver.grade f.1 := rfl

/-! ## 4. Graded commutation -/

/-- A letter `p_o` commutes in the graded sense with the words which do not contain `q_o`. -/
theorem p_mul_word (o : O) (N P : List O) (h : o ∉ N) : W.p V o * word V N P = χ (V.π o * (parity V N + parity V P)) • (word V N P * W.p V o) := by
  have h1 : ∀ N : List O, o ∉ N → W.p V o * (N.map (W.q V)).prod = χ (V.π o * parity V N) • ((N.map (W.q V)).prod * W.p V o) := by
    intro N hN
    induction N with
    | nil => simp [parity]
    | cons a N ih =>
      have h := W.p_mul_q_of_ne (V := V) (o := o) (o' := a) fun h => hN (h ▸ List.mem_cons_self)
      rw [sgn_eq_χ] at h
      rw [List.map_cons, List.prod_cons, ← mul_assoc, h, smul_mul_assoc, mul_assoc, ih fun h => hN (List.mem_cons_of_mem _ h), mul_smul_comm, smul_smul, ← χ_add, mul_assoc,
        show parity V (a :: N) = V.π a + parity V N by simp [parity], mul_add]
  have h2 : ∀ P : List O, W.p V o * (P.map (W.p V)).prod = χ (V.π o * parity V P) • ((P.map (W.p V)).prod * W.p V o) := by
    intro P
    induction P with
    | nil => simp [parity]
    | cons a P ih =>
      have h := W.pp (V := V) o a
      rw [sgn_eq_χ] at h
      rw [List.map_cons, List.prod_cons, ← mul_assoc, h, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul, ← χ_add, mul_assoc, show parity V (a :: P) = V.π a + parity V P by simp [parity], mul_add]
  rw [word, ← mul_assoc, h1 N h, smul_mul_assoc, mul_assoc, h2, mul_smul_comm, smul_smul, ← χ_add, mul_add, mul_assoc]

/-- A word in the letters `p` commutes in the graded sense with the words which do not contain the partners. -/
theorem pWord_mul_word (Q N P : List O) (h : ∀ o ∈ Q, o ∉ N) : word V [] Q * word V N P = χ (parity V Q * (parity V N + parity V P)) • (word V N P * word V [] Q) := by
  have e : ∀ Q, word V [] Q = (Q.map (W.p V)).prod := fun Q => one_mul _
  induction Q with
  | nil => simp [e, parity]
  | cons o Q ih =>
    have h1 := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    rw [e] at h1 ⊢
    rw [List.map_cons, List.prod_cons, mul_assoc, h1, mul_smul_comm, ← mul_assoc, p_mul_word o N P (h o List.mem_cons_self), smul_mul_assoc, smul_smul, ← χ_add, mul_assoc,
      show parity V (o :: Q) = V.π o + parity V Q by simp [parity]]
    congr 2; ring

/-- **The structure constants for a monomial in the letters `p`** and a monomial without their partners. -/
theorem c_swap {m m' : Mon O} (h : m.q = 0) (h' : ∀ o, m.p o ≠ 0 → m'.q o = 0) (n : Mon O) : V.c m m' n = χ (V.mpar m * V.mpar m') * V.c m' m n := by
  classical
  by_cases hm : m.IsReduced V
  swap
  · rw [show V.c m m' n = 0 from by_contra fun h => hm (Vars.reduced_of_c h).1, show V.c m' m n = 0 from by_contra fun h => hm (Vars.reduced_of_c h).2.1, mul_zero]
  by_cases hm' : m'.IsReduced V
  swap
  · rw [show V.c m m' n = 0 from by_contra fun h => hm' (Vars.reduced_of_c h).2.1, show V.c m' m n = 0 from by_contra fun h => hm' (Vars.reduced_of_c h).1, mul_zero]
  obtain ⟨Q, hQ⟩ := exists_cnt m.p
  obtain ⟨N, hN⟩ := exists_cnt m'.q
  obtain ⟨P, hP⟩ := exists_cnt m'.p
  have e : (⟨cnt [], cnt Q, m.h, m.A⟩ : Mon O) = m := by rw [hQ, cnt_nil, ← h]
  have e' : (⟨cnt N, cnt P, m'.h, m'.A⟩ : Mon O) = m' := by rw [hN, hP]
  have p1 : V.mpar m = parity V Q := by rw [← e, mpar_cnt]; simp [parity]
  have p2 : V.mpar m' = parity V N + parity V P := by rw [← e', mpar_cnt]
  have h1 := wordT_eq (V := V) [] Q m.h m.A
  have h2 := wordT_eq (V := V) N P m'.h m'.A
  rw [e] at h1
  rw [e'] at h2
  have hmem : ∀ (l : List O) (o : O), o ∈ l → cnt l o ≠ 0 := by
    intro l
    induction l with
    | nil => exact fun o ho => absurd ho List.not_mem_nil
    | cons a l ih =>
      intro o ho h0
      rw [cnt_cons, Finsupp.add_apply] at h0
      rcases List.mem_cons.1 ho with rfl | ho
      · rw [Finsupp.single_eq_same] at h0; omega
      · exact ih o ho (by omega)
  have h3 : ∀ o ∈ Q, o ∉ N := fun o ho hoN => hmem N o hoN (by rw [hN]; exact h' o (by rw [← hQ]; exact hmem Q o ho))
  have h4 : wordT V [] Q m.h m.A * wordT V N P m'.h m'.A = χ (V.mpar m * V.mpar m') • (wordT V N P m'.h m'.A * wordT V [] Q m.h m.A) := by
    rw [p1, p2]
    calc word V [] Q * mon V ⟨0, 0, m.h, m.A⟩ * (word V N P * mon V ⟨0, 0, m'.h, m'.A⟩)
        = word V [] Q * (mon V ⟨0, 0, m.h, m.A⟩ * word V N P) * mon V ⟨0, 0, m'.h, m'.A⟩ := by simp only [mul_assoc]
      _ = word V [] Q * word V N P * (mon V ⟨0, 0, m.h, m.A⟩ * mon V ⟨0, 0, m'.h, m'.A⟩) := by rw [mon_central]; simp only [mul_assoc]
      _ = χ (parity V Q * (parity V N + parity V P)) • (word V N P * word V [] Q * (mon V ⟨0, 0, m'.h, m'.A⟩ * mon V ⟨0, 0, m.h, m.A⟩)) := by rw [pWord_mul_word Q N P h3, smul_mul_assoc, mon_central m.h m.A (mon V _)]
      _ = χ (parity V Q * (parity V N + parity V P)) • (word V N P * (word V [] Q * mon V ⟨0, 0, m'.h, m'.A⟩) * mon V ⟨0, 0, m.h, m.A⟩) := by simp only [mul_assoc]
      _ = _ := by rw [← mon_central m'.h m'.A (word V [] Q)]; simp only [wordT, mul_assoc]
  rw [h1, h2, smul_mul_smul_comm, smul_mul_smul_comm, smul_smul] at h4
  have h5 := congrArg (fun f : W V => f.1 n) h4
  change _ * (mon V m * mon V m').1 n = _ * (mon V m' * mon V m).1 n at h5
  rw [mon_mul_mon_apply, mon_mul_mon_apply] at h5
  refine mul_left_cancel₀ (mul_ne_zero (χ_ne_zero (ordExp V [] + ordExp V Q)) (χ_ne_zero (ordExp V N + ordExp V P))) ?_
  linear_combination h5

/-- **A series in the letters `p_o`, `o ∈ s`, in `ħ` and in `T` commutes in the graded sense** with the series which do not contain `q_o` for `o ∈ s`. The first series is odd. -/
theorem HatOver.central_mul {s : Set O} {z f : V.HatOver K 𝕜} (hz : ∀ m, z.1 m ≠ 0 → m.q = 0 ∧ (∀ o, m.p o ≠ 0 → o ∈ s) ∧ V.mpar m = 1) (hf : f ∈ noPartner V K 𝕜 s) :
    z * f = HatOver.grade f * z := by
  refine HatOver.ext fun n => ?_
  rw [HatOver.mul_apply, HatOver.mul_apply, ← finsum_comp_equiv (Equiv.prodComm _ _)]
  refine finsum_congr fun p => ?_
  change z.1 p.2 * f.1 p.1 * (V.c p.2 p.1 n : 𝕜) = _
  rw [HatOver.grade_apply]
  by_cases h1 : z.1 p.2 = 0
  · simp [h1]
  by_cases h2 : f.1 p.1 = 0
  · simp [h2]
  obtain ⟨g1, g2, g3⟩ := hz _ h1
  rw [c_swap g1 (fun o ho => hf _ h2 o (g2 o ho)) n, g3, one_mul]
  push_cast; ring

/-! ## 5. The inverse -/

/-- **The monomials of `N` are joined from at least one monomial of `M₀`.** -/
def HasFactorsOver (M₀ : Set (Mon O)) (N : V.HatOver K 𝕜) : Prop := ∀ n, N.1 n ≠ 0 → ∃ S, S ≠ 0 ∧ IsJoin V K M₀ S n

variable {M₀ : Set (Mon O)}

theorem HasFactorsOver.pow (hM : Elementary V K M₀) {N : V.HatOver K 𝕜} (hN : HasFactorsOver M₀ N) (k : ℕ) :
    ∀ n, ((-N) ^ k).1 n ≠ 0 → ∃ S : Multiset (Mon O), k ≤ S.card ∧ IsJoin V K M₀ S n := by
  classical
  induction k with
  | zero =>
    intro n hn
    rw [pow_zero, HatOver.one_apply] at hn
    have h0 : n = 0 := by by_contra h; exact hn (if_neg h)
    exact ⟨0, Nat.zero_le _, h0 ▸ IsJoin.zero⟩
  | succ k ih =>
    intro n hn
    rw [pow_succ] at hn
    obtain ⟨m, m', h1, h2, h3⟩ := HatOver.exists_of_mul_ne hn
    obtain ⟨S, hS, j⟩ := ih m h1
    obtain ⟨S', hS', j'⟩ := hN m' fun h => h2 (by rw [HatOver.neg_apply, h, neg_zero])
    refine ⟨S + S', ?_, j.contr hM j' h3⟩
    rw [Multiset.card_add]
    exact Nat.add_le_add hS (Multiset.card_pos.2 hS')

/-- **The powers of `-N` can be summed.** -/
theorem HasFactorsOver.locFin (hM : Elementary V K M₀) {N : V.HatOver K 𝕜} (hN : HasFactorsOver M₀ N) : LocFinOver fun k : ℕ => (-N) ^ k := by
  refine ⟨⟨joinSet V K M₀, hM.admHat, fun k n hn => ?_⟩, fun n => ?_⟩
  · obtain ⟨S, -, h⟩ := hN.pow hM k n hn
    exact ⟨HatOver.isReduced _ hn, S, h⟩
  · obtain ⟨R, F, hF⟩ := hM.bounds (max (V.act n.p) (max n.A n.nu))
    refine (Set.finite_Iic R).subset fun k hk => ?_
    obtain ⟨S, h1, h2⟩ := hN.pow hM k n hk
    exact h1.trans (hF S n h2 (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))).1

/-- **`U = 1 + N` is invertible in the second completion over `𝕜`.** -/
def geomUnitOver (hM : Elementary V K M₀) {N : V.HatOver K 𝕜} (hN : HasFactorsOver M₀ N) : (V.HatOver K 𝕜)ˣ := unitOfPowOver (-N) (hN.locFin hM)

theorem geomUnitOver_val (hM : Elementary V K M₀) {N : V.HatOver K 𝕜} (hN : HasFactorsOver M₀ N) : (geomUnitOver hM hN : V.HatOver K 𝕜) = 1 + N := sub_neg_eq_add 1 N

/-- The inverse does not contain the partners of the letters in `s` if `N` does not contain them. -/
theorem geomUnitOver_inv_mem (hM : Elementary V K M₀) {N : V.HatOver K 𝕜} (hN : HasFactorsOver M₀ N) {s : Set O} (h : N ∈ noPartner V K 𝕜 s) :
    ((geomUnitOver hM hN)⁻¹ : (V.HatOver K 𝕜)ˣ).1 ∈ noPartner V K 𝕜 s := by
  intro m hm
  obtain ⟨k, hk⟩ := not_forall.1 fun h' => hm (finsum_eq_zero_of_forall_eq_zero h')
  exact pow_mem (neg_mem h) k m hk

/-- **`U = 1 + N` is invertible in the subring without the partners of the letters in `s`.** -/
def geomUnitOn (hM : Elementary V K M₀) {N : V.HatOver K 𝕜} (hN : HasFactorsOver M₀ N) {s : Set O} (h : N ∈ noPartner V K 𝕜 s) : (noPartner V K 𝕜 s)ˣ where
  val := ⟨1 + N, add_mem (one_mem _) h⟩
  inv := ⟨((geomUnitOver hM hN)⁻¹ : (V.HatOver K 𝕜)ˣ).1, geomUnitOver_inv_mem hM hN h⟩
  val_inv := Subtype.ext (by
    change (1 + N) * _ = 1
    rw [← geomUnitOver_val hM hN]; exact Units.mul_inv _)
  inv_val := Subtype.ext (by
    change _ * (1 + N) = 1
    rw [← geomUnitOver_val hM hN]; exact Units.inv_mul _)

end SFT.Weyl
