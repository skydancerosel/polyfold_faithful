import SFT.Algebra.MarkedPieces

/-!
# The Hamiltonian with closed forms at `t = 0`, and its differential

* `noQ`: the series which do not contain the partners of the letters `t_i`; they are a subring, and `H(t)` belongs to it (`MarkedPieces.H_mem_noQ`).
* **`evalZero`**: `t = 0` is a ring homomorphism from this subring to the algebra without the letters `t_i`. The monomials are ordered words, so a sign for the order of the letters occurs in the definition.
* **`MarkedPieces.evalZero_H`**: `H(0)` is the Hamiltonian without marked points, `Pieces.H`, if the integrals for the empty word are the weights of the pieces.
* `overGrade`, `MarkedPieces.D`, **`MarkedPieces.D_D`**: the graded commutator with `H(t)` is a differential.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function MarkedPieces

variable {O τ : Type*}

/-! ## 1. The structure constants -/

/-- The product of two words, as a sum over the partial matchings. -/
theorem wordT_mul {V : Vars O} (Nv Pv Nu Pu : List O) (h h' : ℤ) (A A' : ℝ) : wordT V Nv Pv h A * wordT V Nu Pu h' A' =
    ∑ M : PMatch Pv Nu, (M.wsign Nv Pu V * ∏ i : M.dom, (V.κ (Pv.get i.1) : ℚ)) • wordT V (M.restN ++ Nv) (Pu ++ M.restP) (h + h' + M.dom.card) (A + A') := by
  have e1 : wordT V Nv Pv h A * wordT V Nu Pu h' A' = word V Nv Pv * word V Nu Pu * mon V ⟨0, 0, h + h', A + A'⟩ := by
    rw [wordT, wordT, ← mon_central_mul, mul_assoc, ← mul_assoc (mon V _), mon_central h A (word V Nu Pu)]
    simp only [mul_assoc]
  rw [e1, wick, Finset.sum_mul]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [smul_mul_assoc, Pieces.ħ_pow_eq, mon_central, mul_assoc, mon_central_mul, wordT, zero_add, add_comm (M.dom.card : ℤ)]

theorem smul_mon_apply {V : Vars O} {k : Mon O} (hk : k.IsReduced V) (s : ℚ) : (s • mon V k).1 k = s := by
  classical
  change s * (mon V k).1 k = s
  rw [mon_apply, if_pos ⟨rfl, hk⟩, mul_one]

variable (V : Vars O) [Finite τ] (odd : τ → Prop)

/-- The sign which compares the orders of the letters of a monomial. -/
theorem exists_incSign (m : Mon O) : ∃ s : ZMod 2, ∀ (N P : List O) (h : ℤ) (A : ℝ),
    (markedWord V odd N P [] h A).1 (withT m 0) = χ s * (wordT V N P h A).1 m := by
  obtain ⟨s, hs⟩ := exists_sign (isIncl_withForms V odd) [] m.q m.p (by
    have h := isReduced_withT (V := V) (odd := odd) (m := ⟨m.q, m.p, 0, 0⟩) (w := [])
    have h' : IsFree odd [] := fun i _ => by simp
    simp only [withT, cnt_nil, Finsupp.mapDomain_zero] at h ⊢
    rw [h]; exact ⟨fun h => ⟨h, h'⟩, fun h => h.1⟩)
  refine ⟨s, fun N P h A => ?_⟩
  have := hs N P h m.h A m.A
  simpa only [markedWord, withT, cnt_nil, Finsupp.mapDomain_zero, List.map_nil] using this

/-- The sign of a monomial at `t = 0`. -/
def incSign (m : Mon O) : ZMod 2 := (exists_incSign V odd m).choose

variable {V odd}

theorem incSign_spec (m : Mon O) (N P : List O) (h : ℤ) (A : ℝ) : (markedWord V odd N P [] h A).1 (withT m 0) = χ (incSign V odd m) * (wordT V N P h A).1 m :=
  (exists_incSign V odd m).choose_spec N P h A

omit [Finite τ] in
theorem withT_injective : Injective fun m : Mon O => withT m (0 : τ →₀ ℕ) := fun m m' h => by
  have h1 := congrArg Mon.q h
  have h2 := congrArg Mon.p h
  simp only [withT, Finsupp.mapDomain_zero, add_zero] at h1 h2
  exact Mon.ext (Finsupp.mapDomain_injective Sum.inl_injective h1) (Finsupp.mapDomain_injective Sum.inl_injective h2) (show m.h = m'.h from congrArg (fun k : Mon (O ⊕ τ) => k.h) h) (show m.A = m'.A from congrArg (fun k : Mon (O ⊕ τ) => k.A) h)

/-- **The structure constants for monomials without `t`.** -/
theorem c_withT (m m' n : Mon O) : (V.withForms τ odd).c (withT m 0) (withT m' 0) (withT n 0) =
    χ (incSign V odd m) * χ (incSign V odd m') * χ (incSign V odd n) * V.c m m' n := by
  have hf : IsFree odd [] := fun i _ => by simp
  have hred : ∀ m : Mon O, (withT m (0 : τ →₀ ℕ)).IsReduced (V.withForms τ odd) ↔ m.IsReduced V := fun m =>
    (isReduced_withT (V := V) (odd := odd) (m := m) (w := [])).trans ⟨fun h => h.1, fun h => ⟨h, hf⟩⟩
  by_cases hm : m.IsReduced V
  swap
  · rw [show V.c m m' n = 0 from by_contra fun h => hm (Vars.reduced_of_c h).1, mul_zero]
    exact by_contra fun h => hm ((hred m).1 (Vars.reduced_of_c h).1)
  by_cases hm' : m'.IsReduced V
  swap
  · rw [show V.c m m' n = 0 from by_contra fun h => hm' (Vars.reduced_of_c h).2.1, mul_zero]
    exact by_contra fun h => hm' ((hred m').1 (Vars.reduced_of_c h).2.1)
  -- a monomial as a word, in both algebras
  have hw : ∀ m : Mon O, m.IsReduced V → ∃ (N P : List O) (s : ZMod 2), wordT V N P m.h m.A = χ s • mon V m ∧
      markedWord V odd N P [] m.h m.A = χ (incSign V odd m + s) • mon (V.withForms τ odd) (withT m 0) := by
    classical
    intro m hm
    obtain ⟨N, hN⟩ := exists_cnt m.q
    obtain ⟨P, hP⟩ := exists_cnt m.p
    have e : (⟨cnt N, cnt P, m.h, m.A⟩ : Mon O) = m := by rw [hN, hP]
    have h1 := wordT_eq (V := V) N P m.h m.A
    rw [e] at h1
    have h2 := wordT_eq (V := V.withForms τ odd) (N.map Sum.inl) (P.map Sum.inl ++ ([] : List τ).map Sum.inr) m.h m.A
    rw [withT_cnt, cnt_nil, e] at h2
    refine ⟨N, P, _, h1, h2.trans ?_⟩
    have h3 := incSign_spec (V := V) (odd := odd) m N P m.h m.A
    rw [markedWord, h2, h1, smul_mon_apply ((hred m).2 hm), smul_mon_apply hm, ← χ_add] at h3
    rw [h3]
  obtain ⟨N, P, s, h1, h2⟩ := hw m hm
  obtain ⟨N', P', s', h3, h4⟩ := hw m' hm'
  have h5 : (markedWord V odd N P [] m.h m.A * markedWord V odd N' P' [] m'.h m'.A).1 (withT n 0) = χ (incSign V odd n) * (wordT V N P m.h m.A * wordT V N' P' m'.h m'.A).1 n := by
    rw [wordT_mul_wordT, wordT_mul]
    simp only [wpar_nil, zero_mul, χ_zero, one_smul, List.append_nil]
    rw [MarkedPieces.apply_sum, MarkedPieces.apply_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    change _ * (markedWord V odd _ _ [] _ _).1 (withT n 0) = _ * (_ * (wordT V _ _ _ _).1 n)
    rw [incSign_spec]; ring
  rw [h1, h2, h3, h4, smul_mul_smul_comm, smul_mul_smul_comm] at h5
  change _ * (mon _ _ * mon _ _ : W (V.withForms τ odd)).1 _ = _ * (_ * (mon _ _ * mon _ _ : W V).1 _) at h5
  rw [mon_mul_mon_apply, mon_mul_mon_apply, χ_add, χ_add] at h5
  have a1 := χ_mul_self s
  have a2 := χ_mul_self s'
  have a3 := χ_mul_self (incSign V odd m)
  have a4 := χ_mul_self (incSign V odd m')
  have a5 : χ s * χ s' * χ (incSign V odd m) * χ (incSign V odd m') ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (χ_ne_zero _) (χ_ne_zero _)) (χ_ne_zero _)) (χ_ne_zero _)
  refine mul_left_cancel₀ a5 ?_
  linear_combination h5 - (χ s * χ s' * χ (incSign V odd n) * V.c m m' n) * (χ (incSign V odd m') * χ (incSign V odd m') * a3 + a4)

/-! ## 2. The evaluation -/

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

variable (V odd 𝕜) in
/-- **The series without the partners of the letters `t_i`.** -/
def noQ : Subring ((V.withForms τ odd).data.over 𝕜) where
  carrier := {f | ∀ m, f.1 m ≠ 0 → ∀ i, m.q (Sum.inr i) = 0}
  zero_mem' := fun _ h => absurd rfl h
  one_mem' := fun m h i => by
    classical
    have h1 : ((V.withForms τ odd).data.basis (V.withForms τ odd).data.one).1 m ≠ 0 := Rat.cast_ne_zero.1 h
    rw [ProductData.basis_apply (V.withForms τ odd).data.one_mem] at h1
    have h2 : m = 0 := by by_contra h3; exact h1 (if_neg h3)
    rw [h2]; rfl
  add_mem' := fun {f g} hf hg m h i => by
    by_cases h1 : f.1 m = 0
    · refine hg m (fun h2 => h ?_) i
      change f.1 m + g.1 m = 0
      rw [h1, h2, add_zero]
    · exact hf m h1 i
  neg_mem' := fun {f} hf m h => hf m fun h1 => h (by change -(f.1 m) = 0; rw [h1, neg_zero])
  mul_mem' := fun {f g} hf hg n h i => by
    obtain ⟨p, hp⟩ := not_forall.1 fun h' => h (finsum_eq_zero_of_forall_eq_zero h')
    obtain ⟨Z, h1, -⟩ := Vars.exists_contraction (Rat.cast_ne_zero.1 (right_ne_zero_of_mul hp))
    have h2 := congrArg (fun q : O ⊕ τ →₀ ℕ => q (Sum.inr i)) h1
    simp only [Finsupp.add_apply, hf _ (left_ne_zero_of_mul (left_ne_zero_of_mul hp)) i, hg _ (right_ne_zero_of_mul (left_ne_zero_of_mul hp)) i] at h2
    omega

omit [Finite τ] in
/-- A monomial without `t` and without its partners. -/
theorem exists_withT {n : Mon (O ⊕ τ)} (h : ∀ i, n.q (Sum.inr i) = 0) (h' : ∀ i, n.p (Sum.inr i) = 0) : ∃ m : Mon O, withT m (0 : τ →₀ ℕ) = n := by
  have key : ∀ q : O ⊕ τ →₀ ℕ, (∀ i, q (Sum.inr i) = 0) → (q.comapDomain Sum.inl Sum.inl_injective.injOn).mapDomain Sum.inl = q := fun q hq =>
    Finsupp.mapDomain_comapDomain _ Sum.inl_injective _ fun x hx => by
      rcases x with o | i
      · exact ⟨o, rfl⟩
      · exact absurd (hq i) (Finsupp.mem_support_iff.1 hx)
  refine ⟨⟨n.q.comapDomain Sum.inl Sum.inl_injective.injOn, n.p.comapDomain Sum.inl Sum.inl_injective.injOn, n.h, n.A⟩, ?_⟩
  refine Mon.ext (key _ h) ?_ rfl rfl
  simp only [withT, Finsupp.mapDomain_zero, add_zero]
  exact key _ h'

theorem val_withT (m : Mon O) : (V.withForms τ odd).val (withT m 0) = V.val m := by
  obtain ⟨P, hP⟩ := exists_cnt m.p
  have h1 := MarkedPieces.act_word (V := V) (odd := odd) P []
  rw [List.map_nil, List.append_nil, cnt_map, hP] at h1
  simp only [Vars.val, withT, Finsupp.mapDomain_zero, add_zero, h1, List.length_nil, Nat.cast_zero]
  rw [← hP, act_cnt]

/-- The coefficients at `t = 0`. -/
def evalFun (f : (V.withForms τ odd).data.over 𝕜) : V.data.over 𝕜 :=
  ⟨fun m => (χ (incSign V odd m) : 𝕜) * f.1 (withT m 0), by
    obtain ⟨h1, ⟨b, h2⟩, h3⟩ : (V.withForms τ odd).Adm (support f.1) := f.2
    have h0 : ∀ m : Mon O, (χ (incSign V odd m) : 𝕜) * f.1 (withT m 0) ≠ 0 → withT m 0 ∈ support f.1 := fun m hm => right_ne_zero_of_mul hm
    refine ⟨fun m hm => ?_, ⟨b, fun m hm => h2 _ (h0 m hm)⟩, fun C => ?_⟩
    · exact (isReduced_withT (V := V) (odd := odd) (m := m) (w := [])).1 (h1 _ (h0 m hm)) |>.1
    · refine ((h3 C).preimage withT_injective.injOn).subset fun m hm => ⟨h0 m hm.1, ?_⟩
      change (V.withForms τ odd).val (withT m 0) ≤ C
      rw [val_withT]; exact hm.2⟩

omit [CharZero 𝕜] in
theorem evalFun_apply (f : (V.withForms τ odd).data.over 𝕜) (m : Mon O) : (evalFun f).1 m = (χ (incSign V odd m) : 𝕜) * f.1 (withT m 0) := rfl

theorem χ_cast_mul_self (a : ZMod 2) : (χ a : 𝕜) * (χ a : 𝕜) = 1 := by exact_mod_cast congrArg (Rat.cast : ℚ → 𝕜) (χ_mul_self a)

theorem evalFun_mul {f g : (V.withForms τ odd).data.over 𝕜} (hf : f ∈ noQ V odd 𝕜) (hg : g ∈ noQ V odd 𝕜) : evalFun (f * g) = evalFun f * evalFun g := by
  refine Subtype.ext (funext fun n => ?_)
  let j : Mon O × Mon O → Mon (O ⊕ τ) × Mon (O ⊕ τ) := Prod.map (fun m => withT m 0) fun m => withT m 0
  have hj : Injective j := withT_injective.prodMap withT_injective
  have h1 : (support fun p : Mon (O ⊕ τ) × Mon (O ⊕ τ) => f.1 p.1 * g.1 p.2 * ((V.withForms τ odd).c p.1 p.2 (withT n 0) : 𝕜)) ⊆ Set.range j := by
    intro p hp
    obtain ⟨Z, e1, e2, e3, e4, -⟩ := Vars.exists_contraction (Rat.cast_ne_zero.1 (right_ne_zero_of_mul hp))
    have q1 := hf _ (left_ne_zero_of_mul (left_ne_zero_of_mul hp))
    have q2 := hg _ (right_ne_zero_of_mul (left_ne_zero_of_mul hp))
    have hn : ∀ i, (withT n (0 : τ →₀ ℕ)).p (Sum.inr i) = 0 := fun i => by
      simp only [withT, Finsupp.mapDomain_zero, add_zero]
      exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
    have hp12 : ∀ i, p.1.p (Sum.inr i) = 0 ∧ p.2.p (Sum.inr i) = 0 := fun i => by
      have a1 := congrArg (fun q : O ⊕ τ →₀ ℕ => q (Sum.inr i)) e2
      have a2 := e4 (Sum.inr i)
      simp only [Finsupp.add_apply, hn i] at a1
      rw [q2 i] at a2
      omega
    obtain ⟨m, hm⟩ := exists_withT q1 fun i => (hp12 i).1
    obtain ⟨m', hm'⟩ := exists_withT q2 fun i => (hp12 i).2
    exact ⟨(m, m'), Prod.ext hm hm'⟩
  rw [evalFun_apply, ProductData.over_mul_apply, ProductData.over_mul_apply]
  change _ * ∑ᶠ p : Mon (O ⊕ τ) × Mon (O ⊕ τ), f.1 p.1 * g.1 p.2 * ((V.withForms τ odd).c p.1 p.2 (withT n 0) : 𝕜) = _
  rw [ProductData.finsum_eq_mem_of_support h1, finsum_mem_range hj, ← smul_eq_mul, smul_finsum]
  refine finsum_congr fun p => ?_
  change _ • (f.1 (withT p.1 0) * g.1 (withT p.2 0) * ((V.withForms τ odd).c (withT p.1 0) (withT p.2 0) (withT n 0) : 𝕜)) =
    (χ (incSign V odd p.1) : 𝕜) * f.1 (withT p.1 0) * ((χ (incSign V odd p.2) : 𝕜) * g.1 (withT p.2 0)) * (V.c p.1 p.2 n : 𝕜)
  rw [c_withT, smul_eq_mul]
  push_cast
  linear_combination ((χ (incSign V odd p.1) : 𝕜) * f.1 (withT p.1 0) * ((χ (incSign V odd p.2) : 𝕜) * g.1 (withT p.2 0)) * (V.c p.1 p.2 n : 𝕜)) * χ_cast_mul_self (𝕜 := 𝕜) (incSign V odd n)

theorem evalFun_one : evalFun (1 : (V.withForms τ odd).data.over 𝕜) = 1 := by
  classical
  refine Subtype.ext (funext fun m => ?_)
  have e1 : (wordT V [] [] 0 0) = 1 := by rw [wordT_zero]; simp [word]
  have e2 : (markedWord V odd [] [] [] 0 0) = 1 := by
    change wordT (V.withForms τ odd) [] [] 0 0 = 1
    rw [wordT_zero]; simp [word]
  have h := incSign_spec (V := V) (odd := odd) m [] [] 0 0
  rw [e1, e2] at h
  change (χ (incSign V odd m) : 𝕜) * (((1 : W (V.withForms τ odd)).1 (withT m 0) : ℚ) : 𝕜) = (((1 : W V).1 m : ℚ) : 𝕜)
  rw [h, ← Rat.cast_mul, ← mul_assoc, χ_mul_self, one_mul]

variable (V odd 𝕜) in
/-- **The evaluation at `t = 0`** is a ring homomorphism. -/
def evalZero : noQ V odd 𝕜 →+* V.data.over 𝕜 where
  toFun f := evalFun f.1
  map_one' := evalFun_one
  map_zero' := Subtype.ext (funext fun _ => mul_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => mul_add _ _ _)
  map_mul' f g := evalFun_mul f.2 g.2

/-! ## 3. The grading and the differential -/

/-- The grading automorphism over `𝕜`. -/
def overGrade (f : V.data.over 𝕜) : V.data.over 𝕜 := ⟨fun m => (χ (V.mpar m) : 𝕜) * f.1 m, V.data.adm_mono (fun _ hm => right_ne_zero_of_mul hm) f.2⟩

omit [CharZero 𝕜] in
theorem overGrade_apply (f : V.data.over 𝕜) (m : Mon O) : (overGrade f).1 m = (χ (V.mpar m) : 𝕜) * f.1 m := rfl

theorem overGrade_mul (f g : V.data.over 𝕜) : overGrade (f * g) = overGrade f * overGrade g := by
  refine Subtype.ext (funext fun n => ?_)
  rw [overGrade_apply, ProductData.over_mul_apply, ProductData.over_mul_apply, ← smul_eq_mul, smul_finsum]
  refine finsum_congr fun p => ?_
  rw [overGrade_apply, overGrade_apply, smul_eq_mul]
  by_cases h : V.data.c p.1 p.2 n = 0
  · simp [h]
  · rw [mpar_of_c h, χ_add]; push_cast; ring

theorem overGrade_grade (f : V.data.over 𝕜) : overGrade (overGrade f) = f := Subtype.ext (funext fun m => by
  rw [overGrade_apply, overGrade_apply, ← mul_assoc, χ_cast_mul_self, one_mul])

namespace MarkedPieces

variable {X : Type*} (S : MarkedPieces V odd 𝕜 X)

theorem H_mem_noQ : S.H ∈ noQ V odd 𝕜 := fun m h i => by
  obtain ⟨j, hj⟩ := not_forall.1 fun h' => h (finsum_eq_zero_of_forall_eq_zero h')
  obtain ⟨-, h2, -⟩ := S.term_ne (Rat.cast_ne_zero.1 (right_ne_zero_of_mul hj))
  rw [h2, withT_cnt]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)

omit [Finite τ] in
theorem wd_zero : wd (0 : τ →₀ ℕ) = [] := List.Perm.eq_nil (perm_of_cnt (cnt_wd 0))

/-- **`H(0)` is the Hamiltonian without marked points.** -/
theorem evalZero_H (S₀ : Pieces V X) (hN : S.N = S₀.N) (hP : S.P = S₀.P) (hg : S.g = S₀.g) (hA : S.A = S₀.A) (hc : ∀ x, S.c x [] = (S₀.c x : 𝕜)) :
    evalZero V odd 𝕜 ⟨S.H, S.H_mem_noQ⟩ = V.data.cast 𝕜 S₀.H := by
  classical
  refine Subtype.ext (funext fun m => ?_)
  change (χ (incSign V odd m) : 𝕜) * S.H.1 (withT m 0) = ((∑ᶠ x, (S₀.term x).1 m : ℚ) : 𝕜)
  have h1 : (support fun i : X × (τ →₀ ℕ) => S.coef i * ((S.term i).1 (withT m 0) : 𝕜)) ⊆ Set.range fun x => (x, (0 : τ →₀ ℕ)) := by
    rintro ⟨x, a⟩ hi
    obtain ⟨-, h2, -⟩ := S.term_ne (Rat.cast_ne_zero.1 (right_ne_zero_of_mul hi))
    rw [withT_cnt] at h2
    have h3 := congrArg (fun n : Mon (O ⊕ τ) => n.p.comapDomain Sum.inr Sum.inr_injective.injOn) h2
    simp only [withT_inr, cnt_wd] at h3
    exact ⟨x, Prod.ext rfl h3⟩
  rw [H_apply, ProductData.finsum_eq_mem_of_support h1, finsum_mem_range fun x y h => congrArg Prod.fst h, cast_finsum, ← smul_eq_mul, smul_finsum]
  refine finsum_congr fun x => ?_
  change _ = ((S₀.c x * χ (parity V (S₀.N x)) * (wordT V (S₀.N x) (S₀.P x) (S₀.g x - 1) (S₀.A x)).1 m : ℚ) : 𝕜)
  unfold coef term
  simp only [wd_zero, fac_zero, div_one, hc]
  by_cases h0 : S₀.c x = 0
  · simp [h0]
  rw [if_neg (Rat.cast_ne_zero.2 h0), mword, incSign_spec, ← hN, ← hP, ← hg, ← hA]
  have h2 : S.sg x [] = parity V (S.N x) := by
    have h3 := S₀.odd x h0
    rw [← hN, ← hP] at h3
    have key : ∀ a b : ZMod 2, b + a = 1 → a * b + a + 0 = a := by decide
    exact key _ _ h3
  rw [h2, smul_eq_mul]
  push_cast
  linear_combination ((χ (parity V (S.N x)) : 𝕜) * (S₀.c x : 𝕜) * ((wordT V (S.N x) (S.P x) (S.g x - 1) (S.A x)).1 m : 𝕜)) * χ_cast_mul_self (𝕜 := 𝕜) (incSign V odd m)

theorem overGrade_H : overGrade S.H = -S.H := Subtype.ext (funext fun m => by
  rw [overGrade_apply]
  change _ = -(S.H.1 m)
  by_cases h : S.H.1 m = 0
  · simp [h]
  · rw [S.isOdd_H m h, χ_one]; simp)

/-- The graded commutator with `H(t)`. -/
def D (f : (V.withForms τ odd).data.over 𝕜) : (V.withForms τ odd).data.over 𝕜 := S.H * f - overGrade f * S.H

/-- **The graded commutator with `H(t)` is a differential.** -/
theorem D_D (h : S.Boundary) (f : (V.withForms τ odd).data.over 𝕜) : S.D (S.D f) = 0 := by
  have h1 := S.H_mul_H h
  have h2 : overGrade (S.H * f - overGrade f * S.H) = -(S.H * overGrade f) + f * S.H := by
    have e : ∀ a b : (V.withForms τ odd).data.over 𝕜, overGrade (a - b) = overGrade a - overGrade b := fun a b => Subtype.ext (funext fun m => mul_sub _ _ _)
    rw [e, overGrade_mul, overGrade_mul, overGrade_H, overGrade_grade]; noncomm_ring
  unfold D
  rw [h2]
  calc S.H * (S.H * f - overGrade f * S.H) - (-(S.H * overGrade f) + f * S.H) * S.H = (S.H * S.H) * f - f * (S.H * S.H) := by noncomm_ring
    _ = 0 := by rw [h1]; simp

end MarkedPieces

end SFT.Weyl
