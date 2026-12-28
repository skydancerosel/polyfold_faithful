import SFT.Algebra.CompletedSum
import Mathlib.Data.Rat.BigOperators

/-!
# Coefficients in a larger field

The coefficients of the Hamiltonian of a symplectic field theory with marked points are integrals of closed forms (Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, arXiv math/0010059, 2.2), so they are real numbers. The structure constants of the algebra are rational. For a field `𝕜` of characteristic `0` this file has the algebra of the series with coefficients in `𝕜` for the same structure constants and the same admissible supports. A tensor product with `𝕜` would be too small, since a series can have infinitely many coefficients which are linearly independent over `ℚ`.

* `ProductData.over`: the series `I → 𝕜` with admissible support; **`ProductData.instRingOver`**, `ProductData.instAlgebraOver`: they are a `𝕜`-algebra.
* `ProductData.cast`: the injective ring homomorphism from the algebra over `ℚ`.
* `wsum c f`: the sum `∑ c_i f_i` of a family of rational series with coefficients in `𝕜`, and **`wsum_mul_wsum_apply`**: the coefficients of a product of two sums. So all formulas for products of rational series can be used over `𝕜`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function

variable {I : Type*} {𝕜 : Type*} [Field 𝕜]

/-- Sums of rational numbers in `𝕜`. -/
theorem cast_finsum [CharZero 𝕜] {ι : Type*} (F : ι → ℚ) : ((∑ᶠ i, F i : ℚ) : 𝕜) = ∑ᶠ i, (F i : 𝕜) :=
  (Rat.castHom 𝕜).toAddMonoidHom.map_finsum_of_injective Rat.cast_injective F

namespace ProductData

variable (𝕜) in
/-- The series with coefficients in `𝕜` and admissible support. -/
def over (D : ProductData I) : Submodule 𝕜 (I → 𝕜) where
  carrier := {f | D.Adm (support f)}
  add_mem' hf hg := D.adm_mono (support_add _ _) (D.adm_union hf hg)
  zero_mem' := by simpa using D.adm_empty
  smul_mem' a f hf := D.adm_mono (support_const_smul_subset a f) hf

variable {D : ProductData I} [CharZero 𝕜]

/-- The coefficients of the product of two series. -/
def mulOver (D : ProductData I) (f g : I → 𝕜) (n : I) : 𝕜 := ∑ᶠ p : I × I, f p.1 * g p.2 * (D.c p.1 p.2 n : 𝕜)

theorem mulOver_support_finite {f g : I → 𝕜} (hf : f ∈ D.over 𝕜) (hg : g ∈ D.over 𝕜) (n : I) :
    (support fun p : I × I => f p.1 * g p.2 * (D.c p.1 p.2 n : 𝕜)).Finite := by
  refine (D.pair_finite hf hg n).subset fun p hp => ?_
  simp only [mem_support, ne_eq, mul_eq_zero, Rat.cast_eq_zero, not_or] at hp
  exact ⟨hp.1.1, hp.1.2, hp.2⟩

theorem support_mulOver_subset (f g : I → 𝕜) :
    support (D.mulOver f g) ⊆ {n | ∃ i ∈ support f, ∃ j ∈ support g, D.c i j n ≠ 0} := by
  intro n hn
  obtain ⟨p, hp⟩ := not_forall.1 fun h => hn (finsum_eq_zero_of_forall_eq_zero h)
  simp only [mul_eq_zero, Rat.cast_eq_zero, not_or] at hp
  exact ⟨p.1, hp.1.1, p.2, hp.1.2, hp.2⟩

theorem mulOver_mem {f g : I → 𝕜} (hf : f ∈ D.over 𝕜) (hg : g ∈ D.over 𝕜) :
    D.mulOver f g ∈ D.over 𝕜 :=
  D.adm_mono (support_mulOver_subset f g) (D.adm_mul hf hg)

theorem add_mulOver {f f' g : I → 𝕜} (hf : f ∈ D.over 𝕜) (hf' : f' ∈ D.over 𝕜) (hg : g ∈ D.over 𝕜) :
    D.mulOver (f + f') g = D.mulOver f g + D.mulOver f' g := by
  funext n
  simp only [mulOver, Pi.add_apply]
  rw [← finsum_add_distrib (mulOver_support_finite hf hg n) (mulOver_support_finite hf' hg n)]
  exact finsum_congr fun p => by ring

theorem mulOver_add {f g g' : I → 𝕜} (hf : f ∈ D.over 𝕜) (hg : g ∈ D.over 𝕜) (hg' : g' ∈ D.over 𝕜) :
    D.mulOver f (g + g') = D.mulOver f g + D.mulOver f g' := by
  funext n
  simp only [mulOver, Pi.add_apply]
  rw [← finsum_add_distrib (mulOver_support_finite hf hg n) (mulOver_support_finite hf hg' n)]
  exact finsum_congr fun p => by ring

omit [CharZero 𝕜] in
theorem smul_mulOver (a : 𝕜) (f g : I → 𝕜) : D.mulOver (a • f) g = a • D.mulOver f g := by
  funext n
  simp only [mulOver, Pi.smul_apply, smul_eq_mul]
  rw [← smul_eq_mul, smul_finsum]
  exact finsum_congr fun p => by simp only [smul_eq_mul]; ring

omit [CharZero 𝕜] in
theorem mulOver_smul (a : 𝕜) (f g : I → 𝕜) : D.mulOver f (a • g) = a • D.mulOver f g := by
  funext n
  simp only [mulOver, Pi.smul_apply, smul_eq_mul]
  rw [← smul_eq_mul, smul_finsum]
  exact finsum_congr fun p => by simp only [smul_eq_mul]; ring

theorem cast_assoc (i j k n : I) : ∑ᶠ m, (D.c i j m : 𝕜) * (D.c m k n : 𝕜) = ∑ᶠ m, (D.c j k m : 𝕜) * (D.c i m n : 𝕜) := by
  have h : ∀ F G : I → ℚ, ∑ᶠ m, (F m : 𝕜) * (G m : 𝕜) = ((∑ᶠ m, F m * G m : ℚ) : 𝕜) := fun F G => by
    rw [cast_finsum]
    exact finsum_congr fun m => (Rat.cast_mul _ _).symm
  rw [h, h, D.assoc]

/-- **The associative law for series.** -/
theorem mulOver_assoc {f g h : I → 𝕜} (hf : f ∈ D.over 𝕜) (hg : g ∈ D.over 𝕜) (hh : h ∈ D.over 𝕜) :
    D.mulOver (D.mulOver f g) h = D.mulOver f (D.mulOver g h) := by
  funext n
  -- both sides are sums over the quadruples `(i, j, k, m)`
  have hL : D.mulOver (D.mulOver f g) h n =
      ∑ᶠ t : I × I × I, f t.1 * g t.2.1 * h t.2.2 * ∑ᶠ m, (D.c t.1 t.2.1 m : 𝕜) * (D.c m t.2.2 n : 𝕜) := by
    let F : (I × I) × (I × I) → 𝕜 := fun q => f q.2.1 * g q.2.2 * (D.c q.2.1 q.2.2 q.1.1 : 𝕜) * (h q.1.2 * (D.c q.1.1 q.1.2 n : 𝕜))
    have hF : (support F).Finite := by
      refine ((D.pair_finite (D.adm_mul hf hg) hh n).biUnion fun p _ =>
        (Set.finite_singleton p).prod (D.pair_finite hf hg p.1)).subset fun q hq => ?_
      simp only [F, mem_support, ne_eq, mul_eq_zero, Rat.cast_eq_zero, not_or] at hq
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := hq
      exact Set.mem_biUnion (x := q.1) ⟨⟨_, h1, _, h2, h3⟩, h4, h5⟩ ⟨rfl, h1, h2, h3⟩
    let e : (I × I × I) × I ≃ (I × I) × (I × I) :=
      { toFun := fun t => ((t.2, t.1.2.2), (t.1.1, t.1.2.1)), invFun := fun q => ((q.2.1, q.2.2, q.1.2), q.1.1)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    calc D.mulOver (D.mulOver f g) h n = ∑ᶠ p : I × I, ∑ᶠ r : I × I, F (p, r) := finsum_congr fun p => by
          rw [mul_assoc]
          exact finsum_mul' _ _ (mulOver_support_finite hf hg p.1)
      _ = ∑ᶠ q, F q := (finsum_curry F hF).symm
      _ = ∑ᶠ t, F (e t) := (finsum_comp_equiv e).symm
      _ = ∑ᶠ t : I × I × I, ∑ᶠ m, F (e (t, m)) := finsum_curry (fun t => F (e t)) (hF.preimage e.injective.injOn)
      _ = _ := finsum_congr fun t => by
          rw [mul_finsum' _ _ ((D.row_finite t.1 t.2.1).subset fun m hm => Rat.cast_ne_zero.1 (left_ne_zero_of_mul hm))]
          exact finsum_congr fun m => by simp only [F, e, Equiv.coe_fn_mk]; ring
  have hR : D.mulOver f (D.mulOver g h) n =
      ∑ᶠ t : I × I × I, f t.1 * g t.2.1 * h t.2.2 * ∑ᶠ m, (D.c t.2.1 t.2.2 m : 𝕜) * (D.c t.1 m n : 𝕜) := by
    let F : (I × I) × (I × I) → 𝕜 := fun q => g q.2.1 * h q.2.2 * (D.c q.2.1 q.2.2 q.1.2 : 𝕜) * (f q.1.1 * (D.c q.1.1 q.1.2 n : 𝕜))
    have hF : (support F).Finite := by
      refine ((D.pair_finite hf (D.adm_mul hg hh) n).biUnion fun p _ =>
        (Set.finite_singleton p).prod (D.pair_finite hg hh p.2)).subset fun q hq => ?_
      simp only [F, mem_support, ne_eq, mul_eq_zero, Rat.cast_eq_zero, not_or] at hq
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := hq
      exact Set.mem_biUnion (x := q.1) ⟨h4, ⟨_, h1, _, h2, h3⟩, h5⟩ ⟨rfl, h1, h2, h3⟩
    let e : (I × I × I) × I ≃ (I × I) × (I × I) :=
      { toFun := fun t => ((t.1.1, t.2), (t.1.2.1, t.1.2.2)), invFun := fun q => ((q.1.1, q.2.1, q.2.2), q.1.2)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    calc D.mulOver f (D.mulOver g h) n = ∑ᶠ p : I × I, ∑ᶠ r : I × I, F (p, r) := finsum_congr fun p => by
          rw [mul_comm (f p.1), mul_assoc]
          exact finsum_mul' _ _ (mulOver_support_finite hg hh p.2)
      _ = ∑ᶠ q, F q := (finsum_curry F hF).symm
      _ = ∑ᶠ t, F (e t) := (finsum_comp_equiv e).symm
      _ = ∑ᶠ t : I × I × I, ∑ᶠ m, F (e (t, m)) := finsum_curry (fun t => F (e t)) (hF.preimage e.injective.injOn)
      _ = _ := finsum_congr fun t => by
          rw [mul_finsum' _ _ ((D.row_finite t.2.1 t.2.2).subset fun m hm => Rat.cast_ne_zero.1 (left_ne_zero_of_mul hm))]
          exact finsum_congr fun m => by simp only [F, e, Equiv.coe_fn_mk]; ring
  rw [hL, hR]
  exact finsum_congr fun t => by rw [cast_assoc]

/-- The series with rational coefficients, as a series over `𝕜`. -/
def castFun (f : I → ℚ) : I → 𝕜 := fun m => (f m : 𝕜)

omit [CharZero 𝕜] in
theorem castFun_mem {f : I → ℚ} (hf : f ∈ D.completion) : (castFun f : I → 𝕜) ∈ D.over 𝕜 :=
  D.adm_mono (fun m hm (h : f m = 0) => hm (by simp [castFun, h])) hf

omit [CharZero 𝕜] in
theorem one_mulOver {f : I → 𝕜} (hf : f ∈ D.over 𝕜) : D.mulOver (castFun (D.basis D.one).1) f = f := by
  classical
  funext n
  rw [mulOver, finsum_eq_single _ (D.one, n)]
  · by_cases h : f n = 0
    · simp [h]
    · simp [castFun, basis_apply D.one_mem, D.one_c n (D.adm_red hf h)]
  · rintro ⟨i, j⟩ hj
    by_cases h : f j = 0
    · simp [h]
    by_cases hi : i = D.one
    · subst hi
      have : n ≠ j := fun h' => hj (by rw [h'])
      simp [D.one_c j (D.adm_red hf h), this]
    · simp [castFun, basis_apply D.one_mem, hi]

omit [CharZero 𝕜] in
theorem mulOver_one {f : I → 𝕜} (hf : f ∈ D.over 𝕜) : D.mulOver f (castFun (D.basis D.one).1) = f := by
  classical
  funext n
  rw [mulOver, finsum_eq_single _ (n, D.one)]
  · by_cases h : f n = 0
    · simp [h]
    · simp [castFun, basis_apply D.one_mem, D.c_one n (D.adm_red hf h)]
  · rintro ⟨j, i⟩ hj
    by_cases h : f j = 0
    · simp [h]
    by_cases hi : i = D.one
    · subst hi
      have : n ≠ j := fun h' => hj (by rw [h'])
      simp [D.c_one j (D.adm_red hf h), this]
    · simp [castFun, basis_apply D.one_mem, hi]

instance : Mul (D.over 𝕜) := ⟨fun f g => ⟨D.mulOver f.1 g.1, mulOver_mem f.2 g.2⟩⟩
instance : One (D.over 𝕜) := ⟨⟨castFun (D.basis D.one).1, castFun_mem (D.basis D.one).2⟩⟩

/-- **The series with coefficients in `𝕜` are a ring.** -/
instance instRingOver : Ring (D.over 𝕜) where
  __ := (inferInstance : AddCommGroup (D.over 𝕜))
  mul := (· * ·)
  one := 1
  mul_assoc f g h := Subtype.ext (mulOver_assoc f.2 g.2 h.2)
  one_mul f := Subtype.ext (one_mulOver f.2)
  mul_one f := Subtype.ext (mulOver_one f.2)
  left_distrib f g h := Subtype.ext (mulOver_add f.2 g.2 h.2)
  right_distrib f g h := Subtype.ext (add_mulOver f.2 g.2 h.2)
  zero_mul f := Subtype.ext (show D.mulOver 0 f.1 = 0 by simpa using smul_mulOver (D := D) 0 0 f.1)
  mul_zero f := Subtype.ext (show D.mulOver f.1 0 = 0 by simpa using mulOver_smul (D := D) 0 f.1 0)

instance instAlgebraOver : Algebra 𝕜 (D.over 𝕜) :=
  Algebra.ofModule (fun a f g => Subtype.ext (smul_mulOver a f.1 g.1)) (fun a f g => Subtype.ext (mulOver_smul a f.1 g.1))

/-- The coefficients of a product. -/
theorem over_mul_apply (f g : D.over 𝕜) (n : I) : (f * g).1 n = ∑ᶠ p : I × I, f.1 p.1 * g.1 p.2 * (D.c p.1 p.2 n : 𝕜) := rfl

variable (𝕜) in
/-- **The homomorphism from the algebra over `ℚ`.** -/
def cast (D : ProductData I) : D.completion →+* D.over 𝕜 where
  toFun f := ⟨castFun f.1, castFun_mem f.2⟩
  map_one' := rfl
  map_zero' := Subtype.ext (funext fun _ => Rat.cast_zero)
  map_add' _ _ := Subtype.ext (funext fun _ => Rat.cast_add _ _)
  map_mul' f g := Subtype.ext (funext fun n => by
    change ((∑ᶠ p : I × I, f.1 p.1 * g.1 p.2 * D.c p.1 p.2 n : ℚ) : 𝕜) = ∑ᶠ p : I × I, (f.1 p.1 : 𝕜) * (g.1 p.2 : 𝕜) * (D.c p.1 p.2 n : 𝕜)
    rw [cast_finsum]
    exact finsum_congr fun p => by simp)

@[simp] theorem cast_apply (f : D.completion) (m : I) : (D.cast 𝕜 f).1 m = (f.1 m : 𝕜) := rfl

theorem cast_injective : Injective (D.cast 𝕜) := fun f g h => Subtype.ext (funext fun m =>
  Rat.cast_injective (α := 𝕜) (congrFun (congrArg Subtype.val h) m))

end ProductData

/-! ## Sums of rational series with coefficients in `𝕜` -/

variable {D : ProductData I} [CharZero 𝕜] {ι κ : Type*}

/-- **The sum `∑ c_i f_i`** of a family of rational series with coefficients in `𝕜`. -/
def wsum (c : ι → 𝕜) (f : ι → D.completion) (h : LocFin f) : D.over 𝕜 :=
  ⟨fun m => ∑ᶠ i, c i * ((f i).1 m : 𝕜), by
    obtain ⟨S, hS, h1⟩ := h.supp
    refine D.adm_mono (fun m hm => ?_) hS
    obtain ⟨i, hi⟩ := not_forall.1 fun h' => hm (finsum_eq_zero_of_forall_eq_zero h')
    exact h1 i (Rat.cast_ne_zero.1 (right_ne_zero_of_mul hi))⟩

theorem wsum_apply (c : ι → 𝕜) (f : ι → D.completion) (h : LocFin f) (m : I) : (wsum c f h).1 m = ∑ᶠ i, c i * ((f i).1 m : 𝕜) := rfl

/-- The sum of a family of rational series, seen over `𝕜`. -/
theorem cast_csum (f : ι → D.completion) (h : LocFin f) : D.cast 𝕜 (csum f h) = wsum (fun _ => 1) f h := by
  refine Subtype.ext (funext fun m => ?_)
  rw [ProductData.cast_apply, csum_apply, wsum_apply, cast_finsum]
  exact finsum_congr fun i => (one_mul _).symm

/-- **The coefficients of the product of two sums**: `(∑ c_i f_i) (∑ d_j g_j) = ∑ c_i d_j f_i g_j`. -/
theorem wsum_mul_wsum_apply (c : ι → 𝕜) (d : κ → 𝕜) {f : ι → D.completion} {g : κ → D.completion} (hf : LocFin f) (hg : LocFin g) (n : I) :
    (wsum c f hf * wsum d g hg).1 n = ∑ᶠ p : ι × κ, c p.1 * d p.2 * ((f p.1 * g p.2).1 n : 𝕜) := by
  classical
  obtain ⟨S, hS, h1⟩ := hf.supp
  obtain ⟨T, hT, h2⟩ := hg.supp
  have hQ := D.pair_finite hS hT n
  have e1 : ∀ i j, ((f i * g j).1 n : 𝕜) = ∑ p ∈ hQ.toFinset, ((f i).1 p.1 : 𝕜) * ((g j).1 p.2 : 𝕜) * (D.c p.1 p.2 n : 𝕜) := by
    intro i j
    rw [ProductData.mul_apply, finsum_eq_sum_of_support_subset (s := hQ.toFinset)]
    · push_cast; rfl
    · intro p hp
      simp only [mem_support, ne_eq, mul_eq_zero, not_or] at hp
      simpa using ⟨h1 i hp.1.1, h2 j hp.1.2, hp.2⟩
  have e2 : (wsum c f hf * wsum d g hg).1 n = ∑ p ∈ hQ.toFinset, (wsum c f hf).1 p.1 * (wsum d g hg).1 p.2 * (D.c p.1 p.2 n : 𝕜) := by
    rw [ProductData.over_mul_apply]
    refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
    simp only [mem_support, ne_eq, mul_eq_zero, Rat.cast_eq_zero, not_or] at hp
    obtain ⟨i, hi⟩ := not_forall.1 fun h' => hp.1.1 (finsum_eq_zero_of_forall_eq_zero h')
    obtain ⟨j, hj⟩ := not_forall.1 fun h' => hp.1.2 (finsum_eq_zero_of_forall_eq_zero h')
    simpa using ⟨h1 i (Rat.cast_ne_zero.1 (right_ne_zero_of_mul hi)), h2 j (Rat.cast_ne_zero.1 (right_ne_zero_of_mul hj)), hp.2⟩
  let A := hQ.toFinset.biUnion fun p => (hf.fin p.1).toFinset
  let B := hQ.toFinset.biUnion fun p => (hg.fin p.2).toFinset
  have hA : ∀ p ∈ hQ.toFinset, ∀ i, (f i).1 p.1 ≠ 0 → i ∈ A := fun p hp i hi => Finset.mem_biUnion.2 ⟨p, hp, by simpa using hi⟩
  have hB : ∀ p ∈ hQ.toFinset, ∀ j, (g j).1 p.2 ≠ 0 → j ∈ B := fun p hp j hj => Finset.mem_biUnion.2 ⟨p, hp, by simpa using hj⟩
  have hs : support (fun p : ι × κ => c p.1 * d p.2 * ((f p.1 * g p.2).1 n : 𝕜)) ⊆ ↑(A ×ˢ B) := fun p hp => by
    have hp' := right_ne_zero_of_mul hp
    rw [e1] at hp'
    obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp'
    simp only [ne_eq, mul_eq_zero, Rat.cast_eq_zero, not_or] at hne
    simpa using ⟨hA q hq _ hne.1.1, hB q hq _ hne.1.2⟩
  rw [e2, finsum_eq_sum_of_support_subset _ hs]
  simp only [e1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [wsum_apply, wsum_apply, finsum_eq_sum_of_support_subset _ (s := A) fun i hi => hA q hq i (Rat.cast_ne_zero.1 (right_ne_zero_of_mul hi)),
    finsum_eq_sum_of_support_subset _ (s := B) fun j hj => hB q hq j (Rat.cast_ne_zero.1 (right_ne_zero_of_mul hj)), Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

end SFT.Weyl
