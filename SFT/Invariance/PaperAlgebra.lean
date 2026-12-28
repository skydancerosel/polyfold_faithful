import Mathlib.Data.Int.Interval
import SFT.Hamiltonian.HbarHomology

/-!
# The Weyl algebra of Eliashberg–Givental–Hofer

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2.3. The Weyl algebra there consists of all series `∑ f_{Γ,g}(q, z) p^Γ ħ^g`, `g ≥ 0`, where `f_{Γ,g}` is a polynomial in the `q` and a Laurent polynomial in the `z`. No bound is asked which is common to all `Γ`, `g`. The completions `W V` and `WHat V K` have such a common bound, so they are different algebras. This file has the algebra of the source, with the real powers `T^A` in place of the powers of `z`. The `z` record a class in `H₂`, `T` records only an area.

* `Mon.dg`: the number `h + |P|` for the monomial `q^N p^P ħ^h T^A`. It is additive for products with contractions.
* **`Vars.AdmP V pol`**: `h + |P|` is bounded below, and for each `C` the monomials with `T(P) ≤ C`, `h ≤ C` have only finitely many exponents `N`, and only finitely many of them have the area `A ≤ C'`; if `pol` holds, there are only finitely many. So for `pol = True` the coefficients are Laurent polynomials in `T`, for `pol = False` they are series in the completed group ring, in which only finitely many terms have an area below a given number.
* **`WP V pol`**, a `ℚ`-algebra with the structure constants of `W V`. The condition on `h + |P|` admits the series `:e^F:`, in which the powers of `ħ` are not bounded below.
* **`WPPos V pol`**: the series with the powers `ħ^g`, `g ≥ 0`, only. **`mem_WPPos_iff`**: for `pol = True` these are exactly the series of the source: for each `P` and `g` the coefficient has finitely many terms.
* **`hbarPartWP`**: `W₊ = WPPos V pol` with the commutator properties, so that `HbarHam.hbarHomology` is defined.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function

variable {O : Type*}

/-! ## 1. The supports -/

/-- `h + |P|`. -/
def Mon.dg (m : Mon O) : ℤ := m.h + m.p.degree

theorem Contr.dg {m m' n : Mon O} (h : Contr m m' n) : n.dg = m.dg + m'.dg := by
  obtain ⟨Z, -, e2, -, -, e5, -⟩ := h
  have h2 := congrArg (fun a : O →₀ ℕ => (a.degree : ℤ)) e2
  simp only [map_add, Nat.cast_add] at h2
  unfold Mon.dg
  linarith

variable (V : Vars O)

/-- Only finitely many products of letters have a bounded sum of the periods. -/
theorem Vars.finite_act_le (C : ℝ) : {a : O →₀ ℕ | V.act a ≤ C}.Finite := by
  classical
  set S := (V.finite_le C).toFinset with hS
  refine (Set.finite_Iic (∑ o ∈ S, Finsupp.single o ⌊C / V.T o⌋₊)).subset fun a ha o => ?_
  have h1 : a o * V.T o ≤ C := by
    refine le_trans ?_ ha
    by_cases h : o ∈ a.support
    · exact Finset.single_le_sum (f := fun o => (a o : ℝ) * V.T o) (fun o _ => mul_nonneg (Nat.cast_nonneg _) (V.T_pos o).le) h
    · rw [Finsupp.notMem_support_iff.1 h, Nat.cast_zero, zero_mul]; exact V.act_nonneg a
  by_cases h0 : a o = 0
  · rw [h0]; exact zero_le
  have h2 : V.T o ≤ C := le_trans (le_mul_of_one_le_left (V.T_pos o).le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0)) h1
  have h3 : o ∈ S := (V.finite_le C).mem_toFinset.2 h2
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single o (fun o' _ h => Finsupp.single_eq_of_ne' h) fun h => absurd h3 h, Finsupp.single_eq_same]
  exact Nat.le_floor ((le_div_iff₀ (V.T_pos o)).2 h1)

/-- The monomials of `s` with bounded `T(P)` and `h`. -/
def Vars.band (s : Set (Mon O)) (C : ℝ) : Set (Mon O) := {m | m ∈ s ∧ V.act m.p ≤ C ∧ (m.h : ℝ) ≤ C}

variable {V} in
theorem Vars.band_mono {s t : Set (Mon O)} (h : s ⊆ t) {C D : ℝ} (hC : C ≤ D) : V.band s C ⊆ V.band t D := fun _ hm => ⟨h hm.1, hm.2.1.trans hC, hm.2.2.trans hC⟩

/-- **The admissible sets of monomials.** For `pol = True` the coefficients of `p^P ħ^h` are polynomials in `q` and Laurent polynomials in `T`. -/
def Vars.AdmP (pol : Prop) (s : Set (Mon O)) : Prop :=
  (∀ m ∈ s, m.IsReduced V) ∧ (∃ c : ℤ, ∀ m ∈ s, c ≤ m.dg) ∧
    ∀ C : ℝ, (Mon.q '' V.band s C).Finite ∧ (∀ A : ℝ, {m | m ∈ V.band s C ∧ m.A ≤ A}.Finite) ∧ (pol → (V.band s C).Finite)

variable {V} {pol : Prop}

/-- **The factors of a bounded monomial are bounded**: the second factor by `T(P)` and `h + |P|`, then the contracted letters, then the first factor. -/
theorem Vars.AdmP.exists_band {s t : Set (Mon O)} (hs : V.AdmP pol s) (ht : V.AdmP pol t) (C : ℝ) :
    ∃ D : ℝ, ∀ m ∈ s, ∀ m' ∈ t, ∀ n, Contr m m' n → V.act n.p ≤ C → (n.h : ℝ) ≤ C → m ∈ V.band s D ∧ m' ∈ V.band t D := by
  obtain ⟨c, hc⟩ := hs.2.1
  obtain ⟨c', hc'⟩ := ht.2.1
  obtain ⟨E, hE⟩ := ((V.finite_act_le C).image fun a => (a.degree : ℝ)).bddAbove
  obtain ⟨D₁, hD₁⟩ : ∃ D₁ : ℝ, D₁ = max C (C + E - c) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ := ((ht.2.2 D₁).1.image V.act).bddAbove
  refine ⟨max D₁ (max (C + B) (C + E - c')), fun m hm m' hm' n h h1 h2 => ?_⟩
  have e := h.dg
  have g1 := hc m hm
  have g2 := hc' m' hm'
  have g3 : (n.p.degree : ℝ) ≤ E := hE ⟨n.p, h1, rfl⟩
  have e' : (n.h : ℝ) + n.p.degree = m.dg + m'.dg := by exact_mod_cast e
  have g1' : (c : ℝ) ≤ m.dg := by exact_mod_cast g1
  have g2' : (c' : ℝ) ≤ m'.dg := by exact_mod_cast g2
  have k : (m.dg : ℝ) = m.h + m.p.degree := by unfold Mon.dg; push_cast; rfl
  have k' : (m'.dg : ℝ) = m'.h + m'.p.degree := by unfold Mon.dg; push_cast; rfl
  have p0 : (0 : ℝ) ≤ m.p.degree := Nat.cast_nonneg _
  have p0' : (0 : ℝ) ≤ m'.p.degree := Nat.cast_nonneg _
  obtain ⟨z, z0, -, z2, z3, z4⟩ := h.act (V := V)
  have a1 : V.act m'.p ≤ C := by linarith
  have a2 : m' ∈ V.band t D₁ := ⟨hm', a1.trans (hD₁ ▸ le_max_left _ _), le_trans (by linarith) (hD₁ ▸ le_max_right _ _)⟩
  have a3 : V.act m'.q ≤ B := hB ⟨m'.q, ⟨m', a2, rfl⟩, rfl⟩
  exact ⟨⟨hm, le_trans (by linarith [V.act_nonneg m'.p]) ((le_max_left _ _).trans (le_max_right _ _)), le_trans (by linarith) ((le_max_right _ _).trans (le_max_right _ _))⟩,
    band_mono subset_rfl (le_max_left _ _) a2⟩

/-- In a band the areas are bounded below. -/
theorem Vars.AdmP.area_bdd {s : Set (Mon O)} (hs : V.AdmP pol s) (C : ℝ) : ∃ b : ℝ, ∀ m ∈ V.band s C, b ≤ m.A := by
  obtain ⟨b, hb⟩ := (((hs.2.2 C).2.1 0).image Mon.A).bddBelow
  refine ⟨min b 0, fun m hm => ?_⟩
  by_cases h : m.A ≤ 0
  · exact (min_le_left _ _).trans (hb ⟨m, ⟨hm, h⟩, rfl⟩)
  · exact (min_le_right _ _).trans (not_le.1 h).le

/-- **Only finitely many pairs contribute** to the monomials with bounded `T(P)`, `h` and area. -/
theorem Vars.AdmP.pairs_finite {s t : Set (Mon O)} (hs : V.AdmP pol s) (ht : V.AdmP pol t) (C A : ℝ) :
    {p : Mon O × Mon O | p.1 ∈ s ∧ p.2 ∈ t ∧ ∃ n, Contr p.1 p.2 n ∧ V.act n.p ≤ C ∧ (n.h : ℝ) ≤ C ∧ n.A ≤ A}.Finite := by
  obtain ⟨D, hD⟩ := hs.exists_band ht C
  obtain ⟨b, hb⟩ := hs.area_bdd D
  obtain ⟨b', hb'⟩ := ht.area_bdd D
  refine (((hs.2.2 D).2.1 (A - b')).prod ((ht.2.2 D).2.1 (A - b))).subset ?_
  rintro ⟨m, m'⟩ ⟨h1, h2, n, h3, h4, h5, h6⟩
  obtain ⟨k1, k2⟩ := hD m h1 m' h2 n h3 h4 h5
  have e := h3.A
  have := hb m k1
  have := hb' m' k2
  exact ⟨⟨k1, by simp only; linarith⟩, ⟨k2, by simp only; linarith⟩⟩

theorem Vars.AdmP.mono {s t : Set (Mon O)} (h : s ⊆ t) (ht : V.AdmP pol t) : V.AdmP pol s :=
  ⟨fun m hm => ht.1 m (h hm), ht.2.1.imp fun _ hc m hm => hc m (h hm), fun C =>
    ⟨(ht.2.2 C).1.subset (Set.image_mono (Vars.band_mono h le_rfl)), fun A => ((ht.2.2 C).2.1 A).subset fun _ hm => ⟨Vars.band_mono h le_rfl hm.1, hm.2⟩,
      fun hp => ((ht.2.2 C).2.2 hp).subset (Vars.band_mono h le_rfl)⟩⟩

theorem Vars.AdmP.of_finite {s : Set (Mon O)} (h : ∀ m ∈ s, m.IsReduced V) (hs : s.Finite) : V.AdmP pol s := by
  obtain ⟨c, hc⟩ := (hs.image Mon.dg).bddBelow
  have h1 : ∀ C, (V.band s C).Finite := fun C => hs.subset fun _ hm => hm.1
  exact ⟨h, ⟨c, fun m hm => hc ⟨m, hm, rfl⟩⟩, fun C => ⟨(h1 C).image _, fun A => (h1 C).subset fun _ hm => hm.1, fun _ => h1 C⟩⟩

theorem Vars.AdmP.union {s t : Set (Mon O)} (hs : V.AdmP pol s) (ht : V.AdmP pol t) : V.AdmP pol (s ∪ t) := by
  obtain ⟨c, hc⟩ := hs.2.1
  obtain ⟨c', hc'⟩ := ht.2.1
  have e : ∀ C, V.band (s ∪ t) C ⊆ V.band s C ∪ V.band t C := fun C m hm => hm.1.elim (fun h => Or.inl ⟨h, hm.2⟩) fun h => Or.inr ⟨h, hm.2⟩
  refine ⟨fun m hm => hm.elim (hs.1 m) (ht.1 m), ⟨min c c', fun m hm => hm.elim (fun h => (min_le_left _ _).trans (hc m h)) fun h => (min_le_right _ _).trans (hc' m h)⟩, fun C => ⟨?_, fun A => ?_, fun hp => ?_⟩⟩
  · exact (((hs.2.2 C).1.union (ht.2.2 C).1).subset (Set.image_union _ _ _).subset).subset (Set.image_mono (e C))
  · exact (((hs.2.2 C).2.1 A).union ((ht.2.2 C).2.1 A)).subset fun m hm => (e C hm.1).elim (fun h => Or.inl ⟨h, hm.2⟩) fun h => Or.inr ⟨h, hm.2⟩
  · exact (((hs.2.2 C).2.2 hp).union ((ht.2.2 C).2.2 hp)).subset (e C)

/-! ## 2. The algebra -/

variable (V pol)

/-- **The data of the algebra.** -/
def Vars.dataP : ProductData (Mon O) where
  c := V.c
  one := 0
  red := {m | m.IsReduced V}
  Adm := V.AdmP pol
  adm_empty := .of_finite (by simp) Set.finite_empty
  adm_mono := Vars.AdmP.mono
  adm_union := Vars.AdmP.union
  adm_singleton {m} hm := .of_finite (fun _ h => h ▸ hm) (Set.finite_singleton m)
  one_mem := V.data.one_mem
  adm_red h := h.1
  row_finite := Vars.c_finite
  pair_finite hs ht n := (hs.pairs_finite ht (max (V.act n.p) n.h) n.A).subset fun _ hp => ⟨hp.1, hp.2.1, n, Vars.exists_contraction hp.2.2, le_max_left _ _, le_max_right _ _, le_rfl⟩
  adm_mul := by
    intro s t hs ht
    refine ⟨?_, ?_, fun C => ⟨?_, fun A => ?_, fun hp => ?_⟩⟩
    · rintro n ⟨m, -, m', -, h⟩
      exact (Vars.reduced_of_c h).2.2
    · obtain ⟨c, hc⟩ := hs.2.1
      obtain ⟨c', hc'⟩ := ht.2.1
      refine ⟨c + c', ?_⟩
      rintro n ⟨m, hm, m', hm', h⟩
      have h3 : Contr m m' n := Vars.exists_contraction h
      rw [h3.dg]; exact add_le_add (hc m hm) (hc' m' hm')
    · classical
      obtain ⟨D, hD⟩ := hs.exists_band ht C
      refine (((hs.2.2 D).1.prod (ht.2.2 D).1).biUnion fun x _ => Set.finite_Icc 0 (x.1 + x.2)).subset ?_
      rintro _ ⟨n, ⟨⟨m, hm, m', hm', h⟩, h1, h2⟩, rfl⟩
      have h3 : Contr m m' n := Vars.exists_contraction h
      obtain ⟨k1, k2⟩ := hD m hm m' hm' n h3 h1 h2
      obtain ⟨Z, e, -⟩ := h3
      exact Set.mem_biUnion (x := (m.q, m'.q)) ⟨⟨m, k1, rfl⟩, ⟨m', k2, rfl⟩⟩ ⟨zero_le, (e ▸ le_self_add : n.q ≤ m.q + m'.q)⟩
    · refine ((hs.pairs_finite ht C A).biUnion fun p _ => Vars.c_finite (V := V) p.1 p.2).subset ?_
      rintro n ⟨⟨⟨m, hm, m', hm', h⟩, h1, h2⟩, h3⟩
      exact Set.mem_biUnion (x := (m, m')) ⟨hm, hm', n, Vars.exists_contraction h, h1, h2, h3⟩ h
    · obtain ⟨D, hD⟩ := hs.exists_band ht C
      refine ((((hs.2.2 D).2.2 hp).prod ((ht.2.2 D).2.2 hp)).biUnion fun p _ => Vars.c_finite (V := V) p.1 p.2).subset ?_
      rintro n ⟨⟨m, hm, m', hm', h⟩, h1, h2⟩
      exact Set.mem_biUnion (x := (m, m')) (hD m hm m' hm' n (Vars.exists_contraction h) h1 h2) h
  assoc := Vars.c_assoc
  one_c := V.data.one_c
  c_one := V.data.c_one

/-- **The Weyl algebra with the supports of the source**, and with the series `:e^F:`. For `pol = True` the coefficients are Laurent polynomials in `T`, for `pol = False` they lie in the completed group ring. -/
abbrev WP : Submodule ℚ (Mon O → ℚ) := (V.dataP pol).completion

variable {V pol}

theorem WP.ext {f g : WP V pol} (h : ∀ n, f.1 n = g.1 n) : f = g := Subtype.ext (funext h)

theorem WP.exists_of_mul_ne {f g : WP V pol} {n : Mon O} (h : (f * g).1 n ≠ 0) : ∃ m m', f.1 m ≠ 0 ∧ g.1 m' ≠ 0 ∧ V.c m m' n ≠ 0 := by
  obtain ⟨m, hm, m', hm', hc⟩ := ProductData.support_mulFun_subset (D := V.dataP pol) f.1 g.1 h
  exact ⟨m, m', hm, hm', hc⟩

/-- The product has the same coefficients in all completions with the structure constants of `V`. -/
theorem mul_val_congr (D D' : ProductData (Mon O)) (hD : D.c = D'.c) {f g : D.completion} {f' g' : D'.completion} (hf : f.1 = f'.1) (hg : g.1 = g'.1) : (f * g).1 = (f' * g').1 := by
  funext n
  rw [ProductData.mul_apply, ProductData.mul_apply, hf, hg, hD]

/-! ## 3. The parity -/

/-- `(-1)^{|f|}` on homogeneous elements. -/
def WP.grade (f : WP V pol) : WP V pol := ⟨fun m => χ (V.mpar m) * f.1 m, (V.dataP pol).adm_mono (fun _ hm => right_ne_zero_of_mul hm) f.2⟩

theorem WP.grade_apply (f : WP V pol) (m : Mon O) : (WP.grade f).1 m = χ (V.mpar m) * f.1 m := rfl

theorem WP.grade_grade (f : WP V pol) : WP.grade (WP.grade f) = f := WP.ext fun m => by
  rw [WP.grade_apply, WP.grade_apply, ← mul_assoc, χ_mul_self, one_mul]

theorem WP.grade_mul (f g : WP V pol) : WP.grade (f * g) = WP.grade f * WP.grade g := by
  refine WP.ext fun n => ?_
  rw [WP.grade_apply, ProductData.mul_apply, ProductData.mul_apply, ← smul_eq_mul, smul_finsum]
  refine finsum_congr fun p => ?_
  rw [WP.grade_apply, WP.grade_apply, smul_eq_mul]
  by_cases h : (V.dataP pol).c p.1 p.2 n = 0
  · simp [h]
  · rw [mpar_of_c (V := V) h, χ_add]; ring

theorem WP.grade_one : WP.grade (1 : WP V pol) = 1 := by
  calc WP.grade (1 : WP V pol) = WP.grade 1 * WP.grade (WP.grade 1) := by rw [WP.grade_grade, mul_one]
    _ = WP.grade (1 * WP.grade 1) := (WP.grade_mul _ _).symm
    _ = 1 := by rw [one_mul, WP.grade_grade]

variable (V pol) in
/-- **The parity of `WP V pol`.** -/
def parityP : Parity (WP V pol) where
  σ :=
    { toFun := WP.grade
      map_one' := WP.grade_one
      map_mul' := WP.grade_mul
      map_zero' := WP.ext fun _ => mul_zero _
      map_add' := fun _ _ => WP.ext fun _ => mul_add _ _ _ }
  invol := WP.grade_grade

/-! ## 4. The powers of `ħ` -/

variable (V pol) in
/-- The element `ħ^h T^A`. -/
def WP.hT (h : ℤ) (A : ℝ) : WP V pol := (V.dataP pol).basis ⟨0, 0, h, A⟩

theorem red_hT (h : ℤ) (A : ℝ) : (⟨0, 0, h, A⟩ : Mon O).IsReduced V := fun _ _ => ⟨zero_le_one, zero_le_one⟩

theorem WP.hT_val {K : NNReal} (h : ℤ) (A : ℝ) : (WP.hT V pol h A).1 = (WHat.hT V K h A).1 := by
  classical
  funext n
  exact ((V.dataP pol).basis_apply (red_hT h A) n).trans ((V.dataHat K).basis_apply (red_hT h A) n).symm

theorem WP.hT_comm (h : ℤ) (A : ℝ) (f : WP V pol) : WP.hT V pol h A * f = f * WP.hT V pol h A := WP.ext fun n =>
  ((V.dataP pol).basis_mul_apply (red_hT h A) f n).trans (Eq.trans (finsum_congr fun m => congrArg _ (Vars.c_hT h A m n)) ((V.dataP pol).mul_basis_apply (red_hT h A) f n).symm)

theorem WP.hT_mul (h h' : ℤ) (A A' : ℝ) : WP.hT V pol h A * WP.hT V pol h' A' = WP.hT V pol (h + h') (A + A') := Subtype.ext <| by
  rw [mul_val_congr (V.dataP pol) (V.dataHat 0) rfl (WP.hT_val h A) (WP.hT_val h' A'), WHat.hT_mul]
  exact (WP.hT_val _ _).symm

theorem WP.hT_zero : WP.hT V pol 0 0 = 1 := rfl

theorem WP.grade_hT (h : ℤ) (A : ℝ) : WP.grade (WP.hT V pol h A) = WP.hT V pol h A := WP.ext fun n => by
  rw [WP.grade_apply, WP.hT_val (K := 0)]
  exact congrArg (fun f : WHat V 0 => f.1 n) (WHat.parityHat_hT h A)

variable (V pol) in
/-- **The series with the powers `ħ^h`, `h ≥ k`, only.** -/
def WP.hGe (k : ℤ) : Submodule ℚ (WP V pol) where
  carrier := {f | ∀ m, f.1 m ≠ 0 → k ≤ m.h}
  add_mem' {f g} hf hg m hm := by
    by_contra h
    exact hm ((congrArg₂ (· + ·) (not_not.1 (mt (hf m) h)) (not_not.1 (mt (hg m) h))).trans (add_zero _))
  zero_mem' _ hm := absurd rfl hm
  smul_mem' a f hf m hm := hf m (right_ne_zero_of_mul (a := a) hm)

theorem WP.mem_hGe {k : ℤ} {f : WP V pol} : f ∈ WP.hGe V pol k ↔ ∀ m, f.1 m ≠ 0 → k ≤ m.h := Iff.rfl

theorem WP.hGe_mul {j k : ℤ} {f g : WP V pol} (hf : f ∈ WP.hGe V pol j) (hg : g ∈ WP.hGe V pol k) : f * g ∈ WP.hGe V pol (j + k) := fun n hn => by
  obtain ⟨m, m', h1, h2, h3⟩ := WP.exists_of_mul_ne hn
  obtain ⟨Z, -, -, -, -, h, -⟩ := Vars.exists_contraction h3
  have := hf m h1
  have := hg m' h2
  have : (0 : ℤ) ≤ Z.degree := Int.natCast_nonneg _
  omega

theorem WP.hT_mem_hGe {k h : ℤ} (hk : k ≤ h) (A : ℝ) : WP.hT V pol h A ∈ WP.hGe V pol k := fun m hm => by
  classical
  rw [WP.hT, (V.dataP pol).basis_apply (red_hT h A)] at hm
  rw [(ite_ne_right_iff.1 hm).1]; exact hk

theorem WP.grade_mem_hGe {k : ℤ} {f : WP V pol} (hf : f ∈ WP.hGe V pol k) : WP.grade f ∈ WP.hGe V pol k := fun m hm => hf m (right_ne_zero_of_mul (a := χ (V.mpar m)) hm)

/-- **The graded commutator has one more power of `ħ`.** -/
theorem WP.gcomm_mem {j k : ℤ} {f g : WP V pol} (hf : f ∈ WP.hGe V pol j) (hg : g ∈ WP.hGe V pol k) : gcomm (parityP V pol) f g ∈ WP.hGe V pol (j + k + 1) := fun n hn => by
  by_contra h
  exact hn ((gcomm_coeff (V.dataP pol) rfl (fun _ => rfl) (fun _ => rfl) n).trans (gcomm_coeff_eq_zero hf hg h))

variable (V pol) in
/-- **The algebra `W₊`**: the series with the powers `ħ^g`, `g ≥ 0`, only. For `pol = True` this is the Weyl algebra of the source, see `mem_WPPos_iff`. -/
def WPPos : Subalgebra ℚ (WP V pol) where
  carrier := WP.hGe V pol 0
  mul_mem' hf hg := WP.hGe_mul hf hg
  add_mem' hf hg := (WP.hGe V pol 0).add_mem hf hg
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one, ← WP.hT_zero]
    exact (WP.hGe V pol 0).smul_mem r (WP.hT_mem_hGe le_rfl 0)

/-- **The algebra of the source.** A function on the monomials is an element of `W₊` for `pol = True` if and only if its monomials are reduced, contain only the powers `ħ^g`, `g ≥ 0`, and for each product `p^P` and each `g` only finitely many monomials `q^N p^P ħ^g T^A` occur. There is no other condition. -/
theorem mem_WPPos_iff (f : Mon O → ℚ) : (∃ F ∈ WPPos V True, F.1 = f) ↔ (∀ m, f m ≠ 0 → m.IsReduced V ∧ 0 ≤ m.h) ∧ ∀ (P : O →₀ ℕ) (g : ℤ), {m | f m ≠ 0 ∧ m.p = P ∧ m.h = g}.Finite := by
  constructor
  · rintro ⟨F, hF, rfl⟩
    refine ⟨fun m hm => ⟨F.2.1 m hm, hF m hm⟩, fun P g => ((F.2.2.2 (max (V.act P) g)).2.2 trivial).subset ?_⟩
    rintro m ⟨h1, rfl, rfl⟩
    exact ⟨h1, le_max_left _ _, le_max_right _ _⟩
  · rintro ⟨h1, h2⟩
    have h3 : ∀ C, (V.band (support f) C).Finite := fun C => by
      refine (((V.finite_act_le C).prod (Set.finite_Icc 0 ⌊C⌋)).biUnion fun x _ => h2 x.1 x.2).subset fun m hm => ?_
      exact Set.mem_biUnion (x := (m.p, m.h)) ⟨hm.2.1, (h1 m hm.1).2, Int.le_floor.2 hm.2.2⟩ ⟨hm.1, rfl, rfl⟩
    refine ⟨⟨f, fun m hm => (h1 m hm).1, ⟨0, fun m hm => ?_⟩, fun C => ⟨(h3 C).image _, fun A => (h3 C).subset fun _ hm => hm.1, fun _ => h3 C⟩⟩, fun m hm => (h1 m hm).2, rfl⟩
    exact add_nonneg (h1 m hm).2 (Int.natCast_nonneg _)

theorem WP.ħ_mul_mem_iff {f : WP V pol} : WP.hT V pol 1 0 * f ∈ WPPos V pol ↔ f ∈ WP.hGe V pol (-1) := by
  refine ⟨fun h => ?_, fun h => WP.hGe_mul (WP.hT_mem_hGe le_rfl 0) h⟩
  have h1 := WP.hGe_mul (WP.hT_mem_hGe (V := V) (pol := pol) (le_refl (-1)) 0) h
  rwa [← mul_assoc, WP.hT_mul, show (-1 : ℤ) + 1 = 0 by ring, add_zero, add_zero, WP.hT_zero, one_mul] at h1

variable (V pol) in
/-- **`W₊` in the algebra `WP V pol`**, with the properties which define the homology of `[H, ·]` on `W₊`. -/
def hbarPartWP : HbarPart (parityP V pol) where
  pos := WPPos V pol
  hT :=
    { toFun := fun x => WP.hT V pol x.toAdd.1 x.toAdd.2
      map_one' := rfl
      map_mul' := fun x y => by rw [WP.hT_mul]; congr 1 }
  hT_mem x := WP.hT_mem_hGe (Int.natCast_nonneg _) _
  hT_comm x f := WP.hT_comm _ _ f
  hT_even x := WP.grade_hT _ _
  ħinv := WP.hT V pol (-1) 0
  ħinv_mul := by
    change WP.hT V pol (-1) 0 * WP.hT V pol ((1 : ℕ) : ℤ) 0 = 1
    rw [WP.hT_mul]; norm_num; rfl
  σ_mem hf := WP.grade_mem_hGe hf
  comm_mem {H f} odd hH hf := by
    rw [← gcomm_of_odd odd]
    exact WP.gcomm_mem (WP.ħ_mul_mem_iff.1 hH) hf

end SFT.Weyl
