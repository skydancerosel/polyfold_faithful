import SFT.Algebra.BoundaryAlgebra
import SFT.Invariance.Conjugation
import Mathlib.Data.NNReal.Basic

/-!
# A second completion of the Weyl algebra

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2, 2.3. The generating series of the curves in a cobordism, connected or not, contains products of arbitrarily many planes, so the powers of `ħ` in it are not bounded below. It does not lie in the algebra `W V` of `SFT/Algebra/WeylAlgebra.lean`. This file has a completion which contains such series, with the same structure constants.

**`ħ` is invertible in this algebra** (as it is in `W V`), and series with unbounded negative powers of `ħ` occur. So torsion with respect to `ħ` is not seen by the homology of `[H, ·]` on it.

* `Mon.nu`: `ν = 2 h + |N| + |P|` for the monomial `q^N p^P ħ^h T^A`; it is `-χ` for a curve. `Contr m m' n`: `n` arises from `m m'` by contractions; `ν` and `A` are additive.
* `Vars.AdmHat V K`: the condition on the supports, with a constant `K ≥ 0`: for some `c`, `A ≥ -c` and `T(N) ≤ T(P) + K A + c`; and for every `C` only finitely many monomials have `T(P) ≤ C`, `A ≤ C`, `ν ≤ C`. For holomorphic curves the bound of the periods holds with a constant `K` which depends only on `Q`, `λ`, `ω`, `J`.
* **`WHat V K`**, a `ℚ`-algebra; `parityHat`: its parity.
* `hatSub V K`: the subalgebra of `W V` of the series which satisfy the second condition too; **`toHat`**: its embedding in `WHat V K`. `admHat_of_adm`: for a series of `W V` only the bound of the periods has to be checked.
* **`hamHat`**: an odd element `H` of `hatSub` with `H H = 0` in `W V` is such an element of `WHat V K`. `Pieces.H_mem_hatSub`: the generating series of rigid pieces.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function
open scoped NNReal

variable {O : Type*}

/-! ## 1. Contractions -/

/-- `ν = 2 h + |N| + |P|`. -/
def Mon.nu (m : Mon O) : ℤ := 2 * m.h + m.q.degree + m.p.degree

/-- `n` arises from the product of `m` and `m'` by the contraction of a set `Z` of pairs. -/
def Contr (m m' n : Mon O) : Prop := ∃ Z : O →₀ ℕ,
  n.q + Z = m.q + m'.q ∧ n.p + Z = m.p + m'.p ∧ Z ≤ m.p ∧ Z ≤ m'.q ∧ n.h = m.h + m'.h + Z.degree ∧ n.A = m.A + m'.A

theorem contr_add (m m' : Mon O) : Contr m m' (m + m') := ⟨0, by simp, by simp, zero_le, zero_le, by simp, rfl⟩

theorem Contr.nu {m m' n : Mon O} (h : Contr m m' n) : n.nu = m.nu + m'.nu := by
  obtain ⟨Z, e1, e2, -, -, e5, -⟩ := h
  have h1 := congrArg (fun a : O →₀ ℕ => (a.degree : ℤ)) e1
  have h2 := congrArg (fun a : O →₀ ℕ => (a.degree : ℤ)) e2
  simp only [map_add, Nat.cast_add] at h1 h2
  unfold Mon.nu
  linarith

theorem Contr.A {m m' n : Mon O} (h : Contr m m' n) : n.A = m.A + m'.A := h.choose_spec.2.2.2.2.2

theorem Contr.finite (m m' : Mon O) : {n | Contr m m' n}.Finite := by
  classical
  refine ((Set.finite_Icc 0 m.p).image fun Z => (⟨m.q + m'.q - Z, m.p + m'.p - Z, m.h + m'.h + Z.degree, m.A + m'.A⟩ : Mon O)).subset ?_
  rintro n ⟨Z, h1, h2, h3, -, h5, h6⟩
  refine ⟨Z, ⟨zero_le, h3⟩, ?_⟩
  ext1
  · simp only [← h1, add_tsub_cancel_right]
  · simp only [← h2, add_tsub_cancel_right]
  · exact h5.symm
  · exact h6.symm

variable (V : Vars O)

theorem Vars.act_mono {a b : O →₀ ℕ} (h : a ≤ b) : V.act a ≤ V.act b := by
  classical
  rw [← add_tsub_cancel_of_le h, V.act_add]; linarith [V.act_nonneg (b - a)]

variable {V}

/-- The periods in a contraction: `z` is the period of the contracted letters. -/
theorem Contr.act {m m' n : Mon O} (h : Contr m m' n) : ∃ z : ℝ, 0 ≤ z ∧ V.act n.q + z = V.act m.q + V.act m'.q ∧ V.act n.p + z = V.act m.p + V.act m'.p ∧ z ≤ V.act m.p ∧ z ≤ V.act m'.q := by
  obtain ⟨Z, e1, e2, e3, e4, -, -⟩ := h
  exact ⟨V.act Z, V.act_nonneg Z, by rw [← V.act_add, ← V.act_add, e1], by rw [← V.act_add, ← V.act_add, e2], V.act_mono e3, V.act_mono e4⟩

/-! ## 2. The supports -/

variable (V) (K : ℝ≥0)

/-- **The admissible sets of monomials** of the second completion. -/
def Vars.AdmHat (s : Set (Mon O)) : Prop :=
  (∀ m ∈ s, m.IsReduced V) ∧ (∃ c : ℝ, ∀ m ∈ s, -c ≤ m.A ∧ V.act m.q ≤ V.act m.p + K * m.A + c) ∧
    ∀ C : ℝ, {m | m ∈ s ∧ V.act m.p ≤ C ∧ m.A ≤ C ∧ (m.nu : ℝ) ≤ C}.Finite

variable {V K}

/-- For bounded periods and areas `ν` is bounded below. -/
theorem Vars.AdmHat.nu_bdd {s : Set (Mon O)} (hs : V.AdmHat K s) (D : ℝ) : ∃ b : ℝ, ∀ m ∈ s, V.act m.p ≤ D → m.A ≤ D → b ≤ (m.nu : ℝ) := by
  obtain ⟨b, hb⟩ := ((hs.2.2 D).image fun m => (m.nu : ℝ)).bddBelow
  refine ⟨min b D, fun m hm h1 h2 => ?_⟩
  by_cases h : (m.nu : ℝ) ≤ D
  · exact (min_le_left _ _).trans (hb ⟨m, ⟨hm, h1, h2, h⟩, rfl⟩)
  · exact (min_le_right _ _).trans (not_le.1 h).le

/-- The main finiteness: only finitely many pairs contribute to the monomials with bounded periods, area and `ν`. -/
theorem Vars.pairs_finite_hat {s t : Set (Mon O)} (hs : V.AdmHat K s) (ht : V.AdmHat K t) (C : ℝ) :
    {p : Mon O × Mon O | p.1 ∈ s ∧ p.2 ∈ t ∧ ∃ n, Contr p.1 p.2 n ∧ V.act n.p ≤ C ∧ n.A ≤ C ∧ (n.nu : ℝ) ≤ C}.Finite := by
  obtain ⟨c, hc⟩ := hs.2.1
  obtain ⟨c', hc'⟩ := ht.2.1
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = max (max (C + c) (C + c')) (max C (2 * C + K * (C + c) + c')) := ⟨_, rfl⟩
  have d1 : C + c ≤ D := hD ▸ (le_max_left _ _).trans (le_max_left _ _)
  have d2 : C + c' ≤ D := hD ▸ (le_max_right _ _).trans (le_max_left _ _)
  have d3 : C ≤ D := hD ▸ (le_max_left _ _).trans (le_max_right _ _)
  have d4 : 2 * C + K * (C + c) + c' ≤ D := hD ▸ (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨b, hb⟩ := hs.nu_bdd D
  obtain ⟨b', hb'⟩ := ht.nu_bdd D
  refine ((hs.2.2 (max D (C - b'))).prod (ht.2.2 (max D (C - b)))).subset ?_
  rintro ⟨m, m'⟩ ⟨h1, h2, n, h3, h4, h5, h6⟩
  obtain ⟨z, z0, -, z2, z3, z4⟩ := h3.act (V := V)
  have hA := h3.A
  have hν : (n.nu : ℝ) = m.nu + m'.nu := by exact_mod_cast h3.nu
  obtain ⟨g1, g2⟩ := hc m h1
  obtain ⟨g3, g4⟩ := hc' m' h2
  have a1 : m.A ≤ D := by linarith
  have a2 : m'.A ≤ C + c := by linarith
  have p2 : V.act m'.p ≤ D := by linarith
  have k1 : (K : ℝ) * m'.A ≤ K * (C + c) := mul_le_mul_of_nonneg_left a2 K.2
  have p1 : V.act m.p ≤ D := by linarith [V.act_nonneg m'.p]
  have n1 := hb m h1 p1 a1
  have n2 := hb' m' h2 p2 (a2.trans d1)
  exact ⟨⟨h1, p1.trans (le_max_left _ _), a1.trans (le_max_left _ _), le_trans (by linarith) (le_max_right _ _)⟩,
    ⟨h2, p2.trans (le_max_left _ _), (a2.trans d1).trans (le_max_left _ _), le_trans (by linarith) (le_max_right _ _)⟩⟩

/-! ## 3. The algebra -/

variable (V K)

/-- **The data of the second completion.** -/
def Vars.dataHat : ProductData (Mon O) where
  c := V.c
  one := 0
  red := {m | m.IsReduced V}
  Adm := V.AdmHat K
  adm_empty := ⟨by simp, ⟨0, by simp⟩, by simp⟩
  adm_mono h ht := ⟨fun m hm => ht.1 m (h hm), ht.2.1.imp fun c hc m hm => hc m (h hm), fun C => (ht.2.2 C).subset fun m hm => ⟨h hm.1, hm.2⟩⟩
  adm_union := by
    rintro s t ⟨h1, ⟨a, ha⟩, h3⟩ ⟨k1, ⟨b, hb⟩, k3⟩
    refine ⟨fun m hm => hm.elim (h1 m) (k1 m), ⟨max a b, fun m hm => ?_⟩, fun C => ((h3 C).union (k3 C)).subset ?_⟩
    · have m1 := le_max_left a b
      have m2 := le_max_right a b
      rcases hm with hm | hm
      · exact ⟨by linarith [(ha m hm).1], by linarith [(ha m hm).2]⟩
      · exact ⟨by linarith [(hb m hm).1], by linarith [(hb m hm).2]⟩
    · rintro m ⟨hm | hm, h⟩
      · exact Or.inl ⟨hm, h⟩
      · exact Or.inr ⟨hm, h⟩
  adm_singleton {m} hm := by
    refine ⟨fun _ h => h ▸ hm, ⟨max (-m.A) (V.act m.q - V.act m.p - K * m.A), ?_⟩, fun C => (Set.finite_singleton m).subset fun _ h => h.1⟩
    intro m' hm'
    rw [Set.mem_singleton_iff.1 hm']
    exact ⟨neg_le.1 (le_max_left _ _), by linarith [le_max_right (-m.A) (V.act m.q - V.act m.p - K * m.A)]⟩
  one_mem := V.data.one_mem
  adm_red h := h.1
  row_finite := Vars.c_finite
  pair_finite hs ht n := (Vars.pairs_finite_hat hs ht (max (V.act n.p) (max n.A n.nu))).subset fun _ hp =>
    ⟨hp.1, hp.2.1, n, Vars.exists_contraction hp.2.2, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  adm_mul := by
    intro s t hs ht
    refine ⟨?_, ?_, fun C => ?_⟩
    · rintro n ⟨m, -, m', -, h⟩
      exact (Vars.reduced_of_c h).2.2
    · obtain ⟨a, ha⟩ := hs.2.1
      obtain ⟨b, hb⟩ := ht.2.1
      refine ⟨a + b, ?_⟩
      rintro n ⟨m, hm, m', hm', h⟩
      have h3 : Contr m m' n := Vars.exists_contraction h
      obtain ⟨z, -, z1, z2, -, -⟩ := h3.act (V := V)
      have hA := h3.A
      have hK : (K : ℝ) * n.A = K * m.A + K * m'.A := by rw [hA, mul_add]
      obtain ⟨g1, g2⟩ := ha m hm
      obtain ⟨g3, g4⟩ := hb m' hm'
      constructor <;> linarith
    · refine ((Vars.pairs_finite_hat hs ht C).biUnion fun p _ => Vars.c_finite (V := V) p.1 p.2).subset ?_
      rintro n ⟨⟨m, hm, m', hm', h⟩, hC⟩
      exact Set.mem_biUnion (x := (m, m')) ⟨hm, hm', n, Vars.exists_contraction h, hC⟩ h
  assoc := Vars.c_assoc
  one_c := V.data.one_c
  c_one := V.data.c_one

/-- **The second completion of the Weyl algebra.** `ħ` is invertible in it, and infinitely many negative powers of `ħ` may occur in a series. -/
abbrev WHat : Submodule ℚ (Mon O → ℚ) := (V.dataHat K).completion

variable {V K}

theorem WHat.ext {f g : WHat V K} (h : ∀ n, f.1 n = g.1 n) : f = g := Subtype.ext (funext h)

theorem WHat.mul_apply (f g : WHat V K) (n : Mon O) : (f * g).1 n = ∑ᶠ p : Mon O × Mon O, f.1 p.1 * g.1 p.2 * V.c p.1 p.2 n := rfl

theorem WHat.isReduced (f : WHat V K) {m : Mon O} (h : f.1 m ≠ 0) : m.IsReduced V := f.2.1 m h

theorem WHat.neg_apply (f : WHat V K) (m : Mon O) : (-f).1 m = -f.1 m := rfl

open Classical in
theorem WHat.one_apply (m : Mon O) : (1 : WHat V K).1 m = if m = 0 then 1 else 0 := ProductData.basis_apply (V.dataHat K).one_mem m

/-- A monomial of a product comes from a contraction of monomials of the factors. -/
theorem WHat.exists_of_mul_ne {f g : WHat V K} {n : Mon O} (h : (f * g).1 n ≠ 0) : ∃ m m', f.1 m ≠ 0 ∧ g.1 m' ≠ 0 ∧ Contr m m' n := by
  obtain ⟨m, hm, m', hm', hc⟩ := ProductData.support_mulFun_subset (D := V.dataHat K) f.1 g.1 h
  exact ⟨m, m', hm, hm', Vars.exists_contraction hc⟩

/-! ## 4. The parity -/

/-- `(-1)^{|f|}` on homogeneous elements. -/
def WHat.grade (f : WHat V K) : WHat V K := ⟨fun m => χ (V.mpar m) * f.1 m, (V.dataHat K).adm_mono (fun _ hm => right_ne_zero_of_mul hm) f.2⟩

theorem WHat.grade_apply (f : WHat V K) (m : Mon O) : (WHat.grade f).1 m = χ (V.mpar m) * f.1 m := rfl

theorem WHat.grade_grade (f : WHat V K) : WHat.grade (WHat.grade f) = f := WHat.ext fun m => by
  rw [WHat.grade_apply, WHat.grade_apply, ← mul_assoc, χ_mul_self, one_mul]

theorem WHat.grade_mul (f g : WHat V K) : WHat.grade (f * g) = WHat.grade f * WHat.grade g := by
  refine WHat.ext fun n => ?_
  rw [WHat.grade_apply, WHat.mul_apply, WHat.mul_apply, ← smul_eq_mul, smul_finsum]
  refine finsum_congr fun p => ?_
  rw [WHat.grade_apply, WHat.grade_apply, smul_eq_mul]
  by_cases h : V.c p.1 p.2 n = 0
  · simp [h]
  · rw [mpar_of_c h, χ_add]; ring

theorem WHat.grade_one : WHat.grade (1 : WHat V K) = 1 := by
  calc WHat.grade (1 : WHat V K) = WHat.grade 1 * WHat.grade (WHat.grade 1) := by rw [WHat.grade_grade, mul_one]
    _ = WHat.grade (1 * WHat.grade 1) := (WHat.grade_mul _ _).symm
    _ = 1 := by rw [one_mul, WHat.grade_grade]

variable (V K) in
/-- **The parity of `WHat V K`.** -/
def parityHat : Parity (WHat V K) where
  σ :=
    { toFun := WHat.grade
      map_one' := WHat.grade_one
      map_mul' := WHat.grade_mul
      map_zero' := WHat.ext fun _ => mul_zero _
      map_add' := fun _ _ => WHat.ext fun _ => mul_add _ _ _ }
  invol := WHat.grade_grade

theorem parityHat_σ (f : WHat V K) : (parityHat V K).σ f = WHat.grade f := rfl

/-! ## 5. Series which lie in both completions -/

/-- **The second condition for a series of `W V`**: only the bound of the periods at the negative ends has to be checked. -/
theorem admHat_of_adm {s : Set (Mon O)} (hs : V.Adm s) {c : ℝ} (h : ∀ m ∈ s, V.act m.q ≤ V.act m.p + K * m.A + c) : V.AdmHat K s := by
  obtain ⟨h1, ⟨a, ha⟩, h3⟩ := hs
  refine ⟨h1, ⟨max c (-a), fun m hm => ⟨?_, ?_⟩⟩, fun C => (h3 (C + C / 2 + C)).subset ?_⟩
  · linarith [(ha m hm).2, le_max_right c (-a)]
  · linarith [h m hm, le_max_left c (-a)]
  · rintro m ⟨hm, k1, k2, k3⟩
    refine ⟨hm, ?_⟩
    have k4 : (m.nu : ℝ) = 2 * m.h + m.q.degree + m.p.degree := by unfold Mon.nu; push_cast; rfl
    have k5 : (0 : ℝ) ≤ m.q.degree := Nat.cast_nonneg _
    have k6 : (0 : ℝ) ≤ m.p.degree := Nat.cast_nonneg _
    unfold Vars.val; linarith

/-- The two algebras have the same unit. -/
theorem one_val : (1 : W V).1 = (1 : WHat V K).1 := by
  classical
  funext m
  rw [WHat.one_apply, one_eq_mon, mon_apply]
  exact if_congr (and_iff_left (V.data.one_mem)) rfl rfl

variable (V K) in
/-- **The series of `W V` which satisfy the second condition**, a subalgebra. -/
def hatSub : Subalgebra ℚ (W V) where
  carrier := {f | V.AdmHat K (support f.1)}
  mul_mem' {f g} hf hg := (V.dataHat K).adm_mono (ProductData.support_mulFun_subset (D := V.dataHat K) f.1 g.1) ((V.dataHat K).adm_mul hf hg)
  add_mem' {f g} hf hg := (V.dataHat K).adm_mono (support_add f.1 g.1) ((V.dataHat K).adm_union hf hg)
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    change r • (1 : W V).1 ∈ (V.dataHat K).completion
    rw [one_val (K := K)]
    exact (V.dataHat K).completion.smul_mem r (1 : WHat V K).2

theorem mem_hatSub {f : W V} : f ∈ hatSub V K ↔ V.AdmHat K (support f.1) := Iff.rfl

theorem mon_mem_hatSub (m : Mon O) : mon V m ∈ hatSub V K := by
  classical
  by_cases h : m.IsReduced V
  · refine (V.dataHat K).adm_mono (fun n hn => ?_) ((V.dataHat K).adm_singleton h)
    have h1 : (mon V m).1 n ≠ 0 := hn
    rw [mon_apply] at h1
    by_contra h2
    exact h1 (if_neg fun h3 => h2 h3.1)
  · rw [mon_of_not_reduced h]; exact zero_mem _

variable (V K) in
/-- **The embedding of these series in the second completion.** -/
def toHat : hatSub V K →ₐ[ℚ] WHat V K :=
  AlgHom.ofLinearMap
    { toFun := fun f => ⟨f.1.1, f.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } (Subtype.ext (one_val (V := V) (K := K))) fun _ _ => rfl

theorem toHat_val (f : hatSub V K) : (toHat V K f).1 = f.1.1 := rfl

theorem toHat_injective : Injective (toHat V K) := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : WHat V K => x.1) h))

theorem toHat_odd {f : hatSub V K} (h : W.IsOdd f.1) : (parityHat V K).σ (toHat V K f) = -toHat V K f :=
  Subtype.ext (congrArg (fun x : W V => x.1) h)

/-- **`H H = 0` holds in the second completion too**: the coefficients are the same. -/
def hamHat (H : hatSub V K) (odd : W.IsOdd H.1) (sq : H.1 * H.1 = 0) : Ham (parityHat V K) where
  H := toHat V K H
  odd := toHat_odd odd
  sq := by rw [← map_mul, show H * H = 0 from Subtype.ext sq, map_zero]

/-- **The generating series of rigid pieces lies in the second completion** if the periods at the negative ends are bounded by those at the positive ends and the area. -/
theorem Pieces.H_mem_hatSub {X : Type*} (S : Pieces V X) (c : ℝ) (h : ∀ x, S.c x ≠ 0 → ((S.N x).map V.T).sum ≤ ((S.P x).map V.T).sum + K * S.A x + c) : S.H ∈ hatSub V K := by
  refine admHat_of_adm S.H.2 (c := c) fun m hm => ?_
  obtain ⟨x, hx⟩ := not_forall.1 fun h' => hm (finsum_eq_zero_of_forall_eq_zero h')
  obtain ⟨h1, h2, -⟩ := S.term_ne hx
  rw [h2]
  change V.act (cnt (S.N x)) ≤ V.act (cnt (S.P x)) + K * S.A x + c
  rw [act_cnt, act_cnt]
  exact h x h1

/-- The generating series of rigid pieces with the boundary identity, as a Hamiltonian of the second completion. -/
def Pieces.ham {X : Type*} (S : Pieces V X) (hS : S.H ∈ hatSub V K) (hb : S.Boundary) : Ham (parityHat V K) := hamHat ⟨S.H, hS⟩ S.isOdd_H (S.H_mul_H hb)

end SFT.Weyl
