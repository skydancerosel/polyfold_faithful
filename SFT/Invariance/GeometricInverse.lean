import SFT.Invariance.CompletedHat
import Mathlib.Data.Multiset.Interval

/-!
# The generating series of the curves in a cobordism is invertible

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3–2.6. The curves in a cobordism, connected or not, without the trivial part have a generating series `N`; here `U = 1 + N` is proved to be invertible in the second completion `WHat V K` of `SFT/Invariance/CompletedHat.lean`. (`ħ` is invertible in that algebra.) No geometry is used: the monomials of the connected curves are an abstract set `M₀`.

* `Elementary V K M₀`: the conditions on `M₀`. The areas are `≥ 0`; `T(N) ≤ T(P) + K A`; a monomial of area `0` has `ν ≥ 1`; and only finitely many monomials have bounded `T(P)`, `A` and `ν`.
* `IsJoin V K M₀ S n`: `n` has the invariants of a monomial which arises from the monomials in the multiset `S`, all in `M₀`, by products and contractions; `IsJoin.contr`.
* **`Elementary.bounds`**: for bounded `T(P)`, `A`, `ν` the number of the factors is bounded, and the factors lie in a finite set. There may be many factors with `ν ≤ 0`, but each has a positive area.
* **`Elementary.admHat`**: the joined monomials are an admissible set of the second completion.
* **`geomUnit`**, `geomUnit_inv`: for a series `N` whose monomials are joined from at least one factor, `∑ (-N)^k` exists and is inverse to `1 + N`.
* **`intertwines_geomUnit`**: if `N` is even and `H⁻ (1 + N) = (1 + N) H⁺`, then `f ↦ U⁻¹ f U` is an isomorphism of the algebras with their differentials, and gives an isomorphism of the homology rings, `geomIso`; **`geomIso_eq`**: homotopic series give the same one.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function
open scoped NNReal

/-! ## 1. The geometric series in a completed algebra -/

section Series

variable {I : Type*} {D : ProductData I}

theorem finsum_nat_succ {g : ℕ → ℚ} (h : (support g).Finite) : ∑ᶠ k, g k = g 0 + ∑ᶠ k, g (k + 1) := by
  obtain ⟨M, hM⟩ := h.bddAbove
  have h1 : support g ⊆ ↑(Finset.range (M + 2)) := fun k hk => by
    have := hM hk
    simp only [Finset.coe_range, Set.mem_Iio]; omega
  have h2 : (support fun k => g (k + 1)) ⊆ ↑(Finset.range (M + 1)) := fun k hk => by
    have := hM (show k + 1 ∈ support g from hk)
    simp only [Finset.coe_range, Set.mem_Iio]; omega
  rw [finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h2, Finset.sum_range_succ', add_comm]

theorem locFin_const (x : D.completion) : LocFin fun _ : Unit => x := ⟨⟨support x.1, x.2, fun _ => subset_rfl⟩, fun _ => Set.toFinite _⟩

theorem csum_const (x : D.completion) : csum (fun _ : Unit => x) (locFin_const x) = x :=
  Subtype.ext (funext fun _ => finsum_unique _)

theorem csum_pow_succ {x : D.completion} (h : LocFin fun k : ℕ => x ^ k) (n : I) :
    (csum _ h).1 n = (1 : D.completion).1 n + ∑ᶠ k : ℕ, (x ^ (k + 1)).1 n := by
  rw [csum_apply, finsum_nat_succ (h.fin n), pow_zero]

theorem mul_csum_pow {x : D.completion} (h : LocFin fun k : ℕ => x ^ k) (n : I) : (x * csum _ h).1 n = ∑ᶠ k : ℕ, (x ^ (k + 1)).1 n := by
  have h1 := csum_mul_csum_apply (locFin_const x) h n
  rw [csum_const] at h1
  rw [h1, ← finsum_comp_equiv (Equiv.punitProd ℕ).symm]
  exact finsum_congr fun k => congrArg (fun y : D.completion => y.1 n) (pow_succ' x k).symm

theorem csum_pow_mul {x : D.completion} (h : LocFin fun k : ℕ => x ^ k) (n : I) : (csum _ h * x).1 n = ∑ᶠ k : ℕ, (x ^ (k + 1)).1 n := by
  have h1 := csum_mul_csum_apply h (locFin_const x) n
  rw [csum_const] at h1
  rw [h1, ← finsum_comp_equiv (Equiv.prodPUnit ℕ).symm]
  exact finsum_congr fun k => congrArg (fun y : D.completion => y.1 n) (pow_succ x k).symm

/-- `∑ x^k = 1 + x ∑ x^k`. -/
theorem csum_pow_eq {x : D.completion} (h : LocFin fun k : ℕ => x ^ k) : csum _ h = 1 + x * csum _ h :=
  Subtype.ext (funext fun n => (csum_pow_succ h n).trans (congrArg _ (mul_csum_pow h n).symm))

theorem csum_pow_eq' {x : D.completion} (h : LocFin fun k : ℕ => x ^ k) : csum _ h = 1 + csum _ h * x :=
  Subtype.ext (funext fun n => (csum_pow_succ h n).trans (congrArg _ (csum_pow_mul h n).symm))

/-- **`1 - x` is invertible if the powers of `x` can be summed.** -/
def unitOfPow (x : D.completion) (h : LocFin fun k : ℕ => x ^ k) : (D.completion)ˣ where
  val := 1 - x
  inv := csum _ h
  val_inv := by rw [sub_mul, one_mul]; exact sub_eq_of_eq_add (csum_pow_eq h)
  inv_val := by rw [mul_sub, mul_one]; exact sub_eq_of_eq_add (csum_pow_eq' h)

end Series

/-! ## 2. Joined monomials -/

variable {O : Type*} (V : Vars O) (K : ℝ≥0)

/-- **The conditions on the monomials of the connected curves.** -/
structure Elementary (M₀ : Set (Mon O)) : Prop where
  /-- the areas are not negative -/
  area_nonneg : ∀ b ∈ M₀, 0 ≤ b.A
  /-- the bound of the periods at the negative ends -/
  period : ∀ b ∈ M₀, V.act b.q ≤ V.act b.p + K * b.A
  /-- a curve of area `0` has `ν ≥ 1` -/
  nu_pos : ∀ b ∈ M₀, b.A = 0 → 1 ≤ b.nu
  /-- compactness -/
  finite : ∀ C : ℝ, {b | b ∈ M₀ ∧ V.act b.p ≤ C ∧ b.A ≤ C ∧ (b.nu : ℝ) ≤ C}.Finite

/-- **`n` has the invariants of a monomial which arises from the monomials in `S`, all in `M₀`, by products and contractions**: `A` and `ν` are additive, no new letters arise, and `T(P) + K A` is at least that of each factor. -/
structure IsJoin (M₀ : Set (Mon O)) (S : Multiset (Mon O)) (n : Mon O) : Prop where
  mem : ∀ b ∈ S, b ∈ M₀
  weight : ∀ b ∈ S, V.act b.p + K * b.A ≤ V.act n.p + K * n.A
  area : n.A = (S.map Mon.A).sum
  nu : n.nu = (S.map Mon.nu).sum
  q_le : n.q ≤ (S.map Mon.q).sum
  p_le : n.p ≤ (S.map Mon.p).sum
  period : V.act n.q ≤ V.act n.p + K * n.A

variable {V K} {M₀ : Set (Mon O)}

theorem IsJoin.zero : IsJoin V K M₀ 0 0 where
  mem := by simp
  weight := by simp
  area := by simp
  nu := by simp [Mon.nu]
  q_le := by simp
  p_le := by simp
  period := by simp

/-- A monomial of `M₀` itself. -/
theorem Elementary.isJoin (hM : Elementary V K M₀) {b : Mon O} (hb : b ∈ M₀) : IsJoin V K M₀ {b} b where
  mem c hc := Multiset.mem_singleton.1 hc ▸ hb
  weight c hc := by rw [Multiset.mem_singleton.1 hc]
  area := by simp
  nu := by simp
  q_le := by simp
  p_le := by simp
  period := hM.period b hb

theorem IsJoin.area_nonneg (hM : Elementary V K M₀) {S : Multiset (Mon O)} {n : Mon O} (h : IsJoin V K M₀ S n) : 0 ≤ n.A := by
  rw [h.area]
  refine Multiset.sum_nonneg fun a ha => ?_
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
  exact hM.area_nonneg b (h.mem b hb)

/-- **Joined monomials are closed under products and contractions.** -/
theorem IsJoin.contr (hM : Elementary V K M₀) {S S' : Multiset (Mon O)} {m m' n : Mon O} (h : IsJoin V K M₀ S m) (h' : IsJoin V K M₀ S' m') (hc : Contr m m' n) :
    IsJoin V K M₀ (S + S') n := by
  obtain ⟨z, z0, z1, z2, z3, z4⟩ := hc.act (V := V)
  have hA := hc.A
  have hν := hc.nu
  have hK : (K : ℝ) * n.A = K * m.A + K * m'.A := by rw [hA, mul_add]
  have a1 : 0 ≤ (K : ℝ) * m.A := mul_nonneg K.2 (h.area_nonneg hM)
  have a2 : 0 ≤ (K : ℝ) * m'.A := mul_nonneg K.2 (h'.area_nonneg hM)
  have b1 := h.period
  have b2 := h'.period
  obtain ⟨Z, e1, e2, -⟩ := hc
  refine ⟨fun b hb => ?_, fun b hb => ?_, ?_, ?_, ?_, ?_, by linarith⟩
  · exact (Multiset.mem_add.1 hb).elim (h.mem b) (h'.mem b)
  · rcases Multiset.mem_add.1 hb with hb | hb
    · linarith [h.weight b hb]
    · linarith [h'.weight b hb]
  · rw [Multiset.map_add, Multiset.sum_add, ← h.area, ← h'.area, hA]
  · rw [Multiset.map_add, Multiset.sum_add, ← h.nu, ← h'.nu, hν]
  · rw [Multiset.map_add, Multiset.sum_add]
    exact (le_self_add.trans e1.le).trans (add_le_add h.q_le h'.q_le)
  · rw [Multiset.map_add, Multiset.sum_add]
    exact (le_self_add.trans e2.le).trans (add_le_add h.p_le h'.p_le)

/-! ## 3. Finiteness -/

theorem sum_nu_area (B : ℝ) (S : Multiset (Mon O)) : (S.map fun b => (b.nu : ℝ) + B * b.A).sum = ((S.map Mon.nu).sum : ℤ) + B * (S.map Mon.A).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; push_cast; ring

/-- **In a bounded range `ν + B A ≥ 1` for a constant `B`**: only finitely many monomials have `ν ≤ 0`, and their areas are positive. -/
theorem Elementary.exists_slope (hM : Elementary V K M₀) (E : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ b ∈ M₀, V.act b.p ≤ E → b.A ≤ E → 1 ≤ (b.nu : ℝ) + B * b.A := by
  classical
  have hf := hM.finite (max E 0)
  have hpos : ∀ b ∈ hf.toFinset, 0 ≤ (1 + |(b.nu : ℝ)|) / b.A := fun b hb =>
    div_nonneg (by positivity) (hM.area_nonneg b (hf.mem_toFinset.1 hb).1)
  refine ⟨∑ b ∈ hf.toFinset, (1 + |(b.nu : ℝ)|) / b.A, Finset.sum_nonneg hpos, fun b hb h1 h2 => ?_⟩
  have hA := hM.area_nonneg b hb
  rcases le_or_gt b.nu 0 with h | h
  · have h' : (b.nu : ℝ) ≤ 0 := by exact_mod_cast h
    have hA' : 0 < b.A := lt_of_le_of_ne hA fun h0 => by have := hM.nu_pos b hb h0.symm; omega
    have hm : b ∈ hf.toFinset := hf.mem_toFinset.2 ⟨hb, h1.trans (le_max_left _ _), h2.trans (le_max_left _ _), h'.trans (le_max_right _ _)⟩
    have h3 := mul_le_mul_of_nonneg_right (Finset.single_le_sum hpos hm) hA
    rw [div_mul_cancel₀ _ hA'.ne'] at h3
    linarith [neg_abs_le (b.nu : ℝ)]
  · have h' : (1 : ℝ) ≤ b.nu := by exact_mod_cast h
    have := mul_nonneg (Finset.sum_nonneg hpos) hA
    linarith

/-- **The number of the factors is bounded, and the factors lie in a finite set**, for the joined monomials with bounded `T(P)`, `A` and `ν`. -/
theorem Elementary.bounds (hM : Elementary V K M₀) (C : ℝ) : ∃ (R : ℕ) (F : Finset (Mon O)), ∀ (S : Multiset (Mon O)) (n : Mon O), IsJoin V K M₀ S n →
    V.act n.p ≤ C → n.A ≤ C → (n.nu : ℝ) ≤ C → S.card ≤ R ∧ ∀ b ∈ S, b ∈ F := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = max C 0 := ⟨_, rfl⟩
  have d0 : 0 ≤ D := hD ▸ le_max_right _ _
  have d1 : C ≤ D := hD ▸ le_max_left _ _
  have k0 : 0 ≤ (K : ℝ) * D := mul_nonneg K.2 d0
  obtain ⟨B, hB0, hB⟩ := hM.exists_slope (D + K * D)
  have b0 : 0 ≤ B * D := mul_nonneg hB0 d0
  refine ⟨⌊D + B * D⌋₊, (hM.finite (D + K * D + B * D)).toFinset, fun S n h h1 h2 h3 => ?_⟩
  have hw : V.act n.p + K * n.A ≤ D + K * D := add_le_add (h1.trans d1) (mul_le_mul_of_nonneg_left (h2.trans d1) K.2)
  have hpA : ∀ b ∈ S, V.act b.p ≤ D + K * D ∧ b.A ≤ D := fun b hb => by
    have g1 := h.weight b hb
    have g2 : 0 ≤ (K : ℝ) * b.A := mul_nonneg K.2 (hM.area_nonneg b (h.mem b hb))
    have g3 : b.A ≤ n.A := by
      rw [h.area]
      refine Multiset.single_le_sum (fun a ha => ?_) _ (Multiset.mem_map_of_mem _ hb)
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 ha
      exact hM.area_nonneg c (h.mem c hc)
    exact ⟨by linarith, by linarith⟩
  have hge : ∀ a ∈ S.map fun b => (b.nu : ℝ) + B * b.A, 1 ≤ a := fun a ha => by
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    exact hB b (h.mem b hb) (hpA b hb).1 (by linarith [(hpA b hb).2])
  have hsum : (S.map fun b => (b.nu : ℝ) + B * b.A).sum ≤ D + B * D := by
    rw [sum_nu_area, ← h.nu, ← h.area]
    exact add_le_add (h3.trans d1) (mul_le_mul_of_nonneg_left (h2.trans d1) hB0)
  constructor
  · have g := Multiset.card_nsmul_le_sum hge
    rw [Multiset.card_map, nsmul_eq_mul, mul_one] at g
    exact Nat.le_floor (g.trans hsum)
  · intro b hb
    have g1 : (b.nu : ℝ) + B * b.A ≤ D + B * D :=
      (Multiset.single_le_sum (fun a ha => zero_le_one.trans (hge a ha)) _ (Multiset.mem_map_of_mem _ hb)).trans hsum
    have g2 : 0 ≤ B * b.A := mul_nonneg hB0 (hM.area_nonneg b (h.mem b hb))
    exact (hM.finite _).mem_toFinset.2 ⟨h.mem b hb, by linarith [(hpA b hb).1], by linarith [(hpA b hb).2], by linarith⟩

/-- Only finitely many monomials are joined from a given multiset. -/
theorem IsJoin.finite (S : Multiset (Mon O)) : {n | IsJoin V K M₀ S n}.Finite := by
  classical
  refine (((Set.finite_Icc 0 (S.map Mon.q).sum).prod (Set.finite_Icc 0 (S.map Mon.p).sum)).image
    fun x => (⟨x.1, x.2, ((S.map Mon.nu).sum - x.1.degree - x.2.degree) / 2, (S.map Mon.A).sum⟩ : Mon O)).subset fun n h => ?_
  refine ⟨(n.q, n.p), ⟨⟨zero_le, h.q_le⟩, ⟨zero_le, h.p_le⟩⟩, ?_⟩
  have e : 2 * n.h + (n.q.degree : ℤ) + (n.p.degree : ℤ) = (S.map Mon.nu).sum := h.nu
  ext1
  · rfl
  · rfl
  · change ((S.map Mon.nu).sum - (n.q.degree : ℤ) - (n.p.degree : ℤ)) / 2 = n.h
    rw [← e]; omega
  · exact h.area.symm

variable (V K M₀) in
/-- The reduced joined monomials. -/
def joinSet : Set (Mon O) := {n | n.IsReduced V ∧ ∃ S, IsJoin V K M₀ S n}

/-- **The joined monomials are an admissible set of the second completion.** -/
theorem Elementary.admHat (hM : Elementary V K M₀) : V.AdmHat K (joinSet V K M₀) := by
  classical
  refine ⟨fun n h => h.1, ⟨0, ?_⟩, fun C => ?_⟩
  · rintro n ⟨-, S, h⟩
    exact ⟨by linarith [h.area_nonneg hM], by linarith [h.period]⟩
  · obtain ⟨R, F, hF⟩ := hM.bounds C
    refine ((Set.finite_Icc (0 : Multiset (Mon O)) (R • F.val)).biUnion fun S _ => IsJoin.finite (V := V) (K := K) (M₀ := M₀) S).subset ?_
    rintro n ⟨⟨-, S, h⟩, h1, h2, h3⟩
    obtain ⟨g1, g2⟩ := hF S n h h1 h2 h3
    refine Set.mem_biUnion (x := S) ⟨Multiset.zero_le _, Multiset.le_iff_count.2 fun b => ?_⟩ h
    by_cases hb : b ∈ S
    · rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem F.nodup (g2 b hb), mul_one]
      exact (Multiset.count_le_card b S).trans g1
    · rw [Multiset.count_eq_zero_of_notMem hb]; exact Nat.zero_le _

/-! ## 4. The inverse -/

variable (M₀) in
/-- **The monomials of `N` are joined from at least one factor.** -/
def HasFactors (N : WHat V K) : Prop := ∀ n, N.1 n ≠ 0 → ∃ S, S ≠ 0 ∧ IsJoin V K M₀ S n

theorem HasFactors.pow (hM : Elementary V K M₀) {N : WHat V K} (hN : HasFactors M₀ N) (k : ℕ) :
    ∀ n, ((-N) ^ k).1 n ≠ 0 → ∃ S : Multiset (Mon O), k ≤ S.card ∧ IsJoin V K M₀ S n := by
  classical
  induction k with
  | zero =>
    intro n hn
    rw [pow_zero, WHat.one_apply] at hn
    have h0 : n = 0 := by by_contra h; exact hn (if_neg h)
    exact ⟨0, Nat.zero_le _, h0 ▸ IsJoin.zero⟩
  | succ k ih =>
    intro n hn
    rw [pow_succ] at hn
    obtain ⟨m, m', h1, h2, h3⟩ := WHat.exists_of_mul_ne hn
    obtain ⟨S, hS, j⟩ := ih m h1
    obtain ⟨S', hS', j'⟩ := hN m' fun h => h2 (by rw [WHat.neg_apply, h, neg_zero])
    refine ⟨S + S', ?_, j.contr hM j' h3⟩
    rw [Multiset.card_add]
    exact Nat.add_le_add hS (Multiset.card_pos.2 hS')

/-- **The powers of `-N` can be summed.** -/
theorem HasFactors.locFin (hM : Elementary V K M₀) {N : WHat V K} (hN : HasFactors M₀ N) : LocFin fun k : ℕ => (-N) ^ k := by
  refine ⟨⟨joinSet V K M₀, hM.admHat, fun k n hn => ?_⟩, fun n => ?_⟩
  · obtain ⟨S, -, h⟩ := hN.pow hM k n hn
    exact ⟨WHat.isReduced _ hn, S, h⟩
  · obtain ⟨R, F, hF⟩ := hM.bounds (max (V.act n.p) (max n.A n.nu))
    refine (Set.finite_Iic R).subset fun k hk => ?_
    obtain ⟨S, h1, h2⟩ := hN.pow hM k n hk
    exact h1.trans (hF S n h2 (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))).1

/-- **`U = 1 + N` is invertible in the second completion.** -/
def geomUnit (hM : Elementary V K M₀) {N : WHat V K} (hN : HasFactors M₀ N) : (WHat V K)ˣ := unitOfPow (-N) (hN.locFin hM)

theorem geomUnit_val (hM : Elementary V K M₀) {N : WHat V K} (hN : HasFactors M₀ N) : (geomUnit hM hN : WHat V K) = 1 + N := sub_neg_eq_add 1 N

/-- The inverse is `∑ (-N)^k`. -/
theorem geomUnit_inv (hM : Elementary V K M₀) {N : WHat V K} (hN : HasFactors M₀ N) : ((geomUnit hM hN)⁻¹ : (WHat V K)ˣ).1 = csum _ (hN.locFin hM) := rfl

/-! ## 5. The isomorphism -/

variable {h₀ h₁ : Ham (parityHat V K)}

/-- **A single count gives an isomorphism**: if `N` is even and `H⁻ (1 + N) = (1 + N) H⁺`, then `U = 1 + N` is an even unit which intertwines `H⁻` and `H⁺`. See `Intertwines.conj_H`, `Intertwines.conj_D` for `f ↦ U⁻¹ f U`. -/
theorem intertwines_geomUnit (hM : Elementary V K M₀) {N : WHat V K} (hN : HasFactors M₀ N) (even : WHat.grade N = N) (e : h₀.H * (1 + N) = (1 + N) * h₁.H) :
    Intertwines h₀ h₁ (geomUnit hM hN) where
  even := by rw [geomUnit_val, map_add, map_one, parityHat_σ, even]
  eq := by rw [geomUnit_val]; exact e

/-- **The isomorphism of the homology rings** given by `U = 1 + N`. -/
def geomIso (hM : Elementary V K M₀) {N : WHat V K} (hN : HasFactors M₀ N) (even : WHat.grade N = N) (e : h₀.H * (1 + N) = (1 + N) * h₁.H) : h₀.homology ≃+* h₁.homology :=
  (intertwines_geomUnit hM hN even e).homologyEquiv

/-- **Homotopic counts give the same isomorphism**: `N₁ - N₀ = H⁻ L + L H⁺` with `L` odd. The two sets of monomials may be different. -/
theorem geomIso_eq {M₁ : Set (Mon O)} (hM₀ : Elementary V K M₀) (hM₁ : Elementary V K M₁) {N₀ N₁ L : WHat V K} (hN₀ : HasFactors M₀ N₀) (hN₁ : HasFactors M₁ N₁)
    (even₀ : WHat.grade N₀ = N₀) (even₁ : WHat.grade N₁ = N₁) (e₀ : h₀.H * (1 + N₀) = (1 + N₀) * h₁.H) (e₁ : h₀.H * (1 + N₁) = (1 + N₁) * h₁.H)
    (odd : WHat.grade L = -L) (e : N₁ = N₀ + h₀.H * L + L * h₁.H) : geomIso hM₁ hN₁ even₁ e₁ = geomIso hM₀ hN₀ even₀ e₀ :=
  Intertwines.homologyEquiv_eq (intertwines_geomUnit hM₀ hN₀ even₀ e₀) (intertwines_geomUnit hM₁ hN₁ even₁ e₁) (K := L) odd (by
    rw [geomUnit_val, geomUnit_val, e]; abel)

end SFT.Weyl
