import SFT.Invariance.NormalExp

/-!
# The normally ordered exponential as a count

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3. Let `F = ∑_i f_i` be the sum over the connected curves `i`. The curves with the connected components `i`, each `k_i` times, are counted by the term `:∏_i f_i^{k_i}: / ∏_i k_i!` of `:e^F:`.

* `WHat.evenNorm`: the even series with the normally ordered product, a commutative ring; `WHat.nprodM`: normally ordered products over a multiset; `WHat.nprodM_coe`: they are the products in the order of a list.
* `WHat.multFact`: `∏_i k_i!` for the multiplicities `k_i` of a multiset.
* **`WHat.nexp_apply_eq_finsum`**: each coefficient of `:e^F:` is the finite sum over the finite multisets of the indices `i`.
* `WHat.locFin_monomials`, **`WHat.expData_monomials`**: the conditions `ExpData` for a family `f_i = c_i m_i` of monomials with coefficients.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

noncomputable section

namespace SFT.Weyl.WHat

open Function Finset
open scoped NNReal

variable {O : Type*} {V : Vars O} {K : ℝ≥0}

/-! ## 1. Normally ordered products of even series over a multiset -/

theorem par_one : Par 0 (1 : WHat V K) := by
  have e := par_mo (V := V) (K := K) 0
  rwa [show V.mpar 0 = 0 by simp [Vars.mpar]] at e

theorem Par.add {a : ZMod 2} {f g : WHat V K} (hf : Par a f) (hg : Par a g) : Par a (f + g) := fun m hm => by
  by_cases h : f.1 m = 0
  · refine hg m fun h' => hm ?_
    change f.1 m + g.1 m = 0
    rw [h, h', add_zero]
  · exact hf m h

theorem Par.neg {a : ZMod 2} {f : WHat V K} (hf : Par a f) : Par a (-f) := fun m hm => hf m fun h => hm (by rw [WHat.neg_apply, h, neg_zero])

variable (V K) in
/-- **The even series with the normally ordered product**, a commutative ring. -/
def evenNorm : Subring (WNorm V K) where
  carrier := {f | Par 0 ((toNorm V K).symm f)}
  one_mem' := by
    change Par 0 ((toNorm V K).symm 1)
    rw [← toNorm_one, LinearEquiv.symm_apply_apply]; exact par_one
  zero_mem' m hm := absurd rfl hm
  add_mem' hf hg := Par.add hf hg
  neg_mem' hf := Par.neg hf
  mul_mem' {f g} hf hg := add_zero (0 : ZMod 2) ▸ Par.nprod (f := (toNorm V K).symm f) (g := (toNorm V K).symm g) hf hg

instance : CommRing (evenNorm V K) :=
  { (inferInstance : Ring (evenNorm V K)) with
    mul_comm := fun f g => Subtype.ext ((toNorm V K).symm.injective (Par.nprod_comm (g := (toNorm V K).symm f.1) f.2 ((toNorm V K).symm g.1))) }

variable {ι : Type*} (f : ι → WHat V K) (hf : ∀ i, Par 0 (f i))

/-- **The normally ordered product `:∏_{i ∈ s} f_i:`** of even series over a multiset. By `nprodM_cons` it is `f_{i₁} ∘ … ∘ f_{i_k} ∘ 1` for each order of the factors. -/
def nprodM (s : Multiset ι) : WHat V K := (toNorm V K).symm ((s.map fun i => (⟨toNorm V K (f i), hf i⟩ : evenNorm V K)).prod : evenNorm V K).1

theorem nprodM_zero : nprodM f hf 0 = 1 := by
  rw [nprodM, Multiset.map_zero, Multiset.prod_zero]
  exact (LinearEquiv.symm_apply_eq _).2 toNorm_one.symm

theorem nprodM_cons (i : ι) (s : Multiset ι) : nprodM f hf (i ::ₘ s) = nprod (f i) (nprodM f hf s) := by
  rw [nprodM, Multiset.map_cons, Multiset.prod_cons]; rfl

theorem nprodM_coe (l : List ι) : nprodM f hf (l : Multiset ι) = (l.map f).foldr nprod 1 := by
  induction l with
  | nil => exact nprodM_zero f hf
  | cons i l ih => rw [← Multiset.cons_coe, nprodM_cons, ih]; rfl

/-! ## 2. The sum over the multisets -/

open Classical in
/-- `∏_i k_i!` for the multiplicities `k_i` of a multiset. -/
def multFact (s : Multiset ι) : ℕ := ∏ i ∈ s.toFinset, (s.count i).factorial

theorem multFact_ne_zero (s : Multiset ι) : (multFact s : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _)

theorem multFact_zero : multFact (0 : Multiset ι) = 1 := by classical simp [multFact]

open Classical in
theorem multFact_cons (i : ι) (s : Multiset ι) : multFact (i ::ₘ s) = (s.count i + 1) * multFact s := by
  have e : ∀ (t : Multiset ι) (A : Finset ι), t.toFinset ⊆ A → multFact t = ∏ j ∈ A, (t.count j).factorial := fun t A h => by
    unfold multFact
    refine Finset.prod_subset ?_ fun j _ hj => ?_
    · exact fun j hj => h (Multiset.mem_toFinset.2 (Multiset.mem_toFinset.1 hj))
    · rw [Multiset.count_eq_zero_of_notMem fun h' => hj (Multiset.mem_toFinset.2 h'), Nat.factorial_zero]
  have h1 : (i ::ₘ s).toFinset ⊆ insert i s.toFinset := by rw [Multiset.toFinset_cons]
  rw [e _ _ h1, e s (insert i s.toFinset) (Finset.subset_insert _ _), ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self i _), ← Finset.mul_prod_erase _ (fun j => (s.count j).factorial) (Finset.mem_insert_self i _),
    Multiset.count_cons_self, Nat.factorial_succ, ← mul_assoc]
  refine congrArg _ (Finset.prod_congr rfl fun j hj => ?_)
  rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hj)]

variable {M₀ : Set (Mon O)} {F : WHat V K}

/-- A monomial of a normally ordered product over `s` is joined from monomials of the factors. -/
theorem join_nprodM (hM : Elementary V K M₀) (hs : ∀ i m, (f i).1 m ≠ 0 → m ∈ M₀) (s : Multiset ι) : ∀ n, (nprodM f hf s).1 n ≠ 0 → ∃ S : Multiset (Mon O), Multiset.Rel (fun i b => (f i).1 b ≠ 0) s S ∧ IsJoin V K M₀ S n := by
  classical
  induction s using Multiset.induction_on with
  | empty =>
    intro n hn
    rw [nprodM_zero, WHat.one_apply] at hn
    have h0 : n = 0 := by by_contra h; exact hn (if_neg h)
    exact ⟨0, Multiset.Rel.zero, h0 ▸ IsJoin.zero⟩
  | cons i s ih =>
    intro n hn
    rw [nprodM_cons] at hn
    obtain ⟨m, m', h1, h2, -, h3⟩ := exists_of_nprod_ne hn
    obtain ⟨S, hS, j⟩ := ih m' h2
    exact ⟨m ::ₘ S, Multiset.Rel.cons h1 hS, by rw [← Multiset.singleton_add]; exact (hM.isJoin (hs i m h1)).contr hM j h3⟩

/-- **The products over all multisets can be summed.** -/
theorem locFin_nprodM (hM : Elementary V K M₀) (hs : ∀ i m, (f i).1 m ≠ 0 → m ∈ M₀) (hl : LocFin (D := V.dataHat K) f) (a : Multiset ι → ℚ) : LocFin (D := V.dataHat K) fun s => a s • nprodM f hf s := by
  classical
  refine ⟨⟨joinSet V K M₀, hM.admHat, fun s n hn => ?_⟩, fun n => ?_⟩
  · obtain ⟨S, -, hS⟩ := join_nprodM f hf hM hs s n (right_ne_zero_of_mul hn)
    exact ⟨WHat.isReduced _ hn, S, hS⟩
  · obtain ⟨R, B, hB⟩ := hM.bounds (max (V.act n.p) (max n.A n.nu))
    have hA : {i | ∃ b ∈ B, (f i).1 b ≠ 0}.Finite := (B.finite_toSet.biUnion fun b _ => hl.fin b).subset fun i hi => by
      obtain ⟨b, h1, h2⟩ := hi
      exact Set.mem_biUnion (x := b) h1 h2
    refine (Set.finite_Icc (0 : Multiset ι) (R • hA.toFinset.val)).subset fun s hn => ?_
    obtain ⟨S, h1, h2⟩ := join_nprodM f hf hM hs s n (right_ne_zero_of_mul hn)
    obtain ⟨h3, h4⟩ := hB S n h2 (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    refine ⟨Multiset.zero_le _, Multiset.le_iff_count.2 fun i => ?_⟩
    by_cases hi : i ∈ s
    · obtain ⟨b, hb, h5⟩ := Multiset.exists_mem_of_rel_of_mem h1 hi
      have h6 : i ∈ hA.toFinset := hA.mem_toFinset.2 ⟨b, h4 b hb, h5⟩
      rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem hA.toFinset.nodup h6, mul_one]
      exact (Multiset.count_le_card i s).trans ((Multiset.card_eq_card_of_rel h1).le.trans h3)
    · rw [Multiset.count_eq_zero_of_notMem hi]; exact Nat.zero_le _

/-- **The powers of a sum**: `:F^k: / k!` is the sum over the multisets with `k` elements. -/
theorem ex_eq_finsum (hM : Elementary V K M₀) (hs : ∀ i m, (f i).1 m ≠ 0 → m ∈ M₀) (hl : LocFin (D := V.dataHat K) f) (hF : F = csum (D := V.dataHat K) f hl) (k : ℕ) (n : Mon O) :
    (ex F k).1 n = ∑ᶠ s : Multiset ι, if s.card = k then ((multFact s : ℚ)⁻¹ • nprodM f hf s).1 n else 0 := by
  classical
  induction k generalizing n with
  | zero =>
    rw [finsum_eq_single _ 0 fun s hs => if_neg fun h => hs (Multiset.card_eq_zero.1 h), if_pos Multiset.card_zero, ex_zero, multFact_zero, nprodM_zero, Nat.cast_one, inv_one, one_smul]
  | succ k ih =>
    -- the sum over the multisets with `k` elements as an element
    let t : Multiset ι → WHat V K := fun s => (if s.card = k then (multFact s : ℚ)⁻¹ else 0) • nprodM f hf s
    have ht : LocFin (D := V.dataHat K) t := locFin_nprodM f hf hM hs hl _
    have e1 : ex F k = csum (D := V.dataHat K) t ht := WHat.ext fun n => by
      rw [ih n, csum_apply]
      refine finsum_congr fun s => ?_
      change _ = ((if s.card = k then (multFact s : ℚ)⁻¹ else 0) • nprodM f hf s).1 n
      split_ifs
      · rfl
      · rw [zero_smul]; rfl
    have e2 : ex F (k + 1) = ((k + 1 : ℕ) : ℚ)⁻¹ • nprod F (ex F k) := by
      rw [ex, ex, npow_succ, nprod_smul, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv]
    have h1 := LocFin.toNorm hl
    have h2 := LocFin.toNorm ht
    have e3 : (nprod F (ex F k)).1 n = ∑ᶠ p : ι × Multiset ι, (nprod (f p.1) (t p.2)).1 n := by
      rw [e1, hF]; exact csum_mul_csum_apply h1 h2 n
    have hfin : (support fun p : ι × Multiset ι => (nprod (f p.1) (t p.2)).1 n).Finite := mul_pairs_finite h1 h2 n
    -- the terms with the same multiset `i ::ₘ s`
    have e4 : ∀ p : ι × Multiset ι, (nprod (f p.1) (t p.2)).1 n = if (p.1 ::ₘ p.2).card = k + 1 then ((p.1 ::ₘ p.2).count p.1 : ℚ) * ((multFact (p.1 ::ₘ p.2) : ℚ)⁻¹ * (nprodM f hf (p.1 ::ₘ p.2)).1 n) else 0 := fun p => by
      change (nprod (f p.1) ((if p.2.card = k then (multFact p.2 : ℚ)⁻¹ else 0) • nprodM f hf p.2)).1 n = _
      rw [nprod_smul, ← nprodM_cons, Multiset.card_cons]
      change (if p.2.card = k then (multFact p.2 : ℚ)⁻¹ else 0) * (nprodM f hf (p.1 ::ₘ p.2)).1 n = _
      by_cases h : p.2.card = k
      · rw [if_pos h, if_pos (by rw [h]), multFact_cons, Multiset.count_cons_self]
        have := multFact_ne_zero p.2
        have h3 : ((p.2.count p.1 : ℚ) + 1) ≠ 0 := by positivity
        push_cast; field_simp
      · rw [if_neg h, if_neg (by omega), zero_mul]
    have hu := (locFin_nprodM f hf hM hs hl fun s => if s.card = k + 1 then (multFact s : ℚ)⁻¹ else 0).fin n
    have e5 : ∀ s : Multiset ι, (if s.card = k + 1 then ((multFact s : ℚ)⁻¹ • nprodM f hf s).1 n else 0) = ((if s.card = k + 1 then (multFact s : ℚ)⁻¹ else 0) • nprodM f hf s).1 n := fun s => by
      split_ifs
      · rfl
      · rw [zero_smul]; rfl
    rw [e2]
    change ((k + 1 : ℕ) : ℚ)⁻¹ * (nprod F (ex F k)).1 n = _
    rw [e3, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset ∪ hu.toFinset.biUnion fun s => s.toFinset.image fun i => (i, s.erase i)) (by simp),
      finsum_eq_sum_of_support_subset _ (s := hu.toFinset ∪ hfin.toFinset.image fun p => p.1 ::ₘ p.2) (fun s hs' => mem_coe.2 (mem_union_left _ (hu.mem_toFinset.2 (by rwa [mem_support, e5] at hs')))), Finset.mul_sum]
    set P := hfin.toFinset ∪ hu.toFinset.biUnion fun s => s.toFinset.image fun i => (i, s.erase i) with hP
    set Q := hu.toFinset ∪ hfin.toFinset.image fun p => p.1 ::ₘ p.2 with hQ
    have hmap : ∀ p ∈ P, p.1 ::ₘ p.2 ∈ Q := fun p hp => by
      rcases mem_union.1 hp with hp | hp
      · exact mem_union_right _ (mem_image_of_mem _ hp)
      · obtain ⟨s, hs1, hs2⟩ := mem_biUnion.1 hp
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hs2
        rw [Multiset.cons_erase (Multiset.mem_toFinset.1 hi)]
        exact mem_union_left _ hs1
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun s hsQ => ?_
    by_cases hc : s.card = k + 1
    · rw [if_pos hc]
      by_cases h0 : (nprodM f hf s).1 n = 0
      · rw [Finset.sum_eq_zero fun p hp => ?_]
        · change 0 = (multFact s : ℚ)⁻¹ * (nprodM f hf s).1 n
          rw [h0, mul_zero]
        · rw [e4, (mem_filter.1 hp).2, h0, mul_zero, mul_zero, ite_self, mul_zero]
      have hsu : s ∈ hu.toFinset := hu.mem_toFinset.2 (by
        change (if s.card = k + 1 then (multFact s : ℚ)⁻¹ else 0) * (nprodM f hf s).1 n ≠ 0
        rw [if_pos hc]; exact mul_ne_zero (inv_ne_zero (multFact_ne_zero s)) h0)
      have e6 : (P.filter fun p => p.1 ::ₘ p.2 = s) = s.toFinset.image fun i => (i, s.erase i) := by
        ext p
        rw [mem_filter, mem_image]
        constructor
        · rintro ⟨-, rfl⟩
          exact ⟨p.1, Multiset.mem_toFinset.2 (Multiset.mem_cons_self _ _), Prod.ext rfl (Multiset.erase_cons_head _ _)⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨mem_union_right _ (mem_biUnion.2 ⟨s, hsu, mem_image_of_mem _ hi⟩), Multiset.cons_erase (Multiset.mem_toFinset.1 hi)⟩
      rw [e6, Finset.sum_image fun i _ j _ h => congrArg Prod.fst h]
      have e7 : ∀ i ∈ s.toFinset, ((k + 1 : ℕ) : ℚ)⁻¹ * (nprod (f i) (t (s.erase i))).1 n = (s.count i : ℚ) * (((k + 1 : ℕ) : ℚ)⁻¹ * ((multFact s : ℚ)⁻¹ * (nprodM f hf s).1 n)) := fun i hi => by
        rw [e4 (i, s.erase i)]
        simp only [Multiset.cons_erase (Multiset.mem_toFinset.1 hi)]
        rw [if_pos hc]; ring
      rw [Finset.sum_congr rfl e7, ← Finset.sum_mul, ← Nat.cast_sum, Multiset.toFinset_sum_count_eq, hc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      rfl
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [e4, (mem_filter.1 hp).2, if_neg hc, mul_zero]

/-- **The exponential as a sum over the finite multisets**, that is over the families `k` of multiplicities `k_i`: if `F = ∑_i f_i` with even `f_i`, then `:e^F: = ∑_k :∏_i f_i^{k_i}: / ∏_i k_i!`. For `f_i = c_i m_i` these are the counts of the curves with the connected components `i`, each `k_i` times. -/
theorem nexp_apply_eq_finsum (h : ExpData M₀ F) (hs : ∀ i m, (f i).1 m ≠ 0 → m ∈ M₀) (hl : LocFin (D := V.dataHat K) f) (hF : F = csum (D := V.dataHat K) f hl) (n : Mon O) :
    (nexp h).1 n = ∑ᶠ s : Multiset ι, (multFact s : ℚ)⁻¹ * (nprodM f hf s).1 n := by
  classical
  have hu := (locFin_nprodM f hf h.elem hs hl fun s => (multFact s : ℚ)⁻¹).fin n
  have e : ∀ s : Multiset ι, (multFact s : ℚ)⁻¹ * (nprodM f hf s).1 n = ∑ᶠ k : ℕ, if s.card = k then ((multFact s : ℚ)⁻¹ • nprodM f hf s).1 n else 0 := fun s => by
    rw [finsum_eq_single _ s.card fun k hk => if_neg (Ne.symm hk), if_pos rfl]; rfl
  rw [nexp_apply, finsum_congr fun k => ex_eq_finsum f hf h.elem hs hl hF k n]
  refine Eq.trans ?_ (finsum_eq_sum_of_support_subset (fun s : Multiset ι => (multFact s : ℚ)⁻¹ * (nprodM f hf s).1 n) (s := hu.toFinset) fun s hs' => mem_coe.2 (hu.mem_toFinset.2 hs')).symm
  have e1 : ∀ k : ℕ, (∑ᶠ s : Multiset ι, if s.card = k then ((multFact s : ℚ)⁻¹ • nprodM f hf s).1 n else 0) = ∑ s ∈ hu.toFinset, if s.card = k then ((multFact s : ℚ)⁻¹ • nprodM f hf s).1 n else 0 := fun k =>
    finsum_eq_sum_of_support_subset _ fun s hs' => mem_coe.2 (hu.mem_toFinset.2 (ite_ne_right_iff.1 hs').2)
  rw [finsum_congr e1, finsum_sum_comm _ _ fun s _ => ?_]
  · exact Finset.sum_congr rfl fun s _ => (e s).symm
  · exact (Set.finite_singleton s.card).subset fun k hk => (ite_ne_right_iff.1 hk).1.symm

/-- **A family `c_i m_i` of monomials with coefficients can be summed**, if the `m_i` lie in `M₀` and each monomial occurs for finitely many `i` with `c_i ≠ 0` only. -/
theorem locFin_monomials (hM : Elementary V K M₀) (c : ι → ℚ) (m : ι → Mon O) (hm : ∀ i, c i ≠ 0 → m i ∈ M₀) (hc : ∀ b, {i | c i ≠ 0 ∧ m i = b}.Finite) : LocFin (D := V.dataHat K) fun i => c i • mo V K (m i) := by
  have h : ∀ i n, (c i • mo V K (m i)).1 n ≠ 0 → c i ≠ 0 ∧ m i = n := fun i n hn => ⟨left_ne_zero_of_mul hn, (mo_ne (right_ne_zero_of_mul (a := c i) hn)).symm⟩
  refine ⟨⟨joinSet V K M₀, hM.admHat, fun i n hn => ?_⟩, fun n => (hc n).subset fun i hi => h i n hi⟩
  obtain ⟨h1, h2⟩ := h i n hn
  exact ⟨WHat.isReduced _ hn, {n}, hM.isJoin (h2 ▸ hm i h1)⟩

/-- **The conditions `ExpData` for a count of connected curves**: a family `i` with the coefficients `c_i` and the monomials `m_i`, which are even, have the powers `ħ^h`, `h ≥ -1`, and lie in `M₀`. -/
theorem expData_monomials (hM : Elementary V K M₀) (c : ι → ℚ) (m : ι → Mon O) (hm : ∀ i, c i ≠ 0 → m i ∈ M₀) (hc : ∀ b, {i | c i ≠ 0 ∧ m i = b}.Finite) (h0 : ∀ i, c i ≠ 0 → V.mpar (m i) = 0) (hh : ∀ i, c i ≠ 0 → -1 ≤ (m i).h) :
    ExpData M₀ (csum (D := V.dataHat K) _ (locFin_monomials hM c m hm hc)) := by
  have h : ∀ n, (csum (D := V.dataHat K) _ (locFin_monomials hM c m hm hc)).1 n ≠ 0 → ∃ i, c i ≠ 0 ∧ m i = n := fun n hn => by
    obtain ⟨i, hi⟩ := not_forall.1 fun h' => hn (finsum_eq_zero_of_forall_eq_zero h')
    exact ⟨i, left_ne_zero_of_mul hi, (mo_ne (right_ne_zero_of_mul (a := c i) hi)).symm⟩
  refine ⟨hM, fun n hn => ?_, WHat.ext fun n => ?_, fun n hn => ?_⟩
  · obtain ⟨i, h1, rfl⟩ := h n hn
    exact hm i h1
  · rw [WHat.grade_apply]
    by_cases hn : (csum (D := V.dataHat K) _ (locFin_monomials hM c m hm hc)).1 n = 0
    · rw [hn, mul_zero]
    · obtain ⟨i, h1, rfl⟩ := h n hn
      rw [h0 i h1, χ_zero, one_mul]
  · obtain ⟨i, h1, rfl⟩ := h n hn
    exact hh i h1

end SFT.Weyl.WHat
