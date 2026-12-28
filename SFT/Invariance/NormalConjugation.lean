import SFT.Invariance.NormalExp

/-!
# The conjugation by `:e^F:` preserves the algebra without `ħ⁻¹`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3–2.6. Let `U = :e^F:` be the generating series of the curves in a cobordism. It contains negative powers of `ħ`, but `f ↦ U⁻¹ f U` maps `W₊`, the series with the powers `ħ^g`, `g ≥ 0`, onto itself. For a general invertible element this does not hold: for `U = 1 + a ħ⁻² p_1 p_2` the element `U⁻¹ q_1 U` contains `ħ⁻¹ p_2`.

* `WHat.Chain`: the invariants of a monomial which arises from `m` and monomials in `M₀`; **`WHat.Chain.bound`**: the number of the factors is bounded.
* **`WHat.TL_mem_iff`**, **`WHat.TR_mem_iff`**: `T_L` and `T_R` map `W₊` onto itself. If `T_R(y)` lies in `W₊` and `y` has negative powers of `ħ` only, then each monomial of `y` arises from another one and at least one factor in `M₀`, without end, so `y = 0`.
* **`WHat.conj_nexpUnit`**: `U⁻¹ f U = T_R⁻¹(T_L(f))`. **`WHat.conj_nexpUnit_mem_iff`**: `U⁻¹ f U ∈ W₊` if and only if `f ∈ W₊`.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

noncomputable section

namespace SFT.Weyl.WHat

open Function Filter Finset
open scoped NNReal

variable {O : Type*} {V : Vars O} {K : ℝ≥0} {M₀ : Set (Mon O)} {F : WHat V K}

/-! ## 1. Chains of joined monomials -/

variable (V K M₀) in
/-- **`n` has the invariants of a monomial which arises from `m` and the monomials in `S`, all in `M₀`, by products and contractions.** -/
structure Chain (C : ℝ) (m : Mon O) (S : Multiset (Mon O)) (n : Mon O) : Prop where
  mem : ∀ b ∈ S, b ∈ M₀
  start : V.act m.p + K * m.A ≤ V.act n.p + K * n.A
  weight : ∀ b ∈ S, V.act b.p + K * b.A ≤ V.act n.p + K * n.A + C
  area : n.A = m.A + (S.map Mon.A).sum
  nu : n.nu = m.nu + (S.map Mon.nu).sum

theorem Chain.refl {C : ℝ} (m : Mon O) : Chain V K M₀ C m 0 m where
  mem := by simp
  start := le_rfl
  weight := by simp
  area := by simp
  nu := by simp

theorem Chain.trans {C : ℝ} {m n n' : Mon O} {S S' : Multiset (Mon O)} (h : Chain V K M₀ C m S n) (h' : Chain V K M₀ C n S' n') : Chain V K M₀ C m (S + S') n' where
  mem b hb := (Multiset.mem_add.1 hb).elim (h.mem b) (h'.mem b)
  start := h.start.trans h'.start
  weight b hb := by
    rcases Multiset.mem_add.1 hb with hb | hb
    · linarith [h.weight b hb, h'.start]
    · exact h'.weight b hb
  area := by rw [h'.area, h.area, Multiset.map_add, Multiset.sum_add, add_assoc]
  nu := by rw [h'.nu, h.nu, Multiset.map_add, Multiset.sum_add, add_assoc]

/-- The bounds for the monomials of a series. -/
def Bdd (V : Vars O) (K : ℝ≥0) (c : ℝ) (m : Mon O) : Prop := -c ≤ m.A ∧ V.act m.q ≤ V.act m.p + K * m.A + c

theorem IsJoin.chain_left (hM : Elementary V K M₀) {c : ℝ} (hc : 0 ≤ c) {S : Multiset (Mon O)} {e m n : Mon O} (he : IsJoin V K M₀ S e) (hm : Bdd V K c m) (h : Contr e m n) : Chain V K M₀ (c + K * c) m S n := by
  obtain ⟨z, z0, z1, z2, z3, z4⟩ := h.act (V := V)
  have hA := h.A
  have hK : (K : ℝ) * n.A = K * e.A + K * m.A := by rw [hA, mul_add]
  have a1 : 0 ≤ (K : ℝ) * e.A := mul_nonneg K.2 (he.area_nonneg hM)
  have a2 : 0 ≤ (K : ℝ) * c := mul_nonneg K.2 hc
  have a3 := hm.2
  refine ⟨he.mem, by linarith, fun b hb => ?_, by rw [hA, he.area, add_comm], by rw [h.nu, he.nu, add_comm]⟩
  have := he.weight b hb
  linarith

theorem IsJoin.chain_right (hM : Elementary V K M₀) {c : ℝ} (hc : 0 ≤ c) {S : Multiset (Mon O)} {e m n : Mon O} (he : IsJoin V K M₀ S e) (hm : Bdd V K c m) (h : Contr m e n) : Chain V K M₀ (c + K * c) m S n := by
  obtain ⟨z, z0, z1, z2, z3, z4⟩ := h.act (V := V)
  have hA := h.A
  have hK : (K : ℝ) * n.A = K * m.A + K * e.A := by rw [hA, mul_add]
  have a1 : 0 ≤ (K : ℝ) * e.A := mul_nonneg K.2 (he.area_nonneg hM)
  have a2 : -((K : ℝ) * c) ≤ K * m.A := by rw [← mul_neg]; exact mul_le_mul_of_nonneg_left hm.1 K.2
  have a3 := he.period
  refine ⟨he.mem, by linarith, fun b hb => ?_, by rw [hA, he.area], by rw [h.nu, he.nu]⟩
  have := he.weight b hb
  linarith

/-- **The number of the factors in a chain is bounded**, if it starts in a given admissible set and ends at a given monomial. -/
theorem Chain.bound (hM : Elementary V K M₀) {s : Set (Mon O)} (hs : V.AdmHat K s) (C : ℝ) (n : Mon O) : ∃ R : ℕ, ∀ m S, m ∈ s → Chain V K M₀ C m S n → S.card ≤ R := by
  obtain ⟨c, hc⟩ := hs.2.1
  obtain ⟨w, hw⟩ : ∃ w, w = V.act n.p + K * n.A := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := hs.nu_bdd (max (w + K * c) n.A)
  obtain ⟨B, hB0, hB⟩ := hM.exists_slope (max (w + C) (n.A + c))
  refine ⟨⌊(n.nu : ℝ) - b + B * (n.A + c)⌋₊, fun m S hm h => ?_⟩
  have a1 : -((K : ℝ) * c) ≤ K * m.A := by rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (hc m hm).1 K.2
  have aS : ∀ a ∈ S.map Mon.A, 0 ≤ a := fun a ha => by
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    exact hM.area_nonneg b (h.mem b hb)
  have a2 : m.A ≤ n.A := by rw [h.area]; exact le_add_of_nonneg_right (Multiset.sum_nonneg aS)
  have a3 := hb m hm (by have := h.start; exact le_trans (by linarith) (le_max_left _ _)) (a2.trans (le_max_right _ _))
  have a4 : (S.map Mon.A).sum ≤ n.A + c := by have := h.area; linarith [(hc m hm).1]
  have hge : ∀ a ∈ S.map fun b => (b.nu : ℝ) + B * b.A, 1 ≤ a := fun a ha => by
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    refine hB b (h.mem b hb) (le_trans ?_ (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
    · have := h.weight b hb
      have h2 : 0 ≤ (K : ℝ) * b.A := mul_nonneg K.2 (hM.area_nonneg b (h.mem b hb))
      rw [hw]; linarith
    · exact (Multiset.single_le_sum aS _ (Multiset.mem_map_of_mem _ hb)).trans a4
  have g := Multiset.card_nsmul_le_sum hge
  rw [Multiset.card_map, nsmul_eq_mul, mul_one, sum_nu_area] at g
  refine Nat.le_floor (g.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left a4 hB0)))
  have h1 : (n.nu : ℝ) = m.nu + ((S.map Mon.nu).sum : ℤ) := by exact_mod_cast h.nu
  linarith

/-! ## 2. The inverse maps -/

/-- A series without the powers `ħ^h`, `h ≥ k`, is `0` if its image under `T_L` or `T_R` contains these powers only. The operator `T` is the multiplication with the series. -/
theorem eq_zero_of_mem (h : ExpData M₀ F) {T : Op V K} (s : Sums F h T) {y : WHat V K} {k : ℤ} (hy : ∀ m, y.1 m ≠ 0 → m.h < k) (hT1 : T 1 = y)
    (hT : ∀ c : ℝ, 0 ≤ c → (∀ m, y.1 m ≠ 0 → Bdd V K c m) → ∀ j n, (T (ex F j)).1 n ≠ 0 → ∃ m S, y.1 m ≠ 0 ∧ S.card = j ∧ Chain V K M₀ (c + K * c) m S n)
    (hm : nprod (nexp h.neg) (T (nexp h)) ∈ WHat.hGe V K k) : y = 0 := by
  by_contra h0
  obtain ⟨n₀, hn₀⟩ : ∃ n, y.1 n ≠ 0 := by
    by_contra h1
    push Not at h1
    exact h0 (WHat.ext h1)
  -- one constant for the bounds of `y` and of all products
  obtain ⟨c, hc, h1, h2⟩ : ∃ c : ℝ, 0 ≤ c ∧ (∀ m, y.1 m ≠ 0 → Bdd V K c m) ∧ ∀ j m, (T (ex F j)).1 m ≠ 0 → Bdd V K c m := by
    obtain ⟨S, hS, hS'⟩ := s.loc.supp
    obtain ⟨a, ha⟩ := y.2.2.1
    obtain ⟨b, hb⟩ := hS.2.1
    have m1 := le_max_left (max a b) 0
    have m2 := le_max_left a b
    have m3 := le_max_right a b
    refine ⟨max (max a b) 0, le_max_right _ _, fun m hm => ⟨?_, ?_⟩, fun j m hm => ⟨?_, ?_⟩⟩
    · linarith [(ha m hm).1]
    · linarith [(ha m hm).2]
    · linarith [(hb m (hS' j hm)).1]
    · linarith [(hb m (hS' j hm)).2]
  -- one step
  have step : ∀ n, y.1 n ≠ 0 → ∃ m S, y.1 m ≠ 0 ∧ 1 ≤ S.card ∧ Chain V K M₀ (c + K * c) m S n := fun n hn => by
    have e0 : (nprod (nexp h.neg) (T (nexp h))).1 n = 0 := by
      by_contra h3
      exact absurd (hm n h3) (not_le.2 (hy n hn))
    rw [(s.nprod_apply n).2] at e0
    obtain ⟨p, hp, h3⟩ : ∃ p : ℕ × ℕ, p ≠ (0, 0) ∧ (nprod (ex (-F) p.1) (T (ex F p.2))).1 n ≠ 0 := by
      by_contra h3
      push Not at h3
      rw [finsum_eq_single _ (0, 0) h3, ex_zero, ex_zero, one_nprod, hT1] at e0
      exact hn e0
    obtain ⟨e, n', g1, g2, -, g3⟩ := exists_of_nprod_ne h3
    obtain ⟨S, hS, g4⟩ := h.neg.join_ex g1
    obtain ⟨m, S', g5, hS', g6⟩ := hT c hc h1 _ _ g2
    refine ⟨m, S' + S, g5, ?_, g6.trans (IsJoin.chain_left h.elem hc g4 (h2 _ _ g2) g3)⟩
    rw [Multiset.card_add, hS, hS']
    by_contra h4
    exact hp (Prod.ext (by change p.1 = 0; omega) (by change p.2 = 0; omega))
  have iter : ∀ N : ℕ, ∃ m S, y.1 m ≠ 0 ∧ N ≤ S.card ∧ Chain V K M₀ (c + K * c) m S n₀ := fun N => by
    induction N with
    | zero => exact ⟨n₀, 0, hn₀, le_rfl, Chain.refl _⟩
    | succ N ih =>
      obtain ⟨m, S, g1, g2, g3⟩ := ih
      obtain ⟨m', S', g4, g5, g6⟩ := step m g1
      exact ⟨m', S' + S, g4, by rw [Multiset.card_add]; omega, g6.trans g3⟩
  obtain ⟨R, hR⟩ := Chain.bound h.elem y.2 (c + K * c) n₀
  obtain ⟨m, S, g1, g2, g3⟩ := iter (R + 1)
  have := hR m S g1 g3
  omega

theorem TR_eq_zero (h : ExpData M₀ F) {y : WHat V K} {k : ℤ} (hy : ∀ m, y.1 m ≠ 0 → m.h < k) (hm : TR h y ∈ WHat.hGe V K k) : y = 0 :=
  eq_zero_of_mem h (sums_R h y) hy (one_mul y) (fun c hc h1 j n hn => by
    obtain ⟨e, m, g1, g2, g3⟩ := WHat.exists_of_mul_ne hn
    obtain ⟨S, hS, g4⟩ := h.join_ex g1
    exact ⟨m, S, g2, hS, IsJoin.chain_left h.elem hc g4 (h1 m g2) g3⟩) hm

theorem TL_eq_zero (h : ExpData M₀ F) {y : WHat V K} {k : ℤ} (hy : ∀ m, y.1 m ≠ 0 → m.h < k) (hm : TL h y ∈ WHat.hGe V K k) : y = 0 :=
  eq_zero_of_mem h (sums_L h y) hy (mul_one y) (fun c hc h1 j n hn => by
    obtain ⟨m, e, g1, g2, g3⟩ := WHat.exists_of_mul_ne hn
    obtain ⟨S, hS, g4⟩ := h.join_ex g2
    exact ⟨m, S, g1, hS, IsJoin.chain_right h.elem hc g4 (h1 m g1) g3⟩) hm

/-- A linear map which preserves the lower bound `k` for the powers of `ħ` and has no kernel modulo it on the lower powers reflects the bound. -/
theorem mem_iff_aux (T : WHat V K →ₗ[ℚ] WHat V K) {k : ℤ} (h1 : ∀ f ∈ WHat.hGe V K k, T f ∈ WHat.hGe V K k) (h2 : ∀ y : WHat V K, (∀ m, y.1 m ≠ 0 → m.h < k) → T y ∈ WHat.hGe V K k → y = 0) {f : WHat V K} :
    T f ∈ WHat.hGe V K k ↔ f ∈ WHat.hGe V K k := by
  refine ⟨fun h => ?_, h1 f⟩
  have hy : ∀ m, (f - restr (D := V.dataHat K) {m | k ≤ m.h} f).1 m ≠ 0 → m.h < k := fun m hm => by
    by_contra h3
    exact hm (sub_eq_zero.2 (restr_of_mem (D := V.dataHat K) (s := {m | k ≤ m.h}) (m := m) f (not_lt.1 h3 : k ≤ m.h)).symm)
  have hr : restr (D := V.dataHat K) {m | k ≤ m.h} f ∈ WHat.hGe V K k := fun m hm => (restr_ne hm).1
  have h3 := h2 _ hy (by rw [map_sub]; exact sub_mem h (h1 _ hr))
  rw [sub_eq_zero.1 h3]; exact hr

/-- **`T_L` maps the series with the powers `ħ^h`, `h ≥ k`, onto themselves.** -/
theorem TL_mem_hGe_iff (h : ExpData M₀ F) {k : ℤ} {f : WHat V K} : TL h f ∈ WHat.hGe V K k ↔ f ∈ WHat.hGe V K k :=
  mem_iff_aux (TL h).toLinearMap (fun _ hf => TL_mem_hGe h hf) fun _ hy hm => TL_eq_zero h hy hm

/-- **`T_R` maps the series with the powers `ħ^h`, `h ≥ k`, onto themselves.** -/
theorem TR_mem_hGe_iff (h : ExpData M₀ F) {k : ℤ} {f : WHat V K} : TR h f ∈ WHat.hGe V K k ↔ f ∈ WHat.hGe V K k :=
  mem_iff_aux (TR h).toLinearMap (fun _ hf => TR_mem_hGe h hf) fun _ hy hm => TR_eq_zero h hy hm

/-- **`T_L` is a bijection of `W₊`.** -/
theorem TL_mem_iff (h : ExpData M₀ F) {f : WHat V K} : TL h f ∈ WHatPos V K ↔ f ∈ WHatPos V K := TL_mem_hGe_iff h
/-- **`T_R` is a bijection of `W₊`.** -/
theorem TR_mem_iff (h : ExpData M₀ F) {f : WHat V K} : TR h f ∈ WHatPos V K ↔ f ∈ WHatPos V K := TR_mem_hGe_iff h

/-! ## 3. The conjugation -/

/-- **`U⁻¹ f U = T_R⁻¹(T_L(f))`** for `U = :e^F:`. -/
theorem conj_nexpUnit (h : ExpData M₀ F) (f : WHat V K) : conj (nexpUnit h) f = (TR h).symm (TL h f) := by
  refine (LinearEquiv.eq_symm_apply _).2 ?_
  have h1 : nprod (nexp h) (TR h (conj (nexpUnit h) f)) = nprod (nexp h) (TL h f) := by
    rw [← nexp_mul, ← mul_nexp, conj_apply, ← nexpUnit_val, mul_assoc, Units.mul_inv_cancel_left]
  rw [← nexp_cancel' h (TR h _), h1, nexp_cancel']

/-- **The conjugation by `:e^F:` maps the series with the powers `ħ^h`, `h ≥ k`, onto themselves.** -/
theorem conj_nexpUnit_mem_hGe_iff (h : ExpData M₀ F) {k : ℤ} {f : WHat V K} : conj (nexpUnit h) f ∈ WHat.hGe V K k ↔ f ∈ WHat.hGe V K k := by
  rw [conj_nexpUnit, ← TR_mem_hGe_iff h, LinearEquiv.apply_symm_apply, TL_mem_hGe_iff]

/-- **The conjugation by `:e^F:` and its inverse preserve `W₊`.** -/
theorem conj_nexpUnit_mem_iff (h : ExpData M₀ F) {f : WHat V K} : conj (nexpUnit h) f ∈ WHatPos V K ↔ f ∈ WHatPos V K := conj_nexpUnit_mem_hGe_iff h

end SFT.Weyl.WHat
