import SFT.OverField.NormalExp

/-!
# The conjugation by `:e^F:` preserves the algebra without `ħ⁻¹`: coefficients in a field

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3–2.6. Let `U = :e^F:` be the generating series of the curves in a cobordism. It contains negative powers of `ħ`, but `f ↦ U⁻¹ f U` maps `W₊`, the series with the powers `ħ^g`, `g ≥ 0`, onto itself. For a general invertible element this does not hold: for `U = 1 + a ħ⁻² p_1 p_2` the element `U⁻¹ q_1 U` contains `ħ⁻¹ p_2`.

* `HatOver.Chain`: the invariants of a monomial which arises from `m` and monomials in `M₀`; **`HatOver.Chain.bound`**: the number of the factors is bounded.
* **`HatOver.TL_mem_oGe_iff`**, **`HatOver.TR_mem_oGe_iff`**: `T_L` and `T_R` map `W₊` onto itself. If `T_R(y)` lies in `W₊` and `y` has negative powers of `ħ` only, then each monomial of `y` arises from another one and at least one factor in `M₀`, without end, so `y = 0`.
* **`HatOver.conj_nexpUnit`**: `U⁻¹ f U = T_R⁻¹(T_L(f))`. **`HatOver.conj_nexpUnit_mem_posOver_iff`**: `U⁻¹ f U ∈ W₊` if and only if `f ∈ W₊`.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

noncomputable section

namespace SFT.Weyl.HatOver

open Function Filter Finset
open scoped NNReal

variable {O : Type*} {V : Vars O} {K : ℝ≥0} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {M₀ : Set (Mon O)} {F : V.HatOver K 𝕜}

/-! ## 1. The inverse maps -/

/-- A series without the powers `ħ^h`, `h ≥ k`, is `0` if its image under `T_L` or `T_R` contains these powers only. The operator `T` is the multiplication with the series. -/
theorem eq_zero_of_mem (h : ExpData M₀ F) {T : Op V K 𝕜} (s : Sums F h T) {y : V.HatOver K 𝕜} {k : ℤ} (hy : ∀ m, y.1 m ≠ 0 → m.h < k) (hT1 : T 1 = y)
    (hT : ∀ c : ℝ, 0 ≤ c → (∀ m, y.1 m ≠ 0 → WHat.Bdd V K c m) → ∀ j n, (T (ex F j)).1 n ≠ 0 → ∃ m S, y.1 m ≠ 0 ∧ S.card = j ∧ WHat.Chain V K M₀ (c + K * c) m S n)
    (hm : nprod (nexp h.neg) (T (nexp h)) ∈ oGe 𝕜 (V.dataHat K) k) : y = 0 := by
  by_contra h0
  obtain ⟨n₀, hn₀⟩ : ∃ n, y.1 n ≠ 0 := by
    by_contra h1
    push Not at h1
    exact h0 (HatOver.ext h1)
  -- one constant for the bounds of `y` and of all products
  obtain ⟨c, hc, h1, h2⟩ : ∃ c : ℝ, 0 ≤ c ∧ (∀ m, y.1 m ≠ 0 → WHat.Bdd V K c m) ∧ ∀ j m, (T (ex F j)).1 m ≠ 0 → WHat.Bdd V K c m := by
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
  have step : ∀ n, y.1 n ≠ 0 → ∃ m S, y.1 m ≠ 0 ∧ 1 ≤ S.card ∧ WHat.Chain V K M₀ (c + K * c) m S n := fun n hn => by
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
    refine ⟨m, S' + S, g5, ?_, g6.trans (WHat.IsJoin.chain_left h.elem hc g4 (h2 _ _ g2) g3)⟩
    rw [Multiset.card_add, hS, hS']
    by_contra h4
    exact hp (Prod.ext (by change p.1 = 0; omega) (by change p.2 = 0; omega))
  have iter : ∀ N : ℕ, ∃ m S, y.1 m ≠ 0 ∧ N ≤ S.card ∧ WHat.Chain V K M₀ (c + K * c) m S n₀ := fun N => by
    induction N with
    | zero => exact ⟨n₀, 0, hn₀, le_rfl, WHat.Chain.refl _⟩
    | succ N ih =>
      obtain ⟨m, S, g1, g2, g3⟩ := ih
      obtain ⟨m', S', g4, g5, g6⟩ := step m g1
      exact ⟨m', S' + S, g4, by rw [Multiset.card_add]; omega, g6.trans g3⟩
  obtain ⟨R, hR⟩ := WHat.Chain.bound h.elem y.2 (c + K * c) n₀
  obtain ⟨m, S, g1, g2, g3⟩ := iter (R + 1)
  have := hR m S g1 g3
  omega

theorem TR_eq_zero (h : ExpData M₀ F) {y : V.HatOver K 𝕜} {k : ℤ} (hy : ∀ m, y.1 m ≠ 0 → m.h < k) (hm : TR h y ∈ oGe 𝕜 (V.dataHat K) k) : y = 0 :=
  eq_zero_of_mem h (sums_R h y) hy (one_mul y) (fun c hc h1 j n hn => by
    obtain ⟨e, m, g1, g2, g3⟩ := HatOver.exists_of_mul_ne hn
    obtain ⟨S, hS, g4⟩ := h.join_ex g1
    exact ⟨m, S, g2, hS, WHat.IsJoin.chain_left h.elem hc g4 (h1 m g2) g3⟩) hm

theorem TL_eq_zero (h : ExpData M₀ F) {y : V.HatOver K 𝕜} {k : ℤ} (hy : ∀ m, y.1 m ≠ 0 → m.h < k) (hm : TL h y ∈ oGe 𝕜 (V.dataHat K) k) : y = 0 :=
  eq_zero_of_mem h (sums_L h y) hy (mul_one y) (fun c hc h1 j n hn => by
    obtain ⟨m, e, g1, g2, g3⟩ := HatOver.exists_of_mul_ne hn
    obtain ⟨S, hS, g4⟩ := h.join_ex g2
    exact ⟨m, S, g1, hS, WHat.IsJoin.chain_right h.elem hc g4 (h1 m g1) g3⟩) hm

/-- A linear map which preserves the lower bound `k` for the powers of `ħ` and has no kernel modulo it on the lower powers reflects the bound. -/
theorem mem_iff_aux (T : V.HatOver K 𝕜 →ₗ[𝕜] V.HatOver K 𝕜) {k : ℤ} (h1 : ∀ f ∈ oGe 𝕜 (V.dataHat K) k, T f ∈ oGe 𝕜 (V.dataHat K) k) (h2 : ∀ y : V.HatOver K 𝕜, (∀ m, y.1 m ≠ 0 → m.h < k) → T y ∈ oGe 𝕜 (V.dataHat K) k → y = 0) {f : V.HatOver K 𝕜} :
    T f ∈ oGe 𝕜 (V.dataHat K) k ↔ f ∈ oGe 𝕜 (V.dataHat K) k := by
  refine ⟨fun h => ?_, h1 f⟩
  have hy : ∀ m, (f - restrOver (D := V.dataHat K) {m | k ≤ m.h} f).1 m ≠ 0 → m.h < k := fun m hm => by
    by_contra h3
    exact hm (sub_eq_zero.2 (restrOver_of_mem (D := V.dataHat K) (s := {m | k ≤ m.h}) (m := m) f (not_lt.1 h3 : k ≤ m.h)).symm)
  have hr : restrOver (D := V.dataHat K) {m | k ≤ m.h} f ∈ oGe 𝕜 (V.dataHat K) k := fun m hm => (restrOver_ne hm).1
  have h3 := h2 _ hy (by rw [map_sub]; exact sub_mem h (h1 _ hr))
  rw [sub_eq_zero.1 h3]; exact hr

/-- **`T_L` maps the series with the powers `ħ^h`, `h ≥ k`, onto themselves.** -/
theorem TL_mem_oGe_iff (h : ExpData M₀ F) {k : ℤ} {f : V.HatOver K 𝕜} : TL h f ∈ oGe 𝕜 (V.dataHat K) k ↔ f ∈ oGe 𝕜 (V.dataHat K) k :=
  mem_iff_aux (TL h).toLinearMap (fun _ hf => TL_mem_oGe h hf) fun _ hy hm => TL_eq_zero h hy hm

/-- **`T_R` maps the series with the powers `ħ^h`, `h ≥ k`, onto themselves.** -/
theorem TR_mem_oGe_iff (h : ExpData M₀ F) {k : ℤ} {f : V.HatOver K 𝕜} : TR h f ∈ oGe 𝕜 (V.dataHat K) k ↔ f ∈ oGe 𝕜 (V.dataHat K) k :=
  mem_iff_aux (TR h).toLinearMap (fun _ hf => TR_mem_oGe h hf) fun _ hy hm => TR_eq_zero h hy hm

/-! ## 2. The conjugation -/

/-- **`U⁻¹ f U = T_R⁻¹(T_L(f))`** for `U = :e^F:`. -/
theorem conj_nexpUnit (h : ExpData M₀ F) (f : V.HatOver K 𝕜) : conj (nexpUnit h) f = (TR h).symm (TL h f) := by
  refine (LinearEquiv.eq_symm_apply _).2 ?_
  have h1 : nprod (nexp h) (TR h (conj (nexpUnit h) f)) = nprod (nexp h) (TL h f) := by
    rw [← nexp_mul, ← mul_nexp, conj_apply, ← nexpUnit_val, mul_assoc, Units.mul_inv_cancel_left]
  rw [← nexp_cancel' h (TR h _), h1, nexp_cancel']

/-- **The conjugation by `:e^F:` maps the series with the powers `ħ^h`, `h ≥ k`, onto themselves.** -/
theorem conj_nexpUnit_mem_oGe_iff (h : ExpData M₀ F) {k : ℤ} {f : V.HatOver K 𝕜} : conj (nexpUnit h) f ∈ oGe 𝕜 (V.dataHat K) k ↔ f ∈ oGe 𝕜 (V.dataHat K) k := by
  rw [conj_nexpUnit, ← TR_mem_oGe_iff h, LinearEquiv.apply_symm_apply, TL_mem_oGe_iff]

/-- **The conjugation by `:e^F:` and its inverse preserve `W₊`**: the series with the powers `ħ^g`, `g ≥ 0`, only, in which the letters `q_o`, `o ∈ s`, do not occur. -/
theorem conj_nexpUnit_mem_posOver_iff (h : ExpData M₀ F) {s : Set O} (hs : HasNoQ s F) {f : V.HatOver K 𝕜} :
    conj (nexpUnit h) f ∈ posOver 𝕜 s (isWeyl_dataHat V K) ↔ f ∈ posOver 𝕜 s (isWeyl_dataHat V K) := by
  have h1 : HasNoQ s (nexpUnit h).1 := by rw [nexpUnit_val]; exact hasNoQ_nexp h hs
  have h2 := hasNoQ_nexpUnit_inv h hs
  have hD := isWeyl_dataHat V K
  refine and_congr (conj_nexpUnit_mem_oGe_iff h) ⟨fun h3 => ?_, fun h3 => ?_⟩
  · have h4 := (h1.mul hD h3).mul hD h2
    rwa [conj_apply, mul_assoc, mul_assoc, mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left] at h4
  · rw [conj_apply]
    exact (h2.mul hD h3).mul hD h1

end SFT.Weyl.HatOver
