import SFT.OverField.NormalOrder

/-!
# The normally ordered exponential for series with coefficients in a field

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3. The curves in a cobordism, connected or not, have the generating series `:e^F:`, where `F` is the one of the connected curves. It lies in `ħ⁻¹ W₊`, but `:e^F:` contains arbitrarily high powers of `ħ⁻¹`. Here the coefficients lie in a field `𝕜` of characteristic `0`, as for the variables `t_i` of closed forms.

* **`HatOver.ExpData M₀ F`**: the conditions on `F`: its monomials lie in a set `M₀` with the property `Elementary` of `SFT/Invariance/GeometricInverse.lean`, `F` is even, and `F ∈ ħ⁻¹ W₊`.
* **`HatOver.nexp`**: `:e^F: = ∑ :F^k: / k!`; **`HatOver.nexpUnit`**: it is invertible for the product of the Weyl algebra; `HatOver.nexp_neg_nprod`: for the normally ordered product `:e^{-F}:` is the inverse.
* `HatOver.Sums.nprod_eq`: `:e^{-F}: T(:e^F:):` is the sum of the `N`-fold commutators of `T` with `F`, divided by `N!`.
* **`HatOver.TL`**, **`HatOver.TR`**: linear bijections of the completion with **`HatOver.mul_nexp`**: `f :e^F: = :e^F T_L(f):` and **`HatOver.nexp_mul`**: `:e^F: g = :e^F T_R(g):`.
* **`HatOver.TL_mem_oGe`**, **`HatOver.TR_mem_oGe`**: they do not lower the powers of `ħ`; in particular they map `W₊` to itself.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

noncomputable section

namespace SFT.Weyl

open Function
open scoped NNReal

section Series

variable {I ι κ : Type*} {D : ProductData I} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- A pair of indices with a nonzero coefficient in the product. -/
theorem LocFinOver.pairs_finite {f : ι → D.over 𝕜} {g : κ → D.over 𝕜} (hf : LocFinOver f) (hg : LocFinOver g) (n : I) : (support fun p : ι × κ => (f p.1 * g p.2).1 n).Finite := by
  obtain ⟨S, hS, h1⟩ := hf.supp
  obtain ⟨T, hT, h2⟩ := hg.supp
  refine ((D.pair_finite hS hT n).biUnion fun q _ => (hf.fin q.1).prod (hg.fin q.2)).subset fun p hp => ?_
  obtain ⟨a, ha, b, hb, hc⟩ := ProductData.support_mulOver_subset (D := D) (f p.1).1 (g p.2).1 hp
  exact Set.mem_biUnion (show (a, b) ∈ _ from ⟨h1 _ ha, h2 _ hb, hc⟩) ⟨ha, hb⟩

theorem LocFinOver.mul_left {f : ι → D.over 𝕜} (hf : LocFinOver f) (x : D.over 𝕜) : LocFinOver fun i => x * f i := by
  obtain ⟨S, hS, h1⟩ := hf.supp
  refine ⟨⟨_, D.adm_mul x.2 hS, fun i n hn => ?_⟩, fun n => ?_⟩
  · obtain ⟨a, ha, b, hb, h⟩ := ProductData.support_mulOver_subset (D := D) x.1 (f i).1 hn
    exact ⟨a, ha, b, h1 i hb, h⟩
  · have h0 : LocFinOver fun _ : Unit => x := ⟨⟨_, x.2, fun _ => subset_rfl⟩, fun _ => Set.toFinite _⟩
    exact (h0.pairs_finite hf n).preimage (f := fun i => ((), i)) fun _ _ _ _ e => congrArg Prod.snd e

theorem LocFinOver.mul_right {f : ι → D.over 𝕜} (hf : LocFinOver f) (x : D.over 𝕜) : LocFinOver fun i => f i * x := by
  obtain ⟨S, hS, h1⟩ := hf.supp
  refine ⟨⟨_, D.adm_mul hS x.2, fun i n hn => ?_⟩, fun n => ?_⟩
  · obtain ⟨a, ha, b, hb, h⟩ := ProductData.support_mulOver_subset (D := D) (f i).1 x.1 hn
    exact ⟨a, h1 i ha, b, hb, h⟩
  · have h0 : LocFinOver fun _ : Unit => x := ⟨⟨_, x.2, fun _ => subset_rfl⟩, fun _ => Set.toFinite _⟩
    exact (hf.pairs_finite h0 n).preimage (f := fun i => (i, ())) fun _ _ _ _ e => congrArg Prod.fst e

/-- **The coefficients of the product of two sums.** -/
theorem osum_mul_osum_apply {f : ι → D.over 𝕜} {g : κ → D.over 𝕜} (hf : LocFinOver f) (hg : LocFinOver g) (n : I) :
    (osum f hf * osum g hg).1 n = ∑ᶠ p : ι × κ, (f p.1 * g p.2).1 n := by
  rw [osum_mul_apply, finsum_curry _ (hf.pairs_finite hg n)]
  exact finsum_congr fun i => mul_osum_apply _ hg n

end Series

namespace HatOver

open Function Filter Finset
open scoped NNReal

variable {O : Type*} {V : Vars O} {K : ℝ≥0} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ## 1. Powers for the normally ordered product -/

/-- The power `:F^k:`. -/
def npow (F : V.HatOver K 𝕜) (k : ℕ) : V.HatOver K 𝕜 := (M F ^ k) 1

theorem npow_zero (F : V.HatOver K 𝕜) : npow F 0 = 1 := rfl
theorem npow_succ (F : V.HatOver K 𝕜) (k : ℕ) : npow F (k + 1) = nprod F (npow F k) := by
  rw [npow, pow_succ']; rfl

theorem M_nprod (f g : V.HatOver K 𝕜) : M (nprod f g) = M f * M g := LinearMap.ext fun h => nprod_assoc f g h

theorem M_npow (F : V.HatOver K 𝕜) (k : ℕ) : M (npow F k) = M F ^ k := by
  induction k with
  | zero => exact LinearMap.ext fun h => one_nprod h
  | succ k ih => rw [npow_succ, M_nprod, ih, pow_succ']

theorem npow_neg (F : V.HatOver K 𝕜) (k : ℕ) : npow (-F) k = (-1 : 𝕜) ^ k • npow F k := by
  have h : M (-F) = (-1 : 𝕜) • M F := by rw [← M_smul, neg_one_smul]
  rw [npow, h, smul_pow]; rfl

/-- The terms `:F^k: / k!` of the exponential series. -/
def ex (F : V.HatOver K 𝕜) (k : ℕ) : V.HatOver K 𝕜 := ((k.factorial : 𝕜)⁻¹) • npow F k

theorem ex_zero (F : V.HatOver K 𝕜) : ex F 0 = 1 := by rw [ex, npow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]

/-- **The Leibniz formula for successive commutators.** -/
theorem iterate_ad (T : Op V K 𝕜) (F : V.HatOver K 𝕜) (N : ℕ) :
    (fun T => ad T F)^[N] T = ∑ p ∈ antidiagonal N, ((-1 : 𝕜) ^ p.1 * (N.choose p.1 : 𝕜)) • (M F ^ p.1 * T * M F ^ p.2) := by
  have h1 : (fun T => ad T F) = ⇑((-1 : 𝕜) • LinearMap.mulLeft 𝕜 (M F) + LinearMap.mulRight 𝕜 (M F) : Module.End 𝕜 (Op V K 𝕜)) := funext fun T => by
    refine LinearMap.ext fun f => ?_
    change T (M F f) - M F (T f) = (-1 : 𝕜) • M F (T f) + T (M F f)
    rw [neg_smul, one_smul]; abel
  have hc : Commute ((-1 : 𝕜) • LinearMap.mulLeft 𝕜 (M F)) (LinearMap.mulRight 𝕜 (M F)) := (show Commute (LinearMap.mulLeft 𝕜 (M F)) (LinearMap.mulRight 𝕜 (M F)) from LinearMap.ext fun T => (mul_assoc (M F) T (M F)).symm).smul_left (-1 : 𝕜)
  rw [h1, ← Module.End.pow_apply, hc.add_pow', LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_pow, LinearMap.pow_mulLeft, LinearMap.pow_mulRight, ← Nat.cast_smul_eq_nsmul 𝕜, mul_comm ((-1 : 𝕜) ^ p.1), mul_smul, smul_mul_assoc, mul_assoc (M F ^ p.1)]
  rfl

/-- **The part of degree `N` of `:e^{-F}: T(:e^F:):`.** -/
theorem sum_ex (T : Op V K 𝕜) (F : V.HatOver K 𝕜) (N : ℕ) :
    ∑ p ∈ antidiagonal N, nprod (ex (-F) p.1) (T (ex F p.2)) = ((N.factorial : 𝕜)⁻¹) • ((fun T => ad T F)^[N] T) 1 := by
  rw [iterate_ad, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h1 : ((N.factorial : 𝕜)⁻¹) * ((-1 : 𝕜) ^ p.1 * (N.choose p.1 : 𝕜)) = (p.1.factorial : 𝕜)⁻¹ * (-1) ^ p.1 * (p.2.factorial : 𝕜)⁻¹ := by
    have h2 : ((p.1 + p.2).choose p.1 : 𝕜) * p.1.factorial * p.2.factorial = (p.1 + p.2).factorial := by
      have := Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
      rw [← Nat.choose_symm_add] at this
      exact_mod_cast this
    have a := Nat.cast_ne_zero (R := 𝕜).2 p.1.factorial_ne_zero
    have b := Nat.cast_ne_zero (R := 𝕜).2 p.2.factorial_ne_zero
    have c := Nat.cast_ne_zero (R := 𝕜).2 (p.1 + p.2).factorial_ne_zero
    rw [← hp]
    field_simp
    rw [← h2]
  rw [LinearMap.smul_apply, smul_smul, h1, ex, ex, npow_neg, smul_smul, map_smul, nprod_smul, ← M_apply, M_smul, M_npow, LinearMap.smul_apply, smul_smul, mul_comm (p.2.factorial : 𝕜)⁻¹]
  rfl

/-! ## 2. The exponential -/

/-- **The conditions on the generating series `F` of the connected curves in a cobordism.** All its monomials lie in the set `M₀`, which satisfies the condition `Elementary` for connected curves; `F` is even; and `F` lies in `ħ⁻¹ W₊`, since a connected curve of genus `g ≥ 0` has the power `ħ^{g-1}`. -/
structure ExpData (M₀ : Set (Mon O)) (F : V.HatOver K 𝕜) : Prop where
  elem : Elementary V K M₀
  supp : ∀ m, F.1 m ≠ 0 → m ∈ M₀
  even : HatOver.grade F = F
  low : F ∈ oGe 𝕜 (V.dataHat K) (-1)

variable {M₀ : Set (Mon O)} {F : V.HatOver K 𝕜}

theorem ExpData.par (h : ExpData M₀ F) : Par 0 F := par_of_grade_eq h.even

theorem ExpData.neg (h : ExpData M₀ F) : ExpData M₀ (-F) where
  elem := h.elem
  supp m hm := h.supp m fun h0 => hm (by rw [HatOver.neg_apply, h0, neg_zero])
  even := (map_neg (parityOver V K 𝕜).σ F).trans (congrArg _ h.even)
  low := neg_mem h.low

theorem ExpData.join_npow (h : ExpData M₀ F) (k : ℕ) : ∀ n, (npow F k).1 n ≠ 0 → ∃ S : Multiset (Mon O), S.card = k ∧ IsJoin V K M₀ S n := by
  classical
  induction k with
  | zero =>
    intro n hn
    rw [npow_zero, HatOver.one_apply] at hn
    have h0 : n = 0 := by by_contra h; exact hn (if_neg h)
    exact ⟨0, rfl, h0 ▸ IsJoin.zero⟩
  | succ k ih =>
    intro n hn
    rw [npow_succ] at hn
    obtain ⟨m, m', h1, h2, -, h3⟩ := exists_of_nprod_ne hn
    obtain ⟨S, hS, j⟩ := ih m' h2
    exact ⟨{m} + S, by rw [Multiset.card_add, Multiset.card_singleton, hS, add_comm], (h.elem.isJoin (h.supp m h1)).contr h.elem j h3⟩

theorem ExpData.join_ex (h : ExpData M₀ F) {k : ℕ} {n : Mon O} (hn : (ex F k).1 n ≠ 0) : ∃ S : Multiset (Mon O), S.card = k ∧ IsJoin V K M₀ S n :=
  h.join_npow k n (right_ne_zero_of_mul hn)

theorem ExpData.locFin (h : ExpData M₀ F) : LocFinOver (D := V.dataHat K) (ex F) := by
  refine ⟨⟨joinSet V K M₀, h.elem.admHat, fun k n hn => ?_⟩, fun n => ?_⟩
  · obtain ⟨S, -, hS⟩ := h.join_ex hn
    exact ⟨HatOver.isReduced _ hn, S, hS⟩
  · obtain ⟨R, A, hA⟩ := h.elem.bounds (max (V.act n.p) (max n.A n.nu))
    refine (Set.finite_Iic R).subset fun k hk => ?_
    obtain ⟨S, h1, h2⟩ := h.join_ex hk
    exact h1 ▸ (hA S n h2 (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))).1

/-- **The normally ordered exponential** `:e^F: = ∑ :F^k: / k!`. -/
def nexp (h : ExpData M₀ F) : V.HatOver K 𝕜 := osum (D := V.dataHat K) (ex F) h.locFin

theorem nexp_apply (h : ExpData M₀ F) (n : Mon O) : (nexp h).1 n = ∑ᶠ k, (ex F k).1 n := rfl

theorem ExpData.hasFactors (h : ExpData M₀ F) : HasFactorsOver M₀ (nexp h - 1) := fun n hn => by
  obtain ⟨k, hk, h1⟩ : ∃ k, k ≠ 0 ∧ (ex F k).1 n ≠ 0 := by
    by_contra h2
    push Not at h2
    refine hn (sub_eq_zero.2 ?_)
    rw [nexp_apply, finsum_eq_single _ 0 h2, ex_zero]
  obtain ⟨S, h2, h3⟩ := h.join_ex h1
  exact ⟨S, fun h0 => hk (by rw [← h2, h0, Multiset.card_zero]), h3⟩

/-- **`:e^F:` is invertible** for the product of the Weyl algebra. -/
def nexpUnit (h : ExpData M₀ F) : (V.HatOver K 𝕜)ˣ := geomUnitOver h.elem h.hasFactors

theorem nexpUnit_val (h : ExpData M₀ F) : (nexpUnit h : V.HatOver K 𝕜) = nexp h := (geomUnitOver_val _ _).trans (add_sub_cancel _ _)

theorem Par.nprod {a b : ZMod 2} {f g : V.HatOver K 𝕜} (hf : Par a f) (hg : Par b g) : Par (a + b) (nprod f g) := fun n hn => by
  obtain ⟨m, hm, m', hm', hc⟩ := ProductData.support_mulOver_subset (D := V.dataNorm K) f.1 g.1 hn
  rw [mpar_of_c (Vars.cNorm_ne hc).2, hf m hm, hg m' hm']

theorem ExpData.par_nexp (h : ExpData M₀ F) : Par 0 (nexp h) := fun n hn => by
  obtain ⟨k, hk⟩ := not_forall.1 fun h' => hn (finsum_eq_zero_of_forall_eq_zero h')
  have h1 : ∀ k, Par 0 (npow F k) := fun k => by
    induction k with
    | zero =>
      have e := par_mo (V := V) (K := K) (𝕜 := 𝕜) 0
      rwa [show V.mpar 0 = 0 by simp [Vars.mpar]] at e
    | succ k ih => rw [npow_succ]; exact add_zero (0 : ZMod 2) ▸ h.par.nprod ih
  exact h1 k n (right_ne_zero_of_mul hk)

/-! ## 3. The formula for `:e^{-F}: T(:e^F:):` -/

theorem finsum_antidiagonal {f : ℕ × ℕ → 𝕜} (h : (support f).Finite) : ∑ᶠ p, f p = ∑ᶠ N, ∑ p ∈ antidiagonal N, f p := by
  classical
  have e : ∀ N, ∑ p ∈ antidiagonal N, f p = ∑ p ∈ h.toFinset with p.1 + p.2 = N, f p := fun N =>
    (Finset.sum_subset (fun p hp => Finset.HasAntidiagonal.mem_antidiagonal.2 (mem_filter.1 hp).2) fun p hp hn => by
      by_contra h0
      exact hn (mem_filter.2 ⟨h.mem_toFinset.2 h0, Finset.HasAntidiagonal.mem_antidiagonal.1 hp⟩)).symm
  simp only [e]
  rw [finsum_eq_sum_of_support_subset f (s := h.toFinset) (by simp), finsum_eq_sum_of_support_subset _ (s := h.toFinset.image fun p => p.1 + p.2) fun N hN => ?_]
  · exact (Finset.sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem _ hp) f).symm
  · obtain ⟨p, hp, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hN
    exact mem_coe.2 (mem_image.2 ⟨p, (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩)

/-- The operator commutes with the sum of the exponential series. -/
structure Sums (F : V.HatOver K 𝕜) (h : ExpData M₀ F) (T : Op V K 𝕜) : Prop where
  loc : LocFinOver (D := V.dataHat K) fun j => T (ex F j)
  eq : T (nexp h) = osum (D := V.dataHat K) (fun j => T (ex F j)) loc

theorem sums_R (h : ExpData M₀ F) (g : V.HatOver K 𝕜) : Sums F h (R g) :=
  ⟨h.locFin.mul_right g, HatOver.ext fun n => osum_mul_apply g h.locFin n⟩

theorem sums_L (h : ExpData M₀ F) (g : V.HatOver K 𝕜) : Sums F h (L g) :=
  ⟨h.locFin.mul_left g, HatOver.ext fun n => mul_osum_apply g h.locFin n⟩

theorem _root_.SFT.Weyl.LocFinOver.toNorm {ι : Type*} {f : ι → V.HatOver K 𝕜} (h : LocFinOver (D := V.dataHat K) f) : LocFinOver (D := V.dataNorm K) fun i => toNormOver V K 𝕜 (f i) := ⟨h.supp, h.fin⟩

/-- `:e^{-F}: T(:e^F:):` as a double sum. -/
theorem Sums.nprod_apply {h : ExpData M₀ F} {T : Op V K 𝕜} (s : Sums F h T) (n : Mon O) :
    (support fun p : ℕ × ℕ => (nprod (ex (-F) p.1) (T (ex F p.2))).1 n).Finite ∧ (nprod (nexp h.neg) (T (nexp h))).1 n = ∑ᶠ p : ℕ × ℕ, (nprod (ex (-F) p.1) (T (ex F p.2))).1 n := by
  have h1 := SFT.Weyl.LocFinOver.toNorm h.neg.locFin
  have h2 := SFT.Weyl.LocFinOver.toNorm s.loc
  refine ⟨h1.pairs_finite h2 n, ?_⟩
  rw [s.eq]
  exact osum_mul_osum_apply h1 h2 n

/-- **`:e^{-F}: T(:e^F:): = ∑_N (1/N!) ad_F^N(T)(1)`.** -/
theorem Sums.nprod_eq {h : ExpData M₀ F} {T : Op V K 𝕜} (s : Sums F h T) (n : Mon O) :
    (nprod (nexp h.neg) (T (nexp h))).1 n = ∑ᶠ N : ℕ, (((N.factorial : 𝕜)⁻¹) • ((fun T => ad T F)^[N] T) 1).1 n := by
  rw [(s.nprod_apply n).2, finsum_antidiagonal (s.nprod_apply n).1]
  exact finsum_congr fun N => by rw [← sum_ex, coeff_sum_over (D := V.dataHat K)]

theorem R_one : R (1 : V.HatOver K 𝕜) = 1 := LinearMap.ext fun f => mul_one f

/-- **`:e^{-F}:` is the inverse of `:e^F:` for the normally ordered product.** -/
theorem nexp_neg_nprod (h : ExpData M₀ F) : nprod (nexp h.neg) (nexp h) = 1 := HatOver.ext fun n => by
  have h1 := (sums_R h 1).nprod_eq n
  rw [R_one] at h1
  refine h1.trans ((finsum_eq_single _ 0 fun N hN => ?_).trans ?_)
  · obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    have h2 : ad (1 : Op V K 𝕜) F = 0 := by rw [ad, one_mul, mul_one, sub_self]
    have h3 : ∀ N, (fun T => ad T F)^[N] (0 : Op V K 𝕜) = 0 := fun N => by
      induction N with
      | zero => rfl
      | succ N ih => rw [iterate_succ_apply, zero_ad, ih]
    rw [iterate_succ_apply, h2, h3, LinearMap.zero_apply, smul_zero]; rfl
  · rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]; rfl

theorem nexp_nprod_neg (h : ExpData M₀ F) : nprod (nexp h) (nexp h.neg) = 1 := (h.par_nexp.nprod_comm _).trans (nexp_neg_nprod h)

theorem nexp_cancel (h : ExpData M₀ F) (f : V.HatOver K 𝕜) : nprod (nexp h) (nprod (nexp h.neg) f) = f := by rw [← nprod_assoc, nexp_nprod_neg, one_nprod]
theorem nexp_cancel' (h : ExpData M₀ F) (f : V.HatOver K 𝕜) : nprod (nexp h.neg) (nprod (nexp h) f) = f := by rw [← nprod_assoc, nexp_neg_nprod, one_nprod]

/-! ## 4. The operators `T_L` and `T_R` -/

/-- **The operator `T_L`**: in `T_L(f)` every factor `F` is joined to `f`, which stands on the left. It is a linear bijection of the completion. -/
def TL (h : ExpData M₀ F) : V.HatOver K 𝕜 ≃ₗ[𝕜] V.HatOver K 𝕜 :=
  LinearEquiv.ofLinearMap (M (nexp h.neg) ∘ₗ R (nexp h)) (R ↑(nexpUnit h)⁻¹ ∘ₗ M (nexp h))
    (LinearMap.ext fun f => by
      change nprod (nexp h.neg) (nprod (nexp h) f * ↑(nexpUnit h)⁻¹ * nexp h) = f
      rw [mul_assoc, ← nexpUnit_val h, Units.inv_mul, mul_one, nexpUnit_val, nexp_cancel'])
    (LinearMap.ext fun f => by
      change nprod (nexp h) (nprod (nexp h.neg) (f * nexp h)) * ↑(nexpUnit h)⁻¹ = f
      rw [nexp_cancel, ← nexpUnit_val h, mul_assoc, Units.mul_inv, mul_one])

/-- **The operator `T_R`**: in `T_R(g)` every factor `F` is joined to `g`, which stands on the right. -/
def TR (h : ExpData M₀ F) : V.HatOver K 𝕜 ≃ₗ[𝕜] V.HatOver K 𝕜 :=
  LinearEquiv.ofLinearMap (M (nexp h.neg) ∘ₗ L (nexp h)) (L ↑(nexpUnit h)⁻¹ ∘ₗ M (nexp h))
    (LinearMap.ext fun f => by
      change nprod (nexp h.neg) (nexp h * (↑(nexpUnit h)⁻¹ * nprod (nexp h) f)) = f
      rw [← mul_assoc, ← nexpUnit_val h, Units.mul_inv, one_mul, nexpUnit_val, nexp_cancel'])
    (LinearMap.ext fun f => by
      change ↑(nexpUnit h)⁻¹ * nprod (nexp h) (nprod (nexp h.neg) (nexp h * f)) = f
      rw [nexp_cancel, ← nexpUnit_val h, ← mul_assoc, Units.inv_mul, one_mul])

theorem TL_apply (h : ExpData M₀ F) (f : V.HatOver K 𝕜) : TL h f = nprod (nexp h.neg) (L f (nexp h)) := rfl
theorem TR_apply (h : ExpData M₀ F) (g : V.HatOver K 𝕜) : TR h g = nprod (nexp h.neg) (R g (nexp h)) := rfl

/-- **`f :e^F: = :e^F T_L(f):`.** -/
theorem mul_nexp (h : ExpData M₀ F) (f : V.HatOver K 𝕜) : f * nexp h = nprod (nexp h) (TL h f) := (nexp_cancel h _).symm

/-- **`:e^F: g = :e^F T_R(g):`.** -/
theorem nexp_mul (h : ExpData M₀ F) (g : V.HatOver K 𝕜) : nexp h * g = nprod (nexp h) (TR h g) := (nexp_cancel h _).symm

theorem Sums.mem {h : ExpData M₀ F} {T : Op V K 𝕜} (s : Sums F h T) (hT : Cont T) {k : ℤ} (ho : ∀ N, Ord N k T) : nprod (nexp h.neg) (T (nexp h)) ∈ oGe 𝕜 (V.dataHat K) k := fun n hn => by
  rw [s.nprod_eq] at hn
  obtain ⟨N, hN⟩ := not_forall.1 fun h' => hn (finsum_eq_zero_of_forall_eq_zero h')
  have h1 := raise_iterate h.par h.low N hT (ho N) 0 1 ((oHT_zero (𝕜 := 𝕜) (isWeyl_dataHat V K) ▸ oHT_mem_oGe (isWeyl_dataHat V K) le_rfl 0))
  rw [zero_add] at h1
  exact h1 n (right_ne_zero_of_mul hN)

/-- **`T_L` does not lower the powers of `ħ`.** -/
theorem TL_mem_oGe (h : ExpData M₀ F) {k : ℤ} {f : V.HatOver K 𝕜} (hf : f ∈ oGe 𝕜 (V.dataHat K) k) : TL h f ∈ oGe 𝕜 (V.dataHat K) k := (sums_L h f).mem (cont_L f) fun N => ord_L hf N

/-- **`T_R` does not lower the powers of `ħ`.** -/
theorem TR_mem_oGe (h : ExpData M₀ F) {k : ℤ} {g : V.HatOver K 𝕜} (hg : g ∈ oGe 𝕜 (V.dataHat K) k) : TR h g ∈ oGe 𝕜 (V.dataHat K) k := (sums_R h g).mem (cont_R g) fun N => ord_R hg N

/-! ## 5. Letters which do not occur -/

variable {s : Set O}

/-- Letters `q_o` which do not occur in `F` do not occur in `:e^F:`. -/
theorem hasNoQ_nexp (h : ExpData M₀ F) (hs : HasNoQ s F) : HasNoQ s (nexp h) := fun n hn => by
  obtain ⟨k, hk⟩ := not_forall.1 fun h' => hn (finsum_eq_zero_of_forall_eq_zero h')
  have h1 : ∀ k, HasNoQ s (npow F k) := fun k => by
    induction k with
    | zero => exact hasNoQ_one (isWeyl_dataHat V K)
    | succ k ih => rw [npow_succ]; exact hs.nprod ih
  exact h1 k n (right_ne_zero_of_mul hk)

theorem mem_noPartner_iff {f : V.HatOver K 𝕜} : f ∈ noPartner V K 𝕜 s ↔ HasNoQ s f := Iff.rfl

/-- The same for the inverse of `:e^F:`. -/
theorem hasNoQ_nexpUnit_inv (h : ExpData M₀ F) (hs : HasNoQ s F) : HasNoQ s ((nexpUnit h)⁻¹ : (V.HatOver K 𝕜)ˣ).1 :=
  geomUnitOver_inv_mem h.elem h.hasFactors ((hasNoQ_nexp h hs).sub (hasNoQ_one (isWeyl_dataHat V K)))

end HatOver
end SFT.Weyl
