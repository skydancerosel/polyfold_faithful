import GWMemoir.ScSmoothHat

/-!
# Theorem 2.50(2): the loss estimate and the derivative at `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, pp. 51–52.

The depth of Theorem 2.50(2) is at `a = 0`, where `π̂₀ = id`.  The level shift makes `π̂_a - id`
small: on `F_{m+1} ⊂ F_m` it is of order `e^{-(δ_{m+1} - δ_m) R/2}`, `R = φ(|a|)`, because
`π̂_a ξ - ξ` is supported where the weights `e^{δ_m |s|}` and `e^{δ_{m+1}|s|}` differ by that
factor.  With the exponential gluing profile `R = e^{1/|a|} - e` this is `O(|a|²)`.

* `piHatLvl_incl_sub_le` (**the loss estimate**): for every `m` there is `A` with
  `‖π̂_a ξ - ξ‖_{F_m} ≤ A e^{2δ_m} e^{-(δ_{m+1} - δ_m)(R/2 - 1)} ‖ξ‖_{F_{m+1}}` for `ξ ∈ F_{m+1}`,
  all `R ≥ 2` and `ϑ`.
* `decayB_le_sq`: for the exponential gluing profile, `e^{-(δ_{m+1} - δ_m)(R/2 - 1)} ≤ c |a|²`.
* `hasFDerivAt_piHatSc_zero`: at every point `(0, ξ)`, `ξ ∈ F₁`, the map
  `(a, ξ) ↦ π̂_a ξ`, from `ℂ ⊕ F₁` to `F₀`, has the derivative `(b, η) ↦ η`; this is condition (2)
  of Definition 1.1.15 (2021 p. 10) of an sc¹ map at the points `a = 0`
  (`memoir_theorem_2_50_two_deriv_zero`).
-/

open Set Filter Topology MeasureTheory Asymptotics
open scoped ENNReal ContDiff
open Polyfold Polyfold.CylinderSobolev

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. Products of multipliers -/

lemma mulHL_comb {n : ℕ} {d : ℝ} {hd : 0 ≤ d} {f g h : ℝ → ℝ} (hf : Mult n f) (hg : Mult n g)
    (hh : Mult n h) {c : ℝ} (e : ∀ s, f s * g s - c = h s) (u : H n hd) :
    mulHL f hf (mulHL g hg u) - c • u = mulHL h hh u := by
  apply valCLM_injective
  rw [map_sub, map_smul]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (valCLM n hd (mulHL f hf (mulHL g hg u))) (c • valCLM n hd u),
    Lp.coeFn_smul c (valCLM n hd u), val_mulHL f hf (mulHL g hg u), val_mulHL g hg u,
    val_mulHL h hh u] with x h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, h5, ← e x.1, smul_eq_mul]
  ring

/-- The four coefficients of `π̂_a - id`, as functions of `b = β_a(s)`. -/
def A1f (b : ℝ) : ℝ := F3 b * b - 1
def A2f (b : ℝ) : ℝ := F3 b * (1 - b)
def B1f (b : ℝ) : ℝ := F4 b * b
def B2f (b : ℝ) : ℝ := F4 b * (1 - b) - 1

lemma contDiff_A1f : ContDiff ℝ ∞ A1f := (contDiff_F3.mul contDiff_id).sub contDiff_const
lemma contDiff_A2f : ContDiff ℝ ∞ A2f := contDiff_F3.mul (contDiff_const.sub contDiff_id)
lemma contDiff_B1f : ContDiff ℝ ∞ B1f := contDiff_F4.mul contDiff_id
lemma contDiff_B2f : ContDiff ℝ ∞ B2f :=
  (contDiff_F4.mul (contDiff_const.sub contDiff_id)).sub contDiff_const

lemma A1f_one : A1f 1 = 0 := by simp [A1f, F3_one]
lemma A2f_zero : A2f 0 = 0 := by simp [A2f, F3_zero]
lemma A2f_one : A2f 1 = 0 := by simp [A2f]
lemma B1f_zero : B1f 0 = 0 := by simp [B1f]
lemma B1f_one : B1f 1 = 0 := by simp [B1f, F4_one]
lemma B2f_zero : B2f 0 = 0 := by simp [B2f, F4_zero]

/-! ## 2. The weights -/

section Decay

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β) (m : ℕ)

/-- The loss factor `e^{2δ_m} e^{-(δ_{m+1} - δ_m)(R/2 - 1)}`. -/
def decayB (R : ℝ) : ℝ := Real.exp (2 * δ m) * Real.exp (-((δ (m + 1) - δ m) * (R / 2 - 1)))

lemma decayB_pos (R : ℝ) : 0 < decayB δ m R := by unfold decayB; positivity

include hmono in
lemma hΔ : 0 ≤ δ (m + 1) - δ m := sub_nonneg.2 (hmono.monotone (Nat.le_succ m))

include h0 hmono in
lemma wd1 {R s : ℝ} (hs : R / 2 - 1 ≤ |s|) : guE (δ m) s ≤ decayB δ m R * guE (δ (m + 1)) s := by
  have hd := δ_nonneg δ h0 hmono m
  have h1 := mul_nonneg (hΔ δ hmono m) (sub_nonneg.2 hs)
  unfold decayB guE
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith)

include h0 hmono in
lemma wd2 {R s t : ℝ} (hs : |s| ≤ R / 2 + 1) (ht : R / 2 - 1 ≤ |t|) :
    guE (δ m) s ≤ decayB δ m R * guE (δ (m + 1)) t := by
  have hd := δ_nonneg δ h0 hmono m
  have hd1 := δ_nonneg δ h0 hmono (m + 1)
  have h1 := mul_nonneg hd1 (sub_nonneg.2 ht)
  have h2 := mul_nonneg hd (sub_nonneg.2 hs)
  unfold decayB guE
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith)

/-- The generic multiplier estimate with the loss factor. -/
lemma decay_mul {k : ℕ} {d : ℝ} {hd : 0 ≤ d} {ρ ρ' : ℝ → ℝ → ℝ} (hρ : ∀ R, Measurable (ρ R))
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hρ' : ∀ R s, 0 ≤ ρ' R s)
    (hsupp : ∀ R, 2 ≤ R → ∀ i ≤ k, ∀ s,
      iteratedDeriv i (fun s => F (βa β R s)) s = 0 ∨ ρ' R s ≤ decayB δ m R * ρ R s) :
    ∃ K, 0 ≤ K ∧ ∀ R, 2 ≤ R → ∀ w : H k hd,
      guSum (ρ' R) (mulHL _ (multβ hβ R hF k) w) ≤
        ENNReal.ofReal (K * decayB δ m R) * guSum (ρ R) w := by
  obtain ⟨C, hC0, hC⟩ := bound_Fβa hβ hF k
  refine ⟨multK k C, multK_nonneg k hC0, fun R hR w => ?_⟩
  have := guSum_mulHL (hρ R) (multβ hβ R hF k) (by have := decayB_pos δ m R; positivity)
    (multHyp hC0 (decayB_pos δ m R).le (hC R) (hρ' R) (hsupp R hR)) w
  refine this.trans (le_of_eq ?_)
  congr 2
  unfold multK; ring

/-! ## 3. The four pieces of `π̂_a - id` -/

variable {k : ℕ} {hd : 0 ≤ δ m}

include h0 hmono in
lemma decayT1 : ∃ K, 0 ≤ K ∧ ∀ R, 2 ≤ R → ∀ w : H k hd,
    guSum (guE (δ m)) (mulHL _ (multβ hβ R contDiff_A1f k) w) ≤
      ENNReal.ofReal (K * decayB δ m R) * guSum (guE (δ (m + 1))) w :=
  decay_mul δ hβ m (ρ := fun _ => guE (δ (m + 1))) (ρ' := fun _ => guE (δ m))
    (fun _ => measurable_guE _) contDiff_A1f (fun _ s => (guE_pos _ s).le) fun R hR i _ s => by
      rcases lt_or_ge s (R / 2 - 1) with hs | hs
      · exact Or.inl (iteratedDeriv_Fβa_lo hβ A1f_one hs i)
      · exact Or.inr (wd1 δ h0 hmono m (hs.trans (le_abs_self s)))

include h0 hmono in
lemma decayT2 : ∃ K, 0 ≤ K ∧ ∀ R, 2 ≤ R → ∀ ϑ (w : H k hd),
    guSum (guE (δ m)) (mulHL _ (multβ hβ R contDiff_A2f k) (shH R ϑ w)) ≤
      ENNReal.ofReal (K * decayB δ m R) * guSum (guE (δ (m + 1))) w := by
  obtain ⟨K, hK, h⟩ := decay_mul δ hβ m (k := k) (hd := hd)
    (ρ := fun R s => guE (δ (m + 1)) (s - R)) (ρ' := fun _ => guE (δ m))
    (fun R => measurable_guE_sub _ R) contDiff_A2f (fun _ s => (guE_pos _ s).le)
    fun R hR i _ s => by
      rcases lt_or_ge s (R / 2 - 1) with hs | hs
      · exact Or.inl (iteratedDeriv_Fβa_lo hβ A2f_one hs i)
      rcases lt_or_ge (R / 2 + 1) s with hs' | hs'
      · exact Or.inl (iteratedDeriv_Fβa_hi hβ A2f_zero hs' i)
      refine Or.inr (wd2 δ h0 hmono m ?_ ?_)
      · rw [abs_of_nonneg (by linarith)]; exact hs'
      · rw [abs_of_nonpos (by linarith)]; linarith
  refine ⟨K, hK, fun R hR ϑ w => (h R hR _).trans ?_⟩
  exact mul_le_mul_right (guSum_shH (measurable_guE _) (fun s => le_refl _) ϑ w) _

include h0 hmono in
lemma decayT3 : ∃ K, 0 ≤ K ∧ ∀ R, 2 ≤ R → ∀ ϑ (w : H k hd),
    guSum (guE (δ m)) (shH (-R) (-ϑ) (mulHL _ (multβ hβ R contDiff_B1f k) w)) ≤
      ENNReal.ofReal (K * decayB δ m R) * guSum (guE (δ (m + 1))) w := by
  obtain ⟨K, hK, h⟩ := decay_mul δ hβ m (k := k) (hd := hd)
    (ρ := fun _ => guE (δ (m + 1))) (ρ' := fun R s => guE (δ m) (s - R))
    (fun _ => measurable_guE _) contDiff_B1f (fun _ s => (guE_pos _ _).le)
    fun R hR i _ s => by
      rcases lt_or_ge s (R / 2 - 1) with hs | hs
      · exact Or.inl (iteratedDeriv_Fβa_lo hβ B1f_one hs i)
      rcases lt_or_ge (R / 2 + 1) s with hs' | hs'
      · exact Or.inl (iteratedDeriv_Fβa_hi hβ B1f_zero hs' i)
      refine Or.inr (wd2 δ h0 hmono m ?_ ?_)
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; exact hs
  refine ⟨K, hK, fun R hR ϑ w => ?_⟩
  exact (guSum_shH (measurable_guE_sub _ R) (guE_shift _ R) (-ϑ) _).trans (h R hR w)

include h0 hmono in
lemma decayT4 : ∃ K, 0 ≤ K ∧ ∀ R, 2 ≤ R → ∀ ϑ (w : H k hd),
    guSum (guE (δ m)) (shH (-R) (-ϑ) (mulHL _ (multβ hβ R contDiff_B2f k) (shH R ϑ w))) ≤
      ENNReal.ofReal (K * decayB δ m R) * guSum (guE (δ (m + 1))) w := by
  obtain ⟨K, hK, h⟩ := decay_mul δ hβ m (k := k) (hd := hd)
    (ρ := fun R s => guE (δ (m + 1)) (s - R)) (ρ' := fun R s => guE (δ m) (s - R))
    (fun R => measurable_guE_sub _ R) contDiff_B2f (fun _ s => (guE_pos _ _).le)
    fun R hR i _ s => by
      rcases lt_or_ge (R / 2 + 1) s with hs' | hs'
      · exact Or.inl (iteratedDeriv_Fβa_hi hβ B2f_zero hs' i)
      refine Or.inr (wd1 δ h0 hmono m ?_)
      rw [abs_of_nonpos (by linarith)]; linarith
  refine ⟨K, hK, fun R hR ϑ w => ?_⟩
  refine (guSum_shH (measurable_guE_sub _ R) (guE_shift _ R) (-ϑ) _).trans ((h R hR _).trans ?_)
  exact mul_le_mul_right (guSum_shH (measurable_guE _) (fun s => le_refl _) ϑ w) _

/-! ## 4. The loss estimate -/

local notation "ι" => inclH (δ_nonneg δ h0 hmono m) (δ_nonneg δ h0 hmono (m + 1))
  (Nat.le_succ (ℓ + m)) (hmono.monotone (Nat.le_succ m))

/-- The weight `e^{δ_{m+1}|s|}` on the derivatives of order `≤ ℓ + m` of `u ∈ H^{ℓ+m+1,δ_{m+1}}`. -/
lemma guSum_incl_le (u : H (ℓ + (m + 1)) (δ_nonneg δ h0 hmono (m + 1))) :
    guSum (guE (δ (m + 1))) (ι u) ≤
      (Fintype.card (idx (ℓ + m)) : ℝ≥0∞) * ENNReal.ofReal ‖u‖ := by
  calc guSum (guE (δ (m + 1))) (ι u) ≤ ∑ _p : idx (ℓ + m), ENNReal.ofReal ‖u‖ := by
        refine Finset.sum_le_sum fun p _ => ?_
        have e : guDv (guE (δ (m + 1))) (ι u) p = guDv (guE (δ (m + 1))) u (liftIdx p) := by
          unfold guDv
          refine eLpNorm_congr_ae ?_
          filter_upwards [dv_inclH (hmono.monotone (Nat.le_succ m)) u p] with x hx
          rw [hx]
        rw [e, guDv_guE]
        exact ENNReal.ofReal_le_ofReal (norm_wdv_le u _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The loss estimate on representatives. -/
lemma piHat_incl_sub_reps : ∃ A, 0 ≤ A ∧ ∀ R (hR2 : 2 ≤ R) ϑ
    (u v : H (ℓ + (m + 1)) (δ_nonneg δ h0 hmono (m + 1))),
    ‖piHatLvl ℓ δ h0 hmono hβ hR2 ϑ m ((scFHat ℓ δ h0 hmono).incl m
        (qPo ℓ δ h0 hmono (m + 1) u, qNo ℓ δ h0 hmono (m + 1) v)) -
      (scFHat ℓ δ h0 hmono).incl m (qPo ℓ δ h0 hmono (m + 1) u, qNo ℓ δ h0 hmono (m + 1) v)‖ ≤
      A * decayB δ m R * (‖u‖ + ‖v‖) := by
  set hd := δ_nonneg δ h0 hmono m
  obtain ⟨K1, hK1, h1⟩ := decayT1 δ h0 hmono hβ m (k := ℓ + m) (hd := hd)
  obtain ⟨K2, hK2, h2⟩ := decayT2 δ h0 hmono hβ m (k := ℓ + m) (hd := hd)
  obtain ⟨K3, hK3, h3⟩ := decayT3 δ h0 hmono hβ m (k := ℓ + m) (hd := hd)
  obtain ⟨K4, hK4, h4⟩ := decayT4 δ h0 hmono hβ m (k := ℓ + m) (hd := hd)
  set N := Fintype.card (idx (ℓ + m))
  refine ⟨(K1 + K2 + K3 + K4) * N, by positivity, fun R hR2 ϑ u v => ?_⟩
  have hB := decayB_pos δ m R
  set K := K1 + K2 + K3 + K4
  have hincl : (scFHat ℓ δ h0 hmono).incl m
      (qPo ℓ δ h0 hmono (m + 1) u, qNo ℓ δ h0 hmono (m + 1) v) =
      (qPo ℓ δ h0 hmono m (ι u), qNo ℓ δ h0 hmono m (ι v)) := rfl
  rw [hincl, piHatLvl_rep]
  set U := ι u
  set V := ι v
  -- the two components of `π̂_a ξ - ξ`
  have eX : mulHL _ (m3 hβ R (ℓ + m)) (wHat ℓ δ h0 hmono hβ m (R, ϑ) U V) - U =
      mulHL _ (multβ hβ R contDiff_A1f (ℓ + m)) U +
        mulHL _ (multβ hβ R contDiff_A2f (ℓ + m)) (shH R ϑ V) := by
    have e1 := mulHL_comb (m3 hβ R (ℓ + m)) (m1 hβ R (ℓ + m))
      (multβ hβ R contDiff_A1f (ℓ + m)) (c := 1) (fun s => rfl) U
    have e2 := mulHL_comb (m3 hβ R (ℓ + m)) (m2 hβ R (ℓ + m))
      (multβ hβ R contDiff_A2f (ℓ + m)) (c := 0) (fun s => by simp [A2f]) (shH R ϑ V)
    rw [one_smul] at e1
    rw [zero_smul, sub_zero] at e2
    rw [wHat, map_add, ← e1, ← e2]
    abel
  have eY : shH (-R) (-ϑ) (mulHL _ (m4 hβ R (ℓ + m)) (wHat ℓ δ h0 hmono hβ m (R, ϑ) U V)) - V =
      shH (-R) (-ϑ) (mulHL _ (multβ hβ R contDiff_B1f (ℓ + m)) U) +
        shH (-R) (-ϑ) (mulHL _ (multβ hβ R contDiff_B2f (ℓ + m)) (shH R ϑ V)) := by
    have e3 := mulHL_comb (m4 hβ R (ℓ + m)) (m1 hβ R (ℓ + m))
      (multβ hβ R contDiff_B1f (ℓ + m)) (c := 0) (fun s => by simp [B1f]) U
    have e4 := mulHL_comb (m4 hβ R (ℓ + m)) (m2 hβ R (ℓ + m))
      (multβ hβ R contDiff_B2f (ℓ + m)) (c := 1) (fun s => rfl) (shH R ϑ V)
    rw [zero_smul, sub_zero] at e3
    rw [one_smul] at e4
    rw [wHat, map_add, ← e3, ← e4, map_add, map_sub, shH_shH]
    abel
  -- the estimates
  have bnd : ∀ X : H (ℓ + m) hd, ∀ (Y1 Y2 : H (ℓ + m) hd) (L1 L2 : ℝ), 0 ≤ L1 → 0 ≤ L2 →
      L1 ≤ K → L2 ≤ K → X = Y1 + Y2 →
      guSum (guE (δ m)) Y1 ≤ ENNReal.ofReal (L1 * decayB δ m R) * guSum (guE (δ (m + 1))) U →
      guSum (guE (δ m)) Y2 ≤ ENNReal.ofReal (L2 * decayB δ m R) * guSum (guE (δ (m + 1))) V →
      ‖X‖ ≤ K * decayB δ m R * N * (‖u‖ + ‖v‖) := by
    intro X Y1 Y2 L1 L2 hL1 hL2 hL1K hL2K hX hY1 hY2
    have hsum := ofReal_lin (norm_nonneg u) (norm_nonneg v) (by positivity : 0 ≤ L1 * decayB δ m R)
      (by positivity : 0 ≤ L2 * decayB δ m R) (mul_le_mul_of_nonneg_right hL1K hB.le)
      (mul_le_mul_of_nonneg_right hL2K hB.le)
      (guSum_incl_le ℓ δ h0 hmono m u) (guSum_incl_le ℓ δ h0 hmono m v)
    have := (ofReal_norm_le_guSum X).trans (hX ▸ (guSum_add (measurable_guE _) Y1 Y2).trans
      ((add_le_add hY1 hY2).trans hsum))
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
  have hX := bnd _ _ _ K1 K2 hK1 hK2 (by linarith) (by linarith) eX (h1 R hR2 U) (h2 R hR2 ϑ V)
  have hY := bnd _ _ _ K3 K4 hK3 hK4 (by linarith) (by linarith) eY (h3 R hR2 ϑ U)
    (h4 R hR2 ϑ V)
  rw [show ∀ z : (scFHat ℓ δ h0 hmono) m, ‖z‖ = max ‖z.1‖ ‖z.2‖ from fun _ => rfl]
  refine max_le ?_ ?_
  · change ‖qPo ℓ δ h0 hmono m (mulHL _ (m3 hβ R (ℓ + m)) (wHat ℓ δ h0 hmono hβ m (R, ϑ) U V)) -
      qPo ℓ δ h0 hmono m U‖ ≤ _
    rw [← map_sub]
    refine (Submodule.Quotient.norm_mk_le _ _).trans (hX.trans (le_of_eq ?_)); ring
  · change ‖qNo ℓ δ h0 hmono m (shH (-R) (-ϑ) (mulHL _ (m4 hβ R (ℓ + m))
      (wHat ℓ δ h0 hmono hβ m (R, ϑ) U V))) - qNo ℓ δ h0 hmono m V‖ ≤ _
    rw [← map_sub]
    refine (Submodule.Quotient.norm_mk_le _ _).trans (hY.trans (le_of_eq ?_)); ring

/-- **The loss estimate**: `‖π̂_a ξ - ξ‖_{F_m} ≤ A e^{2δ_m} e^{-(δ_{m+1} - δ_m)(R/2 - 1)} ‖ξ‖_{F_{m+1}}`
for `ξ ∈ F_{m+1}`, uniformly in `R ≥ 2` and `ϑ`. -/
theorem piHatLvl_incl_sub_le : ∃ A, 0 ≤ A ∧ ∀ R (hR2 : 2 ≤ R) ϑ (ξ : (scFHat ℓ δ h0 hmono) (m + 1)),
    ‖piHatLvl ℓ δ h0 hmono hβ hR2 ϑ m ((scFHat ℓ δ h0 hmono).incl m ξ) -
      (scFHat ℓ δ h0 hmono).incl m ξ‖ ≤ A * decayB δ m R * ‖ξ‖ := by
  obtain ⟨A, hA, h⟩ := piHat_incl_sub_reps ℓ δ h0 hmono hβ m
  refine ⟨2 * A, by positivity, fun R hR2 ϑ ξ => ?_⟩
  have hB := decayB_pos δ m R
  obtain ⟨p, q⟩ := ξ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η := ε / (2 * (A * decayB δ m R + 1))
  have hη : 0 < η := by positivity
  obtain ⟨u, hu, hu'⟩ := Submodule.Quotient.norm_mk_lt p hη
  obtain ⟨v, hv, hv'⟩ := Submodule.Quotient.norm_mk_lt q hη
  have hu'' : ‖(u : H (ℓ + (m + 1)) (δ_nonneg δ h0 hmono (m + 1)))‖ < ‖p‖ + η := hu'
  have hv'' : ‖(v : H (ℓ + (m + 1)) (δ_nonneg δ h0 hmono (m + 1)))‖ < ‖q‖ + η := hv'
  have hn : ‖((p, q) : (scFHat ℓ δ h0 hmono) (m + 1))‖ = max ‖p‖ ‖q‖ := rfl
  have hpq : ‖p‖ + ‖q‖ ≤ 2 * ‖((p, q) : (scFHat ℓ δ h0 hmono) (m + 1))‖ := by
    rw [hn]; linarith [le_max_left ‖p‖ ‖q‖, le_max_right ‖p‖ ‖q‖]
  have := h R hR2 ϑ u v
  have e : ((qPo ℓ δ h0 hmono (m + 1) u, qNo ℓ δ h0 hmono (m + 1) v) :
      (scFHat ℓ δ h0 hmono) (m + 1)) = (p, q) := Prod.ext hu hv
  rw [e] at this
  refine this.trans ?_
  have hAB : 0 ≤ A * decayB δ m R := by positivity
  have h2η : A * decayB δ m R * (2 * η) ≤ ε := by
    have e2 : A * decayB δ m R * (2 * η) = ε * (A * decayB δ m R / (A * decayB δ m R + 1)) := by
      simp only [η]; field_simp
    rw [e2]
    have : A * decayB δ m R / (A * decayB δ m R + 1) ≤ 1 :=
      (div_le_one (by linarith)).2 (by linarith)
    nlinarith
  calc A * decayB δ m R * (‖u‖ + ‖v‖) ≤ A * decayB δ m R * (‖p‖ + ‖q‖ + 2 * η) :=
        mul_le_mul_of_nonneg_left (by linarith) hAB
    _ = A * decayB δ m R * (‖p‖ + ‖q‖) + A * decayB δ m R * (2 * η) := by ring
    _ ≤ A * decayB δ m R * (2 * ‖((p, q) : (scFHat ℓ δ h0 hmono) (m + 1))‖) + ε :=
        add_le_add (mul_le_mul_of_nonneg_left hpq hAB) h2η
    _ = 2 * A * decayB δ m R * ‖((p, q) : (scFHat ℓ δ h0 hmono) (m + 1))‖ + ε := by ring

end Decay

/-! ## 5. The exponential gluing profile -/

/-- For the exponential profile `R = e^{1/|a|} - e`, the loss factor is `O(|a|²)`. -/
lemma decayB_le_sq (δ : ℕ → ℝ) (hmono : StrictMono δ) (m : ℕ) :
    ∃ c, 0 ≤ c ∧ ∀ a : ℂ, a ≠ 0 → decayB δ m (glLength a) ≤ c * ‖a‖ ^ 2 := by
  set Δ := δ (m + 1) - δ m
  have hΔ : 0 < Δ := sub_pos.2 (hmono (Nat.lt_succ_self m))
  refine ⟨Real.exp (2 * δ m) * Real.exp (Δ * (Real.exp 1 / 2 + 1)) * (4 / Δ), by positivity,
    fun a ha => ?_⟩
  have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha
  set t := ‖a‖⁻¹
  have ht : 0 < t := inv_pos.2 hpos
  have hq := Real.quadratic_le_exp_of_nonneg ht.le
  have het : t ^ 2 / 2 ≤ Real.exp t := by nlinarith
  set y := Δ * Real.exp t / 2
  have hy : 0 < y := by positivity
  have hexp : Real.exp (-y) ≤ 1 / y := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hy (by linarith [Real.add_one_le_exp y])
  have e1 : decayB δ m (glLength a) =
      Real.exp (2 * δ m) * Real.exp (Δ * (Real.exp 1 / 2 + 1)) * Real.exp (-y) := by
    unfold decayB glLength expProfile
    simp only [y, t, Δ, ← Real.exp_add]
    congr 1; ring
  rw [e1]
  have h2 : 1 / y ≤ 4 / Δ * ‖a‖ ^ 2 := by
    have : ‖a‖ ^ 2 = 1 / t ^ 2 := by simp [t]
    rw [this, div_le_iff₀ hy]
    rw [show 4 / Δ * (1 / t ^ 2) * y = 2 * Real.exp t / t ^ 2 by
      simp only [y]; field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    linarith
  calc Real.exp (2 * δ m) * Real.exp (Δ * (Real.exp 1 / 2 + 1)) * Real.exp (-y)
      ≤ Real.exp (2 * δ m) * Real.exp (Δ * (Real.exp 1 / 2 + 1)) * (4 / Δ * ‖a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hexp.trans h2) (by positivity)
    _ = _ := by ring

/-! ## 6. The derivative at `a = 0` -/

section Deriv

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The derivative of `(a, ξ) ↦ π̂_a ξ` at `a = 0`** (from level `1` to level `0`): at `(0, ξ)`,
`ξ ∈ F₁`, the map `ℂ × F₁ → F₀` is differentiable with derivative `(b, η) ↦ η`. -/
theorem hasFDerivAt_piHatSc_zero (ξ : (scFHat ℓ δ h0 hmono) 1) :
    HasFDerivAt (piHatSc ℓ δ h0 hmono hβ ∘ ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)).toBase 1)
      ((ContinuousLinearMap.snd ℝ ℂ ((scFHat ℓ δ h0 hmono) 0)).comp (((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)).toBase 1))
      ((0 : ℂ), ξ) := by
  obtain ⟨A, hA, hdec⟩ := piHatLvl_incl_sub_le ℓ δ h0 hmono hβ 0
  obtain ⟨c, hc, hsq⟩ := decayB_le_sq δ hmono 0
  have hT : ∀ x : ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)) 1, ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)).toBase 1 x = ((x.1, (scFHat ℓ δ h0 hmono).incl 0 x.2) : ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)) 0) := fun x => by
    rw [ScBanach.prod_toBase, ScBanach.const_toBase]; rfl
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine IsLittleO.of_bound fun ε hε => ?_
  set r := ε / (A * c * (‖ξ‖ + 1) + 1)
  have hr : 0 < r := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)) 1) (lt_min one_pos hr)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ < 1 := hh.trans_le (min_le_left _ _)
  have hhr : ‖h‖ < r := hh.trans_le (min_le_right _ _)
  obtain ⟨b, η⟩ := h
  have hb : ‖b‖ ≤ ‖((b, η) : ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)) 1)‖ :=
    le_max_left _ _
  have hη : ‖η‖ ≤ ‖((b, η) : ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)) 1)‖ :=
    le_max_right _ _
  have e : (piHatSc ℓ δ h0 hmono hβ ∘ ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)).toBase 1) (((0 : ℂ), ξ) + (b, η)) -
      (piHatSc ℓ δ h0 hmono hβ ∘ ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)).toBase 1) ((0 : ℂ), ξ) -
      ((ContinuousLinearMap.snd ℝ ℂ ((scFHat ℓ δ h0 hmono) 0)).comp (((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)).toBase 1)) (b, η) =
      piHatSc ℓ δ h0 hmono hβ (b, (scFHat ℓ δ h0 hmono).incl 0 (ξ + η)) - (scFHat ℓ δ h0 hmono).incl 0 (ξ + η) := by
    simp only [Function.comp, ContinuousLinearMap.comp_apply, hT, Prod.mk_add_mk, zero_add,
      ContinuousLinearMap.coe_snd', piHatSc_zero, map_add]
    abel
  rw [e]
  unfold piHatSc
  split_ifs with hc'
  · have h1 := hdec _ (two_le_glLength hc'.1 hc'.2) (glTwist b) (ξ + η)
    have h2 := hsq b hc'.1
    have h3 : ‖ξ + η‖ ≤ ‖ξ‖ + 1 := (norm_add_le _ _).trans (by linarith)
    refine h1.trans ?_
    calc A * decayB δ 0 (glLength b) * ‖ξ + η‖ ≤ A * (c * ‖b‖ ^ 2) * (‖ξ‖ + 1) := by
          gcongr
      _ = ‖b‖ * (A * c * (‖ξ‖ + 1) * ‖b‖) := by ring
      _ ≤ ‖b‖ * ε := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hbr : ‖b‖ < r := hb.trans_lt hhr
          have : A * c * (‖ξ‖ + 1) * ‖b‖ ≤ A * c * (‖ξ‖ + 1) * r :=
            mul_le_mul_of_nonneg_left hbr.le (by positivity)
          refine this.trans ?_
          simp only [r]
          rw [mul_div_assoc']
          exact (div_le_iff₀ (by positivity)).2 (by nlinarith)
      _ ≤ ε * ‖((b, η) : ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)) 1)‖ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hb hε.le
  · simp only [sub_self, norm_zero]; positivity

/-- **Theorem 2.50(2) at `a = 0`, condition (2) of Definition 1.1.15** (2021 p. 10): for every
`ξ ∈ F₁`, the map `π̂ : ℂ ⊕ F → F` is differentiable at `(0, ξ)` from level `1` to level `0`,
within `U₁` (`U = B_{1/2} ⊕ F`), with the derivative `(b, η) ↦ η`; for `ℓ = 2`. -/
theorem memoir_theorem_2_50_two_deriv_zero (ξ : (scFHat 2 δ h0 hmono) 1) :
    HasFDerivWithinAt
      (piHatSc 2 δ h0 hmono hβ ∘ ((ScBanach.const ℂ).prod (scFHat 2 δ h0 hmono)).toBase 1)
      ((ContinuousLinearMap.snd ℝ ℂ ((scFHat 2 δ h0 hmono) 0)).comp
        (((ScBanach.const ℂ).prod (scFHat 2 δ h0 hmono)).toBase 1))
      (((ScBanach.const ℂ).prod (scFHat 2 δ h0 hmono)).lvlSet {p | ‖p.1‖ < 1 / 2} 1)
      ((0 : ℂ), ξ) :=
  (hasFDerivAt_piHatSc_zero 2 δ h0 hmono hβ ξ).hasFDerivWithinAt

end Deriv

end GWMemoir.Neck
