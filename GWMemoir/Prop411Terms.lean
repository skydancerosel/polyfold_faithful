import GWMemoir.Prop411Ident

/-!
# Proposition 4.11: the extra terms of `D^a_s` and `C^a_s` as order-zero terms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.5 (pp. 160–164).

On representatives `(c, u, v)`, the extra terms `Φ̂_a⁻¹([β_a'(u - τv)], 0)` of `D^a_s` and
`Φ̂_a⁻¹(0, β_a'(u + τv) - 2c'β_a')` of `C^a_s` are sums of order-zero terms
`L ∘ τ_{α(c)} ∘ P ∘ τ_{γ(c)} ∘ R` (`Term0K`), `c = (R(a), ϑ(a))`, of the kind used for `K_a`
(`GWMemoir.gkTerm`): `P` is multiplication by `F(β_0)β_0'` or a rank-one map
`u ↦ (∫ u κ) F(β_0)β_0'` with `κ` one of the two kernels of the circle average `[·]_0`,
`F ∈ {F₃, F₄}` (the multipliers of `Φ̂_a⁻¹`).

* `p411_stK_AB`, `p411_stK_AC`, `p411_stK_DB`, `p411_stK_DC`: the multiplication terms are
  `F(β_a)β_a' ·`, conjugated by the shifts.
* `p411_trH_eq`: `[u]_σ` through the two kernels.
* `p411_tDs`, `p411_tCs`: the four, resp. twelve, terms.
-/

open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. The two new kinds of shifts -/

lemma p411_halfShift_AA : HalfShift lA lA := fun c hc => by
  rw [lA_apply]; simp only [abs_div, abs_two, abs_of_nonneg hc]; simp

lemma p411_halfShift_DA : HalfShift lD lA := fun c hc => by
  rw [lD_apply, lA_apply]; simp only [abs_neg, abs_div, abs_two, abs_of_nonneg hc]; simp

lemma p411_per_AA (M : MidK) : StK.Per ⟨M, lA, lA⟩ := by
  intro c j n d hd x
  simp only [stK, ContinuousLinearMap.comp_apply, lA_apply]

lemma p411_per_DA (M : MidK) : StK.Per ⟨M, lD, lA⟩ := by
  intro c j n d hd x
  simp only [stK, ContinuousLinearMap.comp_apply, lD_apply, lA_apply, neg_add,
    ← Int.cast_neg, shH_int]

/-! ## 2. The values of the terms -/

section Val

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {n : ℕ} {d : ℝ}
  {hd : 0 ≤ d}

include hβ hF in
lemma p411_mulHL_kq (R : ℝ) (w : H n hd) :
    mulHL (kq β R F) (mult_kq hβ hF n) w =
      shH (R / 2) 0 (mulHL (kq β 0 F) (mult_kq hβ hF n) (shH (-(R / 2)) 0 w)) := by
  rw [mulHL_eq_conj (mult_kq hβ hF n) (mult_kq hβ hF n) (R / 2) (fun s => kq_shift R F s), neg_zero]

include hβ hF in
lemma p411_stK_AB (c : ℝ × ℝ) (w : H n hd) :
    stK (gkMul hβ hF) lA lB n hd c w = mulHL (kq β c.1 F) (mult_kq hβ hF n) w := by
  rw [p411_mulHL_kq hβ hF]
  simp only [stK, ContinuousLinearMap.comp_apply, lA_apply, lB_apply]
  rfl

include hβ hF in
lemma p411_stK_AC (c : ℝ × ℝ) (w : H n hd) :
    stK (gkMul hβ hF) lA lC n hd c w = mulHL (kq β c.1 F) (mult_kq hβ hF n) (shH c.1 c.2 w) := by
  rw [p411_mulHL_kq hβ hF, shH_comp_shH]
  simp only [stK, ContinuousLinearMap.comp_apply, lA_apply, lC_apply]
  rw [shH_congr (by ring : -(c.1 / 2) + c.1 = c.1 / 2) (by ring : (0 : ℝ) + c.2 = c.2)]
  rfl

include hβ hF in
lemma p411_stK_DB (c : ℝ × ℝ) (w : H n hd) :
    stK (gkMul hβ hF) lD lB n hd c w =
      shH (-c.1) (-c.2) (mulHL (kq β c.1 F) (mult_kq hβ hF n) w) := by
  rw [p411_mulHL_kq hβ hF, shH_comp_shH]
  simp only [stK, ContinuousLinearMap.comp_apply, lD_apply, lB_apply]
  rw [shH_congr (by ring : -c.1 + c.1 / 2 = -(c.1 / 2)) (by ring : -c.2 + 0 = -c.2)]
  rfl

include hβ hF in
lemma p411_stK_DC (c : ℝ × ℝ) (w : H n hd) :
    stK (gkMul hβ hF) lD lC n hd c w =
      shH (-c.1) (-c.2) (mulHL (kq β c.1 F) (mult_kq hβ hF n) (shH c.1 c.2 w)) := by
  rw [p411_mulHL_kq hβ hF, shH_comp_shH, shH_comp_shH]
  simp only [stK, ContinuousLinearMap.comp_apply, lD_apply, lC_apply]
  rw [shH_congr (by ring : -c.1 + c.1 / 2 = -(c.1 / 2)) (by ring : -c.2 + 0 = -c.2),
    shH_congr (by ring : -(c.1 / 2) + c.1 = c.1 / 2) (by ring : (0 : ℝ) + c.2 = c.2)]
  rfl

include hβ hF in
lemma p411_stK_rk1 (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (c : ℝ × ℝ) (w : H n hd) :
    stK (gkRk1 hβ hF) α γ n hd c w =
      pairing gkK1 memLp_gkK1 (valCLM n hd (shH (γ c).1 (γ c).2 w)) •
        shH (α c).1 (α c).2 (toH n hd (isTest_kq (R := 0) hβ hF)) := by
  simp only [stK, ContinuousLinearMap.comp_apply]
  rfl

include hβ hF in
lemma p411_stK_rk2 (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (c : ℝ × ℝ) (w : H n hd) :
    stK (gkRk2 hβ hF) α γ n hd c w =
      pairing gkK2 memLp_gkK2 (valCLM n hd (shH (γ c).1 (γ c).2 w)) •
        shH (α c).1 (α c).2 (toH n hd (isTest_kq (R := 0) hβ hF)) := by
  simp only [stK, ContinuousLinearMap.comp_apply]
  rfl

include hβ hF in
/-- `F(β_a) · (β_a' w) = (F(β_a)β_a') w`. -/
lemma p411_mul_dβ (R : ℝ) (w : H n hd) :
    mulHL (fun s => F (βa β R s)) (multβ hβ R hF n) (mulHL (dβa β R) (p411_mdβ hβ R n) w) =
      mulHL (kq β R F) (mult_kq hβ hF n) w := by
  rw [p411_mulHL_mulHL _ _ (mult_kq hβ hF n)]
  rfl

include hβ hF in
/-- `F(β_a) β_a' = τ_{R/2}(F(β_0)β_0')` in `H`. -/
lemma p411_mul_toH (R : ℝ) :
    mulHL (fun s => F (βa β R s)) (multβ hβ R hF n) (toH n hd (p411_isTest_dβa hβ R)) =
      shH (R / 2) 0 (toH n hd (isTest_kq (R := 0) hβ hF)) := by
  rw [mulHL_toH, ← toH_kq_shift hβ hF R]
  rfl

end Val

/-! ## 3. The circle average through the two kernels, on level `m` -/

section Tr

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (m : ℕ)

local notation "hdm" m => δ_nonneg δ h0 hmono m

/-- `∂_s` through `dsZ` on level `m`. -/
lemma p411_dv_dsZ (u : H (3 + m) (hdm m)) :
    dvCLM (3 + m) (hdm m) (p10 (hm3 m)) u =
      valCLM (2 + m) (hdm m) (p411_d3 δ h0 hmono m false u) := by
  apply Lp.ext
  filter_upwards [coeFn_dvCLM (p10 (hm3 m)) u,
    GWMemoir.coeFn_dsH (inclH (hdm m) (hdm m)
      (le_of_eq (by omega : 2 + m + 1 = 2 + 1 + m)) le_rfl u)] with x h1 h2
  rw [h1]
  exact h2.symm


/-- **`[u]_σ` through the kernels of `[·]_0`.** -/
lemma p411_trH_eq (σ : ℝ) (u : H (3 + m) (hdm m)) :
    trH (hm3 m) σ u =
      pairing gkK1 memLp_gkK1 (valCLM (2 + m) (hdm m) (shH (-σ) 0 (p411_d3 δ h0 hmono m false u))) +
        pairing gkK2 memLp_gkK2 (valCLM (3 + m) (hdm m) (shH (-σ) 0 u)) := by
  rw [trH_shift, neg_zero, ← p411_dZ3_shH, ← p411_dv_dsZ]
  rfl

end Tr

/-! ## 4. Sums of four order-zero families -/

section Sum4

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X Y : ScBanach}

/-- `a ↦ t₁(a) + t₂(a) + t₃(a) + t₄(a)`. -/
def p411_sum4 (t₁ t₂ t₃ t₄ : Term0K δ h0 hmono X Y) (a : ℂ) : ScOperator X Y :=
  fam0K t₁ a + fam0K t₂ a + fam0K t₃ a + fam0K t₄ a

lemma isScFam_p411_sum4 (t₁ t₂ t₃ t₄ : Term0K δ h0 hmono X Y) (n : ℕ) :
    IsScFam n ℂ X Y (ballπ (ContinuousLinearMap.id ℝ ℂ)) (p411_sum4 t₁ t₂ t₃ t₄) :=
  (((isScFam_fam0K t₁ n).add (isScFam_fam0K t₂ n)).add (isScFam_fam0K t₃ n)).add
    (isScFam_fam0K t₄ n)

lemma p411_sum4_unif (t₁ t₂ t₃ t₄ : Term0K δ h0 hmono X Y) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ a (x : X m), ‖p411_sum4 t₁ t₂ t₃ t₄ a m x‖ ≤ C * ‖x‖ := by
  obtain ⟨C₁, h₁, b₁⟩ := fam0K_unif t₁ m
  obtain ⟨C₂, h₂, b₂⟩ := fam0K_unif t₂ m
  obtain ⟨C₃, h₃, b₃⟩ := fam0K_unif t₃ m
  obtain ⟨C₄, h₄, b₄⟩ := fam0K_unif t₄ m
  refine ⟨C₁ + C₂ + C₃ + C₄, by positivity, fun a x => ?_⟩
  simp only [p411_sum4, ScOperator.add_apply]
  calc _ ≤ ‖fam0K t₁ a m x‖ + ‖fam0K t₂ a m x‖ + ‖fam0K t₃ a m x‖ + ‖fam0K t₄ a m x‖ :=
        norm_add₄_le
    _ ≤ C₁ * ‖x‖ + C₂ * ‖x‖ + C₃ * ‖x‖ + C₄ * ‖x‖ := by gcongr <;> simp_all
    _ = _ := by ring

lemma p411_sum4_of_not (t₁ t₂ t₃ t₄ : Term0K δ h0 hmono X Y) {a : ℂ} (ha : a ∉ omgA) (m : ℕ)
    (x : X m) : p411_sum4 t₁ t₂ t₃ t₄ a m x = 0 := by
  simp only [p411_sum4, ScOperator.add_apply, fam0K_of_not _ ha, add_zero]

end Sum4

/-! ## 5. The terms -/

section Fam

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "Er" => Glue249.Erep δ h0 hmono
local notation "Fh" => scFHat 2 δ h0 hmono

/-- `(c, u, v) ↦ u ∈ H^{2+m}`. -/
abbrev p411_RU2 : ScOperator Er (Zs δ h0 hmono 2) :=
  (gkInclSc δ h0 hmono).comp (Glue249.prU δ h0 hmono)
/-- `(c, u, v) ↦ v ∈ H^{2+m}`. -/
abbrev p411_RV2 : ScOperator Er (Zs δ h0 hmono 2) :=
  (gkInclSc δ h0 hmono).comp (Glue249.prV δ h0 hmono)
/-- `(c, u, v) ↦ ∂_s u`. -/
abbrev p411_RUd : ScOperator Er (Zs δ h0 hmono 2) :=
  (dsZ δ h0 hmono 2).comp (Glue249.prU δ h0 hmono)
/-- `(c, u, v) ↦ ∂_s v`. -/
abbrev p411_RVd : ScOperator Er (Zs δ h0 hmono 2) :=
  (dsZ δ h0 hmono 2).comp (Glue249.prV δ h0 hmono)
/-- `w ↦ ([w], 0)` from `H^{3+m}`. -/
abbrev p411_LP3 : ScOperator (Zs δ h0 hmono 3) Fh := (ePo 2 δ h0 hmono).comp (gkInclSc δ h0 hmono)
/-- `w ↦ (0, [w])` from `H^{3+m}`. -/
abbrev p411_LN3 : ScOperator (Zs δ h0 hmono 3) Fh := (eNo 2 δ h0 hmono).comp (gkInclSc δ h0 hmono)

/-- The four terms of `Φ̂_a⁻¹([β_a'(u - τv)], 0)`: `([F₃(β_a)β_a'(u - τv)], [τ⁻¹F₄(β_a)β_a'(u - τv)])`. -/
def p411_tDs : Fin 4 → Term0K δ h0 hmono Er Fh
  | 0 => mkT0 δ h0 hmono (gkMul hβ contDiff_F3) (loc_gkMul _ _) lA lB halfShift_AB (per_AB _) 2
      (ePo 2 δ h0 hmono) (p411_RU2 δ h0 hmono)
  | 1 => mkT0 δ h0 hmono (gkMul hβ contDiff_F3) (loc_gkMul _ _) lA lC halfShift_AC (per_AC _) 2
      (smulSc (-1) (ePo 2 δ h0 hmono)) (p411_RV2 δ h0 hmono)
  | 2 => mkT0 δ h0 hmono (gkMul hβ contDiff_F4) (loc_gkMul _ _) lD lB halfShift_DB (per_DB _) 2
      (eNo 2 δ h0 hmono) (p411_RU2 δ h0 hmono)
  | 3 => mkT0 δ h0 hmono (gkMul hβ contDiff_F4) (loc_gkMul _ _) lD lC halfShift_DC (per_DC _) 2
      (smulSc (-1) (eNo 2 δ h0 hmono)) (p411_RV2 δ h0 hmono)

/-- The four multiplication terms of `Φ̂_a⁻¹(0, β_a'(u + τv))`:
`(-[F₄(β_a)β_a'(u + τv)], [τ⁻¹F₃(β_a)β_a'(u + τv)])`. -/
def p411_tCm : Fin 4 → Term0K δ h0 hmono Er Fh
  | 0 => mkT0 δ h0 hmono (gkMul hβ contDiff_F4) (loc_gkMul _ _) lA lB halfShift_AB (per_AB _) 2
      (smulSc (-1) (ePo 2 δ h0 hmono)) (p411_RU2 δ h0 hmono)
  | 1 => mkT0 δ h0 hmono (gkMul hβ contDiff_F4) (loc_gkMul _ _) lA lC halfShift_AC (per_AC _) 2
      (smulSc (-1) (ePo 2 δ h0 hmono)) (p411_RV2 δ h0 hmono)
  | 2 => mkT0 δ h0 hmono (gkMul hβ contDiff_F3) (loc_gkMul _ _) lD lB halfShift_DB (per_DB _) 2
      (eNo 2 δ h0 hmono) (p411_RU2 δ h0 hmono)
  | 3 => mkT0 δ h0 hmono (gkMul hβ contDiff_F3) (loc_gkMul _ _) lD lC halfShift_DC (per_DC _) 2
      (eNo 2 δ h0 hmono) (p411_RV2 δ h0 hmono)

/-- The four rank-one terms of `-Φ̂_a⁻¹(0, 2c'β_a')` on the side `ℝ⁺`:
`2c'[F₄(β_a)β_a']`, `2c' = [u]_{R/2} + [v]_{-R/2}`. -/
def p411_tCP : Fin 4 → Term0K δ h0 hmono Er Fh
  | 0 => mkT0 δ h0 hmono (gkRk1 hβ contDiff_F4) (loc_gkRk1 _ _) lA lB halfShift_AB (per_AB _) 2
      (ePo 2 δ h0 hmono) (p411_RUd δ h0 hmono)
  | 1 => mkT0 δ h0 hmono (gkRk2 hβ contDiff_F4) (loc_gkRk2 _ _) lA lB halfShift_AB (per_AB _) 3
      (p411_LP3 δ h0 hmono) (Glue249.prU δ h0 hmono)
  | 2 => mkT0 δ h0 hmono (gkRk1 hβ contDiff_F4) (loc_gkRk1 _ _) lA lA p411_halfShift_AA
      (p411_per_AA _) 2 (ePo 2 δ h0 hmono) (p411_RVd δ h0 hmono)
  | 3 => mkT0 δ h0 hmono (gkRk2 hβ contDiff_F4) (loc_gkRk2 _ _) lA lA p411_halfShift_AA
      (p411_per_AA _) 3 (p411_LP3 δ h0 hmono) (Glue249.prV δ h0 hmono)

/-- The four rank-one terms of `-Φ̂_a⁻¹(0, 2c'β_a')` on the side `ℝ⁻`:
`-2c'[τ⁻¹F₃(β_a)β_a']`. -/
def p411_tCN : Fin 4 → Term0K δ h0 hmono Er Fh
  | 0 => mkT0 δ h0 hmono (gkRk1 hβ contDiff_F3) (loc_gkRk1 _ _) lD lB halfShift_DB (per_DB _) 2
      (smulSc (-1) (eNo 2 δ h0 hmono)) (p411_RUd δ h0 hmono)
  | 1 => mkT0 δ h0 hmono (gkRk2 hβ contDiff_F3) (loc_gkRk2 _ _) lD lB halfShift_DB (per_DB _) 3
      (smulSc (-1) (p411_LN3 δ h0 hmono)) (Glue249.prU δ h0 hmono)
  | 2 => mkT0 δ h0 hmono (gkRk1 hβ contDiff_F3) (loc_gkRk1 _ _) lD lA p411_halfShift_DA
      (p411_per_DA _) 2 (smulSc (-1) (eNo 2 δ h0 hmono)) (p411_RVd δ h0 hmono)
  | 3 => mkT0 δ h0 hmono (gkRk2 hβ contDiff_F3) (loc_gkRk2 _ _) lD lA p411_halfShift_DA
      (p411_per_DA _) 3 (smulSc (-1) (p411_LN3 δ h0 hmono)) (Glue249.prV δ h0 hmono)

/-- The extra-term family of `D_s`. -/
abbrev p411_XDs : ℂ → ScOperator Er Fh :=
  p411_sum4 (p411_tDs δ h0 hmono hβ 0) (p411_tDs δ h0 hmono hβ 1) (p411_tDs δ h0 hmono hβ 2)
    (p411_tDs δ h0 hmono hβ 3)

/-- The extra-term family of `C_s`. -/
def p411_XCs (a : ℂ) : ScOperator Er Fh :=
  p411_sum4 (p411_tCm δ h0 hmono hβ 0) (p411_tCm δ h0 hmono hβ 1) (p411_tCm δ h0 hmono hβ 2)
      (p411_tCm δ h0 hmono hβ 3) a +
    p411_sum4 (p411_tCP δ h0 hmono hβ 0) (p411_tCP δ h0 hmono hβ 1) (p411_tCP δ h0 hmono hβ 2)
      (p411_tCP δ h0 hmono hβ 3) a +
    p411_sum4 (p411_tCN δ h0 hmono hβ 0) (p411_tCN δ h0 hmono hβ 1) (p411_tCN δ h0 hmono hβ 2)
      (p411_tCN δ h0 hmono hβ 3) a

end Fam

end GWMemoir.Neck
