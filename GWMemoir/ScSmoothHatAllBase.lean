import GWMemoir.ScSmoothHatAllTermD

/-!
# The derivative of `a ↦ π̂_a` as a sum of sixteen terms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, Theorem 2.50,
p. 52.

On representatives `ξ = ([u], [v])`, `π̂_c ξ - ξ` is the sum of four terms
`τ_{α c} ∘ F(β) ∘ τ_{γ c}` (`repHat_eq_add`), with the data `sA1, sA2, sB1, sB2`.  For `a ≠ 0` the
derivative `∂_a π̂_a ξ` (`piHatDa`) is `repHatD u v (c(a)) ∘ (dR, dϑ)(a)`, and each of its four
parts expands into four terms of the class `termFam` (`bTerms`), one level down.

* `qSc`: the quotient map `(u, v) ↦ ([u], [v])`, `H^{ℓ+m,δ_m} ⊕ H^{ℓ+m,δ_m} → F_m`, an
  sc-operator, surjective on every level.
* `hatD16`: the sixteen terms, a family `ℂ × ℂ → (H ⊕ H)¹ → F`.
* `piHatDa_eq_hatD16`: `∂_a π̂_a ([u], [v]) b = hatD16 (a, b) (u, v)` for `0 < |a| < 1/2`.
* `isScFam_hatD16`: the sixteen terms are in the class `IsScFam n` for every `n`.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev Asymptotics MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. The four terms of `π̂_c - 1` -/

section Data

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- `F₃(β) · β - 1` with `τ_{(R/2, 0)}`, `τ_{(-R/2, 0)}`. -/
def sA1 : StD := ⟨A1f, contDiff_A1f, lA, lB⟩
/-- `F₃(β) · (1 - β)` with `τ_{(R/2, 0)}`, `τ_{(R/2, ϑ)}`. -/
def sA2 : StD := ⟨A2f, contDiff_A2f, lA, lC⟩
/-- `F₄(β) · β` with `τ_{(-R/2, -ϑ)}`, `τ_{(-R/2, 0)}`. -/
def sB1 : StD := ⟨B1f, contDiff_B1f, lD, lB⟩
/-- `F₄(β) · (1 - β) - 1` with `τ_{(-R/2, -ϑ)}`, `τ_{(R/2, ϑ)}`. -/
def sB2 : StD := ⟨B2f, contDiff_B2f, lD, lC⟩

lemma per_sA1 : sA1.Per hβ := by
  intro c j n d hd x
  simp only [sA1, stH, ContinuousLinearMap.comp_apply, lA_apply, lB_apply]

lemma per_sA2 : sA2.Per hβ := by
  intro c j n d hd x
  simp only [sA2, stH, ContinuousLinearMap.comp_apply, lA_apply, lC_apply, shH_int]

lemma per_sB1 : sB1.Per hβ := by
  intro c j n d hd x
  simp only [sB1, stH, ContinuousLinearMap.comp_apply, lD_apply, lB_apply, neg_add,
    ← Int.cast_neg, shH_int]

lemma per_sB2 : sB2.Per hβ := by
  intro c j n d hd x
  simp only [sB2, stH, ContinuousLinearMap.comp_apply, lD_apply, lC_apply, neg_add,
    ← Int.cast_neg, shH_int]

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

lemma dec_sA1 : sA1.Dec δ h0 hmono hβ := fun m k => decayN1 δ h0 hmono hβ m k
lemma dec_sA2 : sA2.Dec δ h0 hmono hβ := fun m k => decayN2 δ h0 hmono hβ m k
lemma dec_sB1 : sB1.Dec δ h0 hmono hβ := fun m k => decayN3 δ h0 hmono hβ m k
lemma dec_sB2 : sB2.Dec δ h0 hmono hβ := fun m k => decayN4 δ h0 hmono hβ m k

end Data

/-! ## 2. The quotient map and the embeddings -/

section Quot

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "Fh" => scFHat ℓ δ h0 hmono
local notation "Cyl" => scCylOff ℓ δ h0 hmono

/-- The representatives `H^{ℓ+m,δ_m} ⊕ H^{ℓ+m,δ_m}`. -/
abbrev Xr : ScBanach := (scCylOff ℓ δ h0 hmono).prod (scCylOff ℓ δ h0 hmono)

/-- `u ↦ [u] ∈ H^{ℓ+m,δ_m}(ℝ⁺ × S¹)`. -/
def qPoSc : ScOperator (Cyl) (scHalfPosOff ℓ δ h0 hmono) where
  lvl m := qPo ℓ δ h0 hmono m
  incl_comm _ _ := rfl

/-- `v ↦ [v] ∈ H^{ℓ+m,δ_m}(ℝ⁻ × S¹)`. -/
def qNoSc : ScOperator (Cyl) (scHalfNegOff ℓ δ h0 hmono) where
  lvl m := qNo ℓ δ h0 hmono m
  incl_comm _ _ := rfl

/-- `(u, v) ↦ ([u], [v])`. -/
def qSc : ScOperator (Xr ℓ δ h0 hmono) (Fh) where
  lvl m := (qPo ℓ δ h0 hmono m).prodMap (qNo ℓ δ h0 hmono m)
  incl_comm _ _ := rfl

lemma qSc_surjective (m : ℕ) : Function.Surjective (qSc ℓ δ h0 hmono m) := by
  rintro ⟨p, q⟩
  obtain ⟨u, rfl⟩ : ∃ u, qPo ℓ δ h0 hmono m u = p := Submodule.mkQ_surjective _ p
  obtain ⟨v, rfl⟩ : ∃ v, qNo ℓ δ h0 hmono m v = q := Submodule.mkQ_surjective _ q
  exact ⟨(u, v), rfl⟩

/-- `w ↦ ([w], 0)`. -/
def ePo : ScOperator (Cyl) (Fh) := (inlSc _ _).comp (qPoSc ℓ δ h0 hmono)

/-- `w ↦ (0, [w])`. -/
def eNo : ScOperator (Cyl) (Fh) := (inrSc _ _).comp (qNoSc ℓ δ h0 hmono)

end Quot

/-! ## 3. The four terms of the derivative of one part -/

section BTerms

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "Fh" => scFHat ℓ δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m

/-- The parameter `a` of `(a, b)`. -/
abbrev πa : ℂ × ℂ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)

/-- The coefficient `-φ(dR(a) b, dϑ(a) b)`. -/
abbrev cfB (φ : ℝ × ℝ →L[ℝ] ℝ) : ℂ × ℂ → ℝ := cfD (ContinuousLinearMap.id ℝ ℂ) (fun _ => 1) φ

/-- **The derivative of the part `L ∘ S(c(a)) ∘ P`**: the four terms
`-(α e)ᵢ L ∂ᵢ S P'` and `-(γ e)ᵢ L S ∂ᵢ P''`, `e = (dR, dϑ)(a) b`. -/
def bTerms (s : StD) (hs : s.Dec δ h0 hmono hβ) (hp : s.Per hβ)
    (Lb : ScOperator (Zs δ h0 hmono ℓ) (Fh)) (Pb : ScOperator (Xr ℓ δ h0 hmono) (Zs δ h0 hmono ℓ))
    (q : ℂ × ℂ) : ScOperator (Xr ℓ δ h0 hmono).shift (Fh) :=
  termFam πa (cfB ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp s.α))
      (⟨s, hs, hp, ℓ + 1, Lb.comp (dsZ δ h0 hmono ℓ), (cstSc δ h0 hmono ℓ).comp Pb.shift⟩ :
        TermD δ h0 hmono hβ _ _) q +
    termFam πa (cfB ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp s.α))
      (⟨s, hs, hp, ℓ + 1, Lb.comp (dtZ δ h0 hmono ℓ), (cstSc δ h0 hmono ℓ).comp Pb.shift⟩ :
        TermD δ h0 hmono hβ _ _) q +
    termFam πa (cfB ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp s.γ))
      (⟨s, hs, hp, ℓ, Lb, (dsW δ h0 hmono ℓ).comp Pb.shift⟩ : TermD δ h0 hmono hβ _ _) q +
    termFam πa (cfB ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp s.γ))
      (⟨s, hs, hp, ℓ, Lb, (dtW δ h0 hmono ℓ).comp Pb.shift⟩ : TermD δ h0 hmono hβ _ _) q

variable {ℓ δ h0 hmono hβ}

lemma coef_cfB (n : ℕ) (φ : ℝ × ℝ →L[ℝ] ℝ) : Coef n (ℂ × ℂ) πa (cfB φ) :=
  ((((Coef.const n (ContinuousLinearMap.id ℝ ℂ) 1).comp_clm (ContinuousLinearMap.fst ℝ ℂ ℂ)
    rfl).mul (coef_glD_lin n (ContinuousLinearMap.id ℝ ℂ) φ)).neg)

lemma ballπ_πa : ballπ πa = ballπ (ContinuousLinearMap.id ℝ ℂ) ×ˢ univ :=
  ballπ_fst (ContinuousLinearMap.id ℝ ℂ)

theorem isScFam_bTerms (n : ℕ) (s : StD) (hs : s.Dec δ h0 hmono hβ) (hp : s.Per hβ)
    (Lb : ScOperator (Zs δ h0 hmono ℓ) (Fh)) (Pb : ScOperator (Xr ℓ δ h0 hmono) (Zs δ h0 hmono ℓ)) :
    IsScFam n (ℂ × ℂ) (Xr ℓ δ h0 hmono).shift (Fh) (ballπ πa) (bTerms ℓ δ h0 hmono hβ s hs hp Lb Pb) :=
  (((isScFam_termFam n πa _ (coef_cfB n _)).add (isScFam_termFam n πa _ (coef_cfB n _))).add
    (isScFam_termFam n πa _ (coef_cfB n _))).add (isScFam_termFam n πa _ (coef_cfB n _))

lemma bTerms_apply₀ (s : StD) (hs : s.Dec δ h0 hmono hβ) (hp : s.Per hβ)
    (Lb : ScOperator (Zs δ h0 hmono ℓ) (Fh)) (Pb : ScOperator (Xr ℓ δ h0 hmono) (Zs δ h0 hmono ℓ))
    {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (b : ℂ) (m : ℕ) (x : (Xr ℓ δ h0 hmono) (m + 1)) :
    bTerms ℓ δ h0 hmono hβ s hs hp Lb Pb (a, b) m x =
      cfB ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp s.α) (a, b) • Lb m (dsZ δ h0 hmono ℓ m
        (stH hβ s.hF s.α s.γ (ℓ + 1 + m) (hdm m) (cc a) (jSc δ h0 hmono (ℓ + 1) m
          (cstSc δ h0 hmono ℓ m (Pb (m + 1) x))))) +
      cfB ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp s.α) (a, b) • Lb m (dtZ δ h0 hmono ℓ m
        (stH hβ s.hF s.α s.γ (ℓ + 1 + m) (hdm m) (cc a) (jSc δ h0 hmono (ℓ + 1) m
          (cstSc δ h0 hmono ℓ m (Pb (m + 1) x))))) +
      cfB ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp s.γ) (a, b) • Lb m
        (stH hβ s.hF s.α s.γ (ℓ + m) (hdm m) (cc a) (jSc δ h0 hmono ℓ m
          (dsW δ h0 hmono ℓ m (Pb (m + 1) x)))) +
      cfB ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp s.γ) (a, b) • Lb m
        (stH hβ s.hF s.α s.γ (ℓ + m) (hdm m) (cc a) (jSc δ h0 hmono ℓ m
          (dtW δ h0 hmono ℓ m (Pb (m + 1) x)))) := by
  have hq : ((a, b) : ℂ × ℂ) ∈ omg πa := ⟨ha, ha'⟩
  rw [bTerms, ScOperator.add_apply, ScOperator.add_apply, ScOperator.add_apply,
    termFam_of_mem _ hq, termFam_of_mem _ hq, termFam_of_mem _ hq, termFam_of_mem _ hq]
  rfl

/-- **The four terms sum to the derivative of the part.** -/
theorem bTerms_apply (s : StD) (hs : s.Dec δ h0 hmono hβ) (hp : s.Per hβ)
    (Lb : ScOperator (Zs δ h0 hmono ℓ) (Fh)) (Pb : ScOperator (Xr ℓ δ h0 hmono) (Zs δ h0 hmono ℓ))
    {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (b : ℂ) (m : ℕ) (x : (Xr ℓ δ h0 hmono) (m + 1)) :
    bTerms ℓ δ h0 hmono hβ s hs hp Lb Pb (a, b) m x =
      Lb m (dStH hβ s.hF s.α s.γ (cc a) (inclW ℓ δ h0 hmono m (Pb (m + 1) x)) (glD a b)) := by
  rw [bTerms_apply₀ s hs hp Lb Pb ha ha' b m x,
    dsZ_stH hβ s ℓ m (cc a) (jSc δ h0 hmono (ℓ + 1) m (cstSc δ h0 hmono ℓ m (Pb (m + 1) x)))
      (inclW ℓ δ h0 hmono m (Pb (m + 1) x)) rfl,
    dtZ_stH hβ s ℓ m (cc a) (jSc δ h0 hmono (ℓ + 1) m (cstSc δ h0 hmono ℓ m (Pb (m + 1) x)))
      (inclW ℓ δ h0 hmono m (Pb (m + 1) x)) rfl,
    jSc_dsW ℓ m (Pb (m + 1) x) (inclW ℓ δ h0 hmono m (Pb (m + 1) x)) rfl,
    jSc_dtW ℓ m (Pb (m + 1) x) (inclW ℓ δ h0 hmono m (Pb (m + 1) x)) rfl, dStH_apply]
  erw [map_neg (Lb m), map_add (Lb m), map_add (Lb m), map_add (Lb m), map_smul (Lb m),
    map_smul (Lb m), map_smul (Lb m), map_smul (Lb m)]
  simp only [cfB, cfD, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', one_mul]
  module

end BTerms

/-! ## 4. The sixteen terms -/

section Sixteen

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "Fh" => scFHat ℓ δ h0 hmono
local notation "Cyl" => scCylOff ℓ δ h0 hmono

/-- **The sixteen terms of `∂_a π̂_a`**, on representatives. -/
def hatD16 (q : ℂ × ℂ) : ScOperator (Xr ℓ δ h0 hmono).shift (Fh) :=
  bTerms ℓ δ h0 hmono hβ sA1 (dec_sA1 hβ δ h0 hmono) (per_sA1 hβ) (ePo ℓ δ h0 hmono)
      (fstSc (Cyl) (Cyl)) q +
    bTerms ℓ δ h0 hmono hβ sA2 (dec_sA2 hβ δ h0 hmono) (per_sA2 hβ) (ePo ℓ δ h0 hmono)
      (sndSc (Cyl) (Cyl)) q +
    bTerms ℓ δ h0 hmono hβ sB1 (dec_sB1 hβ δ h0 hmono) (per_sB1 hβ) (eNo ℓ δ h0 hmono)
      (fstSc (Cyl) (Cyl)) q +
    bTerms ℓ δ h0 hmono hβ sB2 (dec_sB2 hβ δ h0 hmono) (per_sB2 hβ) (eNo ℓ δ h0 hmono)
      (sndSc (Cyl) (Cyl)) q

theorem isScFam_hatD16 (n : ℕ) :
    IsScFam n (ℂ × ℂ) (Xr ℓ δ h0 hmono).shift (Fh)
      (ballπ (ContinuousLinearMap.id ℝ ℂ) ×ˢ univ) (hatD16 ℓ δ h0 hmono hβ) := by
  rw [← ballπ_πa]
  exact (((isScFam_bTerms n _ _ _ _ _).add (isScFam_bTerms n _ _ _ _ _)).add
    (isScFam_bTerms n _ _ _ _ _)).add (isScFam_bTerms n _ _ _ _ _)

lemma hatD16_of_not {q : ℂ × ℂ} (hq : ¬ (q.1 ≠ 0 ∧ ‖q.1‖ < 1 / 2)) (m : ℕ)
    (x : (Xr ℓ δ h0 hmono).shift m) : hatD16 ℓ δ h0 hmono hβ q m x = 0 := by
  have hq' : q ∉ omg πa := hq
  rw [hatD16]
  simp only [bTerms]
  repeat rw [ScOperator.add_apply]
  repeat rw [termFam_of_not _ hq']
  simp only [add_zero]

/-- **`∂_a π̂_a ξ` is the sum of the sixteen terms**, for `0 < |a| < 1/2`. -/
theorem piHatDa_eq_hatD16 {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (b : ℂ) (m : ℕ)
    (x : (Xr ℓ δ h0 hmono) (m + 1)) :
    piHatDa ℓ δ h0 hmono hβ m a (qSc ℓ δ h0 hmono (m + 1) x) b =
      hatD16 ℓ δ h0 hmono hβ (a, b) m x := by
  obtain ⟨θ₀, hθk₀, hθ₀⟩ := exists_twist_lift_deriv ha
  obtain ⟨j, hj⟩ := hθk₀ a ha
  set θ : ℂ → ℝ := fun z => θ₀ z + j with hθdef
  have hθk : ∀ z : ℂ, z ≠ 0 → ∃ k : ℤ, glTwist z = θ z + k := fun z hz => by
    obtain ⟨k, hk⟩ := hθk₀ z hz
    exact ⟨k - j, by rw [hk, hθdef]; push_cast; ring⟩
  have hθ : HasFDerivAt θ (glTwistD a) a := hθ₀.self_of_nhds.add_const _
  have hcc : cc a = (glLength a, θ a) := Prod.ext rfl hj
  have e1 : ∀ X1 X2 X3 X4 : H (ℓ + m) (δ_nonneg δ h0 hmono m),
      ((qPo ℓ δ h0 hmono m (X1 + X2), qNo ℓ δ h0 hmono m (X3 + X4)) : (Fh) m) =
        ePo ℓ δ h0 hmono m X1 + ePo ℓ δ h0 hmono m X2 + eNo ℓ δ h0 hmono m X3 +
          eNo ℓ δ h0 hmono m X4 := fun X1 X2 X3 X4 => by
    refine Prod.ext ?_ ?_
    · show qPo ℓ δ h0 hmono m (X1 + X2) =
        qPo ℓ δ h0 hmono m X1 + qPo ℓ δ h0 hmono m X2 + 0 + 0
      rw [map_add, add_zero, add_zero]
    · show qNo ℓ δ h0 hmono m (X3 + X4) =
        0 + 0 + qNo ℓ δ h0 hmono m X3 + qNo ℓ δ h0 hmono m X4
      rw [map_add, zero_add, zero_add]
  change piHatDa ℓ δ h0 hmono hβ m a (qPo ℓ δ h0 hmono (m + 1) x.1,
    qNo ℓ δ h0 hmono (m + 1) x.2) b = _
  rw [piHatDa_eq ℓ δ h0 hmono hβ m hθk ha ha' hθ x.1 x.2, hatD16, ScOperator.add_apply,
    ScOperator.add_apply, ScOperator.add_apply, bTerms_apply _ _ _ _ _ ha ha' b m,
    bTerms_apply _ _ _ _ _ ha ha' b m, bTerms_apply _ _ _ _ _ ha ha' b m,
    bTerms_apply _ _ _ _ _ ha ha' b m, hcc]
  exact e1 _ _ _ _

end Sixteen

end GWMemoir.Neck
