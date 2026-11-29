import GWMemoir.GlueKScSmoothConj
import GWMemoir.GlueThetaReduction

/-!
# The terms of `K_a` on the node pair, and their families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116).

By `GWMemoir.glKP_conj` and `GWMemoir.glKN_conj`, the node pair `(ξ⁺, ξ⁻)` of `K_a η`, coordinate
`k`, is a sum of twelve terms `L ∘ τ_{α(c)} ∘ P ∘ τ_{γ(c)} ∘ R`, `c = (R(a), ϑ(a))`:
* `P` is multiplication by `F(β_0)β_0'` (`gkMul`) or a rank-one map `u ↦ (∫ u κ) F(β_0)β_0'`
  with `κ` one of the two kernels of the circle average `[·]_0` (`gkRk1`, `gkRk2`);
* `R` is the neck block `r⁺ = w_{jx,k}`, the reflected block `r⁻(-s,-t)` with `r⁻ = w_{jy,k}`
  (`gkNeckSc`, `gkReflSc`), or their `s`-derivatives;
* `α = lA` for `ξ⁺` and `α = lD` for `ξ⁻` (`ξ⁻ = τ_{-R,-ϑ}(τξ⁻)`), `γ = lB` for `r⁺` and
  `γ = lC` for `r⁻`.
All the middle operators are localized (`GWMemoir.Neck.MidK.Loc`), so every term is an order-zero
term (`Term0K`) and its family is in the class (`isScFam_fam0K`); so is their sum `gkFam k`.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev Asymptotics MeasureTheory
open scoped ContDiff ENNReal Manifold

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. The middle operators -/

section Mid

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)

include hβ in
lemma kq_zero_eq_zero {s : ℝ} (hs : 2 < |s|) : kq β 0 F s = 0 :=
  kq_eq_zero hβ fun h => by
    simp only [zero_div, zero_sub, zero_add, mem_Icc] at h
    linarith [abs_le.2 h]

/-- The first kernel of `[·]_0`: `ρ` on `[-1, 0] × S¹`. -/
abbrev gkK1 : ℝ × ℝ → ℝ := trK 0 fun s => trCut (s - 0)

/-- The second kernel of `[·]_0`: `ρ'` on `[-1, 0] × S¹`. -/
abbrev gkK2 : ℝ × ℝ → ℝ := trK 0 fun s => deriv trCut (s - 0)

lemma memLp_gkK1 : MemLp gkK1 2 cyl :=
  memLp_trK 0 (contDiff_trCut.continuous.comp (continuous_sub_right 0))

lemma memLp_gkK2 : MemLp gkK2 2 cyl :=
  memLp_trK 0 (continuous_deriv_trCut.comp (continuous_sub_right 0))

lemma trK_zero_far {f : ℝ → ℝ} {x : ℝ × ℝ} (hx : 2 < |x.1|) : trK 0 f x = 0 := by
  rw [trK, Set.indicator_apply, if_neg]
  intro h
  simp only [zero_sub, mem_Icc] at h
  have := abs_le.2 (⟨by linarith [h.1], by linarith [h.2]⟩ : -2 ≤ x.1 ∧ x.1 ≤ 2)
  linarith

include hβ hF in
/-- Multiplication by `F(β_0)β_0'`. -/
def gkMul : MidK := mulMidK (kq β 0 F) fun n => mult_kq hβ hF n

include hβ hF in
lemma loc_gkMul : (gkMul hβ hF).Loc :=
  loc_mulMidK _ fun s hs => kq_zero_eq_zero hβ (by linarith)

include hβ hF in
/-- `u ↦ (∫ u ρ) F(β_0)β_0'`. -/
def gkRk1 : MidK := rkMidK gkK1 memLp_gkK1 (isTest_kq (R := 0) hβ hF)

include hβ hF in
/-- `u ↦ (∫ u ρ') F(β_0)β_0'`. -/
def gkRk2 : MidK := rkMidK gkK2 memLp_gkK2 (isTest_kq (R := 0) hβ hF)

include hβ hF in
lemma loc_gkRk1 : (gkRk1 hβ hF).Loc :=
  loc_rkMidK memLp_gkK1 (fun _ hx => trK_zero_far hx) _ fun _ hx => kq_zero_eq_zero hβ hx

include hβ hF in
lemma loc_gkRk2 : (gkRk2 hβ hF).Loc :=
  loc_rkMidK memLp_gkK2 (fun _ hx => trK_zero_far hx) _ fun _ hx => kq_zero_eq_zero hβ hx

end Mid

/-! ## 2. Building order-zero terms -/

section Mk

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {X Y : ScBanach}

/-- An order-zero term from a localized middle operator and shifts of length `R/2`. -/
def mkT0 (M : MidK) (hM : M.Loc) (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (hαγ : HalfShift α γ)
    (hper : StK.Per ⟨M, α, γ⟩) (k : ℕ) (L : ScOperator (Zs δ h0 hmono k) Y)
    (R : ScOperator X (Zs δ h0 hmono k)) : Term0K δ h0 hmono X Y :=
  ⟨⟨M, α, γ⟩, dec_of_loc δ h0 hmono hM hαγ, unif_of_loc δ h0 hmono hM hαγ, hper, k, L, R⟩

/-- `u ↦ u(-s, -t)` on `Zs k`. -/
def gkReflSc (k : ℕ) : ScOperator (Zs δ h0 hmono k) (Zs δ h0 hmono k) :=
  ofValSc (fun _ => reflH 0 0) fun _ x y h => by rw [valCLM_reflH, valCLM_reflH, h]

/-- `H^{3+m,δ_m} → H^{2+m,δ_m}`. -/
def gkInclSc : ScOperator (Zs δ h0 hmono 3) (Zs δ h0 hmono 2) :=
  ofValSc (fun m => inclH (δ_nonneg δ h0 hmono m) (δ_nonneg δ h0 hmono m) (by omega) le_rfl)
    fun _ _ _ h => h

end Mk

end GWMemoir.Neck

/-! ## 3. The twelve terms of coordinate `k` -/

namespace GWMemoir

open Neck (βa F3 F4 IsCutoff shH reflH mulHL trH kq stdCutoff isCutoff_stdCutoff Zs mkT0
  gkMul gkRk1 gkRk2 loc_gkMul loc_gkRk1 loc_gkRk2 gkReflSc gkInclSc lA lB lC lD Term0K fam0K
  halfShift_AB halfShift_AC halfShift_DB halfShift_DC per_AB per_AC per_DB per_DC ePo eNo dsZ
  smulSc)

section Terms

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  (k : Fin (Module.finrank ℝ E))

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "Fh" => Neck.scFHat 2 δ h0 hmono

/-- The neck block `(j, k)` as an sc-operator `secScN → Zs 3`. -/
def gkNeckSc (jk : Fin A.nn × Fin (Module.finrank ℝ E)) : ScOperator SE (Zs δ h0 hmono 3) where
  lvl m := (neckWL δ h0 hmono m jk).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL
  incl_comm _ _ := rfl

/-- `r⁺ = w_{jx,k}`. -/
abbrev gkRx : ScOperator SE (Zs δ h0 hmono 3) :=
  gkNeckSc J hsm G δ h0 hmono hA hδ hδ0 hG (glNodeX A, k)

/-- `r⁻(-s, -t)`, `r⁻ = w_{jy,k}`. -/
abbrev gkRy : ScOperator SE (Zs δ h0 hmono 3) :=
  (gkReflSc δ h0 hmono 3).comp (gkNeckSc J hsm G δ h0 hmono hA hδ hδ0 hG (glNodeY A, k))

/-- `∂_s r⁺`. -/
abbrev gkRdx : ScOperator SE (Zs δ h0 hmono 2) :=
  (dsZ δ h0 hmono 2).comp (gkRx J hsm G δ h0 hmono hA hδ hδ0 hG k)

/-- `∂_s (r⁻(-s, -t))`. -/
abbrev gkRdy : ScOperator SE (Zs δ h0 hmono 2) :=
  (dsZ δ h0 hmono 2).comp (gkRy J hsm G δ h0 hmono hA hδ hδ0 hG k)

/-- `w ↦ ([w], 0)` from `Zs 3`. -/
abbrev gkLx3 : ScOperator (Zs δ h0 hmono 3) Fh := (ePo 2 δ h0 hmono).comp (gkInclSc δ h0 hmono)

/-- `w ↦ (0, [w])` from `Zs 3`. -/
abbrev gkLy3 : ScOperator (Zs δ h0 hmono 3) Fh := (eNo 2 δ h0 hmono).comp (gkInclSc δ h0 hmono)

/-- `w ↦ ½([w], 0)` from `Zs 2`. -/
abbrev gkLx2 : ScOperator (Zs δ h0 hmono 2) Fh := smulSc (1 / 2) (ePo 2 δ h0 hmono)

/-- `w ↦ ½(0, [w])` from `Zs 2`. -/
abbrev gkLy2 : ScOperator (Zs δ h0 hmono 2) Fh := smulSc (1 / 2) (eNo 2 δ h0 hmono)

/-- `w ↦ ½([w], 0)` from `Zs 3`. -/
abbrev gkLx3h : ScOperator (Zs δ h0 hmono 3) Fh := smulSc (1 / 2) (gkLx3 δ h0 hmono)

/-- `w ↦ ½(0, [w])` from `Zs 3`. -/
abbrev gkLy3h : ScOperator (Zs δ h0 hmono 3) Fh := smulSc (1 / 2) (gkLy3 δ h0 hmono)

local notation "hβs" => isCutoff_stdCutoff

/-- The twelve terms: `(side, piece)`, side `0` for `ξ⁺`, `1` for `ξ⁻`. -/
def gkTerm : Fin 2 × Fin 6 → Term0K δ h0 hmono SE Fh
  | (0, 0) => mkT0 δ h0 hmono (gkMul hβs Neck.contDiff_kG1) (loc_gkMul _ _) lA lB halfShift_AB
      (per_AB _) 3 (gkLx3 δ h0 hmono) (gkRx J hsm G δ h0 hmono hA hδ hδ0 hG k)
  | (0, 1) => mkT0 δ h0 hmono (gkMul hβs Neck.contDiff_kG2) (loc_gkMul _ _) lA lC halfShift_AC
      (per_AC _) 3 (gkLx3 δ h0 hmono) (gkRy J hsm G δ h0 hmono hA hδ hδ0 hG k)
  | (0, 2) => mkT0 δ h0 hmono (gkRk1 hβs Neck.contDiff_F4) (loc_gkRk1 _ _) lA lB halfShift_AB
      (per_AB _) 2 (gkLx2 δ h0 hmono) (gkRdx J hsm G δ h0 hmono hA hδ hδ0 hG k)
  | (0, 3) => mkT0 δ h0 hmono (gkRk2 hβs Neck.contDiff_F4) (loc_gkRk2 _ _) lA lB halfShift_AB
      (per_AB _) 3 (gkLx3h δ h0 hmono) (gkRx J hsm G δ h0 hmono hA hδ hδ0 hG k)
  | (0, 4) => mkT0 δ h0 hmono (gkRk1 hβs Neck.contDiff_F4) (loc_gkRk1 _ _) lA lC halfShift_AC
      (per_AC _) 2 (gkLx2 δ h0 hmono) (gkRdy J hsm G δ h0 hmono hA hδ hδ0 hG k)
  | (0, 5) => mkT0 δ h0 hmono (gkRk2 hβs Neck.contDiff_F4) (loc_gkRk2 _ _) lA lC halfShift_AC
      (per_AC _) 3 (gkLx3h δ h0 hmono) (gkRy J hsm G δ h0 hmono hA hδ hδ0 hG k)
  | (1, 0) => mkT0 δ h0 hmono (gkMul hβs Neck.contDiff_kG4) (loc_gkMul _ _) lD lB halfShift_DB
      (per_DB _) 3 (gkLy3 δ h0 hmono) (gkRx J hsm G δ h0 hmono hA hδ hδ0 hG k)
  | (1, 1) => mkT0 δ h0 hmono (gkMul hβs Neck.contDiff_kG1) (loc_gkMul _ _) lD lC halfShift_DC
      (per_DC _) 3 (gkLy3 δ h0 hmono) (gkRy J hsm G δ h0 hmono hA hδ hδ0 hG k)
  | (1, 2) => mkT0 δ h0 hmono (gkRk1 hβs Neck.contDiff_kG6) (loc_gkRk1 _ _) lD lB halfShift_DB
      (per_DB _) 2 (gkLy2 δ h0 hmono) (gkRdx J hsm G δ h0 hmono hA hδ hδ0 hG k)
  | (1, 3) => mkT0 δ h0 hmono (gkRk2 hβs Neck.contDiff_kG6) (loc_gkRk2 _ _) lD lB halfShift_DB
      (per_DB _) 3 (gkLy3h δ h0 hmono) (gkRx J hsm G δ h0 hmono hA hδ hδ0 hG k)
  | (1, 4) => mkT0 δ h0 hmono (gkRk1 hβs Neck.contDiff_kG6) (loc_gkRk1 _ _) lD lC halfShift_DC
      (per_DC _) 2 (gkLy2 δ h0 hmono) (gkRdy J hsm G δ h0 hmono hA hδ hδ0 hG k)
  | (1, 5) => mkT0 δ h0 hmono (gkRk2 hβs Neck.contDiff_kG6) (loc_gkRk2 _ _) lD lC halfShift_DC
      (per_DC _) 3 (gkLy3h δ h0 hmono) (gkRy J hsm G δ h0 hmono hA hδ hδ0 hG k)

local notation "tm" i => fam0K (gkTerm J hsm G δ h0 hmono hA hδ hδ0 hG k i)

/-- The sum of the six families of one side. -/
def gkSide (e : Fin 2) (a : ℂ) : ScOperator SE Fh :=
  (tm (e, 0)) a + (tm (e, 1)) a + (tm (e, 2)) a + (tm (e, 3)) a + (tm (e, 4)) a + (tm (e, 5)) a

/-- **The family of coordinate `k`**: `a ↦ L_k ∘ ∑_i t_i(c(a))` (`L_k` the reinsertion). -/
def gkFam (a : ℂ) : ScOperator SE (fibScN J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  (glReinsOp J hsm G δ h0 hmono hA hδ hδ0 hG k).comp
    ((gkSide J hsm G δ h0 hmono hA hδ hδ0 hG k 0 a + gkSide J hsm G δ h0 hmono hA hδ hδ0 hG k 1 a).comp
      (ScOperator.id SE))

open Neck (ballπ isScFam_fam0K) in
/-- **The families of coordinate `k` are in the class.** -/
theorem isScFam_gkFam (n : ℕ) :
    Neck.IsScFam n ℂ SE (fibScN J hsm G δ h0 hmono hA hδ hδ0 hG)
      (ballπ (ContinuousLinearMap.id ℝ ℂ)) (gkFam J hsm G δ h0 hmono hA hδ hδ0 hG k) := by
  have hs : ∀ e, Neck.IsScFam n ℂ SE Fh (ballπ (ContinuousLinearMap.id ℝ ℂ))
      (gkSide J hsm G δ h0 hmono hA hδ hδ0 hG k e) := fun e =>
    (((((isScFam_fam0K _ n).add (isScFam_fam0K _ n)).add (isScFam_fam0K _ n)).add
      (isScFam_fam0K _ n)).add (isScFam_fam0K _ n)).add (isScFam_fam0K _ n)
  exact ((hs 0).add (hs 1)).sandwich _ _

end Terms

end GWMemoir
