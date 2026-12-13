import GWMemoir.NTGlueSmFam

/-!
# The sc-smoothness of the `β_a'` terms at a node pair on any nodal surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116) and
Proposition 4.11 (p. 106), at a constant map `u ≡ q` from a nodal surface `Xs`, on the data
`P : NTSmNode J A δ h0 hmono` at a node pair.  The argument is that of `GWMemoir.GlueKScSmoothConj`,
`GlueKScSmoothTerms`, `GlueKScSmoothModel`, `GlueKScSmoothSum`, `GlueKScSmoothB` and
`GlueKScSmoothMain` with the sections and the fibre of `Xs`:

* `ntSmGlKP_conj`, `ntSmGlKN_conj`: on the node pair `K_a` is a sum of conjugates
  `τ_{α(R,ϑ)} ∘ P ∘ τ_{γ(R,ϑ)}` with `P` independent of `a`;
* `ntSmGkFam k`: the family `a ↦ L_k ∘ ∑_i t_i(c(a))` of coordinate `k`, in the class of
  `GWMemoir.ScSmoothHatAllFam` (`ntSmIsScFam_gkFam`); `ntSmGlueKBase_eq_sum`:
  `K_a η = ∑_k ntSmGkFam k a η` on `{|a| < a₀}`;
* `ntSmContinuous_glKL`, `ntSmIsSc0_glueKMap`: `(a, η) ↦ K_a η ∈ F¹` is sc⁰ on `0 < |a| < a₀`;
* **`ntSmGlueKScSmooth_std`**: `NTSmGlueKScSmooth` holds.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Set Filter Topology Polyfold Polyfold.CylinderSobolev Asymptotics MeasureTheory
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace GWMemoir

open Neck (βa F3 F4 IsCutoff shH reflH mulHL trH kq stdCutoff isCutoff_stdCutoff Zs mkT0
  gkMul gkRk1 gkRk2 loc_gkMul loc_gkRk1 loc_gkRk2 gkReflSc gkInclSc lA lB lC lD Term0K fam0K
  halfShift_AB halfShift_AC halfShift_DB halfShift_DC per_AB per_AC per_DB per_DC ePo eNo dsZ
  smulSc stK gkK1 gkK2 memLp_gkK1 memLp_gkK2 shLp val_stK_mul val_stK_rk dvCLM_dsZ dvCLM_shH
  omgA cc qPo qNo glLength glTwist)
section Kernel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) (jx jy : Fin A.nn) (n : ℕ)
  (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n)

/-- Multiplication by `F(β_0)β_0'`, `H^{3+n,δ_n} → H^{3+n,δ_{n+1}}`. -/
abbrev ntSmGlMulW0 (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    H (3 + n) (Neck.δ_nonneg δ h0 hmono n) →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  ntMulW δ h0 hmono hβ 0 n F hF

/-- `F(β_0)β_0'` in `H^{3+n,δ_{n+1}}`. -/
abbrev ntSmGlTestW0 (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    H (3 + n) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  ntTestW δ h0 hmono hβ 0 n F hF

/-- `τ_{-R/2} r⁺`. -/
abbrev ntSmGlSP : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  shH (-(R / 2)) (-0) (neckWL δ h0 hmono n (jx, k) v)

/-- `τ_{-R/2} τr⁻ = τ_{R/2,ϑ}(r⁻(-s,-t))`. -/
abbrev ntSmGlSN : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  shH (R / 2) ϑ (reflH 0 0 (neckWL δ h0 hmono n (jy, k) v))

lemma ntSmShH_glWN : shH (-(R / 2)) (-0) (ntWN δ h0 hmono R ϑ jy n k v) = ntSmGlSN δ h0 hmono R ϑ jy n k v := by
  simp only [ntWN, ContinuousLinearMap.comp_apply, ntSmGlSN]
  rw [Neck.shH_comp_reflH, Neck.shH_comp_reflH]
  congr 1
  ring_nf

/-- `c' = ½([τ_{-R/2} r⁺]_0 + [τ_{-R/2} τr⁻]_0)`. -/
abbrev ntSmGlC0 : ℝ :=
  (1 / 2 : ℝ) * (trH (Neck.hm3 n) 0 (ntSmGlSP δ h0 hmono R jx n k v) +
    trH (Neck.hm3 n) 0 (ntSmGlSN δ h0 hmono R ϑ jy n k v))

lemma ntSmGlC_conj : ntWC δ h0 hmono R ϑ jx jy n k v = ntSmGlC0 δ h0 hmono R ϑ jx jy n k v := by
  simp only [ntWC, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, ntSmGlC0]
  rw [Neck.trH_shift (Neck.hm3 n) (R / 2), Neck.trH_shift (Neck.hm3 n) (R / 2), ntSmShH_glWN]
  rfl

/-- **The `+` component of `K_a` as a sum of conjugates.** -/
theorem ntSmGlKP_conj : ntKP δ h0 hmono hβ R ϑ jx jy n k v =
    shH (R / 2) 0 (ntSmGlMulW0 δ h0 hmono hβ n Neck.kG1 Neck.contDiff_kG1 (ntSmGlSP δ h0 hmono R jx n k v)) +
    shH (R / 2) 0 (ntSmGlMulW0 δ h0 hmono hβ n Neck.kG2 Neck.contDiff_kG2
      (ntSmGlSN δ h0 hmono R ϑ jy n k v)) +
    ntSmGlC0 δ h0 hmono R ϑ jx jy n k v •
      shH (R / 2) 0 (ntSmGlTestW0 δ h0 hmono hβ n F4 Neck.contDiff_F4) := by
  simp only [ntKP, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ntSmGlC_conj]
  rw [ntMulW, ntMulW, Neck.mulHW_kq_conj hβ Neck.contDiff_kG1 R,
    Neck.mulHW_kq_conj hβ Neck.contDiff_kG2 R, ntSmShH_glWN, ntTestW,
    Neck.toH_kq_shift hβ Neck.contDiff_F4 R]
  rfl

/-- **The `τ(·)⁻` component of `K_a` as a sum of conjugates.** -/
theorem ntSmGlKN_conj : ntKN δ h0 hmono hβ R ϑ jx jy n k v =
    shH (R / 2) 0 (ntSmGlMulW0 δ h0 hmono hβ n Neck.kG4 Neck.contDiff_kG4 (ntSmGlSP δ h0 hmono R jx n k v)) +
    shH (R / 2) 0 (ntSmGlMulW0 δ h0 hmono hβ n Neck.kG1 Neck.contDiff_kG1
      (ntSmGlSN δ h0 hmono R ϑ jy n k v)) +
    ntSmGlC0 δ h0 hmono R ϑ jx jy n k v •
      shH (R / 2) 0 (ntSmGlTestW0 δ h0 hmono hβ n Neck.kG6 Neck.contDiff_kG6) := by
  simp only [ntKN, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ntSmGlC_conj]
  rw [ntMulW, ntMulW, Neck.mulHW_kq_conj hβ Neck.contDiff_kG4 R,
    Neck.mulHW_kq_conj hβ Neck.contDiff_kG1 R, ntSmShH_glWN, ntTestW,
    Neck.toH_kq_shift hβ Neck.contDiff_kG6 R]
  rfl

/-- `K_a` depends on the twist only modulo `1`. -/
theorem ntSmGlKL_int (j : ℤ) :
    ntKL δ h0 hmono hβ R (ϑ + j) jx jy n = ntKL δ h0 hmono hβ R ϑ jx jy n := by
  simp only [ntKL, ntKBlk, ntKP, ntKN, ntWC, ntWN, Neck.reflH_int_clm]
  rfl

end Kernel

section Terms

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)
  (k : Fin (Module.finrank ℝ E))

include P

local notation "SE" => sectionSc A δ h0 hmono P.hdS
local notation "Fh" => Neck.scFHat 2 δ h0 hmono

/-- The neck block `(j, k)` as an sc-operator `secScN → Zs 3`. -/
def ntSmGkNeckSc (jk : Fin A.nn × Fin (Module.finrank ℝ E)) : ScOperator SE (Zs δ h0 hmono 3) where
  lvl m := (neckWL δ h0 hmono m jk).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL
  incl_comm _ _ := rfl

/-- `r⁺ = w_{jx,k}`. -/
abbrev ntSmGkRx : ScOperator SE (Zs δ h0 hmono 3) :=
  ntSmGkNeckSc J δ h0 hmono P (P.jx, k)

/-- `r⁻(-s, -t)`, `r⁻ = w_{jy,k}`. -/
abbrev ntSmGkRy : ScOperator SE (Zs δ h0 hmono 3) :=
  (gkReflSc δ h0 hmono 3).comp (ntSmGkNeckSc J δ h0 hmono P (P.jy, k))

/-- `∂_s r⁺`. -/
abbrev ntSmGkRdx : ScOperator SE (Zs δ h0 hmono 2) :=
  (dsZ δ h0 hmono 2).comp (ntSmGkRx J δ h0 hmono P k)

/-- `∂_s (r⁻(-s, -t))`. -/
abbrev ntSmGkRdy : ScOperator SE (Zs δ h0 hmono 2) :=
  (dsZ δ h0 hmono 2).comp (ntSmGkRy J δ h0 hmono P k)

/-- `w ↦ ([w], 0)` from `Zs 3`. -/
abbrev ntSmGkLx3 : ScOperator (Zs δ h0 hmono 3) Fh := (ePo 2 δ h0 hmono).comp (gkInclSc δ h0 hmono)

/-- `w ↦ (0, [w])` from `Zs 3`. -/
abbrev ntSmGkLy3 : ScOperator (Zs δ h0 hmono 3) Fh := (eNo 2 δ h0 hmono).comp (gkInclSc δ h0 hmono)

/-- `w ↦ ½([w], 0)` from `Zs 2`. -/
abbrev ntSmGkLx2 : ScOperator (Zs δ h0 hmono 2) Fh := smulSc (1 / 2) (ePo 2 δ h0 hmono)

/-- `w ↦ ½(0, [w])` from `Zs 2`. -/
abbrev ntSmGkLy2 : ScOperator (Zs δ h0 hmono 2) Fh := smulSc (1 / 2) (eNo 2 δ h0 hmono)

/-- `w ↦ ½([w], 0)` from `Zs 3`. -/
abbrev ntSmGkLx3h : ScOperator (Zs δ h0 hmono 3) Fh := smulSc (1 / 2) (ntSmGkLx3 δ h0 hmono)

/-- `w ↦ ½(0, [w])` from `Zs 3`. -/
abbrev ntSmGkLy3h : ScOperator (Zs δ h0 hmono 3) Fh := smulSc (1 / 2) (ntSmGkLy3 δ h0 hmono)

local notation "hβs" => isCutoff_stdCutoff

/-- The twelve terms: `(side, piece)`, side `0` for `ξ⁺`, `1` for `ξ⁻`. -/
def ntSmGkTerm : Fin 2 × Fin 6 → Term0K δ h0 hmono SE Fh
  | (0, 0) => mkT0 δ h0 hmono (gkMul hβs Neck.contDiff_kG1) (loc_gkMul _ _) lA lB halfShift_AB
      (per_AB _) 3 (ntSmGkLx3 δ h0 hmono) (ntSmGkRx J δ h0 hmono P k)
  | (0, 1) => mkT0 δ h0 hmono (gkMul hβs Neck.contDiff_kG2) (loc_gkMul _ _) lA lC halfShift_AC
      (per_AC _) 3 (ntSmGkLx3 δ h0 hmono) (ntSmGkRy J δ h0 hmono P k)
  | (0, 2) => mkT0 δ h0 hmono (gkRk1 hβs Neck.contDiff_F4) (loc_gkRk1 _ _) lA lB halfShift_AB
      (per_AB _) 2 (ntSmGkLx2 δ h0 hmono) (ntSmGkRdx J δ h0 hmono P k)
  | (0, 3) => mkT0 δ h0 hmono (gkRk2 hβs Neck.contDiff_F4) (loc_gkRk2 _ _) lA lB halfShift_AB
      (per_AB _) 3 (ntSmGkLx3h δ h0 hmono) (ntSmGkRx J δ h0 hmono P k)
  | (0, 4) => mkT0 δ h0 hmono (gkRk1 hβs Neck.contDiff_F4) (loc_gkRk1 _ _) lA lC halfShift_AC
      (per_AC _) 2 (ntSmGkLx2 δ h0 hmono) (ntSmGkRdy J δ h0 hmono P k)
  | (0, 5) => mkT0 δ h0 hmono (gkRk2 hβs Neck.contDiff_F4) (loc_gkRk2 _ _) lA lC halfShift_AC
      (per_AC _) 3 (ntSmGkLx3h δ h0 hmono) (ntSmGkRy J δ h0 hmono P k)
  | (1, 0) => mkT0 δ h0 hmono (gkMul hβs Neck.contDiff_kG4) (loc_gkMul _ _) lD lB halfShift_DB
      (per_DB _) 3 (ntSmGkLy3 δ h0 hmono) (ntSmGkRx J δ h0 hmono P k)
  | (1, 1) => mkT0 δ h0 hmono (gkMul hβs Neck.contDiff_kG1) (loc_gkMul _ _) lD lC halfShift_DC
      (per_DC _) 3 (ntSmGkLy3 δ h0 hmono) (ntSmGkRy J δ h0 hmono P k)
  | (1, 2) => mkT0 δ h0 hmono (gkRk1 hβs Neck.contDiff_kG6) (loc_gkRk1 _ _) lD lB halfShift_DB
      (per_DB _) 2 (ntSmGkLy2 δ h0 hmono) (ntSmGkRdx J δ h0 hmono P k)
  | (1, 3) => mkT0 δ h0 hmono (gkRk2 hβs Neck.contDiff_kG6) (loc_gkRk2 _ _) lD lB halfShift_DB
      (per_DB _) 3 (ntSmGkLy3h δ h0 hmono) (ntSmGkRx J δ h0 hmono P k)
  | (1, 4) => mkT0 δ h0 hmono (gkRk1 hβs Neck.contDiff_kG6) (loc_gkRk1 _ _) lD lC halfShift_DC
      (per_DC _) 2 (ntSmGkLy2 δ h0 hmono) (ntSmGkRdy J δ h0 hmono P k)
  | (1, 5) => mkT0 δ h0 hmono (gkRk2 hβs Neck.contDiff_kG6) (loc_gkRk2 _ _) lD lC halfShift_DC
      (per_DC _) 3 (ntSmGkLy3h δ h0 hmono) (ntSmGkRy J δ h0 hmono P k)

local notation "tm" i => fam0K (ntSmGkTerm J δ h0 hmono P k i)

/-- The sum of the six families of one side. -/
def ntSmGkSide (e : Fin 2) (a : ℂ) : ScOperator SE Fh :=
  (tm (e, 0)) a + (tm (e, 1)) a + (tm (e, 2)) a + (tm (e, 3)) a + (tm (e, 4)) a + (tm (e, 5)) a

/-- **The family of coordinate `k`**: `a ↦ L_k ∘ ∑_i t_i(c(a))` (`L_k` the reinsertion). -/
def ntSmGkFam (a : ℂ) : ScOperator SE (fibreSc J A δ h0 hmono P.hdF) :=
  (ntSmGlReinsOp J δ h0 hmono P k).comp
    ((ntSmGkSide J δ h0 hmono P k 0 a + ntSmGkSide J δ h0 hmono P k 1 a).comp
      (ScOperator.id SE))

open Neck (ballπ isScFam_fam0K) in
/-- **The families of coordinate `k` are in the class.** -/
theorem ntSmIsScFam_gkFam (n : ℕ) :
    Neck.IsScFam n ℂ SE (fibreSc J A δ h0 hmono P.hdF)
      (ballπ (ContinuousLinearMap.id ℝ ℂ)) (ntSmGkFam J δ h0 hmono P k) := by
  have hs : ∀ e, Neck.IsScFam n ℂ SE Fh (ballπ (ContinuousLinearMap.id ℝ ℂ))
      (ntSmGkSide J δ h0 hmono P k e) := fun e =>
    (((((isScFam_fam0K _ n).add (isScFam_fam0K _ n)).add (isScFam_fam0K _ n)).add
      (isScFam_fam0K _ n)).add (isScFam_fam0K _ n)).add (isScFam_fam0K _ n)
  exact ((hs 0).add (hs 1)).sandwich _ _

end Terms

section Val

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) (jx jy : Fin A.nn)
  (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) 0)

local notation "hd0" => Neck.δ_nonneg δ h0 hmono 0
local notation "hd1" => Neck.δ_nonneg δ h0 hmono 1
local notation "PP" => neckWL δ h0 hmono 0 (jx, k) v
local notation "QQ" => reflH 0 0 (neckWL δ h0 hmono 0 (jy, k) v)

/-- `[τ_{-R/2} r⁺]_0` and `[τ_{-R/2} τr⁻]_0` through the two kernels. -/
lemma ntSmGlC0_eq : ntSmGlC0 δ h0 hmono R ϑ jx jy 0 k v =
    (1 / 2 : ℝ) * (pairing gkK1 memLp_gkK1 (shLp (-(R / 2)) 0
        (valCLM (2 + 0) hd0 (dsZ δ h0 hmono 2 0 PP))) +
      pairing gkK2 memLp_gkK2 (shLp (-(R / 2)) 0 (valCLM (3 + 0) hd0 PP)) +
      (pairing gkK1 memLp_gkK1 (shLp (R / 2) ϑ (valCLM (2 + 0) hd0 (dsZ δ h0 hmono 2 0 QQ))) +
      pairing gkK2 memLp_gkK2 (shLp (R / 2) ϑ (valCLM (3 + 0) hd0 QQ)))) := by
  simp only [ntSmGlC0, ntSmGlSP, ntSmGlSN, trH, add_apply, ContinuousLinearMap.comp_apply,
    dvCLM_shH, ← dvCLM_dsZ, neg_zero]
  rfl

lemma ntSmVal_glSP : valCLM (3 + 0) hd0 (ntSmGlSP δ h0 hmono R jx 0 k v) =
    shLp (-(R / 2)) 0 (valCLM (3 + 0) hd0 PP) := by
  simp only [ntSmGlSP, neg_zero]; rfl

lemma ntSmVal_glSN : valCLM (3 + 0) hd0 (ntSmGlSN δ h0 hmono R ϑ jy 0 k v) =
    shLp (R / 2) ϑ (valCLM (3 + 0) hd0 QQ) := rfl

lemma ntSmVal_shH_glMulW0 (c : ℝ) (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (u : H (3 + 0) hd0) : valCLM (3 + 0) hd1 (shH c 0 (ntSmGlMulW0 δ h0 hmono hβ 0 F hF u)) =
      shLp c 0 (mulχ (kq β 0 F) (Neck.mult_kq hβ hF (3 + 0)) (valCLM (3 + 0) hd0 u)) := rfl

lemma ntSmVal_shH_glMulW0' (c c' : ℝ) (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (u : H (3 + 0) hd0) : valCLM (3 + 0) hd1 (shH c c' (ntSmGlMulW0 δ h0 hmono hβ 0 F hF u)) =
      shLp c c' (mulχ (kq β 0 F) (Neck.mult_kq hβ hF (3 + 0)) (valCLM (3 + 0) hd0 u)) := rfl

lemma ntSmVal_shH_glTestW0 (c c' : ℝ) (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    valCLM (3 + 0) hd1 (shH c c' (ntSmGlTestW0 δ h0 hmono hβ 0 F hF)) =
      shLp c c' (valCLM (2 + 0) hd0 (toH (2 + 0) hd0 (Neck.isTest_kq (R := 0) hβ hF))) :=
  congrArg (shLp c c') (val_toH_eq _)

/-- **The value of `ξ⁺`**: the six terms of the side `0`. -/
theorem ntSmGk_val_fst : valCLM (3 + 0) hd1 (ntKP δ h0 hmono hβ R ϑ jx jy 0 k v) =
    valCLM (3 + 0) hd0 (stK (gkMul hβ Neck.contDiff_kG1) lA lB (3 + 0) hd0 (R, ϑ) PP) +
    valCLM (3 + 0) hd0 (stK (gkMul hβ Neck.contDiff_kG2) lA lC (3 + 0) hd0 (R, ϑ) QQ) +
    (1 / 2 : ℝ) • valCLM (2 + 0) hd0 (stK (gkRk1 hβ Neck.contDiff_F4) lA lB (2 + 0) hd0 (R, ϑ)
      (dsZ δ h0 hmono 2 0 PP)) +
    (1 / 2 : ℝ) • valCLM (3 + 0) hd0 (stK (gkRk2 hβ Neck.contDiff_F4) lA lB (3 + 0) hd0 (R, ϑ) PP) +
    (1 / 2 : ℝ) • valCLM (2 + 0) hd0 (stK (gkRk1 hβ Neck.contDiff_F4) lA lC (2 + 0) hd0 (R, ϑ)
      (dsZ δ h0 hmono 2 0 QQ)) +
    (1 / 2 : ℝ) • valCLM (3 + 0) hd0 (stK (gkRk2 hβ Neck.contDiff_F4) lA lC (3 + 0) hd0 (R, ϑ) QQ) := by
  rw [ntSmGlKP_conj]
  simp only [map_add, map_smul]
  rw [ntSmGlC0_eq, ntSmVal_shH_glMulW0, ntSmVal_shH_glMulW0, ntSmVal_shH_glTestW0, val_stK_mul, val_stK_mul]
  unfold gkRk1 gkRk2
  have hχ := Neck.isTest_kq (R := 0) hβ Neck.contDiff_F4
  rw [val_stK_rk memLp_gkK1 hχ lA lB (R, ϑ) (dsZ δ h0 hmono 2 0 PP),
    val_stK_rk memLp_gkK2 hχ lA lB (R, ϑ) PP,
    val_stK_rk memLp_gkK1 hχ lA lC (R, ϑ) (dsZ δ h0 hmono 2 0 QQ),
    val_stK_rk memLp_gkK2 hχ lA lC (R, ϑ) QQ, val_toH_eq (k := 3 + 0) (he := hd0)]
  simp only [Neck.lA_apply, Neck.lB_apply, Neck.lC_apply]
  rw [ntSmVal_glSP, ntSmVal_glSN]
  module

/-- **The value of `ξ⁻ = τ_{-R,-ϑ}(τξ⁻)`**: the six terms of the side `1`. -/
theorem ntSmGk_val_snd : valCLM (3 + 0) hd1 (shH (-R) (-ϑ) (ntKN δ h0 hmono hβ R ϑ jx jy 0 k v)) =
    valCLM (3 + 0) hd0 (stK (gkMul hβ Neck.contDiff_kG4) lD lB (3 + 0) hd0 (R, ϑ) PP) +
    valCLM (3 + 0) hd0 (stK (gkMul hβ Neck.contDiff_kG1) lD lC (3 + 0) hd0 (R, ϑ) QQ) +
    (1 / 2 : ℝ) • valCLM (2 + 0) hd0 (stK (gkRk1 hβ Neck.contDiff_kG6) lD lB (2 + 0) hd0 (R, ϑ)
      (dsZ δ h0 hmono 2 0 PP)) +
    (1 / 2 : ℝ) • valCLM (3 + 0) hd0 (stK (gkRk2 hβ Neck.contDiff_kG6) lD lB (3 + 0) hd0 (R, ϑ) PP) +
    (1 / 2 : ℝ) • valCLM (2 + 0) hd0 (stK (gkRk1 hβ Neck.contDiff_kG6) lD lC (2 + 0) hd0 (R, ϑ)
      (dsZ δ h0 hmono 2 0 QQ)) +
    (1 / 2 : ℝ) • valCLM (3 + 0) hd0 (stK (gkRk2 hβ Neck.contDiff_kG6) lD lC (3 + 0) hd0 (R, ϑ) QQ) := by
  have hsh : ∀ X : H (3 + 0) hd1, shH (-R) (-ϑ) (shH (R / 2) 0 X) = shH (-(R / 2)) (-ϑ) X :=
    fun X => by rw [Neck.shH_comp_shH]; exact Neck.shH_congr (by ring) (by ring) X
  rw [ntSmGlKN_conj]
  simp only [map_add, map_smul, hsh]
  rw [ntSmGlC0_eq, ntSmVal_shH_glMulW0', ntSmVal_shH_glMulW0', ntSmVal_shH_glTestW0, val_stK_mul, val_stK_mul]
  unfold gkRk1 gkRk2
  have hχ := Neck.isTest_kq (R := 0) hβ Neck.contDiff_kG6
  rw [val_stK_rk memLp_gkK1 hχ lD lB (R, ϑ) (dsZ δ h0 hmono 2 0 PP),
    val_stK_rk memLp_gkK2 hχ lD lB (R, ϑ) PP,
    val_stK_rk memLp_gkK1 hχ lD lC (R, ϑ) (dsZ δ h0 hmono 2 0 QQ),
    val_stK_rk memLp_gkK2 hχ lD lC (R, ϑ) QQ, val_toH_eq (k := 3 + 0) (he := hd0)]
  simp only [Neck.lD_apply, Neck.lB_apply, Neck.lC_apply]
  rw [ntSmVal_glSP, ntSmVal_glSN]
  module

end Val

section NodePair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (N : NTSmPair A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ)
  (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) 0)

include N

local notation "hd0" => Neck.δ_nonneg δ h0 hmono 0
local notation "KL" => ntKL δ h0 hmono hβ R ϑ (N.jx) (N.jy) 0 v

/-- The first component of the node pair of `K_a v`. -/
lemma ntSmNodePairF_glKL_fst (X : H (2 + 0) hd0)
    (hX : valCLM _ _ X = valCLM _ _ (ntKP δ h0 hmono hβ R ϑ (N.jx) (N.jy) 0 k v)) :
    (ntSmNodePairF N δ h0 hmono 0 k ((fibreBlocks A δ h0 hmono).toBase 1 KL)).1 = qPo 2 δ h0 hmono 0 X := by
  rw [ntSmNodePairF_fst N]
  congr 1
  apply valCLM_injective
  rw [hX]
  have e : ((fibreBlocks A δ h0 hmono).toBase 1 KL).2 (N.jx, k) =
      (Neck.scCylOff 2 δ h0 hmono).incl 0 (KL.2 (N.jx, k)) := rfl
  rw [e, ntSmGlKL_x]
  exact Neck.shLp_neg_shLp _ _

/-- The second component of the node pair of `K_a v`. -/
lemma ntSmNodePairF_glKL_snd (X : H (2 + 0) hd0)
    (hX : valCLM _ _ X = valCLM _ _ (shH (-R) (-ϑ)
      (ntKN δ h0 hmono hβ R ϑ (N.jx) (N.jy) 0 k v))) :
    (ntSmNodePairF N δ h0 hmono 0 k ((fibreBlocks A δ h0 hmono).toBase 1 KL)).2 = qNo 2 δ h0 hmono 0 X := by
  rw [ntSmNodePairF_snd N]
  congr 1
  apply valCLM_injective
  rw [hX]
  have e : ((fibreBlocks A δ h0 hmono).toBase 1 KL).2 (N.jy, k) =
      (Neck.scCylOff 2 δ h0 hmono).incl 0 (KL.2 (N.jy, k)) := rfl
  rw [e, ntSmGlKL_y (N.hxy)]
  have e2 := Neck.reflH_reflH_eq_shH (A.s0 (N.jy)) (R + A.s0 (N.jy)) 0 ϑ
    (ntCast δ h0 hmono 0 (ntKN δ h0 hmono hβ R ϑ (N.jx) (N.jy) 0 k v))
  rw [show A.s0 (N.jy) - (R + A.s0 (N.jy)) = -R by ring, zero_sub] at e2
  have e3 := congrArg (valCLM _ _) e2
  change -Neck.rfLp _ _ (-Neck.rfLp _ _ _) = _
  rw [map_neg, neg_neg]
  exact e3

end NodePair

section Sides

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)
  (k : Fin (Module.finrank ℝ E))

include P

local notation "SE" => sectionSc A δ h0 hmono P.hdS
local notation "hd0" => Neck.δ_nonneg δ h0 hmono 0
local notation "hβs" => isCutoff_stdCutoff

/-- The `+` side: `([W⁺], 0)`. -/
abbrev ntSmGkWP (c : ℝ × ℝ) (η : SE 0) : H (2 + 0) hd0 :=
  inclH hd0 hd0 (by omega) le_rfl (stK (gkMul hβs Neck.contDiff_kG1) lA lB (3 + 0) hd0 c (neckWL δ h0 hmono 0 (P.jx, k) η.1)) +
  inclH hd0 hd0 (by omega) le_rfl (stK (gkMul hβs Neck.contDiff_kG2) lA lC (3 + 0) hd0 c (reflH 0 0 (neckWL δ h0 hmono 0 (P.jy, k) η.1))) +
  (1 / 2 : ℝ) • stK (gkRk1 hβs Neck.contDiff_F4) lA lB (2 + 0) hd0 c (dsZ δ h0 hmono 2 0 (neckWL δ h0 hmono 0 (P.jx, k) η.1)) +
  (1 / 2 : ℝ) • inclH hd0 hd0 (by omega) le_rfl (stK (gkRk2 hβs Neck.contDiff_F4) lA lB (3 + 0) hd0 c (neckWL δ h0 hmono 0 (P.jx, k) η.1)) +
  (1 / 2 : ℝ) • stK (gkRk1 hβs Neck.contDiff_F4) lA lC (2 + 0) hd0 c (dsZ δ h0 hmono 2 0 (reflH 0 0 (neckWL δ h0 hmono 0 (P.jy, k) η.1))) +
  (1 / 2 : ℝ) • inclH hd0 hd0 (by omega) le_rfl (stK (gkRk2 hβs Neck.contDiff_F4) lA lC (3 + 0) hd0 c (reflH 0 0 (neckWL δ h0 hmono 0 (P.jy, k) η.1)))

/-- The `-` side: `(0, [W⁻])`. -/
abbrev ntSmGkWN (c : ℝ × ℝ) (η : SE 0) : H (2 + 0) hd0 :=
  inclH hd0 hd0 (by omega) le_rfl (stK (gkMul hβs Neck.contDiff_kG4) lD lB (3 + 0) hd0 c (neckWL δ h0 hmono 0 (P.jx, k) η.1)) +
  inclH hd0 hd0 (by omega) le_rfl (stK (gkMul hβs Neck.contDiff_kG1) lD lC (3 + 0) hd0 c (reflH 0 0 (neckWL δ h0 hmono 0 (P.jy, k) η.1))) +
  (1 / 2 : ℝ) • stK (gkRk1 hβs Neck.contDiff_kG6) lD lB (2 + 0) hd0 c (dsZ δ h0 hmono 2 0 (neckWL δ h0 hmono 0 (P.jx, k) η.1)) +
  (1 / 2 : ℝ) • inclH hd0 hd0 (by omega) le_rfl (stK (gkRk2 hβs Neck.contDiff_kG6) lD lB (3 + 0) hd0 c (neckWL δ h0 hmono 0 (P.jx, k) η.1)) +
  (1 / 2 : ℝ) • stK (gkRk1 hβs Neck.contDiff_kG6) lD lC (2 + 0) hd0 c (dsZ δ h0 hmono 2 0 (reflH 0 0 (neckWL δ h0 hmono 0 (P.jy, k) η.1))) +
  (1 / 2 : ℝ) • inclH hd0 hd0 (by omega) le_rfl (stK (gkRk2 hβs Neck.contDiff_kG6) lD lC (3 + 0) hd0 c (reflH 0 0 (neckWL δ h0 hmono 0 (P.jy, k) η.1)))

lemma ntSmGkSide0_eq {a : ℂ} (ha : a ∈ omgA) (η : SE 0) :
    ntSmGkSide J δ h0 hmono P k 0 a 0 η =
      (qPo 2 δ h0 hmono 0 (ntSmGkWP J δ h0 hmono P k (cc a) η), 0) := by
  simp only [ntSmGkSide, ScOperator.add_apply, Neck.fam0K_of_mem _ ha, ntSmGkTerm, Neck.mkT0]
  refine Prod.ext ?_ ?_
  · simp only [ntSmGkWP, map_add, map_smul, Prod.fst_add, Prod.smul_fst]
    rfl
  · simp only [Prod.snd_add, Prod.smul_snd]
    change (0 : Neck.scHalfNegOff 2 δ h0 hmono 0) + 0 + (1 / 2 : ℝ) • 0 + (1 / 2 : ℝ) • 0 +
      (1 / 2 : ℝ) • 0 + (1 / 2 : ℝ) • 0 = 0
    simp

lemma ntSmGkSide1_eq {a : ℂ} (ha : a ∈ omgA) (η : SE 0) :
    ntSmGkSide J δ h0 hmono P k 1 a 0 η =
      (0, qNo 2 δ h0 hmono 0 (ntSmGkWN J δ h0 hmono P k (cc a) η)) := by
  simp only [ntSmGkSide, ScOperator.add_apply, Neck.fam0K_of_mem _ ha, ntSmGkTerm, Neck.mkT0]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst]
    change (0 : Neck.scHalfPosOff 2 δ h0 hmono 0) + 0 + (1 / 2 : ℝ) • 0 + (1 / 2 : ℝ) • 0 +
      (1 / 2 : ℝ) • 0 + (1 / 2 : ℝ) • 0 = 0
    simp
  · simp only [ntSmGkWN, map_add, map_smul, Prod.snd_add, Prod.smul_snd]
    rfl

lemma ntSmMem_omgA_of_glueSmall {a : ℂ} (h : ntSmSmall P a) : a ∈ omgA :=
  ⟨h.1, lt_of_lt_of_le h.2 (ntSmA0_le_half P)⟩

lemma ntSmNot_mem_omgA_zero : (0 : ℂ) ∉ omgA := fun h => h.1 rfl

/-- **The node pair of `K_a η`** from the twelve families of coordinate `k`. -/
theorem ntSmGkPair_eq {a : ℂ} (ha : a ∈ omgA) (η : SE 0) :
    (ntSmGkSide J δ h0 hmono P k 0 a + ntSmGkSide J δ h0 hmono P k 1 a) 0 η =
      ntSmNodePairF P.toNTSmPair δ h0 hmono 0 k ((fibreBlocks A δ h0 hmono).toBase 1
        (ntKL δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy) 0
          η.1)) := by
  rw [ScOperator.add_apply, ntSmGkSide0_eq J δ h0 hmono P k ha,
    ntSmGkSide1_eq J δ h0 hmono P k ha]
  refine Prod.ext ?_ ?_
  · change (qPo 2 δ h0 hmono 0 _ + 0 : Neck.scHalfPosOff 2 δ h0 hmono 0) = _
    rw [add_zero]
    refine (ntSmNodePairF_glKL_fst P.toNTSmPair δ h0 hmono isCutoff_stdCutoff _ _ k η.1 _ ?_).symm
    rw [ntSmGk_val_fst]
    simp only [map_add, map_smul]
    rfl
  · change (0 + qNo 2 δ h0 hmono 0 _ : Neck.scHalfNegOff 2 δ h0 hmono 0) = _
    rw [zero_add]
    refine (ntSmNodePairF_glKL_snd P.toNTSmPair δ h0 hmono isCutoff_stdCutoff _ _ k η.1 _ ?_).symm
    rw [ntSmGk_val_snd]
    simp only [map_add, map_smul]
    rfl

/-- **`K_a η = ∑_k ntSmGkFam k a η`** on `{|a| < a₀}`. -/
theorem ntSmGlueKBase_eq_sum (p : (linFamDom SE) 0) (hp : p ∈ ntSmGlueU J δ h0 hmono P) :
    ntSmGlueKBase J δ h0 hmono P p =
      ∑ k, Neck.famMap (ntSmGkFam J δ h0 hmono P k) p := by
  obtain ⟨a, η⟩ := p
  change ‖a‖ < ntSmA0 P at hp
  let ι : fibreSc J A δ h0 hmono P.hdF 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 :=
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) 0).subtypeL
  apply (show Function.Injective ι from Subtype.val_injective)
  rw [map_sum]
  by_cases h : ntSmSmall P a
  · have ha := ntSmMem_omgA_of_glueSmall J δ h0 hmono P h
    set z := (fibreBlocks A δ h0 hmono).toBase 1
      (ntKL δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy) 0 η.1)
    have e : ∀ k, ι (Neck.famMap (ntSmGkFam J δ h0 hmono P k) (a, η)) =
        ntSmGlReins P.toNTSmPair δ h0 hmono P.hσ 0 k (ntSmNodePairF P.toNTSmPair δ h0 hmono 0 k z) := fun k => by
      change ntSmGlReins P.toNTSmPair δ h0 hmono P.hσ 0 k
        ((ntSmGkSide J δ h0 hmono P k 0 a +
          ntSmGkSide J δ h0 hmono P k 1 a) 0 η) = _
      rw [ntSmGkPair_eq J δ h0 hmono P k ha]
    simp only [e]
    have hl : ι (ntSmGlueKBase J δ h0 hmono P (a, η)) = z := by
      simp only [ntSmGlueKBase, ntSmGlueKMap, dif_pos h]
      rfl
    rw [hl, ntSmSum_glReins_nodePairF P.toNTSmPair δ h0 hmono P.hσ z
      (ntSmIsFar_glKL (P.hxy) (fun j => by linarith [ntSmA0_spec_three P h.1 h.2 j]) _)
      fun j k hx hy => ?_]
    change (Neck.scCylOff 2 δ h0 hmono).incl 0 ((ntKL δ h0 hmono isCutoff_stdCutoff (glLength a)
      (glTwist a) (P.jx) (P.jy) 0 η.1).2 (j, k)) = 0
    rw [ntSmGlKL_other hx hy]
    exact map_zero _
  · have ha : a = 0 := by
      by_contra ha; exact h ⟨ha, hp⟩
    subst ha
    have e : ∀ k, ι (Neck.famMap (ntSmGkFam J δ h0 hmono P k) (0, η)) = 0 :=
      fun k => by
        change ι (ntSmGlReinsOp J δ h0 hmono P k 0
          ((ntSmGkSide J δ h0 hmono P k 0 0 +
            ntSmGkSide J δ h0 hmono P k 1 0) 0 η)) = 0
        simp only [ntSmGkSide, ScOperator.add_apply, Neck.fam0K_of_not _ (ntSmNot_mem_omgA_zero J δ h0 hmono P), add_zero,
          map_zero]
    simp only [e, Finset.sum_const_zero]
    simp only [ntSmGlueKBase, ntSmGlueKMap, dif_neg h, map_zero]

end Sides

section Cont

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (jx jy : Fin A.nn) (n : ℕ) (k : Fin (Module.finrank ℝ E))

local notation "Prm" => (ℝ × ℝ) × (blocks A δ h0 hmono) n

lemma ntSmContinuous_glSP : Continuous fun p : Prm => ntSmGlSP δ h0 hmono p.1.1 jx n k p.2 :=
  Neck.Continuous.shH_fun (by fun_prop) continuous_const
    ((neckWL δ h0 hmono n (jx, k)).continuous.comp continuous_snd)

lemma ntSmContinuous_glSN : Continuous fun p : Prm => ntSmGlSN δ h0 hmono p.1.1 p.1.2 jy n k p.2 :=
  Neck.Continuous.shH_fun (by fun_prop) (by fun_prop)
    ((reflH 0 0).continuous.comp ((neckWL δ h0 hmono n (jy, k)).continuous.comp continuous_snd))

lemma ntSmContinuous_glC0 : Continuous fun p : Prm => ntSmGlC0 δ h0 hmono p.1.1 p.1.2 jx jy n k p.2 :=
  continuous_const.mul
    (((trH (Neck.hm3 n) 0).continuous.comp (ntSmContinuous_glSP δ h0 hmono jx n k)).add
      ((trH (Neck.hm3 n) 0).continuous.comp (ntSmContinuous_glSN δ h0 hmono jy n k)))

lemma ntSmContinuous_glKP : Continuous fun p : Prm => ntKP δ h0 hmono hβ p.1.1 p.1.2 jx jy n k p.2 := by
  have e : (fun p : Prm => ntKP δ h0 hmono hβ p.1.1 p.1.2 jx jy n k p.2) = fun p =>
      shH (p.1.1 / 2) 0 (ntSmGlMulW0 δ h0 hmono hβ n Neck.kG1 Neck.contDiff_kG1
        (ntSmGlSP δ h0 hmono p.1.1 jx n k p.2)) +
      shH (p.1.1 / 2) 0 (ntSmGlMulW0 δ h0 hmono hβ n Neck.kG2 Neck.contDiff_kG2
        (ntSmGlSN δ h0 hmono p.1.1 p.1.2 jy n k p.2)) +
      ntSmGlC0 δ h0 hmono p.1.1 p.1.2 jx jy n k p.2 •
        shH (p.1.1 / 2) 0 (ntSmGlTestW0 δ h0 hmono hβ n F4 Neck.contDiff_F4) :=
    funext fun p => ntSmGlKP_conj δ h0 hmono hβ _ _ jx jy n k p.2
  rw [e]
  refine ((Neck.Continuous.shH_fun (by fun_prop) continuous_const
    ((ContinuousLinearMap.continuous _).comp (ntSmContinuous_glSP δ h0 hmono jx n k))).add
    (Neck.Continuous.shH_fun (by fun_prop) continuous_const
    ((ContinuousLinearMap.continuous _).comp (ntSmContinuous_glSN δ h0 hmono jy n k)))).add
    ((ntSmContinuous_glC0 δ h0 hmono jx jy n k).smul
      (Neck.Continuous.shH_fun (by fun_prop) continuous_const continuous_const))

lemma ntSmContinuous_glKN : Continuous fun p : Prm => ntKN δ h0 hmono hβ p.1.1 p.1.2 jx jy n k p.2 := by
  have e : (fun p : Prm => ntKN δ h0 hmono hβ p.1.1 p.1.2 jx jy n k p.2) = fun p =>
      shH (p.1.1 / 2) 0 (ntSmGlMulW0 δ h0 hmono hβ n Neck.kG4 Neck.contDiff_kG4
        (ntSmGlSP δ h0 hmono p.1.1 jx n k p.2)) +
      shH (p.1.1 / 2) 0 (ntSmGlMulW0 δ h0 hmono hβ n Neck.kG1 Neck.contDiff_kG1
        (ntSmGlSN δ h0 hmono p.1.1 p.1.2 jy n k p.2)) +
      ntSmGlC0 δ h0 hmono p.1.1 p.1.2 jx jy n k p.2 •
        shH (p.1.1 / 2) 0 (ntSmGlTestW0 δ h0 hmono hβ n Neck.kG6 Neck.contDiff_kG6) :=
    funext fun p => ntSmGlKN_conj δ h0 hmono hβ _ _ jx jy n k p.2
  rw [e]
  refine ((Neck.Continuous.shH_fun (by fun_prop) continuous_const
    ((ContinuousLinearMap.continuous _).comp (ntSmContinuous_glSP δ h0 hmono jx n k))).add
    (Neck.Continuous.shH_fun (by fun_prop) continuous_const
    ((ContinuousLinearMap.continuous _).comp (ntSmContinuous_glSN δ h0 hmono jy n k)))).add
    ((ntSmContinuous_glC0 δ h0 hmono jx jy n k).smul
      (Neck.Continuous.shH_fun (by fun_prop) continuous_const continuous_const))

/-- **`(R, ϑ, v) ↦ K_{R,ϑ} v` is continuous on every level.** -/
theorem ntSmContinuous_glKL :
    Continuous fun p : Prm => ntKL δ h0 hmono hβ p.1.1 p.1.2 jx jy n p.2 := by
  refine continuous_const.prodMk (continuous_pi fun jk => ?_)
  change Continuous fun p : Prm => ntKBlk δ h0 hmono hβ p.1.1 p.1.2 jx jy n jk p.2
  by_cases hx : jk.1 = jx
  · simp only [ntKBlk, if_pos hx, ContinuousLinearMap.comp_apply]
    exact (ContinuousLinearMap.continuous _).comp ((ContinuousLinearMap.continuous _).comp
      (ntSmContinuous_glKP δ h0 hmono hβ jx jy n jk.2))
  by_cases hy : jk.1 = jy
  · have e : (fun p : Prm => ntKBlk δ h0 hmono hβ p.1.1 p.1.2 jx jy n jk p.2) = fun p =>
        -shH (p.1.1 + A.s0 jy) p.1.2 (reflH 0 0 (ntCast δ h0 hmono n
          (ntKN δ h0 hmono hβ p.1.1 p.1.2 jx jy n jk.2 p.2))) := funext fun p => by
      simp only [ntKBlk, if_neg hx, if_pos hy, neg_apply, ContinuousLinearMap.comp_apply]
      rw [Neck.reflH_eq_shH (p.1.1 + A.s0 jy) p.1.2]
    rw [e]
    exact (Neck.Continuous.shH_fun (by fun_prop) (by fun_prop)
      ((ContinuousLinearMap.continuous _).comp ((ContinuousLinearMap.continuous _).comp
        (ntSmContinuous_glKN δ h0 hmono hβ jx jy n jk.2)))).neg
  · simp only [ntKBlk, if_neg hx, if_neg hy, zero_apply]
    exact continuous_const

end Cont

section B

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)

include P

local notation "SE" => sectionSc A δ h0 hmono P.hdS
local notation "SF" => fibreSc J A δ h0 hmono P.hdF

open scoped Classical in
/-- `a ↦ K_a` as a family of sc⁺-operators (`0` unless `0 < |a| < a₀`). -/
def ntSmGkPlusFam (a : ℂ) : ScOperator SE (SF).shift :=
  if h : ntSmSmall P a then ntSmGlueK J δ h0 hmono P h.1 h.2
  else ScOperator.zeroOp SE (SF).shift

lemma ntSmIsOpen_gkSmall : IsOpen {a : ℂ | ntSmSmall P a} :=
  isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)

/-- **`(a, η) ↦ K_a η ∈ F¹` is continuous on `{0 < |a| < a₀}` on every level.** -/
theorem ntSmFamC_gkPlusFam :
    Neck.FamC {a : ℂ | ntSmSmall P a} (ntSmGkPlusFam J δ h0 hmono P) := by
  intro m
  rintro ⟨a₀, x₀⟩ ⟨ha₀, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨θ, hθk, hθ⟩ := Neck.exists_twist_lift_deriv ha₀.1
  have hθc : ContinuousAt θ a₀ := hθ.self_of_nhds.continuousAt
  refine (Topology.IsInducing.subtypeVal.continuousAt_iff).2 ?_
  have hev : ∀ᶠ p : ℂ × SE m in 𝓝 (a₀, x₀),
      (ntSmGkPlusFam J δ h0 hmono P p.1 m p.2).1 =
        ntKL δ h0 hmono isCutoff_stdCutoff (glLength p.1) (θ p.1) (P.jx) (P.jy) m
          p.2.1 := by
    filter_upwards [continuousAt_fst.eventually ((ntSmIsOpen_gkSmall J δ h0 hmono P).mem_nhds ha₀)] with p hp
    obtain ⟨j, hj⟩ := hθk p.1 hp.1
    have e1 : (ntSmGkPlusFam J δ h0 hmono P p.1 m p.2).1 =
        ntKL δ h0 hmono isCutoff_stdCutoff (glLength p.1) (glTwist p.1) (P.jx) (P.jy) m
          p.2.1 := by
      rw [ntSmGkPlusFam, dif_pos hp]
      rfl
    rw [e1, hj, ntSmGlKL_int]
  have hc : ContinuousAt (fun p : ℂ × SE m => (((glLength p.1, θ p.1), p.2.1) :
      (ℝ × ℝ) × (blocks A δ h0 hmono) m)) (a₀, x₀) :=
    (((Neck.continuousAt_glLength ha₀.1).comp continuousAt_fst).prodMk
      (hθc.comp continuousAt_fst)).prodMk (continuous_subtype_val.comp continuous_snd).continuousAt
  have hK := (ntSmContinuous_glKL δ h0 hmono isCutoff_stdCutoff (P.jx) (P.jy) m).continuousAt.comp hc
  exact hK.congr (hev.mono fun p hp => hp.symm)

/-- **Part (b) of `NTSmGlueKScSmooth`**: `(a, η) ↦ K_a η` is sc⁰ from `{0 < |a| < a₀}` into `F¹`. -/
theorem ntSmIsSc0_glueKMap :
    IsSc0 (linFamDom SE) (SF).shift {p | ntSmSmall P p.1}
      (ntSmGlueKMap J δ h0 hmono P) := by
  have h := Neck.isSc0_famMap (ntSmFamC_gkPlusFam J δ h0 hmono P)
  refine h.congr fun p _ => ?_
  simp only [Neck.famMap, ntSmGkPlusFam, ntSmGlueKMap]
  split_ifs <;> rfl

end B

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)

include P

local notation "SE" => sectionSc A δ h0 hmono P.hdS

/-- **Part (a) of `NTSmGlueKScSmooth`**: `(a, η) ↦ K_a η` is sc-smooth on `{|a| < a₀}` into `F`. -/
theorem ntSmGlueKBase_isScSmooth :
    IsScSmooth (ntSmGlueU J δ h0 hmono P) (ntSmGlueKBase J δ h0 hmono P) := by
  have hU : IsScDomain (linFamDom SE) (ntSmGlueU J δ h0 hmono P) := isScDomain_linFamU
  have hk : ∀ k, IsScSmooth (ntSmGlueU J δ h0 hmono P)
      (Neck.famMap (ntSmGkFam J δ h0 hmono P k)) := fun k =>
    IsScSmooth.of_subset hU
      (fun p (hp : ‖p.1‖ < ntSmA0 P) => (show ‖ContinuousLinearMap.id ℝ ℂ p.1‖ < 1 / 2 from
        lt_of_lt_of_le hp (ntSmA0_le_half P)))
      fun n => (ntSmIsScFam_gkFam J δ h0 hmono P k n).isSck (Neck.isOpen_ballπ _)
  exact (IsScSmooth.finsetSum hU Finset.univ fun k _ => hk k).congr hU fun p hp =>
    (ntSmGlueKBase_eq_sum J δ h0 hmono P p hp).symm

/-- **`NTSmGlueKScSmooth` holds**: the `β_a'` terms `K_a` are sc-smooth in `(a, η)` on `{|a| < a₀}`,
and sc⁰ into `F¹` on `0 < |a| < a₀`. -/
theorem ntSmGlueKScSmooth_std : NTSmGlueKScSmooth J δ h0 hmono P :=
  ⟨ntSmGlueKBase_isScSmooth J δ h0 hmono P,
    ntSmIsSc0_glueKMap J δ h0 hmono P⟩


end Main

end GWMemoir
