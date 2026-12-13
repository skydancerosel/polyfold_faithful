import GWMemoir.NTGlueSmK

/-!
# Compactness of the gluing family at a node pair on any nodal surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118),
bullet (3), and Proposition 5.5 (pp. 152–160) with `J` constant, at a constant map `u ≡ q` from
a nodal surface `Xs`, on the data `P : NTSmNode J A δ h0 hmono` at a node pair.  The argument is
that of `GWMemoir.GlueCompactZero` with the sections and the fibre of `Xs`.

* **`NTSmGlobal J δ h0 hmono P`**: the inputs on `D` of the whole surface: `D` sc-Fredholm of
  index `dim E`, onto on every level, with kernel the constants (`NTKerConst`).
  `SphTree.ntSmGlobal`: they hold on every tree of spheres with a node (`SphTree.ntLevelsStd`,
  `SphTree.ntOntoHypStd`).
* `ntSmGluePOp a = D + K_a`, `ntSmGlueCstL`, `ntSmGlueEllL` (the constant at the neck `P.jx`),
  `ntSmGlueD_estimate` (`‖h‖ ≤ C (‖D h‖ + |c(h)|)`, from `NTSmGlobal`).
* `NTSmGlueKEstimate`: on every level `‖K_a h‖ ≤ C ‖D h + K_a h‖` for `0 < |a| < r`.
* **`ntSmGlueCompactZero_of_kEstimate`**, **`ntSmGlueCompact_of_kEstimate`**: with
  `NTSmGlobal`, `NTSmGlueThetaScSmooth` and `NTSmGlueKEstimate`, the family has the compactness
  property at `a₀ = 0`, and at every `|a₀| < a₀`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold

section Global

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)

/-- **The inputs on `D` of the whole surface**: `D` is sc-Fredholm of index `dim E`, onto on
every level, and its kernel is the constants. -/
structure NTSmGlobal : Prop where
  fred : IsScFredholm (ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF)
  index : scIndex (ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF) = Module.finrank ℝ E
  onto : ∀ n, Surjective (ntCrLv J P.hX P.hsm P.G δ h0 hmono n)
  ker : NTKerConst J P.hX P.G δ h0 hmono

end Global

section Tree

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {m : ℕ} (T : SphTree m) {q : Q}
  {A : SectionAtlas (E := E) T.X (fun _ => q)} (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The inputs on `D` hold on every tree of spheres with a node**, for an atlas with the
standard neck charts and disjoint caps. -/
theorem SphTree.ntSmGlobal (P : NTSmNode J A δ h0 hmono)
    (hA : T.IsStdNeck A) (hGc : NTGlueCharts A) (hk : 0 < T.k) : NTSmGlobal J δ h0 hmono P := by
  obtain ⟨hon, hdS, hdF, hF⟩ := T.ntLevelsStd J P.G δ h0 hmono hA hGc P.hδ0 P.hδ
  have H := T.ntOntoHypStd J P.G δ h0 hmono hA hGc P.hδ0 P.hδ
  exact ⟨(hF hk).1, (hF hk).2, hon, H.ker⟩

end Tree
section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)

include P

local notation "SE" => sectionSc A δ h0 hmono P.hdS
local notation "SF" => fibreSc J A δ h0 hmono P.hdF
local notation "DD" => ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF

/-! ## 1. `D + K_a` for every `a` -/

open scoped Classical in
/-- `K_a` for `0 < |a| < a₀`, and `0` otherwise. -/
def ntSmGlueKPlus (a : ℂ) : ScPlus SE SF :=
  if h : ntSmSmall P a then ntSmGlueK J δ h0 hmono P h.1 h.2 else scPlusZero _ _

/-- `D + K_a`. -/
def ntSmGluePOp (a : ℂ) : ScOperator SE SF :=
  DD + (ntSmGlueKPlus J δ h0 hmono P a).toScOperator

lemma ntSmGlueKPlus_of {a : ℂ} (h : ntSmSmall P a) :
    ntSmGlueKPlus J δ h0 hmono P a = ntSmGlueK J δ h0 hmono P h.1 h.2 :=
  dif_pos h

lemma ntSmGlueKPlus_of_not {a : ℂ} (h : ¬ ntSmSmall P a) (m : ℕ) (x : SE m) :
    (ntSmGlueKPlus J δ h0 hmono P a).toScOperator m x = 0 := by
  rw [ntSmGlueKPlus, dif_neg h, ScPlus.toScOperator_apply]
  change (SF).incl m 0 = 0
  exact map_zero _

/-- **`T_a = ntSmHatScale a ∘ (D + K_a)`** for `0 < |a| < a₀`. -/
lemma ntSmGlueFam_eq_hatScale {a : ℂ} (h : ntSmSmall P a) (m : ℕ) (x : SE m) :
    ntSmGlueFam J δ h0 hmono P a m x =
      ntSmHatScale J δ h0 hmono P h.1 h.2 m (ntSmGluePOp J δ h0 hmono P a m x) := by
  rw [ntSmGlueFam_of J δ h0 hmono P h, ntSmGluePOp, ntSmGlueKPlus_of J δ h0 hmono P h]
  rfl

/-- `T_a = D = D + K_a` otherwise. -/
lemma ntSmGlueFam_eq_of_not {a : ℂ} (h : ¬ ntSmSmall P a) (m : ℕ) (x : SE m) :
    ntSmGlueFam J δ h0 hmono P a m x = ntSmGluePOp J δ h0 hmono P a m x := by
  rw [ntSmGlueFam_of_not J δ h0 hmono P h, ntSmGluePOp, ScOperator.add_apply,
    ntSmGlueKPlus_of_not J δ h0 hmono P h, add_zero]

/-- **Every `D + K_a` is Fredholm of index `dim E` on every level** (Proposition 1.1.11 of the
book). -/
lemma ntSmGluePOp_isFredholm (hg : NTSmGlobal J δ h0 hmono P) (a : ℂ) (n : ℕ) :
    (ntSmGluePOp J δ h0 hmono P a n).IsFredholm ∧
      fredholmIndex (ntSmGluePOp J δ h0 hmono P a n) = Module.finrank ℝ E := by
  obtain ⟨h1, h2⟩ := proposition_1_1_11_index_lvl hg.fred
    (ntSmGlueKPlus J δ h0 hmono P a) n
  exact ⟨h1, h2.trans hg.index⟩

/-! ## 2. The constants and the constant at the node -/

/-- **The constant sections on level `n`.** -/
def ntSmGlueCstL (n : ℕ) : E →L[ℝ] SE n :=
  LinearMap.toContinuousLinearMap (ntCstLv (A := A) δ h0 hmono n)

lemma ntSmGlueCstL_apply (n : ℕ) (e : E) :
    ntSmGlueCstL J δ h0 hmono P n e = ntCstLv (A := A) δ h0 hmono n e := rfl

lemma ntSmIncl_glueCstL (n : ℕ) (e : E) :
    (SE).incl n (ntSmGlueCstL J δ h0 hmono P (n + 1) e) =
      ntSmGlueCstL J δ h0 hmono P n e :=
  ntIncl_cstLv δ h0 hmono n e

lemma ntSmToBase_glueCstL (n : ℕ) (e : E) :
    (SE).toBase n (ntSmGlueCstL J δ h0 hmono P n e) = ntCstSc δ h0 hmono P.hdS e := by
  apply Subtype.ext
  rw [show ((SE).toBase n (ntSmGlueCstL J δ h0 hmono P n e)).1 =
    (blocks A δ h0 hmono).toBase n (ntCstLv (A := A) δ h0 hmono n e).1 from
      ScBanach.ofSubspaceScale_coe_toBase _ (isClosed_sectionSpace A δ h0 hmono) _ _, ntToBase_cstLv]
  exact (ntToBase_cstLv δ h0 hmono 0 e).symm

/-- The constant at the node `glNodeX`, on level `0`, as a vector of `E`. -/
def ntSmGlueEll0 : SE 0 →L[ℝ] E :=
  (((Module.finBasis ℝ E).equivFun.symm.toContinuousLinearEquiv :
      (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] E) : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E).comp
    ((ContinuousLinearMap.pi fun k => neckCL δ h0 hmono 0 (P.jx, k)).comp
      ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) 0).subtypeL)

/-- **The constant at the node** on level `n`. -/
def ntSmGlueEllL (n : ℕ) : SE n →L[ℝ] E :=
  (ntSmGlueEll0 J δ h0 hmono P).comp ((SE).toBase n)

lemma ntSmGlueEll0_cst (e : E) : ntSmGlueEll0 J δ h0 hmono P (ntCstSc δ h0 hmono P.hdS e) = e := by
  have h : (fun k => neckCL δ h0 hmono 0 (P.jx, k) (constBlocks A δ h0 hmono e)) =
      (Module.finBasis ℝ E).equivFun e := by
    funext k
    rfl
  change (Module.finBasis ℝ E).equivFun.symm
    (fun k => neckCL δ h0 hmono 0 (P.jx, k) (constBlocks A δ h0 hmono e)) = e
  rw [h, LinearEquiv.symm_apply_apply]

lemma ntSmGlueEllL_cst (n : ℕ) (e : E) :
    ntSmGlueEllL J δ h0 hmono P n (ntSmGlueCstL J δ h0 hmono P n e) = e := by
  rw [ntSmGlueEllL, ContinuousLinearMap.comp_apply, ntSmToBase_glueCstL, ntSmGlueEll0_cst]

lemma ntSmGlueEllL_succ (n : ℕ) (x : SE (n + 1)) :
    ntSmGlueEllL J δ h0 hmono P (n + 1) x =
      ntSmGlueEllL J δ h0 hmono P n ((SE).incl n x) := rfl

/-- `D` vanishes on the constants. -/
lemma ntSmCrScN_glueCst (n : ℕ) (e : E) : DD n (ntSmGlueCstL J δ h0 hmono P n e) = 0 :=
  ntCrLv_cstLv J P.hX P.hsm P.G δ h0 hmono n e

/-- `K_a` vanishes on the constants. -/
lemma ntSmGlueKPlus_glueCst (a : ℂ) (n : ℕ) (e : E) :
    (ntSmGlueKPlus J δ h0 hmono P a).toScOperator n
      (ntSmGlueCstL J δ h0 hmono P n e) = 0 := by
  by_cases h : ntSmSmall P a
  · apply (SF).toBase_injective n
    rw [ScOperator.toBase_comm, ntSmToBase_glueCstL, map_zero, ntSmGlueKPlus_of J δ h0 hmono P h]
    exact ntSmGlueK_const J δ h0 hmono P h.1 h.2 e
  · exact ntSmGlueKPlus_of_not J δ h0 hmono P h n _

lemma ntSmGluePOp_glueCst (a : ℂ) (n : ℕ) (e : E) :
    ntSmGluePOp J δ h0 hmono P a n (ntSmGlueCstL J δ h0 hmono P n e) = 0 := by
  rw [ntSmGluePOp, ScOperator.add_apply, ntSmCrScN_glueCst, ntSmGlueKPlus_glueCst, add_zero]

/-! ## 3. The estimates -/

/-- **The estimate for `D` modulo the constants**, on every level: `D` is onto with kernel the
constants (`hg.onto`, `hg.ker`). -/
theorem ntSmGlueD_estimate (hg : NTSmGlobal J δ h0 hmono P) (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ x : SE n,
    ‖x‖ ≤ C * (‖DD n x‖ + ‖ntSmGlueEllL J δ h0 hmono P n x‖) :=
  exists_estimate_of_surjective (hg.onto n)
    (ntSmCrScN_glueCst J δ h0 hmono P n) (ntSmGlueEllL_cst J δ h0 hmono P n)
    fun x hx => ntCrLv_ker_cstLv P.hsm hg.ker n x hx

/-- **The estimate on the centre of the neck** (the missing input of Proposition 5.5): on every
level `m`, `‖K_a h‖_{F_m} ≤ C ‖D h + K_a h‖_{F_m}` for `0 < |a| < r` and `h ∈ E_m`, with `C`
and `r > 0` independent of `a`.  `K_a h` is carried by `|s - R/2| ≤ 2` on the glued neck, and
`D h + K_a h = ntSmHatScale a⁻¹ (T_a h)` carries the right-hand sides of (5.36).  Given
`NTSmGlueKScSmooth` and `NTSmGlueThetaScSmooth` it is equivalent to `NTSmGlueCompactZero`
(`glueKEstimate_iff_compactZero`). -/
def NTSmGlueKEstimate : Prop :=
  ∀ m : ℕ, ∃ C r : ℝ, 0 < r ∧ ∀ (a : ℂ) (ha : a ≠ 0) (ha0 : ‖a‖ < ntSmA0 P), ‖a‖ < r → ∀ x : SE m,
    ‖(ntSmGlueK J δ h0 hmono P ha ha0).toScOperator m x‖ ≤
      C * ‖(DD + (ntSmGlueK J δ h0 hmono P ha ha0).toScOperator) m x‖

/-- `NTSmGlueKEstimate` for `ntSmGlueKPlus`, every `|a| < r`. -/
lemma ntSmGlueKPlus_estimate (hKE : NTSmGlueKEstimate J δ h0 hmono P) (m : ℕ) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ a : ℂ, ‖a‖ < r → ∀ x : SE m,
      ‖(ntSmGlueKPlus J δ h0 hmono P a).toScOperator m x‖ ≤
        C * ‖ntSmGluePOp J δ h0 hmono P a m x‖ := by
  obtain ⟨C, r, hr, hC⟩ := hKE m
  refine ⟨max C 0, r, le_max_right _ _, hr, fun a ha x => ?_⟩
  by_cases h : ntSmSmall P a
  · have := hC a h.1 h.2 ha x
    rw [ntSmGluePOp, ntSmGlueKPlus_of J δ h0 hmono P h]
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [ntSmGlueKPlus_of_not J δ h0 hmono P h, norm_zero]
    exact mul_nonneg (le_max_right _ _) (norm_nonneg _)

/-- **The uniform estimate for `D + K_a` modulo the constants**: `NTSmGlueKEstimate` and
`ntSmGlueD_estimate` give `‖h‖ ≤ C (‖D h + K_a h‖ + |c(h)|)` for `|a| < r`. -/
theorem ntSmGluePOp_estimate (hg : NTSmGlobal J δ h0 hmono P) (hKE : NTSmGlueKEstimate J δ h0 hmono P) (m : ℕ) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ a : ℂ, ‖a‖ < r → ∀ x : SE m,
      ‖x‖ ≤ C * (‖ntSmGluePOp J δ h0 hmono P a m x‖ +
        ‖ntSmGlueEllL J δ h0 hmono P m x‖) := by
  obtain ⟨CK, r, hCK, hr, hK⟩ := ntSmGlueKPlus_estimate J δ h0 hmono P hKE m
  obtain ⟨CD, hCD, hD⟩ := ntSmGlueD_estimate J δ h0 hmono P hg m
  refine ⟨CD * (1 + CK), r, by positivity, hr, fun a ha x => ?_⟩
  set Pq := ntSmGluePOp J δ h0 hmono P a m x
  set K := (ntSmGlueKPlus J δ h0 hmono P a).toScOperator m x
  have hDx : DD m x = Pq - K := by
    simp only [Pq, K, ntSmGluePOp, ScOperator.add_apply, add_sub_cancel_right]
  have h1 : ‖DD m x‖ ≤ (1 + CK) * ‖Pq‖ := by
    rw [hDx]
    have := hK a ha x
    calc ‖Pq - K‖ ≤ ‖Pq‖ + ‖K‖ := norm_sub_le _ _
      _ ≤ ‖Pq‖ + CK * ‖Pq‖ := by gcongr
      _ = (1 + CK) * ‖Pq‖ := by ring
  calc ‖x‖ ≤ CD * (‖DD m x‖ + ‖ntSmGlueEllL J δ h0 hmono P m x‖) := hD x
    _ ≤ CD * ((1 + CK) * ‖Pq‖ + (1 + CK) * ‖ntSmGlueEllL J δ h0 hmono P m x‖) := by
        gcongr
        exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    _ = CD * (1 + CK) * (‖Pq‖ + ‖ntSmGlueEllL J δ h0 hmono P m x‖) := by ring

/-! ## 4. `ntSmHatScale a⁻¹`, uniformly near `0` -/

open scoped Classical in
/-- `ntSmHatScale a⁻¹` on level `n` for `0 < |a| < a₀`, the identity otherwise. -/
def ntSmGlueSInv (n : ℕ) (a : ℂ) : SF n →L[ℝ] SF n :=
  if h : ntSmSmall P a then
    (((ntSmHatScale J δ h0 hmono P h.1 h.2) n).symm : SF n →L[ℝ] SF n)
  else ContinuousLinearMap.id ℝ _

lemma ntSmGlueSInv_glueFam (n : ℕ) (a : ℂ) (x : SE n) :
    ntSmGlueSInv J δ h0 hmono P n a (ntSmGlueFam J δ h0 hmono P a n x) =
      ntSmGluePOp J δ h0 hmono P a n x := by
  by_cases h : ntSmSmall P a
  · rw [ntSmGlueSInv, dif_pos h, ntSmGlueFam_eq_hatScale J δ h0 hmono P h,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  · rw [ntSmGlueSInv, dif_neg h, ntSmGlueFam_eq_of_not J δ h0 hmono P h]
    rfl

lemma ntSmGlueSInv_incl (m : ℕ) (a : ℂ) (z : SF (m + 1)) :
    ntSmGlueSInv J δ h0 hmono P m a ((SF).incl m z) =
      (SF).incl m (ntSmGlueSInv J δ h0 hmono P (m + 1) a z) := by
  by_cases h : ntSmSmall P a
  · rw [ntSmGlueSInv, ntSmGlueSInv, dif_pos h, dif_pos h]
    exact ((ntSmHatScale J δ h0 hmono P h.1 h.2).symm.incl_comm m z).symm
  · rw [ntSmGlueSInv, ntSmGlueSInv, dif_neg h, dif_neg h]
    rfl

lemma ntSmNorm_glueSInv_le (n : ℕ) (a : ℂ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ‖ntSmGlueThetaLvl J δ h0 hmono P n a‖ ≤ C) :
    ‖ntSmGlueSInv J δ h0 hmono P n a‖ ≤ 2 + C := by
  by_cases h : ntSmSmall P a
  · rw [ntSmGlueSInv, dif_pos h]
    exact ntSmNorm_hatScale_symm_le J δ h0 hmono P h n hC0 hC
  · rw [ntSmGlueSInv, dif_neg h]
    exact (ContinuousLinearMap.norm_id_le).trans (by linarith)

/-! ## 5. Bullet (3) at `a₀ = 0` -/

/-- **Bullet (3) of Proposition 4.23 at the nodal parameter `a₀ = 0`**, from the uniform bound on
`ntSmHatScale a⁻¹` (`NTSmGlueThetaScSmooth`) and the estimate on the centre of the neck
(`NTSmGlueKEstimate`).  Along `a_j → 0`, `(D + K_{a_j}) h_j = ntSmHatScale a_j⁻¹ (y_j + z_j)`, and
`exists_subseq_of_uniform_estimate` applies to `D + K_{a_j}` with the uniform estimate
`ntSmGluePOp_estimate` on the levels `m` and `m + 1`. -/
theorem ntSmGlueCompactZero_of_kEstimate (hg : NTSmGlobal J δ h0 hmono P) (hΘ : NTSmGlueThetaScSmooth J δ h0 hmono P)
    (hKE : NTSmGlueKEstimate J δ h0 hmono P) :
    NTSmGlueCompactZero J δ h0 hmono P := by
  intro m a h y z har hat hhb hT hy hz
  have h00 : ‖(0 : ℂ)‖ < ntSmA0 P := by rw [norm_zero]; exact ntSmA0_pos P
  obtain ⟨C1, hC1, hev1⟩ := ntSmGlueThetaLvl_bound J δ h0 hmono P hΘ m h00
  obtain ⟨C2, hC2, hev2⟩ := ntSmGlueThetaLvl_bound J δ h0 hmono P hΘ (m + 1) h00
  obtain ⟨Cm, rm, hCm, hrm, hEm⟩ := ntSmGluePOp_estimate J δ h0 hmono P hg hKE m
  obtain ⟨Cm1, rm1, hCm1, hrm1, hEm1⟩ := ntSmGluePOp_estimate J δ h0 hmono P hg hKE (m + 1)
  have hr : ∀ᶠ b : ℂ in 𝓝 0, ‖b‖ < min rm rm1 := by
    have := (continuous_norm.tendsto (0 : ℂ)).eventually (gt_mem_nhds (a := min rm rm1)
      (b := ‖(0 : ℂ)‖) (by rw [norm_zero]; exact lt_min hrm hrm1))
    exact this
  have hall := (hat.eventually hev1).and ((hat.eventually hev2).and (hat.eventually hr))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  apply exists_subseq_of_shift N
  set b : ℕ → ℂ := fun j => a (j + N)
  obtain ⟨Mz, hMz⟩ := hz
  refine exists_subseq_of_uniform_estimate (V := E)
    (fun j => ntSmGluePOp J δ h0 hmono P (b j))
    (ntSmGlueCstL J δ h0 hmono P m) (ntSmGlueCstL J δ h0 hmono P (m + 1))
    (ntSmIncl_glueCstL J δ h0 hmono P m) (ntSmGlueEllL J δ h0 hmono P m)
    (ntSmGlueEllL_cst J δ h0 hmono P m)
    (fun j e => ntSmGluePOp_glueCst J δ h0 hmono P (b j) m e)
    (fun j => ntSmGluePOp_isFredholm J δ h0 hmono P hg (b j) m)
    (fun j => ntSmGluePOp_isFredholm J δ h0 hmono P hg (b j) (m + 1))
    (C := max Cm Cm1) (fun j x => ?_) (fun j x => ?_) (h := fun j => h (j + N))
    (y := fun j => ntSmGlueSInv J δ h0 hmono P m (b j) (y (j + N)))
    (z := fun j => ntSmGlueSInv J δ h0 hmono P (m + 1) (b j) (z (j + N)))
    ?_ (fun j => ?_) ?_ ⟨(2 + C2) * Mz, fun j => ?_⟩
  · have hj := (hN (j + N) (by omega)).2.2
    refine (hEm (b j) (hj.trans_le (min_le_left _ _)) x).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hj := (hN (j + N) (by omega)).2.2
    refine (hEm1 (b j) (hj.trans_le (min_le_right _ _)) x).trans ?_
    rw [ntSmGlueEllL_succ]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · obtain ⟨M, hM⟩ := hhb; exact ⟨M, fun j => hM _⟩
  · rw [← ntSmGlueSInv_glueFam J δ h0 hmono P, hT (j + N), map_add,
      ntSmGlueSInv_incl J δ h0 hmono P]
  · refine squeeze_zero_norm (a := fun j => (2 + C1) * ‖y (j + N)‖) (fun j => ?_)
      (((tendsto_add_atTop_iff_nat N).2 hy).norm.const_mul (2 + C1) |>.trans (by simp))
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (ntSmNorm_glueSInv_le J δ h0 hmono P m (b j) hC1 (hN (j + N) (by omega)).1)
      (norm_nonneg _))
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul (ntSmNorm_glueSInv_le J δ h0 hmono P (m + 1) (b j) hC2
      (hN (j + N) (by omega)).2.1) (hMz _) (norm_nonneg _) (by linarith)

/-- The compactness of the family on the whole disc, from `NTSmGlueKEstimate`. -/
theorem ntSmGlueCompact_of_kEstimate (hg : NTSmGlobal J δ h0 hmono P) (hK : NTSmGlueKScSmooth J δ h0 hmono P)
    (hΘ : NTSmGlueThetaScSmooth J δ h0 hmono P)
    (hKE : NTSmGlueKEstimate J δ h0 hmono P) :
    LinFamCompact (ntSmGlueFam J δ h0 hmono P) (ntSmA0 P) :=
  ntSmGlueCompact J δ h0 hmono P hg.fred hK hΘ (ntSmGlueCompactZero_of_kEstimate J δ h0 hmono P hg hΘ hKE)


end Glue

end GWMemoir
