import GWMemoir.GwIsoQOutRep
import GWMemoir.GwIsoQSpl
import GWMemoir.GwIsoQClosed
import GWMemoir.GwIsoMixU

/-!
# The splicing at a given parameter as a bounded operator

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the splicing
isomorphism, pp. 45–47), used for the locally uniform bound behind Theorem 3.13 (pp. 69–70) at
the self-node of `sphereNode`, for the constant map `u ≡ 0` into `Q = E` and an atlas with
stereographic neck charts.

Let `0 < |a₀| < a₁`, `R₀ = φ(|a₀|)` and `L₀ = R₀ + 2`, and write `n = dim E`,
`Z = (H^{3,d}(ℝ × S¹))ⁿ` for a weight `d ≥ 0`.  For `h ∈ Z`:

* `gwIsoQ_rep h : ℂ → E` is `∑_k g_k(Re ζ, Im ζ) e_k`, with `g_k` the continuous, `1`-periodic
  representative of `h_k` (`GWMemoir.GwIsoQOutRep`); it is `i`-periodic and of class
  `SobInvAt 3` at every point of `ℂ` (`gwIsoQ_rep_sobInvAt'`), and on an open band it is
  given by any representatives of the `h_k` continuous there (`gwIsoQ_rep_eq_band`).  For
  each `ζ`, `h ↦ gwIsoQ_rep h ζ` is a bounded linear map (`gwIsoQ_repEv`).
* `gwIsoQ_Out_cst h = ∑_k [h_k]_{L₀/2} e_k`, the circle averages at the middle of the neck
  (`gwIsoQ_Out_cst_eq`: the circle integral of `gwIsoQ_rep h` at `Re ζ = L₀/2`).
* **`gwIsoQ_Out`**: the bounded operator `Z → H^{3,δ₀}_c` (level `0`) which sends `h` to the
  vector of the splice `gwIsoQ_spl (gwIsoQ_Out_cst h) (gwIsoQ_rep h)` at the length `R₀`
  (`gwIsoQ_Out_eta`).  It does not depend on any other parameter.  Linearity comes from the
  uniqueness of representatives, boundedness from the closed graph theorem through the point
  evaluations `v ↦ η_v(y)` (`gwIsoQ_continuous_of_sep`).
* **`gwIsoQ_Out_pre`**, **`gwIsoQ_Out_eq_vec`**: if `gwIsoQ_rep h` agrees with the lift of a
  map `f : S_{a₀} → E` on the band `|Re ζ| ≤ R₀/2 + 3`, then `η_{Out h}` is the
  section `gwIsoIS_eta f` spliced from `f`, and `Out h = gwIsoIC_vec f`.
* **`gwIsoQ_Out_isPre`**: in particular, for `b ∈ W` and `v`, agreement with the lift of
  `⊕_b η_v ∘ φ_b⁻¹` on the band makes `Out h` a preimage for `(b, v)` (`gwIsoMixU_Pre`).
-/

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Finite sums in the class `SobInvAt` -/

section Sum

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

lemma gwIsoQ_Out_sobInvAtSum {L : (ℝ × ℝ) ≃L[ℝ] V} {ι : Type*} (s : Finset ι) {f : ι → V → F}
    {w : V} (hf : ∀ i ∈ s, SobInvAt L k (f i) w) :
    SobInvAt L k (fun v => ∑ i ∈ s, f i v) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact sobInvAt_const L 0 w
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    refine (h1.add h2).congr (Eventually.of_forall fun v => ?_)
    simp only [Pi.add_apply, Finset.sum_insert hi]

end Sum

/-! ## 2. The representative `ℂ → E` of a tuple -/

section Rep

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {d : ℝ} {hd : 0 ≤ d}

local notation "nE" => Module.finrank ℝ E
local notation "Z" => Fin (Module.finrank ℝ E) → H 3 hd
local notation "ι23" => inclH hd hd (by norm_num : 2 ≤ 3) le_rfl

/-- **The representative of a tuple**: `ζ ↦ ∑_k g_k(Re ζ, Im ζ) e_k`, with `g_k` the continuous,
`1`-periodic representative of `h_k`. -/
def gwIsoQ_rep (h : Z) (ζ : ℂ) : E :=
  ∑ k, gwIsoQ_repH (ι23 (h k)) (ζ.re, ζ.im) • Module.finBasis ℝ E k

variable (hd) in
/-- **The value at `ζ`, as a bounded linear map of the tuple.** -/
def gwIsoQ_repEv (ζ : ℂ) : Z →L[ℝ] E :=
  ∑ k, ((gwIsoQ_repCLM hd (ζ.re, ζ.im)).comp
    ((ι23).comp (ContinuousLinearMap.proj k))).smulRight (Module.finBasis ℝ E k)

lemma gwIsoQ_repEv_apply (ζ : ℂ) (h : Z) : gwIsoQ_repEv hd ζ h = gwIsoQ_rep h ζ := by
  simp only [gwIsoQ_repEv, gwIsoQ_rep, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_comp, comp_apply,
    ContinuousLinearMap.proj_apply, gwIsoQ_repCLM_apply]

lemma gwIsoQ_rep_add (h h' : Z) : gwIsoQ_rep (h + h') = gwIsoQ_rep h + gwIsoQ_rep h' := by
  funext ζ
  simp only [Pi.add_apply, ← gwIsoQ_repEv_apply, map_add]

lemma gwIsoQ_rep_smul (r : ℝ) (h : Z) : gwIsoQ_rep (r • h) = r • gwIsoQ_rep h := by
  funext ζ
  simp only [Pi.smul_apply, ← gwIsoQ_repEv_apply, map_smul]

/-- `crd k (gwIsoQ_rep h ζ)` is the `k`-th representative. -/
lemma gwIsoQ_rep_crd (h : Z) (ζ : ℂ) (k : Fin nE) :
    crd k (gwIsoQ_rep h ζ) = gwIsoQ_repH (ι23 (h k)) (ζ.re, ζ.im) := by
  simp [gwIsoQ_rep, Module.Basis.coord_apply, Finsupp.single_apply]

/-- **The representative is `i`-periodic.** -/
lemma gwIsoQ_rep_per (h : Z) (ζ : ℂ) : gwIsoQ_rep h (ζ + Complex.I) = gwIsoQ_rep h ζ := by
  simp only [gwIsoQ_rep, Complex.add_re, Complex.I_re, add_zero, Complex.add_im,
    Complex.I_im, gwIsoQ_repH_per]

lemma gwIsoQ_rep_continuous (h : Z) : Continuous (gwIsoQ_rep h) := by
  unfold gwIsoQ_rep
  refine continuous_finsetSum _ fun k _ => ?_
  exact ((gwIsoQ_repH_continuous _).comp
    (Complex.continuous_re.prodMk Complex.continuous_im)).smul continuous_const

/-- **The representative on an open band**: if each `h_k` is represented almost everywhere by
`F_k`, continuous on `U × ℝ` (`U` open) and `1`-periodic in `t` there, then
`gwIsoQ_rep h ζ = ∑_k F_k(Re ζ, Im ζ) e_k` for `Re ζ ∈ U`. -/
theorem gwIsoQ_rep_eq_band (h : Z) {F : Fin nE → ℝ × ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hF : ∀ k, ContinuousOn (F k) (U ×ˢ univ))
    (hper : ∀ k, ∀ s ∈ U, ∀ t, F k (s, t + 1) = F k (s, t))
    (hhF : ∀ k, (H.val (h k) : ℝ × ℝ → ℝ) =ᵐ[cyl] F k) {ζ : ℂ} (hζ : ζ.re ∈ U) :
    gwIsoQ_rep h ζ = ∑ k, F k (ζ.re, ζ.im) • Module.finBasis ℝ E k := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [gwIsoQ_repH_eqOn (ι23 (h k)) hU (hF k) (hper k) (hhF k) ⟨hζ, mem_univ _⟩]

/-- **The representative is of class `SobInvAt 3` at every point of `ℂ`.** -/
theorem gwIsoQ_rep_sobInvAt' (h : Z) (ζ : ℂ) : SobInvAt sobInv_Lℂ 3 (gwIsoQ_rep h) ζ := by
  have hL : ∀ ξ : ℂ, sobInv_Lℂ.symm ξ = (ξ.re, ξ.im) := fun ξ => by
    simp [sobInv_Lℂ]
  have hk : ∀ k : Fin nE, SobInvAt sobInv_Lℂ 3
      (fun ξ => gwIsoQ_repH (ι23 (h k)) (ξ.re, ξ.im) • Module.finBasis ℝ E k) ζ := by
    intro k
    have h1 := (gwIsoQ_repH_sobInvAt (h k) (sobInv_Lℂ.symm ζ)).comp (L₁ := sobInv_Lℂ)
      (ψ := fun ξ => sobInv_Lℂ.symm ξ) (φ := fun p => sobInv_Lℂ p) (w := ζ) rfl
      (Eventually.of_forall fun ξ => ⟨sobInv_Lℂ.symm.contDiff.contDiffAt, by simp,
        (sobInv_Lℂ : (ℝ × ℝ) →L[ℝ] ℂ).differentiableAt⟩)
    have h2 := gwIsoIR_sobInvAt_clm h1
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Module.finBasis ℝ E k))
    refine h2.congr (Eventually.of_forall fun ξ => ?_)
    simp only [comp_apply, hL, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply]
  exact gwIsoQ_Out_sobInvAtSum Finset.univ fun k _ => hk k

variable (hd) in
/-- **The circle averages at `σ`**: `h ↦ ∑_k [h_k]_σ e_k`. -/
def gwIsoQ_Out_cst (σ : ℝ) : Z →L[ℝ] E :=
  ∑ k, ((Neck.trH (by norm_num : 1 ≤ 3) σ).comp
    (ContinuousLinearMap.proj k : Z →L[ℝ] H 3 hd)).smulRight (Module.finBasis ℝ E k)

/-- **The circle averages are the circle integrals of the representative.** -/
theorem gwIsoQ_Out_cst_eq (σ : ℝ) (h : Z) :
    gwIsoQ_Out_cst hd σ h = ∫ t in Ioc (0 : ℝ) 1, gwIsoQ_rep h ⟨σ, t⟩ := by
  have htr : ∀ k : Fin nE, Neck.trH (by norm_num : 1 ≤ 3) σ (h k) =
      ∫ t in Ioc (0 : ℝ) 1, gwIsoQ_repH (ι23 (h k)) (σ, t) := fun k =>
    gwIsoIL_trH_eval (by norm_num) σ (h k) (gwIsoQ_repH_ae (ι23 (h k)))
      (gwIsoQ_repH_continuous _).continuousOn
  have hint : ∀ k : Fin nE, Integrable
      (fun t => gwIsoQ_repH (ι23 (h k)) (σ, t) • Module.finBasis ℝ E k)
      (volume.restrict (Ioc (0 : ℝ) 1)) := fun k =>
    (((gwIsoQ_repH_continuous _).comp (continuous_const.prodMk continuous_id)).smul
      continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  simp only [gwIsoQ_rep]
  rw [integral_finsetSum _ fun k _ => hint k]
  simp only [gwIsoQ_Out_cst, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_comp, comp_apply,
    ContinuousLinearMap.proj_apply, htr]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_smul_const]

end Rep

/-! ## 3. The operator `Out` -/

section Out

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF) {d : ℝ} {hd : 0 ≤ d}

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "Z" => Fin (Module.finrank ℝ E) → H 3 hd
local notation "R₀" => glLength a₀

variable (hd) in
/-- The circle averages at the middle `L₀/2 = R₀/2 + 1` of the neck. -/
abbrev gwIsoQ_Out_c (a₀ : ℂ) : Z →L[ℝ] E := gwIsoQ_Out_cst hd ((glLength a₀ + 2) / 2)

/-- **The section of a tuple**: the splice of `gwIsoQ_rep h` with its circle average at the
middle of the neck, at the length `R₀`. -/
def gwIsoQ_Out_sec (β : ℝ → ℝ) (a₀ : ℂ) (h : Z) : S2 → E :=
  gwIsoQ_spl β (glLength a₀) (gwIsoQ_Out_c hd a₀ h) (gwIsoQ_rep h)

include ha0 ha1 in
lemma gwIsoQ_Out_R0_nonneg : 0 ≤ glLength a₀ := by linarith [four_lt_glLength ha0 (ha)]

include hβ ha0 ha1 in
lemma gwIsoQ_Out_sec_sobInvHloc (h : Z) (y : S2) : SobInvHloc 3 (gwIsoQ_Out_sec β a₀ h) y :=
  gwIsoQ_spl_sobInvHloc hβ (gwIsoQ_Out_R0_nonneg hF ha0 ha1) (gwIsoQ_rep_sobInvAt' h)
    (gwIsoQ_rep_per h) y

include hβ ha0 ha1 in
lemma gwIsoQ_Out_sec_nhds_pt2 (h : Z) :
    ∀ᶠ y in 𝓝 (pt 2), gwIsoQ_Out_sec β a₀ h y = gwIsoQ_Out_sec β a₀ h (pt 2) :=
  (gwIsoQ_spl_nhds_pt2 hβ (gwIsoQ_Out_R0_nonneg hF ha0 ha1)).mono fun _ hy =>
    hy.trans (gwIsoQ_spl_pt2 _ _).symm

include hβ ha0 ha1 in
lemma gwIsoQ_Out_sec_nhds_neg (h : Z) :
    ∀ᶠ y in 𝓝 (-pt 2), gwIsoQ_Out_sec β a₀ h y = gwIsoQ_Out_sec β a₀ h (-pt 2) :=
  (gwIsoQ_spl_nhds_neg hβ (gwIsoQ_Out_R0_nonneg hF ha0 ha1)).mono fun _ hy =>
    hy.trans (gwIsoQ_spl_neg _ _).symm

lemma gwIsoQ_Out_sec_match (h : Z) : gwIsoQ_Out_sec β a₀ h (pt 2) = gwIsoQ_Out_sec β a₀ h (-pt 2) :=
  (gwIsoQ_spl_pt2 _ _).trans (gwIsoQ_spl_neg _ _).symm

lemma gwIsoQ_Out_sec_add (h h' : Z) :
    gwIsoQ_Out_sec β a₀ (h + h') = gwIsoQ_Out_sec β a₀ h + gwIsoQ_Out_sec β a₀ h' := by
  simp only [gwIsoQ_Out_sec, map_add, gwIsoQ_rep_add, gwIsoQ_spl_add]

lemma gwIsoQ_Out_sec_smul (r : ℝ) (h : Z) :
    gwIsoQ_Out_sec β a₀ (r • h) = r • gwIsoQ_Out_sec β a₀ h := by
  simp only [gwIsoQ_Out_sec, map_smul, gwIsoQ_rep_smul, gwIsoQ_spl_smul]

/-- **The vector of the section of a tuple.** -/
def gwIsoQ_OutVec (h : Z) : SE 0 :=
  ⟨gwIsoIR_blocks hS (gwIsoQ_Out_sec_sobInvHloc hF hβ ha0 ha1 h)
      (gwIsoQ_Out_sec_nhds_pt2 hF hβ ha0 ha1 h) (gwIsoQ_Out_sec_nhds_neg hF hβ ha0 ha1 h),
    (ScBanach.mem_levelSub _).2 (Submodule.le_topologicalClosure _
      (gwIsoIR_mem hS (gwIsoQ_Out_sec_sobInvHloc hF hβ ha0 ha1 h)
        (gwIsoQ_Out_sec_nhds_pt2 hF hβ ha0 ha1 h) (gwIsoQ_Out_sec_nhds_neg hF hβ ha0 ha1 h)
        (gwIsoQ_Out_sec_match h)))⟩

/-- **`η` of the vector is the section of the tuple.** -/
theorem gwIsoQ_OutVec_eta (h : Z) :
    gwIsoU_eta hD (gwIsoQ_OutVec hD hS hF hβ ha0 ha1 h) = gwIsoQ_Out_sec β a₀ h :=
  gwIsoU_eq_of_isRep (gwIsoU_eta_spec hD _).1
    (gwIsoIR_isContSection (gwIsoQ_Out_sec_sobInvHloc hF hβ ha0 ha1 h))
    (gwIsoU_eta_spec hD _).2.2
    (gwIsoIR_isRep hS (gwIsoQ_Out_sec_sobInvHloc hF hβ ha0 ha1 h)
      (gwIsoQ_Out_sec_nhds_pt2 hF hβ ha0 ha1 h) (gwIsoQ_Out_sec_nhds_neg hF hβ ha0 ha1 h))

variable (hd) in
/-- The operator, as a linear map. -/
def gwIsoQ_OutLin : Z →ₗ[ℝ] SE 0 where
  toFun := gwIsoQ_OutVec hD hS hF hβ ha0 ha1
  map_add' h h' := gwIsoU_eta_inj hD (by
    rw [gwIsoIC_eta_add, gwIsoQ_OutVec_eta, gwIsoQ_OutVec_eta, gwIsoQ_OutVec_eta,
      gwIsoQ_Out_sec_add]
    rfl)
  map_smul' r h := gwIsoU_eta_inj hD (by
    rw [RingHom.id_apply, gwIsoIC_eta_smul, gwIsoQ_OutVec_eta, gwIsoQ_OutVec_eta,
      gwIsoQ_Out_sec_smul]
    rfl)

/-- The value of the section of a tuple at a point is continuous in the tuple. -/
lemma gwIsoQ_Out_sec_continuous_apply (y : S2) :
    Continuous fun h : Z => gwIsoQ_Out_sec β a₀ h y := by
  by_cases hy : y = pt 2 ∨ y = -pt 2
  · simp only [gwIsoQ_Out_sec, gwIsoQ_spl, if_pos hy]
    exact (gwIsoQ_Out_c hd a₀).continuous
  · simp only [gwIsoQ_Out_sec, gwIsoQ_spl, if_neg hy, gwIsoQ_splHat, ← gwIsoQ_repEv_apply]
    exact (gwIsoQ_Out_c hd a₀).continuous.add
      (continuous_const.smul ((gwIsoQ_repEv hd _).continuous.sub
        (gwIsoQ_Out_c hd a₀).continuous))

variable (hd) in
/-- **The splicing at `a₀` as a bounded operator** `(H^{3,d}(ℝ × S¹))ⁿ → H^{3,δ₀}_c`
(level `0`), for every weight `d ≥ 0`. -/
def gwIsoQ_Out : Z →L[ℝ] SE 0 :=
  gwIsoQ_clmOfSep (fun y : S2 => gwIsoMix_evalCLM hD y)
    (fun v v' hv => gwIsoU_eta_inj hD (funext fun y => hv y))
    (gwIsoQ_OutLin hD hS hF hβ ha0 ha1 hd)
    (fun y => by
      have e : (fun h : Z => gwIsoMix_evalCLM hD y (gwIsoQ_OutLin hD hS hF hβ ha0 ha1 hd h)) =
          fun h => gwIsoQ_Out_sec β a₀ h y := funext fun h => by
        rw [gwIsoMix_evalCLM_apply]
        exact congrFun (gwIsoQ_OutVec_eta hD hS hF hβ ha0 ha1 h) y
      rw [e]
      exact gwIsoQ_Out_sec_continuous_apply y)

lemma gwIsoQ_Out_apply (h : Z) :
    gwIsoQ_Out hD hS hF hβ ha0 ha1 hd h = gwIsoQ_OutVec hD hS hF hβ ha0 ha1 h := rfl

/-- **`η_{Out h}` is the splice of `gwIsoQ_rep h` with its circle average at the middle of the
neck.** -/
theorem gwIsoQ_Out_eta (h : Z) :
    gwIsoU_eta hD (gwIsoQ_Out hD hS hF hβ ha0 ha1 hd h) =
      gwIsoQ_spl β (glLength a₀) (gwIsoQ_Out_cst hd ((glLength a₀ + 2) / 2) h)
        (gwIsoQ_rep h) :=
  gwIsoQ_OutVec_eta hD hS hF hβ ha0 ha1 h

/-! ## 4. The preimage identity -/

include hβ ha0 ha1 in
/-- **If the representative of `h` agrees with the lift of `f` on the band
`|Re ζ| ≤ R₀/2 + 3`, the section of `h` is the section spliced from `f`.** -/
theorem gwIsoQ_Out_sec_eq {f : (gwIsoT_surf ha0 (ha)).S → E} (h : Z)
    (hb : ∀ ζ : ℂ, |ζ.re| ≤ glLength a₀ / 2 + 3 → gwIsoQ_rep h ζ = gwIsoIS_W ha0 (ha) f ζ) :
    gwIsoQ_Out_sec β a₀ h = gwIsoIS_eta ha0 (ha) β f := by
  have hR := four_lt_glLength ha0 (ha)
  have hLP : (gwIsoT_P a₀).L = glLength a₀ + 2 := gwIsoT_P_L ha0 (ha)
  have hc : gwIsoQ_Out_c hd a₀ h = gwIsoIS_c ha0 (ha) f := by
    rw [gwIsoQ_Out_c, gwIsoQ_Out_cst_eq, gwIsoIS_c, hLP]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => hb _ ?_
    rw [abs_of_nonneg (by linarith)]
    linarith
  rw [← gwIsoQ_spl_eta, gwIsoQ_Out_sec, hc]
  funext y
  by_cases hy : y = pt 2 ∨ y = -pt 2
  · simp only [gwIsoQ_spl, if_pos hy]
  · simp only [gwIsoQ_spl, if_neg hy, gwIsoQ_splHat]
    set ζ : ℂ := -(Complex.log (nodeU_chart y)) / (2 * Real.pi)
    by_cases hζ : |ζ.re| ≤ glLength a₀ / 2 + 3
    · rw [hb ζ hζ]
    · rcases le_or_gt 0 ζ.re with h0 | h0
      · rw [abs_of_nonneg h0] at hζ
        rw [gwIsoIS_m_hi hβ _ (by linarith) (by linarith), zero_smul, zero_smul]
      · rw [abs_of_neg h0] at hζ
        rw [gwIsoIS_m_lo hβ _ (by linarith) (by linarith), zero_smul, zero_smul]

include hβ ha0 ha1 in
/-- **The preimage identity**: under the same agreement, `η_{Out h} = gwIsoIS_eta f`. -/
theorem gwIsoQ_Out_pre {f : (gwIsoT_surf ha0 (ha)).S → E} (h : Z)
    (hb : ∀ ζ : ℂ, |ζ.re| ≤ glLength a₀ / 2 + 3 → gwIsoQ_rep h ζ = gwIsoIS_W ha0 (ha) f ζ) :
    gwIsoU_eta hD (gwIsoQ_Out hD hS hF hβ ha0 ha1 hd h) = gwIsoIS_eta ha0 (ha) β f :=
  (gwIsoQ_OutVec_eta hD hS hF hβ ha0 ha1 h).trans (gwIsoQ_Out_sec_eq hF hβ ha0 ha1 h hb)

/-- **Under the same agreement, `Out h` is the vector `gwIsoIC_vec f` spliced from `f`.** -/
theorem gwIsoQ_Out_eq_vec {f : (gwIsoT_surf ha0 (ha)).S → E} (h : Z)
    (hf : ∀ x : (gwIsoT_surf ha0 (ha)).S, SobInvHloc 3 f x)
    (hb : ∀ ζ : ℂ, |ζ.re| ≤ glLength a₀ / 2 + 3 → gwIsoQ_rep h ζ = gwIsoIS_W ha0 (ha) f ζ) :
    gwIsoQ_Out hD hS hF hβ ha0 ha1 hd h = gwIsoIC_vec hD hS hF hβ ha0 ha1 hf :=
  gwIsoU_eta_inj hD ((gwIsoQ_Out_pre hD hS hF hβ ha0 ha1 h hb).trans
    (gwIsoIC_eta_vec hD hS hF hβ ha0 ha1 hf).symm)

/-- **`Out h` is a preimage for `(b, v)`** when `gwIsoQ_rep h` agrees on the band with the lift
of `⊕_b η_v ∘ φ_b⁻¹`. -/
theorem gwIsoQ_Out_isPre {b : ℂ} (hW : b ∈ gwIsoPa_W a₀) (v : SE 0) (h : Z)
    (hb : ∀ ζ : ℂ, |ζ.re| ≤ glLength a₀ / 2 + 3 → gwIsoQ_rep h ζ =
      gwIsoIS_W ha0 (ha) (gwIsoMix_pull (β := β) ha0 (ha) (gwIsoPa_W_ne hW) hW.2.1
        (gwIsoU_eta hD v)) ζ) :
    gwIsoMixU_Pre (β := β) hD hF ha0 ha1 hW v (gwIsoQ_Out hD hS hF hβ ha0 ha1 hd h) := by
  rw [gwIsoQ_Out_eq_vec hD hS hF hβ ha0 ha1 h
    (gwIsoMix_pull_sobInvHloc ha0 (ha) hβ (gwIsoPa_W_ne hW) hW.2.1 (gwIsoG_sec_eta hD hS v)) hb]
  exact gwIsoMixU_pre_vec hD hS hF hβ ha0 ha1 hW v

end Out

/-! ## 5. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma gwIsoQ_rep_zero :
    gwIsoQ_rep (0 : Fin (Module.finrank ℝ E) → H 3 (le_refl (0 : ℝ))) = (0 : ℂ → E) := by
  funext ζ
  rw [← gwIsoQ_repEv_apply, map_zero, Pi.zero_apply]

/-- **All hypotheses are satisfiable**: for the data of `gwIsoMix_witness` and the cut-off
`stdCutoff`, the band agreement of `gwIsoQ_Out_pre` holds for `h = 0` and `f = 0`, and then
`η_{Out 0}` is the section spliced from `f = 0`. -/
theorem gwIsoQ_Out_witness :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E)))
      (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1)
      (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ) (ha0 : a₀ ≠ 0)
      (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
      (∀ ζ : ℂ, |ζ.re| ≤ glLength a₀ / 2 + 3 →
        gwIsoQ_rep (0 : Fin (Module.finrank ℝ E) → H 3 (le_refl (0 : ℝ))) ζ =
          gwIsoIS_W ha0 (gwIsoKP_a1_half hF ha1) (fun _ => (0 : E)) ζ) ∧
      gwIsoU_eta hD (gwIsoQ_Out hD hS hF isCutoff_stdCutoff ha0 ha1 (le_refl (0 : ℝ)) 0) =
        gwIsoIS_eta ha0 (gwIsoKP_a1_half hF ha1) stdCutoff (fun _ => (0 : E)) := by
  obtain ⟨A, -, -, hD, hS, hF, a₀, ha0, ha1, -⟩ := gwIsoMix_witness (E := E)
  have hb : ∀ ζ : ℂ, |ζ.re| ≤ glLength a₀ / 2 + 3 →
      gwIsoQ_rep (0 : Fin (Module.finrank ℝ E) → H 3 (le_refl (0 : ℝ))) ζ =
        gwIsoIS_W ha0 (gwIsoKP_a1_half hF ha1) (fun _ => (0 : E)) ζ := fun ζ _ => by
    rw [gwIsoQ_rep_zero]; rfl
  exact ⟨A, hD, hS, hF, a₀, ha0, ha1, hb,
    gwIsoQ_Out_pre hD hS hF isCutoff_stdCutoff ha0 ha1 0 hb⟩

end Witness

end GWMemoir
