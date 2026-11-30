import GWMemoir.GwIsoMixCont
import GWMemoir.GwIsoIsoRep
import GWMemoir.GwIsoQClosed

/-!
# The reading `In` of a section of `S²` in the logarithmic coordinates of the neck

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the splicing
isomorphism, pp. 45–47) and the space `H^{3,δ₀}_c(S, u*TQ)` of p. 66, at the self-node of
`sphereNode`, for the locally uniform bound behind Theorem 3.13 (`GwIsoMixU_PreBound`).

The preimages of the glued maps factor as `v ↦ Out (Sh_b (In v))` (`GWMemoir.GwIsoQFactor`).
This file gives the first factor.  For `v ∈ H^{3,δ₀}_c` (level `0`) write `η_v` for the
section of `S²` it represents, `χ = nodeU_chart` and

  `Ĥ_v(ζ) = η_v(χ⁻¹(e^{-2πζ}))`, `ζ ∈ ℂ`,

the reading of `η_v` in the logarithmic coordinate of the node at `e₂`; it is `i`-periodic.  With
a smooth cut-off `ρ = ρ_{S₁}` equal to `1` on `|s| ≤ S₁` and to `0` on `|s| ≥ S₁ + 1`, the
`k`-th coordinate of the reading,

  `(s, t) ↦ ρ(s) · e_k*(Ĥ_v(s + it))`,

lies in `H^{3,d}(ℝ × S¹)` for every weight `d ≥ 0`.  The reading does not depend on the gluing
parameter, so its bound need not be explicit: it is linear (the chosen elements are unique) and
continuous by the closed-graph criterion `gwIsoQ_continuous_of_ae`, since the point values
`v ↦ η_v(y)` are continuous on level `0` (`gwIsoMix_evalCLM`).

* `gwIsoQ_rho`: the cut-off `ρ_{S₁}(s) = τ(S₁ + 1 - s) τ(S₁ + 1 + s)`, `τ` the smooth
  transition.
* `gwIsoQ_Hhat`: the reading `Ĥ`; `gwIsoQ_Hhat_add_intI` (periodicity),
  `gwIsoQ_Hhat_sobInvAt` (locally `H³` on `ℂ`), `gwIsoQ_Hhat_sobInvAt_cyl` (the same on the
  strip), `gwIsoQ_Hhat_continuous`.
* **`gwIsoQ_in_exists`**: the coordinates of the reading lie in `H^{3,d}`.
* **`gwIsoQ_In`**: the bounded operator `H^{3,δ₀}_c → (H^{3,d})^n`, `n = dim E`;
  **`gwIsoQ_In_ae`**: its coordinates are the coordinates of the reading almost everywhere;
  `gwIsoQ_In_eq_of_ae`: they are the only such elements.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The cut-off `ρ` -/

section Rho

/-- **The cut-off** `ρ_{S₁}(s) = τ(S₁ + 1 - s) τ(S₁ + 1 + s)`, with `τ` the smooth transition
(`0` on `(-∞, 0]`, `1` on `[1, ∞)`): smooth, `1` on `|s| ≤ S₁`, `0` on `|s| ≥ S₁ + 1`. -/
def gwIsoQ_rho (S₁ s : ℝ) : ℝ :=
  Real.smoothTransition (S₁ + 1 - s) * Real.smoothTransition (S₁ + 1 + s)

lemma gwIsoQ_rho_contDiff (S₁ : ℝ) : ContDiff ℝ ∞ (gwIsoQ_rho S₁) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

lemma gwIsoQ_rho_one {S₁ s : ℝ} (hs : |s| ≤ S₁) : gwIsoQ_rho S₁ s = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  rw [gwIsoQ_rho, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

lemma gwIsoQ_rho_zero {S₁ s : ℝ} (hs : S₁ + 1 ≤ |s|) : gwIsoQ_rho S₁ s = 0 := by
  rcases le_or_gt 0 s with h | h
  · rw [abs_of_nonneg h] at hs
    rw [gwIsoQ_rho, Real.smoothTransition.zero_of_nonpos (x := S₁ + 1 - s) (by linarith),
      zero_mul]
  · rw [abs_of_neg h] at hs
    rw [gwIsoQ_rho, Real.smoothTransition.zero_of_nonpos (x := S₁ + 1 + s) (by linarith),
      mul_zero]

lemma gwIsoQ_rho_zero_of_notMem {S₁ s : ℝ} (hs : s ∉ Icc (-(S₁ + 1)) (S₁ + 1)) :
    gwIsoQ_rho S₁ s = 0 := by
  refine gwIsoQ_rho_zero ?_
  simp only [mem_Icc, not_and_or, not_le] at hs
  rcases hs with hs | hs
  · linarith [neg_le_abs s]
  · linarith [le_abs_self s]

lemma gwIsoQ_rho_nonneg (S₁ s : ℝ) : 0 ≤ gwIsoQ_rho S₁ s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma gwIsoQ_rho_le_one (S₁ s : ℝ) : gwIsoQ_rho S₁ s ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

end Rho

/-! ## 2. The reading `Ĥ` -/

section Hhat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The reading of `η` in the logarithmic coordinate of the node at `e₂`**:
`Ĥ(ζ) = η(χ⁻¹(e^{-2πζ}))`, `χ = nodeU_chart`. -/
def gwIsoQ_Hhat (η : S2 → E) (ζ : ℂ) : E :=
  η (nodeU_chart.symm (Complex.exp (-2 * Real.pi * ζ)))

lemma gwIsoQ_Hhat_mk (η : S2 → E) (s t : ℝ) :
    gwIsoQ_Hhat η ⟨s, t⟩ = η (nodeU_chart.symm (expPolar (s, t))) := by
  rw [gwIsoQ_Hhat, expPolar_def, Complex.mk_eq_add_mul_I]

/-- **`Ĥ` is `i`-periodic.** -/
lemma gwIsoQ_Hhat_add_intI (η : S2 → E) (ζ : ℂ) (n : ℤ) :
    gwIsoQ_Hhat η (ζ + n * Complex.I) = gwIsoQ_Hhat η ζ := by
  have h : Complex.exp (-2 * Real.pi * (n * Complex.I)) = 1 :=
    Complex.exp_eq_one_iff.2 ⟨-n, by push_cast; ring⟩
  simp only [gwIsoQ_Hhat, mul_add, Complex.exp_add, h, mul_one]

lemma gwIsoQ_Hhat_add_I (η : S2 → E) (ζ : ℂ) :
    gwIsoQ_Hhat η (ζ + Complex.I) = gwIsoQ_Hhat η ζ := by
  simpa using gwIsoQ_Hhat_add_intI η ζ 1

lemma gwIsoQ_Hhat_add (η η' : S2 → E) :
    gwIsoQ_Hhat (η + η') = gwIsoQ_Hhat η + gwIsoQ_Hhat η' := rfl

lemma gwIsoQ_Hhat_smul (c : ℝ) (η : S2 → E) :
    gwIsoQ_Hhat (c • η) = c • gwIsoQ_Hhat η := rfl

lemma gwIsoQ_Hhat_continuous {η : S2 → E} (hη : Continuous η) :
    Continuous (gwIsoQ_Hhat η) := by
  have hc : Continuous fun w : ℂ => nodeU_chart.symm w :=
    continuousOn_univ.1 nodeU_chart.continuousOn_symm
  exact hη.comp (hc.comp (Complex.continuous_exp.comp (continuous_const.mul continuous_id)))

end Hhat

section HhatSob

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {η : S2 → E}

/-- **`Ĥ` is locally `H³` at every point of `ℂ`** (`η` is locally `H³` off `±e₂`, and
`χ⁻¹(e^{-2πζ})` avoids `±e₂`). -/
lemma gwIsoQ_Hhat_sobInvAt (hη : GwIsoGSec η) (ζ : ℂ) :
    SobInvAt sobInv_Lℂ 3 (gwIsoQ_Hhat η) ζ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have := gwIsoG_sobInvAt_exp (f := fun w => η (nodeU_chart.symm w)) (c := -2 * Real.pi)
    (d := 0) (ζ₀ := ζ) (mul_ne_zero (by norm_num) hpi)
    (gwIsoG_chi hη (Complex.exp_ne_zero _))
  refine this.congr (Eventually.of_forall fun ξ => ?_)
  simp only [add_zero, gwIsoQ_Hhat]

/-- **The same on the strip**: `(s, t) ↦ Ĥ(s + it)` is of class `SobInvAt 3` everywhere. -/
lemma gwIsoQ_Hhat_sobInvAt_cyl (hη : GwIsoGSec η) (p : ℝ × ℝ) :
    SobInvAt saGL 3 (fun q : ℝ × ℝ => gwIsoQ_Hhat η ⟨q.1, q.2⟩) p := by
  have := gwIsoIR_sobInvAt_expPolar (g := fun w => η (nodeU_chart.symm w))
    (gwIsoG_chi hη (expPolar_ne_zero p))
  refine this.congr (Eventually.of_forall fun q => ?_)
  simp only [comp_apply]
  rw [gwIsoQ_Hhat_mk]

end HhatSob

/-! ## 3. The reading as a bounded operator -/

section In

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "nE" => Module.finrank ℝ E

/-- **The `k`-th coordinate of the reading**, `(s, t) ↦ ρ_{S₁}(s) · e_k*(Ĥ(s + it))`. -/
def gwIsoQ_InF (S₁ : ℝ) (η : S2 → E) (k : Fin nE) (p : ℝ × ℝ) : ℝ :=
  gwIsoQ_rho S₁ p.1 * crd k (gwIsoQ_Hhat η ⟨p.1, p.2⟩)

lemma gwIsoQ_InF_add (S₁ : ℝ) (η η' : S2 → E) (k : Fin nE) (p : ℝ × ℝ) :
    gwIsoQ_InF S₁ (η + η') k p = gwIsoQ_InF S₁ η k p + gwIsoQ_InF S₁ η' k p := by
  simp only [gwIsoQ_InF, gwIsoQ_Hhat_add, Pi.add_apply, map_add, mul_add]

lemma gwIsoQ_InF_smul (S₁ c : ℝ) (η : S2 → E) (k : Fin nE) (p : ℝ × ℝ) :
    gwIsoQ_InF S₁ (c • η) k p = c • gwIsoQ_InF S₁ η k p := by
  simp only [gwIsoQ_InF, gwIsoQ_Hhat_smul, Pi.smul_apply, map_smul, smul_eq_mul]
  ring

/-- On `|s| ≤ S₁` the coordinate is `e_k*(Ĥ(s + it))`. -/
lemma gwIsoQ_InF_of_le {S₁ : ℝ} (η : S2 → E) (k : Fin nE) {p : ℝ × ℝ} (hp : |p.1| ≤ S₁) :
    gwIsoQ_InF S₁ η k p = crd k (gwIsoQ_Hhat η ⟨p.1, p.2⟩) := by
  rw [gwIsoQ_InF, gwIsoQ_rho_one hp, one_mul]

/-- The coordinate of the reading of a continuous section is continuous. -/
lemma gwIsoQ_InF_cont (S₁ : ℝ) {η : S2 → E} (hη : Continuous η) (k : Fin nE) :
    Continuous (gwIsoQ_InF S₁ η k) := by
  have hm : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  exact ((gwIsoQ_rho_contDiff S₁).continuous.comp continuous_fst).mul
    ((crdL k).continuous.comp ((gwIsoQ_Hhat_continuous hη).comp hm))

/-- **The coordinates of the reading of a section continuous and locally `H³` off `±e₂` lie in
`H^{3,d}(ℝ × S¹)`**, for every `S₁` and every weight `d ≥ 0` (`gwIsoIL_good_per`: they are
`1`-periodic in `t` and vanish for `|s| ≥ S₁ + 1`). -/
theorem gwIsoQ_InF_exists (S₁ : ℝ) {η : S2 → E} (hη : GwIsoGSec η) (k : Fin nE) {d : ℝ}
    (hd : 0 ≤ d) : ∃ u : H 3 hd, (valCLM 3 hd u : ℝ × ℝ → ℝ) =ᵐ[cyl] gwIsoQ_InF S₁ η k := by
  have hper : ∀ s t (n : ℤ), gwIsoQ_InF S₁ η k (s, t + n) = gwIsoQ_InF S₁ η k (s, t) := by
    intro s t n
    change gwIsoQ_rho S₁ s * crd k (gwIsoQ_Hhat η ⟨s, t + n⟩) =
      gwIsoQ_rho S₁ s * crd k (gwIsoQ_Hhat η ⟨s, t⟩)
    rw [gwIsoQ_Hhat_mk, gwIsoQ_Hhat_mk, expPolar_add_int]
  have hF0 : ∀ x : ℝ × ℝ, x.1 ∉ Icc (-(S₁ + 1)) (S₁ + 1) → gwIsoQ_InF S₁ η k x = 0 :=
    fun x hx => by rw [gwIsoQ_InF, gwIsoQ_rho_zero_of_notMem hx, zero_mul]
  have hF : ∀ z, SobInvAt saGL 3 (gwIsoQ_InF S₁ η k) z := fun z =>
    (gwIsoIR_sobInvAt_clm (gwIsoQ_Hhat_sobInvAt_cyl hη z) (crdL k)).smul
      (h := fun p : ℝ × ℝ => gwIsoQ_rho S₁ p.1)
      (Eventually.of_forall fun _ => ((gwIsoQ_rho_contDiff S₁).comp contDiff_fst).contDiffAt)
  exact gwIsoIL_good_per hper hF0 hF hd

include hS in
/-- **The reading of `η_v` lies in `H^{3,d}`** (the statement of the plan, for every weight). -/
theorem gwIsoQ_in_exists (S₁ : ℝ) (v : SE 0) (k : Fin nE) {d : ℝ} (hd : 0 ≤ d) :
    ∃ u : H 3 hd, (valCLM 3 hd u : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => gwIsoQ_rho S₁ p.1 * crd k (gwIsoQ_Hhat (gwIsoU_eta hD v) ⟨p.1, p.2⟩) :=
  gwIsoQ_InF_exists S₁ (gwIsoG_sec_eta hD hS v) k hd

lemma gwIsoQ_In_val_eq {d : ℝ} {hd : 0 ≤ d} (u : H 3 hd) : H.val u = valCLM 3 hd u := rfl

/-- The chosen element of `H^{3,d}`. -/
def gwIsoQ_InU (S₁ : ℝ) {d : ℝ} (hd : 0 ≤ d) (v : SE 0) (k : Fin nE) : H 3 hd :=
  (gwIsoQ_InF_exists S₁ (gwIsoG_sec_eta hD hS v) k hd).choose

lemma gwIsoQ_InU_ae (S₁ : ℝ) {d : ℝ} (hd : 0 ≤ d) (v : SE 0) (k : Fin nE) :
    (valCLM 3 hd (gwIsoQ_InU hD hS S₁ hd v k) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      gwIsoQ_InF S₁ (gwIsoU_eta hD v) k :=
  (gwIsoQ_InF_exists S₁ (gwIsoG_sec_eta hD hS v) k hd).choose_spec

/-- **Uniqueness**: an element of `H^{3,d}` equal to the reading almost everywhere is the chosen
one. -/
lemma gwIsoQ_InU_eq_of_ae (S₁ : ℝ) {d : ℝ} (hd : 0 ≤ d) (v : SE 0) (k : Fin nE) {u : H 3 hd}
    (hu : (valCLM 3 hd u : ℝ × ℝ → ℝ) =ᵐ[cyl] gwIsoQ_InF S₁ (gwIsoU_eta hD v) k) :
    gwIsoQ_InU hD hS S₁ hd v k = u :=
  valCLM_injective (Lp.ext ((gwIsoQ_InU_ae hD hS S₁ hd v k).trans hu.symm))

/-- The `k`-th coordinate of the reading, as a linear map. -/
def gwIsoQ_InLin (S₁ : ℝ) {d : ℝ} (hd : 0 ≤ d) (k : Fin nE) : SE 0 →ₗ[ℝ] H 3 hd where
  toFun v := gwIsoQ_InU hD hS S₁ hd v k
  map_add' v v' := by
    refine gwIsoQ_InU_eq_of_ae hD hS S₁ hd _ k ((val_add_ae _ _).trans ?_)
    filter_upwards [gwIsoQ_InU_ae hD hS S₁ hd v k, gwIsoQ_InU_ae hD hS S₁ hd v' k] with p h2 h3
    rw [gwIsoQ_In_val_eq, gwIsoQ_In_val_eq, h2, h3, gwIsoIC_eta_add hD v v']
    exact (gwIsoQ_InF_add S₁ _ _ k p).symm
  map_smul' c v := by
    refine gwIsoQ_InU_eq_of_ae hD hS S₁ hd _ k ((val_smul_ae _ _).trans ?_)
    filter_upwards [gwIsoQ_InU_ae hD hS S₁ hd v k] with p h2
    rw [gwIsoQ_In_val_eq, h2, RingHom.id_apply, gwIsoIC_eta_smul hD c v]
    exact (gwIsoQ_InF_smul S₁ c _ k p).symm

/-- The point values of the reading depend continuously on `v` (`gwIsoMix_evalCLM`). -/
lemma gwIsoQ_InF_continuous (S₁ : ℝ) (k : Fin nE) (p : ℝ × ℝ) :
    Continuous fun v : SE 0 => gwIsoQ_InF S₁ (gwIsoU_eta hD v) k p :=
  continuous_const.mul ((crdL k).continuous.comp
    (gwIsoMix_evalCLM hD
      (nodeU_chart.symm (Complex.exp (-2 * Real.pi * (⟨p.1, p.2⟩ : ℂ))))).continuous)

/-- The `k`-th coordinate of the reading, as a bounded operator (closed graph,
`gwIsoQ_continuous_of_ae`). -/
def gwIsoQ_InK (S₁ : ℝ) {d : ℝ} (hd : 0 ≤ d) (k : Fin nE) : SE 0 →L[ℝ] H 3 hd :=
  gwIsoQ_clmOfAe (gwIsoQ_InLin hD hS S₁ hd k) (fun v => gwIsoQ_InF S₁ (gwIsoU_eta hD v) k)
    (fun v => gwIsoQ_InU_ae hD hS S₁ hd v k) (gwIsoQ_InF_continuous hD S₁ k)

/-- **The reading `In : H^{3,δ₀}_c → (H^{3,d})^n`** (level `0`, `n = dim E`),
`v ↦ (ρ_{S₁}(s) · e_k*(Ĥ_v(s + it)))_k`: a bounded operator independent of the gluing
parameter. -/
def gwIsoQ_In (S₁ : ℝ) {d : ℝ} (hd : 0 ≤ d) : SE 0 →L[ℝ] (Fin nE → H 3 hd) :=
  ContinuousLinearMap.pi fun k => gwIsoQ_InK hD hS S₁ hd k

lemma gwIsoQ_In_apply (S₁ : ℝ) {d : ℝ} (hd : 0 ≤ d) (v : SE 0) (k : Fin nE) :
    gwIsoQ_In hD hS S₁ hd v k = gwIsoQ_InU hD hS S₁ hd v k := rfl

/-- **The coordinates of `In v` are the coordinates of the reading almost everywhere.** -/
theorem gwIsoQ_In_ae (S₁ : ℝ) {d : ℝ} (hd : 0 ≤ d) (v : SE 0) (k : Fin nE) :
    (valCLM 3 hd (gwIsoQ_In hD hS S₁ hd v k) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => gwIsoQ_rho S₁ p.1 * crd k (gwIsoQ_Hhat (gwIsoU_eta hD v) ⟨p.1, p.2⟩) :=
  gwIsoQ_InU_ae hD hS S₁ hd v k

/-- **Uniqueness**: `In v` is the only tuple whose coordinates are the coordinates of the
reading almost everywhere. -/
theorem gwIsoQ_In_eq_of_ae (S₁ : ℝ) {d : ℝ} (hd : 0 ≤ d) (v : SE 0) {u : Fin nE → H 3 hd}
    (hu : ∀ k, (valCLM 3 hd (u k) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => gwIsoQ_rho S₁ p.1 * crd k (gwIsoQ_Hhat (gwIsoU_eta hD v) ⟨p.1, p.2⟩)) :
    gwIsoQ_In hD hS S₁ hd v = u :=
  funext fun k => gwIsoQ_InU_eq_of_ae hD hS S₁ hd v k (hu k)

end In

/-! ## 4. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The hypotheses are satisfiable**: the data of `gwIsoMix_witness` carry the reading, for
every `S₁` and every weight. -/
theorem gwIsoQ_In_witness :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E)))
      (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1)
      (hS : gwIso2_IsStd A),
      ∀ (S₁ : ℝ) {d : ℝ} (hd : 0 ≤ d)
        (v : sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD 0)
        (k : Fin (Module.finrank ℝ E)),
        (valCLM 3 hd (gwIsoQ_In hD hS S₁ hd v k) : ℝ × ℝ → ℝ) =ᵐ[cyl]
          fun p => gwIsoQ_rho S₁ p.1 * crd k (gwIsoQ_Hhat (gwIsoU_eta hD v) ⟨p.1, p.2⟩) := by
  obtain ⟨A, -, -, hD, hS, -⟩ := gwIsoMix_witness (E := E)
  exact ⟨A, hD, hS, fun S₁ _ hd v k => gwIsoQ_In_ae hD hS S₁ hd v k⟩

end Witness

end GWMemoir
