import GWMemoir.SobolevCompNC1Sc
import GWMemoir.ParamIntegralContDiff

/-!
# The shifted composition with a parameter: Lipschitz in the parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (2), (3)
(pp. 107, 165–169): the shifted composition `G(c + r) - G(c)` depends on the constant `c` as
well as on `r`.  For a smooth `F : ℝᵖ × ℝⁿ → ℝ` and the parametric shift
`F(q, c + r) - F(q, c)` (`sobCompNC1J_shP`):

* **Hadamard's lemma with parameters** (`sobCompNC1J_hadamard`):
  `F(q, z) - F(q', z) = Σ_j (q - q')_j W_j(q, q', z)` with
  `W_j(q, q', z) = ∫₀¹ ∂_{q_j} F(q' + s(q - q'), z) ds` smooth (`sobCompNC1J_contDiff_W`, from
  `paramInt_contDiff`).
* **Lipschitz in the parameter** (`sobCompNC1J_shP_lip`):
  `‖F(q, c + r) - F(q, c) - (F(q', c + r) - F(q', c))‖_{k,δ} ≤ C ‖q - q'‖ ‖r‖` for `q, q', c`
  and `r` bounded.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory Finset
open Polyfold Polyfold.CylinderSobolev GWMemoir.SobAlg GWMemoir.SobCompN

noncomputable section

namespace GWMemoir.SobCompNC1

variable {n p : ℕ}

/-! ## 1. Hadamard's lemma with parameters -/

/-- The unit vector `e_j` of `ℝᵖ`. -/
def sobCompNC1J_e (j : Fin p) : Fin p → ℝ := fun j' => if j = j' then 1 else 0

/-- `W_j(q, q', z) = ∫₀¹ ∂_{q_j} F(q' + s(q - q'), z) ds`. -/
def sobCompNC1J_W (F : (Fin p → ℝ) × (Fin n → ℝ) → ℝ) (j : Fin p)
    (x : ((Fin p → ℝ) × (Fin p → ℝ)) × (Fin n → ℝ)) : ℝ :=
  ∫ s in (0 : ℝ)..1, fderiv ℝ F (x.1.2 + s • (x.1.1 - x.1.2), x.2) (sobCompNC1J_e j, 0)

lemma sobCompNC1J_contDiff_W {F : (Fin p → ℝ) × (Fin n → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (j : Fin p) : ContDiff ℝ ∞ (sobCompNC1J_W F j) := by
  have hγ : ContDiff ℝ ∞ fun y : (((Fin p → ℝ) × (Fin p → ℝ)) × (Fin n → ℝ)) × ℝ =>
      ((y.1.1.2 + y.2 • (y.1.1.1 - y.1.1.2), y.1.2) : (Fin p → ℝ) × (Fin n → ℝ)) := by
    fun_prop
  exact paramInt_contDiff
    (((hF.fderiv_right (m := ∞) le_rfl).comp hγ).clm_apply contDiff_const)

/-- **Hadamard's lemma with parameters**. -/
lemma sobCompNC1J_hadamard {F : (Fin p → ℝ) × (Fin n → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (q q' : Fin p → ℝ) (z : Fin n → ℝ) :
    F (q, z) - F (q', z) = ∑ j, (q - q') j * sobCompNC1J_W F j ((q, q'), z) := by
  set γ : ℝ → (Fin p → ℝ) × (Fin n → ℝ) := fun s => (q' + s • (q - q'), z)
  have hγ : ∀ s, HasDerivAt γ (q - q', (0 : Fin n → ℝ)) s := fun s => by
    have h1 := ((hasDerivAt_id s).smul_const (q - q')).const_add q'
    simp only [one_smul] at h1
    exact h1.prodMk (hasDerivAt_const s z)
  have hdF := hF.differentiable (by simp)
  have hd : ∀ s, HasDerivAt (fun s => F (γ s)) (fderiv ℝ F (γ s) (q - q', 0)) s := fun s =>
    (hdF (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)
  have hγc : Continuous γ := by fun_prop
  have hcont : ∀ v, Continuous fun s => fderiv ℝ F (γ s) v := fun v =>
    ((hF.continuous_fderiv (by simp)).comp hγc).clm_apply continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((hcont _).intervalIntegrable 0 1)
  have e1 : γ 1 = (q, z) := by simp [γ]
  have e0 : γ 0 = (q', z) := by simp [γ]
  rw [e1, e0] at hftc
  rw [← hftc]
  have hv : ((q - q', (0 : Fin n → ℝ)) : (Fin p → ℝ) × (Fin n → ℝ)) =
      ∑ j, (q - q') j • ((sobCompNC1J_e j, 0) : (Fin p → ℝ) × (Fin n → ℝ)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      simp only [Prod.smul_fst]
      exact pi_eq_sum_univ (q - q')
    · rw [Prod.snd_sum]
      simp
  have hpt : ∀ s, fderiv ℝ F (γ s) (q - q', 0) =
      ∑ j, (q - q') j * fderiv ℝ F (γ s) (sobCompNC1J_e j, 0) := fun s => by
    rw [hv, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum fun j _ =>
    ((hcont _).const_mul _).intervalIntegrable 0 1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul]
  rfl

/-! ## 2. The parametric shift and its Lipschitz bound in the parameter -/

/-- `((q, c), y) ↦ F(q, c + y) - F(q, c)`. -/
def sobCompNC1J_shF (F : (Fin p → ℝ) × (Fin n → ℝ) → ℝ)
    (z : ((Fin p → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)) : ℝ :=
  F (z.1.1, z.1.2 + z.2) - F z.1

lemma sobCompNC1J_contDiff_shF {F : (Fin p → ℝ) × (Fin n → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (sobCompNC1J_shF F) := by
  unfold sobCompNC1J_shF
  have h1 : ContDiff ℝ ∞ fun z : ((Fin p → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
      ((z.1.1, z.1.2 + z.2) : (Fin p → ℝ) × (Fin n → ℝ)) := by fun_prop
  exact (hF.comp h1).sub (hF.comp contDiff_fst)

lemma sobCompNC1J_shF_zero (F : (Fin p → ℝ) × (Fin n → ℝ) → ℝ) :
    ∀ c, sobCompNC1J_shF F (c, 0) = 0 := fun c => by simp [sobCompNC1J_shF]

section Shift

variable {δ : ℝ} {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ) {F : (Fin p → ℝ) × (Fin n → ℝ) → ℝ}
  (hF : ContDiff ℝ ∞ F)

/-- **`F(q, c + r) - F(q, c)`** in `H^{k,δ}`, for `(q, c) ∈ ℝᵖ × ℝⁿ`. -/
def sobCompNC1J_shP (qc : (Fin p → ℝ) × (Fin n → ℝ)) (r : Fin n → H k hδ) : H k hδ :=
  sobCompN_compH hk hδ (sobCompNC1J_contDiff_shF hF) (sobCompNC1J_shF_zero F) qc r

lemma sobCompNC1J_val_shP (qc : (Fin p → ℝ) × (Fin n → ℝ)) (r : Fin n → H k hδ) :
    (H.val (sobCompNC1J_shP hk hδ hF qc r) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => F (qc.1, qc.2 + fun m => H.val (r m) x) - F qc :=
  sobCompN_val_compH hk hδ (sobCompNC1J_contDiff_shF hF) (sobCompNC1J_shF_zero F) qc r

/-- `W_j` with its first two arguments as a parameter in `ℝᵖ × ℝᵖ`, and the second
factor of `ℝᵖ × ℝⁿ` replaced by the pair. -/
def sobCompNC1J_Wq (F : (Fin p → ℝ) × (Fin n → ℝ) → ℝ) (j : Fin p)
    (z : (((Fin p → ℝ) × (Fin p → ℝ)) × (Fin n → ℝ)) × (Fin n → ℝ)) : ℝ :=
  sobCompNC1J_W F j (z.1.1, z.1.2 + z.2) - sobCompNC1J_W F j z.1

include hF in
lemma sobCompNC1J_contDiff_Wq (j : Fin p) : ContDiff ℝ ∞ (sobCompNC1J_Wq F j) := by
  unfold sobCompNC1J_Wq
  have h1 : ContDiff ℝ ∞ fun z : (((Fin p → ℝ) × (Fin p → ℝ)) × (Fin n → ℝ)) × (Fin n → ℝ) =>
      ((z.1.1, z.1.2 + z.2) : ((Fin p → ℝ) × (Fin p → ℝ)) × (Fin n → ℝ)) := by fun_prop
  exact ((sobCompNC1J_contDiff_W hF j).comp h1).sub
    ((sobCompNC1J_contDiff_W hF j).comp contDiff_fst)

lemma sobCompNC1J_Wq_zero (F : (Fin p → ℝ) × (Fin n → ℝ) → ℝ) (j : Fin p) :
    ∀ c, sobCompNC1J_Wq F j (c, 0) = 0 := fun c => by simp [sobCompNC1J_Wq]

/-- The difference in the parameter is a combination of the shifted compositions of the
`W_j`. -/
lemma sobCompNC1J_shP_sub (q q' : Fin p → ℝ) (c : Fin n → ℝ) (r : Fin n → H k hδ) :
    sobCompNC1J_shP hk hδ hF (q, c) r - sobCompNC1J_shP hk hδ hF (q', c) r =
      ∑ j, (q - q') j • sobCompN_compH hk hδ (sobCompNC1J_contDiff_Wq hF j)
        (sobCompNC1J_Wq_zero F j) ((q, q'), c) r := by
  apply valCLM_injective
  refine Lp.ext ?_
  change (H.val (sobCompNC1J_shP hk hδ hF (q, c) r - sobCompNC1J_shP hk hδ hF (q', c) r) :
    ℝ × ℝ → ℝ) =ᵐ[cyl] H.val (∑ j, (q - q') j • sobCompN_compH hk hδ
      (sobCompNC1J_contDiff_Wq hF j) (sobCompNC1J_Wq_zero F j) ((q, q'), c) r)
  filter_upwards [val_sub_ae (sobCompNC1J_shP hk hδ hF (q, c) r)
      (sobCompNC1J_shP hk hδ hF (q', c) r),
    sobCompNC1J_val_shP hk hδ hF (q, c) r, sobCompNC1J_val_shP hk hδ hF (q', c) r,
    sobCompNC1_val_sum_ae hδ Finset.univ (fun j => (q - q') j • sobCompN_compH hk hδ
      (sobCompNC1J_contDiff_Wq hF j) (sobCompNC1J_Wq_zero F j) ((q, q'), c) r),
    ae_all_iff.2 fun j => val_smul_ae ((q - q') j) (sobCompN_compH hk hδ
      (sobCompNC1J_contDiff_Wq hF j) (sobCompNC1J_Wq_zero F j) ((q, q'), c) r),
    ae_all_iff.2 fun j => sobCompN_val_compH hk hδ (sobCompNC1J_contDiff_Wq hF j)
      (sobCompNC1J_Wq_zero F j) ((q, q'), c) r] with x h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4]
  simp only [h5, h6, smul_eq_mul, sobCompNC1J_Wq]
  rw [sub_sub_sub_comm, sobCompNC1J_hadamard hF, sobCompNC1J_hadamard hF, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The parametric shift is Lipschitz in the parameter**:
`‖F(q, c + r) - F(q, c) - (F(q', c + r) - F(q', c))‖_{k,δ} ≤ C ‖q - q'‖ ‖r‖`
for `‖q‖, ‖q'‖, ‖c‖ ≤ ρ` and `‖r‖ ≤ R`. -/
theorem sobCompNC1J_shP_lip (ρ R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ q q' : Fin p → ℝ, ∀ c : Fin n → ℝ,
    ‖q‖ ≤ ρ → ‖q'‖ ≤ ρ → ‖c‖ ≤ ρ → ∀ r : Fin n → H k hδ, ‖r‖ ≤ R →
      ‖sobCompNC1J_shP hk hδ hF (q, c) r - sobCompNC1J_shP hk hδ hF (q', c) r‖ ≤
        C * ‖q - q'‖ * ‖r‖ := by
  choose C hC0 hC using fun j : Fin p => sobCompN_bounded_compH hk hδ
    (sobCompNC1J_contDiff_Wq hF j) (sobCompNC1J_Wq_zero F j) ρ R
  refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ => hC0 j, fun q q' c hq hq' hc r hr => ?_⟩
  rw [sobCompNC1J_shP_sub]
  refine (norm_sum_le _ _).trans ?_
  have hqc : ‖(((q, q'), c) : ((Fin p → ℝ) × (Fin p → ℝ)) × (Fin n → ℝ))‖ ≤ ρ :=
    norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨hq, hq'⟩, hc⟩
  calc ∑ j, ‖(q - q') j • sobCompN_compH hk hδ (sobCompNC1J_contDiff_Wq hF j)
        (sobCompNC1J_Wq_zero F j) ((q, q'), c) r‖
      ≤ ∑ j, C j * ‖q - q'‖ * ‖r‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_smul]
        calc ‖(q - q') j‖ * _ ≤ ‖q - q'‖ * (C j * ‖r‖) :=
              mul_le_mul (norm_le_pi_norm _ j) (hC j _ hqc r hr) (norm_nonneg _)
                (norm_nonneg _)
          _ = C j * ‖q - q'‖ * ‖r‖ := by ring
    _ = (∑ j, C j) * ‖q - q'‖ * ‖r‖ := by rw [Finset.sum_mul, Finset.sum_mul]

end Shift

end GWMemoir.SobCompNC1
