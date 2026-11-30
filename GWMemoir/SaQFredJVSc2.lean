import GWMemoir.SaQFredJVSc
import GWMemoir.SobolevCompNH

/-!
# Prop 4.12 (1) at `u₀ = 0` for `P`, in `H^{2+m,δ_m}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (1) (p. 107) and
Thm 5.7 (p. 164), for the correction `P(G) = A(G) ∂_t G + A(G) J₀ ∂_s G` of
`GWMemoir.SaQFredJV`, `A(v) = ¼ Γ(v)⁻¹ (J^q(v) - J^q(0))`, `A(0) = 0`.

## Reading

1. **`A` on all of `E`** (`saQJV_At`).  The extension `J̃(v) = J^q(θ(v) v)` of `GWMemoir.SaQFredJ`
   (`saQExt`, with a cut-off `θ` equal to `1` near `0`) is smooth on `E` with
   `Γ̃(v) = ½ (1 - J̃(v) J̃(0))` invertible for every `v`, so `Ã(v) = ¼ Γ̃(v)⁻¹ (J̃(v) - J̃(0))` is
   smooth on `E` (`saQJV_contDiff_At`), `Ã(0) = 0`, and `P(G) = Ã(G) ∂_t G + Ã(G) J₀ ∂_s G`
   where `‖G‖ < saQExtRad` (`saQJV_corr_eq_At`).  In the basis of `E` its entries
   `ã^t_{kl}`, `ã^s_{kl}` are smooth functions on `ℝⁿ` vanishing at `0`, and
   `P(G)_k = Σ_l ã^t_{kl}(G) (∂_t G)_l + ã^s_{kl}(G) (∂_s G)_l` (`saQJV_corr_crd`).
2. **The multiplier estimate** (`saQJV_shiftMul`, `saQJV_shiftMulSum`): for smooth
   `a : ℝⁿ → ℝ` with `a(0) = 0`, `3 ≤ k`, `2 ≤ j ≤ k`, there is `C`, uniform for `‖c‖ ≤ ρ` and
   `‖r‖ ≤ R₀`, such that `a(c + r) g ∈ H^{j,δ}` has norm `≤ C (‖c‖ + ‖r‖) ‖g‖`, for `c ∈ ℝⁿ`
   constant, `r ∈ (H^{k,δ})ⁿ`, `g ∈ H^{j,δ}`.  Here `a(c + r) = a(c) + (a(c + r) - a(c))` with
   `|a(c)| ≤ L ‖c‖` and the second term in `H^{k,δ}` of norm `≤ C ‖r‖`
   (`sobCompN_compShift_le`), and Thm 5.7 (`exists_mul_const`) multiplies.
3. **Every level** (`saQJV_corr_level`): with `k = 3 + m`, `j = 2 + m`, if `G = c + r` with
   `r ∈ (H^{3+m,δ_m})ⁿ`, then `P(G) ∈ H^{2+m,δ_m}` with
   `‖P(G)‖ ≤ C (‖c‖ + ‖r‖) Σ_l (‖∂_t r_l‖ + ‖∂_s r_l‖)`.
4. **On the neck** (`saQJV_corr_H2_neck`): `⊕_a η = c + r` on `(1, R - 1) × S¹` with
   `c = η(x)` and `r_l ∈ H^{3,δ₀}` the glued blocks (`saQM_glGlueW`), whose derivatives are
   `∂ ⊕_a η` (`saQW_dHL_glGlueW`); `‖c‖ ≤ ‖cv‖ K ‖v‖`, so
   `‖P(⊕_a η)‖_{H^{2,δ₀}} ≤ C (‖v‖ + ‖r‖) ‖∂ ⊕_a η‖_{H^{2,δ₀}}` with `C` independent of `a`
   for `‖r‖ ≤ R₀`.  A nonzero `η` meets the hypotheses (`saQJV_corr_H2_witness`).

## What this file leaves open

* The neck reading is at level `0`: the identification of the glued blocks with `⊕_a η` is in
  the repository for level `0` (`saQM_glGlueW`, `saQW_dHL_glGlueW`); the cylinder estimate
  (`saQJV_corr_level`) holds on every level.
* `ε = C (‖v‖ + ‖r‖)`: the term `‖r‖`, the `H^{3,δ₀}` norm of the glued blocks, is bounded by
  `‖glGlueW‖ ‖v‖` for each gluing parameter; a bound of `‖glGlueW‖` uniform in `a` is not in the
  repository, so here `ε → 0` as `‖v‖ + ‖r‖ → 0`.
* Parts (2) and (3) of Prop 4.12 (the derivative in `u` and its continuity) need the
  several-variable composition in `C¹`, which is not formalized.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The multiplier estimate on `H^{j,δ}(ℝ × S¹)` -/

section Mult

variable {n : ℕ} {δ : ℝ}

/-- **The multiplier estimate**: for smooth `a : ℝⁿ → ℝ` with `a(0) = 0`, `3 ≤ k`, `2 ≤ j ≤ k`
and bounds `ρ`, `R`, there is `C ≥ 0` such that for every constant `c` with `‖c‖ ≤ ρ`, every
`r ∈ (H^{k,δ})ⁿ` with `‖r‖ ≤ R` and every `g ∈ H^{j,δ}`, `a(c + r) g` is represented by some
`w ∈ H^{j,δ}` with `‖w‖ ≤ C (‖c‖ + ‖r‖) ‖g‖`. -/
theorem saQJV_shiftMul {k j : ℕ} (hk : 3 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k) (hδ : 0 ≤ δ)
    {a : (Fin n → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a) (ha0 : a 0 = 0) (ρ R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ c : Fin n → ℝ, ‖c‖ ≤ ρ → ∀ r : Fin n → H k hδ, ‖r‖ ≤ R →
      ∀ g : H j hδ, ∃ w : H j hδ,
        (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] (fun x => a (c + fun l => H.val (r l) x) * H.val g x) ∧
        ‖w‖ ≤ C * (‖c‖ + ‖r‖) * ‖g‖ := by
  obtain ⟨C1, hC1, hS⟩ := SobCompN.sobCompN_compShift_le hk hδ ha ρ R
  obtain ⟨C2, hM⟩ := SobAlg.exists_mul_const hk hj hjk hδ hδ
  obtain ⟨L, hL⟩ := (ha.contDiffOn (s := closedBall (0 : Fin n → ℝ) (max ρ 0))
    ).exists_lipschitzOnWith (by simp) (convex_closedBall _ _) (isCompact_closedBall _ _)
  refine ⟨max C2 0 * max (L : ℝ) C1, mul_nonneg (le_max_right _ _)
    ((NNReal.coe_nonneg L).trans (le_max_left _ _)), fun c hc r hr g => ?_⟩
  set s := SobCompN.sobCompN_compShift hk hδ ha c r
  obtain ⟨w, hw, hwn⟩ := hM (a c) s g
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [hw, SobCompN.sobCompN_val_compShift hk hδ ha c r] with x h1 h2
    rw [h1, h2]; ring
  · have hac : |a c| ≤ L * ‖c‖ := by
      have := hL.dist_le_mul c (by simp [hc]) 0 (by simp)
      rwa [Real.dist_eq, ha0, sub_zero, dist_zero_right] at this
    have hs : ‖s‖ ≤ C1 * ‖r‖ := hS c hc r hr
    have hL1 : (L : ℝ) ≤ max (L : ℝ) C1 := le_max_left _ _
    have hC11 : C1 ≤ max (L : ℝ) C1 := le_max_right _ _
    have hsum : |a c| + ‖s‖ ≤ max (L : ℝ) C1 * (‖c‖ + ‖r‖) := by
      nlinarith [norm_nonneg c, norm_nonneg r]
    have hX : 0 ≤ |a c| + ‖s‖ := by positivity
    calc ‖w‖ ≤ C2 * (|a c| + ‖s‖) * ‖g‖ := hwn
      _ ≤ max C2 0 * (|a c| + ‖s‖) * ‖g‖ := by gcongr; exact le_max_left _ _
      _ ≤ max C2 0 * (max (L : ℝ) C1 * (‖c‖ + ‖r‖)) * ‖g‖ := by
          gcongr
      _ = _ := by ring

/-- **The multiplier estimate for a finite sum** `Σ_i a_i(c + r) g_i`. -/
theorem saQJV_shiftMulSum {ι : Type*} [Fintype ι] {k j : ℕ} (hk : 3 ≤ k) (hj : 2 ≤ j)
    (hjk : j ≤ k) (hδ : 0 ≤ δ) {a : ι → (Fin n → ℝ) → ℝ} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (ha0 : ∀ i, a i 0 = 0) (ρ R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ c : Fin n → ℝ, ‖c‖ ≤ ρ → ∀ r : Fin n → H k hδ, ‖r‖ ≤ R →
      ∀ g : ι → H j hδ, ∃ w : H j hδ,
        (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl]
          (fun x => ∑ i, a i (c + fun l => H.val (r l) x) * H.val (g i) x) ∧
        ‖w‖ ≤ C * (‖c‖ + ‖r‖) * ∑ i, ‖g i‖ := by
  choose C hC0 hC using fun i => saQJV_shiftMul hk hj hjk hδ (ha i) (ha0 i) ρ R
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC0 i, fun c hc r hr g => ?_⟩
  choose w hw hwn using fun i => hC i c hc r hr (g i)
  refine ⟨∑ i, w i, ?_, ?_⟩
  · have e : H.val (∑ i, w i) = ∑ i, H.val (w i) := map_sum (valCLM j hδ) w Finset.univ
    rw [e]
    filter_upwards [saQW_coeFn_sum Finset.univ fun i => H.val (w i), ae_all_iff.2 hw]
      with x h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun i _ => h2 i
  · have hX : 0 ≤ ‖c‖ + ‖r‖ := by positivity
    calc ‖∑ i, w i‖ ≤ ∑ i, ‖w i‖ := norm_sum_le _ _
      _ ≤ ∑ i, (∑ i, C i) * (‖c‖ + ‖r‖) * ‖g i‖ := Finset.sum_le_sum fun i _ =>
          (hwn i).trans (by
            gcongr
            exact Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_univ i))
      _ = _ := by rw [← Finset.mul_sum]

end Mult

/-! ## 2. The entries of `A`, extended smoothly to `ℝⁿ` -/

section Ent

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- `¼ Γ(v)⁻¹ (J(v) - J(0))` for the data `D` of an almost complex structure on `E` with
`Γ(v) = ½ (1 - J(v) J(0))` invertible for every `v`. -/
def saQJV_AtD (D : NcAnyData E) (v : E) : E →L[ℝ] E :=
  (1 / 4 : ℝ) • (D.C v 0 ∘L (D.acs.J v - D.J0))

lemma saQJV_contDiff_AtD (D : NcAnyData E) : ContDiff ℝ ∞ (saQJV_AtD D) := by
  have hp : ContDiff ℝ ∞ fun v : E => (v, (0 : E)) := contDiff_id.prodMk contDiff_const
  have h1 : ContDiff ℝ ∞ fun v : E => D.C v 0 := D.contDiff_C.comp hp
  have h2 : ContDiff ℝ ∞ fun v : E => D.acs.J v - D.J0 := D.contDiff_J.sub contDiff_const
  exact (h1.clm_comp h2).const_smul (1 / 4 : ℝ)

/-- **`Ã(v) = ¼ Γ̃(v)⁻¹ (J̃(v) - J̃(0))`** for the extension `J̃` of `J^q` to all of `E`
(`saQExt`, built with a cut-off in `GWMemoir.SaQFredJ`); `Γ̃(v) = ½ (1 - J̃(v) J̃(0))` is
invertible for every `v`, so `Ã` is smooth on `E`, and `Ã = A` on the ball of radius
`saQExtRad`. -/
def saQJV_At (J : AlmostComplexStructure E Q) (q : Q) : E → E →L[ℝ] E :=
  saQJV_AtD (saQExt J q)

lemma saQJV_contDiff_At (J : AlmostComplexStructure E Q) (q : Q) :
    ContDiff ℝ ∞ (saQJV_At J q) :=
  saQJV_contDiff_AtD (saQExt J q)

lemma saQJV_At_zero (J : AlmostComplexStructure E Q) (q : Q) : saQJV_At J q 0 = 0 := by
  simp [saQJV_At, saQJV_AtD, NcAnyData.J0]

/-- **`P = Ã(G) ∂_t G + Ã(G) J₀ ∂_s G`** where `‖G‖ < saQExtRad`. -/
lemma saQJV_corr_eq_At (J : AlmostComplexStructure E Q) (q : Q) {G : ℝ × ℝ → E}
    {y : ℝ × ℝ} (hy : ‖G y‖ < saQExtRad J q) :
    saQJV_corr (qJMat J q q) (saQJq J q) G y =
      saQJV_At J q (G y) (fderiv ℝ G y (0, 1)) +
        saQJV_At J q (G y) (qJMat J q q (fderiv ℝ G y (1, 0))) := by
  have h0 : ‖(0 : E)‖ < saQExtRad J q := by rw [norm_zero]; exact saQExtRad_pos J q
  have eJ0 : (saQExt J q).J0 = qJMat J q q := by
    rw [NcAnyData.J0, saQExt_J J q h0, saQJq, nodeQ_exp_zero]
  have eC : (saQExt J q).C (G y) 0 = Ring.inverse (complexPart (qJMat J q q) (saQJq J q (G y))
      (ContinuousLinearMap.id ℝ E)) := by
    rw [NcAnyData.C, saQ_gammaFlat_eq hy]; rfl
  simp only [saQJV_At, saQJV_AtD, saQJV_corr, eC, eJ0, saQExt_J J q hy, smul_apply,
    ContinuousLinearMap.comp_apply, map_add, smul_add]

variable (E) in
/-- The basis coordinates `E ≃ ℝⁿ`, `n = dim E`. -/
def saQJV_cv : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
  (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv

lemma saQJV_cv_apply (w : E) (l : Fin (Module.finrank ℝ E)) : saQJV_cv E w l = crd l w := by
  simp [saQJV_cv, crd]

/-- The entries `ã^t_{kl}(y) = Ã(v)_{kl}`, `v = Σ y_l e_l`. -/
def saQJV_entT (J : AlmostComplexStructure E Q) (q : Q) (k l : Fin (Module.finrank ℝ E))
    (y : Fin (Module.finrank ℝ E) → ℝ) : ℝ :=
  crd k (saQJV_At J q ((saQJV_cv E).symm y) (Module.finBasis ℝ E l))

/-- The entries `ã^s_{kl}(y) = (Ã(v) J₀)_{kl}`, `v = Σ y_l e_l`. -/
def saQJV_entS (J : AlmostComplexStructure E Q) (q : Q) (k l : Fin (Module.finrank ℝ E))
    (y : Fin (Module.finrank ℝ E) → ℝ) : ℝ :=
  crd k (saQJV_At J q ((saQJV_cv E).symm y) (qJMat J q q (Module.finBasis ℝ E l)))

lemma saQJV_contDiff_entT (J : AlmostComplexStructure E Q) (q : Q)
    (k l : Fin (Module.finrank ℝ E)) : ContDiff ℝ ∞ (saQJV_entT J q k l) :=
  (contDiff_crd k).comp
    (((saQJV_contDiff_At J q).comp (saQJV_cv E).symm.contDiff).clm_apply contDiff_const)

lemma saQJV_contDiff_entS (J : AlmostComplexStructure E Q) (q : Q)
    (k l : Fin (Module.finrank ℝ E)) : ContDiff ℝ ∞ (saQJV_entS J q k l) :=
  (contDiff_crd k).comp
    (((saQJV_contDiff_At J q).comp (saQJV_cv E).symm.contDiff).clm_apply contDiff_const)

lemma saQJV_entT_zero (J : AlmostComplexStructure E Q) (q : Q)
    (k l : Fin (Module.finrank ℝ E)) : saQJV_entT J q k l 0 = 0 := by
  simp [saQJV_entT, saQJV_At_zero]

lemma saQJV_entS_zero (J : AlmostComplexStructure E Q) (q : Q)
    (k l : Fin (Module.finrank ℝ E)) : saQJV_entS J q k l 0 = 0 := by
  simp [saQJV_entS, saQJV_At_zero]

/-- **`P(G)` in coordinates**: where `‖G‖ < saQExtRad`,
`P(G)_k = Σ_l ã^t_{kl}(G) (∂_t G)_l + ã^s_{kl}(G) (∂_s G)_l`. -/
theorem saQJV_corr_crd (J : AlmostComplexStructure E Q) (q : Q) {G : ℝ × ℝ → E}
    {y : ℝ × ℝ} (hy : ‖G y‖ < saQExtRad J q) (k : Fin (Module.finrank ℝ E)) :
    crd k (saQJV_corr (qJMat J q q) (saQJq J q) G y) =
      ∑ l, (saQJV_entT J q k l (saQJV_cv E (G y)) * crd l (fderiv ℝ G y (0, 1)) +
        saQJV_entS J q k l (saQJV_cv E (G y)) * crd l (fderiv ℝ G y (1, 0))) := by
  have h1 := sum_crd_basis (saQJV_At J q (G y)) k (fderiv ℝ G y (0, 1))
  have h2 := sum_crd_basis (saQJV_At J q (G y) ∘L qJMat J q q) k (fderiv ℝ G y (1, 0))
  simp only [ContinuousLinearMap.comp_apply] at h2
  rw [saQJV_corr_eq_At J q hy, map_add, ← h1, ← h2, ← Finset.sum_add_distrib]
  simp [saQJV_entT, saQJV_entS]

/-- **Prop 4.12 (1) at `u₀ = 0` for `P`, on every level `m`**, on the cylinder: for bounds `ρ`,
`R₀` there is `C ≥ 0` such that for `c ∈ ℝⁿ` with `‖c‖ ≤ ρ`, `r ∈ (H^{3+m,δ})ⁿ` with
`‖r‖ ≤ R₀` and `g^t, g^s ∈ (H^{2+m,δ})ⁿ`, if almost everywhere on a set `S` a function `G` has
coordinates `c + r`, `‖G‖ < saQExtRad`, and `g^t`, `g^s` are the coordinates of `∂_t G`,
`∂_s G`, then each coordinate of `P(G)` on `S` is the restriction of some `w ∈ H^{2+m,δ}` with
`‖w‖ ≤ C (‖c‖ + ‖r‖) Σ_l (‖g^t_l‖ + ‖g^s_l‖)`. -/
theorem saQJV_corr_level (J : AlmostComplexStructure E Q) (q : Q) (m : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) (ρ R₀ : ℝ) :
    ∃ C ≥ 0, ∀ c : Fin (Module.finrank ℝ E) → ℝ, ‖c‖ ≤ ρ →
      ∀ r : Fin (Module.finrank ℝ E) → H (3 + m) hδ, ‖r‖ ≤ R₀ →
      ∀ gt gs : Fin (Module.finrank ℝ E) → H (2 + m) hδ, ∀ (G : ℝ × ℝ → E) (S : Set (ℝ × ℝ)),
      (∀ᵐ x ∂cyl, x ∈ S → (c + fun l => H.val (r l) x) = saQJV_cv E (G x) ∧
        ‖G x‖ < saQExtRad J q ∧ ∀ l, H.val (gt l) x = crd l (fderiv ℝ G x (0, 1)) ∧
          H.val (gs l) x = crd l (fderiv ℝ G x (1, 0))) →
      ∀ k, ∃ w : H (2 + m) hδ,
        (∀ᵐ x ∂cyl, x ∈ S → H.val w x = crd k (saQJV_corr (qJMat J q q) (saQJq J q) G x)) ∧
        ‖w‖ ≤ C * (‖c‖ + ‖r‖) * ∑ l, (‖gt l‖ + ‖gs l‖) := by
  classical
  set d := Module.finrank ℝ E
  set a : Fin d → Fin d ⊕ Fin d → (Fin d → ℝ) → ℝ := fun k =>
    Sum.elim (saQJV_entT J q k) (saQJV_entS J q k)
  have ha : ∀ k i, ContDiff ℝ ∞ (a k i) := fun k i => match i with
    | .inl l => saQJV_contDiff_entT J q k l
    | .inr l => saQJV_contDiff_entS J q k l
  have ha0 : ∀ k i, a k i 0 = 0 := fun k i => match i with
    | .inl l => saQJV_entT_zero J q k l
    | .inr l => saQJV_entS_zero J q k l
  choose C hC0 hC using fun k => saQJV_shiftMulSum (k := 3 + m) (j := 2 + m) (by omega)
    (by omega) (by omega) hδ (ha k) (ha0 k) ρ R₀
  have hCs : 0 ≤ ∑ k, C k := Finset.sum_nonneg fun k _ => hC0 k
  refine ⟨∑ k, C k, hCs, fun c hc r hr gt gs G S hS k => ?_⟩
  obtain ⟨w, hw, hwn⟩ := hC k c hc r hr (Sum.elim gt gs)
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [hw, hS] with x e1 e2 hx
    obtain ⟨hcr, hG, hg⟩ := e2 hx
    rw [e1, Fintype.sum_sum_type, ← Finset.sum_add_distrib, saQJV_corr_crd J q hG k, hcr]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [a, Sum.elim_inl, Sum.elim_inr]
    rw [(hg l).1, (hg l).2]
  · have hg : ∑ i, ‖Sum.elim gt gs i‖ = ∑ l, (‖gt l‖ + ‖gs l‖) := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      rfl
    rw [hg] at hwn
    have hCk : C k ≤ ∑ k, C k := Finset.single_le_sum (fun k _ => hC0 k) (Finset.mem_univ k)
    refine hwn.trans ?_
    gcongr

end Ent

/-! ## 3. On the neck: Prop 4.12 (1) at `u₀ = 0` in `H^{2,δ₀}`, at level `0` -/

section Neck

open Neck

local notation "PX" => twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
local notation "PY" => twoSpheres.polar (nodeChart (Sum.inr (pt 2)))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **Prop 4.12 (1) at `u₀ = 0` for `P`, on level `0`**: for weights `δ` and a bound `R₀`
there are `r > 0` and `C ≥ 0` such that, for every section atlas with the standard neck charts,
every continuous section `η` with matching values, smooth near the nodes and represented by
blocks `v` with `K ‖v‖ < r`, and every gluing parameter `(R, ϑ)` with `R > 2` whose glued
coordinates `r_l = ⊕_a η_l - η_l(x) ∈ H^{3,δ₀}` have `‖r‖ ≤ R₀`, each coordinate of
`P(⊕_a η)` on `(1, R - 1) × S¹` is the restriction of some `w ∈ H^{2,δ₀}` with
`‖w‖ ≤ C (‖v‖ + ‖r‖) Σ_l (‖∂_t r_l‖ + ‖∂_s r_l‖)`. -/
theorem saQJV_corr_H2_neck (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) (R₀ : ℝ) :
    ∃ r > 0, ∃ C ≥ 0, ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
      {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) 0}, IsStdNeck A →
      (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η → IsRep η v →
      IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
      ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → saQK E * ‖v‖ < r →
      ∀ {R : ℝ} (ϑ : ℝ), 2 < R →
      ‖fun l => glGlueW δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v‖ ≤ R₀ →
      ∀ k, ∃ w : H (2 + 0) (δ_nonneg δ h0 hmono 0),
        (∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R - 1) → H.val w x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQW_gv stdCutoff R ϑ η) x)) ∧
        ‖w‖ ≤ C * (‖v‖ +
          ‖fun l => glGlueW δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v‖) *
          ∑ l, (‖dHL δ h0 hmono 0 1
              (glGlueW δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v)‖ +
            ‖dHL δ h0 hmono 0 0
              (glGlueW δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v)‖) := by
  classical
  set d := Module.finrank ℝ E
  set cvL : E →L[ℝ] (Fin d → ℝ) := (saQJV_cv E : E →L[ℝ] (Fin d → ℝ))
  have hK := saQK_nonneg (E := E)
  have hρ0 := saQExtRad_pos J q
  set ρ := ‖cvL‖ * saQExtRad J q
  set a : Fin d → Fin d ⊕ Fin d → (Fin d → ℝ) → ℝ := fun k =>
    Sum.elim (saQJV_entT J q k) (saQJV_entS J q k)
  have ha : ∀ k i, ContDiff ℝ ∞ (a k i) := fun k i => match i with
    | .inl l => saQJV_contDiff_entT J q k l
    | .inr l => saQJV_contDiff_entS J q k l
  have ha0 : ∀ k i, a k i 0 = 0 := fun k i => match i with
    | .inl l => saQJV_entT_zero J q k l
    | .inr l => saQJV_entS_zero J q k l
  choose C hC0 hC using fun k => saQJV_shiftMulSum (k := 3 + 0) (j := 2 + 0) (by norm_num)
    (by norm_num) (by norm_num) (δ_nonneg δ h0 hmono 0) (ha k) (ha0 k) ρ R₀
  set Cs := ∑ k, C k
  have hCs : 0 ≤ Cs := Finset.sum_nonneg fun k _ => hC0 k
  refine ⟨saQExtRad J q, hρ0, Cs * (‖cvL‖ * saQK E + 1),
    mul_nonneg hCs (by positivity), ?_⟩
  intro A η v hA h1 hc hrep hm hX hY hv R ϑ hR hr k
  set r := fun l => glGlueW δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v
  have hη : ∀ y, ‖η y‖ ≤ saQK E * ‖v‖ := fun y => saQ_sup_bound hc hrep y
  set c : Fin d → ℝ := saQJV_cv E (η nodeU_x)
  have hcn : ‖c‖ ≤ ‖cvL‖ * (saQK E * ‖v‖) :=
    (cvL.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hη _) (norm_nonneg _))
  have hcρ : ‖c‖ ≤ ρ := hcn.trans (mul_le_mul_of_nonneg_left hv.le (norm_nonneg _))
  set g : Fin d ⊕ Fin d → H (2 + 0) (δ_nonneg δ h0 hmono 0) :=
    Sum.elim (fun l => dHL δ h0 hmono 0 1 (r l)) (fun l => dHL δ h0 hmono 0 0 (r l))
  obtain ⟨w, hw, hwn⟩ := hC k c hcρ r hr g
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [hw, ae_all_iff.2 fun l =>
        saQM_glGlueW isCutoff_stdCutoff hA h1 (δ := δ) (h0 := h0) (hmono := hmono) hrep hm R ϑ l,
      ae_all_iff.2 fun l => saQW_dHL_glGlueW isCutoff_stdCutoff hA h1 hrep hm hX hY hR ϑ l]
      with x e1 e2 e3 hx
    have hxI : x.1 ∈ Icc (0 : ℝ) R := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hgx : ‖saQW_gv stdCutoff R ϑ η x‖ < saQExtRad J q :=
      (saQJV_gv_norm_le isCutoff_stdCutoff R ϑ hη x).trans_lt hv
    have hcr : (c + fun l => H.val (r l) x) = saQJV_cv E (saQW_gv stdCutoff R ϑ η x) := by
      funext l
      have e := e2 l (⟨x.1, hxI⟩, (x.2 : S1)) rfl rfl hx.1.le hx.2.le
      rw [saQW_glue_eq ϑ η hxI x.2, Prod.mk.eta] at e
      simp only [Pi.add_apply, c, saQJV_cv_apply]
      change crd l (η nodeU_x) + valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (r l) x = _
      rw [e]; ring
    rw [e1, Fintype.sum_sum_type, ← Finset.sum_add_distrib, saQJV_corr_crd J q hgx k, hcr]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [a, g, Sum.elim_inl, Sum.elim_inr]
    change _ * valCLM (2 + 0) (δ_nonneg δ h0 hmono 0) (dHL δ h0 hmono 0 1 (r l)) x +
      _ * valCLM (2 + 0) (δ_nonneg δ h0 hmono 0) (dHL δ h0 hmono 0 0 (r l)) x = _
    rw [(e3 l hx).1, (e3 l hx).2]
  · have hg : ∑ i, ‖g i‖ = ∑ l, (‖dHL δ h0 hmono 0 1 (r l)‖ + ‖dHL δ h0 hmono 0 0 (r l)‖) := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      rfl
    rw [hg] at hwn
    have hS : 0 ≤ ∑ l, (‖dHL δ h0 hmono 0 1 (r l)‖ + ‖dHL δ h0 hmono 0 0 (r l)‖) := by positivity
    have hCk : C k ≤ Cs := Finset.single_le_sum (fun k _ => hC0 k) (Finset.mem_univ k)
    have hsum : ‖c‖ + ‖r‖ ≤ (‖cvL‖ * saQK E + 1) * (‖v‖ + ‖r‖) := by
      nlinarith [norm_nonneg v, norm_nonneg r, norm_nonneg cvL, mul_nonneg (norm_nonneg cvL) hK,
        mul_nonneg (mul_nonneg (norm_nonneg cvL) hK) (norm_nonneg r)]
    calc ‖w‖ ≤ C k * (‖c‖ + ‖r‖) * _ := hwn
      _ ≤ Cs * ((‖cvL‖ * saQK E + 1) * (‖v‖ + ‖r‖)) * _ := by
          gcongr
      _ = _ := by ring

end Neck

/-! ## 4. The hypotheses are met by a nonzero section -/

section Witness

open Neck

local notation "PX" => twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
local notation "PY" => twoSpheres.polar (nodeChart (Sum.inr (pt 2)))

/-- **Witness**: for every `r > 0`, `R₀ > 0` and gluing parameter `(R, ϑ)` there are a section
atlas with the standard neck charts and a nonzero continuous section `η` of `ℝ²` with matching
values, smooth near the nodes and represented by blocks `v`, with `K ‖v‖ < r` and glued
coordinates of norm `≤ R₀`; so `saQJV_corr_H2_neck` applies to it. -/
theorem saQJV_corr_H2_witness {r : ℝ} (hr : 0 < r) {R₀ : ℝ} (hR₀ : 0 < R₀) (R ϑ : ℝ) :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2)))
      (v : (blocks A nodeWeights saQX_wd saQX_wm) 0) (η : Section NcJR2 twoSpheres),
      IsStdNeck A ∧ (∀ j, A.s0 j = 1) ∧ IsContSection (fun _ => (0 : NcJR2)) η ∧ IsRep η v ∧
      IsMatchingSection twoSpheres η ∧ ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} ∧
      ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} ∧ η ≠ 0 ∧ saQK NcJR2 * ‖v‖ < r ∧
      ‖fun l => glGlueW nodeWeights saQX_wd saQX_wm isCutoff_stdCutoff R ϑ (glNodeX A)
        (glNodeY A) 0 l v‖ ≤ R₀ := by
  have hK := saQK_nonneg (E := NcJR2)
  obtain ⟨A, -, -, hA, -, h1, -, -, v, c, -, -, -, -, -, hc, -, hrep⟩ :=
    saQX_exists_point ncAnyWit (r := 1) one_pos
  set gw := fun l => glGlueW nodeWeights saQX_wd saQX_wm isCutoff_stdCutoff R ϑ (glNodeX A)
    (glNodeY A) 0 l v
  set t : ℝ := min (r / (2 * (saQK NcJR2 * ‖v‖ + 1))) (R₀ / (‖gw‖ + 1))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have ht1 : t ≤ r / (2 * (saQK NcJR2 * ‖v‖ + 1)) := min_le_left _ _
  have ht2 : t ≤ R₀ / (‖gw‖ + 1) := min_le_right _ _
  obtain ⟨hne, -, hcs, hm, hX, hY⟩ := saQX_props (mul_ne_zero ht.ne' hc.ne')
  have hrep' : IsRep ((t * c) • saQX_sec) (t • v) := by
    have := hrep.smul t
    rwa [smul_smul] at this
  refine ⟨A, t • v, (t * c) • saQX_sec, hA, h1, hcs, hrep', hm, hX, hY, hne, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg ht.le]
    rw [le_div_iff₀ (by positivity)] at ht1
    nlinarith [norm_nonneg v]
  · have e : (fun l => glGlueW nodeWeights saQX_wd saQX_wm isCutoff_stdCutoff R ϑ (glNodeX A)
        (glNodeY A) 0 l (t • v)) = t • gw := by
      funext l
      simp only [map_smul, Pi.smul_apply, gw]
    rw [e, norm_smul, Real.norm_of_nonneg ht.le]
    rw [le_div_iff₀ (by positivity)] at ht2
    nlinarith [norm_nonneg gw]

end Witness

end GWMemoir
