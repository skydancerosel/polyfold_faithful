import GWMemoir.P1NCUAbs
import GWMemoir.P1NCYGlue
import GWMemoir.P1NCWMain
import GWMemoir.P1NCXIdx
import GWMemoir.P1NCF2

/-!
# The level-`0` operators of the filled section of a ghost-bubble chart are Fredholm of index 4

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.23 (p. 118) and 4.25 (p. 121), for genus `0`, three marked points, `Q = ℙ¹ = S²`, `J = jStd`,
for the filled section `f̃(a, x) = S_a x + N(x) + c(a)` (`f̃ = p1ncbFill e`,
`GWMemoir.p1ncbFill_eq`) of the chart of a stratum `D_{ij}`.

Write `P_a(x) = S_a + D N(x)` on level `0` (`p1ncpOp … 0 a x`).

## At `a = 0`

`P_0(0) = p1ncdD = D'` (`GWMemoir.p1ncp_levelDeriv_fill`, `GWMemoir.p1ncd_derivOpAt_zero`,
`GWMemoir.p1ncf2_factor`), Fredholm of index `4` (`GWMemoir.p1ncw_index`).  The map
`x ↦ D N(x)` is continuous on level `0` in the operator norm (`N` has `C^∞` level maps), so
`P_0(x)` is Fredholm of index `4` on a ball `‖x‖ < p1ncuRad ≤ p1nctRad`
(`GWMemoir.p1ncu_eventually_fredholm`).

## For `0 < |a| < a₀`

`T_a = H_a (D + K_a)` with `H_a = 1 + Θ_a` the hat scale (`Θ_a = 1 − π̂_a` on the node pair,
an idempotent without disc blocks) and `K_a` sc⁺ (`GWMemoir.filledOp`).  With `U = Θ⁺`
(`p1ncgUpF`), `Q₂ = χ₄ Γ⁻¹` and `R₂ = χ₄ Γ⁻¹`:

* `P_a(x) h = P_0(x) h + U (T_a − D)(Θ⁻ h)`;
* `(T_a − D)(Θ⁻ h) = (T_a − D)(R₂ h)` under `P1NCYNeckFree` (`Θ⁻ h − R₂ h` has no neck
  blocks, `GWMemoir.p1ncy_neck_Dn_R2`);
* `(T_a − D) v = Θ_a D v + H_a K_a v`;
* `D R₂ h = Q₂ P_0(x) h + K₂ h` (the second identity of the patching at `a = 0`,
  `GWMemoir.P1NCTData.opI₂`);

so `P_a(x) = P_0(x) + U Θ_a Q₂ P_0(x) + C` with `C = U Θ_a K₂ + U H_a K_a R₂` compact, and
`Q₂ U Θ_a = Θ_a` (`GWMemoir.p1ncy_Q2_up`).  By `GWMemoir.p1ncu_fredholm_factor`, `P_a(x)` is
Fredholm with the index of `P_0(x)`.

## Main results

* **`p1ncu_P0_fredholm`**: `P_0(x)` is Fredholm of index `4` for `‖x‖ < p1ncuRad`;
* **`p1ncu_factor`**: the identity `P_a(x) = P_0(x) + U Θ_a Q₂ P_0(x) + C`, under
  `P1NCYNeckFree`;
* **`p1ncu_HF`**: `P_a(x)` is Fredholm of index `4` for `|a| < a₀`, `‖x‖ < p1ncuRad`, under
  `P1NCYNeckFree`;
* **`p1ncu_core`**: `P1NCFCore … f̃ 6` on `{|a| < a₀} × {‖x‖ < p1ncuRad}`, for a smooth point
  `e`, under `P1NCYNeckFree`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Fill

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (G : GlueDataN A) (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0)
  (hs0 : ∀ j, 1 ≤ A.s0 j)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "SE" => secScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "TT" => glueFam jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "FU" => p1ncgFib hA δ h0 hmono hG hδ hδ0
local notation "SS" => p1ncpS hA δ h0 hmono hD G hG hδ hδ0 hs0
local notation "NN" => p1ncbN hA δ h0 hmono hD hG hδ hδ0 hs0
local notation "R2" => p1ncrR2 hA δ h0 hmono hD G hG hδ hδ0 hs0
local notation "Q2" => p1ncrQ2 hA δ h0 hmono G hG hδ hδ0 hs0
local notation "DN" => p1ncgDn hA δ h0 hmono hD G hG hδ hδ0
local notation "UPF" => p1ncgUpF hA δ h0 hmono G hG hδ hδ0
local notation "FILL" => p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0

/-! ## 1. At `a = 0` -/

/-- **`P_0(0)` is the operator `p1ncdD`** on level `0`. -/
theorem p1ncu_P00 : p1ncpOp SS NN 0 0 0 = p1ncdD hA δ h0 hmono hD G hG hδ hδ0 hs0 0 := by
  refine ContinuousLinearMap.ext fun h => ?_
  have h1 := p1ncp_levelDeriv_fill hA δ h0 hmono hD G hG hδ hδ0 hs0 (e := 0)
    (Submodule.zero_mem _) (m := 0) (x := 0) (p1ncd_zero_mem_dom hA δ h0 hmono hD hG hs0) h
  have h2 := p1ncd_derivOpAt_zero hA δ h0 hmono hD G hG hδ hδ0 hs0 ((0 : ℂ), h)
  rw [derivOpAt_zero] at h2
  rw [levelDeriv_zero, h2] at h1
  rw [Prod.fst_zero, Prod.snd_zero, map_zero] at h1
  exact h1.symm

/-- **`P_0(0)` is Fredholm of index `4`**: it is the operator `D'` along the nodal centre
(`GWMemoir.p1ncf2_factor`, `GWMemoir.p1ncw_index`). -/
theorem p1ncu_P00_fredholm :
    (p1ncpOp SS NN 0 0 0).IsFredholm ∧ fredholmIndex (p1ncpOp SS NN 0 0 0) = 4 := by
  obtain ⟨N'⟩ := p1ncl_nonempty_data hA ⟨G⟩
  have he : p1ncpOp SS NN 0 0 0 = p1ncoD N' hA δ h0 hmono hD hG hδ hδ0 0 := by
    rw [p1ncu_P00]
    refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
    exact (p1ncf2_factor N' hA δ h0 hmono hD G hG hδ hδ0 hs0 v).symm
  obtain ⟨-, ⟨s⟩, hi⟩ := p1ncw_index N' hA δ h0 hmono hs0 hD hG hδ hδ0
  rw [he]
  exact ⟨s.isFredholm 0, by rw [← scIndex_eq_fredholmIndex, hi]⟩

/-- **`P_0(x)` is Fredholm of index `4` near `0`**, on a ball inside the domain. -/
theorem p1ncu_exists_rad : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ p1nctRad hA δ h0 hmono hD hs0 ∧
    ∀ x : EU 0, ‖x‖ < ρ →
      (p1ncpOp SS NN 0 0 x).IsFredholm ∧ fredholmIndex (p1ncpOp SS NN 0 0 x) = 4 := by
  have hc : Continuous fun x : EU 0 => p1ncpOp SS NN 0 0 x :=
    continuous_const.add (((p1ncp_lacLvl_N hA δ h0 hmono hD hG hδ hδ0 hs0).cd 0).continuous_fderiv
      (by simp))
  obtain ⟨hF, hi⟩ := p1ncu_P00_fredholm hA δ h0 hmono hD G hG hδ hδ0 hs0
  have hev := p1ncu_eventually_fredholm hc.continuousAt hF
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min ε (p1nctRad hA δ h0 hmono hD hs0),
    lt_min hε (p1nctRad_pos hA δ h0 hmono hD hs0), min_le_right _ _, fun x hx => ?_⟩
  have hx' : dist x 0 < ε := by
    rw [dist_zero_right]; exact hx.trans_le (min_le_left _ _)
  obtain ⟨h1, h2⟩ := hball hx'
  exact ⟨h1, h2.trans hi⟩

/-- **The radius of the smaller ball**: `P_0(x)` is Fredholm of index `4` for
`‖x‖ < p1ncuRad`, and `p1ncuRad ≤ p1nctRad`. -/
def p1ncuRad : ℝ := (p1ncu_exists_rad hA δ h0 hmono hD G hG hδ hδ0 hs0).choose

lemma p1ncuRad_pos : 0 < p1ncuRad hA δ h0 hmono hD G hG hδ hδ0 hs0 :=
  (p1ncu_exists_rad hA δ h0 hmono hD G hG hδ hδ0 hs0).choose_spec.1

lemma p1ncuRad_le : p1ncuRad hA δ h0 hmono hD G hG hδ hδ0 hs0 ≤ p1nctRad hA δ h0 hmono hD hs0 :=
  (p1ncu_exists_rad hA δ h0 hmono hD G hG hδ hδ0 hs0).choose_spec.2.1

/-- **`P_0(x)` is Fredholm of index `4`** for `‖x‖ < p1ncuRad`. -/
theorem p1ncu_P0_fredholm {x : EU 0} (hx : ‖x‖ < p1ncuRad hA δ h0 hmono hD G hG hδ hδ0 hs0) :
    (p1ncpOp SS NN 0 0 x).IsFredholm ∧ fredholmIndex (p1ncpOp SS NN 0 0 x) = 4 :=
  (p1ncu_exists_rad hA δ h0 hmono hD G hG hδ hδ0 hs0).choose_spec.2.2 x hx

/-! ## 2. The hat scale at the node -/

section Theta

variable {hG} {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG)

local notation "HS" => hatScale jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG ha ha0
local notation "KA" => glueK jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG ha ha0
local notation "GT" => glTheta δ h0 hmono Neck.isCutoff_stdCutoff (Neck.glLength a)
  (Neck.glTwist a) (glNodeX A) (glNodeY A) 0

/-- **`Θ_a = H_a − 1`** on level `0` of the fibre at the constant map: the part `1 − π̂_a` of
the hat scale on the node pair. -/
def p1ncuTheta : SF 0 →L[ℝ] SF 0 := ((HS).lvl 0 : SF 0 →L[ℝ] SF 0) - 1

lemma p1ncuTheta_val (z : SF 0) :
    (p1ncuTheta hA δ h0 hmono G hδ hδ0 ha ha0 z).1 = GT z.1 := by
  change ((HS).lvl 0 z).1 - z.1 = _
  change (z.1 + (1 : ℝ) • GT z.1) - z.1 = _
  rw [one_smul, add_sub_cancel_left]

/-- `Θ_a` is idempotent. -/
lemma p1ncuTheta_idem (z : SF 0) :
    p1ncuTheta hA δ h0 hmono G hδ hδ0 ha ha0 (p1ncuTheta hA δ h0 hmono G hδ hδ0 ha ha0 z) =
      p1ncuTheta hA δ h0 hmono G hδ hδ0 ha ha0 z := by
  apply Subtype.ext
  rw [p1ncuTheta_val, p1ncuTheta_val]
  exact glTheta_idem (glNodeX_ne_glNodeY A) _

/-- **`Q₂ Θ⁺ Θ_a = Θ_a`**: the values of `Θ_a` have no disc blocks. -/
lemma p1ncuTheta_Q2_up (z : SF 0) :
    Q2 0 (UPF 0 (p1ncuTheta hA δ h0 hmono G hδ hδ0 ha ha0 z)) =
      p1ncuTheta hA δ h0 hmono G hδ hδ0 ha ha0 z := by
  refine p1ncy_Q2_up hA δ h0 hmono G hG hδ hδ0 hs0 ?_
  rw [p1ncuTheta_val]
  exact (isFar_glTheta (glNodeX_ne_glNodeY A) (glA0_spec hG ha ha0) z.1).1

/-- **`T_a − D = Θ_a D + H_a K_a`** on level `0`. -/
lemma p1ncu_filled_sub (v : SE 0) :
    TT a 0 v - DD 0 v = p1ncuTheta hA δ h0 hmono G hδ hδ0 ha ha0 (DD 0 v) +
      (HS).lvl 0 ((KA).toScOperator 0 v) := by
  rw [glueFam_of jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG ⟨ha, ha0⟩]
  change (HS).lvl 0 (DD 0 v + (KA).toScOperator 0 v) - DD 0 v = _
  rw [map_add]
  change _ = ((HS).lvl 0 (DD 0 v) - DD 0 v) + _
  abel

end Theta

/-! ## 3. The second identity of the patching at `a = 0`, on level `0` -/

/-- **`D R₂ = Q₂ P_0(x) + K₂`** on level `0`, for `‖x‖ < p1nctRad`, under `P1NCYNeckFree`. -/
theorem p1ncu_DR2 (hN : P1NCYNeckFree hA δ h0 hmono G hG hδ hδ0) :
    ∃ K₂ : ScPlus EU SF, ∀ x : EU 0, ‖x‖ < p1nctRad hA δ h0 hmono hD hs0 → ∀ h : EU 0,
      DD 0 (R2 0 h) = Q2 0 (p1ncpOp SS NN 0 0 x h) + K₂.toScOperator 0 h := by
  set D := p1nctData (e := 0) (Submodule.zero_mem _) (p1ncx_qFred hA δ h0 hmono hs0 hδ0)
    (p1ncy_I1 hA δ h0 hmono hD G hG hδ hδ0 hs0 0)
    (p1ncy_I2 hA δ h0 hmono hD G hG hδ hδ0 hs0 hN 0)
  refine ⟨D.K₂, fun x hx h => ?_⟩
  have e := D.opI₂ 0 (a := 0) (by rw [norm_zero]; exact glA0_pos hG) (y₀ := x) hx h
  rw [← p1ncy_neckFree_zero hA δ h0 hmono G hG hδ hδ0]
  exact e

/-! ## 4. The factorization for `a ≠ 0` -/

/-- **`P_a(x) = P_0(x) + Θ⁺ Θ_a Q₂ P_0(x) + C`** with `C` compact, for `0 < |a| < a₀` and
`‖x‖ < p1nctRad`, under `P1NCYNeckFree`. -/
theorem p1ncu_factor (hN : P1NCYNeckFree hA δ h0 hmono G hG hδ hδ0) {a : ℂ} (ha : a ≠ 0)
    (ha0 : ‖a‖ < glA0 hG) {x : EU 0} (hx : ‖x‖ < p1nctRad hA δ h0 hmono hD hs0) :
    ∃ C : EU 0 →L[ℝ] FU 0, IsCompactOperator C ∧ ∀ h : EU 0,
      p1ncpOp SS NN 0 a x h = p1ncpOp SS NN 0 0 x h +
        UPF 0 (p1ncuTheta hA δ h0 hmono G hδ hδ0 ha ha0 (Q2 0 (p1ncpOp SS NN 0 0 x h))) +
        C h := by
  obtain ⟨K₂, hK₂⟩ := p1ncu_DR2 hA δ h0 hmono hD G hG hδ hδ0 hs0 hN
  set Θ := p1ncuTheta hA δ h0 hmono G hδ hδ0 ha ha0 with hΘd
  set H : SF 0 →L[ℝ] SF 0 :=
    ((hatScale jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG ha ha0).lvl 0 :
      SF 0 →L[ℝ] SF 0) with hHd
  set K := (glueK jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG ha ha0).toScOperator 0
    with hKd
  refine ⟨UPF 0 ∘L (Θ ∘L K₂.toScOperator 0 + H ∘L K ∘L R2 0), ?_, fun h => ?_⟩
  · have hK := (glueK jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG ha
      ha0).isCompactOperator 0
    exact (((K₂.isCompactOperator 0).clm_comp Θ).add
      ((hK.comp_clm (R2 0)).clm_comp H)).clm_comp (UPF 0)
  have hP : ∀ b : ℂ, p1ncpOp SS NN 0 b x h = p1ncsLin hA δ h0 hmono hD G hG hδ hδ0 hs0 0 h +
      UPF 0 (TT b 0 (DN 0 h) - DD 0 (DN 0 h)) + fderiv ℝ (levelMap NN 0) x h := fun b => by
    rw [p1ncpOp, _root_.add_apply, p1ncpS_apply]
  have hz := hN a ha0 (DN 0 h - R2 0 h) (p1ncy_neck_Dn_R2 hA δ h0 hmono hD G hG hδ hδ0 hs0 h)
  have hsplit : TT a 0 (DN 0 h) - DD 0 (DN 0 h) = TT a 0 (R2 0 h) - DD 0 (R2 0 h) := by
    have e1 : DN 0 h = R2 0 h + (DN 0 h - R2 0 h) := by abel
    rw [e1, map_add, map_add (DD 0), hz]
    abel
  rw [hP a, hsplit, p1ncu_filled_sub hA δ h0 hmono G hδ hδ0 ha ha0, hK₂ x hx h]
  set y := Q2 0 (p1ncpOp SS NN 0 0 x h)
  rw [hP 0, p1ncy_neckFree_zero hA δ h0 hmono G hG hδ hδ0, sub_self, map_zero, add_zero]
  simp only [hΘd, hHd, hKd, ContinuousLinearMap.comp_apply, _root_.add_apply, map_add,
    ContinuousLinearEquiv.coe_coe]
  abel

/-! ## 5. The Fredholm property and the index -/

/-- **The operators `S_a + D N(x)` on level `0` are Fredholm of index `4`** for `|a| < a₀` and
`‖x‖ < p1ncuRad`, under `P1NCYNeckFree`. -/
theorem p1ncu_HF (hN : P1NCYNeckFree hA δ h0 hmono G hG hδ hδ0) :
    ∀ a : ℂ, ‖a‖ < glA0 hG → ∀ x : EU 0, ‖x‖ < p1ncuRad hA δ h0 hmono hD G hG hδ hδ0 hs0 →
      x ∈ (EU).smooth →
      (p1ncpOp SS NN 0 a x).IsFredholm ∧ fredholmIndex (p1ncpOp SS NN 0 a x) = 4 := by
  intro a ha0 x hx _
  obtain ⟨hF, hi⟩ := p1ncu_P0_fredholm hA δ h0 hmono hD G hG hδ hδ0 hs0 hx
  by_cases ha : a = 0
  · subst ha
    exact ⟨hF, hi⟩
  obtain ⟨C, hC, hP⟩ := p1ncu_factor hA δ h0 hmono hD G hG hδ hδ0 hs0 hN ha ha0
    (hx.trans_le (p1ncuRad_le hA δ h0 hmono hD G hG hδ hδ0 hs0))
  obtain ⟨h1, h2⟩ := p1ncu_fredholm_factor hF (UPF 0) (Q2 0)
    (p1ncuTheta hA δ h0 hmono G hδ hδ0 ha ha0) (p1ncuTheta_idem hA δ h0 hmono G hδ hδ0 ha ha0)
    (p1ncuTheta_Q2_up hA δ h0 hmono G hδ hδ0 hs0 ha ha0) hC hP
  exact ⟨h1, h2.trans hi⟩

/-- **Propositions 4.7, 4.23 and 4.25 for the filled section of the chart**, with the index
`6`: for a smooth point `e`, under `P1NCYNeckFree`, `P1NCFCore … f̃ 6` holds on
`{|a| < a₀} × {‖x‖ < p1ncuRad}`. -/
theorem p1ncu_core {e : SE 0} (he : e ∈ (SE).smooth)
    (hN : P1NCYNeckFree hA δ h0 hmono G hG hδ hδ0) :
    P1NCFCore (p1ncgDom hA δ h0 hmono hD hG
        {x : EU 0 | ‖x‖ < p1ncuRad hA δ h0 hmono hD G hG hδ hδ0 hs0}) (FILL e) 6 := by
  set D := p1nctData he (p1ncx_qFred hA δ h0 hmono hs0 hδ0)
    (p1ncy_I1 hA δ h0 hmono hD G hG hδ hδ0 hs0 e)
    (p1ncy_I2 hA δ h0 hmono hD G hG hδ hδ0 hs0 hN e)
  have h := D.core_restrict (W' := {x : EU 0 | ‖x‖ < p1ncuRad hA δ h0 hmono hD G hG hδ hδ0 hs0})
    (isOpen_lt continuous_norm continuous_const)
    (by
      change ‖(0 : EU 0)‖ < _
      rw [norm_zero]; exact p1ncuRad_pos hA δ h0 hmono hD G hG hδ hδ0 hs0)
    (fun x (hx : ‖x‖ < _) => (show ‖x‖ < p1nctRad hA δ h0 hmono hD hs0 from
      hx.trans_le (p1ncuRad_le hA δ h0 hmono hD G hG hδ hδ0 hs0)))
    (d := 4) fun a ha x hx hxs => p1ncu_HF hA δ h0 hmono hD G hG hδ hδ0 hs0 hN a ha x hx hxs
  have hf : D.f = FILL e := (p1ncbFill_eq hA δ h0 hmono hD G hG hδ hδ0 hs0 e).symm
  have h6 : (4 : ℤ) + 2 = 6 := by norm_num
  rw [hf, h6] at h
  exact h

end Fill

end GWMemoir
