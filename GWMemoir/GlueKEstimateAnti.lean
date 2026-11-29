import GWMemoir.GlueKEstimateCut
import GWMemoir.GlueEquations
import GWMemoir.NeckModels
import GWMemoir.ScSmoothHatTwoShift

/-!
# The anti-glued part, centred at `R/2`: Proposition 4.15

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.15 (p. 107)
and the proof of Proposition 5.5 (pp. 152–160).

Translate the anti-gluing `⊖_a(h) = -(1 - β_a) r⁺ + β_a τr⁻ + (1 - 2β_a) c'` by `R/2`: since
`β_a(s + R/2) = β(s)`, the pair `(c', ⊖_a(h)(· + R/2) - (1 - 2β)c')` is an element of the space
`E^{m,δ}` of Proposition 4.15, and its image under `∂̄₀` is the translate of `∂̄₀ ⊖_a(h)`
(`glKE_dbarCL_anti`).  Proposition 4.15 (`cyl_dbar_iso_C`) gives, with a constant independent of
`R`, `ϑ` and `h`,
`|c'| + ‖⊖_a(h)(· + R/2) - (1 - 2β)c'‖_{3+n,δ_n} ≤ C ‖(∂̄₀ ⊖_a(h))(· + R/2)‖_{2+n,δ_n}`
(`glKE_anti_centre`).  The norms are those of `H^{k,δ_n}` after the translation, i.e. the weight
`e^{δ_n |s - R/2|}` on the glued cylinder.

For `R ≥ 4` the second equation (4.18) holds on the whole cylinder, not only on `(1, R - 1)`:
`β_a - 1 = 0` on `s ≤ 1` and `β_a = 0` on `s ≥ R - 1` (`glKE_antiGlue_univ`).  With it the
translated anti-gluing is bounded by the anti-gluing of `filledOp a h` (`glKE_anti_filled`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (βa IsCutoff shH mulHL trH kq dβa dsH_shH dtH_shH glLength glTwist isCutoff_stdCutoff)

section Anti

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) (jx jy : Fin A.nn) (n : ℕ) (J₀ : E →L[ℝ] E)

/-- `H^{3+n,δ_n} → H^{(2+n)+1,δ_n}`, the identity. -/
abbrev glKECast :
    H (3 + n) (Neck.δ_nonneg δ h0 hmono n) →L[ℝ] H (2 + n + 1) (Neck.δ_nonneg δ h0 hmono n) :=
  inclH _ _ (by omega) le_rfl

/-- **The anti-gluing translated by `R/2`**, as an element of `E^{2+n+1,δ_n}` of
Proposition 4.15: `(c', ⊖_a(h)(· + R/2) - (1 - 2β)c')`. -/
def glKEAntiX (v : (blocks A δ h0 hmono) n) :
    HcSp (2 + n + 1) (Neck.δ_nonneg δ h0 hmono n) (Module.finrank ℝ E) :=
  (fun k => glC δ h0 hmono R ϑ jx jy n k v,
    fun k => glKECast δ h0 hmono n (shH (-(R / 2)) 0 (glAntiW δ h0 hmono hβ R ϑ jx jy n k v)))

lemma kq_one_shift (s : ℝ) :
    kq β R (fun _ => (1 : ℝ)) (s + R / 2) = deriv β s := by
  have e : βa β R = fun s => β (s - R / 2) := rfl
  simp only [kq, dβa, one_mul, e]
  rw [deriv_comp_sub_const]
  congr 1; ring

/-- `β_a'(· + R/2) = β'`. -/
lemma shH_toH_kq_one :
    shH (-(R / 2)) 0 (toH (2 + n) (Neck.δ_nonneg δ h0 hmono n)
        (Neck.isTest_kq (R := R) (F := fun _ => (1 : ℝ)) hβ contDiff_const)) =
      toH (2 + n) (Neck.δ_nonneg δ h0 hmono n) (isTest_dcut hβ) := by
  rw [Neck.shH_toH]
  refine toH_congr ?_ _ _
  funext x
  simp only [neg_neg, neg_zero]
  exact kq_one_shift (R := R) x.1

lemma shH_dHL (d : Fin 2) (c θ : ℝ) (u : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    shH c θ (dHL δ h0 hmono n d u) =
      (![dsH (2 + n) (Neck.δ_nonneg δ h0 hmono n), dtH (2 + n) (Neck.δ_nonneg δ h0 hmono n)] d)
        (glKECast δ h0 hmono n (shH c θ u)) := by
  rw [Neck.inclH_shH]
  fin_cases d
  · exact (dsH_shH c θ _).symm
  · exact (dtH_shH c θ _).symm

/-- **`∂̄₀` of the translated anti-gluing is the translate of `∂̄₀ ⊖_a(h)`.** -/
theorem glKE_dbarCL_anti (v : (blocks A δ h0 hmono) n) :
    dbarCL (2 + n) (Neck.δ_nonneg δ h0 hmono n) (Jm J₀) hβ
        (glKEAntiX δ h0 hmono hβ R ϑ jx jy n v) =
      fun k => shH (-(R / 2)) 0 (glDbarAnti δ h0 hmono hβ R ϑ jx jy n J₀ k v) := by
  funext k
  rw [dbarCL_apply]
  simp only [glDbarAnti, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    glDbar_apply, map_sub, map_add, map_sum, map_smul, shH_dHL]
  simp only [crOpW, glKEAntiX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [mul_smul, shH_toH_kq_one δ h0 hmono hβ R n]

/-- **Memoir Proposition 4.15, p. 107, centred at `R/2`**: for `IsCxMat J₀` and
`0 < δ_n < 2π` there is `C` with
`‖(c', ⊖_a(h)(· + R/2) - (1 - 2β)c')‖ ≤ C ‖(∂̄₀ ⊖_a(h))(· + R/2)‖` on level `n`, for all
`R`, `ϑ` and `h`. -/
theorem glKE_anti_centre (hJ : IsCxMat (Jm J₀)) (hn : 0 < δ n) (hn' : δ n < 2 * Real.pi) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R ϑ : ℝ) (jx jy : Fin A.nn) (v : (blocks A δ h0 hmono) n),
      ‖glKEAntiX δ h0 hmono hβ R ϑ jx jy n v‖ ≤
        C * ‖fun k => shH (-(R / 2)) 0 (glDbarAnti δ h0 hmono hβ R ϑ jx jy n J₀ k v)‖ := by
  obtain ⟨-, C, hC, hest⟩ :=
    cyl_dbar_iso_C (hδ := Neck.δ_nonneg δ h0 hmono n) (n := Module.finrank ℝ E) hJ hβ hn hn' (2 + n)
  refine ⟨C, hC, fun R ϑ jx jy v => ?_⟩
  have h := (hest (glKEAntiX δ h0 hmono hβ R ϑ jx jy n v)).1
  rwa [glKE_dbarCL_anti] at h

end Anti

section AntiFilled

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG)

/-- **Memoir (4.18), second equation, on the whole cylinder** (p. 116): for `R = φ(|a|) ≥ 4`,
`⊖̂_a(filledOp a h) = ∂̄₀ ⊖_a(h)` on all of `ℝ × S¹`, in every coordinate `k`. -/
theorem glKE_antiGlue_univ (hR : 4 ≤ glLength a) (h : (secScN J hsm G δ h0 hmono hA hδ hδ0 hG) 0)
    (k : Fin (Module.finrank ℝ E)) :
    glAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k
        (filledOp J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 0 h).1 =
      glDbarAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A)
        0 (J.J q) k h.1 := by
  set Y := (crScN J hsm G δ h0 hmono hA hδ hδ0 hG 0 h).1
  have e : glAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k
          (filledOp J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 0 h).1 -
        glDbarAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A)
          0 (J.J q) k h.1 =
      (2 : ℝ) • (mulHL _ (Neck.m5 isCutoff_stdCutoff (glLength a) (2 + 0))
          (glP δ h0 hmono (glNodeX A) 0 k Y -
            (1 / 2 : ℝ) • glDbar δ h0 hmono 0 (J.J q) (glWP δ h0 hmono (glNodeX A) 0) k h.1) +
        mulHL _ (Neck.m1 isCutoff_stdCutoff (glLength a) (2 + 0))
          (glN δ h0 hmono (glLength a) (glTwist a) (glNodeY A) 0 k Y -
            (1 / 2 : ℝ) • glDbar δ h0 hmono 0 (J.J q)
              (glWN δ h0 hmono (glLength a) (glTwist a) (glNodeY A) 0) k h.1)) := by
    rw [filledOp_antiGlue, glDbarAnti_eq]
    change (2 : ℝ) • (mulHL _ (Neck.m5 isCutoff_stdCutoff (glLength a) (2 + 0))
        (glP δ h0 hmono (glNodeX A) 0 k Y) +
      mulHL _ (Neck.m1 isCutoff_stdCutoff (glLength a) (2 + 0))
        (glN δ h0 hmono (glLength a) (glTwist a) (glNodeY A) 0 k Y)) + _ - _ = _
    simp only [map_sub, map_smul]
    module
  have hv : Neck.Van univ (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (glAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k
          (filledOp J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 0 h).1 -
        glDbarAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A)
          0 (J.J q) k h.1)) := by
    rw [e, map_smul, map_add]
    refine Neck.van_smul _ (Neck.van_add (Neck.van_mulHL
      (glP_crScN_far G δ h0 hmono (glNodeX A) J hsm hA hδ hδ0 hG h k) _
      fun s _ hs' => ?_) (Neck.van_mulHL
        (glN_crScN_far G δ h0 hmono (glLength a) (glTwist a) (glNodeY A) J hsm hA hδ hδ0 hG h k) _
        fun s _ hs' => ?_))
    · simp only [mem_Ioi, not_lt] at hs'
      rw [Neck.βa_one isCutoff_stdCutoff (by linarith), sub_self]
    · simp only [mem_Iio, not_lt] at hs'
      exact Neck.βa_zero isCutoff_stdCutoff (by linarith)
  refine sub_eq_zero.1 (valCLM_injective ?_)
  rw [map_zero]
  apply Lp.ext
  filter_upwards [hv, Lp.coeFn_zero ℝ 2 cyl] with x hx hz
  rw [hx (mem_univ _), hz]; rfl

/-- **Memoir Proposition 4.15 with (4.18), p. 107 and p. 116, on level `0`**: for `R = φ(|a|) ≥ 4`
the translated anti-gluing `(c', ⊖_a(h)(· + R/2) - (1 - 2β)c')` is bounded by the translate of
`⊖̂_a(filledOp a h)`, with a constant independent of `a`. -/
theorem glKE_anti_filled : ∃ C : ℝ, 0 < C ∧ ∀ (a : ℂ) (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG),
    4 ≤ glLength a → ∀ h : (secScN J hsm G δ h0 hmono hA hδ hδ0 hG) 0,
      ‖glKEAntiX δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0
          h.1‖ ≤
        C * ‖fun k => shH (-(glLength a / 2)) 0 (glAnti δ h0 hmono isCutoff_stdCutoff (glLength a)
          (glTwist a) (glNodeX A) (glNodeY A) 0 k
            (filledOp J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 0 h).1)‖ := by
  have hJ : IsCxMat (Jm (J.J q)) := by
    have := isCxMat_Jc (J.sq q) (b := 1) (by norm_num)
    simp only [one_mul] at this
    exact this
  obtain ⟨C, hC, hest⟩ :=
    glKE_anti_centre (A := A) δ h0 hmono isCutoff_stdCutoff 0 (J.J q) hJ hδ0 (hδ 0)
  refine ⟨C, hC, fun a ha ha0 hR h => ?_⟩
  have e : (fun k => shH (-(glLength a / 2)) 0 (glAnti δ h0 hmono isCutoff_stdCutoff (glLength a)
        (glTwist a) (glNodeX A) (glNodeY A) 0 k
          (filledOp J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 0 h).1)) =
      fun k => shH (-(glLength a / 2)) 0 (glDbarAnti δ h0 hmono isCutoff_stdCutoff (glLength a)
        (glTwist a) (glNodeX A) (glNodeY A) 0 (J.J q) k h.1) := by
    funext k
    rw [glKE_antiGlue_univ J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 hR h k]
  rw [e]
  exact hest _ _ _ _ _

end AntiFilled

end GWMemoir
