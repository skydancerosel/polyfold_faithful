import GWMemoir.NcAnyLocMain
import GWMemoir.NcJWitness

/-!
# A witness with `Γ` not invertible far from the diagonal

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.8 (p. 104), 4.23 (p. 118) and 4.25 (p. 121), for `sphere3`, `Q = ℝ⁴`.

## The structure

On `ℝ⁴`, `A(v) = (−v₁, v₀, −v₃, v₂)` and `B(v) = (−v₃, −v₂, v₁, v₀)` satisfy `A² = B² = −1` and
`AB = −BA`, so `J(w) = cos(w₀) A + sin(w₀) B` is a smooth almost complex structure (`jRot`).
With `p = π e₀`, `J(p) = −A = −J(0)`, so `Γ(p, 0) = ½ (1 − J(p) J(0)) = ½ (1 + A²) = 0`
(`gammaFlat_jRot_eq_zero`): `Γ` is not invertible at `(p, 0)`, at distance `π` from the diagonal,
and there is no `NcAnyData` for `J` (`jRot_not_ncAny`).  Near the diagonal `Γ` is invertible
(`jRot_isUnit_near`), which is what the memoir uses (p. 114).

## The witness

The centre `u(y) = y₀ π e₀` takes the values `π e₀` and `0`, so `Γ(u(y), u(y'))` is not
invertible for two points `y, y'` of the sphere.  **`ncAnyLoc_witness`**: an atlas and gluing data
exist, and for them, `δ_n = n + 1` and this centre, Propositions 4.7, 4.25, 4.23 and 4.8 hold
for `f_u(η) = Γ(u + η, u)⁻¹ ∂̄_J(u + η)` on a ball, with linearizations sc-Fredholm of index `4`
(`GWMemoir.ncLoc_memoir_props`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-- `A(v) = (−v₁, v₀, −v₃, v₂)`. -/
def rotA : Euc4 →L[ℝ] Euc4 := mk4 (-pr4 1) (pr4 0) (-pr4 3) (pr4 2)

/-- `B(v) = (−v₃, −v₂, v₁, v₀)`. -/
def rotB : Euc4 →L[ℝ] Euc4 := mk4 (-pr4 3) (-pr4 2) (pr4 1) (pr4 0)

/-- `J(θ) = cos θ A + sin θ B`. -/
def jrot (θ : ℝ) : Euc4 →L[ℝ] Euc4 := Real.cos θ • rotA + Real.sin θ • rotB

theorem jrot_apply (θ : ℝ) (v : Euc4) (i : Fin 4) :
    jrot θ v i = ![-Real.cos θ * v 1 - Real.sin θ * v 3, Real.cos θ * v 0 - Real.sin θ * v 2,
      Real.sin θ * v 1 - Real.cos θ * v 3, Real.sin θ * v 0 + Real.cos θ * v 2] i := by
  simp only [jrot, rotA, rotB, add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, mk4_apply]
  fin_cases i <;> simp <;> ring

theorem jrot_sq (θ : ℝ) : jrot θ ∘L jrot θ = -ContinuousLinearMap.id ℝ Euc4 := by
  have h := Real.cos_sq_add_sin_sq θ
  ext v i
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
    PiLp.neg_apply]
  rw [jrot_apply]
  fin_cases i <;> simp [jrot_apply]
  · linear_combination (-v 0) * h
  · linear_combination (-v 1) * h
  · linear_combination (-v 2) * h
  · linear_combination (-v 3) * h

theorem contDiff_jrot : ContDiff ℝ ∞ (fun w : Euc4 => jrot (w 0)) :=
  ((Real.contDiff_cos.comp (pr4 0).contDiff).smul contDiff_const).add
    ((Real.contDiff_sin.comp (pr4 0).contDiff).smul contDiff_const)

/-- **The almost complex structure `J(w) = cos(w₀) A + sin(w₀) B` of `ℝ⁴`.** -/
def jRot : AlmostComplexStructure Euc4 Euc4 :=
  NcLocCons.acsOfFun (fun w => jrot (w 0)) (fun w => jrot_sq (w 0)) contDiff_jrot

lemma jRot_J (w : Euc4) : jRot.J w = jrot (w 0) := rfl

/-- **`Γ(π e₀, 0) = 0`.** -/
theorem gammaFlat_jRot_eq_zero :
    gammaFlat jRot (EuclideanSpace.single 0 Real.pi) 0 = 0 := by
  ext v i
  simp only [gammaFlat, complexPart, jRot_J, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, PiLp.smul_apply, PiLp.sub_apply, zero_apply, PiLp.zero_apply,
    smul_eq_mul]
  rw [jrot_apply]
  fin_cases i <;> simp [jrot_apply]

/-- **`Γ(π e₀, 0)` is not invertible**, at distance `π` from the diagonal. -/
theorem jRot_not_isUnit : ¬ IsUnit (gammaFlat jRot (EuclideanSpace.single 0 Real.pi) 0) := by
  rw [gammaFlat_jRot_eq_zero, isUnit_zero_iff]
  intro h
  have := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T (EuclideanSpace.single 0 1) 0) h
  simp at this

/-- `‖π e₀ − 0‖ = π`. -/
lemma norm_single_pi : ‖(EuclideanSpace.single 0 Real.pi : Euc4) - 0‖ = Real.pi := by
  rw [sub_zero, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

/-- **There is no `NcAnyData` for `J`.** -/
theorem jRot_not_ncAny (D : NcAnyData Euc4) : D.acs.J ≠ jRot.J := by
  intro h
  have e : gammaFlat D.acs (EuclideanSpace.single 0 Real.pi) 0 =
      gammaFlat jRot (EuclideanSpace.single 0 Real.pi) 0 := by
    simp only [gammaFlat, h]
  exact jRot_not_isUnit (e ▸ D.isUnit _ _)

/-- **Near the diagonal `Γ(w, u)` is invertible** (Memoir p. 114). -/
theorem jRot_isUnit_near (u : Euc4) : ∀ᶠ w in 𝓝 u, IsUnit (gammaFlat jRot w u) :=
  (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
    ((isOpen_gammaFlatUnits jRot).mem_nhds (diag_mem_gammaFlatUnits jRot u))

/-! ## The centre -/

/-- **The centre** `u(y) = y₀ π e₀`. -/
def rotU (y : sphere3.S) : Euc4 := vcG y • EuclideanSpace.single 0 Real.pi

theorem contMDiff_rotU : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ rotU :=
  contMDiff_vcG.smul contMDiff_const

/-- **`Γ(u(y), u(y'))` is not invertible for two points of the sphere.** -/
theorem rotU_not_isUnit :
    ¬ IsUnit (gammaFlat jRot (rotU (show sphere3.S from pt 0))
      (rotU (show sphere3.S from pt 1))) := by
  have e0 : rotU (show sphere3.S from pt 0) = EuclideanSpace.single 0 Real.pi := by
    rw [rotU, ncJ_vcG_pt0, one_smul]
  have e1 : rotU (show sphere3.S from pt 1) = 0 := by
    rw [rotU, ncJ_vcG_pt1, zero_smul]
  rw [e0, e1]
  exact jRot_not_isUnit

lemma finrank_euc4' : Module.finrank ℝ Euc4 = 4 := finrank_euclideanSpace_fin

/-- **Witness**: for `J(w) = cos(w₀) A + sin(w₀) B` on `ℝ⁴` (no `NcAnyData`: `Γ(u(y), u(y'))` is
not invertible for two points of the sphere) and the centre `u(y) = y₀ π e₀`, an atlas and gluing
data exist, and for them and `δ_n = n + 1` the fibre at `u` is an sc-space and there are `r > 0`
and a map `f` on the ball of radius `r` of `H^{3,δ₀}_c(S², u*TQ)` which represents
`f_u(η) = Γ(u + η, u)⁻¹ ∂̄_J(u + η)` and satisfies Propositions 4.7, 4.25, 4.23 and 4.8, with
linearizations at the smooth points sc-Fredholm of index `4` and regularizing. -/
theorem ncAnyLoc_witness :
    ∃ (A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))) (_ : GlueData A),
      (∀ D : NcAnyData Euc4, D.acs.J ≠ jRot.J) ∧
      ¬ IsUnit (gammaFlat jRot (rotU (show sphere3.S from pt 0))
        (rotU (show sphere3.S from pt 1))) ∧
      ∃ (hd : FormsDense jRot (ncJ_atlas rotU A) ncFull_δ ncFull_δ_nonneg ncFull_δ_mono)
        (r : ℝ) (_ : 0 < r)
        (f : (ncJ_secSc rotU A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono) 0 →
          (fibreSc jRot (ncJ_atlas rotU A) ncFull_δ ncFull_δ_nonneg ncFull_δ_mono hd) 0)
        (hf : IsScSmooth (Metric.ball 0 r) f),
        (∀ (η : Section Euc4 sphere3) (_ : IsContSection rotU η)
          (x : (ncJ_secSc rotU A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono) 0),
          x ∈ Metric.ball 0 r → IsRep (A := ncJ_atlas rotU A) η x.1 →
          IsFormRep (A := ncJ_atlas rotU A)
            (fun y => Ring.inverse ((modelLocalAddition Euc4).transport jRot (rotU y) (η y)) ∘L
              sphere3.dbar jRot (rotU + η) y)
            ((f x).1 : (fibreBlocks A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono) 0)) ∧
        Prop_4_7 (Metric.ball 0 r) f ∧ Prop_4_25 (Metric.ball 0 r) f ⊥ ⊤ ∧
        Prop_4_23 (Metric.ball 0 r) f ⊥ ⊤ hf ∧ Prop_4_8 (Metric.ball 0 r) f ∧
        ∀ (x : (ncJ_secSc rotU A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono) 1)
          (hx : x ∈ (ncJ_secSc rotU A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono).lvlSet
            (Metric.ball 0 r) 1)
          (hs : x ∈ (ncJ_secSc rotU A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono).smoothLvl 1),
          IsScFredholm (derivOpAt hf hx hs) ∧ scIndex (derivOpAt hf hx hs) = 4 ∧
          (derivOpAt hf hx hs).IsRegularizing := by
  obtain ⟨A⟩ := sphere3_sectionAtlas (E := Euc4) (0 : Euc4)
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  obtain ⟨hd, r, hr, f, hf, h1, h2, h3, h4, h5, h6⟩ :=
    ncLoc_memoir_props G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_rotU jRot ncFull_δ_pos
  refine ⟨A, G, jRot_not_ncAny, rotU_not_isUnit, hd, r, hr, f, hf, h1, h2, h3, h4, h5,
    fun x hx hs => ?_⟩
  obtain ⟨k1, k2, k3⟩ := h6 x hx hs
  rw [finrank_euc4'] at k2
  exact ⟨k1, by exact_mod_cast k2, k3⟩

end GWMemoir
