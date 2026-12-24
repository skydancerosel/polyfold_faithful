import GWMemoir.General.ContractionFormNodes
import GWMemoir.General.ContractionFormShift
import GWMemoir.General.ContractionFormNeckRegularity

/-!
# The derivative of the filled section on the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, formulas (4.4), (4.5) and §4.4, pp. 113–121.

* `neckFill_shift`: the formula for the filled section on the shorter necks of a shifted atlas.
* **`neckFill_derCoef_glued`**, **`neckFill_derCoef_free`**: for the coefficients of the derivative the glued part is
  `M (½ (∂_s ζ + 𝒥 ∂_t ζ) + N ζ)`.
* **`NodeMaps.op_glued_eq`**, **`NodeMaps.op_free_eq`**: the operator of the family of the coefficients in the same form.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff βa F3 F4 glLength glTwist βa_zero βa_one)

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-! ## 1. Shorter necks -/

/-- **The formula for the filled section** on a neck of the length `R`. -/
def fillVal (β : ℝ → ℝ) (Φ₁ Φ₂ : V → V →L[ℝ] E) (P₁ P₂ : V →L[ℝ] E) (R ϑ : ℝ) (Fx Fy : ℝ × ℝ → V)
    (p : ℝ × ℝ) : E :=
  F3 (βa β R p.1) • (Φ₁ (glueVal β R ϑ Fx Fy p) (fderiv ℝ (glueVal β R ϑ Fx Fy) p (1, 0)) +
      Φ₂ (glueVal β R ϑ Fx Fy p) (fderiv ℝ (glueVal β R ϑ Fx Fy) p (0, 1))) -
    F4 (βa β R p.1) • (P₁ (fderiv ℝ (antiVal β R ϑ (midMean R Fx Fy) Fx Fy) p (1, 0)) +
      P₂ (fderiv ℝ (antiVal β R ϑ (midMean R Fx Fy) Fx Fy) p (0, 1)))

lemma fderiv_shiftPt (F : ℝ × ℝ → V) (s₀ : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (fun q => F (shiftPt s₀ q)) p = fderiv ℝ F (shiftPt s₀ p) := by
  have e : ∀ q, shiftPt s₀ q = q + (s₀, 0) := fun q => Prod.ext rfl (by simp [shiftPt])
  simp only [e]; exact fderiv_comp_add_right (f := F) (x := p) (s₀, 0)

variable {β : ℝ → ℝ} {Φ₁ Φ₂ : V → V →L[ℝ] E} {P₁ P₂ : V →L[ℝ] E} {a : ℂ} {Fx Fy : ℝ × ℝ → V}

/-- **The filled section on the shorter necks.** -/
theorem neckFill_shift (ha : a ≠ 0) (s₀ : ℝ) (p : ℝ × ℝ) :
    neckFill β Φ₁ Φ₂ P₁ P₂ a Fx Fy (shiftPt s₀ p) = fillVal β Φ₁ Φ₂ P₁ P₂ (glLength a - 2 * s₀) (glTwist a)
      (fun q => Fx (shiftPt s₀ q)) (fun q => Fy (shiftPt s₀ q)) p := by
  have hb : ∀ s, βa β (glLength a) (s + s₀) = βa β (glLength a - 2 * s₀) s := fun s => by
    unfold Neck.βa; congr 1; ring
  have hp : ∀ q : ℝ × ℝ, ((glLength a - (q.1 + s₀), glTwist a - q.2) : ℝ × ℝ) =
      shiftPt s₀ (glLength a - 2 * s₀ - q.1, glTwist a - q.2) := fun q =>
    Prod.ext (by simp only [shiftPt]; ring) rfl
  have hm : midMean (glLength a - 2 * s₀) (fun q => Fx (shiftPt s₀ q)) (fun q => Fy (shiftPt s₀ q)) =
      midMean (glLength a) Fx Fy := by
    have : (glLength a - 2 * s₀) / 2 + s₀ = glLength a / 2 := by ring
    simp only [midMean, shiftPt, this]
  have h1 : (fun q => glueVal β (glLength a) (glTwist a) Fx Fy (shiftPt s₀ q)) =
      glueVal β (glLength a - 2 * s₀) (glTwist a) (fun q => Fx (shiftPt s₀ q)) fun q => Fy (shiftPt s₀ q) := by
    funext q
    simp only [glueVal]
    rw [show (shiftPt s₀ q).1 = q.1 + s₀ from rfl, show (shiftPt s₀ q).2 = q.2 from rfl, hb, hp]
  have h2 : (fun q => antiVal β (glLength a) (glTwist a) (midMean (glLength a) Fx Fy) Fx Fy (shiftPt s₀ q)) =
      antiVal β (glLength a - 2 * s₀) (glTwist a) (midMean (glLength a) Fx Fy)
        (fun q => Fx (shiftPt s₀ q)) fun q => Fy (shiftPt s₀ q) := by
    funext q
    simp only [antiVal]
    rw [show (shiftPt s₀ q).1 = q.1 + s₀ from rfl, show (shiftPt s₀ q).2 = q.2 from rfl, hb, hp]
  have h1' : glueVal β (glLength a) (glTwist a) Fx Fy (shiftPt s₀ p) = _ := congrFun h1 p
  rw [neckFill, if_neg ha, fillVal, hm, ← h1', ← h1, ← h2, fderiv_shiftPt, fderiv_shiftPt,
    show (shiftPt s₀ p).1 = p.1 + s₀ from rfl, hb]
  rfl

theorem neckFill_shift_zero (s₀ : ℝ) (p : ℝ × ℝ) :
    neckFill β Φ₁ Φ₂ P₁ P₂ 0 Fx Fy (shiftPt s₀ p) =
      Φ₁ (Fx (shiftPt s₀ p)) (fderiv ℝ (fun q => Fx (shiftPt s₀ q)) p (1, 0)) +
        Φ₂ (Fx (shiftPt s₀ p)) (fderiv ℝ (fun q => Fx (shiftPt s₀ q)) p (0, 1)) := by
  rw [neckFill, if_pos rfl, fderiv_shiftPt]

/-! ## 2. The coefficients of the derivative -/

private lemma fderiv_triple {w : ℝ × ℝ → E × E} {g : ℝ × ℝ → E} {p : ℝ × ℝ} (hw : DifferentiableAt ℝ w p)
    (hg : DifferentiableAt ℝ g p) (v : ℝ × ℝ) :
    fderiv ℝ (fun q => (w q, ((0 : E), g q))) p v = (fderiv ℝ w p v, ((0 : E), fderiv ℝ g p v)) := by
  have h := (hw.hasFDerivAt.prodMk ((hasFDerivAt_const (0 : E) p).prodMk hg.hasFDerivAt)).fderiv
  rw [h]; rfl

/-- The part of first order and the part of order zero along `w`, applied to `g`. -/
def NodeCoeff.val (C : NodeCoeff E) (w : ℝ × ℝ → E × E) (g : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  (1 / 2 : ℝ) • (fderiv ℝ g p (1, 0) + C.G (w p) (fderiv ℝ g p (0, 1))) +
    C.zero (w p) (fderiv ℝ w p (1, 0)) (fderiv ℝ w p (0, 1)) (g p)

/-- **The coefficients of the derivative** at the pair `(w, (0, g))`. -/
theorem NodeCoeff.derCoef_val (C : NodeCoeff E) {w : ℝ × ℝ → E × E} {g : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hw : DifferentiableAt ℝ w p) (hg : DifferentiableAt ℝ g p) (hm : w p ∈ ball C.z C.ε) :
    derCoef C.Φ₁ (w p, ((0 : E), g p)) (fderiv ℝ (fun q => (w q, ((0 : E), g q))) p (1, 0)) +
      derCoef C.Φ₂ (w p, ((0 : E), g p)) (fderiv ℝ (fun q => (w q, ((0 : E), g q))) p (0, 1)) =
        C.M (w p) (C.val w g p) := by
  rw [fderiv_triple hw hg, fderiv_triple hw hg, derCoef_apply, derCoef_apply, NodeCoeff.val]
  exact C.lin_eq hm _ _ _ _ _

variable (E) in
/-- The projection `(w, (0, ζ)) ↦ ζ`. -/
def lastL : (E × E) × (E × E) →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ (E × E) (E × E))

variable {wx wy : ℝ × ℝ → E × E} {gx gy : ℝ × ℝ → E} (hβ : IsCutoff β) {R ϑ : ℝ}

private lemma glue_triple : glueVal β R ϑ (fun q => (wx q, ((0 : E), gx q))) (fun q => (wy q, ((0 : E), gy q))) =
    fun q => (glueVal β R ϑ wx wy q, ((0 : E), glueVal β R ϑ gx gy q)) := by
  funext q; simp [glueVal]

include hβ in
/-- **The derivative of the filled section on a glued neck.** -/
theorem fillVal_derCoef (C : NodeCoeff E) (hR : 14 ≤ R) (hwx : NeckReg wx) (hwy : NeckReg wy)
    (hgx : NeckReg gx) (hgy : NeckReg gy) {p : ℝ × ℝ} (hp : 0 ≤ p.1)
    (hm : p.1 < R / 2 + 1 → glueVal β R ϑ wx wy p ∈ ball C.z C.ε) :
    fillVal β (derCoef C.Φ₁) (derCoef C.Φ₂) (lastL E) (C.J₀.comp (lastL E)) R ϑ
        (fun q => (wx q, ((0 : E), gx q))) (fun q => (wy q, ((0 : E), gy q))) p =
      F3 (βa β R p.1) • C.M (glueVal β R ϑ wx wy p)
          (C.val (glueVal β R ϑ wx wy) (glueVal β R ϑ gx gy) p) -
        F4 (βa β R p.1) • (fderiv ℝ (antiVal β R ϑ (midMean R gx gy) gx gy) p (1, 0) +
          C.J₀ (fderiv ℝ (antiVal β R ϑ (midMean R gx gy) gx gy) p (0, 1))) := by
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hz : NeckReg fun _ : ℝ × ℝ => (0 : E) := fun _ _ => contDiffAt_const
  have ix : MidInt R fun q => ((0 : E), gx q) := (hz.midInt hR0).prodMk (hgx.midInt hR0)
  have iy : MidInt R fun q => ((0 : E), gy q) := (hz.midInt hR0).prodMk (hgy.midInt hR0)
  have em : lastL E (midMean R (fun q => (wx q, ((0 : E), gx q))) (fun q => (wy q, ((0 : E), gy q)))) =
      midMean R gx gy := by
    rw [midMean_prod (hwx.midInt hR0) (hwy.midInt hR0) ix iy,
      midMean_prod (hz.midInt hR0) (hz.midInt hR0) (hgx.midInt hR0) (hgy.midInt hR0)]; rfl
  have hA : ∀ v, lastL E (fderiv ℝ (antiVal β R ϑ (midMean R (fun q => (wx q, ((0 : E), gx q)))
      (fun q => (wy q, ((0 : E), gy q)))) (fun q => (wx q, ((0 : E), gx q)))
        (fun q => (wy q, ((0 : E), gy q)))) p v) =
      fderiv ℝ (antiVal β R ϑ (midMean R gx gy) gx gy) p v := fun v => by
    set M := midMean R (fun q => (wx q, ((0 : E), gx q))) (fun q => (wy q, ((0 : E), gy q)))
    have d := (NeckReg.contDiffAt_anti (Fx := fun q => (wx q, ((0 : E), gx q)))
      (Fy := fun q => (wy q, ((0 : E), gy q))) hβ (fun q hq => (hwx q hq).prodMk (contDiffAt_const.prodMk (hgx q hq)))
      (fun q hq => (hwy q hq).prodMk (contDiffAt_const.prodMk (hgy q hq))) (ϑ := ϑ) (by linarith : 2 < R) M
      hp).differentiableAt (by simp)
    have e : (fun q => lastL E (antiVal β R ϑ M (fun q => (wx q, ((0 : E), gx q)))
        (fun q => (wy q, ((0 : E), gy q))) q)) = antiVal β R ϑ (midMean R gx gy) gx gy := by
      funext q
      rw [← em, antiVal, antiVal, map_sub, map_smul, map_smul, map_sub, map_sub]; rfl
    rw [← e]
    exact (congrArg (fun T : ℝ × ℝ →L[ℝ] E => T v)
      ((lastL E).hasFDerivAt.comp p d.hasFDerivAt).fderiv).symm
  rw [fillVal, ContinuousLinearMap.comp_apply, hA, hA]
  congr 1
  rcases lt_or_ge p.1 (R / 2 + 1) with h | h
  · congr 1
    rw [glue_triple]
    exact C.derCoef_val ((NeckReg.contDiffAt_glue hβ hwx hwy hp (by linarith)).differentiableAt (by simp))
      ((NeckReg.contDiffAt_glue hβ hgx hgy hp (by linarith)).differentiableAt (by simp)) (hm h)
  · rw [βa_zero hβ h, Neck.F3_zero, zero_smul, zero_smul]

/-! ## 3. The operator of the family -/

variable {m : ℕ} {X : NodalSurface m} {C : X.nodes → NodeCoeff E} {B : Type*} (Y : NodeMaps X C B)
  {g : nodalPts X → ℝ × ℝ → E}

private lemma integral_reflect {f : ℝ → E} (hf : Function.Periodic f 1) (c : ℝ) :
    ∫ t in Ioc (0 : ℝ) 1, f (c - t) = ∫ t in Ioc (0 : ℝ) 1, f t := by
  rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun t => f t) c, sub_zero]
  have := hf.intervalIntegral_add_eq (c - 1) 0
  rwa [sub_add_cancel, zero_add] at this

namespace NodeMaps

/-- **The operator on a glued neck.** -/
theorem op_glued_eq (hg : ∀ x, NeckReg (g x)) (hp : ∀ x s t, g x (s, t + 1) = g x (s, t)) {b : B}
    {x : nodalPts X} (hx : Y.gl b (nodeOf x)) {p : ℝ × ℝ} (h0 : 0 ≤ p.1) :
    Y.family.op b g x p = F3 (βa Y.β (Y.R b (nodeOf x)) p.1) • (C (nodeOf x)).val (Y.map b x)
        (glueVal Y.β (Y.R b (nodeOf x)) (Y.ϑ b (nodeOf x)) (g x) (g (partner x))) p -
      F4 (βa Y.β (Y.R b (nodeOf x)) p.1) •
        (fderiv ℝ (antiVal Y.β (Y.R b (nodeOf x)) (Y.ϑ b (nodeOf x)) (midMean (Y.R b (nodeOf x)) (g x)
          (g (partner x))) (g x) (g (partner x))) p (1, 0) +
        (C (nodeOf x)).J₀ (fderiv ℝ (antiVal Y.β (Y.R b (nodeOf x)) (Y.ϑ b (nodeOf x))
          (midMean (Y.R b (nodeOf x)) (g x) (g (partner x))) (g x) (g (partner x))) p (0, 1))) := by
  have hR := Y.R_ge b _ hx
  let D := Y.family.glued (fun _ : Unit => b) (nodeOf x)
  let j : Y.family.Glued (fun _ : Unit => b) (nodeOf x) := ⟨((), x), rfl, hx⟩
  let f : Y.family.Glued (fun _ : Unit => b) (nodeOf x) → ℝ × ℝ → E := fun j => g j.1.2
  have e0 : Y.family.op b g x p = D.data.op f j p := congrFun (dif_pos hx) p
  have e1 : D.data.glu f j = glueVal Y.β (Y.R b (nodeOf x)) (Y.ϑ b (nodeOf x)) (g x) (g (partner x)) := rfl
  have e2 : D.data.mean (D.data.glu f) j = midMean (Y.R b (nodeOf x)) (g x) (g (partner x)) := by
    have h1 : D.data.mean (D.data.glu f) j = ∫ t in Ioc (0 : ℝ) 1,
        ((1 / 2 : ℝ) • g x (Y.R b (nodeOf x) / 2, t) +
          (1 / 2 : ℝ) • g (partner x) (Y.R b (nodeOf x) / 2, Y.ϑ b (nodeOf x) - t)) := by
      change ∫ t in Ioc (0 : ℝ) 1, D.data.glu f j (Y.R b (nodeOf x) / 2, t) = _
      rw [e1]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [glueVal, Neck.βa_half Y.isCutoff]
      rw [show Y.R b (nodeOf x) - Y.R b (nodeOf x) / 2 = Y.R b (nodeOf x) / 2 by ring]
      norm_num
    have hR0 : (0 : ℝ) ≤ Y.R b (nodeOf x) := by linarith
    have i1 := (hg x).midInt hR0
    have hc : Continuous fun t : ℝ => g (partner x) (Y.R b (nodeOf x) / 2, Y.ϑ b (nodeOf x) - t) :=
      continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := g (partner x))
        (f := fun t : ℝ => (Y.R b (nodeOf x) / 2, Y.ϑ b (nodeOf x) - t))
        (hg _ _ (by simp only; linarith)).continuousAt (by fun_prop)
    have i2 : IntegrableOn (fun t : ℝ => g (partner x) (Y.R b (nodeOf x) / 2, Y.ϑ b (nodeOf x) - t))
        (Ioc 0 1) := (hc.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
    have h2 := integral_add (i1.smul (1 / 2 : ℝ)) (i2.smul (1 / 2 : ℝ))
    simp only [Pi.smul_apply] at h2
    rw [h1, h2, integral_smul, integral_smul, midMean,
      integral_reflect (f := fun t => g (partner x) (Y.R b (nodeOf x) / 2, t)) fun t => hp _ _ _]
  have e3 : D.data.ant (D.data.mean (D.data.glu f)) f j = antiVal Y.β (Y.R b (nodeOf x)) (Y.ϑ b (nodeOf x))
      (midMean (Y.R b (nodeOf x)) (g x) (g (partner x))) (g x) (g (partner x)) := by
    rw [← e2]; rfl
  have two : ∀ v : E, (2 : ℝ) • ((1 / 2 : ℝ) • v) = v := fun v => by rw [smul_smul]; norm_num
  rw [e0, NeckData.op, e3, dbarC, two]
  refine congrArg₂ (· - ·) ?_ rfl
  rcases lt_or_ge p.1 (Y.R b (nodeOf x) / 2 + 1) with h | h
  · have hd : DifferentiableAt ℝ (D.data.glu f j) p := by
      rw [e1]
      exact (NeckReg.contDiffAt_glue Y.isCutoff (hg x) (hg _) h0 (by linarith)).differentiableAt (by simp)
    rw [D.lin_eq hd]; rfl
  · have : D.data.b j p = 0 := βa_zero Y.isCutoff h
    rw [this, βa_zero Y.isCutoff h, Neck.F3_zero, zero_smul, zero_smul]

/-- **The operator at a node which is not glued.** -/
theorem op_free_eq {b : B} {x : nodalPts X} (hx : ¬Y.gl b (nodeOf x)) (p : ℝ × ℝ) :
    Y.family.op b g x p = (C (nodeOf x)).val (Y.map b x) (g x) p := congrFun (dif_neg hx) p

end NodeMaps

end GWMemoir.General
