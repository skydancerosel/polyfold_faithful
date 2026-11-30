import GWMemoir.SaQFredXEnd

/-!
# The anti-glued equation (4.18) on the end strips of the neck

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116) and the
anti-gluing `⊖_a` (pp. 46–47), at a constant map `u ≡ q`, for `a ≠ 0` and the standard neck
charts with all shifts `s₀ⱼ = 1`.  `saQV_section_anti` reads the second equation on
`(1, R - 1) × S¹`; here it is read on the end strips, as `GWMemoir.SaQFredXEnd` does for the
first equation.

## Reading

`⊖̂_a f̃ = 2(-(1 - β_a) ξ⁺ + β_a τξ⁻) + glComM` (`filledOp_antiGlue`), and `glComM` carries the
factor `β_a'`, which is `0` on both end strips (`saQY_comM`).  On `(0, 1)`, `β_a = 1`, so
`⊖̂_a f̃ = 2 τξ⁻`: the neck row at `y` is read at `R + 1 - s`, where its cut-off is `1`.  On
`(R - 1, R)`, `β_a = 0`, so `⊖̂_a f̃ = -2 ξ⁺`, read at `s + 1`.  In both cases the neck row
represents `½(dη + J₀ dη j)` in the polar chart (`neckRowN_rep`, `formInPolar_projF`), and the
equation reads `⊖̂_a f̃(a, η) = (∂_s + J(q) ∂_t) ⊖̂_a η` with classical derivatives, with no
cut-off factor.

## Main results

* **`saQY_anti_end_x`**, **`saQY_anti_end_y`**: almost everywhere on `(0, 1) × S¹` and on
  `(R - 1, R) × S¹`, `⊖̂_a f̃(a, η) = (∂_s + J(q) ∂_t) ⊖̂_a η`, in every coordinate.
* **`saQY_anti_neck_full`**: with `saQV_section_anti`, almost everywhere on `(0, R) × S¹`,
  `⊖̂_a f̃(a, η) = (∂_s + J(q) ∂_t) ⊖̂_a η - 2β_a' (η(x) + c')`, `c' = glC`.

The witnesses `saQX_witness_nonconst` and `saQX_witness_const` of `GWMemoir.SaQFredX` provide
smooth sections at points of `O_q`.

## What this file leaves open

* The match of `c'` with the circle average `av_a`.
* For `J` not constant near `q`, the neck equations are those of `J(q)`; `∂̄_J` along `Ψ_a` on
  `S_a` is not treated.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "PX" => twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
local notation "PY" => twoSpheres.polar (nodeChart (Sum.inr (pt 2)))

section EndStrip

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (N : NcNodeData E A)
  (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  (J : AlmostComplexStructure E Q) (q : Q)

local notation "SE" => secScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OO" => saO N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OQ" => saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG (saQRadJ J q)
local notation "FN" => N.fN hsm G δ h0 hmono hA hδ hδ0 hG


/-- The commutator `glComM = β_a'(r⁺ + τr⁻ - 2c')` vanishes where `β_a' = 0`. -/
lemma saQY_comM {R ϑ : ℝ} (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) 0) :
    ∀ᵐ y ∂cyl, y.1 ∉ Icc (R / 2 - 2) (R / 2 + 2) →
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0) (glComM δ h0 hmono isCutoff_stdCutoff R ϑ
        (glNodeX A) (glNodeY A) 0 k v) y = 0 := by
  set V := valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
  set T := toH (2 + 0) (δ_nonneg δ h0 hmono 0)
    (Neck.isTest_kq (R := R) (F := fun _ => (1 : ℝ)) isCutoff_stdCutoff contDiff_const)
  set W := (incl32L δ h0 hmono 0) (glWP δ h0 hmono (glNodeX A) 0 k v +
    glWN δ h0 hmono R ϑ (glNodeY A) 0 k v)
  set c := glC δ h0 hmono R ϑ (glNodeX A) (glNodeY A) 0 k v
  have e : glComM δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 k v =
      mulHL _ (Neck.mult_kq (F := fun _ => (1 : ℝ)) isCutoff_stdCutoff contDiff_const (2 + 0)) W -
        (2 : ℝ) • (c • T) := rfl
  rw [e, map_sub, map_smul, map_smul]
  filter_upwards [Lp.coeFn_sub (V (mulHL _ (Neck.mult_kq (F := fun _ => (1 : ℝ))
      isCutoff_stdCutoff contDiff_const (2 + 0)) W)) ((2 : ℝ) • (c • V T)),
    val_mulHL _ (Neck.mult_kq (F := fun _ => (1 : ℝ)) isCutoff_stdCutoff contDiff_const (2 + 0)) W,
    Lp.coeFn_smul (2 : ℝ) (c • V T), Lp.coeFn_smul c (V T),
    Neck.val_toH (m := 2 + 0) (hδ := δ_nonneg δ h0 hmono 0)
      (Neck.isTest_kq (R := R) (F := fun _ => (1 : ℝ)) isCutoff_stdCutoff contDiff_const)]
    with y g1 g2 g3 g4 g5 hy
  rw [g1, Pi.sub_apply, g2, g3, Pi.smul_apply, g4, Pi.smul_apply, g5]
  simp only [kq_eq_zero isCutoff_stdCutoff hy, zero_mul, smul_eq_mul, mul_zero, sub_zero]

/-- **The second equation (4.18) on the end strip `(0, 1) × S¹`**: for the standard neck charts
with `s₀ⱼ = 1`, a point `(a, v)` of `O_q` with `a ≠ 0`, and a smooth section `η` represented by
`v`, almost everywhere on `(0, 1) × S¹`, in every coordinate,
`⊖̂_a f̃(a, η) = (∂_s + J(q) ∂_t) ⊖̂_a η`, with `J(q)` read in the chart at `q`. -/
theorem saQY_anti_end_x (h1 : ∀ j, A.s0 j = 1) (hND : N.D = saQExt J q) (x : OQ) {a : ℂ}
    (hxa : ((x.1 : OO) : (linFamDom SE) 0).1 = a) (ha : a ≠ 0) {v : (blocks A δ h0 hmono) 0}
    (hxv : ((x.1 : OO) : (linFamDom SE) 0).2.1 = v) {η : Section E twoSpheres}
    (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η) (hr : IsRep η v) (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 1 →
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
          (glAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A)
            0 k (FN ((x.1 : OO) : (linFamDom SE) 0)).1) y =
        crd k (fderiv ℝ (saQV_ah stdCutoff (glLength a) (glTwist a) η) y (1, 0) +
          qJMat J q q (fderiv ℝ (saQV_ah stdCutoff (glLength a) (glTwist a) η) y (0, 1))) := by
  have hO := x.1.2
  have ha2 := (mem_saBU_of_mem_saO N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG hO)
  have ha0 := ha2.trans_le (saA2_le_a0 hG)
  subst hxa hxv
  set p := ((x.1 : OO) : (linFamDom SE) 0)
  have hlen := saA1_len hG ha (ha2.trans_le (saA2_le_a1 hG))
  have hR : 6 ≤ glLength p.1 := by linarith [saSig_nonneg hG]
  set R := glLength p.1
  set ϑ := glTwist p.1
  set jx := glNodeX A
  set jy := glNodeY A
  have hY : A.node jy = Sum.inr (pt 2) := saU_node_y
  have hhol : A.hol jy = nodeChart (Sum.inr (pt 2)) := by rw [hA, hY]
  set V := valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
  set rowx := neckRowN G δ h0 hmono (N.D.acs.J 0) (jx, k) p.2.1
  set row := neckRowN G δ h0 hmono (N.D.acs.J 0) (jy, k) p.2.1
  set S := mulHL _ (Neck.m5 isCutoff_stdCutoff R (2 + 0)) (shH (-A.s0 jx) 0 rowx) +
    mulHL _ (Neck.m1 isCutoff_stdCutoff R (2 + 0)) (-(reflH (R + A.s0 jy) ϑ row))
  set C := glComM δ h0 hmono isCutoff_stdCutoff R ϑ jx jy 0 k p.2.1
  have e1 : glAnti δ h0 hmono isCutoff_stdCutoff R ϑ jx jy 0 k (FN p).1 = (2 : ℝ) • S + C := by
    rw [saQN_glAnti_fN N hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 p.2 k,
      filledOp_antiGlue N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 p.2 k]
    rfl
  have hrep := neckRowN_rep G hsm (isContSection_of_const (fun _ => rfl) hs.continuous) hr
    (N.D.acs.J 0) jy k
  have hrow := (measurePreserving_rfT (R + A.s0 jy) ϑ).quasiMeasurePreserving.ae_eq_comp hrep
  have eN : V (-(reflH (R + A.s0 jy) ϑ row)) = -V (reflH (R + A.s0 jy) ϑ row) := map_neg _ _
  filter_upwards [Lp.coeFn_add (V ((2 : ℝ) • S)) (V C), Lp.coeFn_smul (2 : ℝ) (V S),
    val_mulHL_add (Neck.m5 isCutoff_stdCutoff R (2 + 0)) (Neck.m1 isCutoff_stdCutoff R (2 + 0))
      (shH (-A.s0 jx) 0 rowx) (-(reflH (R + A.s0 jy) ϑ row)),
    saQY_comM δ h0 hmono (R := R) (ϑ := ϑ) k p.2.1,
    Lp.coeFn_neg (V (reflH (R + A.s0 jy) ϑ row)), val_reflH (R + A.s0 jy) ϑ row, hrow]
    with y f1 f2 f3 f4 f5 f6 f7 hy
  have hb : βa stdCutoff R y.1 = 1 := βa_one isCutoff_stdCutoff (by linarith [hy.2])
  have hC : V C y = 0 := f4 fun h => by linarith [h.1, hy.2]
  have eS : V ((2 : ℝ) • S) = (2 : ℝ) • V S := map_smul _ _ _
  rw [e1, map_add, f1, Pi.add_apply, eS, f2, Pi.smul_apply, f3, hC, add_zero, hb, sub_self,
    zero_mul, zero_add, one_mul]
  have hneg : V (-(reflH (R + A.s0 jy) ϑ row)) y = -V (reflH (R + A.s0 jy) ϑ row) y := by
    rw [eN]; exact f5
  rw [hneg, f6]
  simp only [Function.comp_apply] at f7
  have f7' : V row (rfT (R + A.s0 jy) ϑ y) = _ := f7
  rw [f7']
  obtain ⟨n, hn⟩ := Neck.rot_int y.2 ϑ
  set F := fun w : ℝ × ℝ => η (PY w)
  have hper : ∀ w : ℝ × ℝ, F (w + ((0 : ℝ), (n : ℝ))) = F w := fun w => by
    simp only [F, polar_nodeChart_inr]
    rw [show w + ((0 : ℝ), (n : ℝ)) = (w.1, w.2 + n) from Prod.ext (add_zero _) rfl,
      expPolar_add_int]
  set c : ℝ × ℝ := (R + 1, ϑ)
  have hpe : rfT (R + A.s0 jy) ϑ y = -y + c + ((0 : ℝ), (n : ℝ)) := by
    simp only [rfT, hn, h1, c]
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  have hp1 : A.s0 jy ≤ (rfT (R + A.s0 jy) ϑ y).1 := by
    simp only [rfT, h1]; linarith [hy.2]
  have hpT := (A.neck_chart jy _ hp1).1
  have hform := formInPolar_projF (q := (0 : E)) (A.isHol jy) hpT (hsm jy _ hpT)
    ((hs.mdifferentiable (by simp)) _) (N.D.acs.J 0)
  rw [formNeckRep, hform, saQN_J0 N J q hND, hhol]
  have hFd : fderiv ℝ F (rfT (R + A.s0 jy) ϑ y) = fderiv ℝ F (-y + c) := by
    rw [hpe, ← fderiv_comp_add_right (𝕜 := ℝ) (f := F) (x := -y + c) ((0 : ℝ), (n : ℝ))]
    congr 1
    funext w
    exact hper w
  have hev : saQV_ah stdCutoff R ϑ η =ᶠ[𝓝 y] fun z => F (-z + c) := by
    have hyU : y ∈ {z : ℝ × ℝ | z.1 < R / 2 - 1} := by
      change y.1 < R / 2 - 1; linarith [hy.2]
    filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds hyU] with z hz
    have hz' : z.1 ≤ R / 2 - 1 := le_of_lt hz
    simp only [saQV_ah, βa_one isCutoff_stdCutoff hz', sub_self, neg_zero, zero_smul, zero_add,
      one_smul, F, c]
    congr 2
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  have hgv : fderiv ℝ (saQV_ah stdCutoff R ϑ η) y =
      (fderiv ℝ F (-y + c)).comp (-(ContinuousLinearMap.id ℝ (ℝ × ℝ))) := by
    rw [hev.fderiv_eq]
    have e : (fun z => F (-z + c)) = (fun w => F (w + c)) ∘ (ContinuousLinearEquiv.neg ℝ) := by
      funext z; rfl
    rw [e, ContinuousLinearEquiv.comp_right_fderiv, fderiv_comp_add_right]
    rfl
  have hst1 : (rfT (R + A.s0 jy) ϑ y).1 - A.s0 jy = R - y.1 := by
    simp only [rfT, h1]; ring
  rw [hst1, Real.smoothTransition.one_of_one_le (by linarith [hy.2]), hgv, hFd]
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply, map_neg, map_add, map_smul, smul_eq_mul]
  ring

/-- **The second equation (4.18) on the end strip `(R - 1, R) × S¹`**: in the setting of
`saQY_anti_end_x`, almost everywhere on `(R - 1, R) × S¹`, in every coordinate,
`⊖̂_a f̃(a, η) = (∂_s + J(q) ∂_t) ⊖̂_a η`. -/
theorem saQY_anti_end_y (h1 : ∀ j, A.s0 j = 1) (hND : N.D = saQExt J q) (x : OQ) {a : ℂ}
    (hxa : ((x.1 : OO) : (linFamDom SE) 0).1 = a) (ha : a ≠ 0) {v : (blocks A δ h0 hmono) 0}
    (hxv : ((x.1 : OO) : (linFamDom SE) 0).2.1 = v) {η : Section E twoSpheres}
    (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η) (hr : IsRep η v) (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo (glLength a - 1) (glLength a) →
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
          (glAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A)
            0 k (FN ((x.1 : OO) : (linFamDom SE) 0)).1) y =
        crd k (fderiv ℝ (saQV_ah stdCutoff (glLength a) (glTwist a) η) y (1, 0) +
          qJMat J q q (fderiv ℝ (saQV_ah stdCutoff (glLength a) (glTwist a) η) y (0, 1))) := by
  have hO := x.1.2
  have ha2 := (mem_saBU_of_mem_saO N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG hO)
  have ha0 := ha2.trans_le (saA2_le_a0 hG)
  subst hxa hxv
  set p := ((x.1 : OO) : (linFamDom SE) 0)
  have hlen := saA1_len hG ha (ha2.trans_le (saA2_le_a1 hG))
  have hR : 6 ≤ glLength p.1 := by linarith [saSig_nonneg hG]
  set R := glLength p.1
  set ϑ := glTwist p.1
  set jx := glNodeX A
  set jy := glNodeY A
  have hX : A.node jx = Sum.inl (pt 2) := saU_node_x
  have hhol : A.hol jx = nodeChart (Sum.inl (pt 2)) := by rw [hA, hX]
  set V := valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
  set row := neckRowN G δ h0 hmono (N.D.acs.J 0) (jx, k) p.2.1
  set rowy := neckRowN G δ h0 hmono (N.D.acs.J 0) (jy, k) p.2.1
  set S := mulHL _ (Neck.m5 isCutoff_stdCutoff R (2 + 0)) (shH (-A.s0 jx) 0 row) +
    mulHL _ (Neck.m1 isCutoff_stdCutoff R (2 + 0)) (-(reflH (R + A.s0 jy) ϑ rowy))
  set C := glComM δ h0 hmono isCutoff_stdCutoff R ϑ jx jy 0 k p.2.1
  have e1 : glAnti δ h0 hmono isCutoff_stdCutoff R ϑ jx jy 0 k (FN p).1 = (2 : ℝ) • S + C := by
    rw [saQN_glAnti_fN N hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 p.2 k,
      filledOp_antiGlue N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 p.2 k]
    rfl
  have hrow := coeFn_shH_s row (neckRowN_rep G hsm (isContSection_of_const (fun _ => rfl)
    hs.continuous) hr (N.D.acs.J 0) jx k) (-A.s0 jx)
  filter_upwards [Lp.coeFn_add (V ((2 : ℝ) • S)) (V C), Lp.coeFn_smul (2 : ℝ) (V S),
    val_mulHL_add (Neck.m5 isCutoff_stdCutoff R (2 + 0)) (Neck.m1 isCutoff_stdCutoff R (2 + 0))
      (shH (-A.s0 jx) 0 row) (-(reflH (R + A.s0 jy) ϑ rowy)),
    saQY_comM δ h0 hmono (R := R) (ϑ := ϑ) k p.2.1, hrow]
    with y f1 f2 f3 f4 f5 hy
  have hb : βa stdCutoff R y.1 = 0 := βa_zero isCutoff_stdCutoff (by linarith [hy.1])
  have hC : V C y = 0 := f4 fun h => by linarith [h.2, hy.1]
  have eS : V ((2 : ℝ) • S) = (2 : ℝ) • V S := map_smul _ _ _
  rw [e1, map_add, f1, Pi.add_apply, eS, f2, Pi.smul_apply, f3, hC, add_zero, hb, zero_mul,
    add_zero]
  have f5' : V (shH (-A.s0 jx) 0 row) y = _ := f5
  rw [f5']
  have hpe : (y.1 - -A.s0 jx, y.2) = (y.1 + 1, y.2) := by rw [h1, sub_neg_eq_add]
  have hp1 : A.s0 jx ≤ (y.1 + 1, y.2).1 := by rw [h1]; simp only; linarith [hy.1]
  have hpT := (A.neck_chart jx (y.1 + 1, y.2) hp1).1
  have hform := formInPolar_projF (q := (0 : E)) (A.isHol jx) hpT (hsm jx _ hpT)
    ((hs.mdifferentiable (by simp)) _) (N.D.acs.J 0)
  rw [hpe, formNeckRep, hform, h1, saQN_J0 N J q hND, hhol]
  set F := fun w : ℝ × ℝ => η (PX w)
  have hev : saQV_ah stdCutoff R ϑ η =ᶠ[𝓝 y] fun z => -F (z + (1, 0)) := by
    have hyU : y ∈ {z : ℝ × ℝ | R / 2 + 1 < z.1} := by
      change R / 2 + 1 < y.1; linarith [hy.1]
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hyU] with z hz
    have hz' : R / 2 + 1 ≤ z.1 := le_of_lt hz
    simp only [saQV_ah, βa_zero isCutoff_stdCutoff hz', sub_zero, one_smul, zero_smul, add_zero,
      F, neg_smul]
    rw [show z + ((1 : ℝ), (0 : ℝ)) = (z.1 + 1, z.2) from Prod.ext rfl (add_zero _)]
  have hgv : fderiv ℝ (saQV_ah stdCutoff R ϑ η) y = -fderiv ℝ F (y.1 + 1, y.2) := by
    rw [hev.fderiv_eq, show (fun z => -F (z + ((1 : ℝ), (0 : ℝ)))) =
      -(fun z => F (z + ((1 : ℝ), (0 : ℝ)))) from rfl, fderiv_neg,
      fderiv_comp_add_right (𝕜 := ℝ) (f := F) (x := y) ((1 : ℝ), (0 : ℝ))]
    congr 2
    exact Prod.ext rfl (add_zero _)
  rw [hgv, add_sub_cancel_right, Real.smoothTransition.one_of_one_le (by linarith [hy.1])]
  simp only [_root_.neg_apply, map_neg, map_add, map_smul, smul_eq_mul]
  ring

/-- **The second equation (4.18) on the open neck `(0, R) × S¹`**: for the standard neck charts
with `s₀ⱼ = 1`, a point `(a, v)` of `O_q` with `a ≠ 0`, and a smooth section `η` with matching
values represented by `v`, smooth on the punctured discs, almost everywhere on `(0, R) × S¹`, in
every coordinate, `⊖̂_a f̃(a, η) = (∂_s + J(q) ∂_t) ⊖̂_a η - 2β_a' (η(x) + c')`, `c' = glC`.  On
the end strips `β_a' = 0`. -/
theorem saQY_anti_neck_full (h1 : ∀ j, A.s0 j = 1) (hND : N.D = saQExt J q) (x : OQ)
    {a : ℂ} (hxa : ((x.1 : OO) : (linFamDom SE) 0).1 = a) (ha : a ≠ 0)
    {v : (blocks A δ h0 hmono) 0} (hxv : ((x.1 : OO) : (linFamDom SE) 0).2.1 = v)
    {η : Section E twoSpheres} (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η) (hr : IsRep η v)
    (hm : IsMatchingSection twoSpheres η)
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) →
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
          (glAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A)
            0 k (FN ((x.1 : OO) : (linFamDom SE) 0)).1) y =
        crd k (fderiv ℝ (saQV_ah stdCutoff (glLength a) (glTwist a) η) y (1, 0) +
            qJMat J q q (fderiv ℝ (saQV_ah stdCutoff (glLength a) (glTwist a) η) y (0, 1))) -
          2 * dβa stdCutoff (glLength a) y.1 * (crd k (η nodeU_x) +
            glC δ h0 hmono (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k v) := by
  have hR : 6 ≤ glLength a := by
    have ha2 : ‖a‖ < saA2 hG := by
      rw [← hxa]; exact mem_saBU_of_mem_saO N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG x.1.2
    have := saA1_len hG ha (ha2.trans_le (saA2_le_a1 hG))
    linarith [saSig_nonneg hG]
  filter_upwards [saQY_anti_end_x N hsm G δ h0 hmono hA hδ hδ0 hG J q h1 hND x hxa ha hxv hs
      hr k,
    saQY_anti_end_y N hsm G δ h0 hmono hA hδ hδ0 hG J q h1 hND x hxa ha hxv hs hr k,
    saQV_section_anti N hsm G δ h0 hmono hA hδ hδ0 hG J q h1 hND x hxa ha hxv hr hm hX hY k,
    ae_fst_ne 1, ae_fst_ne (glLength a - 1)] with y e1 e2 e3 n1 n2 hy
  rcases lt_or_gt_of_ne n1 with l1 | g1
  · rw [e1 ⟨hy.1, l1⟩, dβa_eq_zero isCutoff_stdCutoff fun h => by linarith [h.1]]
    ring
  rcases lt_or_gt_of_ne n2 with l2 | g2
  · exact e3 ⟨g1, l2⟩
  · rw [e2 ⟨g2, hy.2⟩, dβa_eq_zero isCutoff_stdCutoff fun h => by linarith [h.2]]
    ring

end EndStrip

end GWMemoir
