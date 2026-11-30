import GWMemoir.SaQFredX

/-!
# The glued equation (4.18) on the end strips of the neck

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116), at a
constant map `u ≡ q` into a manifold `Q`, for `a ≠ 0` and the standard neck charts with all
shifts `s₀ⱼ = 1`.  `saQW_section_neck` reads the first equation on `(1, R - 1) × S¹`; here it is
read on the end strips `(0, 1) × S¹` and `(R - 1, R) × S¹`, where the neck rows of `D` also carry
the chart-change terms.

## Reading

On `(0, 1)` the cut-off `β_a` is `1` and `β_a' = 0`, so `⊕̂_a f̃ = ξ⁺`, the neck row at `x` of `D`
shifted by `s₀`; on `(R - 1, R)` it is `τξ⁻`.  The neck row is `½ (∂_s + J₀ ∂_t)` of the cut-off
block `β⁺(s)(v⁺ - c)` less the chart-change terms, which on representatives are
`½ β⁺'(s)(v⁺ - c)` (`neckRowN`); together they represent the form `½(dη + J₀ dη j)` read in the
polar chart with the cut-off `β⁺` (`neckRowN_rep`, `formInPolar_projF`).  Thus on the end strips
the chart-change terms cancel the derivative of the cut-off, and the equation reads
`⊕̂_a f̃(a, η) = β⁺(s) β⁺(R - s) · ½ (∂_s + J(q) ∂_t) ⊕_a η` with classical derivatives.

## Main results

* **`saQX_section_end_x`**: almost everywhere on `(0, 1) × S¹`,
  `⊕̂_a f̃(a, η) = β⁺(s) · ½ (∂_s + J(q) ∂_t) ⊕_a η`, in every coordinate.
* **`saQX_section_end_y`**: almost everywhere on `(R - 1, R) × S¹`,
  `⊕̂_a f̃(a, η) = β⁺(R - s) · ½ (∂_s + J(q) ∂_t) ⊕_a η`.
* **`saQX_section_neck_full`**: with `saQW_section_neck`, almost everywhere on the open neck
  `(0, R) × S¹`, `⊕̂_a f̃(a, η) = β⁺(s) β⁺(R - s) · ½ (∂_s + J(q) ∂_t) ⊕_a η`.

The section `η` is smooth on `S² ⊔ S²`; the witnesses `saQX_witness_nonconst` and
`saQX_witness_const` of `GWMemoir.SaQFredX` provide such sections at points of `O_q`.

## What this file leaves open

* The anti-glued equation on the end strips.
* For `J` not constant near `q`, the neck equations are those of `J(q)`, as in
  `GWMemoir.SaQFredW`; `∂̄_J` along `Ψ_a` on `S_a` is not treated.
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

/-- **The first equation (4.18) on the end strip `(0, 1) × S¹`**: for the standard neck charts
with `s₀ⱼ = 1`, a point `(a, v)` of `O_q` with `a ≠ 0`, and a smooth section `η` represented by
`v`, almost everywhere on `(0, 1) × S¹`, in every coordinate,
`⊕̂_a f̃(a, η) = β⁺(s) · ½ (∂_s + J(q) ∂_t) ⊕_a η`, with `J(q)` read in the chart at `q`. -/
theorem saQX_section_end_x (h1 : ∀ j, A.s0 j = 1) (hND : N.D = saQExt J q) (x : OQ) {a : ℂ}
    (hxa : ((x.1 : OO) : (linFamDom SE) 0).1 = a) (ha : a ≠ 0) {v : (blocks A δ h0 hmono) 0}
    (hxv : ((x.1 : OO) : (linFamDom SE) 0).2.1 = v) {η : Section E twoSpheres}
    (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η) (hr : IsRep η v) (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 1 →
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
          (glHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0
            k (FN ((x.1 : OO) : (linFamDom SE) 0)).1) y =
        Real.smoothTransition y.1 *
          crd k ((1 / 2 : ℝ) • (fderiv ℝ (saQW_gv stdCutoff (glLength a) (glTwist a) η) y (1, 0) +
            qJMat J q q (fderiv ℝ (saQW_gv stdCutoff (glLength a) (glTwist a) η) y (0, 1)))) := by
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
  have hX : A.node jx = Sum.inl (pt 2) := saU_node_x
  have hhol : A.hol jx = nodeChart (Sum.inl (pt 2)) := by rw [hA, hX]
  set Y := (crScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG 0 p.2).1
  set V := valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
  set row := neckRowN G δ h0 hmono (N.D.acs.J 0) (jx, k) p.2.1
  have e1 : glHat δ h0 hmono isCutoff_stdCutoff R ϑ jx (glNodeY A) 0 k (FN p).1 =
      (mulHL _ (Neck.m1 isCutoff_stdCutoff R (2 + 0)) (shH (-A.s0 jx) 0 row) +
        mulHL _ (Neck.m2 isCutoff_stdCutoff R (2 + 0))
          (glN δ h0 hmono R ϑ (glNodeY A) 0 k Y)) +
      (1 / 2 : ℝ) • glComP δ h0 hmono isCutoff_stdCutoff R ϑ jx (glNodeY A) 0 k p.2.1 := by
    rw [saQN_glHat_fN N hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 p.2 k,
      filledOp_glue N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 p.2 k]
    congr 2
  have hrow := coeFn_shH_s row (neckRowN_rep G hsm (isContSection_of_const (fun _ => rfl)
    hs.continuous) hr (N.D.acs.J 0) jx k) (-A.s0 jx)
  filter_upwards [Lp.coeFn_add (V (mulHL _ (Neck.m1 isCutoff_stdCutoff R (2 + 0))
      (shH (-A.s0 jx) 0 row) + mulHL _ (Neck.m2 isCutoff_stdCutoff R (2 + 0))
          (glN δ h0 hmono R ϑ (glNodeY A) 0 k Y)))
      (V ((1 / 2 : ℝ) • glComP δ h0 hmono isCutoff_stdCutoff R ϑ jx (glNodeY A) 0 k p.2.1)),
    val_mulHL_add (Neck.m1 isCutoff_stdCutoff R (2 + 0)) (Neck.m2 isCutoff_stdCutoff R (2 + 0))
      (shH (-A.s0 jx) 0 row) (glN δ h0 hmono R ϑ (glNodeY A) 0 k Y),
    Lp.coeFn_smul (1 / 2 : ℝ)
      (V (glComP δ h0 hmono isCutoff_stdCutoff R ϑ jx (glNodeY A) 0 k p.2.1)),
    val_mulHL _ (Neck.mult_kq (F := fun _ => (1 : ℝ)) isCutoff_stdCutoff contDiff_const (2 + 0))
      ((incl32L δ h0 hmono 0) (glWP δ h0 hmono jx 0 k p.2.1 -
        glWN δ h0 hmono R ϑ (glNodeY A) 0 k p.2.1)), hrow] with y f1 f2 f3 f4 f5 hy
  have eS : V ((1 / 2 : ℝ) • glComP δ h0 hmono isCutoff_stdCutoff R ϑ jx (glNodeY A) 0 k p.2.1) =
      (1 / 2 : ℝ) • V (glComP δ h0 hmono isCutoff_stdCutoff R ϑ jx (glNodeY A) 0 k p.2.1) :=
    map_smul _ _ _
  rw [e1, map_add, f1, Pi.add_apply, f2, eS, f3, Pi.smul_apply]
  have hb : βa stdCutoff R y.1 = 1 := βa_one isCutoff_stdCutoff (by linarith [hy.2])
  have hk : kq stdCutoff R (fun _ => (1 : ℝ)) y.1 = 0 :=
    kq_eq_zero isCutoff_stdCutoff fun h => by linarith [h.1, hy.2]
  have hC : V (glComP δ h0 hmono isCutoff_stdCutoff R ϑ jx (glNodeY A) 0 k p.2.1) y = 0 := by
    refine f4.trans ?_
    rw [hk, zero_mul]
  rw [hC, smul_zero, add_zero, hb, sub_self, zero_mul, add_zero, one_mul]
  refine f5.trans ?_
  have hpe : (y.1 - -A.s0 jx, y.2) = (y.1 + 1, y.2) := by rw [h1, sub_neg_eq_add]
  have hp1 : A.s0 jx ≤ (y.1 + 1, y.2).1 := by rw [h1]; simp only; linarith [hy.1]
  have hpT := (A.neck_chart jx (y.1 + 1, y.2) hp1).1
  have hform := formInPolar_projF (q := (0 : E)) (A.isHol jx) hpT (hsm jx _ hpT)
    ((hs.mdifferentiable (by simp)) _) (N.D.acs.J 0)
  rw [hpe, formNeckRep, hform, h1, saQN_J0 N J q hND, hhol]
  have hev : saQW_gv stdCutoff R ϑ η =ᶠ[𝓝 y] fun z => η (PX (z + (1, 0))) := by
    have hyU : y ∈ {z : ℝ × ℝ | z.1 < R / 2 - 1} := by
      change y.1 < R / 2 - 1; linarith [hy.2]
    filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds hyU] with z hz
    have hz' : z.1 ≤ R / 2 - 1 := le_of_lt hz
    simp only [saQW_gv, βa_one isCutoff_stdCutoff hz', sub_self, zero_smul, add_zero, one_smul]
    rw [show z + ((1 : ℝ), (0 : ℝ)) = (z.1 + 1, z.2) from Prod.ext rfl (add_zero _)]
  have hgv : fderiv ℝ (saQW_gv stdCutoff R ϑ η) y =
      fderiv ℝ (fun z => η (PX z)) (y.1 + 1, y.2) := by
    rw [hev.fderiv_eq, fderiv_comp_add_right (𝕜 := ℝ) (f := fun w : ℝ × ℝ => η (PX w))
      (x := y) ((1 : ℝ), (0 : ℝ))]
    congr 1
    exact Prod.ext rfl (add_zero _)
  rw [hgv, add_sub_cancel_right]

/-- **The first equation (4.18) on the end strip `(R - 1, R) × S¹`**: in the setting of
`saQX_section_end_x`, almost everywhere on `(R - 1, R) × S¹`, in every coordinate,
`⊕̂_a f̃(a, η) = β⁺(R - s) · ½ (∂_s + J(q) ∂_t) ⊕_a η`. -/
theorem saQX_section_end_y (h1 : ∀ j, A.s0 j = 1) (hND : N.D = saQExt J q) (x : OQ) {a : ℂ}
    (hxa : ((x.1 : OO) : (linFamDom SE) 0).1 = a) (ha : a ≠ 0) {v : (blocks A δ h0 hmono) 0}
    (hxv : ((x.1 : OO) : (linFamDom SE) 0).2.1 = v) {η : Section E twoSpheres}
    (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η) (hr : IsRep η v) (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo (glLength a - 1) (glLength a) →
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
          (glHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0
            k (FN ((x.1 : OO) : (linFamDom SE) 0)).1) y =
        Real.smoothTransition (glLength a - y.1) *
          crd k ((1 / 2 : ℝ) • (fderiv ℝ (saQW_gv stdCutoff (glLength a) (glTwist a) η) y (1, 0) +
            qJMat J q q (fderiv ℝ (saQW_gv stdCutoff (glLength a) (glTwist a) η) y (0, 1)))) := by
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
  set Y := (crScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG 0 p.2).1
  set V := valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
  set row := neckRowN G δ h0 hmono (N.D.acs.J 0) (jy, k) p.2.1
  have e1 : glHat δ h0 hmono isCutoff_stdCutoff R ϑ jx jy 0 k (FN p).1 =
      (mulHL _ (Neck.m1 isCutoff_stdCutoff R (2 + 0)) (glP δ h0 hmono jx 0 k Y) +
        mulHL _ (Neck.m2 isCutoff_stdCutoff R (2 + 0)) (-(reflH (R + A.s0 jy) ϑ row))) +
      (1 / 2 : ℝ) • glComP δ h0 hmono isCutoff_stdCutoff R ϑ jx jy 0 k p.2.1 := by
    rw [saQN_glHat_fN N hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 p.2 k,
      filledOp_glue N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 p.2 k]
    congr 2
  have hrep := neckRowN_rep G hsm (isContSection_of_const (fun _ => rfl) hs.continuous) hr
    (N.D.acs.J 0) jy k
  have hrow := (measurePreserving_rfT (R + A.s0 jy) ϑ).quasiMeasurePreserving.ae_eq_comp hrep
  have eS : V ((1 / 2 : ℝ) • glComP δ h0 hmono isCutoff_stdCutoff R ϑ jx jy 0 k p.2.1) =
      (1 / 2 : ℝ) • V (glComP δ h0 hmono isCutoff_stdCutoff R ϑ jx jy 0 k p.2.1) :=
    map_smul _ _ _
  have eN : V (-(reflH (R + A.s0 jy) ϑ row)) = -V (reflH (R + A.s0 jy) ϑ row) := map_neg _ _
  filter_upwards [Lp.coeFn_add (V (mulHL _ (Neck.m1 isCutoff_stdCutoff R (2 + 0))
      (glP δ h0 hmono jx 0 k Y) + mulHL _ (Neck.m2 isCutoff_stdCutoff R (2 + 0))
        (-(reflH (R + A.s0 jy) ϑ row))))
      (V ((1 / 2 : ℝ) • glComP δ h0 hmono isCutoff_stdCutoff R ϑ jx jy 0 k p.2.1)),
    val_mulHL_add (Neck.m1 isCutoff_stdCutoff R (2 + 0)) (Neck.m2 isCutoff_stdCutoff R (2 + 0))
      (glP δ h0 hmono jx 0 k Y) (-(reflH (R + A.s0 jy) ϑ row)),
    Lp.coeFn_smul (1 / 2 : ℝ) (V (glComP δ h0 hmono isCutoff_stdCutoff R ϑ jx jy 0 k p.2.1)),
    val_mulHL _ (Neck.mult_kq (F := fun _ => (1 : ℝ)) isCutoff_stdCutoff contDiff_const (2 + 0))
      ((incl32L δ h0 hmono 0) (glWP δ h0 hmono jx 0 k p.2.1 -
        glWN δ h0 hmono R ϑ jy 0 k p.2.1)),
    Lp.coeFn_neg (V (reflH (R + A.s0 jy) ϑ row)), val_reflH (R + A.s0 jy) ϑ row, hrow]
    with y f1 f2 f3 f4 f5 f6 f7 hy
  rw [e1, map_add, f1, Pi.add_apply, f2, eS, f3, Pi.smul_apply]
  have hb : βa stdCutoff R y.1 = 0 := βa_zero isCutoff_stdCutoff (by linarith [hy.1])
  have hk : kq stdCutoff R (fun _ => (1 : ℝ)) y.1 = 0 :=
    kq_eq_zero isCutoff_stdCutoff fun h => by linarith [h.2, hy.1]
  have hC : V (glComP δ h0 hmono isCutoff_stdCutoff R ϑ jx jy 0 k p.2.1) y = 0 := by
    refine f4.trans ?_
    rw [hk, zero_mul]
  rw [hC, smul_zero, add_zero, hb, zero_mul, zero_add, sub_zero, one_mul]
  have hneg : V (-(reflH (R + A.s0 jy) ϑ row)) y = -V (reflH (R + A.s0 jy) ϑ row) y := by
    rw [eN]; exact f5
  rw [hneg, f6]
  simp only [Function.comp_apply] at f7
  refine (congrArg Neg.neg f7).trans ?_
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
  have hev : saQW_gv stdCutoff R ϑ η =ᶠ[𝓝 y] fun z => F (-z + c) := by
    have hyU : y ∈ {z : ℝ × ℝ | R / 2 + 1 < z.1} := by
      change R / 2 + 1 < y.1; linarith [hy.1]
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hyU] with z hz
    have hz' : R / 2 + 1 ≤ z.1 := le_of_lt hz
    simp only [saQW_gv, βa_zero isCutoff_stdCutoff hz', zero_smul, sub_zero, one_smul, zero_add,
      F, c]
    congr 2
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  have hgv : fderiv ℝ (saQW_gv stdCutoff R ϑ η) y =
      (fderiv ℝ F (-y + c)).comp (-(ContinuousLinearMap.id ℝ (ℝ × ℝ))) := by
    rw [hev.fderiv_eq]
    have e : (fun z => F (-z + c)) = (fun w => F (w + c)) ∘ (ContinuousLinearEquiv.neg ℝ) := by
      funext z; rfl
    rw [e, ContinuousLinearEquiv.comp_right_fderiv, fderiv_comp_add_right]
    rfl
  have hst1 : (rfT (R + A.s0 jy) ϑ y).1 - A.s0 jy = R - y.1 := by
    simp only [rfT, h1]; ring
  rw [hst1, hgv, hFd]
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply, map_neg, map_add, map_smul, smul_eq_mul]
  ring

/-- **The first equation (4.18) on the open neck `(0, R) × S¹`**: for the standard neck charts
with `s₀ⱼ = 1`, a point `(a, v)` of `O_q` with `a ≠ 0`, and a smooth section `η` with matching
values represented by `v`, smooth on the punctured discs, almost everywhere on `(0, R) × S¹`, in
every coordinate, `⊕̂_a f̃(a, η) = β⁺(s) β⁺(R - s) · ½ (∂_s + J(q) ∂_t) ⊕_a η`. -/
theorem saQX_section_neck_full (h1 : ∀ j, A.s0 j = 1) (hND : N.D = saQExt J q) (x : OQ)
    {a : ℂ} (hxa : ((x.1 : OO) : (linFamDom SE) 0).1 = a) (ha : a ≠ 0)
    {v : (blocks A δ h0 hmono) 0} (hxv : ((x.1 : OO) : (linFamDom SE) 0).2.1 = v)
    {η : Section E twoSpheres} (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η) (hr : IsRep η v)
    (hm : IsMatchingSection twoSpheres η)
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) →
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
          (glHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0
            k (FN ((x.1 : OO) : (linFamDom SE) 0)).1) y =
        Real.smoothTransition y.1 * Real.smoothTransition (glLength a - y.1) *
          crd k ((1 / 2 : ℝ) • (fderiv ℝ (saQW_gv stdCutoff (glLength a) (glTwist a) η) y (1, 0) +
            qJMat J q q (fderiv ℝ (saQW_gv stdCutoff (glLength a) (glTwist a) η) y (0, 1)))) := by
  have hR : 6 ≤ glLength a := by
    have ha2 : ‖a‖ < saA2 hG := by
      rw [← hxa]; exact mem_saBU_of_mem_saO N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG x.1.2
    have := saA1_len hG ha (ha2.trans_le (saA2_le_a1 hG))
    linarith [saSig_nonneg hG]
  filter_upwards [saQX_section_end_x N hsm G δ h0 hmono hA hδ hδ0 hG J q h1 hND x hxa ha hxv hs
      hr k,
    saQX_section_end_y N hsm G δ h0 hmono hA hδ hδ0 hG J q h1 hND x hxa ha hxv hs hr k,
    saQW_section_neck N hsm G δ h0 hmono hA hδ hδ0 hG J q h1 hND x hxa ha hxv hr hm hX hY k,
    ae_fst_ne 1, ae_fst_ne (glLength a - 1)] with y e1 e2 e3 n1 n2 hy
  rcases lt_or_gt_of_ne n1 with l1 | g1
  · rw [e1 ⟨hy.1, l1⟩, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ glLength a - y.1),
      mul_one]
  rcases lt_or_gt_of_ne n2 with l2 | g2
  · rw [e3 ⟨g1, l2⟩, Real.smoothTransition.one_of_one_le g1.le,
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ glLength a - y.1), one_mul, one_mul]
  · rw [e2 ⟨g2, hy.2⟩, Real.smoothTransition.one_of_one_le g1.le, one_mul]

end EndStrip

end GWMemoir
