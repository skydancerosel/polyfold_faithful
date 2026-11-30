import GWMemoir.SaQFredW

/-!
# The anti-glued equation (4.18) on the neck with classical derivatives

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116) and the
anti-gluing `⊖_a` (pp. 46–47), at a constant map `u ≡ q` into a manifold `Q` with a smooth almost
complex structure `J`, for `a ≠ 0` and the standard neck charts with all shifts `s₀ⱼ = 1`.

## The hat anti-glued function in the coordinates of the neck

`saQV_ah` is `⊖̂_a(η ∘ σ_x, η ∘ σ_y)` on `ℝ × ℝ`:
`-(1 - β_a(s)) η(σ(s + 1, t)) + β_a(s) η(σ'(R - s + 1, ϑ - t))`; on `[0, R] × S¹` it is `antiHat`
(**`saQV_antiHat_eq`**).  The memoir's `⊖_a η = ⊖̂_a η - (2β_a - 1) [h]_a` subtracts the constant
`[h]_a`; in the block reading `[h]_a = η(x) + c'` with `c' = glC` (`GWMemoir.GlueEquationsLeibniz`).

## Main results

* **`saQV_dHL_glAntiW`**: the weak derivatives of `⊖_a(h)` are, almost everywhere on
  `(1, R - 1) × S¹`, `∂_s ⊖̂_a η - 2β_a' η(x)` and `∂_t ⊖̂_a η`, with classical derivatives, for `η`
  smooth on the punctured discs of the neck charts.
* **`saQV_section_anti`**: for a point `(a, v)` of `O_q` with `a ≠ 0` and such a section `η`
  represented by `v`, the second equation (4.18) reads
  `⊖̂_a f̃(a, η) = (∂_s + J(q) ∂_t) ⊖̂_a η - 2β_a' (η(x) + c')` almost everywhere on
  `(1, R - 1) × S¹`: that is, `(∂_s + J(q) ∂_t)` of `⊖̂_a η - (2β_a - 1)(η(x) + c')`.
* **`saQV_section_anti_const`**: when `J^q = J(q)` in the chart on a ball containing the values
  of `η`, `(∂_s + J(q) ∂_t) ⊖̂_a η = 2 Γ(w̃, q)⁻¹ Γ_{w̃→q} ∂̄_J(w̃)(∂_s)` for the map
  `w̃ = exp_q(⊖̂_a η)` of the neck into `Q`.

The hypotheses are those of `saQW_section_neck` and `saQW_section_neck_const`, so the witnesses
`saQW_witness_nonconst` and `saQW_witness_const` apply to these results as well.

## What this file leaves open

* The constant `c'` is the block quantity `glC`; its match with the circle average `av_a` of the
  memoir is not formalized here.
* The end strips `[0, 1] × S¹` and `[R - 1, R] × S¹` are not treated.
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

/-! ## 1. The hat anti-glued function in the coordinates of the neck -/

/-- The hat anti-glued function `⊖̂_a(η ∘ σ_x, η ∘ σ_y)` in the coordinates `(s, t)` of the
neck. -/
def saQV_ah (β : ℝ → ℝ) (R ϑ : ℝ) (η : twoSpheres.S → E) : ℝ × ℝ → E := fun x =>
  -(1 - βa β R x.1) • η (PX (x.1 + 1, x.2)) + βa β R x.1 • η (PY (-(x.1 - R) + 1, -(x.2 - ϑ)))

/-- On `[0, R] × S¹`, `saQV_ah` is the hat anti-glued function. -/
lemma saQV_antiHat_eq {β : ℝ → ℝ} {R : ℝ} (ϑ : ℝ) (η : twoSpheres.S → E) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) R) (t : ℝ) :
    antiHat β R ϑ (nodeU_pair nodeU_stdDisks η) (s, (t : S1)) = saQV_ah β R ϑ η (s, t) := by
  change -(1 - βa β R s) • extP (η ∘ nodeU_stdDisks.σx) (s, (t : S1)) +
    βa β R s • extN (η ∘ nodeU_stdDisks.σy) (sh R ϑ (s, (t : S1))) = _
  have e : sh R ϑ (s, (t : S1)) = (s - R, ((t - ϑ : ℝ) : S1)) := by
    simp [sh]
  rw [extP_of_nonneg _ hs.1, e, extN_of_nonpos _ (by linarith [hs.2])]
  simp only [Function.comp_apply]
  rw [saU_σx, saU_σy]
  rfl

lemma saQV_ah_periodic (β : ℝ → ℝ) (R ϑ : ℝ) (η : twoSpheres.S → E) (s t : ℝ) :
    saQV_ah β R ϑ η (s, t + 1) = saQV_ah β R ϑ η (s, t) := by
  have e1 : PX (s + 1, t + 1) = PX (s + 1, t) := by
    rw [polar_nodeChart_inl, polar_nodeChart_inl]
    have := expPolar_add_int (s + 1) t 1
    push_cast at this
    rw [this]
  have e2 : PY (-(s - R) + 1, -(t + 1 - ϑ)) = PY (-(s - R) + 1, -(t - ϑ)) := by
    rw [polar_nodeChart_inr, polar_nodeChart_inr]
    have := expPolar_add_int (-(s - R) + 1) (-(t - ϑ)) (-1)
    have e : -(t - ϑ) + ((-1 : ℤ) : ℝ) = -(t + 1 - ϑ) := by push_cast; ring
    rw [e] at this
    rw [this]
  simp only [saQV_ah, e1, e2]

/-- `⊖̂_a η` is smooth on `(0, R) × ℝ` when `η` is smooth on the punctured discs `{s > 1}` of the
two neck charts. -/
lemma saQV_ah_contDiffOn {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) {η : twoSpheres.S → E}
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) :
    ContDiffOn ℝ ∞ (saQV_ah β R ϑ η) {x | x.1 ∈ Ioo 0 R} := by
  have hb : ContDiff ℝ ∞ fun x : ℝ × ℝ => βa β R x.1 :=
    (hβ.smooth.comp (contDiff_id.sub contDiff_const)).comp contDiff_fst
  have hf : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => η (PX (x.1 + 1, x.2))) {x | x.1 ∈ Ioo 0 R} := by
    refine hX.comp (f := fun x : ℝ × ℝ => (x.1 + 1, x.2))
      ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn ?_
    intro x hx
    change 1 < x.1 + 1
    linarith [hx.1]
  have hg : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => η (PY (-(x.1 - R) + 1, -(x.2 - ϑ))))
      {x | x.1 ∈ Ioo 0 R} := by
    refine hY.comp (f := fun x : ℝ × ℝ => (-(x.1 - R) + 1, -(x.2 - ϑ)))
      (((contDiff_fst.sub contDiff_const).neg.add contDiff_const).prodMk
        (contDiff_snd.sub contDiff_const).neg).contDiffOn ?_
    intro x hx
    change 1 < -(x.1 - R) + 1
    linarith [hx.2]
  exact ((contDiffOn_const.sub hb.contDiffOn).neg.smul hf).add (hb.contDiffOn.smul hg)

/-- `‖⊖̂_a η‖ < ρ` when `‖η‖ < ρ`. -/
lemma saQV_ah_norm_lt {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) {η : twoSpheres.S → E} {ρ : ℝ}
    (hη : ∀ y, ‖η y‖ < ρ) (x : ℝ × ℝ) : ‖saQV_ah β R ϑ η x‖ < ρ := by
  have hm := hβ.mem (x.1 - R / 2)
  have hb0 : 0 ≤ βa β R x.1 := hm.1
  have hb1 : βa β R x.1 ≤ 1 := hm.2
  have h1 := hη (PX (x.1 + 1, x.2))
  have h2 := hη (PY (-(x.1 - R) + 1, -(x.2 - ϑ)))
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg hb0]
  rcases eq_or_lt_of_le hb0 with h | h
  · rw [← h]; linarith
  · nlinarith [mul_lt_mul_of_pos_left h2 h, mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hb1)]

/-! ## 2. The weak derivatives of `⊖_a(h)` -/

section Weak

variable {p : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => p)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The weak derivatives of `⊖_a(h)` are classical**: for the standard neck charts with
`s₀ⱼ = 1` and a section `η` with matching values represented by `v`, smooth on the punctured discs
of the neck charts, the weak derivatives of `glAntiW` are, almost everywhere on
`(1, R - 1) × S¹`, `∂_s ⊖̂_a η - 2β_a' η(x)` and `∂_t ⊖̂_a η` in every coordinate. -/
theorem saQV_dHL_glAntiW {β : ℝ → ℝ} (hβ : IsCutoff β) (hA : IsStdNeck A)
    (h1 : ∀ j, A.s0 j = 1) {v : (blocks A δ h0 hmono) 0} {η : Section E twoSpheres}
    (hr : IsRep η v) (hm : IsMatchingSection twoSpheres η)
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) {R : ℝ} (hR : 2 < R) (ϑ : ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R - 1) →
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0) (dHL δ h0 hmono 0 0
          (glAntiW δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) 0 k v)) x =
        crd k (fderiv ℝ (saQV_ah β R ϑ η) x (1, 0)) - 2 * dβa β R x.1 * crd k (η nodeU_x) ∧
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0) (dHL δ h0 hmono 0 1
          (glAntiW δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) 0 k v)) x =
        crd k (fderiv ℝ (saQV_ah β R ϑ η) x (0, 1)) := by
  set L : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (crd k)
  set c := crd k (η nodeU_x)
  set F : ℝ × ℝ → ℝ := fun x => L (saQV_ah β R ϑ η x) + (1 - 2 * βa β R x.1) * c with hF
  have hah := saQV_ah_contDiffOn hβ R ϑ hX hY
  have hb : ContDiff ℝ ∞ fun x : ℝ × ℝ => βa β R x.1 :=
    (hβ.smooth.comp (contDiff_id.sub contDiff_const)).comp contDiff_fst
  have hsub : {x : ℝ × ℝ | x.1 ∈ Ioo 1 (R - 1)} ⊆ {x | x.1 ∈ Ioo 0 R} := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hFc : ContDiffOn ℝ ∞ F {x | x.1 ∈ Ioo 1 (R - 1)} :=
    (L.contDiff.comp_contDiffOn (hah.mono hsub)).add
      ((contDiff_const.sub (contDiff_const.mul hb)).mul contDiff_const).contDiffOn
  have hper : ∀ s t, F (s, t + 1) = F (s, t) := fun s t => by
    simp only [hF, saQV_ah_periodic]
  have hae : ∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R - 1) →
      valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
        (glAntiW δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) 0 k v) x = F x := by
    filter_upwards [saQM_glAntiW hβ hA h1 hr hm R ϑ k] with x hx hxI
    rw [hx hxI.1.le hxI.2.le, saQV_antiHat_eq ϑ η ⟨by linarith [hxI.1], by linarith [hxI.2]⟩]
    rfl
  have hloc := saQW_weak_local (hasWeakDeriv_dHL_s δ h0 hmono 0 _)
    (hasWeakDeriv_dHL_t δ h0 hmono 0 _) (Lp.memLp _) (Lp.memLp _) (Lp.memLp _)
    (by linarith : (1 : ℝ) < R - 1) hFc hper hae
  filter_upwards [hloc] with x hx hxI
  obtain ⟨e1, e2⟩ := hx hxI
  have hd : DifferentiableAt ℝ (saQV_ah β R ϑ η) x :=
    (hah.contDiffAt (((isOpen_Ioo).preimage continuous_fst).mem_nhds (hsub hxI))).differentiableAt
      (by simp)
  have hbd : HasDerivAt (βa β R) (dβa β R x.1) x.1 :=
    ((contDiff_βa hβ).differentiable (by simp) x.1).hasDerivAt
  have h2 : HasFDerivAt (fun y : ℝ × ℝ => βa β R y.1)
      (dβa β R x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    hbd.comp_hasFDerivAt x (hasFDerivAt_fst)
  have hDF : HasFDerivAt F (L.comp (fderiv ℝ (saQV_ah β R ϑ η) x) +
      c • -((2 : ℝ) • (dβa β R x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ))) x :=
    (L.hasFDerivAt.comp x hd.hasFDerivAt).add (((h2.const_mul 2).const_sub 1).mul_const c)
  refine ⟨e1.trans ?_, e2.trans ?_⟩
  · simp only [Ds, hDF.fderiv]
    simp [L]
    ring
  · simp only [Dt, hDF.fderiv]
    simp [L]

end Weak

/-! ## 3. The second equation (4.18) over `O_q` on the neck -/

section Section

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (N : NcNodeData E A)
  (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  (J : AlmostComplexStructure E Q) (q : Q)

local notation "SE" => secScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OO" => saO N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OQ" => saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG (saQRadJ J q)
local notation "FN" => N.fN hsm G δ h0 hmono hA hδ hδ0 hG

/-- **The second equation (4.18) on the neck with classical derivatives**: for the standard neck
charts with `s₀ⱼ = 1`, a point `(a, v)` of `O_q` with `a ≠ 0`, and a section `η` with matching
values represented by `v`, smooth on the punctured discs of the neck charts, almost everywhere on
`(1, R - 1) × S¹`, in every coordinate,
`⊖̂_a f̃(a, η) = (∂_s + J(q) ∂_t) ⊖̂_a η - 2β_a' (η(x) + c')`, `c' = glC`, with `J(q)` read in the
chart at `q`. -/
theorem saQV_section_anti (h1 : ∀ j, A.s0 j = 1) (hND : N.D = saQExt J q) (x : OQ) {a : ℂ}
    (hxa : ((x.1 : OO) : (linFamDom SE) 0).1 = a) (ha : a ≠ 0) {v : (blocks A δ h0 hmono) 0}
    (hxv : ((x.1 : OO) : (linFamDom SE) 0).2.1 = v) {η : Section E twoSpheres} (hr : IsRep η v)
    (hm : IsMatchingSection twoSpheres η)
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo 1 (glLength a - 1) →
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
          (glAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A)
            0 k (FN ((x.1 : OO) : (linFamDom SE) 0)).1) y =
        crd k (fderiv ℝ (saQV_ah stdCutoff (glLength a) (glTwist a) η) y (1, 0) +
            qJMat J q q (fderiv ℝ (saQV_ah stdCutoff (glLength a) (glTwist a) η) y (0, 1))) -
          2 * dβa stdCutoff (glLength a) y.1 * (crd k (η nodeU_x) +
            glC δ h0 hmono (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k v) := by
  have ha0 := (mem_saBU_of_mem_saO N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG x.1.2).trans_le
    (saA2_le_a0 hG)
  subst hxa hxv
  have hR : 2 < glLength ((x.1 : OO) : (linFamDom SE) 0).1 := by
    have := four_lt_glLength ha (ha0.trans_le (glA0_le_half hG)); linarith
  set R := glLength ((x.1 : OO) : (linFamDom SE) 0).1
  set ϑ := glTwist ((x.1 : OO) : (linFamDom SE) 0).1
  set w := glAntiW δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0
  set v := ((x.1 : OO) : (linFamDom SE) 0).2.1
  set Xa := glAnti δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 k
    (FN ((x.1 : OO) : (linFamDom SE) 0)).1
  set V := valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
  set c' := glC δ h0 hmono R ϑ (glNodeX A) (glNodeY A) 0 k v
  set T := toH (2 + 0) (δ_nonneg δ h0 hmono 0)
    (isTest_kq (R := R) (F := fun _ => (1 : ℝ)) isCutoff_stdCutoff contDiff_const)
  set D0 := V (dHL δ h0 hmono 0 0 (w k v))
  set D1 : Fin (Module.finrank ℝ E) → Lp ℝ 2 cyl := fun l => V (dHL δ h0 hmono 0 1 (w l v))
  have hV := saQN_antiGlue N hsm G δ h0 hmono hA hδ hδ0 hG J q hND ha ha0
    ((x.1 : OO) : (linFamDom SE) 0).2 k
  have eLp : V (Xa - glDbarAnti δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0
      (qJMat J q q) k v) =
      V Xa - (D0 + ∑ l, Jm (qJMat J q q) k l • D1 l) + (2 : ℝ) • (c' • V T) := by
    simp only [glDbarAnti, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      glDbar_apply, map_sub, map_add, map_smul, map_sum, D0, D1, c', T, w]
    abel
  have hW := fun l => saQV_dHL_glAntiW isCutoff_stdCutoff hA h1 hr hm hX hY hR ϑ l
  filter_upwards [hV, Lp.coeFn_add (V Xa - (D0 + ∑ l, Jm (qJMat J q q) k l • D1 l))
      ((2 : ℝ) • (c' • V T)),
    Lp.coeFn_sub (V Xa) (D0 + ∑ l, Jm (qJMat J q q) k l • D1 l),
    Lp.coeFn_add D0 (∑ l, Jm (qJMat J q q) k l • D1 l),
    saQW_coeFn_sum Finset.univ fun l => Jm (qJMat J q q) k l • D1 l,
    ae_all_iff.2 fun l => Lp.coeFn_smul (Jm (qJMat J q q) k l) (D1 l),
    Lp.coeFn_smul (2 : ℝ) (c' • V T), Lp.coeFn_smul c' (V T),
    Neck.val_toH (m := 2 + 0) (hδ := δ_nonneg δ h0 hmono 0)
      (isTest_kq (R := R) (F := fun _ => (1 : ℝ)) isCutoff_stdCutoff contDiff_const),
    ae_all_iff.2 hW] with y e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 hy
  have h0y := e0 hy
  rw [eLp, e1, Pi.add_apply, e2, Pi.sub_apply, e3, Pi.add_apply, e4, e6, Pi.smul_apply, e7,
    Pi.smul_apply, e8] at h0y
  simp only [e5, Pi.smul_apply, smul_eq_mul, D1] at h0y
  rw [map_add, saQW_crd_apply]
  have hs : ∀ l, Jm (qJMat J q q) k l * V (dHL δ h0 hmono 0 1 (w l v)) y =
      Jm (qJMat J q q) k l * crd l (fderiv ℝ (saQV_ah stdCutoff R ϑ η) y (0, 1)) :=
    fun l => by rw [((e9 l) hy).2]
  rw [Finset.sum_congr rfl fun l _ => hs l, ((e9 k) hy).1] at h0y
  simp only [kq, one_mul] at h0y
  linarith

/-- **The second equation (4.18) on the neck through `∂̄_J`, for `J` constant near `q`**: in the
setting of `saQV_section_anti`, if moreover `η` is continuous, `J^q = J(q)` in the chart on a ball
of radius `r` and `‖η‖ < r`, then almost everywhere on `(1, R - 1) × S¹`, in every coordinate,
`⊖̂_a f̃(a, η) = 2 Γ(w̃, q)⁻¹ Γ_{w̃→q} ∂̄_J(w̃)(∂_s) - 2β_a' (η(x) + c')` for the map
`w̃ = exp_q(⊖̂_a η)` of the neck into `Q`. -/
theorem saQV_section_anti_const (h1 : ∀ j, A.s0 j = 1) (hND : N.D = saQExt J q) (x : OQ)
    {a : ℂ} (hxa : ((x.1 : OO) : (linFamDom SE) 0).1 = a) (ha : a ≠ 0)
    {v : (blocks A δ h0 hmono) 0} (hxv : ((x.1 : OO) : (linFamDom SE) 0).2.1 = v)
    {η : Section E twoSpheres} (hc : IsContSection (fun _ => (0 : E)) η) (hr : IsRep η v)
    (hm : IsMatchingSection twoSpheres η)
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) {r : ℝ}
    (hJc : ∀ w : E, ‖w‖ < r → saQJq J q w = qJMat J q q) (hηr : ∀ y, ‖η y‖ < r)
    (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo 1 (glLength a - 1) →
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
          (glAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A)
            0 k (FN ((x.1 : OO) : (linFamDom SE) 0)).1) y =
        crd k ((2 : ℝ) • Ring.inverse (complexPart (qJMat J q q)
            (qJMat J q (nodeQ_exp q (saQV_ah stdCutoff (glLength a) (glTwist a) η y)))
            (ContinuousLinearMap.id ℝ E))
          (tangentCoordChange 𝓘(ℝ, E)
            (nodeQ_exp q (saQV_ah stdCutoff (glLength a) (glTwist a) η y)) q
            (nodeQ_exp q (saQV_ah stdCutoff (glLength a) (glTwist a) η y))
            (saQW_dbarS J (fun z => nodeQ_exp q (saQV_ah stdCutoff (glLength a) (glTwist a) η z))
              y))) -
          2 * dβa stdCutoff (glLength a) y.1 * (crd k (η nodeU_x) +
            glC δ h0 hmono (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k v) := by
  have hsmall : ∀ y, ‖η y‖ < saQExtRad J q := by
    subst hxv
    exact fun y => saQ_norm_lt hc hr x.2 y
  have hah := saQV_ah_contDiffOn isCutoff_stdCutoff (glLength a) (glTwist a) hX hY
  filter_upwards [saQV_section_anti N hsm G δ h0 hmono hA hδ hδ0 hG J q h1 hND x hxa ha hxv hr hm
    hX hY k] with y hy hyI
  rw [hy hyI]
  have hyO : y ∈ {x : ℝ × ℝ | x.1 ∈ Ioo 0 (glLength a)} :=
    ⟨by linarith [hyI.1], by linarith [hyI.2]⟩
  have hd : DifferentiableAt ℝ (saQV_ah stdCutoff (glLength a) (glTwist a) η) y :=
    (hah.contDiffAt (((isOpen_Ioo).preimage continuous_fst).mem_nhds hyO)).differentiableAt
      (by simp)
  rw [saQW_dbar_eq J hd
    ((saQV_ah_norm_lt isCutoff_stdCutoff _ _ hsmall y).trans (saQExtRad_lt J q))
    (hJc _ (saQV_ah_norm_lt isCutoff_stdCutoff _ _ hηr y)), smul_smul]
  norm_num

end Section

end GWMemoir
