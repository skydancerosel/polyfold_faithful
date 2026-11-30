import GWMemoir.SaQFredJVHalf
import GWMemoir.GlueCutY

/-!
# Prop 4.12 (1) at `u₀ = 0` for `P` on the `y` half of the neck, uniformly in `a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (1) (p. 107) and
its proof (5.61)–(5.63) (pp. 165–166): the mirror of `GWMemoir.SaQFredJVHalf`.

## Reading

On the `y` half `(R/2 - 1, R - 1) × S¹` we read functions in the `y` coordinates
`(s', t') = (R - s, ϑ - t)`, in which the `y`-centred weight `e^{δ|R - s|}` is the weight
`e^{δ|s'|}` of `H^{k,δ}(ℝ × S¹)`.

* In these coordinates `⊕_a η` is `G̃(s', t') = ⊕_a η(R - s', ϑ - t')` (`saQJV_gvY`), and
  `P(G̃) = -P(⊕_a η)(R - ·, ϑ - ·)`, since both derivatives change sign (`saQJV_corr_gvY`).
* On `(1, R/2 + 1) × S¹` in the `y` coordinates, `G̃ = η(x) + g`, with `g` the `y` cut-off
  gluing (`glCutY`), bounded by `C_g ‖v‖` uniformly in `a` (`norm_glCutY_le`); its derivatives
  are those of `G̃` (`saQJV_glCutY_read`).  The derivatives are read from the local smoothness of
  `G̃` (`saQW_weak_local`), so no separate formula for `∂ ∘ reflH` is needed.
* With `saQJV_corr_level`, `P(⊕_a η)` on the `y` half, in the `y` coordinates, is the restriction
  of some `w ∈ H^{2,δ₀}` with `‖w‖ ≤ C ‖v‖ Σ_l (‖∂_t g_l‖ + ‖∂_s g_l‖)` and `C` independent of
  `a` (`saQJV_corr_half_y`).  Both halves together: `saQJV_corr_halves`.

## What this file leaves open

The neck on levels `m > 0`; parts (2) and (3) of Prop 4.12.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

local notation "PX" => twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
local notation "PY" => twoSpheres.polar (nodeChart (Sum.inr (pt 2)))

section HalfY

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- The glued function is `1`-periodic in `t` for integer shifts. -/
lemma saQJV_gv_int {β : ℝ → ℝ} (R ϑ : ℝ) (η : twoSpheres.S → E) (s t : ℝ) (k : ℤ) :
    saQW_gv β R ϑ η (s, t + k) = saQW_gv β R ϑ η (s, t) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h := saQW_gv_periodic β R ϑ η s (t + ((k : ℤ) : ℝ))
    rw [← ih, ← h]
    congr 2; push_cast; ring
  | pred k ih =>
    have h := saQW_gv_periodic β R ϑ η s (t + ((-(k : ℤ) - 1 : ℤ) : ℝ))
    rw [← ih, ← h]
    congr 2; push_cast; ring

/-- `⊕_a η` in the `y` coordinates: `G̃(s', t') = ⊕_a η(R - s', ϑ - t')`. -/
def saQJV_gvY (β : ℝ → ℝ) (R ϑ : ℝ) (η : twoSpheres.S → E) : ℝ × ℝ → E :=
  fun x => saQW_gv β R ϑ η ((R, ϑ) - x)

lemma saQJV_gvY_periodic (β : ℝ → ℝ) (R ϑ : ℝ) (η : twoSpheres.S → E) (s t : ℝ) :
    saQJV_gvY β R ϑ η (s, t + 1) = saQJV_gvY β R ϑ η (s, t) := by
  have e : ((R, ϑ) - (s, t + 1) : ℝ × ℝ) = (R - s, (ϑ - t) + ((-1 : ℤ) : ℝ)) := by
    simp only [Prod.mk_sub_mk]; push_cast; ring_nf
  simp only [saQJV_gvY]
  rw [e, saQJV_gv_int]
  rfl

lemma saQJV_gvY_contDiffOn {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) {η : twoSpheres.S → E}
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) :
    ContDiffOn ℝ ∞ (saQJV_gvY β R ϑ η) {x | x.1 ∈ Ioo 0 R} := by
  refine (saQW_gv_contDiffOn hβ R ϑ hX hY).comp (contDiff_const.sub contDiff_id).contDiffOn
    fun x hx => ?_
  simp only [Set.mem_ofPred_eq, Prod.fst_sub, mem_Ioo] at hx ⊢
  constructor <;> linarith [hx.1, hx.2]

/-- **The correction in the `y` coordinates**: `P(G̃)(x) = -P(⊕_a η)((R, ϑ) - x)` where
`⊕_a η` is differentiable. -/
theorem saQJV_corr_gvY (J : AlmostComplexStructure E Q) (q : Q) {β : ℝ → ℝ} (R ϑ : ℝ)
    (η : twoSpheres.S → E) {x : ℝ × ℝ}
    (hd : DifferentiableAt ℝ (saQW_gv β R ϑ η) ((R, ϑ) - x)) :
    saQJV_corr (qJMat J q q) (saQJq J q) (saQJV_gvY β R ϑ η) x =
      -saQJV_corr (qJMat J q q) (saQJq J q) (saQW_gv β R ϑ η) ((R, ϑ) - x) := by
  have hT : HasFDerivAt (fun y : ℝ × ℝ => (R, ϑ) - y) (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) x :=
    (hasFDerivAt_id x).const_sub _
  have hf : fderiv ℝ (saQJV_gvY β R ϑ η) x =
      (fderiv ℝ (saQW_gv β R ϑ η) ((R, ϑ) - x)).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
    (hd.hasFDerivAt.comp x hT).fderiv
  simp only [saQJV_corr, hf, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg, ← neg_add, smul_neg]
  rfl

/-- **The `y` cut-off blocks in the `y` coordinates**: a.e. on `(1, R/2 + 1) × S¹`, the `y`
cut-off gluing has coordinates `G̃ - η(x)`. -/
theorem saQJV_glCutY_read0 {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} {η : Section E twoSpheres}
    {v : (blocks A δ h0 hmono) 0} (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1) (hrep : IsRep η v)
    (hm : IsMatchingSection twoSpheres η) {R : ℝ} (hR : 4 ≤ R) (ϑ : ℝ)
    (l : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R / 2 + 1) →
      valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v) x =
        crd l (saQJV_gvY stdCutoff R ϑ η x) - crd l (η nodeU_x) := by
  set u := glGlueW δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v
  have hq := (measurePreserving_rfT R ϑ).quasiMeasurePreserving
  have h3 := m2 isCutoff_stdCutoff (R - 4) (3 + 0)
  have eG : glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v =
      reflH R ϑ (mulHL _ h3 u) := rfl
  rw [eG]
  filter_upwards [val_reflH R ϑ (mulHL _ h3 u), hq.ae (val_mulHL _ h3 u),
    hq.ae (saQM_glGlueW isCutoff_stdCutoff hA h1 (δ := δ) (h0 := h0) (hmono := hmono) hrep hm
      R ϑ l)] with x e1 e2 e3 hx
  obtain ⟨m, hm'⟩ := rot_int x.2 ϑ
  have hy1 : (rfT R ϑ x).1 = R - x.1 := rfl
  have hy2 : (rfT R ϑ x).2 = ϑ - x.2 + m := hm'
  have hyI : (rfT R ϑ x).1 ∈ Icc (0 : ℝ) R := by
    rw [hy1]; constructor <;> linarith [hx.1, hx.2]
  have hb : 1 - βa stdCutoff (R - 4) (rfT R ϑ x).1 = 1 := by
    rw [βa_zero isCutoff_stdCutoff (R := R - 4) (by rw [hy1]; linarith [hx.2]), sub_zero]
  have e := e3 (⟨(rfT R ϑ x).1, hyI⟩, ((rfT R ϑ x).2 : S1)) rfl rfl
    (by rw [hy1]; linarith [hx.2]) (by rw [hy1]; linarith [hx.1])
  rw [saQW_glue_eq ϑ η hyI (rfT R ϑ x).2] at e
  rw [e1, e2, hb, one_mul, e, hy1, hy2, saQJV_gv_int]
  rfl

/-- **The `y` cut-off blocks and their derivatives in the `y` coordinates**: a.e. on
`(1, R/2 + 1) × S¹`, the `y` cut-off gluing has coordinates `G̃ - η(x)`, and its weak
derivatives are the coordinates of the derivatives of `G̃`. -/
theorem saQJV_glCutY_read {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} {η : Section E twoSpheres}
    {v : (blocks A δ h0 hmono) 0} (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1) (hrep : IsRep η v)
    (hm : IsMatchingSection twoSpheres η) (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) {R : ℝ} (hR : 4 ≤ R) (ϑ : ℝ)
    (l : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R / 2 + 1) →
      valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v) x =
        crd l (saQJV_gvY stdCutoff R ϑ η x) - crd l (η nodeU_x) ∧
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0) (dHL δ h0 hmono 0 1
          (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v)) x =
        crd l (fderiv ℝ (saQJV_gvY stdCutoff R ϑ η) x (0, 1)) ∧
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0) (dHL δ h0 hmono 0 0
          (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v)) x =
        crd l (fderiv ℝ (saQJV_gvY stdCutoff R ϑ η) x (1, 0)) := by
  set L : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (crd l)
  set F : ℝ × ℝ → ℝ := fun x => L (saQJV_gvY stdCutoff R ϑ η x) - crd l (η nodeU_x) with hF
  have hgv := saQJV_gvY_contDiffOn isCutoff_stdCutoff R ϑ hX hY
  have hsub : {x : ℝ × ℝ | x.1 ∈ Ioo 1 (R / 2 + 1)} ⊆ {x | x.1 ∈ Ioo 0 R} := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hFc : ContDiffOn ℝ ∞ F {x | x.1 ∈ Ioo 1 (R / 2 + 1)} :=
    (L.contDiff.comp_contDiffOn (hgv.mono hsub)).sub contDiffOn_const
  have hper : ∀ s t, F (s, t + 1) = F (s, t) := fun s t => by
    simp only [hF, saQJV_gvY_periodic]
  have h0r := saQJV_glCutY_read0 hA h1 hrep hm hR ϑ l
  have hae : ∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R / 2 + 1) →
      valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
        (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v) x = F x := by
    filter_upwards [h0r] with x hx hxI
    exact (hx hxI).trans rfl
  have hloc := saQW_weak_local (hasWeakDeriv_dHL_s δ h0 hmono 0 _)
    (hasWeakDeriv_dHL_t δ h0 hmono 0 _) (Lp.memLp _) (Lp.memLp _) (Lp.memLp _)
    (by linarith : (1 : ℝ) < R / 2 + 1) hFc hper hae
  filter_upwards [hloc, h0r] with x hx h0x hxI
  obtain ⟨e1, e2⟩ := hx hxI
  have hd : DifferentiableAt ℝ (saQJV_gvY stdCutoff R ϑ η) x :=
    (hgv.contDiffAt (((isOpen_Ioo).preimage continuous_fst).mem_nhds (hsub hxI))).differentiableAt
      (by simp)
  have hDF : fderiv ℝ F x = L.comp (fderiv ℝ (saQJV_gvY stdCutoff R ϑ η) x) :=
    ((L.hasFDerivAt.comp x hd.hasFDerivAt).sub_const _).fderiv
  refine ⟨h0x hxI, e2.trans ?_, e1.trans ?_⟩
  · simp only [Dt, hDF]; rfl
  · simp only [Ds, hDF]; rfl

/-- **Prop 4.12 (1) at `u₀ = 0` for `P` on the `y` half, uniformly in `a`**: for weights `δ`
there are `r > 0` and `C ≥ 0` such that, in the setting of `saQJV_corr_half_x`, `P(⊕_a η)` on
the `y` half `(R/2 - 1, R - 1) × S¹`, read in the `y` coordinates `(R - s, ϑ - t)`, has each
coordinate the restriction to `(1, R/2 + 1) × S¹` of some `w ∈ H^{2,δ₀}` (the `y`-centred weight)
with `‖w‖ ≤ C ‖v‖ Σ_l (‖∂_t g_l‖ + ‖∂_s g_l‖)`, `g` the `y` cut-off gluing. -/
theorem saQJV_corr_half_y (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) :
    ∃ r > 0, ∃ C ≥ 0, ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
      {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) 0}, IsStdNeck A →
      (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η → IsRep η v →
      IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
      ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < r →
      ∀ {R : ℝ} (ϑ : ℝ), 4 ≤ R → ∀ k, ∃ w : H (2 + 0) (δ_nonneg δ h0 hmono 0),
        (∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R / 2 + 1) → H.val w x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQW_gv stdCutoff R ϑ η) ((R, ϑ) - x))) ∧
        ‖w‖ ≤ C * ‖v‖ *
          ∑ l, (‖dHL δ h0 hmono 0 1
              (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v)‖ +
            ‖dHL δ h0 hmono 0 0
              (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v)‖) := by
  classical
  set d := Module.finrank ℝ E
  set cvL : E →L[ℝ] (Fin d → ℝ) := (saQJV_cv E : E →L[ℝ] (Fin d → ℝ))
  set K := saQK E
  have hK : 0 ≤ K := saQK_nonneg
  set ρE := saQExtRad J q
  have hρE := saQExtRad_pos J q
  set r0 := ρE / (K + 1)
  have hr0 : 0 < r0 := by positivity
  obtain ⟨Cg, hCg0, hCg⟩ := norm_glCutY_le (E := E) (Q := E) (q := (0 : E)) δ h0 hmono
    isCutoff_stdCutoff 0
  obtain ⟨Cl, hCl0, hCl⟩ := saQJV_corr_level J q 0 (δ_nonneg δ h0 hmono 0) (‖cvL‖ * ρE) (Cg * r0)
  refine ⟨r0, hr0, Cl * (‖cvL‖ * K + Cg), mul_nonneg hCl0 (by positivity), ?_⟩
  intro A η v hA h1 hc hrep hm hX hY hv R ϑ hR k
  have hv' : ‖v‖ * (K + 1) < ρE := (lt_div_iff₀ (by linarith)).1 hv
  have hKv : K * ‖v‖ < ρE := by nlinarith [norm_nonneg v]
  have hη : ∀ y, ‖η y‖ ≤ K * ‖v‖ := fun y => saQ_sup_bound hc hrep y
  set c : Fin d → ℝ := saQJV_cv E (η nodeU_x)
  have hcn : ‖c‖ ≤ ‖cvL‖ * (K * ‖v‖) :=
    (cvL.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hη _) (norm_nonneg _))
  have hcρ : ‖c‖ ≤ ‖cvL‖ * ρE := hcn.trans (mul_le_mul_of_nonneg_left hKv.le (norm_nonneg _))
  set r := fun l => glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v
  have hr : ‖r‖ ≤ Cg * ‖v‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l =>
    hCg (glNodeX A) (glNodeY A) l R (by linarith) ϑ v
  have hrR : ‖r‖ ≤ Cg * r0 := hr.trans (mul_le_mul_of_nonneg_left hv.le hCg0)
  obtain ⟨w, hw, hwn⟩ := hCl c hcρ r hrR (fun l => dHL δ h0 hmono 0 1 (r l))
    (fun l => dHL δ h0 hmono 0 0 (r l)) (saQJV_gvY stdCutoff R ϑ η)
    {x | x.1 ∈ Ioo 1 (R / 2 + 1)}
    (by
      filter_upwards [ae_all_iff.2 fun l =>
        saQJV_glCutY_read hA h1 hrep hm hX hY hR ϑ l] with x e hx
      refine ⟨?_, (saQJV_gv_norm_le isCutoff_stdCutoff R ϑ hη _).trans_lt hKv,
        fun l => ⟨(e l hx).2.1, (e l hx).2.2⟩⟩
      funext l
      simp only [Pi.add_apply, c, saQJV_cv_apply]
      change crd l (η nodeU_x) + valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (r l) x = _
      rw [(e l hx).1]; ring) k
  have hgv := saQW_gv_contDiffOn isCutoff_stdCutoff R ϑ hX hY
  refine ⟨-w, ?_, ?_⟩
  · filter_upwards [hw, Lp.coeFn_neg (valCLM (2 + 0) (δ_nonneg δ h0 hmono 0) w)] with x e1 e2 hx
    have hT : ((R, ϑ) - x : ℝ × ℝ) ∈ {y : ℝ × ℝ | y.1 ∈ Ioo 0 R} := by
      simp only [Set.mem_ofPred_eq, Prod.fst_sub, mem_Ioo]
      constructor <;> linarith [hx.1, hx.2]
    have hd : DifferentiableAt ℝ (saQW_gv stdCutoff R ϑ η) ((R, ϑ) - x) :=
      (hgv.contDiffAt (((isOpen_Ioo).preimage continuous_fst).mem_nhds hT)).differentiableAt
        (by simp)
    change valCLM (2 + 0) (δ_nonneg δ h0 hmono 0) (-w) x = _
    rw [map_neg, e2, Pi.neg_apply]
    change -H.val w x = _
    rw [e1 hx, saQJV_corr_gvY J q R ϑ η hd, map_neg, neg_neg]
  · rw [norm_neg]
    refine hwn.trans ?_
    have hS : 0 ≤ ∑ l, (‖dHL δ h0 hmono 0 1 (r l)‖ + ‖dHL δ h0 hmono 0 0 (r l)‖) := by
      positivity
    have hsum : ‖c‖ + ‖r‖ ≤ (‖cvL‖ * K + Cg) * ‖v‖ := by nlinarith
    calc Cl * (‖c‖ + ‖r‖) * _ ≤ Cl * ((‖cvL‖ * K + Cg) * ‖v‖) * _ := by gcongr
      _ = _ := by ring

/-- **Prop 4.12 (1) at `u₀ = 0` for `P`, in the two half-cylinder norms, uniformly in `a`**
(Memoir pp. 165–166): for weights `δ` there are `r > 0` and `C ≥ 0` such that for every section
atlas with the standard neck charts, every continuous section `η` with matching values, smooth
near the nodes and represented by blocks `v` with `‖v‖ < r`, and every gluing parameter with
`R ≥ 4`, each coordinate of `P(⊕_a η)` on the `x` half `(1, R/2 + 1) × S¹` and, in the `y`
coordinates, on the `y` half `(R/2 - 1, R - 1) × S¹` is the restriction of an element of
`H^{2,δ₀}` of norm `≤ C ‖v‖ Σ_l (‖∂_t g_l‖ + ‖∂_s g_l‖)`, `g` the cut-off gluing of that half. -/
theorem saQJV_corr_halves (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) :
    ∃ r > 0, ∃ C ≥ 0, ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
      {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) 0}, IsStdNeck A →
      (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η → IsRep η v →
      IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
      ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < r →
      ∀ {R : ℝ} (ϑ : ℝ), 4 ≤ R → ∀ k,
        (∃ w : H (2 + 0) (δ_nonneg δ h0 hmono 0),
          (∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R / 2 + 1) → H.val w x =
            crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQW_gv stdCutoff R ϑ η) x)) ∧
          ‖w‖ ≤ C * ‖v‖ *
            ∑ l, (‖dHL δ h0 hmono 0 1
                (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v)‖ +
              ‖dHL δ h0 hmono 0 0
                (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v)‖)) ∧
        (∃ w : H (2 + 0) (δ_nonneg δ h0 hmono 0),
          (∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R / 2 + 1) → H.val w x =
            crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQW_gv stdCutoff R ϑ η)
              ((R, ϑ) - x))) ∧
          ‖w‖ ≤ C * ‖v‖ *
            ∑ l, (‖dHL δ h0 hmono 0 1
                (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v)‖ +
              ‖dHL δ h0 hmono 0 0
                (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v)‖)) := by
  obtain ⟨r1, hr1, C1, hC1, hx⟩ := saQJV_corr_half_x J q δ h0 hmono
  obtain ⟨r2, hr2, C2, hC2, hy⟩ := saQJV_corr_half_y J q δ h0 hmono
  refine ⟨min r1 r2, lt_min hr1 hr2, max C1 C2, le_max_of_le_left hC1, ?_⟩
  intro A η v hA h1 hc hrep hm hX hY hv R ϑ hR k
  obtain ⟨w1, e1, n1⟩ := hx hA h1 hc hrep hm hX hY (hv.trans_le (min_le_left _ _)) ϑ hR k
  obtain ⟨w2, e2, n2⟩ := hy hA h1 hc hrep hm hX hY (hv.trans_le (min_le_right _ _)) ϑ hR k
  refine ⟨⟨w1, e1, n1.trans ?_⟩, ⟨w2, e2, n2.trans ?_⟩⟩
  · gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _

end HalfY

/-- **Witness**: for every `r > 0` a nonzero section meets all hypotheses of
`saQJV_corr_halves` (`saQJV_half_witness`). -/
theorem saQJV_halves_witness {r : ℝ} (hr : 0 < r) :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2)))
      (v : (blocks A nodeWeights saQX_wd saQX_wm) 0) (η : Section NcJR2 twoSpheres),
      IsStdNeck A ∧ (∀ j, A.s0 j = 1) ∧ IsContSection (fun _ => (0 : NcJR2)) η ∧ IsRep η v ∧
      IsMatchingSection twoSpheres η ∧ ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} ∧
      ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} ∧ η ≠ 0 ∧ ‖v‖ < r :=
  saQJV_half_witness hr

end GWMemoir
