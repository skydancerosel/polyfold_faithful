import GWMemoir.SaQFredJVSc2
import GWMemoir.GlueCut

/-!
# Prop 4.12 (1) at `u₀ = 0` for `P` on the `x` half of the neck, uniformly in `a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (1) (p. 107) and
its proof (5.61)–(5.63) (pp. 165–166), for the correction `P` of `GWMemoir.SaQFredJV`.

## Reading

In the single `x`-centred norm of `H^{3,δ₀}(ℝ × S¹)` the glued blocks grow like `e^{δ₀ R}`, so the
estimate is stated in the half-cylinder norms, as in the memoir.  On the `x` half
`(1, R/2 + 1) × S¹` the glued map `⊕_a η` is `η(x) + g`, with `g = β_a(s - 2) ⊕_a(r)` the
cut-off gluing of (5.63) (`glCutG`), whose coordinates lie in `H^{3,δ₀}` with
`‖g‖ ≤ C_g ‖v‖` for every gluing parameter (`norm_glCutG_le`); its derivatives there are those of
`⊕_a η` (`saQJV_glCutG_read`).  With `saQJV_corr_level` this gives, for every `a` with `R ≥ 4`,

    ‖P(⊕_a η)‖_{H^{2,δ₀}, x half} ≤ C ‖v‖ Σ_l (‖∂_t g_l‖ + ‖∂_s g_l‖)

with `C` independent of `a` (`saQJV_corr_half_x`): `ε = C ‖v‖ → 0` as `η → 0`, uniformly in `a`.
A nonzero section meets the hypotheses (`saQJV_half_witness`).

## What this file leaves open

The mirror estimate on the `y` half `(R/2 - 1, R - 1) × S¹` in the `y`-centred weight, which
needs the readings of the reflected cut-off blocks; the neck on levels `m > 0`; parts (2) and (3)
of Prop 4.12.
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

section Half

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- `β_a(s - 2)` has derivative `0` for `s < R/2 + 1`. -/
lemma saQJV_dβa_cut {β : ℝ → ℝ} (hβ : IsCutoff β) {R s : ℝ} (hs : s < R / 2 + 1) :
    Neck.dβa β (R + 4) s = 0 := by
  have h : βa β (R + 4) =ᶠ[𝓝 s] fun _ => 1 := by
    filter_upwards [Iio_mem_nhds hs] with y hy
    have hy' : y < R / 2 + 1 := hy
    exact Neck.βa_one hβ (R := R + 4) (by linarith)
  rw [Neck.dβa, h.deriv_eq, deriv_const]

/-- **The cut-off blocks on the `x` half**: a.e. on `(1, R/2 + 1) × S¹`, the cut-off gluing
`β_a(s - 2) ⊕_a(r)` has coordinates `⊕_a η - η(x)`, and its derivatives are those of `⊕_a η`. -/
theorem saQJV_glCutG_read {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} {η : Section E twoSpheres}
    {v : (blocks A δ h0 hmono) 0} (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1) (hrep : IsRep η v)
    (hm : IsMatchingSection twoSpheres η) (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) {R : ℝ} (hR : 4 ≤ R) (ϑ : ℝ)
    (l : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R / 2 + 1) →
      valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v) x =
        crd l (saQW_gv stdCutoff R ϑ η x) - crd l (η nodeU_x) ∧
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0) (dHL δ h0 hmono 0 1
          (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v)) x =
        crd l (fderiv ℝ (saQW_gv stdCutoff R ϑ η) x (0, 1)) ∧
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0) (dHL δ h0 hmono 0 0
          (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v)) x =
        crd l (fderiv ℝ (saQW_gv stdCutoff R ϑ η) x (1, 0)) := by
  set u := glGlueW δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v
  have h3 := Neck.m1 isCutoff_stdCutoff (R + 4) (3 + 0)
  have h2 := Neck.m1 isCutoff_stdCutoff (R + 4) (2 + 0)
  have h2' := Neck.mult_dβa (R := R + 4) isCutoff_stdCutoff (2 + 0)
  have eG : glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v =
      mulHL _ h3 u := rfl
  have eS := dHL_s_mulHL δ h0 hmono 0 Neck.deriv_βa_eq h3 h2 h2' u
  have eT := dHL_t_mulHL δ h0 hmono 0 h3 h2 u
  rw [eG, eS, eT, map_add]
  filter_upwards [Neck.val_mulHL _ h3 u, Neck.val_mulHL _ h2 (dHL δ h0 hmono 0 1 u),
    Neck.val_mulHL _ h2' (incl32L δ h0 hmono 0 u), Neck.val_mulHL _ h2 (dHL δ h0 hmono 0 0 u),
    Lp.coeFn_add (valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
      (mulHL _ h2' (incl32L δ h0 hmono 0 u)))
      (valCLM (2 + 0) (δ_nonneg δ h0 hmono 0) (mulHL _ h2 (dHL δ h0 hmono 0 0 u))),
    saQM_glGlueW isCutoff_stdCutoff hA h1 (δ := δ) (h0 := h0) (hmono := hmono) hrep hm R ϑ l,
    saQW_dHL_glGlueW isCutoff_stdCutoff hA h1 hrep hm hX hY (by linarith : (2 : ℝ) < R) ϑ l]
    with x e1 e2 e3 e4 e5 e6 e7 hx
  have hb : βa stdCutoff (R + 4) x.1 = 1 :=
    Neck.βa_one isCutoff_stdCutoff (R := R + 4) (by linarith [hx.2])
  have hd : Neck.dβa stdCutoff (R + 4) x.1 = 0 := saQJV_dβa_cut isCutoff_stdCutoff hx.2
  have hxI : x.1 ∈ Icc (0 : ℝ) R := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx' : x.1 ∈ Ioo 1 (R - 1) := ⟨hx.1, by linarith [hx.2]⟩
  obtain ⟨d0, d1⟩ := e7 hx'
  refine ⟨?_, ?_, ?_⟩
  · have e := e6 (⟨x.1, hxI⟩, (x.2 : S1)) rfl rfl hx.1.le (by linarith [hx.2])
    rw [saQW_glue_eq ϑ η hxI x.2, Prod.mk.eta] at e
    rw [e1, hb, one_mul, e]
  · rw [e2, hb, one_mul, d1]
  · rw [e5, Pi.add_apply, e3, e4, hd, hb, zero_mul, one_mul, zero_add, d0]

/-- **Prop 4.12 (1) at `u₀ = 0` for `P` on the `x` half, uniformly in `a`**: for weights `δ`
there are `r > 0` and `C ≥ 0` such that, for every section atlas with the standard neck charts,
every continuous section `η` with matching values, smooth near the nodes and represented by
blocks `v` with `‖v‖ < r`, and every gluing parameter `(R, ϑ)` with `R ≥ 4`, each coordinate of
`P(⊕_a η)` on `(1, R/2 + 1) × S¹` is the restriction of some `w ∈ H^{2,δ₀}` with
`‖w‖ ≤ C ‖v‖ Σ_l (‖∂_t g_l‖ + ‖∂_s g_l‖)`, `g = β_a(s - 2) ⊕_a(r)` the cut-off gluing. -/
theorem saQJV_corr_half_x (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) :
    ∃ r > 0, ∃ C ≥ 0, ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
      {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) 0}, IsStdNeck A →
      (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η → IsRep η v →
      IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
      ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < r →
      ∀ {R : ℝ} (ϑ : ℝ), 4 ≤ R → ∀ k, ∃ w : H (2 + 0) (δ_nonneg δ h0 hmono 0),
        (∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R / 2 + 1) → H.val w x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQW_gv stdCutoff R ϑ η) x)) ∧
        ‖w‖ ≤ C * ‖v‖ *
          ∑ l, (‖dHL δ h0 hmono 0 1
              (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v)‖ +
            ‖dHL δ h0 hmono 0 0
              (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v)‖) := by
  classical
  set d := Module.finrank ℝ E
  set cvL : E →L[ℝ] (Fin d → ℝ) := (saQJV_cv E : E →L[ℝ] (Fin d → ℝ))
  set K := saQK E
  have hK : 0 ≤ K := saQK_nonneg
  set ρE := saQExtRad J q
  have hρE := saQExtRad_pos J q
  set r0 := ρE / (K + 1)
  have hr0 : 0 < r0 := by positivity
  obtain ⟨Cg, hCg0, hCg⟩ := norm_glCutG_le (E := E) (Q := E) (q := (0 : E)) δ h0 hmono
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
  set r := fun l => glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v
  have hr : ‖r‖ ≤ Cg * ‖v‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l =>
    hCg (glNodeX A) (glNodeY A) l R (by linarith) ϑ v
  have hrR : ‖r‖ ≤ Cg * r0 := hr.trans (mul_le_mul_of_nonneg_left hv.le hCg0)
  obtain ⟨w, hw, hwn⟩ := hCl c hcρ r hrR (fun l => dHL δ h0 hmono 0 1 (r l))
    (fun l => dHL δ h0 hmono 0 0 (r l)) (saQW_gv stdCutoff R ϑ η) {x | x.1 ∈ Ioo 1 (R / 2 + 1)}
    (by
      filter_upwards [ae_all_iff.2 fun l =>
        saQJV_glCutG_read hA h1 hrep hm hX hY hR ϑ l] with x e hx
      refine ⟨?_, (saQJV_gv_norm_le isCutoff_stdCutoff R ϑ hη x).trans_lt hKv,
        fun l => ⟨(e l hx).2.1, (e l hx).2.2⟩⟩
      funext l
      simp only [Pi.add_apply, c, saQJV_cv_apply]
      change crd l (η nodeU_x) + valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (r l) x = _
      rw [(e l hx).1]; ring) k
  refine ⟨w, hw, hwn.trans ?_⟩
  have hS : 0 ≤ ∑ l, (‖dHL δ h0 hmono 0 1 (r l)‖ + ‖dHL δ h0 hmono 0 0 (r l)‖) := by positivity
  have hsum : ‖c‖ + ‖r‖ ≤ (‖cvL‖ * K + Cg) * ‖v‖ := by nlinarith
  calc Cl * (‖c‖ + ‖r‖) * _ ≤ Cl * ((‖cvL‖ * K + Cg) * ‖v‖) * _ := by gcongr
    _ = _ := by ring

end Half

/-! ## The hypotheses are met by a nonzero section -/

/-- **Witness**: for every `r > 0` there are a section atlas with the standard neck charts and a
nonzero continuous section `η` of `ℝ²` with matching values, smooth near the nodes and
represented by blocks `v` with `‖v‖ < r`; so `saQJV_corr_half_x` applies to it for every
gluing parameter with `R ≥ 4`. -/
theorem saQJV_half_witness {r : ℝ} (hr : 0 < r) :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2)))
      (v : (blocks A nodeWeights saQX_wd saQX_wm) 0) (η : Section NcJR2 twoSpheres),
      IsStdNeck A ∧ (∀ j, A.s0 j = 1) ∧ IsContSection (fun _ => (0 : NcJR2)) η ∧ IsRep η v ∧
      IsMatchingSection twoSpheres η ∧ ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} ∧
      ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} ∧ η ≠ 0 ∧ ‖v‖ < r := by
  obtain ⟨A, -, -, hA, -, h1, -, -, v, c, -, -, -, -, -, hc, -, hrep⟩ :=
    saQX_exists_point ncAnyWit (r := 1) one_pos
  set t : ℝ := r / (2 * (‖v‖ + 1))
  have ht : 0 < t := by positivity
  obtain ⟨hne, -, hcs, hm, hX, hY⟩ := saQX_props (mul_ne_zero ht.ne' hc.ne')
  have hrep' : IsRep ((t * c) • saQX_sec) (t • v) := by
    have := hrep.smul t
    rwa [smul_smul] at this
  refine ⟨A, t • v, (t * c) • saQX_sec, hA, h1, hcs, hrep', hm, hX, hY, hne, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg ht.le]
  have e : t * (2 * (‖v‖ + 1)) = r := div_mul_cancel₀ r (by positivity)
  nlinarith [norm_nonneg v]

end GWMemoir
