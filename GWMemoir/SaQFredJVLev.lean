import GWMemoir.SaQFredJVHalfY
import GWMemoir.GlueKGluedEq
import GWMemoir.GlueFilledReflect
import GWMemoir.LevelsNodesDense

/-!
# Prop 4.12 (1) at `u₀ = 0` for `P` on the two halves of the neck, on every level

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (1) (p. 107) and
its proof (5.61)–(5.63) (pp. 165–166), on the level `m` of the sc-structures: the estimates of
`GWMemoir.SaQFredJVHalf` and `GWMemoir.SaQFredJVHalfY` with blocks `v` on level `m`, the cut-off
gluings in `H^{3+m,δ_m}` and `P(⊕_a η)` in `H^{2+m,δ_m}`.

## Reading

A section `η` is represented on level `m` by blocks `v` whose image `ι v` in the level-`0` blocks
represents it.

* The inclusion of the blocks does not increase the norm, `‖ι v‖ ≤ ‖v‖`
  (`saQJV_norm_blocks_toBase`), so the sup bound `‖η‖ ≤ K ‖ι v‖` gives `‖η‖ ≤ K ‖v‖`.
* The cut-off gluings and their derivatives on level `m` have the `L²` classes of those on
  level `0` at `ι v` (`saQJV_valEqB_glCutG`, `saQJV_valEqB_glCutY` and the `dHL` versions), so
  they are read as on level `0` (`saQJV_glCutG_read_level`, `saQJV_glCutY_read_level`).
* With `saQJV_corr_level` on level `m` this gives the estimate on each half
  (`saQJV_corr_half_x_level`, `saQJV_corr_half_y_level`) and on both halves together
  (`saQJV_corr_halves_level`), with `r` and `C` depending on `m` but not on `a`.
* A nonzero section is represented on every level by blocks of any small norm
  (`saQJV_halves_witness_level`).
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

/-! ## 1. The inclusions of the blocks -/

section Incl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The inclusion `H^{3+m,δ_m} → H^{3,δ₀}` does not increase the norm. -/
lemma saQJV_norm_toBase_scaleGW : ∀ (m : ℕ) (u : (scaleGW δ h0 hmono) m),
    ‖(scaleGW δ h0 hmono).toBase m u‖ ≤ ‖u‖
  | 0, _ => le_rfl
  | m + 1, u => by
    rw [ScScale.toBase_succ]
    exact (saQJV_norm_toBase_scaleGW m _).trans (norm_inclL_le _ _ (Nat.le_succ (3 + m))
      (hmono (Nat.lt_succ_self m)).le u)

/-- The inclusion of the level-`m` blocks into the level-`0` blocks does not increase the
norm. -/
lemma saQJV_norm_blocks_toBase (m : ℕ) (v : (blocks A δ h0 hmono) m) :
    ‖(blocks A δ h0 hmono).toBase m v‖ ≤ ‖v‖ := by
  have hv := norm_nonneg v
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg hv).2 fun ik => ?_,
    (pi_norm_le_iff_of_nonneg hv).2 fun jk => ?_⟩
  · have e1 := ScBanach.prod_toBase
      (finPiSc fun _ : Fin A.nd × Fin (Module.finrank ℝ E) => Neck.scCyl δ h0 hmono)
      (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E) => Neck.scCylC δ h0 hmono) m v
    have e2 := finPiScale_toBase
      (fun _ : Fin A.nd × Fin (Module.finrank ℝ E) => (Neck.scCyl δ h0 hmono).toScScale) m v.1
    have e3 : ((blocks A δ h0 hmono).toBase m v).1 ik =
        (scaleGW δ h0 hmono).toBase m (v.1 ik) := by
      change (((finPiSc _).prod (finPiSc _)).toBase m v).1 ik = _
      rw [e1]
      exact congrFun e2 ik
    rw [e3]
    exact (saQJV_norm_toBase_scaleGW m _).trans ((norm_le_pi_norm v.1 ik).trans (norm_fst_le v))
  · rw [neck_blocks_toBase]
    have h2 : ‖v.2 jk‖ ≤ ‖v‖ := (norm_le_pi_norm v.2 jk).trans (norm_snd_le v)
    refine norm_prod_le_iff.2 ⟨(norm_fst_le (v.2 jk)).trans h2, ?_⟩
    exact (saQJV_norm_toBase_scaleGW (δ := δ) (h0 := h0) (hmono := hmono) m _).trans
      ((norm_snd_le (v.2 jk)).trans h2)

end Incl

/-! ## 2. The cut-off gluings on level `m` -/

section Transfer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {R ϑ : ℝ} {jx jy : Fin A.nn} {n : ℕ}

/-- The `x` cut-off gluing on level `n` has the `L²` class of the one on level `0`. -/
lemma saQJV_valEqB_glCutG (k : Fin (Module.finrank ℝ E)) :
    ValEqB n (glCutG δ h0 hmono hβ R ϑ jx jy n k) (glCutG δ h0 hmono hβ R ϑ jx jy 0 k) :=
  (valEq_mulHL _ _).compB (glKG_valEqB_glGlueW k)

/-- The `y` cut-off gluing on level `n` has the `L²` class of the one on level `0`. -/
lemma saQJV_valEqB_glCutY (k : Fin (Module.finrank ℝ E)) :
    ValEqB n (glCutY δ h0 hmono hβ R ϑ jx jy n k) (glCutY δ h0 hmono hβ R ϑ jx jy 0 k) :=
  (valEq_reflH _ _).compB ((valEq_mulHL _ _).compB (glKG_valEqB_glGlueW k))

/-- The same for the derivatives of the `x` cut-off gluing. -/
lemma saQJV_valEqB_dHL_glCutG (d : Fin 2) (k : Fin (Module.finrank ℝ E)) :
    ValEqB n ((dHL δ h0 hmono n d).comp (glCutG δ h0 hmono hβ R ϑ jx jy n k))
      ((dHL δ h0 hmono 0 d).comp (glCutG δ h0 hmono hβ R ϑ jx jy 0 k)) :=
  (valEq_dHL0 d).compB (saQJV_valEqB_glCutG k)

/-- The same for the derivatives of the `y` cut-off gluing. -/
lemma saQJV_valEqB_dHL_glCutY (d : Fin 2) (k : Fin (Module.finrank ℝ E)) :
    ValEqB n ((dHL δ h0 hmono n d).comp (glCutY δ h0 hmono hβ R ϑ jx jy n k))
      ((dHL δ h0 hmono 0 d).comp (glCutY δ h0 hmono hβ R ϑ jx jy 0 k)) :=
  (valEq_dHL0 d).compB (saQJV_valEqB_glCutY k)

end Transfer

/-! ## 3. The readings on level `m` -/

section Read

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} {η : Section E twoSpheres}

/-- **The `x` cut-off blocks on level `m`**: as `saQJV_glCutG_read`, for blocks `v` on level `m`
whose image on level `0` represents `η`. -/
theorem saQJV_glCutG_read_level (m : ℕ) {v : (blocks A δ h0 hmono) m} (hA : IsStdNeck A)
    (h1 : ∀ j, A.s0 j = 1) (hrep : IsRep η ((blocks A δ h0 hmono).toBase m v))
    (hm : IsMatchingSection twoSpheres η) (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) {R : ℝ} (hR : 4 ≤ R) (ϑ : ℝ)
    (l : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R / 2 + 1) →
      valCLM (3 + m) (δ_nonneg δ h0 hmono m)
          (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v) x =
        crd l (saQW_gv stdCutoff R ϑ η x) - crd l (η nodeU_x) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 1
          (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)) x =
        crd l (fderiv ℝ (saQW_gv stdCutoff R ϑ η) x (0, 1)) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 0
          (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)) x =
        crd l (fderiv ℝ (saQW_gv stdCutoff R ϑ η) x (1, 0)) := by
  have e0 := saQJV_valEqB_glCutG (hβ := isCutoff_stdCutoff) (R := R) (ϑ := ϑ)
    (jx := glNodeX A) (jy := glNodeY A) (n := m) l v
  have e1 := saQJV_valEqB_dHL_glCutG (hβ := isCutoff_stdCutoff) (R := R) (ϑ := ϑ)
    (jx := glNodeX A) (jy := glNodeY A) (n := m) 1 l v
  have e2 := saQJV_valEqB_dHL_glCutG (hβ := isCutoff_stdCutoff) (R := R) (ϑ := ϑ)
    (jx := glNodeX A) (jy := glNodeY A) (n := m) 0 l v
  simp only [ContinuousLinearMap.comp_apply] at e1 e2
  rw [e0, e1, e2]
  exact saQJV_glCutG_read hA h1 hrep hm hX hY hR ϑ l

/-- **The `y` cut-off blocks on level `m`**: as `saQJV_glCutY_read`, for blocks `v` on level `m`
whose image on level `0` represents `η`. -/
theorem saQJV_glCutY_read_level (m : ℕ) {v : (blocks A δ h0 hmono) m} (hA : IsStdNeck A)
    (h1 : ∀ j, A.s0 j = 1) (hrep : IsRep η ((blocks A δ h0 hmono).toBase m v))
    (hm : IsMatchingSection twoSpheres η) (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) {R : ℝ} (hR : 4 ≤ R) (ϑ : ℝ)
    (l : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R / 2 + 1) →
      valCLM (3 + m) (δ_nonneg δ h0 hmono m)
          (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v) x =
        crd l (saQJV_gvY stdCutoff R ϑ η x) - crd l (η nodeU_x) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 1
          (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)) x =
        crd l (fderiv ℝ (saQJV_gvY stdCutoff R ϑ η) x (0, 1)) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 0
          (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)) x =
        crd l (fderiv ℝ (saQJV_gvY stdCutoff R ϑ η) x (1, 0)) := by
  have e0 := saQJV_valEqB_glCutY (hβ := isCutoff_stdCutoff) (R := R) (ϑ := ϑ)
    (jx := glNodeX A) (jy := glNodeY A) (n := m) l v
  have e1 := saQJV_valEqB_dHL_glCutY (hβ := isCutoff_stdCutoff) (R := R) (ϑ := ϑ)
    (jx := glNodeX A) (jy := glNodeY A) (n := m) 1 l v
  have e2 := saQJV_valEqB_dHL_glCutY (hβ := isCutoff_stdCutoff) (R := R) (ϑ := ϑ)
    (jx := glNodeX A) (jy := glNodeY A) (n := m) 0 l v
  simp only [ContinuousLinearMap.comp_apply] at e1 e2
  rw [e0, e1, e2]
  exact saQJV_glCutY_read hA h1 hrep hm hX hY hR ϑ l

end Read

/-! ## 4. The estimates on level `m` -/

section Level

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **Prop 4.12 (1) at `u₀ = 0` for `P` on the `x` half, on level `m`, uniformly in `a`**: for
weights `δ` and a level `m` there are `r > 0` and `C ≥ 0` such that, for every section atlas with
the standard neck charts, every continuous section `η` with matching values, smooth near the
nodes and represented by level-`m` blocks `v` with `‖v‖ < r`, and every gluing parameter with
`R ≥ 4`, each coordinate of `P(⊕_a η)` on `(1, R/2 + 1) × S¹` is the restriction of some
`w ∈ H^{2+m,δ_m}` with `‖w‖ ≤ C ‖v‖ Σ_l (‖∂_t g_l‖ + ‖∂_s g_l‖)`, `g` the cut-off gluing on
level `m`. -/
theorem saQJV_corr_half_x_level (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ)
    (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (m : ℕ) :
    ∃ r > 0, ∃ C ≥ 0, ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
      {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
      (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
      IsRep η ((blocks A δ h0 hmono).toBase m v) →
      IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
      ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < r →
      ∀ {R : ℝ} (ϑ : ℝ), 4 ≤ R → ∀ k, ∃ w : H (2 + m) (δ_nonneg δ h0 hmono m),
        (∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R / 2 + 1) → H.val w x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQW_gv stdCutoff R ϑ η) x)) ∧
        ‖w‖ ≤ C * ‖v‖ *
          ∑ l, (‖dHL δ h0 hmono m 1
              (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)‖ +
            ‖dHL δ h0 hmono m 0
              (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)‖) := by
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
    isCutoff_stdCutoff m
  obtain ⟨Cl, hCl0, hCl⟩ := saQJV_corr_level J q m (δ_nonneg δ h0 hmono m) (‖cvL‖ * ρE)
    (Cg * r0)
  refine ⟨r0, hr0, Cl * (‖cvL‖ * K + Cg), mul_nonneg hCl0 (by positivity), ?_⟩
  intro A η v hA h1 hc hrep hm hX hY hv R ϑ hR k
  have hv' : ‖v‖ * (K + 1) < ρE := (lt_div_iff₀ (by linarith)).1 hv
  have hKv : K * ‖v‖ < ρE := by nlinarith [norm_nonneg v]
  have hη : ∀ y, ‖η y‖ ≤ K * ‖v‖ := fun y => (saQ_sup_bound hc hrep y).trans
    (mul_le_mul_of_nonneg_left (saQJV_norm_blocks_toBase m v) hK)
  set c : Fin d → ℝ := saQJV_cv E (η nodeU_x)
  have hcn : ‖c‖ ≤ ‖cvL‖ * (K * ‖v‖) :=
    (cvL.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hη _) (norm_nonneg _))
  have hcρ : ‖c‖ ≤ ‖cvL‖ * ρE := hcn.trans (mul_le_mul_of_nonneg_left hKv.le (norm_nonneg _))
  set r := fun l => glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v
  have hr : ‖r‖ ≤ Cg * ‖v‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l =>
    hCg (glNodeX A) (glNodeY A) l R (by linarith) ϑ v
  have hrR : ‖r‖ ≤ Cg * r0 := hr.trans (mul_le_mul_of_nonneg_left hv.le hCg0)
  obtain ⟨w, hw, hwn⟩ := hCl c hcρ r hrR (fun l => dHL δ h0 hmono m 1 (r l))
    (fun l => dHL δ h0 hmono m 0 (r l)) (saQW_gv stdCutoff R ϑ η) {x | x.1 ∈ Ioo 1 (R / 2 + 1)}
    (by
      filter_upwards [ae_all_iff.2 fun l =>
        saQJV_glCutG_read_level m hA h1 hrep hm hX hY hR ϑ l] with x e hx
      refine ⟨?_, (saQJV_gv_norm_le isCutoff_stdCutoff R ϑ hη x).trans_lt hKv,
        fun l => ⟨(e l hx).2.1, (e l hx).2.2⟩⟩
      funext l
      simp only [Pi.add_apply, c, saQJV_cv_apply]
      change crd l (η nodeU_x) + valCLM (3 + m) (δ_nonneg δ h0 hmono m) (r l) x = _
      rw [(e l hx).1]; ring) k
  refine ⟨w, hw, hwn.trans ?_⟩
  have hS : 0 ≤ ∑ l, (‖dHL δ h0 hmono m 1 (r l)‖ + ‖dHL δ h0 hmono m 0 (r l)‖) := by positivity
  have hsum : ‖c‖ + ‖r‖ ≤ (‖cvL‖ * K + Cg) * ‖v‖ := by nlinarith
  calc Cl * (‖c‖ + ‖r‖) * _ ≤ Cl * ((‖cvL‖ * K + Cg) * ‖v‖) * _ := by gcongr
    _ = _ := by ring

/-- **Prop 4.12 (1) at `u₀ = 0` for `P` on the `y` half, on level `m`, uniformly in `a`**: as
`saQJV_corr_half_y`, with level-`m` blocks, `w ∈ H^{2+m,δ_m}` (the `y`-centred weight) and the
`y` cut-off gluing on level `m`. -/
theorem saQJV_corr_half_y_level (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ)
    (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (m : ℕ) :
    ∃ r > 0, ∃ C ≥ 0, ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
      {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
      (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
      IsRep η ((blocks A δ h0 hmono).toBase m v) →
      IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
      ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < r →
      ∀ {R : ℝ} (ϑ : ℝ), 4 ≤ R → ∀ k, ∃ w : H (2 + m) (δ_nonneg δ h0 hmono m),
        (∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R / 2 + 1) → H.val w x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQW_gv stdCutoff R ϑ η) ((R, ϑ) - x))) ∧
        ‖w‖ ≤ C * ‖v‖ *
          ∑ l, (‖dHL δ h0 hmono m 1
              (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)‖ +
            ‖dHL δ h0 hmono m 0
              (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)‖) := by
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
    isCutoff_stdCutoff m
  obtain ⟨Cl, hCl0, hCl⟩ := saQJV_corr_level J q m (δ_nonneg δ h0 hmono m) (‖cvL‖ * ρE)
    (Cg * r0)
  refine ⟨r0, hr0, Cl * (‖cvL‖ * K + Cg), mul_nonneg hCl0 (by positivity), ?_⟩
  intro A η v hA h1 hc hrep hm hX hY hv R ϑ hR k
  have hv' : ‖v‖ * (K + 1) < ρE := (lt_div_iff₀ (by linarith)).1 hv
  have hKv : K * ‖v‖ < ρE := by nlinarith [norm_nonneg v]
  have hη : ∀ y, ‖η y‖ ≤ K * ‖v‖ := fun y => (saQ_sup_bound hc hrep y).trans
    (mul_le_mul_of_nonneg_left (saQJV_norm_blocks_toBase m v) hK)
  set c : Fin d → ℝ := saQJV_cv E (η nodeU_x)
  have hcn : ‖c‖ ≤ ‖cvL‖ * (K * ‖v‖) :=
    (cvL.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hη _) (norm_nonneg _))
  have hcρ : ‖c‖ ≤ ‖cvL‖ * ρE := hcn.trans (mul_le_mul_of_nonneg_left hKv.le (norm_nonneg _))
  set r := fun l => glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v
  have hr : ‖r‖ ≤ Cg * ‖v‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l =>
    hCg (glNodeX A) (glNodeY A) l R (by linarith) ϑ v
  have hrR : ‖r‖ ≤ Cg * r0 := hr.trans (mul_le_mul_of_nonneg_left hv.le hCg0)
  obtain ⟨w, hw, hwn⟩ := hCl c hcρ r hrR (fun l => dHL δ h0 hmono m 1 (r l))
    (fun l => dHL δ h0 hmono m 0 (r l)) (saQJV_gvY stdCutoff R ϑ η)
    {x | x.1 ∈ Ioo 1 (R / 2 + 1)}
    (by
      filter_upwards [ae_all_iff.2 fun l =>
        saQJV_glCutY_read_level m hA h1 hrep hm hX hY hR ϑ l] with x e hx
      refine ⟨?_, (saQJV_gv_norm_le isCutoff_stdCutoff R ϑ hη _).trans_lt hKv,
        fun l => ⟨(e l hx).2.1, (e l hx).2.2⟩⟩
      funext l
      simp only [Pi.add_apply, c, saQJV_cv_apply]
      change crd l (η nodeU_x) + valCLM (3 + m) (δ_nonneg δ h0 hmono m) (r l) x = _
      rw [(e l hx).1]; ring) k
  have hgv := saQW_gv_contDiffOn isCutoff_stdCutoff R ϑ hX hY
  refine ⟨-w, ?_, ?_⟩
  · filter_upwards [hw, Lp.coeFn_neg (valCLM (2 + m) (δ_nonneg δ h0 hmono m) w)] with x e1 e2 hx
    have hT : ((R, ϑ) - x : ℝ × ℝ) ∈ {y : ℝ × ℝ | y.1 ∈ Ioo 0 R} := by
      simp only [Set.mem_ofPred_eq, Prod.fst_sub, mem_Ioo]
      constructor <;> linarith [hx.1, hx.2]
    have hd : DifferentiableAt ℝ (saQW_gv stdCutoff R ϑ η) ((R, ϑ) - x) :=
      (hgv.contDiffAt (((isOpen_Ioo).preimage continuous_fst).mem_nhds hT)).differentiableAt
        (by simp)
    change valCLM (2 + m) (δ_nonneg δ h0 hmono m) (-w) x = _
    rw [map_neg, e2, Pi.neg_apply]
    change -H.val w x = _
    rw [e1 hx, saQJV_corr_gvY J q R ϑ η hd, map_neg, neg_neg]
  · rw [norm_neg]
    refine hwn.trans ?_
    have hS : 0 ≤ ∑ l, (‖dHL δ h0 hmono m 1 (r l)‖ + ‖dHL δ h0 hmono m 0 (r l)‖) := by
      positivity
    have hsum : ‖c‖ + ‖r‖ ≤ (‖cvL‖ * K + Cg) * ‖v‖ := by nlinarith
    calc Cl * (‖c‖ + ‖r‖) * _ ≤ Cl * ((‖cvL‖ * K + Cg) * ‖v‖) * _ := by gcongr
      _ = _ := by ring

/-- **Prop 4.12 (1) at `u₀ = 0` for `P`, in the two half-cylinder norms, on every level,
uniformly in `a`** (Memoir pp. 165–166): for weights `δ` and a level `m` there are `r > 0` and
`C ≥ 0` such that for every section atlas with the standard neck charts, every continuous section
`η` with matching values, smooth near the nodes and represented by level-`m` blocks `v` with
`‖v‖ < r`, and every gluing parameter with `R ≥ 4`, each coordinate of `P(⊕_a η)` on the `x` half
and, in the `y` coordinates, on the `y` half is the restriction of an element of `H^{2+m,δ_m}`
of norm `≤ C ‖v‖ Σ_l (‖∂_t g_l‖ + ‖∂_s g_l‖)`, `g` the level-`m` cut-off gluing of that half. -/
theorem saQJV_corr_halves_level (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ)
    (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (m : ℕ) :
    ∃ r > 0, ∃ C ≥ 0, ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
      {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
      (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
      IsRep η ((blocks A δ h0 hmono).toBase m v) →
      IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
      ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < r →
      ∀ {R : ℝ} (ϑ : ℝ), 4 ≤ R → ∀ k,
        (∃ w : H (2 + m) (δ_nonneg δ h0 hmono m),
          (∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R / 2 + 1) → H.val w x =
            crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQW_gv stdCutoff R ϑ η) x)) ∧
          ‖w‖ ≤ C * ‖v‖ *
            ∑ l, (‖dHL δ h0 hmono m 1
                (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)‖ +
              ‖dHL δ h0 hmono m 0
                (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)‖)) ∧
        (∃ w : H (2 + m) (δ_nonneg δ h0 hmono m),
          (∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R / 2 + 1) → H.val w x =
            crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQW_gv stdCutoff R ϑ η)
              ((R, ϑ) - x))) ∧
          ‖w‖ ≤ C * ‖v‖ *
            ∑ l, (‖dHL δ h0 hmono m 1
                (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)‖ +
              ‖dHL δ h0 hmono m 0
                (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)‖)) := by
  obtain ⟨r1, hr1, C1, hC1, hx⟩ := saQJV_corr_half_x_level J q δ h0 hmono m
  obtain ⟨r2, hr2, C2, hC2, hy⟩ := saQJV_corr_half_y_level J q δ h0 hmono m
  refine ⟨min r1 r2, lt_min hr1 hr2, max C1 C2, le_max_of_le_left hC1, ?_⟩
  intro A η v hA h1 hc hrep hm hX hY hv R ϑ hR k
  obtain ⟨w1, e1, n1⟩ := hx hA h1 hc hrep hm hX hY (hv.trans_le (min_le_left _ _)) ϑ hR k
  obtain ⟨w2, e2, n2⟩ := hy hA h1 hc hrep hm hX hY (hv.trans_le (min_le_right _ _)) ϑ hR k
  refine ⟨⟨w1, e1, n1.trans ?_⟩, ⟨w2, e2, n2.trans ?_⟩⟩
  · gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _

end Level

/-! ## 5. The hypotheses are met on every level by a nonzero section -/

/-- **Witness on every level**: for every level `m` and every `r > 0` there are a section atlas
with the standard neck charts, a nonzero continuous section `η` of `ℝ²` with matching values,
smooth near the nodes, and level-`m` blocks `v` with `‖v‖ < r` whose image on level `0`
represents `η`; so `saQJV_corr_halves_level` applies to it for every gluing parameter with
`R ≥ 4`. -/
theorem saQJV_halves_witness_level (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2)))
      (v : (blocks A nodeWeights saQX_wd saQX_wm) m) (η : Section NcJR2 twoSpheres),
      IsStdNeck A ∧ (∀ j, A.s0 j = 1) ∧ IsContSection (fun _ => (0 : NcJR2)) η ∧
      IsRep η ((blocks A nodeWeights saQX_wd saQX_wm).toBase m v) ∧
      IsMatchingSection twoSpheres η ∧ ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} ∧
      ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} ∧ η ≠ 0 ∧ ‖v‖ < r := by
  obtain ⟨A, hA, h1, -, -, -, -⟩ := saU_exists_glueAtlas_one (E := NcJR2) (0 : NcJR2)
  set v₁ := smoothBlocks2L nodeWeights saQX_wd saQX_wm saQX_contMDiff_sec hA m (saQX_wb m)
  have hr₁ : IsRep saQX_sec ((blocks A nodeWeights saQX_wd saQX_wm).toBase m v₁) := by
    rw [toBase_smoothBlocks2L nodeWeights saQX_wd saQX_wm saQX_contMDiff_sec hA m (saQX_wb m)
      (saQX_wb 0)]
    exact isRep_smoothBlocks2 nodeWeights saQX_wd saQX_wm saQX_contMDiff_sec hA (saQX_wb 0)
  set t : ℝ := r / (2 * (‖v₁‖ + 1))
  have ht : 0 < t := by positivity
  obtain ⟨hne, -, hcs, hm, hX, hY⟩ := saQX_props ht.ne'
  have hrep' : IsRep (t • saQX_sec) ((blocks A nodeWeights saQX_wd saQX_wm).toBase m (t • v₁)) := by
    rw [map_smul]
    exact hr₁.smul t
  refine ⟨A, t • v₁, t • saQX_sec, hA, h1, hcs, hrep', hm, hX, hY, hne, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg ht.le]
  have e : t * (2 * (‖v₁‖ + 1)) = r := div_mul_cancel₀ r (by positivity)
  nlinarith [norm_nonneg v₁]

end GWMemoir
