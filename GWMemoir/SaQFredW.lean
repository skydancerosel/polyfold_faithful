import GWMemoir.SaQFredWLoc

/-!
# The equations (4.18) on the neck as classical equations for `⊕_a η`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116) and the
gluing `⊕_a` (p. 45), at a constant map `u ≡ q` into a manifold `Q` with a smooth almost complex
structure `J`, for `a ≠ 0` and the standard neck charts with all shifts `s₀ⱼ = 1`.

## The glued function in the coordinates of the neck

`saQW_gv` is the glued function `⊕_a(η ∘ σ_x, η ∘ σ_y)` written on `ℝ × ℝ` in the coordinates
`(s, t)` of the neck: `β_a(s) η(σ(s + 1, t)) + (1 - β_a(s)) η(σ'(R - s + 1, ϑ - t))`; on `Z_a` it
is `glue` (**`saQW_glue_eq`**).  When `η` is smooth on the punctured discs `{s > 1}` of the two
neck charts, it is smooth on the open strip `(0, R) × ℝ` and `1`-periodic in `t`.

## Main results

* **`saQW_dHL_glGlueW`**: the weak derivatives `∂_s`, `∂_t` of `⊕_a(h)` are, almost everywhere
  on `(1, R - 1) × S¹`, the classical derivatives of the coordinates of `⊕_a η`
  (`saQW_weak_local` of `GWMemoir.SaQFredWLoc`).
* **`saQW_section_neck`**: for a point `(a, v)` of `O_q` with `a ≠ 0` and a section `η`
  represented by `v`, smooth on the punctured discs, the first equation (4.18) reads
  `⊕̂_a f̃(a, η) = ½ (∂_s + J(q) ∂_t) ⊕_a η` almost everywhere on `(1, R - 1) × S¹`, with
  classical derivatives and `J(q)` read in the chart at `q`.
* **`saQW_dbar_eq`**, **`saQW_section_neck_const`**: when `J` is constant near `q` in the chart
  (`J^q = J^q(0)` on a ball containing the values of `η`), the right side is
  `Γ(w_a, q)⁻¹ Γ_{w_a→q} ∂̄_J(w_a)(∂_s)` for the glued map `w_a = exp_q(⊕_a η)` of the neck into
  `Q`: on the neck the nonlinear section is the memoir's `Γ⁻¹ ∂̄_J(w_a)` read in the chart at `q`.
* **`saQW_witness_nonconst`**: on `Q = ℝ²` with `J = ncAnyWit` at `q = 0`, a point of `O_q` with
  `a ≠ 0` and a smooth section at which the classical equation holds; `J` takes two different
  values inside the ball on which `J̃ = J`.
* **`saQW_witness_const`**: on `Q = ℝ²` with `J = ncNodeJ` at `q = 0`, constant on the unit ball
  and not constant on `ℝ²`, a point of `O_q` with `a ≠ 0` at which the identification with
  `Γ⁻¹ ∂̄_J(w_a)` holds.

## Reading

`∂̄_J(w)(∂_s) = ½ (∂_s w + J(w) ∂_t w)` for the standard structure `j ∂_s = ∂_t` of the neck
(`saQW_dbarS`).  With `SaQFredA.lean` on the core of `Z_a`, the nonlinear section at `a ≠ 0` is
`Γ⁻¹ ∂̄_J` of the glued map on the core and, for `J` constant near `q`, on `(1, R - 1) × S¹`.

## What this file leaves open

* Smoothness of `η` is a hypothesis; that the points of `O_q` on the smooth level have smooth
  sections is not derived here.
* The end strips `[0, 1] × S¹` and `[R - 1, R] × S¹`, where the neck rows also carry the
  chart-change terms, and the anti-glued equation, are not treated in this reading.
* For `J` not constant near `q`, the neck equations are those of `J(q)`, not of `J` along `w_a`
  (the construction `J^χ` of `GWMemoir.NcNodeBase`).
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

/-! ## 1. The glued function in the coordinates of the neck -/

/-- The glued function `⊕_a(η ∘ σ_x, η ∘ σ_y)` in the coordinates `(s, t)` of the neck. -/
def saQW_gv (β : ℝ → ℝ) (R ϑ : ℝ) (η : twoSpheres.S → E) : ℝ × ℝ → E := fun x =>
  βa β R x.1 • η (PX (x.1 + 1, x.2)) + (1 - βa β R x.1) • η (PY (-(x.1 - R) + 1, -(x.2 - ϑ)))

/-- On `Z_a`, `saQW_gv` is the glued function. -/
lemma saQW_glue_eq {β : ℝ → ℝ} {R : ℝ} (ϑ : ℝ) (η : twoSpheres.S → E) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) R) (t : ℝ) :
    glue β R ϑ (nodeU_pair nodeU_stdDisks η) (⟨s, hs⟩, (t : S1)) = saQW_gv β R ϑ η (s, t) := by
  change βa β R s • extP (η ∘ nodeU_stdDisks.σx) (s, (t : S1)) +
    (1 - βa β R s) • extN (η ∘ nodeU_stdDisks.σy) (sh R ϑ (s, (t : S1))) = _
  have e : sh R ϑ (s, (t : S1)) = (s - R, ((t - ϑ : ℝ) : S1)) := by
    simp [sh]
  rw [extP_of_nonneg _ hs.1, e, extN_of_nonpos _ (by linarith [hs.2])]
  simp only [Function.comp_apply]
  rw [saU_σx, saU_σy]
  rfl

lemma saQW_gv_periodic (β : ℝ → ℝ) (R ϑ : ℝ) (η : twoSpheres.S → E) (s t : ℝ) :
    saQW_gv β R ϑ η (s, t + 1) = saQW_gv β R ϑ η (s, t) := by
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
  simp only [saQW_gv, e1, e2]

/-- `⊕_a η` is smooth on `(0, R) × ℝ` when `η` is smooth on the punctured discs `{s > 1}` of the
two neck charts. -/
lemma saQW_gv_contDiffOn {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) {η : twoSpheres.S → E}
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) :
    ContDiffOn ℝ ∞ (saQW_gv β R ϑ η) {x | x.1 ∈ Ioo 0 R} := by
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
  exact (hb.contDiffOn.smul hf).add ((contDiffOn_const.sub hb.contDiffOn).smul hg)

/-- `‖⊕_a η‖ < ρ` when `‖η‖ < ρ`. -/
lemma saQW_gv_norm_lt {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) {η : twoSpheres.S → E} {ρ : ℝ}
    (hη : ∀ y, ‖η y‖ < ρ) (x : ℝ × ℝ) : ‖saQW_gv β R ϑ η x‖ < ρ := by
  have hm := hβ.mem (x.1 - R / 2)
  have hb0 : 0 ≤ βa β R x.1 := hm.1
  have hb1 : βa β R x.1 ≤ 1 := hm.2
  have h1 := hη (PX (x.1 + 1, x.2))
  have h2 := hη (PY (-(x.1 - R) + 1, -(x.2 - ϑ)))
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hb0, Real.norm_of_nonneg (by linarith)]
  rcases eq_or_lt_of_le hb0 with h | h
  · rw [← h]; linarith
  · nlinarith [mul_lt_mul_of_pos_left h1 h, mul_le_mul_of_nonneg_left h2.le (sub_nonneg.2 hb1)]

/-- The matrix `Jm` of `J₀` gives the coordinates of `J₀ w`. -/
lemma saQW_crd_apply (J₀ : E →L[ℝ] E) (w : E) (k : Fin (Module.finrank ℝ E)) :
    crd k (J₀ w) = ∑ l, Jm J₀ k l * crd l w := by
  conv_lhs => rw [← (Module.finBasis ℝ E).sum_repr w]
  simp only [map_sum, map_smul, smul_eq_mul, Jm, crd, Module.Basis.coord_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- The coefficient functions of a finite sum in `L²`. -/
lemma saQW_coeFn_sum {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 cyl) :
    (⇑(∑ i ∈ s, f i) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 cyl] with x hx
    simp only [Finset.sum_empty]
    exact hx
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (f j) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert hj]

/-! ## 2. The weak derivatives of `⊕_a(h)` -/

section Weak

variable {p : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => p)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The weak derivatives of `⊕_a(h)` are the derivatives of `⊕_a η`**: for the standard neck
charts with `s₀ⱼ = 1` and a section `η` with matching values represented by `v`, smooth on the
punctured discs of the neck charts, the weak derivatives `∂_s`, `∂_t` of `glGlueW` are, almost
everywhere on `(1, R - 1) × S¹`, the coordinates of the derivatives of `⊕_a η`. -/
theorem saQW_dHL_glGlueW {β : ℝ → ℝ} (hβ : IsCutoff β) (hA : IsStdNeck A)
    (h1 : ∀ j, A.s0 j = 1) {v : (blocks A δ h0 hmono) 0} {η : Section E twoSpheres}
    (hr : IsRep η v) (hm : IsMatchingSection twoSpheres η)
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) {R : ℝ} (hR : 2 < R) (ϑ : ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R - 1) →
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0) (dHL δ h0 hmono 0 0
          (glGlueW δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) 0 k v)) x =
        crd k (fderiv ℝ (saQW_gv β R ϑ η) x (1, 0)) ∧
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0) (dHL δ h0 hmono 0 1
          (glGlueW δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) 0 k v)) x =
        crd k (fderiv ℝ (saQW_gv β R ϑ η) x (0, 1)) := by
  set L : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (crd k)
  set F : ℝ × ℝ → ℝ := fun x => L (saQW_gv β R ϑ η x) - crd k (η nodeU_x) with hF
  have hgv := saQW_gv_contDiffOn hβ R ϑ hX hY
  have hsub : {x : ℝ × ℝ | x.1 ∈ Ioo 1 (R - 1)} ⊆ {x | x.1 ∈ Ioo 0 R} := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hFc : ContDiffOn ℝ ∞ F {x | x.1 ∈ Ioo 1 (R - 1)} :=
    (L.contDiff.comp_contDiffOn (hgv.mono hsub)).sub contDiffOn_const
  have hper : ∀ s t, F (s, t + 1) = F (s, t) := fun s t => by
    simp only [hF, saQW_gv_periodic]
  have hae : ∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R - 1) →
      valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
        (glGlueW δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) 0 k v) x = F x := by
    filter_upwards [saQM_glGlueW hβ hA h1 hr hm R ϑ k] with x hx hxI
    have hmem : x.1 ∈ Icc (0 : ℝ) R := ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
    have e := saQW_glue_eq (β := β) ϑ η hmem x.2
    refine (hx (⟨x.1, hmem⟩, (x.2 : S1)) rfl rfl hxI.1.le hxI.2.le).trans ?_
    rw [e]
    rfl
  have hloc := saQW_weak_local (hasWeakDeriv_dHL_s δ h0 hmono 0 _)
    (hasWeakDeriv_dHL_t δ h0 hmono 0 _) (Lp.memLp _) (Lp.memLp _) (Lp.memLp _)
    (by linarith : (1 : ℝ) < R - 1) hFc hper hae
  filter_upwards [hloc] with x hx hxI
  obtain ⟨e1, e2⟩ := hx hxI
  have hd : DifferentiableAt ℝ (saQW_gv β R ϑ η) x :=
    (hgv.contDiffAt (((isOpen_Ioo).preimage continuous_fst).mem_nhds (hsub hxI))).differentiableAt
      (by simp)
  have hDF : fderiv ℝ F x = L.comp (fderiv ℝ (saQW_gv β R ϑ η) x) :=
    ((L.hasFDerivAt.comp x hd.hasFDerivAt).sub_const _).fderiv
  refine ⟨e1.trans ?_, e2.trans ?_⟩
  · simp only [Ds, hDF]; rfl
  · simp only [Dt, hDF]; rfl

end Weak

/-! ## 3. The Cauchy–Riemann operator of the glued map on the neck -/

section Dbar

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- `∂̄_J(w)(∂_s) = ½ (∂_s w + J(w) ∂_t w)` for a map `w` of the neck into `Q`, with the
standard structure `j ∂_s = ∂_t` of the neck. -/
def saQW_dbarS (J : AlmostComplexStructure E Q) (w : ℝ × ℝ → Q) (y : ℝ × ℝ) : E :=
  let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) w y
  (1 / 2 : ℝ) • (D (1, 0) + J.J (w y) (D (0, 1)))

/-- **`Γ(w, q)⁻¹ Γ_{w→q} ∂̄_J(w)` for `J` constant near `q`**: for `w = exp_q ∘ G`, at a point
where `G` is differentiable, `‖G‖ < r_q` and `J^q(G) = J(q)` in the chart at `q`,
`Γ(w, q)⁻¹ Γ_{w→q} ∂̄_J(w)(∂_s) = ½ (∂_s G + J(q) ∂_t G)`. -/
theorem saQW_dbar_eq (J : AlmostComplexStructure E Q) {q : Q} {G : ℝ × ℝ → E} {y : ℝ × ℝ}
    (hd : DifferentiableAt ℝ G y) (hs : ‖G y‖ < nodeQ_r E q)
    (hJc : saQJq J q (G y) = qJMat J q q) :
    Ring.inverse (complexPart (qJMat J q q) (qJMat J q (nodeQ_exp q (G y)))
        (ContinuousLinearMap.id ℝ E))
      (tangentCoordChange 𝓘(ℝ, E) (nodeQ_exp q (G y)) q (nodeQ_exp q (G y))
        (saQW_dbarS J (fun z => nodeQ_exp q (G z)) y)) =
      (1 / 2 : ℝ) • (fderiv ℝ G y (1, 0) + qJMat J q q (fderiv ℝ G y (0, 1))) := by
  set w := nodeQ_exp q (G y)
  have hexp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (nodeQ_exp q) (G y) :=
    (nodeQ_contMDiffAt_exp hs).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) G y := hd.mdifferentiableAt
  have hM : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun z => nodeQ_exp q (G z)) y =
      (tangentCoordChange 𝓘(ℝ, E) q w w).comp (fderiv ℝ G y) := by
    have hc : (fun z => nodeQ_exp q (G z)) = nodeQ_exp q ∘ G := rfl
    rw [hc, mfderiv_comp y hexp hG, saQ_mfderiv_exp hs, mfderiv_eq_fderiv]
    rfl
  have hp : w ∈ (extChartAt 𝓘(ℝ, E) q).source := nodeQ_exp_mem_source hs
  have hpp : w ∈ (extChartAt 𝓘(ℝ, E) w).source := mem_extChartAt_source _
  have h2 : ∀ x : E, tangentCoordChange 𝓘(ℝ, E) w q w (tangentCoordChange 𝓘(ℝ, E) q w w x) = x :=
    fun x => by rw [tangentCoordChange_comp ⟨⟨hp, hpp⟩, hp⟩, tangentCoordChange_self hp]
  have h3 : ∀ x : E, tangentCoordChange 𝓘(ℝ, E) w q w (J.J w (tangentCoordChange 𝓘(ℝ, E) q w w x))
      = qJMat J q q x := fun x => by rw [← hJc]; rfl
  have hJ0 : qJMat J q q ∘L qJMat J q q = -ContinuousLinearMap.id ℝ E := by
    have h := saQJq_sq (J := J) (q := q) (v := 0) (by rw [norm_zero]; exact nodeQ_r_pos q)
    rwa [saQJq, nodeQ_exp_zero] at h
  have hC : complexPart (qJMat J q q) (qJMat J q w) (ContinuousLinearMap.id ℝ E) = 1 := by
    have e : qJMat J q w = qJMat J q q := hJc
    rw [e]
    ext x
    have hx := congrArg (fun T : E →L[ℝ] E => T x) hJ0
    simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
      ContinuousLinearMap.id_apply] at hx
    simp only [complexPart, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hx,
      one_apply_eq_self]
    rw [sub_neg_eq_add, ← two_smul ℝ x, smul_smul]
    norm_num
  rw [hC, Ring.inverse_one, one_apply_eq_self, saQW_dbarS, hM]
  simp only [ContinuousLinearMap.comp_apply, map_smul, map_add]
  erw [h2, h3]

end Dbar

/-! ## 4. The nonlinear section over `O_q` on the neck -/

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

/-- **The first equation (4.18) on the neck with classical derivatives of `⊕_a η`**: for the
standard neck charts with `s₀ⱼ = 1`, a point `(a, v)` of `O_q` with `a ≠ 0`, and a section `η`
with matching values represented by `v`, smooth on the punctured discs of the neck charts,
`⊕̂_a f̃(a, η) = ½ (∂_s + J(q) ∂_t) ⊕_a η` almost everywhere on `(1, R - 1) × S¹`, in every
coordinate, with `J(q)` read in the chart at `q`. -/
theorem saQW_section_neck (h1 : ∀ j, A.s0 j = 1) (hND : N.D = saQExt J q) (x : OQ) {a : ℂ}
    (hxa : ((x.1 : OO) : (linFamDom SE) 0).1 = a) (ha : a ≠ 0) {v : (blocks A δ h0 hmono) 0}
    (hxv : ((x.1 : OO) : (linFamDom SE) 0).2.1 = v) {η : Section E twoSpheres} (hr : IsRep η v)
    (hm : IsMatchingSection twoSpheres η)
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo 1 (glLength a - 1) →
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
          (glHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0
            k (FN ((x.1 : OO) : (linFamDom SE) 0)).1) y =
        crd k ((1 / 2 : ℝ) • (fderiv ℝ (saQW_gv stdCutoff (glLength a) (glTwist a) η) y (1, 0) +
          qJMat J q q (fderiv ℝ (saQW_gv stdCutoff (glLength a) (glTwist a) η) y (0, 1)))) := by
  have ha0 := (mem_saBU_of_mem_saO N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG x.1.2).trans_le
    (saA2_le_a0 hG)
  subst hxa hxv
  have hR : 2 < glLength ((x.1 : OO) : (linFamDom SE) 0).1 := by
    have := four_lt_glLength ha (ha0.trans_le (glA0_le_half hG)); linarith
  set R := glLength ((x.1 : OO) : (linFamDom SE) 0).1
  set ϑ := glTwist ((x.1 : OO) : (linFamDom SE) 0).1
  set u := glGlueW δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0
  set Xh := glHat δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 k
    (FN ((x.1 : OO) : (linFamDom SE) 0)).1
  set V := valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
  have hV := saQN_glue N hsm G δ h0 hmono hA hδ hδ0 hG J q hND ha ha0
    ((x.1 : OO) : (linFamDom SE) 0).2 k
  have eLp : V (Xh - (1 / 2 : ℝ) • glDbar δ h0 hmono 0 (qJMat J q q) u k
      ((x.1 : OO) : (linFamDom SE) 0).2.1) =
      V Xh - (1 / 2 : ℝ) • (V (dHL δ h0 hmono 0 0 (u k ((x.1 : OO) : (linFamDom SE) 0).2.1)) +
        ∑ l, Jm (qJMat J q q) k l •
          V (dHL δ h0 hmono 0 1 (u l ((x.1 : OO) : (linFamDom SE) 0).2.1))) := by
    rw [map_sub, map_smul, glDbar_apply, map_add, map_sum]
    simp only [map_smul]
  have hW := fun l => saQW_dHL_glGlueW isCutoff_stdCutoff hA h1 hr hm hX hY hR ϑ l
  filter_upwards [hV, Lp.coeFn_sub (V Xh) ((1 / 2 : ℝ) • (V (dHL δ h0 hmono 0 0
      (u k ((x.1 : OO) : (linFamDom SE) 0).2.1)) + ∑ l, Jm (qJMat J q q) k l •
        V (dHL δ h0 hmono 0 1 (u l ((x.1 : OO) : (linFamDom SE) 0).2.1)))),
    Lp.coeFn_smul (1 / 2 : ℝ) (V (dHL δ h0 hmono 0 0
      (u k ((x.1 : OO) : (linFamDom SE) 0).2.1)) + ∑ l, Jm (qJMat J q q) k l •
        V (dHL δ h0 hmono 0 1 (u l ((x.1 : OO) : (linFamDom SE) 0).2.1))),
    Lp.coeFn_add (V (dHL δ h0 hmono 0 0 (u k ((x.1 : OO) : (linFamDom SE) 0).2.1)))
      (∑ l, Jm (qJMat J q q) k l •
        V (dHL δ h0 hmono 0 1 (u l ((x.1 : OO) : (linFamDom SE) 0).2.1))),
    saQW_coeFn_sum Finset.univ fun l => Jm (qJMat J q q) k l •
        V (dHL δ h0 hmono 0 1 (u l ((x.1 : OO) : (linFamDom SE) 0).2.1)),
    ae_all_iff.2 fun l => Lp.coeFn_smul (Jm (qJMat J q q) k l)
        (V (dHL δ h0 hmono 0 1 (u l ((x.1 : OO) : (linFamDom SE) 0).2.1))),
    ae_all_iff.2 hW] with y e0 e1 e2 e3 e4 e5 e6 hy
  have h0y := e0 hy
  rw [eLp, e1, Pi.sub_apply, e2, Pi.smul_apply, e3, Pi.add_apply, e4] at h0y
  simp only [e5, Pi.smul_apply, smul_eq_mul] at h0y
  rw [map_smul, map_add, saQW_crd_apply, smul_eq_mul]
  have hs : ∀ l, Jm (qJMat J q q) k l * V (dHL δ h0 hmono 0 1
      (u l ((x.1 : OO) : (linFamDom SE) 0).2.1)) y =
      Jm (qJMat J q q) k l * crd l (fderiv ℝ (saQW_gv stdCutoff R ϑ η) y (0, 1)) :=
    fun l => by rw [((e6 l) hy).2]
  rw [Finset.sum_congr rfl fun l _ => hs l, ((e6 k) hy).1] at h0y
  linarith

/-- **For `J` constant near `q`, the neck blocks of `f̃(a, η)` are `Γ⁻¹ Γ ∂̄_J(w_a)`**: in the
setting of `saQW_section_neck`, if moreover `η` is continuous, `J^q = J(q)` in the chart on a ball
of radius `r` and `‖η‖ < r`, then on `Z_a` the glued map is `w_a = exp_q(⊕_a η)`, and almost
everywhere on `(1, R - 1) × S¹`, in every coordinate,
`⊕̂_a f̃(a, η) = Γ(w_a, q)⁻¹ Γ_{w_a→q} ∂̄_J(w_a)(∂_s)`, read in the chart at `q`. -/
theorem saQW_section_neck_const (h1 : ∀ j, A.s0 j = 1) (hND : N.D = saQExt J q) (x : OQ)
    {a : ℂ} (hxa : ((x.1 : OO) : (linFamDom SE) 0).1 = a) (ha : a ≠ 0)
    {v : (blocks A δ h0 hmono) 0} (hxv : ((x.1 : OO) : (linFamDom SE) 0).2.1 = v)
    {η : Section E twoSpheres} (hc : IsContSection (fun _ => (0 : E)) η) (hr : IsRep η v)
    (hm : IsMatchingSection twoSpheres η)
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) {r : ℝ}
    (hJc : ∀ w : E, ‖w‖ < r → saQJq J q w = qJMat J q q) (hηr : ∀ y, ‖η y‖ < r) :
    (∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (glLength a)) (t : ℝ),
      nodeQ_glued q nodeU_stdDisks stdCutoff a η (Sum.inr (⟨s, hs⟩, (t : S1))) =
        nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η (s, t))) ∧
    ∀ k : Fin (Module.finrank ℝ E), ∀ᵐ y ∂cyl, y.1 ∈ Ioo 1 (glLength a - 1) →
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
          (glHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0
            k (FN ((x.1 : OO) : (linFamDom SE) 0)).1) y =
        crd k (Ring.inverse (complexPart (qJMat J q q)
            (qJMat J q (nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η y)))
            (ContinuousLinearMap.id ℝ E))
          (tangentCoordChange 𝓘(ℝ, E)
            (nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η y)) q
            (nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η y))
            (saQW_dbarS J (fun z => nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η z))
              y))) := by
  have hsmall : ∀ y, ‖η y‖ < saQExtRad J q := by
    subst hxv
    exact fun y => saQ_norm_lt hc hr x.2 y
  refine ⟨fun s hs t => ?_, fun k => ?_⟩
  · rw [nodeQ_glued_neck q nodeU_stdDisks stdCutoff a η, saQW_glue_eq]
  have hR : 2 < glLength a := by
    have ha0 := (mem_saBU_of_mem_saO N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG x.1.2).trans_le
      (saA2_le_a0 hG)
    rw [hxa] at ha0
    have := four_lt_glLength ha (ha0.trans_le (glA0_le_half hG)); linarith
  have hgv := saQW_gv_contDiffOn isCutoff_stdCutoff (glLength a) (glTwist a) hX hY
  filter_upwards [saQW_section_neck N hsm G δ h0 hmono hA hδ hδ0 hG J q h1 hND x hxa ha hxv hr hm
    hX hY k] with y hy hyI
  rw [hy hyI]
  have hyO : y ∈ {x : ℝ × ℝ | x.1 ∈ Ioo 0 (glLength a)} :=
    ⟨by linarith [hyI.1], by linarith [hyI.2]⟩
  have hd : DifferentiableAt ℝ (saQW_gv stdCutoff (glLength a) (glTwist a) η) y :=
    (hgv.contDiffAt (((isOpen_Ioo).preimage continuous_fst).mem_nhds hyO)).differentiableAt
      (by simp)
  rw [saQW_dbar_eq J hd
    ((saQW_gv_norm_lt isCutoff_stdCutoff _ _ hsmall y).trans (saQExtRad_lt J q))
    (hJc _ (saQW_gv_norm_lt isCutoff_stdCutoff _ _ hηr y))]

end Section

/-! ## 5. The witnesses -/

/-- A point `(a, 0)` of `O_r` with `a ≠ 0`, for the standard neck charts with all `s₀ⱼ = 1`, the
data `N` with `N.D = D` and `u = 0`, on `Q = ℝ²` at `q = 0`. -/
lemma saQW_exists_point (D : NcAnyData NcJR2) {r : ℝ} (hr : 0 < r) :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (_ : ∀ j, A.s0 j = 1)
      (N : NcNodeData NcJR2 A)
      (x : saNlOr N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
        nodeWeights_spec.2.2 nodeWeights_spec.1 hG r),
      N.D = D ∧ N.u = 0 ∧
      ((x.1 : saO N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 0).1 ≠ 0 ∧
      ((x.1 : saO N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 0).2.1 = 0 := by
  obtain ⟨A, hA, h1, hG, hsm, ⟨G⟩, -⟩ := saU_exists_glueAtlas_one (E := NcJR2) (0 : NcJR2)
  obtain ⟨N, hND, -, -, -⟩ := NcNodeData.nreg_exists_ncNodeData hA D ncNodeE
  set a₀ : ℂ := ((saA2 hG / 2 : ℝ) : ℂ)
  have hpos := saA2_pos hG
  have ha₀ : ‖a₀‖ = saA2 hG / 2 := by
    simp only [a₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hpos)]
  have ha₀0 : a₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at ha₀; linarith
  set SE := secScN N.withZero.D.acs hsm G nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
  have hO : ((a₀, 0) : (linFamDom SE) 0) ∈ saO N.withZero.D.acs hsm G nodeWeights
      nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG :=
    (mem_saO_iff _ hsm G _ _ _ hA _ _ hG _).2 ⟨by
      change ‖a₀‖ < saA2 hG
      rw [ha₀]; linarith, map_zero _⟩
  let x : saNlOr N.withZero hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
      nodeWeights_spec.2.2 nodeWeights_spec.1 hG r :=
    ⟨⟨(a₀, 0), hO⟩, by
      change ‖(0 : SE 0)‖ < _
      rw [norm_zero]; exact hr⟩
  exact ⟨A, hsm, G, hA, hG, h1, N.withZero, x, hND, rfl, ha₀0, rfl⟩

/-- The zero section is continuous, matching, and smooth on the punctured discs. -/
lemma saQW_zero_section :
    IsContSection (fun _ => (0 : NcJR2)) (0 : Section NcJR2 twoSpheres) ∧
      IsMatchingSection twoSpheres (0 : Section NcJR2 twoSpheres) ∧
      ContDiffOn ℝ ∞ (fun p => (0 : Section NcJR2 twoSpheres) (PX p)) {p | 1 < p.1} ∧
      ContDiffOn ℝ ∞ (fun p => (0 : Section NcJR2 twoSpheres) (PY p)) {p | 1 < p.1} :=
  ⟨fun _ => by simp only [Pi.zero_apply, map_zero]; exact continuousAt_const,
    fun _ _ _ => rfl, contDiffOn_const, contDiffOn_const⟩

/-- **Witness for the classical reading, with `J` nonconstant in the chart**: on `Q = ℝ²` with
`J = ncAnyWit` at `q = 0`, there are an atlas with the standard neck charts and all `s₀ⱼ = 1`,
gluing data, data `N` with `N.D = J̃` and `u = 0`, a point `(a, v)` of `O_q` with `a ≠ 0`, and a
section `η` represented by `v`, continuous, matching and smooth on the punctured discs, so that
`saQW_section_neck` applies; `J` takes two different values inside the ball on which `J̃ = J`. -/
theorem saQW_witness_nonconst :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (_ : ∀ j, A.s0 j = 1)
      (N : NcNodeData NcJR2 A)
      (x : saNlOr N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
        nodeWeights_spec.2.2 nodeWeights_spec.1 hG (saQRadJ ncAnyWit.acs (0 : NcJR2)))
      (v : (blocks A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1) 0)
      (η : Section NcJR2 twoSpheres),
      N.D = saQExt ncAnyWit.acs (0 : NcJR2) ∧ N.u = 0 ∧
      ((x.1 : saO N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 0).1 ≠ 0 ∧
      ((x.1 : saO N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 0).2.1 = v ∧
      IsContSection (fun _ => (0 : NcJR2)) η ∧ IsRep η v ∧ IsMatchingSection twoSpheres η ∧
      ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} ∧
      ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} ∧
      ∃ w : NcJR2, ‖w‖ < saQExtRad ncAnyWit.acs (0 : NcJR2) ∧
        ncAnyWit.acs.J w ≠ ncAnyWit.acs.J 0 ∧ N.D.acs.J w ≠ N.D.acs.J 0 := by
  obtain ⟨A, hsm, G, hA, hG, h1, N, x, hND, hu, ha, hv⟩ :=
    saQW_exists_point (saQExt ncAnyWit.acs (0 : NcJR2)) (saQRadJ_pos ncAnyWit.acs (0 : NcJR2))
  obtain ⟨hc, hm, hX, hY⟩ := saQW_zero_section
  obtain ⟨w, hw, hne, hne'⟩ := saQA_ncAnyWit_nonconst
  exact ⟨A, hsm, G, hA, hG, h1, N, x, 0, 0, hND, hu, ha, hv, hc, isRep_zero, hm, hX, hY, w, hw,
    hne, hND ▸ hne'⟩

/-- **Witness for `J` constant near `q`**: on `Q = ℝ²` with `J = ncNodeJ` at `q = 0`, equal to
`J(0)` on the unit ball but not constant on `ℝ²`, there are an atlas with the standard neck
charts and all `s₀ⱼ = 1`, gluing data, data `N` with `N.D = J̃` and `u = 0`, a point `(a, v)` of
`O_q` with `a ≠ 0`, and a section `η` represented by `v` with values in the unit ball, so that
`saQW_section_neck_const` applies with `r = 1`. -/
theorem saQW_witness_const :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (_ : ∀ j, A.s0 j = 1)
      (N : NcNodeData NcJR2 A)
      (x : saNlOr N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
        nodeWeights_spec.2.2 nodeWeights_spec.1 hG (saQRadJ ncNodeJ.acs (0 : NcJR2)))
      (v : (blocks A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1) 0)
      (η : Section NcJR2 twoSpheres),
      N.D = saQExt ncNodeJ.acs (0 : NcJR2) ∧ N.u = 0 ∧
      ((x.1 : saO N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 0).1 ≠ 0 ∧
      ((x.1 : saO N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 0).2.1 = v ∧
      IsContSection (fun _ => (0 : NcJR2)) η ∧ IsRep η v ∧ IsMatchingSection twoSpheres η ∧
      ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} ∧
      ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} ∧
      (∀ w : NcJR2, ‖w‖ < 1 →
        saQJq ncNodeJ.acs (0 : NcJR2) w = qJMat ncNodeJ.acs (0 : NcJR2) (0 : NcJR2)) ∧
      (∀ y, ‖η y‖ < 1) ∧ ncNodeJ.acs.J ncNodeE ≠ ncNodeJ.acs.J 0 := by
  obtain ⟨A, hsm, G, hA, hG, h1, N, x, hND, hu, ha, hv⟩ :=
    saQW_exists_point (saQExt ncNodeJ.acs (0 : NcJR2)) (saQRadJ_pos ncNodeJ.acs (0 : NcJR2))
  obtain ⟨hc, hm, hX, hY⟩ := saQW_zero_section
  have hJc : ∀ w : NcJR2, ‖w‖ < 1 →
      saQJq ncNodeJ.acs (0 : NcJR2) w = qJMat ncNodeJ.acs (0 : NcJR2) (0 : NcJR2) := by
    intro w hw
    have e : qJMat ncNodeJ.acs (0 : NcJR2) (0 : NcJR2) = saQJq ncNodeJ.acs (0 : NcJR2) 0 := by
      rw [saQJq, nodeQ_exp_zero]
    rw [e, saQJq_model, saQJq_model]
    exact ncNodeJ_constNear w hw
  exact ⟨A, hsm, G, hA, hG, h1, N, x, 0, 0, hND, hu, ha, hv, hc, isRep_zero, hm, hX, hY, hJc,
    fun _ => by simp, ncNodeJ_ne⟩

end GWMemoir
