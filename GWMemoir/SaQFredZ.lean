import GWMemoir.SaQFredY

/-!
# The constant `c'` of `⊖_a` and the circle average `av_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179: `av_a` (p. 46), the
anti-gluing `⊖_a η = ⊖̂_a η - (2β_a - 1) av_a(η)` (pp. 46–47) and the second equation (4.18)
(p. 116), at a constant map `u ≡ q`, for `a ≠ 0` and the standard neck charts with `s₀ⱼ = 1`.

## Reading

`c' = glC = ½([r⁺]_{R/2} + [τr⁻]_{R/2})`, with the circle average `[·]_σ` of `H^{3,δ₀}`
(`trH`).  For a smooth section `η` with matching values, `r⁺ = β⁺(s)(η(σ_x(s, t)) - η(x))` and
`τr⁻ = β⁺(R - s)(η(σ_y(R - s, ϑ - t)) - η(x))`; near `s = R/2` both cut-offs are `1`, and `[u]_σ`
of a class with a smooth periodic representative near `σ` is the classical circle integral.
With `S¹ = ℝ / ℤ` and its Haar probability measure, `η(x) + c' = av_a(η)`.  As
`(∂_s + J(q) ∂_t) ⊖_a η = (∂_s + J(q) ∂_t) ⊖̂_a η - 2β_a' av_a(η)`, (4.18) on the neck reads
`⊖̂_a f̃(a, η) = (∂_s + J(q) ∂_t) ⊖_a η` with classical derivatives.

## Main results

* **`saQZ_trH_eval`**: `[u]_σ = ∫₀¹ f(σ, t) dt` for a representative `f` of `u`, smooth and
  `1`-periodic in `t` on `(σ - 3, σ + 3) × ℝ`.
* **`saQZ_glC`**: `η(x) + c' = av_a(η)` in every coordinate.
* **`saQZ_anti_neck_av`**: `saQY_anti_neck_full` with `av_a(η)` in place of `η(x) + c'`.
* **`saQZ_anti_full`**: a.e. on `(0, R) × S¹`, `⊖̂_a f̃(a, η) = (∂_s + J(q) ∂_t) ⊖_a η`.

## What this file leaves open

For `J` not constant near `q`, the neck equations are those of `J(q)`; `∂̄_J` along `Ψ_a` on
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

local notation "st" => Real.smoothTransition
local notation "PX" => twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
local notation "PY" => twoSpheres.polar (nodeChart (Sum.inr (pt 2)))

/-! ## 1. The circle average of a class with a smooth representative -/

section Trace

variable {m : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- **The circle average of a class with a smooth periodic representative near `σ`**: if `u` is
represented by `f`, smooth on `(σ - 3, σ + 3) × ℝ` and `1`-periodic in `t`, then
`[u]_σ = ∫₀¹ f(σ, t) dt`. -/
lemma saQZ_trH_eval (hm : 1 ≤ m) (σ : ℝ) (u : H m hd) {f : ℝ × ℝ → ℝ}
    (hu : (valCLM m hd u : ℝ × ℝ → ℝ) =ᵐ[cyl] f)
    (hf : ContDiffOn ℝ ∞ f {p | σ - 3 < p.1 ∧ p.1 < σ + 3})
    (hp : ∀ s t, f (s, t + 1) = f (s, t)) :
    trH hm σ u = ∫ t in Ioc (0 : ℝ) 1, f (σ, t) := by
  obtain ⟨χ, hχ, hχ0, hχ1, -⟩ := exists_cutoff (a := σ - 2) (c := σ - 1) (d := σ + 1)
    (b := σ + 2) (by linarith) (by linarith) (by linarith)
  have hχσ : χ σ = 1 := (hχ1 σ ⟨by linarith, by linarith⟩).1
  have hcs : HasCompactSupport χ :=
    HasCompactSupport.intro (isCompact_Icc (a := σ - 2) (b := σ + 2)) fun s hs => by
      simp only [mem_Icc, not_and_or, not_le] at hs
      exact hχ0 s (hs.imp le_of_lt le_of_lt)
  have hM : Mult m χ := mult_of_hasCompactSupport hχ hcs m
  have hO : IsOpen {p : ℝ × ℝ | σ - 3 < p.1 ∧ p.1 < σ + 3} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hφ : IsTest fun x => χ x.1 * f x := by
    refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, fun s t => ?_, ⟨|σ| + 2, fun s t hs => ?_⟩⟩
    · by_cases hx : σ - 3 < x.1 ∧ x.1 < σ + 3
      · exact (hχ.comp contDiff_fst).contDiffAt.mul (hf.contDiffAt (hO.mem_nhds hx))
      · have hU : {p : ℝ × ℝ | p.1 < σ - 2 ∨ σ + 2 < p.1} ∈ 𝓝 x :=
          ((isOpen_lt continuous_fst continuous_const).union (isOpen_lt continuous_const
            continuous_fst)).mem_nhds (by
              change x.1 < σ - 2 ∨ σ + 2 < x.1
              rcases not_and_or.1 hx with h | h
              exacts [Or.inl (by linarith [not_lt.1 h]), Or.inr (by linarith [not_lt.1 h])])
        refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [hU] with p hp'
        rw [hχ0 p.1 (hp'.imp le_of_lt le_of_lt), zero_mul]
    · change χ s * f (s, t + 1) = χ s * f (s, t)
      rw [hp]
    · change χ s * f (s, t) = 0
      rw [hχ0 s ?_, zero_mul]
      rcases lt_abs.1 hs with h | h
      · right; linarith [le_abs_self σ]
      · left; linarith [neg_abs_le σ]
  have e1 : mulHL χ hM u = toH m hd hφ := by
    apply valCLM_injective
    apply Lp.ext
    filter_upwards [val_mulHL (hδ := hd) χ hM u, hu, val_toH (m := m) (hδ := hd) hφ]
      with x h1 h2 h3 using by rw [h1, h2]; exact h3.symm
  have e2 := trH_mulHL hm σ hM u
  rw [e1, trH_toH, hχσ, one_mul] at e2
  rw [← e2]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change χ σ * f (σ, t) = f (σ, t)
  rw [hχσ, one_mul]

end Trace

/-! ## 2. The circle averages of the neck blocks and `av_a` -/

section Blocks

variable {p : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => p)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma saQZ_PX_int (s t : ℝ) (n : ℤ) : PX (s, t + n) = PX (s, t) := by
  rw [polar_nodeChart_inl, polar_nodeChart_inl, expPolar_add_int]

lemma saQZ_PY_int (s t : ℝ) (n : ℤ) : PY (s, t + n) = PY (s, t) := by
  rw [polar_nodeChart_inr, polar_nodeChart_inr, expPolar_add_int]

lemma saQZ_cont {η : twoSpheres.S → E} {P : ℝ × ℝ → twoSpheres.S}
    (hP : ContDiffOn ℝ ∞ (fun p => η (P p)) {p | 1 < p.1}) {σ : ℝ} (hσ : 1 < σ) :
    Continuous fun t : ℝ => η (P (σ, t)) :=
  hP.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun _ => hσ

lemma saQZ_crd_int {g : ℝ → E} (hg : Continuous g) (k : Fin (Module.finrank ℝ E)) :
    crd k (∫ t in Ioc (0 : ℝ) 1, g t) = ∫ t in Ioc (0 : ℝ) 1, crd k (g t) :=
  ((LinearMap.toContinuousLinearMap (crd k)).integral_comp_comm
    (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).symm

lemma saQZ_int_sub_const {g : ℝ → ℝ} (hg : Continuous g) (c : ℝ) :
    ∫ t in Ioc (0 : ℝ) 1, (g t - c) = (∫ t in Ioc (0 : ℝ) 1, g t) - c := by
  rw [integral_sub (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self), setIntegral_const]
  simp

/-- The reflected and rotated circle integral of a `1`-periodic function. -/
lemma saQZ_int_refl {g : ℝ → ℝ} (hp : Periodic g 1) (ϑ : ℝ) :
    ∫ t in Ioc (0 : ℝ) 1, g (-(t - ϑ)) = ∫ t in Ioc (0 : ℝ) 1, g (-t) := by
  rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
  have e : (fun t => g (-(t - ϑ))) = fun t => g (ϑ - t) := funext fun t => by rw [neg_sub]
  rw [e, intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_comp_neg]
  have := hp.intervalIntegral_add_eq (ϑ - 1) (-1)
  rw [sub_add_cancel, neg_add_cancel] at this
  rw [sub_zero, neg_zero, this]

/-- **The circle average of `r⁺` at `R/2`**: `[r⁺]_{R/2} = ∫₀¹ η(σ_x(R/2, t)) dt - η(x)`. -/
lemma saQZ_trH_glWP (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1) {v : (blocks A δ h0 hmono) 0}
    {η : Section E twoSpheres} (hr : IsRep η v)
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1}) {R : ℝ} (hR : 6 ≤ R)
    (k : Fin (Module.finrank ℝ E)) :
    trH (hm3 0) (R / 2) (glWP δ h0 hmono (glNodeX A) 0 k v) =
      (∫ t in Ioc (0 : ℝ) 1, crd k (η (PX (R / 2 + 1, t)))) - crd k (η nodeU_x) := by
  have hst : st (R / 2) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hc := (crd k).continuous_of_finiteDimensional.comp
    (saQZ_cont hX (σ := R / 2 + 1) (by linarith))
  have hg : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => η (PX (x.1 + 1, x.2)))
      {p | R / 2 - 3 < p.1 ∧ p.1 < R / 2 + 3} := by
    refine hX.comp (f := fun x : ℝ × ℝ => (x.1 + 1, x.2))
      ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
      fun x hx => by change 1 < x.1 + 1; linarith [hx.1]
  rw [saQZ_trH_eval (hm3 0) (R / 2) _ (saQM_glWP hA h1 hr k)
    ((Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn.mul
      (((LinearMap.toContinuousLinearMap (crd k)).contDiff.comp_contDiffOn hg).sub
        contDiffOn_const))
    (fun s t => by
      simp only
      rw [show t + 1 = t + ((1 : ℤ) : ℝ) by simp, saQZ_PX_int])]
  simp only [hst, one_mul]
  exact saQZ_int_sub_const hc _

/-- **The circle average of `τr⁻` at `R/2`**: `[τr⁻]_{R/2} = ∫₀¹ η(σ_y(-R/2, t)) dt - η(x)`. -/
lemma saQZ_trH_glWN (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1) {v : (blocks A δ h0 hmono) 0}
    {η : Section E twoSpheres} (hr : IsRep η v) (hm : IsMatchingSection twoSpheres η)
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) {R : ℝ} (hR : 6 ≤ R) (ϑ : ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    trH (hm3 0) (R / 2) (glWN δ h0 hmono R ϑ (glNodeY A) 0 k v) =
      (∫ t in Ioc (0 : ℝ) 1, crd k (η (PY (R / 2 + 1, -t)))) - crd k (η nodeU_x) := by
  have hst : st (R - R / 2) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have he : -(R / 2 - R) + 1 = R / 2 + 1 := by ring
  have hc := (crd k).continuous_of_finiteDimensional.comp
    (saQZ_cont hY (σ := R / 2 + 1) (by linarith))
  have hc' : Continuous fun t : ℝ => crd k (η (PY (R / 2 + 1, -(t - ϑ)))) :=
    hc.comp (continuous_id.sub continuous_const).neg
  have hg : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => η (PY (-(x.1 - R) + 1, -(x.2 - ϑ))))
      {p | R / 2 - 3 < p.1 ∧ p.1 < R / 2 + 3} := by
    refine hY.comp (f := fun x : ℝ × ℝ => (-(x.1 - R) + 1, -(x.2 - ϑ)))
      (((contDiff_fst.sub contDiff_const).neg.add contDiff_const).prodMk
        (contDiff_snd.sub contDiff_const).neg).contDiffOn
      fun x hx => by change 1 < -(x.1 - R) + 1; linarith [hx.2]
  rw [saQZ_trH_eval (hm3 0) (R / 2) _ (saQM_glWN hA h1 hr hm R ϑ k)
    ((Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_fst)).contDiffOn.mul
      (((LinearMap.toContinuousLinearMap (crd k)).contDiff.comp_contDiffOn hg).sub
        contDiffOn_const))
    (fun s t => by
      simp only
      rw [show -(t + 1 - ϑ) = -(t - ϑ) + ((-1 : ℤ) : ℝ) by push_cast; ring, saQZ_PY_int])]
  simp only [hst, he, one_mul]
  rw [saQZ_int_sub_const hc' _,
    saQZ_int_refl (g := fun t => crd k (η (PY (R / 2 + 1, t))))
      (fun t => by simp only; rw [show t + 1 = t + ((1 : ℤ) : ℝ) by simp, saQZ_PY_int]) ϑ]

/-- **The average `av_a(η)` in the coordinates of the necks**: `av_a(η)` is
`½(∫₀¹ η(σ_x(R/2, t)) dt + ∫₀¹ η(σ_y(-R/2, t)) dt)`. -/
lemma saQZ_crd_av {η : twoSpheres.S → E}
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) {R : ℝ} (hR : 0 < R)
    (k : Fin (Module.finrank ℝ E)) :
    crd k (av R (nodeU_pair nodeU_stdDisks η)) =
      (1 / 2 : ℝ) * ((∫ t in Ioc (0 : ℝ) 1, crd k (η (PX (R / 2 + 1, t)))) +
        ∫ t in Ioc (0 : ℝ) 1, crd k (η (PY (R / 2 + 1, -t)))) := by
  have cX := saQZ_cont hX (σ := R / 2 + 1) (by linarith)
  have cY : Continuous fun t : ℝ => η (PY (R / 2 + 1, -t)) :=
    (saQZ_cont hY (σ := R / 2 + 1) (by linarith)).comp continuous_neg
  have eP : circ (extP (nodeU_pair nodeU_stdDisks η).1) (R / 2) =
      ∫ t in Ioc (0 : ℝ) 1, η (PX (R / 2 + 1, t)) := by
    rw [circ, ← UnitAddCircle.integral_preimage 0, zero_add]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change extP (η ∘ nodeU_stdDisks.σx) (R / 2, (t : S1)) = _
    rw [extP_of_nonneg _ (by linarith), Function.comp_apply, saU_σx]
  have eN : circ (extN (nodeU_pair nodeU_stdDisks η).2) (-(R / 2)) =
      ∫ t in Ioc (0 : ℝ) 1, η (PY (R / 2 + 1, -t)) := by
    rw [circ, ← UnitAddCircle.integral_preimage 0, zero_add]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change extN (η ∘ nodeU_stdDisks.σy) (-(R / 2), (t : S1)) = _
    rw [extN_of_nonpos _ (by linarith), Function.comp_apply, saU_σy, neg_neg]
  rw [av, eP, eN, map_smul, map_add, smul_eq_mul, saQZ_crd_int cX, saQZ_crd_int cY]

/-- **`η(x) + c' = av_a(η)`**: for the standard neck charts with `s₀ⱼ = 1` and a section `η`
with matching values represented by `v`, smooth on the punctured discs, in every coordinate the
constant `c' = glC` of the filled anti-glued operator satisfies `η(x) + c' = av_a(η)`. -/
theorem saQZ_glC (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1) {v : (blocks A δ h0 hmono) 0}
    {η : Section E twoSpheres} (hr : IsRep η v) (hm : IsMatchingSection twoSpheres η)
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) {R : ℝ} (hR : 6 ≤ R) (ϑ : ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    crd k (η nodeU_x) + glC δ h0 hmono R ϑ (glNodeX A) (glNodeY A) 0 k v =
      crd k (av R (nodeU_pair nodeU_stdDisks η)) := by
  have eC : glC δ h0 hmono R ϑ (glNodeX A) (glNodeY A) 0 k v =
      (1 / 2 : ℝ) * (trH (hm3 0) (R / 2) (glWP δ h0 hmono (glNodeX A) 0 k v) +
        trH (hm3 0) (R / 2) (glWN δ h0 hmono R ϑ (glNodeY A) 0 k v)) := rfl
  rw [eC, saQZ_trH_glWP hA h1 hr hX hR k, saQZ_trH_glWN hA h1 hr hm hY hR ϑ k,
    saQZ_crd_av hX hY (by linarith) k]
  ring

end Blocks

/-! ## 3. The anti-glued function `⊖_a η` -/

section Anti

/-- `⊖_a η = ⊖̂_a η - (2β_a - 1) av_a(η)` in the coordinates `(s, t) ∈ ℝ²`. -/
def saQZ_anti (β : ℝ → ℝ) (R ϑ : ℝ) (η : twoSpheres.S → E) : ℝ × ℝ → E := fun x =>
  saQV_ah β R ϑ η x - (2 * βa β R x.1 - 1) • av R (nodeU_pair nodeU_stdDisks η)

/-- On `[0, R] × S¹`, `saQZ_anti` is the anti-glued map `⊖_a η` of the memoir. -/
lemma saQZ_anti_eq {β : ℝ → ℝ} {R : ℝ} (ϑ : ℝ) (η : twoSpheres.S → E) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) R) (t : ℝ) :
    anti β R ϑ (nodeU_pair nodeU_stdDisks η) (s, (t : S1)) = saQZ_anti β R ϑ η (s, t) := by
  rw [anti_eq, saQV_antiHat_eq ϑ η hs t]
  rfl

lemma saQZ_fderiv_anti {β : ℝ → ℝ} (hβ : IsCutoff β) {R ϑ : ℝ} {η : twoSpheres.S → E}
    {y : ℝ × ℝ} (hd : DifferentiableAt ℝ (saQV_ah β R ϑ η) y) (w : ℝ × ℝ) :
    fderiv ℝ (saQZ_anti β R ϑ η) y w = fderiv ℝ (saQV_ah β R ϑ η) y w -
      (2 * dβa β R y.1 * w.1) • av R (nodeU_pair nodeU_stdDisks η) := by
  have hc : HasDerivAt (fun s => 2 * βa β R s - 1) (2 * dβa β R y.1) y.1 :=
    ((((contDiff_βa hβ).differentiable (by simp)) y.1).hasDerivAt.const_mul 2).sub_const 1
  have hg := (hc.hasFDerivAt.comp y hasFDerivAt_fst).smul_const
    (av R (nodeU_pair nodeU_stdDisks η))
  have hF : HasFDerivAt (saQZ_anti β R ϑ η) _ y := hd.hasFDerivAt.sub hg
  rw [hF.fderiv]
  simp only [_root_.sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  rw [mul_comm w.1]

end Anti

/-! ## 4. The second equation (4.18) with the average -/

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

/-- **The second equation (4.18) on `(0, R) × S¹` with `av_a`**: under the hypotheses of
`saQY_anti_neck_full`, almost everywhere on `(0, R) × S¹`, in every coordinate,
`⊖̂_a f̃(a, η) = (∂_s + J(q) ∂_t) ⊖̂_a η - 2β_a' av_a(η)`. -/
theorem saQZ_anti_neck_av (h1 : ∀ j, A.s0 j = 1) (hND : N.D = saQExt J q) (x : OQ)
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
          2 * dβa stdCutoff (glLength a) y.1 *
            crd k (av (glLength a) (nodeU_pair nodeU_stdDisks η)) := by
  have hR : 6 ≤ glLength a := by
    have ha2 : ‖a‖ < saA2 hG := by
      rw [← hxa]; exact mem_saBU_of_mem_saO N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG x.1.2
    have := saA1_len hG ha (ha2.trans_le (saA2_le_a1 hG))
    linarith [saSig_nonneg hG]
  rw [← saQZ_glC hA h1 hr hm hX hY hR (glTwist a) k]
  exact saQY_anti_neck_full N hsm G δ h0 hmono hA hδ hδ0 hG J q h1 hND x hxa ha hxv hs hr hm hX
    hY k

/-- **The second equation (4.18) on `(0, R) × S¹`**: under the hypotheses of
`saQY_anti_neck_full`, almost everywhere on `(0, R) × S¹`, in every coordinate,
`⊖̂_a f̃(a, η) = (∂_s + J(q) ∂_t) ⊖_a η`, with classical derivatives of
`⊖_a η = ⊖̂_a η - (2β_a - 1) av_a(η)` (`saQZ_anti`, `saQZ_anti_eq`). -/
theorem saQZ_anti_full (h1 : ∀ j, A.s0 j = 1) (hND : N.D = saQExt J q) (x : OQ)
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
        crd k (fderiv ℝ (saQZ_anti stdCutoff (glLength a) (glTwist a) η) y (1, 0) +
          qJMat J q q (fderiv ℝ (saQZ_anti stdCutoff (glLength a) (glTwist a) η) y (0, 1))) := by
  have hah := saQV_ah_contDiffOn isCutoff_stdCutoff (glLength a) (glTwist a) hX hY
  filter_upwards [saQZ_anti_neck_av N hsm G δ h0 hmono hA hδ hδ0 hG J q h1 hND x hxa ha hxv hs
    hr hm hX hY k] with y hy hyI
  rw [hy hyI]
  have hyO : y ∈ {x : ℝ × ℝ | x.1 ∈ Ioo 0 (glLength a)} := hyI
  have hd : DifferentiableAt ℝ (saQV_ah stdCutoff (glLength a) (glTwist a) η) y :=
    (hah.contDiffAt (((isOpen_Ioo).preimage continuous_fst).mem_nhds hyO)).differentiableAt
      (by simp)
  rw [saQZ_fderiv_anti isCutoff_stdCutoff hd, saQZ_fderiv_anti isCutoff_stdCutoff hd]
  simp only [mul_one, mul_zero, zero_smul, sub_zero, map_add, map_sub, map_smul, smul_eq_mul]
  ring

end EndStrip

end GWMemoir
