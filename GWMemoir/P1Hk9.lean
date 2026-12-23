import GWMemoir.P1Hk8

/-!
# The glued maps of a twisted one-node chart on the standard sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17
(pp. 69–75), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1Hk8`.

At a point `x = (a, η)`, `a ≠ 0`, of a twisted one-node chart the stable map, read on the sphere
with the marked points `e₀, e₁, e₂`, is `V_x(y) = M_{B(a, y)}(T_x(y))`, with the glued map `T_x`
of the untwisted chart and the twist `B` of `GWMemoir.P1Hk7`.

* `p1hk9V`: the map `V_x`; `p1hk9_continuous`; `p1hk9_Ys`: `V_x(y*(a)) = M_{T(e₁)}(e₁)`;
* **`p1hk9_rep`**: the object at `x` is represented at a smooth centre by `V_x`;
* **`p1hk9_inj`**: `dV_x` is injective at `y*(a)`;
* `p1hk9_Ys_unique`: `T_x(y) = e₁` only at `y = y*(a)`, hence **`p1hk9_param_eq`**: the glued map
  `T_x` determines `a`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- `y*(a)` determines `a`. -/
lemma p1hk9_Ys_injective (s : Fin 3) {a a' : ℂ} (ha : a ∈ t4kΛ) (ha' : a' ∈ t4kΛ)
    (h : p1nsiYs s a = p1nsiYs s a') : a = a' := by
  have h1 : p1nsK a = p1nsK a' := by
    rw [← (p1nsiLs_Ys s ha).2, ← (p1nsiLs_Ys s ha').2, h]
  have h2 := congrArg nodeU_chart h1
  rw [p1nsi_chi_K, p1nsi_chi_K, p1tv_lam_eq ha.1, p1tv_lam_eq ha'.1] at h2
  exact nodeSa_kappa_c_injective ha.1 ha.2 ha'.1 ha'.2 h2

section Chart

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {hβ : IsCutoff stdCutoff}
  {D : P1hfDat}

variable (hA δ h0 hmono hD) in
/-- **The map of a point of the chart on the standard sphere.** -/
def p1hk9V (T : P1hdTw twoSpheres) (s : Fin 3)
    (x : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0) (y : S2) : S2 :=
  p1Mob (p1hk7B T s x.1 y) (p1g14Tx p1Std hA δ h0 hmono hD s x y)

lemma p1hk9_mem (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) (ha0 : x.1.1 ≠ 0) :
    x.1.1 ∈ p1hk7L D.s := ⟨p1ns_mem_t4kΛ (p1hfOld x) ha0, p1hf_a_lt x⟩

variable (h : P1hfOK hA δ h0 hmono hD D)

include h in
/-- The flat discs and the thin necks of a chart. -/
lemma p1hk9_flat : ∃ ρ : ℝ, ρ < 1 ∧ P1hfFlat D.A ρ ∧
    ∀ a : ℂ, a ≠ 0 → ‖a‖ < D.s → Real.exp (-Real.pi * glLength a) ≤ ρ := by
  obtain ⟨κ, e, ε, H⟩ := h
  refine ⟨p1hfRho D.s₁, ?_, H.flat, fun a ha0 ha => p1hf_thin (H.thin a ha0 ha)⟩
  rw [p1hfRho, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos, H.len]

include h in
theorem p1hk9_tw : P1hkTw (p1hk7B D.A D.lab) (p1hk7L D.s) := by
  obtain ⟨ρ, -, h1, h2⟩ := p1hk9_flat h
  exact p1hk7_tw h1 h2 _

include h in
theorem p1hk9_twInv : P1hkTw (p1hk7Bi D.A D.lab) (p1hk7L D.s) := by
  obtain ⟨ρ, -, h1, h2⟩ := p1hk9_flat h
  exact p1hk7_twInv h1 h2 _

include h in
theorem p1hk9_continuous {x : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0}
    (hx : x.1 ∈ p1hk7L D.s) : Continuous (p1hk9V hA δ h0 hmono hD D.A D.lab x) := by
  have h1 := (p1hk7_B_smooth (p1hk9_tw h) hx).continuous
  exact contMDiff_p1Mob.continuous.comp (f := fun y : S2 =>
    ((p1hk7B D.A D.lab x.1 y, p1g14Tx p1Std hA δ h0 hmono hD D.lab x y) : p1Conf3 × S2))
    (h1.prodMk (p1g14_continuous_Tx (c := p1Std) D.lab hx.1))

variable (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) (ha0 : x.1.1 ≠ 0)

include ha0 in
/-- **`V_x(y*(a)) = M_{T(e₁)}(e₁)`.** -/
theorem p1hk9_Ys : p1hk9V hA δ h0 hmono hD D.A D.lab x.1 (p1nsiYs D.lab x.1.1) =
    p1Mob (D.A.c (Sum.inl (pt 1))) (pt 1) := by
  have h1 := p1g26_Tx_Ys (c := p1Std) D.lab (p1hfOld x) ha0
  rw [p1hfOld_val] at h1
  have ha : x.1.1 ∈ t4kΛ := p1ns_mem_t4kΛ (p1hfOld x) ha0
  rw [p1hk9V, h1, p1hk7_B_Ys D.lab ha, p1Mob_std]

/-- `V_x` and the map of the chart: `V_x(M_{W(a)}⁻¹(z))` is the map of the object at `z`. -/
lemma p1hk9_V_inv (z : S2) :
    p1hk9V hA δ h0 hmono hD D.A D.lab x.1 (p1MobInv (p1nstWx D.lab (p1hfOld x) ha0) z) =
      p1hfMapSa D.A stdCutoff x.1.1 (p1NEta hA δ h0 hmono hD x.1.2) z := by
  have haΛ : x.1.1 ∈ t4kΛ := p1ns_mem_t4kΛ (p1hfOld x) ha0
  set W := p1nstWx D.lab (p1hfOld x) ha0 with hWdef
  have hT := p1g14_Tx_eq (c := p1Std) D.lab (p1hfOld x) ha0 (p1MobInv W z)
  rw [← hWdef, p1Mob_p1MobInv, p1hfOld_val] at hT
  have hΘ : p1nsTh D.lab x.1.1 (p1MobInv W z) = nodeSa_mobInv (nodeSa_c x.1.1) z := by
    rw [p1nsTh_eq D.lab haΛ]
    exact congrArg _ (p1Mob_p1MobInv W z)
  rw [p1hk9V, hT, p1hk7B, hΘ, p1hf_mapSa_eq]
  rfl

include ha0 in
/-- **The object of the chart at `x` is represented at a smooth centre by `V_x`.** -/
theorem p1hk9_rep {C : P1ggCentre} {R : ℝ} {z : p1ggcO C.W R}
    (hh : ∀ y, p1hk9V hA δ h0 hmono hD D.A D.lab x.1 y ∈ ncM_hemi (C.u y))
    (hc : IsContSection (X := sphere3) C.u (p1g6Eta C.u (p1hk9V hA δ h0 hmono hD D.A D.lab x.1)))
    (hr : IsRep (p1g6Eta C.u (p1hk9V hA δ h0 hmono hD D.A D.lab x.1)) (C.blk z)) :
    p1ggcRep C R (p1hfObj h x) z := by
  have hW := p1Pt_p1nstW D.lab ha0 (p1nst_half hA δ h0 hmono hD hG hσ hδ0 hβ (p1hfOld x))
  rw [p1hfObj_of_ne h x ha0]
  refine ⟨⟨_, hc, hr⟩, p1nstDomIso (w := nodeSa_marked x.1.1 ∘ p1NLab D.lab) _ hW,
    fun η hc' hr' x' => ?_⟩
  have e : η = p1g6Eta C.u (p1hk9V hA δ h0 hmono hD D.A D.lab x.1) :=
    p1n_rep_unique C.δ C.h0 C.hmono C.hu.continuous C.A hc' hr' hc hr
  rw [e]
  refine (p1g6_ex_eta hh _).trans ?_
  exact p1hk9_V_inv x ha0 x'

include h ha0 in
/-- **The derivative of `V_x` at `y*(a)` is injective.** -/
theorem p1hk9_inj (h1 : ∀ j, A.s0 j = 1) :
    Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1hk9V hA δ h0 hmono hD D.A D.lab x.1)
      (p1nsiYs D.lab x.1.1)) := by
  have ha : x.1.1 ∈ t4kΛ := p1ns_mem_t4kΛ (p1hfOld x) ha0
  obtain ⟨ρ, hρ1, hfl, hth⟩ := p1hk9_flat h
  have hρa := hth x.1.1 ha0 (p1hf_a_lt x)
  set Θ := p1nsTh D.lab x.1.1
  set U := p1hk1U hA δ h0 hmono hD (fun y => D.A.c (Sum.inl y)) x.1.2
  set y₀ := p1nsiYs D.lab x.1.1
  have hΘ : Θ y₀ = pt 1 := p1nsTh_Ys D.lab ha
  have hUd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) U (Θ y₀) := by
    rw [hΘ]
    exact p1hk2_mdiff hA δ h0 hmono hD hG h1 (p1hf_smooth_inl D.A) x.1.2
      fun h => absurd (pt_injective h) (by decide)
  have hΘd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ y₀ := Θ.contMDiff.mdifferentiableAt (by simp)
  have hev : p1hk9V hA δ h0 hmono hD D.A D.lab x.1 =ᶠ[𝓝 y₀] (U ∘ Θ) := by
    have hc : ContinuousAt (fun y => p1nsHt (Θ y)) y₀ :=
      p1g26_continuous_Ht.continuousAt.comp Θ.continuous.continuousAt
    have hlt : p1nsHt (Θ y₀) < 4 / 5 := by rw [hΘ, p1nsHt_pt1]; norm_num
    have hfar : Θ y₀ = -pt 2 ∨ ρ < ‖nodeU_chart (Θ y₀)‖ := by
      right; rw [hΘ, nodeU_chart_pt1, Complex.norm_I]; exact hρ1
    filter_upwards [hc.preimage_mem_nhds (Iio_mem_nhds hlt),
      Θ.continuous.continuousAt.preimage_mem_nhds ((p1hf_isOpen_far ρ).mem_nhds hfar)] with y hy hy2
    have e1 := p1g26_Tx_local (c := p1Std) D.lab (p1hfOld x) ha0 (le_of_lt hy)
    rw [p1hfOld_val, p1Mob_std] at e1
    have e2 : p1hk7B D.A D.lab x.1.1 y = D.A.c (Sum.inl (Θ y)) :=
      p1hk7_B_main hfl hρa D.lab (hy2.imp id fun k => ((p1hf_c_div_lt hρa).trans k).le)
    rw [p1hk9V, e1, e2]
    rfl
  rw [hev.mfderiv_eq, mfderiv_comp y₀ hUd hΘd]
  have hUi : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) U (Θ y₀)) := by
    rw [hΘ]; exact h.nondeg hG h1 (p1hf_norm_lt x)
  exact hUi.comp (p1g26_mfderiv_diffeo_inj Θ y₀)

end Chart

/-! ## 2. The glued map determines the parameter -/

section Old

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {hβ : IsCutoff stdCutoff}
  {c : p1Conf3} {r : ℝ} (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r)
  (hS : P1NPSig hA δ h0 hmono hD r) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)

include h hS in
/-- `T_x(y) = M_c(e₁)` only at `y = y*(a)`. -/
theorem p1hk9_Ys_unique (ha0 : x.1.1 ≠ 0) {y : S2}
    (hy : p1g14Tx c hA δ h0 hmono hD s x.1 y = p1Mob c (pt 1)) : y = p1nsiYs s x.1.1 := by
  rw [p1g14_Tx_eq s x ha0, p1Mob_eval] at hy
  have h1 := p1np_sigSa h hS x ha0 _ hy
  rw [p1nsiYs, p1nsW_eq s (p1ns_mem_t4kΛ x ha0), ← h1, p1MobInv_p1Mob]

include h hS in
/-- **The glued map determines the parameter**: if `T_x(y*(a')) = M_c(e₁)`, then `a' = a`. -/
theorem p1hk9_param_eq (ha0 : x.1.1 ≠ 0) {a' : ℂ} (ha' : a' ∈ t4kΛ)
    (hy : p1g14Tx c hA δ h0 hmono hD s x.1 (p1nsiYs s a') = p1Mob c (pt 1)) : a' = x.1.1 :=
  p1hk9_Ys_injective s ha' (p1ns_mem_t4kΛ x ha0) (p1hk9_Ys_unique s h hS x ha0 hy)

end Old

end GWMemoir
