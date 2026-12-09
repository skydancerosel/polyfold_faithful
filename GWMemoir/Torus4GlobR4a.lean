import GWMemoir.Torus4GlobR3

/-!
# The Möbius maps of `14 | 23` as a smooth family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and §3.3, for the relabelling `14 | 23` of `GWMemoir.Torus4GlobS2`.

A Möbius map `z ↦ (p z + q)/(r z + t)` of `S²` whose coefficients depend smoothly on a parameter
`κ ∈ ℂ` is jointly smooth in `(κ, y) ∈ ℂ × S²` wherever `r ≠ 0` and `pt - qr ≠ 0`: in the
holomorphic charts `χ = σ₋₁`, `σ₁` it reads as a rational function of `(κ, z)`
(`t4r4_contMDiffAt_of_chart`, **`t4r4_mob_contMDiffAt`**).

* `t4r4_N1`, `t4r4_N2`: the families `κ ↦ M_{2, κ}⁻¹` and `κ' ↦ M_{2, 1 - κ'}` of `T4rMob2Sc`, as
  Möbius maps with coefficients `(-κ, 0, -1, 1 - κ)` and `(κ', 0, 1, κ' - 1)`
  (`t4r4_N1_apply`, `t4r4_N2_apply`), and their joint smoothness on `Λ₀ × S²`
  (`t4r4_N1_contMDiffAt`, `t4r4_N2_contMDiffAt`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. Charts with a parameter -/

section ParChart

variable {s s' : ℝ} (hs : s ^ 2 = 1) (hs' : s' ^ 2 = 1)

lemma t4r4_ev {κ₀ : ℂ} {y : S2} (hy : y ∈ (holChart s hs).source) {V : Set (ℂ × ℂ)}
    (hV : IsOpen V) (h : (κ₀, holChart s hs y) ∈ V) :
    ∀ᶠ q : ℂ × S2 in 𝓝 (κ₀, y), q.2 ∈ (holChart s hs).source ∧ (q.1, holChart s hs q.2) ∈ V := by
  have hc : ContinuousAt (fun q : ℂ × S2 => (q.1, holChart s hs q.2)) (κ₀, y) :=
    continuousAt_fst.prodMk (((holChart s hs).continuousAt hy).comp continuousAt_snd)
  filter_upwards [continuousAt_snd.preimage_mem_nhds ((holChart s hs).open_source.mem_nhds hy),
    hc.preimage_mem_nhds (hV.mem_nhds h)] with q h1 h2
  exact ⟨h1, h2⟩

/-- **A map of `ℂ × S²` which reads, in the charts `σ_s`, `σ_{s'}`, as a smooth function of
`(κ, z)` is smooth.** -/
theorem t4r4_contMDiffAt_of_chart {f : ℂ × S2 → S2} {κ₀ : ℂ} {y : S2} {g : ℂ × ℂ → ℂ}
    (hy : y ∈ (holChart s hs).source) (hg : ContDiffAt ℝ ∞ g (κ₀, holChart s hs y))
    (hf : f =ᶠ[𝓝 (κ₀, y)] fun q => (holChart s' hs').symm (g (q.1, holChart s hs q.2))) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ f (κ₀, y) := by
  have h1 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun q : ℂ × S2 => (q.1, holChart s hs q.2)) (κ₀, y) :=
    contMDiffAt_fst.prodMk_space ((contMDiffAt_holChart s hs hy).comp (κ₀, y) contMDiffAt_snd)
  have h2 := ContDiffAt.comp_contMDiffAt (f := fun q : ℂ × S2 => (q.1, holChart s hs q.2)) hg h1
  have h3 := (contMDiff_holChart_symm s' hs').contMDiffAt.comp (κ₀, y) h2
  exact h3.congr_of_eventuallyEq hf

end ParChart

/-! ## 2. Möbius maps with a parameter -/

section Mob

lemma t4r4_case_inf {p q r t : ℂ} {y : S2} (h2 : y ≠ pt 2)
    (hζ : r + t * sig y ≠ 0) :
    nodeSaMfd_mob p q r t y = nodeU_chart.symm ((p + q * sig y) / (r + t * sig y)) := by
  by_cases hy : y = -pt 2
  · subst hy
    rw [nodeSaMfd_mob_neg, nodeSa_sig_neg_pt2]
    simp
  · have hz0 : nodeU_chart y ≠ 0 := fun h => h2 ((nodeSa_chi_eq_zero_iff hy).1 h)
    have hsg : sig y = (nodeU_chart y)⁻¹ := nodeSa_sig_eq_inv hy h2
    rw [hsg] at hζ
    have hzt : nodeU_chart y ≠ -t / r := by
      intro h
      apply hζ
      have ht : t ≠ 0 := by
        rintro rfl; apply hz0; rw [h]; simp
      rw [h]; field_simp; ring
    rw [nodeSaMfd_mob_of hy hzt, hsg]
    congr 1
    unfold nodeSaMfd_F
    field_simp

lemma t4r4_case_pole {p q r t : ℂ} (hr : r ≠ 0) {y : S2} (hy : y ≠ -pt 2)
    (hz : p * nodeU_chart y + q ≠ 0) :
    nodeSaMfd_mob p q r t y =
      sig.symm ((r * nodeU_chart y + t) / (p * nodeU_chart y + q)) := by
  by_cases hzt : nodeU_chart y = -t / r
  · rw [nodeSaMfd_mob_pole hy hzt, hzt]
    have : r * (-t / r) + t = 0 := by field_simp; ring
    rw [this, zero_div, nodeSa_sig_symm_zero]
  · have hden : r * nodeU_chart y + t ≠ 0 := by
      intro h; apply hzt; field_simp; linear_combination h
    rw [nodeSaMfd_mob_of hy hzt, ← nodeSa_chi_symm_inv (div_ne_zero hden hz)]
    congr 1
    unfold nodeSaMfd_F
    rw [inv_div]

variable {P Q R T : ℂ → ℂ}

lemma t4r4_cd_div {f g : ℂ × ℂ → ℂ} {x : ℂ × ℂ} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (h : g x ≠ 0) : ContDiffAt ℝ ∞ (fun w => f w / g w) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

/-- **A Möbius map with smooth coefficients is jointly smooth** in `(κ, y) ∈ ℂ × S²` where
`r(κ) ≠ 0` and `p(κ) t(κ) - q(κ) r(κ) ≠ 0`. -/
theorem t4r4_mob_contMDiffAt (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (hR : ContDiff ℝ ∞ R)
    (hT : ContDiff ℝ ∞ T) {κ₀ : ℂ} (hr : R κ₀ ≠ 0)
    (hd : P κ₀ * T κ₀ - Q κ₀ * R κ₀ ≠ 0) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : ℂ × S2 => nodeSaMfd_mob (P q.1) (Q q.1) (R q.1) (T q.1) q.2) (κ₀, y) := by
  have hm1 : ((-1 : ℝ)) ^ 2 = 1 := by norm_num
  have hp1 : ((1 : ℝ)) ^ 2 = 1 := by norm_num
  have cP : ContDiff ℝ ∞ fun w : ℂ × ℂ => P w.1 := hP.comp contDiff_fst
  have cQ : ContDiff ℝ ∞ fun w : ℂ × ℂ => Q w.1 := hQ.comp contDiff_fst
  have cR : ContDiff ℝ ∞ fun w : ℂ × ℂ => R w.1 := hR.comp contDiff_fst
  have cT : ContDiff ℝ ∞ fun w : ℂ × ℂ => T w.1 := hT.comp contDiff_fst
  have cZ : ContDiff ℝ ∞ fun w : ℂ × ℂ => w.2 := contDiff_snd
  have hRo : IsOpen {w : ℂ × ℂ | R w.1 ≠ 0} := isOpen_ne_fun cR.continuous continuous_const
  by_cases hy : y = -pt 2
  · -- near `∞`: from `σ₁` to `χ`
    subst hy
    have hys : (-pt 2 : S2) ∈ sig.source := (mem_sig_source_iff _).2 nodeSa_pt2_ne_neg.symm
    have hV : IsOpen {w : ℂ × ℂ | R w.1 + T w.1 * w.2 ≠ 0 ∧ R w.1 ≠ 0} :=
      (isOpen_ne_fun (cR.add (cT.mul cZ)).continuous continuous_const).inter hRo
    have h0 : (κ₀, sig (-pt 2)) ∈ {w : ℂ × ℂ | R w.1 + T w.1 * w.2 ≠ 0 ∧ R w.1 ≠ 0} := by
      refine ⟨?_, hr⟩
      change R κ₀ + T κ₀ * sig (-pt 2) ≠ 0
      rw [nodeSa_sig_neg_pt2, mul_zero, add_zero]; exact hr
    refine t4r4_contMDiffAt_of_chart hp1 hm1
      (g := fun w : ℂ × ℂ => (P w.1 + Q w.1 * w.2) / (R w.1 + T w.1 * w.2)) hys
      (t4r4_cd_div (cP.add (cQ.mul cZ)).contDiffAt (cR.add (cT.mul cZ)).contDiffAt h0.1) ?_
    filter_upwards [t4r4_ev hp1 hys hV h0] with q hq
    exact t4r4_case_inf ((mem_sig_source_iff _).1 hq.1) hq.2.1
  by_cases hyt : nodeU_chart y = -T κ₀ / R κ₀
  · -- near the pole: from `χ` to `σ₁`
    have hys : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
    have hV : IsOpen {w : ℂ × ℂ | P w.1 * w.2 + Q w.1 ≠ 0 ∧ R w.1 ≠ 0} :=
      (isOpen_ne_fun ((cP.mul cZ).add cQ).continuous continuous_const).inter hRo
    have h0 : (κ₀, nodeU_chart y) ∈ {w : ℂ × ℂ | P w.1 * w.2 + Q w.1 ≠ 0 ∧ R w.1 ≠ 0} := by
      refine ⟨?_, hr⟩
      change P κ₀ * nodeU_chart y + Q κ₀ ≠ 0
      rw [hyt]
      intro h; apply hd
      field_simp at h
      linear_combination -h
    refine t4r4_contMDiffAt_of_chart hm1 hp1
      (g := fun w : ℂ × ℂ => (R w.1 * w.2 + T w.1) / (P w.1 * w.2 + Q w.1)) hys
      (t4r4_cd_div ((cR.mul cZ).add cT).contDiffAt ((cP.mul cZ).add cQ).contDiffAt h0.1) ?_
    filter_upwards [t4r4_ev hm1 hys hV h0] with q ⟨h2, hz, hrq⟩
    exact t4r4_case_pole hrq ((nodeSa_mem_chi_source_iff _).1 h2) hz
  · -- away from `∞` and the pole: `χ → χ`
    have hys : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
    have hV : IsOpen {w : ℂ × ℂ | R w.1 * w.2 + T w.1 ≠ 0 ∧ R w.1 ≠ 0} :=
      (isOpen_ne_fun ((cR.mul cZ).add cT).continuous continuous_const).inter hRo
    have h0 : (κ₀, nodeU_chart y) ∈ {w : ℂ × ℂ | R w.1 * w.2 + T w.1 ≠ 0 ∧ R w.1 ≠ 0} := by
      refine ⟨?_, hr⟩
      change R κ₀ * nodeU_chart y + T κ₀ ≠ 0
      intro h; apply hyt; field_simp; linear_combination h
    refine t4r4_contMDiffAt_of_chart hm1 hm1
      (g := fun w : ℂ × ℂ => (P w.1 * w.2 + Q w.1) / (R w.1 * w.2 + T w.1)) hys
      (t4r4_cd_div ((cP.mul cZ).add cQ).contDiffAt ((cR.mul cZ).add cT).contDiffAt h0.1) ?_
    filter_upwards [t4r4_ev hm1 hys hV h0] with q ⟨h2, hz, hrq⟩
    have hzt : nodeU_chart q.2 ≠ -T q.1 / R q.1 := by
      intro h; apply hz; rw [h]; field_simp; ring
    exact nodeSaMfd_mob_of ((nodeSa_mem_chi_source_iff _).1 h2) hzt

end Mob

/-! ## 3. The two families of `T4rMob2Sc` -/

section Fam

/-- `κ ↦ M_{2, κ}⁻¹ = (z ↦ κ z / (z - 1 + κ))`. -/
def t4r4_N1 (κ : torus4ΛStd) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ := (t4gMob2 κ).symm

/-- `κ' ↦ M_{2, 1 - κ'}`. -/
def t4r4_N2 (κ' : torus4ΛStd) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ := t4gMob2 (t4gMsΛ 2 κ')

lemma t4r4_N1_apply (κ : torus4ΛStd) (y : S2) :
    t4r4_N1 κ y = nodeSaMfd_mob (-(κ : ℂ)) (-0) (-1) (1 - (κ : ℂ)) y := by
  unfold t4r4_N1 t4gMob2 nodeProp24_mobD
  rw [dif_neg one_ne_zero]
  rfl

lemma t4r4_N2_apply (κ : torus4ΛStd) (y : S2) :
    t4r4_N2 κ y = nodeSaMfd_mob (1 - (1 - (κ : ℂ))) 0 1 (-(1 - (κ : ℂ))) y := by
  unfold t4r4_N2 t4gMob2 nodeProp24_mobD
  rw [dif_neg one_ne_zero]
  rfl

/-- The joint map of the first family. -/
def t4r4_F1 (q : ℂ × S2) : S2 := nodeSaMfd_mob (-q.1) (-0) (-1) (1 - q.1) q.2

/-- The joint map of the second family. -/
def t4r4_F2 (q : ℂ × S2) : S2 := nodeSaMfd_mob (1 - (1 - q.1)) 0 1 (-(1 - q.1)) q.2

theorem t4r4_F1_contMDiffAt {κ : ℂ} (hκ : κ ∈ torus4ΛStd) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ t4r4_F1 (κ, y) := by
  obtain ⟨h0, h1⟩ := torus4ΛStd_spec κ hκ
  refine t4r4_mob_contMDiffAt (P := fun κ => -κ) (Q := fun _ => -0) (R := fun _ => -1)
    (T := fun κ => 1 - κ) contDiff_id.neg contDiff_const contDiff_const
    (contDiff_const.sub contDiff_id) (by norm_num) ?_ y
  intro h
  apply mul_ne_zero h0 (sub_ne_zero.2 (Ne.symm h1))
  linear_combination -h

theorem t4r4_F2_contMDiffAt {κ : ℂ} (hκ : κ ∈ torus4ΛStd) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ t4r4_F2 (κ, y) := by
  obtain ⟨h0, h1⟩ := torus4ΛStd_spec κ hκ
  refine t4r4_mob_contMDiffAt (P := fun κ => 1 - (1 - κ)) (Q := fun _ => 0) (R := fun _ => 1)
    (T := fun κ => -(1 - κ)) (contDiff_const.sub (contDiff_const.sub contDiff_id))
    contDiff_const contDiff_const (contDiff_const.sub contDiff_id).neg one_ne_zero ?_ y
  intro h
  apply mul_ne_zero h0 (sub_ne_zero.2 (Ne.symm h1))
  linear_combination -h

lemma t4r4_N1_eq (κ : torus4ΛStd) (y : S2) : t4r4_N1 κ y = t4r4_F1 ((κ : ℂ), y) :=
  t4r4_N1_apply κ y

lemma t4r4_N2_eq (κ : torus4ΛStd) (y : S2) : t4r4_N2 κ y = t4r4_F2 ((κ : ℂ), y) :=
  t4r4_N2_apply κ y

end Fam

end GWMemoir
