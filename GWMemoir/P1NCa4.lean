import GWMemoir.P1NCa3
import GWMemoir.P1CCa13

/-!
# The inverse of the gluing at the first node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the gluing `⊕_a` and its
right inverse) and Lemmas 3.14–3.17, for the corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a point with
`a₁ ≠ 0`, `a₂ = 0`.

Let `a ≠ 0` and let `ζ` be a section along `u₀` on the nodal sphere with one node.  The pair with
`u_A = exp ζ` on `A` and `u_B(y) = exp ζ(Θ_a y)`, `Θ_a = S_{c(a)} ∘ R`, on `B`, has
`⊕_a(u_A, u_B) = exp ζ` on the first sphere.  Here the part on `B` is an sc-smooth function of
`(a, ζ)`:

* `p1nc1Zh H H₁ ζ`: the reading `φ + Γ ζ` of `exp ζ` at height in `[4/5, H]`, with cut-offs;
* **`p1nc1_exists_opB`**: near every `a⁰ ∈ t4kΛ` the map `(a, x) ↦ (0, p1nc1Zh H H₁ η_x ∘ Θ_a, 0)`
  into the blocks of the corner chart is sc-smooth, for `x ∈ E₁`;
* **`p1nc1_glue_of`**: a point `ξ` of the corner chart with these values on `A` and `B` satisfies
  `⊕_a(u_A, u_B) = exp ζ` at height `≤ H`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The reading at the node -/

/-- The cut-off `0` at height `≤ 1/2`, `1` at height `≥ 4/5`. -/
abbrev p1nc1Up (y : S2) : ℝ := p1nsCut (1 / 2) (4 / 5) y

lemma p1nc1Up_zero {y : S2} (hy : p1nsHt y ≤ 1 / 2) : p1nc1Up y = 0 :=
  p1nsCut_eq_zero (by norm_num) hy

lemma p1nc1Up_one {y : S2} (hy : 4 / 5 ≤ p1nsHt y) : p1nc1Up y = 1 :=
  p1nsCut_eq_one (by norm_num) hy

variable (H H₁ : ℝ)

/-- **The reading of `exp ζ` at the node**, with cut-offs. -/
def p1nc1Zh (ζ : Section E2 twoSpheres) (y : S2) : E2 :=
  (p1ccHi H H₁ y * p1nc1Up y) •
    (φp y + tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (ζ (Sum.inl y)))

variable {H H₁}

lemma p1nc1Zh_ne (h : H < H₁) {ζ : Section E2 twoSpheres} {y : S2} (hy : p1nc1Zh H H₁ ζ y ≠ 0) :
    1 / 2 < p1nsHt y ∧ p1nsHt y ≤ H₁ := by
  refine ⟨not_le.1 fun h' => hy ?_, p1ccHi_ht h fun h' => hy ?_⟩
  · rw [p1nc1Zh, p1nc1Up_zero h', mul_zero, zero_smul]
  · rw [p1nc1Zh, h', zero_mul, zero_smul]

lemma p1nc1Zh_one (h : H < H₁) (ζ : Section E2 twoSpheres) {y : S2} (hy : 4 / 5 ≤ p1nsHt y)
    (hy' : p1nsHt y ≤ H) : (φp).symm (p1nc1Zh H H₁ ζ y) = p1NLoc.ex ⟨y, ζ (Sum.inl y)⟩ := by
  rw [p1nc1Zh, p1ccHi_one h hy', p1nc1Up_one hy, one_mul, one_smul,
    p1NLoc_chart (p1ns_mem_source_pt2 (by linarith)) (p1lCen_eq_pt (by
      change 1 / 2 ≤ p1nsHt y; linarith))]

/-! ## 2. The constant part -/

section Cst

variable (H H₁)

/-- The value function of the constant part. -/
def p1nc1CoH (z : S2) (q : ℂ × E2 × (Fin 3 → E3)) : E2 :=
  (p1ccHi H H₁ (lbq z q.2.1) * p1nc1Up (lbq z q.2.1)) • φp (lbq z q.2.1)

theorem contDiff_p1nc1CoH (z : S2) : ContDiff ℝ ∞ (p1nc1CoH H H₁ z) := by
  have hx : ContDiff ℝ ∞ fun q : ℂ × E2 × (Fin 3 → E3) => q.2.1 := contDiff_fst.comp contDiff_snd
  have hy : ContMDiff 𝓘(ℝ, ℂ × E2 × (Fin 3 → E3)) 𝓘(ℝ, E2) ∞
      fun q : ℂ × E2 × (Fin 3 → E3) => lbq z q.2.1 := (contMDiff_s2_symm z).comp hx.contMDiff
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  by_cases hlow : p1nsHt (lbq z q.2.1) < 1 / 2
  · refine (contDiffAt_const (c := (0 : E2))).congr_of_eventuallyEq ?_
    filter_upwards [(contMDiff_p1nsHt.continuous.comp hy.continuous).continuousAt.eventually
      (gt_mem_nhds hlow)] with q' hq'
    rw [p1nc1CoH, p1nc1Up_zero (le_of_lt hq'), mul_zero, zero_smul]
  · have hne : lbq z q.2.1 ≠ -pt 2 := p1ns_ne_neg_of_ht (by linarith [not_lt.1 hlow])
    have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × E2 × (Fin 3 → E3) =>
        p1ccHi H H₁ (lbq z q.2.1) * p1nc1Up (lbq z q.2.1)) q :=
      contMDiffAt_iff_contDiffAt.1 (((p1ccHi H H₁).contMDiff.mul
        (contMDiff_p1nsCut _ _)).contMDiffAt.comp q hy.contMDiffAt)
    have hsrc : lbq z q.2.1 ∈ (chartAt E2 (pt 2 : S2)).source := by
      rw [← extChartAt_source 𝓘(ℝ, E2)]; exact p1ng_mem_source hne
    have h2 : ContDiffAt ℝ ∞ (fun q : ℂ × E2 × (Fin 3 → E3) => φp (lbq z q.2.1)) q :=
      contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := fun y : S2 => φp y) q
        (contMDiffAt_extChartAt' hsrc) hy.contMDiffAt)
    exact h1.smul h2

end Cst

section Op

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1)
  (As : SectionAtlas (E := E2) sphere3 ncMU)

include h1 in
/-- **The reading at the node is sc-smooth in the section.** -/
theorem p1nc1_exists_zh (hH : H < H₁) (hH₁ : H₁ < 1) :
    ∃ Z : (p1ccE1 C) 0 → (blocks (p1nsCst E2 As) C.δ C.h0 C.hmono) 0, IsScSmooth univ Z ∧
      ∀ x, p1ccEt1 C x (Sum.inl (pt 2)) = 0 →
        IsRep (A := p1nsCst E2 As) (p1nc1Zh H H₁ (p1ccEt1 C x)) (Z x) := by
  obtain ⟨T, hT⟩ := t4kk_transOut_side (p1nsCst E2 As) C.δ C.h0 C.hmono (p1csA1E C) C.δ C.h0
    C.hmono (p1nsCst_isStdNeck (p1csA1_isStdNeck C)) (p1nsCst_glueCharts (p1csA1_glueCharts C))
    true (p1ccHi H H₁) (p1ccHi_near hH hH₁)
  obtain ⟨GB⟩ := exists_glueData (E := E3) sphere3_chartsOnto (p1nsCst E3 As) rfl
  have hs : ∀ y, p1nsHt y ≤ -1 / 2 → p1nc1Up y = 0 := fun y hy => p1nc1Up_zero (by linarith)
  set M := p1nsMul2 (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (χt := p1nc1Up)
    (contMDiff_p1nsCut _ _) hs
  have hu := fun E : ScBanach => isScDomain_univ E
  set gF := p1nc1Coef As (p1nc1CoH H H₁) (contDiff_p1nc1CoH H H₁)
  set z0 := ScOperator.zeroOp (p1ccE1 C) (p1nsX (Module.finrank ℝ ℂ) As C.δ C.h0 C.hmono)
  let co : (p1ccE1 C) 0 → (blocks (p1nsCst E2 As) C.δ C.h0 C.hmono) 0 := fun x =>
    p1nsSB GB C.δ C.h0 C.hmono gF 0 (z0 0 x)
  have hco : IsScSmooth univ co := IsScSmooth.comp (hu _) (hu _)
      (p1nsSB_isScSmooth GB C.δ C.h0 C.hmono gF isOpen_univ) (z0.isScSmooth (hu _))
      (mapsTo_univ _ _)
  refine ⟨fun x => co x + (T.comp (M.comp (p1ccIn1 C))) 0 x,
    IsScSmooth.add (hu _) hco ((T.comp (M.comp (p1ccIn1 C))).isScSmooth (hu _)), fun x hx => ?_⟩
  have hz : z0 0 x = 0 := rfl
  have r1 : IsRep (A := p1nsCst E2 As)
      (fun y : S2 => (p1ccHi H H₁ y * p1nc1Up y) • φp y)
      (co x) := by
    change IsRep (A := p1nsCst E2 As) _ (p1nsSB GB C.δ C.h0 C.hmono gF 0 (z0 0 x))
    refine p1nc1_SB_cst (κ := (0 : ℂ)) (V := fun _ _ => (0 : E3)) (contDiff_p1nc1CoH H H₁) GB
      ?_ (fun r => ?_) fun z y => rfl
    · rw [hz, map_zero]; rfl
    · rw [hz]
      have e : p1nsV (0 : (p1nsX (Module.finrank ℝ ℂ) As C.δ C.h0 C.hmono) 0) r = 0 := by
        fin_cases r <;> rfl
      rw [e]
      exact isRep_zero
  have r2 := hT _ _ (p1ns_mul2_isRep (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (χt := p1nc1Up)
    (contMDiff_p1nsCut _ _) hs (p1cc_s0A1 h1) (fun y hy => p1nc1Up_one (by linarith))
    (p1NEta_spec _ _ _ _ (p1ccD1 C) x).2.2.1)
  refine p1ns_isRep_congr ?_ (r1.add r2)
  funext (y : S2)
  have hx' : p1NEta (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C) x (Sum.inl (pt 2)) = 0 := hx
  change (p1ccHi H H₁ y * p1nc1Up y) • φp y + (p1ccHi H H₁ y • p1nc1Up y •
      tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (p1ccEt1 C x (Sum.inl y)) +
    (1 - p1ccHi H H₁ y) • p1nc1Up (pt 2) • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2)
      (pt 2 : S2) (p1ccEt1 C x (Sum.inl (pt 2)))) = _
  rw [hx, map_zero, smul_zero, smul_zero, add_zero, p1nc1Zh, smul_add, smul_smul]

end Op

/-! ## 3. The part on `B` -/

section B

/-- `Θ_a` moves the points near `e₂` to height `≤ 1/2`, uniformly in `a` near `a⁰`. -/
lemma p1nc1_theta_ht {a : ℂ} {m : ℝ} (hm : 0 < m) (ha : m < ‖nodeSa_c a‖) {y : S2}
    (hy : 0 < p1nsHt (p1cgTheta a y)) : p1nsHt y ≤ (1 - m ^ 2) / (1 + m ^ 2) := by
  by_cases h2 : y = -pt 2
  · rw [h2, p1nsHt_neg_two, le_div_iff₀ (by positivity)]; nlinarith
  by_cases h0 : nodeU_chart y = 0
  · rw [(nodeSa_chi_eq_zero_iff h2).1 h0, p1cgTheta_pt2, p1nsHt_neg_two] at hy
    norm_num at hy
  · rw [p1cgTheta_of a h2 h0, p1nsHt_symm, norm_div] at hy
    have hw : 0 < ‖nodeU_chart y‖ := norm_pos_iff.2 h0
    have h3 : (‖nodeSa_c a‖ / ‖nodeU_chart y‖) ^ 2 < 1 := by
      by_contra hc
      have : (1 - (‖nodeSa_c a‖ / ‖nodeU_chart y‖) ^ 2) /
          (1 + (‖nodeSa_c a‖ / ‖nodeU_chart y‖) ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hc]) (by positivity)
      linarith
    have h4 : m < ‖nodeU_chart y‖ := by
      have h5 : ‖nodeSa_c a‖ / ‖nodeU_chart y‖ < 1 := by
        by_contra hc
        have := one_le_pow₀ (not_lt.1 hc) (n := 2)
        linarith
      exact ha.trans ((div_lt_one hw).1 h5)
    rw [← nodeSa_chi_symm_chi h2, p1nsHt_symm]
    have h6 : m ^ 2 ≤ ‖nodeU_chart y‖ ^ 2 := pow_le_pow_left₀ hm.le h4.le 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

lemma p1nc1_R_theta {a : ℂ} (ha : a ∈ t4kΛ) (y : S2) :
    gwIso_R y = (p1tsS a).symm (p1cgTheta a y) := by
  rw [show p1cgTheta a y = p1cgSc a (gwIso_R y) from rfl, p1cgSc_eq_S ha]
  exact ((p1tsS a).left_inv _).symm

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1)

include h1 in
/-- **The part on `B` of the inverse gluing**: near `a⁰` an sc-smooth map `(a, x) ↦ Y(a, x)` into
the blocks of the corner chart which represents `(0, p1nc1Zh H H₁ η_x ∘ Θ_a, 0)`. -/
theorem p1nc1_exists_opB (hH : H < H₁) (hH₁ : H₁ < 1) {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
      ∃ Y : ((ScBanach.const ℂ).prod (p1ccE1 C)) 0 → (blocks C.ntAtlas C.δ C.h0 C.hmono) 0,
        IsScSmooth (famDom (p1ccE1 C) B) Y ∧
        ∀ q : ((ScBanach.const ℂ).prod (p1ccE1 C)) 0, q.1 ∈ B →
          p1ccEt1 C q.2 (Sum.inl (pt 2)) = 0 →
          IsRep (A := C.ntAtlas)
            (p1ciMk 0 (fun y => p1nc1Zh H H₁ (p1ccEt1 C q.2) (p1cgTheta q.1 y)) 0) (Y q) := by
  obtain ⟨As⟩ := ncM_sectionAtlas
  obtain ⟨Z, hZ, hZr⟩ := p1nc1_exists_zh C h1 As hH hH₁
  obtain ⟨B₁, hB₁o, ha₁, hB₁Λ, U, hU, hUr⟩ := p1ts_exists_sFam (p1nsCst E2 As) C.δ C.h0 C.hmono ha₀
  have hc0 : 0 < ‖nodeSa_c a₀‖ := norm_pos_iff.2 (nodeSa_c_ne_zero a₀)
  set m := ‖nodeSa_c a₀‖ / 2 with hm
  have hm0 : 0 < m := by positivity
  have hBo : IsOpen (B₁ ∩ {a | m < ‖sdnl_cZ a‖}) :=
    hB₁o.inter (isOpen_lt continuous_const (continuous_norm.comp sdnl_contDiff_cZ.continuous))
  set lo := max H₁ ((1 - m ^ 2) / (1 + m ^ 2)) with hlo
  have hlo1 : lo < 1 := max_lt hH₁ (by rw [div_lt_one (by positivity)]; nlinarith)
  obtain ⟨hi, hlh, hh1⟩ := exists_between hlo1
  obtain ⟨R, hR⟩ := p1cc_exists_rot As C.δ C.h0 C.hmono
  obtain ⟨Yo, hYo⟩ := p1cc_exists_outB (C := C) As h1 (p1ccHi lo hi) (p1ccHi_near hlh hh1)
  have hd := isScDomain_famDom (X := p1ccE1 C) hBo
  have hu := fun E : ScBanach => isScDomain_univ E
  set F : ℂ → ScOperator (blocks (p1nsCst E2 As) C.δ C.h0 C.hmono)
    (blocks C.ntAtlas C.δ C.h0 C.hmono) := fun a => (Yo.comp R).comp ((U a).comp (ScOperator.id _))
  have hF : IsScSmooth (famDom (blocks (p1nsCst E2 As) C.δ C.h0 C.hmono)
      (B₁ ∩ {a | m < ‖sdnl_cZ a‖})) (famMap F) := fun n =>
    (((hU n).mono inter_subset_left).sandwich (Yo.comp R) (ScOperator.id _)).isSck hBo
  have hfst := (ScBanach.fstOp (ScBanach.const ℂ) (p1ccE1 C)).isScSmooth hd
  have hsnd := (ScBanach.sndOp (ScBanach.const ℂ) (p1ccE1 C)).isScSmooth hd
  have hZ' : IsScSmooth (famDom (p1ccE1 C) (B₁ ∩ {a | m < ‖sdnl_cZ a‖})) fun q => Z q.2 :=
    IsScSmooth.comp hd (hu _) hZ hsnd (mapsTo_univ _ _)
  set ι : ((ScBanach.const ℂ).prod (p1ccE1 C)) 0 → ((ScBanach.const ℂ).prod
    (blocks (p1nsCst E2 As) C.δ C.h0 C.hmono)) 0 := fun q => (q.1, Z q.2) with hι
  have hιs : IsScSmooth (famDom (p1ccE1 C) (B₁ ∩ {a | m < ‖sdnl_cZ a‖})) ι := hfst.scPair hd hZ'
  refine ⟨_, hBo, ⟨ha₁, by
    change m < ‖sdnl_cZ a₀‖
    rw [sdnl_cZ_eq ha₀.1, hm]; linarith⟩, fun a ha => hB₁Λ ha.1,
    famMap F ∘ ι, IsScSmooth.comp hd (isScDomain_famDom hBo) hF hιs fun q hq => hq,
    fun q hq hq0 => ?_⟩
  have ha := hB₁Λ hq.1
  have hma : m < ‖nodeSa_c q.1‖ := by
    have := hq.2
    change m < ‖sdnl_cZ q.1‖ at this
    rwa [sdnl_cZ_eq ha.1] at this
  have r := hYo _ _ (hR _ _ (hUr q.1 hq.1 _ _ (hZr q.2 hq0)))
  refine p1ns_isRep_congr ?_ r
  have key : ∀ y : S2, (p1nsChit y * p1ccHi lo hi y + (1 - p1nsChit y) * p1ccHi lo hi (gwIso_R y)) •
      p1nc1Zh H H₁ (p1ccEt1 C q.2) (p1tsS q.1 (gwIso_R y)) =
      p1nc1Zh H H₁ (p1ccEt1 C q.2) (p1cgTheta q.1 y) := by
    intro y
    rw [← p1cgSc_eq_S ha]
    change _ • p1nc1Zh H H₁ (p1ccEt1 C q.2) (p1cgTheta q.1 y) = _
    by_cases h0 : p1nc1Zh H H₁ (p1ccEt1 C q.2) (p1cgTheta q.1 y) = 0
    · rw [h0, smul_zero]
    · obtain ⟨g1, g2⟩ := p1nc1Zh_ne hH h0
      have g3 : p1nsHt y ≤ lo := (p1nc1_theta_ht hm0 hma (by linarith)).trans (le_max_right _ _)
      have g4 : p1nsHt (gwIso_R y) ≤ lo := by
        rw [p1nc1_R_theta ha]
        exact ((p1nc1_ht_symm ha _).trans g2).trans (le_max_left _ _)
      rw [p1ccHi_one hlh g3, p1ccHi_one hlh g4, mul_one, mul_one, add_sub_cancel, one_smul]
  exact congrArg (fun f => p1ciMk 0 f 0) (funext key)

end B

/-! ## 4. The glued map -/

section Glue

variable {C : NTChart chain3 ntCentre3} {a : ℂ} {ξ : (ntEuSc C) 0} {ζ : Section E2 twoSpheres}

/-- **The glued map of the inverse.** -/
theorem p1nc1_glue_of (ha : a ∈ t4kΛ) (hH : H < H₁)
    (hA : ∀ y, p1nsHt y ≤ H → ntocEta C ξ (NTSph.comp chain3.k 0 y) = ζ (Sum.inl y))
    (hB : ∀ y, ntocEta C ξ (NTSph.comp chain3.k 1 y) = p1nc1Zh H H₁ ζ (p1cgTheta a y))
    {y : S2} (hy : p1nsHt y ≤ H) :
    p1NGl stdCutoff a (p1cgW1 (p1ccUx ξ)) y = p1NLoc.ex ⟨y, ζ (Sum.inl y)⟩ := by
  have eA : p1cgW1 (p1ccUx ξ) (Sum.inl y) = p1NLoc.ex ⟨y, ζ (Sum.inl y)⟩ := by
    change p1ccUx ξ (NTSph.comp chain3.k 0 y) = _
    rw [p1ccUx_A, hA y hy]
  by_cases h45 : p1nsHt y ≤ 4 / 5
  · rw [p1ns_gl_far isCutoff_stdCutoff ha _ h45, eA]
  have h45' := (not_le.1 h45).le
  have hne : y ≠ -pt 2 := p1ns_ne_neg_of_ht (by linarith)
  have hTT : p1cgTheta a (p1cgTheta a y) = y :=
    (p1cgTheta_Sc a (gwIso_R y)).trans (gwIso_R_R y)
  have eB : p1cgW1 (p1ccUx ξ) (Sum.inr (p1cgTheta a y)) = p1NLoc.ex ⟨y, ζ (Sum.inl y)⟩ := by
    change p1ccUx ξ (NTSph.comp chain3.k 1 (p1cgTheta a y)) = _
    rw [p1ccUx_gh _ (by decide), hB, hTT, p1nc1Zh_one hH ζ h45' hy]
  have hexne : p1NLoc.ex ⟨y, ζ (Sum.inl y)⟩ ≠ -pt 2 := by
    rw [← p1nc1Zh_one hH ζ h45' hy]; exact p1ng_symm_ne _
  rw [p1cg_gl_eq_chart a hne (by rw [eA]; exact hexne), p1cg_G_eq _ _ _ hne, eA, eB, ← add_smul,
    add_sub_cancel, one_smul, p1ng_symm_phi hexne]

end Glue

end GWMemoir
