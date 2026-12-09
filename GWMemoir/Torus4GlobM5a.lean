import GWMemoir.Torus4GlobM4
import GWMemoir.SaSpliceCore
import GWMemoir.ScSmoothGlue249

/-!
# The splicing isomorphism at `a ≠ 0` on the levels: a section with vanishing glued map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.49 and the
total gluing `(⊕_a, ⊖_a)`, pp. 45–50), at the constant map from two spheres joined at a node, on
an atlas with the standard neck charts and the shifts `s₀ⱼ = 1`.

The inverse of `⊕_a : K_a → H³(S_a)` composed with `⊕_a` is the projection `π_a` onto `K_a`
along `ker ⊕_a` (Memoir p. 50).  On the blocks this is the operator
`π_a v = v + ∑_k L_k (π_a(P_k v) - P_k v)` of `GWMemoir.SaSpliceCore`.  Here we collect what a
section `ζ` with `⊕_a ζ = 0` looks like:

* `t4m5_van_inl`, `t4m5_van_inr`: `ζ` vanishes on both spheres where the cut-off `b(z)` of the
  first sphere is `1`, i.e. off the far part `|z| < e^{-πR}` of the two necks;
* `t4m5_neck_inl`, `t4m5_neck_inr`: in the polar coordinates of the necks, `ζ(σ(s + 1, t)) = 0`
  for `s ≤ R/2 - 1`;
* `t4m5_glue_coord`: `β_a(s) ζ(σ_x(s + 1, t)) + (1 - β_a(s)) ζ(σ_y(R - s + 1, ϑ - t)) = 0`;
* **`t4m5_van_disc`**: `ζ` vanishes on the closed discs of the atlas when `R/2` lies beyond the
  far bound of the discs (`FarBound`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

section Van

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} {ζ : twoSpheres.S → E}
  (hz : nodeSec_G β a ζ = 0)

/-- `|c(a)| = e^{-2π(R + 2)}`. -/
lemma t4m5_norm_c : ‖nodeSa_c a‖ = Real.exp (-2 * Real.pi * (glLength a + 2)) := by
  rw [nodeSa_c, nodeU_norm_ep]; ring_nf

/-- The region off the far part of the necks: `-e₂`, or `z = χ(y) ≠ 0` with `|z| ≥ e^{-πR}`. -/
def T4m5Near (a : ℂ) (y : S2) : Prop :=
  y = -pt 2 ∨ (nodeU_chart y ≠ 0 ∧ Real.exp (-Real.pi * glLength a) ≤ ‖nodeU_chart y‖)

include hβ hz in
/-- **A section with vanishing glued map vanishes on the first sphere off the far neck.** -/
theorem t4m5_van_inl {y : S2} (hy : T4m5Near a y) : ζ (Sum.inl y) = 0 := by
  by_cases hy0 : y = -pt 2
  · subst hy0
    have e := congrFun hz (-pt 2)
    simpa [nodeSec_G] using e
  obtain ⟨hw, hn⟩ := hy.resolve_left hy0
  have e := congrFun hz y
  rw [← nodeSa_chi_symm_chi hy0, nodeSec_G_chi, if_neg hw,
    nodeSec_b_eq_one hβ hw hn, one_smul, sub_self, zero_smul, add_zero,
    nodeSa_chi_symm_chi hy0] at e
  exact e

include hβ hz in
/-- **A section with vanishing glued map vanishes on the second sphere off the far neck.** -/
theorem t4m5_van_inr {y : S2} (hy : T4m5Near a y) : ζ (Sum.inr y) = 0 := by
  by_cases hy0 : y = -pt 2
  · subst hy0
    have e := congrFun hz (nodeU_chart.symm 0)
    rw [nodeSec_G_chi, if_pos rfl] at e
    exact e
  obtain ⟨hw, hn⟩ := hy.resolve_left hy0
  have hc0 := nodeSa_c_ne_zero a
  have hcw : nodeSa_c a / nodeU_chart y ≠ 0 := div_ne_zero hc0 hw
  have hb : nodeSec_b β (glLength a) (nodeSa_c a / nodeU_chart y) = 0 := by
    refine nodeSec_b_eq_zero hβ ?_
    have hpos : 0 < ‖nodeU_chart y‖ := norm_pos_iff.2 hw
    rw [norm_div, t4m5_norm_c, div_le_iff₀ hpos]
    calc Real.exp (-2 * Real.pi * (glLength a + 2))
        = Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) * Real.exp (-Real.pi * glLength a) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) * ‖nodeU_chart y‖ :=
          mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
  have e := congrFun hz (nodeU_chart.symm (nodeSa_c a / nodeU_chart y))
  have e2 : nodeSa_c a / (nodeSa_c a / nodeU_chart y) = nodeU_chart y := by field_simp
  rw [nodeSec_G_chi, if_neg hcw, hb, zero_smul, zero_add, sub_zero, one_smul, e2,
    nodeSa_chi_symm_chi hy0] at e
  exact e

variable (a) in
lemma t4m5_near_exp {s : ℝ} (hs : s ≤ glLength a / 2 - 1) (t : ℝ) :
    T4m5Near a (nodeU_chart.symm (expPolar (s + 1, t))) := by
  refine Or.inr ⟨?_, ?_⟩
  · rw [nodeSa_chi_chi_symm]; exact expPolar_ne_zero _
  · rw [nodeSa_chi_chi_symm, norm_expPolar, Real.exp_le_exp]
    have := Real.pi_pos
    simp only
    nlinarith

include hβ hz in
/-- The first neck: `ζ(σ_x(s + 1, t)) = 0` for `s ≤ R/2 - 1`. -/
lemma t4m5_neck_inl {s : ℝ} (hs : s ≤ glLength a / 2 - 1) (t : ℝ) :
    ζ (twoSpheres.polar (nodeChart (Sum.inl (pt 2))) (s + 1, t)) = 0 :=
  t4m5_van_inl hβ hz (t4m5_near_exp a hs t)

include hβ hz in
/-- The second neck: `ζ(σ_y(s + 1, t)) = 0` for `s ≤ R/2 - 1`. -/
lemma t4m5_neck_inr {s : ℝ} (hs : s ≤ glLength a / 2 - 1) (t : ℝ) :
    ζ (twoSpheres.polar (nodeChart (Sum.inr (pt 2))) (s + 1, t)) = 0 :=
  t4m5_van_inr hβ hz (t4m5_near_exp a hs t)

include hβ hz in
/-- **The glued map in the coordinates of the necks**:
`β_a(s) ζ(σ_x(s + 1, t)) + (1 - β_a(s)) ζ(σ_y(R - s + 1, ϑ - t)) = 0`. -/
lemma t4m5_glue_coord (s t : ℝ) :
    βa β (glLength a) s • ζ (twoSpheres.polar (nodeChart (Sum.inl (pt 2))) (s + 1, t)) +
      (1 - βa β (glLength a) s) •
        ζ (twoSpheres.polar (nodeChart (Sum.inr (pt 2)))
          (glLength a - s + 1, glTwist a - t)) = 0 := by
  have e := congrFun hz (nodeU_chart.symm (expPolar (s + 1, t)))
  have e2 : nodeSa_c a / expPolar (s + 1, t) = expPolar (glLength a - s + 1, glTwist a - t) := by
    rw [t4m_c_div]; congr 1; ext <;> simp; ring
  rw [nodeSec_G_chi, if_neg (expPolar_ne_zero _), t4m_b_exp hβ, e2] at e
  exact e

end Van

/-! ## 2. The closed discs -/

section Disc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} {ζ : twoSpheres.S → E}
  (hz : nodeSec_G β a ζ = 0) (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1) (hG : GlueCharts A)

lemma t4m5_far_lt {R : ℝ} {w : ℂ} (hw : w ≠ 0) (h : ‖w‖ < Real.exp (-Real.pi * R)) :
    R / 2 < -Real.log ‖w‖ / (2 * Real.pi) := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hl : Real.log ‖w‖ < -Real.pi * R := (Real.log_lt_iff_lt_exp hpos).2 h
  have hpi := Real.pi_pos
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

include hβ hz hA h1 hG in
/-- **A section with vanishing glued map vanishes on the closed discs** of the atlas, when `R/2`
lies beyond the far bound `σ₁` of the discs. -/
theorem t4m5_van_disc {σ₁ : ℝ} (hσ₁ : FarBound A σ₁) (hR : σ₁ < glLength a / 2)
    (hR2 : 2 < glLength a / 2) (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ closedDisc) :
    ζ (twoSpheres.discPt (A.center i) (A.ε i) p) = 0 := by
  have havoid := hG.avoid i p hp
  rcases hzc : twoSpheres.discPt (A.center i) (A.ε i) p with y | y
  · obtain ⟨j, hj⟩ := A.exists_node_inl
    have hhol : A.hol j = holChartInl := by rw [hA j, hj]; rfl
    refine t4m5_van_inl hβ hz ?_
    by_contra hn
    simp only [T4m5Near, not_or, not_and, not_le] at hn
    obtain ⟨hy0, hn⟩ := hn
    have hsrc : twoSpheres.discPt (A.center i) (A.ε i) p ∈ (A.hol j).source := by
      rw [hhol, hzc, holChartInl, OpenPartialHomeomorph.lift_openEmbedding_source]
      exact mem_image_of_mem _ ((nodeSa_mem_chi_source_iff y).2 hy0)
    have hval : A.hol j (twoSpheres.discPt (A.center i) (A.ε i) p) = nodeU_chart y := by
      rw [hhol, hzc]; exact OpenPartialHomeomorph.lift_openEmbedding_apply _ _
    have hw : nodeU_chart y ≠ 0 := by
      intro h0
      apply havoid j
      rw [hzc, hj, ← nodeSa_chi_symm_chi hy0, h0, nodeSa_chi_symm_zero]
    have hs' := t4m5_far_lt hw (hn hw)
    have hch := chiSN_eq_one_of (A := A) hsrc (by rw [hval]; exact hw)
      (by rw [hval, h1 j]; linarith)
    obtain ⟨b, hb⟩ := mem_secT_some (A.hol j (twoSpheres.discPt (A.center i) (A.ε i) p))
    have hK : p ∈ KDn A i j b :=
      ⟨hp, subset_tsupport _ (mem_support.2 (by rw [hch]; exact one_ne_zero)), hb⟩
    have := hσ₁.2 i j b p hK
    simp only [wN] at this
    rw [hval] at this
    linarith
  · obtain ⟨j, hj⟩ := SectionAtlas.exists_node_inr A
    have hhol : A.hol j = holChartInr := by rw [hA j, hj]; rfl
    refine t4m5_van_inr hβ hz ?_
    by_contra hn
    simp only [T4m5Near, not_or, not_and, not_le] at hn
    obtain ⟨hy0, hn⟩ := hn
    have hsrc : twoSpheres.discPt (A.center i) (A.ε i) p ∈ (A.hol j).source := by
      rw [hhol, hzc, holChartInr, OpenPartialHomeomorph.lift_openEmbedding_source]
      exact mem_image_of_mem _ ((nodeSa_mem_chi_source_iff y).2 hy0)
    have hval : A.hol j (twoSpheres.discPt (A.center i) (A.ε i) p) = nodeU_chart y := by
      rw [hhol, hzc]; exact OpenPartialHomeomorph.lift_openEmbedding_apply _ _
    have hw : nodeU_chart y ≠ 0 := by
      intro h0
      apply havoid j
      rw [hzc, hj, ← nodeSa_chi_symm_chi hy0, h0, nodeSa_chi_symm_zero]
    have hs' := t4m5_far_lt hw (hn hw)
    have hch := chiSN_eq_one_of (A := A) hsrc (by rw [hval]; exact hw)
      (by rw [hval, h1 j]; linarith)
    obtain ⟨b, hb⟩ := mem_secT_some (A.hol j (twoSpheres.discPt (A.center i) (A.ε i) p))
    have hK : p ∈ KDn A i j b :=
      ⟨hp, subset_tsupport _ (mem_support.2 (by rw [hch]; exact one_ne_zero)), hb⟩
    have := hσ₁.2 i j b p hK
    simp only [wN] at this
    rw [hval] at this
    linarith

end Disc

/-! ## 3. The projection `π_a` on the blocks, on every level -/

section Op

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (hG : GlueCharts A)

/-- The node pair `P_k` on level `n`, valued in `E_n` (`nodePairE`). -/
def t4mPair (n : ℕ) (k : Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] (Neck.scPair δ h0 hmono) n :=
  nodePairE δ h0 hmono n k

lemma t4mPair_incl (m : ℕ) (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) (m + 1)) :
    (Neck.scPair δ h0 hmono).incl m (t4mPair δ h0 hmono (m + 1) k v) =
      t4mPair δ h0 hmono m k ((blocks A δ h0 hmono).incl m v) :=
  nodePairE_incl δ h0 hmono k m v

/-- **The splicing projection on the blocks, level `n`**:
`π_a v = v + ∑_k L_k (π_a(P_k v) - P_k v)` (`P_k` the node pair, `L_k` the reinsertion with the
cut `σ = saSig`, beyond the closed discs); `π_a = id` on the node pairs unless `0 < |a| < 1/2`. -/
def t4mP (a : ℂ) (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (blocks A δ h0 hmono) n :=
  ContinuousLinearMap.id ℝ _ + ∑ k, (saIns A δ h0 hmono (saSig_nonneg hG) n k).comp
    ((Glue249.piOp δ h0 hmono hβ a n - ContinuousLinearMap.id ℝ _).comp
      (t4mPair δ h0 hmono n k))

lemma t4mP_apply (a : ℂ) (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    t4mP δ h0 hmono hβ hG a n v = v + ∑ k, saIns A δ h0 hmono (saSig_nonneg hG) n k
      (Glue249.piOp δ h0 hmono hβ a n (t4mPair δ h0 hmono n k v) -
        t4mPair δ h0 hmono n k v) := by
  simp [t4mP]

/-- `π_a` commutes with the inclusions of the levels. -/
lemma t4mP_incl (a : ℂ) (m : ℕ) (v : (blocks A δ h0 hmono) (m + 1)) :
    (blocks A δ h0 hmono).incl m (t4mP δ h0 hmono hβ hG a (m + 1) v) =
      t4mP δ h0 hmono hβ hG a m ((blocks A δ h0 hmono).incl m v) := by
  rw [t4mP_apply, t4mP_apply, map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [saIns_incl, map_sub, (Glue249.piOp δ h0 hmono hβ a).incl_comm, t4mPair_incl]

/-- **`π_a` on the blocks as an sc-operator.** -/
def t4mPOp (a : ℂ) : ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono) where
  lvl n := t4mP δ h0 hmono hβ hG a n
  incl_comm m v := t4mP_incl δ h0 hmono hβ hG a m v

lemma t4mP_toBase (a : ℂ) (m : ℕ) (v : (blocks A δ h0 hmono) m) :
    (blocks A δ h0 hmono).toBase m (t4mP δ h0 hmono hβ hG a m v) =
      t4mP δ h0 hmono hβ hG a 0 ((blocks A δ h0 hmono).toBase m v) :=
  (t4mPOp δ h0 hmono hβ hG a).toBase_comm m v

lemma t4m5_piOp_eq {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (n : ℕ) :
    Glue249.piOp δ h0 hmono hβ a n =
      piLvl δ h0 hmono hβ (two_le_glLength ha0 ha) (glTwist a) n := by
  change (if h : a ≠ 0 ∧ ‖a‖ < 1 / 2 then
      piLvl δ h0 hmono hβ (two_le_glLength h.1 h.2) (glTwist a) n
    else ContinuousLinearMap.id ℝ _) = _
  rw [dif_pos ⟨ha0, ha⟩]

/-- **`π_a` fixes the core**: `π_a v = v` for `v ∈ K_a`. -/
lemma t4mP_of_saK {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {v : (blocks A δ h0 hmono) 0}
    (hK : SaK A δ h0 hmono hβ a v) : t4mP δ h0 hmono hβ hG a 0 v = v := by
  rw [t4mP_apply]
  conv_rhs => rw [← add_zero v]
  congr 1
  refine Finset.sum_eq_zero fun k _ => ?_
  have e := hK k
  rw [piSc_of_mem hβ ⟨ha0, ha⟩] at e
  have e' : piLvl δ h0 hmono hβ (two_le_glLength ha0 ha) (glTwist a) 0
      (t4mPair δ h0 hmono 0 k v) = t4mPair δ h0 hmono 0 k v := e
  rw [t4m5_piOp_eq δ h0 hmono hβ ha0 ha, e', sub_self, map_zero]

/-- **The reinsertion does not see a pair carried by `s ≤ 1`**: for `x = (0, [U], [W])` with `U`
vanishing on `s > 1` and `W` on `s < -1`, `L_k x = 0` (the cut `σ ≥ 1`). -/
lemma t4m5_ins_far (k : Fin (Module.finrank ℝ E)) {U W : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)}
    (hU : Van (Ioi 1) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) U))
    (hW : Van (Iio (-1)) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) W)) :
    saIns A δ h0 hmono (saSig_nonneg hG) 0 k
      (((0 : ℝ), Neck.qP δ h0 hmono 0 U, Neck.qN δ h0 hmono 0 W) : (Neck.scPair δ h0 hmono) 0) =
        0 := by
  have hσ := saSig_one hG
  have hX : saLX δ h0 hmono (saSig_nonneg hG) 0 (Neck.qPo 3 δ h0 hmono 0 U) = 0 := by
    rw [saLX_mk]
    exact eq_zero_of_van_univ (van_mulHL hU _ fun s _ hs => reinsCut_zero (by
      simp only [mem_Ioi, not_lt] at hs; linarith))
  have hY : saLY δ h0 hmono (saSig_nonneg hG) 0 (Neck.qNo 3 δ h0 hmono 0 W) = 0 := by
    rw [saLY_mk]
    refine eq_zero_of_van_univ (van_mulHL (I := Ioi 1) (van_reflH hW 0 0 fun s hs => by
      simp only [mem_Ioi] at hs; simp only [mem_Iio]; linarith) _ fun s _ hs => reinsCut_zero (by
      simp only [mem_Ioi, not_lt] at hs; linarith))
  set x : (Neck.scPair δ h0 hmono) 0 := ((0 : ℝ), Neck.qP δ h0 hmono 0 U, Neck.qN δ h0 hmono 0 W)
  refine Prod.ext (saIns_fst δ h0 hmono _ 0 k x) (funext fun jk => ?_)
  obtain ⟨j, k'⟩ := jk
  by_cases hk : k' = k
  · subst hk
    rcases sa_neck_cases hG j with rfl | rfl
    · rw [saIns_x, saLamX_apply]
      refine Prod.ext rfl ?_
      change saLX δ h0 hmono (saSig_nonneg hG) 0 (Neck.qPo 3 δ h0 hmono 0 U) -
        (0 : ℝ) • saEP δ h0 hmono (saSig_nonneg hG) 0 = 0
      rw [hX, zero_smul, sub_zero]
    · rw [saIns_y, saLamY_apply]
      refine Prod.ext rfl ?_
      change saLY δ h0 hmono (saSig_nonneg hG) 0 (Neck.qNo 3 δ h0 hmono 0 W) -
        (0 : ℝ) • saEP δ h0 hmono (saSig_nonneg hG) 0 = 0
      rw [hY, zero_smul, sub_zero]
  · exact saIns_other δ h0 hmono _ 0 k (fun h => hk h.1) _

end Op

end GWMemoir
