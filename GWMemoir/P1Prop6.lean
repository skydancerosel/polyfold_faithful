import GWMemoir.P1Prop5
import GWMemoir.NodeDef212Coord

/-!
# Theorem 3.22 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the smooth chart and the corner charts near the nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (the chart
family is Hausdorff and proper), for the family `P1GData2` and the field `ends` of `P1G2Proper`
(`GWMemoir.P1Glob2T3`) at the corner charts `C_{s,j}`: no sequence of points of `C_{s,j}` whose
objects are isomorphic to objects of the smooth chart near a point `o` accumulates at a point over
`a₁ = 0` or `a₂ = 0`.

## The two stabilization points of the corner charts

Over `a₁, a₂ ≠ 0` the glued sphere carries, in the coordinate `χ`, the stabilization points
`σ₁ = 1/c₁`, `σ₂ = i/c₁` and the marked points `z_k = 1`, `z_i = c₂`, `z_j = -i c₂`
(`p1cdW`, `cᵢ = c(aᵢ)`); the marked triple is `W_C(a₁, a₂)` (`p1cstW`).  After the scaling
`S_{1/c₂}` the triple is `W'(c₂) = (1, -i, 1/c₂)` (in the order of the labels of `chain3`, then
permuted by `τ`), a point of `Conf₃` also at `c₂ = 0` (read as `(1, -i, ∞)`), and the two
stabilization points are `1/(c₁ c₂)`, `i/(c₁ c₂)`.  With `G(w) = J(χ⁻¹(w))` (`= χ⁻¹(1/w)`,
`G(0) = -e₂`) and the continuous extension `c̃` of `c` by `c̃(0) = 0` (`nodeDef212_cc`):

* **`p1prop6_mobInv_C`**: `M_{W_C}⁻¹(σ₁)` and `M_{W_C}⁻¹(σ₂)` are `ε`-close for `(a₁, a₂)` near a
  point with `a₁ = 0` or `a₂ = 0`: then `c₁ c₂ → 0`, so both scaled stabilization points tend to
  `-e₂`, while `W'(c₂) → W'(c̃(b₂))`.

## Bubbling and `ends`

* `p1prop6_C_iso_sig`: an isomorphism of a corner object over `a₁, a₂ ≠ 0` with `Ψ_sm(p, ξ)` gives
  `u_{p, ξ}(M_{W_C}⁻¹(σ₁)) = κ₀` and `u_{p, ξ}(M_{W_C}⁻¹(σ₂)) = κ₁`: on the core of the main
  sphere the glued map is `M_κ ∘ exp(η)` (`p1CMap11_core`), and `u_A` keeps `e₀`, `e₁`
  (`P1csgIn.main`, from `P1csgRad`);
* **`p1prop6_C_near_zero`**: every point `o` of the smooth chart has an open neighbourhood `U`
  such that every point of `C_{s,j}` over `a₁ = 0` or `a₂ = 0` has a neighbourhood whose objects
  are isomorphic to no object at a point of `U` (`p1prop_sm_equi`);
* **`p1prop6_ends_C`**: the field `ends` of `P1G2Proper` at `C_{s,j}`, at every point of the
  smooth chart (with `p1prop_endsGlC`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The two stabilization points under the normalization -/

section MobC

/-- `G(w) = J(χ⁻¹(w))`: `χ⁻¹(1/w)` for `w ≠ 0`, `-e₂` at `w = 0`. -/
def p1prop6G (w : ℂ) : S2 := t4kJ 0 (nodeU_chart.symm w)

lemma p1prop6_continuous_G : Continuous p1prop6G :=
  (t4kJ 0).continuous.comp (nodeU_chart.continuousOn_symm.comp_continuous continuous_id
    fun z => mem_univ z)

lemma p1prop6G_zero : p1prop6G 0 = -pt 2 := p1ts_J_zero 0

lemma p1prop6G_ne {w : ℂ} (hw : w ≠ 0) : p1prop6G w = nodeU_chart.symm (1 / w) :=
  p1ts_J_chi hw 0

/-- The scaled marked points in the order of the labels of `chain3`: `(1, -i, 1/w)`. -/
def p1prop6g (w : ℂ) : Fin 3 → S2 :=
  ![nodeU_chart.symm 1, nodeU_chart.symm (-Complex.I), p1prop6G w]

lemma p1prop6g_injective {w : ℂ} (hw : ‖w‖ < 1) : Injective (p1prop6g w) := by
  have h01 : nodeU_chart.symm 1 ≠ nodeU_chart.symm (-Complex.I) :=
    p1cd_chi_symm_ne (by
      intro h
      have := congrArg Complex.re h
      simp at this)
  have h02 : nodeU_chart.symm 1 ≠ p1prop6G w := by
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [p1prop6G_zero, nodeSa_chi_symm_one]; exact pt_ne_neg 0
    · rw [p1prop6G_ne hw0]
      refine p1cd_chi_symm_ne fun h => ?_
      have h' : w = 1 := by field_simp at h; exact h
      rw [h', norm_one] at hw; exact lt_irrefl _ hw
  have h12 : nodeU_chart.symm (-Complex.I) ≠ p1prop6G w := by
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [p1prop6G_zero]
      intro h
      have e := congrArg nodeU_chart h
      rw [nodeSa_chi_chi_symm] at e
      have hn : nodeU_chart.symm (-Complex.I) ≠ -pt 2 := nodeSa_chi_symm_ne _
      exact hn h
    · rw [p1prop6G_ne hw0]
      refine p1cd_chi_symm_ne fun h => ?_
      have h' : w = Complex.I := by
        field_simp at h
        linear_combination Complex.I * h + w * Complex.I_sq
      rw [h', Complex.norm_I] at hw; exact lt_irrefl _ hw
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (simp [p1prop6g] at hij; first
        | exact absurd hij h01 | exact absurd hij.symm h01
        | exact absurd hij h02 | exact absurd hij.symm h02
        | exact absurd hij h12 | exact absurd hij.symm h12)

/-- **The scaled triple** `W'(w)`: `(1, -i, 1/w)` permuted by `τ`. -/
def p1prop6CW (τ : Equiv.Perm (Fin 3)) (w : ℂ) (hw : ‖w‖ < 1) : p1Conf3 :=
  p1propConf (p1prop6g w ∘ τ) ((p1prop6g_injective hw).comp τ.injective)

lemma p1prop6_norm_cc_lt {a : ℂ} (ha : ‖a‖ < 1 / 2) : ‖nodeDef212_cc a‖ < 1 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [nodeDef212_cc_zero, norm_zero]; exact one_pos
  · rw [nodeDef212_cc_of_ne ha0]; exact (nodeSa_norm_c_lt ha0 ha).trans (by norm_num)

lemma p1prop6_norm_c_lt_one {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : ‖nodeSa_c a‖ < 1 :=
  (nodeSa_norm_c_lt ha0 ha).trans (by norm_num)

/-- **The scaling by `1/c₂` sends `W_C(a₁, a₂)` to `W'(c₂)`.** -/
lemma p1prop6_scale_W (τ : Equiv.Perm (Fin 3)) {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2)
    (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2) (i : Fin 3) :
    p1Pt (p1prop6CW τ (nodeSa_c a₂) (p1prop6_norm_c_lt_one ha0₂ ha₂)) i =
      (p1propScAut (nodeSa_c a₂)⁻¹ (inv_ne_zero (nodeSa_c_ne_zero a₂))).φ
        (p1Pt (p1cstW τ ha0₁ ha₁ ha0₂ ha₂) i) := by
  have hc := nodeSa_c_ne_zero a₂
  rw [p1prop6CW, p1Pt_p1propConf, p1Pt_p1cstWc]
  change p1prop6g (nodeSa_c a₂) (τ i) =
    sdlJ_scale (nodeSa_c a₂)⁻¹ _ (nodeU_chart.symm (p1cdV _ _ (chain3Lab (τ i))))
  rw [sdlJ_scale_chi]
  generalize τ i = k
  fin_cases k
  · change nodeU_chart.symm 1 = nodeU_chart.symm ((nodeSa_c a₂)⁻¹ * nodeSa_c a₂)
    rw [inv_mul_cancel₀ hc]
  · change nodeU_chart.symm (-Complex.I) =
      nodeU_chart.symm ((nodeSa_c a₂)⁻¹ * (-Complex.I * nodeSa_c a₂))
    congr 1; field_simp
  · change p1prop6G (nodeSa_c a₂) = nodeU_chart.symm ((nodeSa_c a₂)⁻¹ * 1)
    rw [p1prop6G_ne hc]; congr 1; ring

lemma p1prop6_scale_sig0 {a₁ a₂ : ℂ} :
    (p1propScAut (nodeSa_c a₂)⁻¹ (inv_ne_zero (nodeSa_c_ne_zero a₂))).φ
      (p1cdW (nodeSa_c a₁) (nodeSa_c a₂) 0) = p1prop6G (nodeSa_c a₁ * nodeSa_c a₂) := by
  have h1 := nodeSa_c_ne_zero a₁
  have h2 := nodeSa_c_ne_zero a₂
  change sdlJ_scale (nodeSa_c a₂)⁻¹ _ (nodeU_chart.symm (1 / nodeSa_c a₁)) = _
  rw [sdlJ_scale_chi, p1prop6G_ne (mul_ne_zero h1 h2)]
  congr 1; field_simp

lemma p1prop6_scale_sig1 {a₁ a₂ : ℂ} :
    (p1propScAut (nodeSa_c a₂)⁻¹ (inv_ne_zero (nodeSa_c_ne_zero a₂))).φ
      (p1cdW (nodeSa_c a₁) (nodeSa_c a₂) 1) =
        p1prop6G (-Complex.I * (nodeSa_c a₁ * nodeSa_c a₂)) := by
  have h1 := nodeSa_c_ne_zero a₁
  have h2 := nodeSa_c_ne_zero a₂
  have hI : -Complex.I * (nodeSa_c a₁ * nodeSa_c a₂) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (mul_ne_zero h1 h2)
  change sdlJ_scale (nodeSa_c a₂)⁻¹ _ (nodeU_chart.symm (Complex.I / nodeSa_c a₁)) = _
  rw [sdlJ_scale_chi, p1prop6G_ne hI]
  congr 1
  field_simp
  linear_combination Complex.I_sq

lemma p1prop6_dist_CW (τ : Equiv.Perm (Fin 3)) {w w' : ℂ} (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) :
    dist (p1prop6CW τ w hw) (p1prop6CW τ w' hw') ≤ dist (p1prop6G w) (p1prop6G w') := by
  have hk : ∀ k : Fin 3, dist (p1prop6g w k) (p1prop6g w' k) ≤
      dist (p1prop6G w) (p1prop6G w') := fun k => by
    fin_cases k
    · change dist (nodeU_chart.symm 1) (nodeU_chart.symm 1) ≤ _
      rw [dist_self]; exact dist_nonneg
    · change dist (nodeU_chart.symm (-Complex.I)) (nodeU_chart.symm (-Complex.I)) ≤ _
      rw [dist_self]; exact dist_nonneg
    · exact le_rfl
  rw [Subtype.dist_eq]
  change dist ((p1prop6g w (τ 0), p1prop6g w (τ 1), p1prop6g w (τ 2)) : S2 × S2 × S2)
    (p1prop6g w' (τ 0), p1prop6g w' (τ 1), p1prop6g w' (τ 2)) ≤ _
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_le (hk _) (max_le (hk _) (hk _))

/-- **The two stabilization points of a corner chart are brought together near the nodes**: for
`(b₁, b₂)` with `b₁ = 0` or `b₂ = 0` and `ε > 0` there is `η > 0` such that
`d(M_{W_C}⁻¹(σ₁), M_{W_C}⁻¹(σ₂)) < ε` for `a₁, a₂ ≠ 0` with `|aᵢ − aᵢ⁰| < η`. -/
theorem p1prop6_mobInv_C (τ : Equiv.Perm (Fin 3)) {b₁ b₂ : ℂ} (hb₂ : ‖b₂‖ < 1 / 2)
    (h0 : b₁ = 0 ∨ b₂ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (a₁ a₂ : ℂ) (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0)
      (ha₂ : ‖a₂‖ < 1 / 2), ‖a₁ - b₁‖ < η → ‖a₂ - b₂‖ < η →
        dist (p1MobInv (p1cstW τ ha0₁ ha₁ ha0₂ ha₂) (p1cdW (nodeSa_c a₁) (nodeSa_c a₂) 0))
          (p1MobInv (p1cstW τ ha0₁ ha₁ ha0₂ ha₂) (p1cdW (nodeSa_c a₁) (nodeSa_c a₂) 1)) < ε := by
  set w₀ := nodeDef212_cc b₂
  have hw₀ : ‖w₀‖ < 1 := p1prop6_norm_cc_lt hb₂
  set Ws := p1prop6CW τ w₀ hw₀
  have hF : ContinuousAt (fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) (Ws, -pt 2) :=
    contMDiff_p1MobInv.continuous.continuousAt
  obtain ⟨η₁, hη₁, hball⟩ := Metric.continuousAt_iff.1 hF (ε / 2) (half_pos hε)
  -- `G ∘ c̃` near `b₂`
  have hGc : ContinuousAt (fun a => p1prop6G (nodeDef212_cc a)) b₂ :=
    (p1prop6_continuous_G.comp nodeDef212_continuous_cc).continuousAt
  obtain ⟨η₂, hη₂, hW⟩ := Metric.continuousAt_iff.1 hGc η₁ hη₁
  -- `G` near `0`
  have hG0 : ContinuousAt p1prop6G 0 := p1prop6_continuous_G.continuousAt
  obtain ⟨θ, hθ, hGθ⟩ := Metric.continuousAt_iff.1 hG0 η₁ hη₁
  rw [p1prop6G_zero] at hGθ
  have hcc0 : ContinuousAt nodeDef212_cc 0 := nodeDef212_continuous_cc.continuousAt
  obtain ⟨η₃, hη₃, hc⟩ := Metric.continuousAt_iff.1 hcc0 θ hθ
  rw [nodeDef212_cc_zero] at hc
  refine ⟨min η₂ η₃, lt_min hη₂ hη₃, ?_⟩
  intro a₁ a₂ ha0₁ ha₁ ha0₂ ha₂ h1 h2
  have hc1 := p1prop6_norm_c_lt_one ha0₁ ha₁
  have hc2 := p1prop6_norm_c_lt_one ha0₂ ha₂
  -- the product `c₁ c₂` is small
  have hprod : ‖nodeSa_c a₁ * nodeSa_c a₂‖ < θ := by
    rw [norm_mul]
    rcases h0 with e | e
    · have h := hc (x := a₁) (by
        rw [dist_eq_norm, sub_zero]; have h1' := h1; rw [e, sub_zero] at h1'
        exact h1'.trans_le (min_le_right _ _))
      rw [dist_zero_right, nodeDef212_cc_of_ne ha0₁] at h
      calc ‖nodeSa_c a₁‖ * ‖nodeSa_c a₂‖ ≤ ‖nodeSa_c a₁‖ * 1 :=
            mul_le_mul_of_nonneg_left hc2.le (norm_nonneg _)
        _ < θ := by rw [mul_one]; exact h
    · have h := hc (x := a₂) (by
        rw [dist_eq_norm, sub_zero]; have h2' := h2; rw [e, sub_zero] at h2'
        exact h2'.trans_le (min_le_right _ _))
      rw [dist_zero_right, nodeDef212_cc_of_ne ha0₂] at h
      calc ‖nodeSa_c a₁‖ * ‖nodeSa_c a₂‖ ≤ 1 * ‖nodeSa_c a₂‖ :=
            mul_le_mul_of_nonneg_right hc1.le (norm_nonneg _)
        _ < θ := by rw [one_mul]; exact h
  have hy0 : dist (p1prop6G (nodeSa_c a₁ * nodeSa_c a₂)) (-pt 2) < η₁ :=
    hGθ (by rw [dist_zero_right]; exact hprod)
  have hy1 : dist (p1prop6G (-Complex.I * (nodeSa_c a₁ * nodeSa_c a₂))) (-pt 2) < η₁ :=
    hGθ (by rw [dist_zero_right, norm_mul, norm_neg, Complex.norm_I, one_mul]; exact hprod)
  -- the scaled triple is near `W'(w₀)`
  have hWd : dist (p1prop6CW τ (nodeSa_c a₂) hc2) Ws < η₁ := by
    refine (p1prop6_dist_CW τ hc2 hw₀).trans_lt ?_
    have h := hW (x := a₂) (by rw [dist_eq_norm]; exact h2.trans_le (min_le_left _ _))
    rwa [nodeDef212_cc_of_ne ha0₂] at h
  -- read through the scaling
  set Φ := p1propScAut (nodeSa_c a₂)⁻¹ (inv_ne_zero (nodeSa_c_ne_zero a₂))
  have hpt := p1prop6_scale_W τ ha0₁ ha₁ ha0₂ ha₂
  rw [← p1prop_mobInv_aut' _ _ Φ hpt, ← p1prop_mobInv_aut' _ _ Φ hpt, p1prop6_scale_sig0,
    p1prop6_scale_sig1]
  have d0 := hball (x := (p1prop6CW τ (nodeSa_c a₂) hc2, p1prop6G (nodeSa_c a₁ * nodeSa_c a₂)))
    (by rw [Prod.dist_eq]; exact max_lt hWd hy0)
  have d1 := hball (x := (p1prop6CW τ (nodeSa_c a₂) hc2,
      p1prop6G (-Complex.I * (nodeSa_c a₁ * nodeSa_c a₂))))
    (by rw [Prod.dist_eq]; exact max_lt hWd hy1)
  simp only at d0 d1
  have := dist_triangle_right (p1MobInv (p1prop6CW τ (nodeSa_c a₂) hc2)
      (p1prop6G (nodeSa_c a₁ * nodeSa_c a₂)))
    (p1MobInv (p1prop6CW τ (nodeSa_c a₂) hc2)
      (p1prop6G (-Complex.I * (nodeSa_c a₁ * nodeSa_c a₂))))
    (p1MobInv Ws (-pt 2))
  linarith

end MobC

/-! ## 2. Bubbling at the corner charts -/

section Family

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

lemma p1prop6_continuous_Ca (s : Fin 3) (j : Fin nC) :
    Continuous (fun q : (p1g2Psi D (.C s j)).O => q.down.1.1) :=
  continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown)

/-- **An isomorphism with an object of the smooth chart over `a₁, a₂ ≠ 0` at a corner chart**:
the map of the smooth object takes the values `κ₀`, `κ₁` at `M_{W_C}⁻¹(σ₁)`, `M_{W_C}⁻¹(σ₂)`. -/
theorem p1prop6_C_iso_sig (s : Fin 3) (j : Fin nC) (p : (p1g2Psi D .sm).O)
    (q : (p1g2Psi D (.C s j)).O)
    (f : StableMap.Iso ((p1g2Psi D .sm).obj p).1 ((p1g2Psi D (.C s j)).obj q).1)
    (h₁ : q.down.1.1.1 ≠ 0) (h₂ : q.down.1.1.2 ≠ 0) :
    p1SmU D.hAs D.δs D.h0s D.hmonos p.1 p.2.down.1
        (p1MobInv (p1cstW (p1cdTau s) h₁ (p1co_half₁ (p1cuPt q.down)) h₂
          (p1co_half₂ (p1cuPt q.down)))
          (p1cdW (nodeSa_c q.down.1.1.1) (nodeSa_c q.down.1.1.2) 0)) = p1Pt (D.κC s j) 0 ∧
    p1SmU D.hAs D.δs D.h0s D.hmonos p.1 p.2.down.1
        (p1MobInv (p1cstW (p1cdTau s) h₁ (p1co_half₁ (p1cuPt q.down)) h₂
          (p1co_half₂ (p1cuPt q.down)))
          (p1cdW (nodeSa_c q.down.1.1.1) (nodeSa_c q.down.1.1.2) 1)) = p1Pt (D.κC s j) 1 := by
  have hiff := p1cst_iso_iff_ne (D.hRC s j) isCutoff_stdCutoff (p1cdTau s) (p1cuPt q.down) h₁ h₂
    p.1 p.2.down.1 (p1SmB_lt D.hAs D.δs D.h0s D.hmonos D.rSm_le p.2.down)
  have hu := hiff.1 ⟨f.symm⟩
  have hx : ‖(p1cuPt q.down).1.2‖ < D.rC s j := (p1cuPt q.down).2.2.2
  have hIn := (D.hDC s j).2 _ hx
  have hcore := p1CMap11_core D.CC.L (D.κC s j) isCutoff_stdCutoff h₁
    (p1co_half₁ (p1cuPt q.down)) h₂ (p1co_half₂ (p1cuPt q.down)) (ntocEta D.CC (p1cuPt q.down).1.2)
  obtain ⟨e0, e1, -⟩ := p1cd11_nodeTwo q.down.1.1.1 q.down.1.1.2
  refine ⟨?_, ?_⟩
  · rw [hu]; erw [p1Mob_p1MobInv]
    change p1CMap11 D.CC.L (D.κC s j) stdCutoff q.down.1.1.1 q.down.1.1.2
      (ntocEta D.CC (p1cuPt q.down).1.2) _ = _
    rw [← e0, hcore.1 (pt 0) p1cd_not_disc_pt0]
    change p1Mob (D.κC s j) (p1cgCmp (ntExp ntCentre3 D.CC.L (ntocEta D.CC (p1cuPt q.down).1.2))
      0 (pt 0)) = _
    rw [(hIn.main (pt 0) (Or.inl rfl) (pt 0)).2 rfl, p1Mob_eval]
  · rw [hu]; erw [p1Mob_p1MobInv]
    change p1CMap11 D.CC.L (D.κC s j) stdCutoff q.down.1.1.1 q.down.1.1.2
      (ntocEta D.CC (p1cuPt q.down).1.2) _ = _
    rw [← e1, hcore.1 (pt 1) p1cd_not_disc_pt1]
    change p1Mob (D.κC s j) (p1cgCmp (ntExp ntCentre3 D.CC.L (ntocEta D.CC (p1cuPt q.down).1.2))
      0 (pt 1)) = _
    rw [(hIn.main (pt 1) (Or.inr rfl) (pt 1)).2 rfl, p1Mob_eval]

/-- **Bubbling at the corner charts**: every point `o` of the smooth chart has an open
neighbourhood `U` such that every point `q` of `C_{s,j}` over `a₁ = 0` or `a₂ = 0` has a
neighbourhood whose objects are isomorphic to no object at a point of `U`. -/
theorem p1prop6_C_near_zero (s : Fin 3) (j : Fin nC) (o : (p1g2Psi D .sm).O) :
    ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧ o ∈ U ∧ ∀ q : (p1g2Psi D (.C s j)).O,
      (q.down.1.1.1 = 0 ∨ q.down.1.1.2 = 0) → ∀ᶠ q' in 𝓝 q, ∀ p ∈ U,
        IsEmpty (StableMap.Iso ((p1g2Psi D .sm).obj p).1 ((p1g2Psi D (.C s j)).obj q').1) := by
  set c := D.κC s j
  have hg0 : 0 < dist (p1Pt c 0) (p1Pt c 1) :=
    dist_pos.2 fun e => absurd (p1Pt_injective c e) (by decide)
  obtain ⟨ρ, hρ, δ', hδ', hequi⟩ := p1prop_sm_equi D.hAs D.δs D.h0s D.hmonos o.1 o.2.down.1 hg0
  refine ⟨{p | dist p.1 o.1 < ρ ∧ ‖p.2.down.1 - o.2.down.1‖ < ρ}, ?_, ?_, ?_⟩
  · exact (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).inter
      (isOpen_lt ((p1prop_continuous_xi D).sub continuous_const).norm continuous_const)
  · refine ⟨?_, ?_⟩
    · rw [dist_self]; exact hρ
    · rw [sub_self, norm_zero]; exact hρ
  intro q hq0
  obtain ⟨η, hη, hW⟩ := p1prop6_mobInv_C (p1cdTau s) (p1co_half₂ (p1cuPt q.down)) hq0 hδ'
  have hc := p1prop6_continuous_Ca D s j
  have hN : {q' : (p1g2Psi D (.C s j)).O | ‖q'.down.1.1.1 - q.down.1.1.1‖ < η ∧
      ‖q'.down.1.1.2 - q.down.1.1.2‖ < η} ∈ 𝓝 q := by
    refine IsOpen.mem_nhds ((isOpen_lt ((continuous_fst.comp hc).sub continuous_const).norm
      continuous_const).inter (isOpen_lt ((continuous_snd.comp hc).sub continuous_const).norm
      continuous_const)) ⟨?_, ?_⟩
    · rw [sub_self, norm_zero]; exact hη
    · rw [sub_self, norm_zero]; exact hη
  filter_upwards [hN] with q' ⟨hq1, hq2⟩ p ⟨hp1, hp2⟩
  refine ⟨fun f => ?_⟩
  by_cases h0 : q'.down.1.1.1 = 0 ∨ q'.down.1.1.2 = 0
  · exact (p1cst_isEmpty_zero (D.hRC s j) isCutoff_stdCutoff (p1cdTau s) (p1cuPt q'.down) h0
      (p1nst_sm_nodes (hAs := D.hAs) p.1 p.2.down.1
        (p1SmB_lt D.hAs D.δs D.h0s D.hmonos D.rSm_le p.2.down) _)).false f.symm
  push Not at h0
  obtain ⟨e0, e1⟩ := p1prop6_C_iso_sig D s j p q' f h0.1 h0.2
  have hd := hW q'.down.1.1.1 q'.down.1.1.2 h0.1 (p1co_half₁ (p1cuPt q'.down)) h0.2
    (p1co_half₂ (p1cuPt q'.down)) hq1 hq2
  have h := hequi p.1 p.2.down.1 hp1 hp2 _ _ hd
  exact lt_irrefl _ (lt_of_eq_of_lt (congrArg₂ dist e0.symm e1.symm) h)

/-- **The field `ends` of `P1G2Proper` at the corner charts**, at every point of the smooth
chart: over `a₁ = 0` or `a₂ = 0` by `p1prop6_C_near_zero`, over `a₁, a₂ ≠ 0` off the overlap
by `p1prop_endsGlC`. -/
theorem p1prop6_ends_C (s : Fin 3) (j : Fin nC) (o : (p1g2Psi D .sm).O) :
    ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D (.C s j)) U := by
  obtain ⟨U₁, hU₁, hoU₁, hZ⟩ := p1prop6_C_near_zero D s j o
  obtain ⟨U₂, hU₂, hoU₂, hG⟩ := p1prop_endsGlC D s j o
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hoU₁, hoU₂⟩, fun q _ hE => ?_⟩
  by_cases h0 : q.down.1.1.1 = 0 ∨ q.down.1.1.2 = 0
  · filter_upwards [hZ q h0] with q' h p hp
    exact h p hp.1
  · push Not at h0
    have hV : q ∉ p1g2V D (.C s j) := by
      rintro ⟨z, ⟨f⟩⟩
      exact (hE z).false f.symm
    filter_upwards [hG q h0.1 h0.2 hV] with q' h p hp
    exact h p hp.2

end Family

end GWMemoir
