import GWMemoir.P1NGluArea

/-!
# The objects of a ghost-bubble chart of `Z_{0,3}(ℙ¹)` over `a ≠ 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (Definition 3.9, p. 70:
the uniformizer `(a, η) ↦ (S_a, ⊕_a exp_u(η))`) and Definition 1.4, for Theorem 1.12 with genus
`0`, three marked points and `Q = ℙ¹ = S²`.  This file assembles the regularity
(`GWMemoir.P1NGluReg`) and the area (`GWMemoir.P1NGluArea`) of the glued map

  `w = p1NMapSa L c β a η = M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹ : S_a → S²`

into the stable map `(S_a, w)` with three marked points, and computes `w` at the marked points.

* `P1NGluAdm L ρ d η`: the hypotheses on the section `η` collected: `P1NGluNeck`, `P1NGluMain`
  and, for some cut-off and radii with the thresholds of `p1NGlu_areaSa`, `P1NGluFar`.  It holds
  for `η = 0` (`p1NGluAdm_zero`);
* `p1ng_small_of`: `2 e^{-πR} < ρ` for every `0 < |a| < 1/2` if `2 e^{-2π} < ρ`;
* **`p1NGluObj`**: the object `p1NObjSa s a d (p1NMapSa L c β a η)` for an admissible `η` and
  `2 e^{-πR} < ρ`, `R = glLength a`;
* **`p1NGluObj_marked_main`**, **`p1NGluObj_marked_ghost0`**, **`p1NGluObj_marked_ghost1`**:
  the values of its map at the three marked points are those of `p1NMap0 L c η = M_c ∘
  exp_{u₀}(η)` at the marked points `(e₀, main)`, `(e₀, ghost)`, `(e₁, ghost)` of the nodal
  domain;
* `P1NGluFam L ρ d r`: every `η_x` with `‖x‖ < r` is admissible; **`p1NGluObjEta`**: the object
  of a point `(a, x)` of the set `O` of the chart with `a ≠ 0`, and its values at the marked
  points (`p1NGluObjEta_marked`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The admissible sections -/

/-- **The hypotheses on a section `η` along `u₀`** for the object over `a ≠ 0`: the reading
`ζ` of `η` at the node (`P1NGluNeck`), the regularity of `exp_{u₀}(η)` on the main sphere
(`P1NGluMain`), and its `C¹`-distance to the identity near `-e₂` (`P1NGluFar`) for a cut-off and
radii with `0 ≤ ε < r₀ < r₁ ≤ r₂`, `r₁ ≤ 2` and `ε (1 + L_θ) ≤ p1ngRho r₂`. -/
structure P1NGluAdm (L : LocalAddition E2 S2) (ρ d : ℝ) (η : Section E2 twoSpheres) : Prop where
  neck : ∃ ζ : twoSpheres.S → E2, P1NGluNeck ρ d η ζ
  main : P1NGluMain L η
  far : ∃ (θ : E2 → ℝ) (r₀ r₁ r₂ Lθ ε : ℝ), P1NGluCut r₁ r₂ Lθ θ ∧
    P1NGluFar (fun y : S2 => p1NPre L η (Sum.inl y)) r₀ r₂ ε ∧ 0 ≤ ε ∧ 0 ≤ Lθ ∧ ε < r₀ ∧
      r₀ < r₁ ∧ r₁ ≤ r₂ ∧ r₁ ≤ 2 ∧ ε * (1 + Lθ) ≤ p1ngRho r₂

/-- The zero section is admissible, for `ρ > 0` and `d < 2π`. -/
theorem p1NGluAdm_zero (L : LocalAddition E2 S2) {ρ d : ℝ} (hρ : 0 < ρ) (hd : d < 2 * Real.pi) :
    P1NGluAdm L ρ d (0 : Section E2 twoSpheres) := by
  obtain ⟨θ, Lθ, hLθ, hC⟩ := p1ngA_exists_cut (r₁ := 1) (r₂ := 2) one_pos one_lt_two
  refine ⟨⟨0, p1NGluNeck_zero hρ hd⟩, p1NGluMain_zero L, θ, 1 / 2, 1, 2, Lθ, 0, hC, ?_,
    le_rfl, hLθ, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · rw [p1NPre_zero]
    exact p1NGluFar_id (by norm_num) le_rfl
  · rw [zero_mul]; exact (p1ngRho_pos 2).le

/-- `2 e^{-πR} < ρ` for all `0 < |a| < 1/2`, if `2 e^{-2π} < ρ`. -/
lemma p1ng_small_of {ρ : ℝ} (hρ : 2 * Real.exp (-(2 * Real.pi)) < ρ) {a : ℂ} (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) : 2 * Real.exp (-Real.pi * glLength a) < ρ := by
  have hR := Neck.two_le_glLength ha0 ha
  have h : Real.exp (-Real.pi * glLength a) ≤ Real.exp (-(2 * Real.pi)) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  linarith

/-! ## 2. The object -/

section Obj

variable {L : LocalAddition E2 S2} {ρ d : ℝ} {η : Section E2 twoSpheres} {β : ℝ → ℝ}
  (hβ : IsCutoff β) (hL : P1NAffine L ρ) (c : p1Conf3) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
  (hρ : 2 * Real.exp (-Real.pi * glLength a) < ρ) (hadm : P1NGluAdm L ρ d η)

include hβ hL hρ hadm in
/-- The regularity of the glued map of an admissible section. -/
theorem P1NGluAdm.regSa : P1NRegSa a ha0 ha (p1NMapSa L c β a η) := by
  obtain ⟨ζ, hN⟩ := hadm.neck
  exact p1NGlu_regSa hβ hL c ha0 ha hρ hN hadm.main

include hβ hL hρ hadm in
/-- The area of the glued map of an admissible section is `≥ 0`. -/
theorem P1NGluAdm.areaSa : P1NAreaSa a ha0 ha (p1NMapSa L c β a η) := by
  obtain ⟨ζ, hN⟩ := hadm.neck
  obtain ⟨θ, r₀, r₁, r₂, Lθ, ε, hC, hF, hε, hLθ, h0, h01, h12, hr₁, hth⟩ := hadm.far
  exact p1NGlu_areaSa hβ hL c ha0 ha hρ hN hadm.main hC hF hε hLθ h0 h01 h12 hr₁ hth

/-- **The object over `a ≠ 0`** of the stratum `s`, for an admissible section `η` and
`2 e^{-πR} < ρ`: the stable map `(S_a, M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹)` of class `(3, d')` with
three marked points. -/
def p1NGluObj (s : Fin 3) (d' : ℝ) : StableMap omS2 3 3 d' :=
  p1NObjSa s a ha0 ha d' (p1NMapSa L c β a η) (hadm.regSa hβ hL c ha0 ha hρ)
    (hadm.areaSa hβ hL c ha0 ha hρ)

@[simp] lemma p1NGluObj_u (s : Fin 3) (d' : ℝ) :
    (p1NGluObj hβ hL c ha0 ha hρ hadm s d').u = p1NMapSa L c β a η := rfl

lemma p1NGluObj_dom (s : Fin 3) (d' : ℝ) :
    (p1NGluObj hβ hL c ha0 ha hρ hadm s d').dom = p1NDomSa s a ha0 ha := rfl

end Obj

/-! ## 3. The values at the marked points -/

section Marked

variable {L : LocalAddition E2 S2} {ρ d : ℝ} {η : Section E2 twoSpheres} {ζ : twoSpheres.S → E2}
  {β : ℝ → ℝ} {a : ℂ}

/-- `Ψ_a⁻¹(x) = y` from `Ψ_a(y) = x`. -/
lemma p1ng_mobInv_eq (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {x y : S2}
    (h : nodeSa_mob (nodeSa_c a) y = x) : nodeSa_mobInv (nodeSa_c a) x = y := by
  rw [← h]
  exact nodeSa_mobInv_mob (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha) y

/-- The glued map at `e₀` of the main sphere: `⊕_a W (e₀) = W(e₀)`. -/
lemma p1NGl_pt0 (hβ : IsCutoff β) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (W : twoSpheres.S → S2) :
    p1NGl β a W (pt 0) = W (Sum.inl (pt 0)) := by
  refine p1NGl_of_far hβ a W (Or.inr ?_)
  rw [p1ng_norm_phi (pt_ne_neg 0), nodeU_chart_pt0, norm_one, mul_one]
  have hR := Neck.two_le_glLength ha0 ha
  have h : Real.exp (-Real.pi * glLength a) < 1 :=
    (Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])).trans_eq Real.exp_zero
  linarith

/-- **The glued map on the circle `|z| = |c(a)|`**, the image of the equator of the ghost
sphere: `⊕_a exp_{u₀}(η) (χ⁻¹(w)) = exp_{u₀}(η)(χ⁻¹(c(a)/w), ghost)`. -/
lemma p1NGl_ghost (hβ : IsCutoff β) (hL : P1NAffine L ρ) (hN : P1NGluNeck ρ d η ζ)
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (hρ : 2 * Real.exp (-Real.pi * glLength a) < ρ) {w : ℂ}
    (hw : ‖w‖ = ‖nodeSa_c a‖) :
    p1NGl β a (p1NPre L η) (nodeU_chart.symm w) =
      p1NPre L η (Sum.inr (nodeU_chart.symm (nodeSa_c a / w))) := by
  have hR := Neck.two_le_glLength ha0 ha
  have hpi := Real.pi_pos
  have hw0 : w ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hw
    exact nodeSa_c_ne_zero a (norm_eq_zero.1 hw.symm)
  have hy : nodeU_chart.symm w ≠ -pt 2 := nodeSa_chi_symm_ne w
  have hnc : ‖w‖ = Real.exp (-2 * Real.pi * (glLength a + 2)) := by rw [hw, nodeSa_norm_c]
  have hlt : ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm w)‖ < ρ := by
    rw [p1ng_norm_phi hy, nodeSa_chi_chi_symm, hnc]
    have h : Real.exp (-2 * Real.pi * (glLength a + 2)) ≤ Real.exp (-Real.pi * glLength a) :=
      Real.exp_le_exp.2 (by nlinarith)
    linarith
  have hb : nodeSec_b β (glLength a) w = 0 :=
    nodeSec_b_eq_zero hβ (by
      rw [hnc]; exact Real.exp_le_exp.2 (by nlinarith))
  rw [p1NGl_eq_neck hL hN β a hy hlt, nodeSec_G_chi, if_neg hw0, nodeSa_chi_chi_symm, hb,
    zero_smul, zero_smul, zero_add, zero_add, sub_zero, one_smul]
  obtain ⟨h1, h2⟩ := p1ng_pre_inr hL hN (nodeU_chart.symm (nodeSa_c a / w))
  rw [← h2]
  exact (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).left_inv h1

variable (hβ : IsCutoff β) (hL : P1NAffine L ρ) (c : p1Conf3) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
  (hρ : 2 * Real.exp (-Real.pi * glLength a) < ρ)

include hβ ha0 ha in
/-- **The glued map at the marked point of the main sphere**:
`w(e₀) = M_c(exp_{u₀}(η)(e₀, main))`. -/
theorem p1NMapSa_main (η : Section E2 twoSpheres) :
    p1NMapSa L c β a η (pt 0) = p1NMap0 L c η (Sum.inl (pt 0)) := by
  have h0 : nodeSa_mob (nodeSa_c a) (pt 0) = pt 0 := nodeSa_Psi_marked ha0 ha 0
  change p1Mob c (p1NGl β a (p1NPre L η) (nodeSa_mobInv (nodeSa_c a) (pt 0))) = _
  rw [p1ng_mobInv_eq ha0 ha h0, p1NGl_pt0 hβ ha0 ha]
  rfl

include hβ hL hρ ha0 ha in
/-- **The glued map at the first marked point of the ghost sphere**:
`w(e₂) = M_c(exp_{u₀}(η)(e₀, ghost))`. -/
theorem p1NMapSa_ghost0 (hN : P1NGluNeck ρ d η ζ) :
    p1NMapSa L c β a η (pt 2) = p1NMap0 L c η (Sum.inr (pt 0)) := by
  have h0 : nodeSa_mob (nodeSa_c a) (nodeU_chart.symm (nodeSa_c a * sig (pt 0))) = pt 2 :=
    nodeSa_Psi_marked ha0 ha 2
  rw [nodeSa_sig_pt0, mul_one] at h0
  change p1Mob c (p1NGl β a (p1NPre L η) (nodeSa_mobInv (nodeSa_c a) (pt 2))) = _
  rw [p1ng_mobInv_eq ha0 ha h0, p1NGl_ghost hβ hL hN ha0 ha hρ rfl,
    div_self (nodeSa_c_ne_zero a), nodeSa_chi_symm_one]
  rfl

include hβ hL hρ ha0 ha in
/-- **The glued map at the second marked point of the ghost sphere**:
`w(χ⁻¹(κ(c(a)))) = M_c(exp_{u₀}(η)(e₁, ghost))`. -/
theorem p1NMapSa_ghost1 (hN : P1NGluNeck ρ d η ζ) :
    p1NMapSa L c β a η (nodeU_chart.symm (nodeSa_kappa (nodeSa_c a))) =
      p1NMap0 L c η (Sum.inr (pt 1)) := by
  have h0 : nodeSa_mob (nodeSa_c a) (nodeU_chart.symm (nodeSa_c a * sig (pt 1))) =
      nodeU_chart.symm (nodeSa_kappa (nodeSa_c a)) := nodeSa_Psi_marked ha0 ha 3
  rw [nodeSa_sig_pt1] at h0
  have hn : ‖nodeSa_c a * -Complex.I‖ = ‖nodeSa_c a‖ := by
    rw [norm_mul, norm_neg, Complex.norm_I, mul_one]
  have hdiv : nodeSa_c a / (nodeSa_c a * -Complex.I) = Complex.I := by
    have hc := nodeSa_c_ne_zero a
    field_simp
    rw [Complex.I_sq]
  change p1Mob c (p1NGl β a (p1NPre L η) (nodeSa_mobInv (nodeSa_c a) _)) = _
  rw [p1ng_mobInv_eq ha0 ha h0, p1NGl_ghost hβ hL hN ha0 ha hρ hn, hdiv, nodeSa_chi_symm_I]
  rfl

variable (hadm : P1NGluAdm L ρ d η)

/-- **The object at the marked point on the main sphere.** -/
theorem p1NGluObj_marked_main (s : Fin 3) (d' : ℝ) :
    (p1NGluObj hβ hL c ha0 ha hρ hadm s d').u ((p1NDomSa s a ha0 ha).marked (p1NMain s)) =
      p1NMap0 L c η ((p1NDom0 s).marked (p1NMain s)) := by
  rw [p1NGluObj_u, p1NDomSa_marked_main, p1NDom0_marked_main]
  exact p1NMapSa_main hβ c ha0 ha η

/-- **The object at the first marked point on the ghost sphere.** -/
theorem p1NGluObj_marked_ghost0 (s : Fin 3) (d' : ℝ) :
    (p1NGluObj hβ hL c ha0 ha hρ hadm s d').u ((p1NDomSa s a ha0 ha).marked (p1NGhost s 0)) =
      p1NMap0 L c η ((p1NDom0 s).marked (p1NGhost s 0)) := by
  obtain ⟨ζ, hN⟩ := hadm.neck
  rw [p1NGluObj_u, p1NDomSa_marked_ghost0, p1NDom0_marked_ghost0]
  exact p1NMapSa_ghost0 hβ hL c ha0 ha hρ hN

/-- **The object at the second marked point on the ghost sphere.** -/
theorem p1NGluObj_marked_ghost1 (s : Fin 3) (d' : ℝ) :
    (p1NGluObj hβ hL c ha0 ha hρ hadm s d').u ((p1NDomSa s a ha0 ha).marked (p1NGhost s 1)) =
      p1NMap0 L c η ((p1NDom0 s).marked (p1NGhost s 1)) := by
  obtain ⟨ζ, hN⟩ := hadm.neck
  rw [p1NGluObj_u, p1NDomSa_marked_ghost1, p1NDom0_marked_ghost1]
  exact p1NMapSa_ghost1 hβ hL c ha0 ha hρ hN

end Marked

/-! ## 4. The objects of the points of `O` -/

section Eta

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono)

/-- **The hypothesis on the sections of `E_{u₀}`**: for every `x ∈ E_{u₀}` with `‖x‖ < r` the
section `η_x` is admissible.  The zero section is admissible (`p1NGluAdm_zero`), and `η_0 = 0`. -/
def P1NGluFam (L : LocalAddition E2 S2) (ρ d r : ℝ) : Prop :=
  ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r → P1NGluAdm L ρ d (p1NEta hA δ h0 hmono hD x)

/-- The hypothesis at the centre: `η_0` is admissible. -/
theorem p1NGluAdm_eta_zero (L : LocalAddition E2 S2) {ρ d : ℝ} (hρ : 0 < ρ)
    (hd : d < 2 * Real.pi) : P1NGluAdm L ρ d (p1NEta hA δ h0 hmono hD 0) := by
  rw [p1NEta_zero]
  exact p1NGluAdm_zero L hρ hd

variable (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {L : LocalAddition E2 S2} {ρ d r : ℝ} (hL : P1NAffine L ρ) (c : p1Conf3)
  (hfam : P1NGluFam hA δ h0 hmono hD L ρ d r)

/-- **The object of a point `(a, x)` of `O` with `a ≠ 0`**, of the stratum `s`, for
`2 e^{-πR} < ρ`: the stable map `(S_a, M_c ∘ ⊕_a exp_{u₀}(η_x) ∘ Ψ_a⁻¹)`. -/
def p1NGluObjEta {x : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0}
    (hx : x ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1 ≠ 0)
    (hρ : 2 * Real.exp (-Real.pi * glLength x.1) < ρ) (s : Fin 3) (d' : ℝ) :
    StableMap omS2 3 3 d' :=
  p1NGluObj hβ hL c ha0
    (saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 hx).1) hρ
    (hfam x.2 ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 hx).2.2) s d'

variable {x : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0}
  (hx : x ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1 ≠ 0)
  (hρ : 2 * Real.exp (-Real.pi * glLength x.1) < ρ)

@[simp] lemma p1NGluObjEta_u (s : Fin 3) (d' : ℝ) :
    (p1NGluObjEta hA δ h0 hmono hD hG hσ hδ0 hβ hL c hfam hx ha0 hρ s d').u =
      p1NMapSa L c β x.1 (p1NEta hA δ h0 hmono hD x.2) := rfl

lemma p1NGluObjEta_dom (s : Fin 3) (d' : ℝ) :
    (p1NGluObjEta hA δ h0 hmono hD hG hσ hδ0 hβ hL c hfam hx ha0 hρ s d').dom =
      p1NDomSa s x.1 ha0 (saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 hx).1) :=
  rfl

/-- **The values of the object of `(a, x)` at the three marked points**: those of
`M_c ∘ exp_{u₀}(η_x)` at the marked points of the nodal domain. -/
theorem p1NGluObjEta_marked (s : Fin 3) (d' : ℝ) :
    let ha := saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 hx).1
    let o := p1NGluObjEta hA δ h0 hmono hD hG hσ hδ0 hβ hL c hfam hx ha0 hρ s d'
    let u₀ := p1NMap0 L c (p1NEta hA δ h0 hmono hD x.2)
    o.u ((p1NDomSa s x.1 ha0 ha).marked (p1NMain s)) = u₀ ((p1NDom0 s).marked (p1NMain s)) ∧
      o.u ((p1NDomSa s x.1 ha0 ha).marked (p1NGhost s 0)) =
        u₀ ((p1NDom0 s).marked (p1NGhost s 0)) ∧
      o.u ((p1NDomSa s x.1 ha0 ha).marked (p1NGhost s 1)) =
        u₀ ((p1NDom0 s).marked (p1NGhost s 1)) :=
  ⟨p1NGluObj_marked_main hβ hL c ha0 _ hρ _ s d', p1NGluObj_marked_ghost0 hβ hL c ha0 _ hρ _ s d',
    p1NGluObj_marked_ghost1 hβ hL c ha0 _ hρ _ s d'⟩

end Eta

end GWMemoir
