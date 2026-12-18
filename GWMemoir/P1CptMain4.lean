import GWMemoir.P1CptMain2
import GWMemoir.P1CptEtaCont
import GWMemoir.P1CptEtaCObj

/-!
# Gromov compactness for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the family `Θ_N` on the charts at a ghost bubble

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 and §3.2, Theorem 1.12
(p. 9), Remark 4.10: the chart-level content of the family `Θ_N` of `P1CptFamilies`
(`GWMemoir.P1CptMain3`).

For the chart `N_s` at the centre `Q = (k, e_m, q)` and radius `r`, the point
`x(a) = (a, π_a τ(c(a)))` of the parameter set `O_r` (`p1ceX`, `GWMemoir.P1CptEtaObj`) does not
depend on `Q`, and the chart object `p1nfObj s h x(a)` is `M_Q ∘ (glued identity on S_a)`.

## What is formalized

* **`p1cm_N_chart_cfg`**: for `δ₀ < 2π`, necks starting at `s₀ ≥ 0` and `r > 0` there is `ε > 0`
  such that `x(a) ∈ O_r` for `|a| < ε`, `a ↦ x(a)` is continuous on `|a| < ε`, and for every
  parameter `z = (k, q, a)` of `P1cmNDom m` with `|a| < ε` and every radius of the chart at
  `Q = (k, e_m, q)`, the marked values of the chart object at `x(a)`, in the order
  `p1cptNP s`, are `p1cmNTrip m z`.

* `p1cmObjEv`, `p1cm_NP_objEv`, `p1cm_CP_objEv`: the marked values of a stable map in the orders
  of the strata.
* **`p1cm_C_chart_cfg`**: the same for the corner charts `p1CornerUnif` with labelling
  `p1cdTau m` at the centre `(e_i, e_j, q)` and the point `x(a) = (a, π_a τ(a)) ∈ O_C`
  (`p1cecX`, `GWMemoir.P1CptEtaCObj`), `a = (a₁, a₂)` small, `a₁ = 0` and `a₂ = 0` included: the
  marked values in the order `p1cptCP m` are `p1cmCTrip i j z`.
* `p1cm_N_chart_witness`, `p1cm_C_chart_witness`: charts satisfying all hypotheses.

So `sol_n` of `P1CptFamilies` holds for the classes of the objects `p1nfObj s h x(a)` (once they
are zeros, `p1NMapSa_dbar_zero_iff_gl` and the filled section of `GWMemoir.NTBundleG3`), the chart
point depends continuously on `z`, and the remaining part of `cont_n` is the continuity in the
centre `Q`: the class of `p1nfObj s h_Q x` in the orbit space of the model depends continuously on
`(Q, x)`, which is what the transitions `N_s(Q) ↔ N_s(Q')` of the cover provide.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-- **The three marked values of a stable map** as a point of `(S²)³`. -/
def p1cmObjEv {k : ℕ} {δ : ℝ} (o : StableMap omS2 3 k δ) : S2 × S2 × S2 :=
  (o.u (o.dom.marked 0), o.u (o.dom.marked 1), o.u (o.dom.marked 2))

lemma p1cm_V_triple (f : Fin 3 → S2) : p1cptV (f 0, f 1, f 2) = f := by
  funext i; fin_cases i <;> rfl

lemma p1cm_NP_triple (s : Fin 3) (f : Fin 3 → S2) :
    p1cptNP s (f 0, f 1, f 2) = (f (p1NMain s), f (p1NGhost s 0), f (p1NGhost s 1)) := by
  rw [p1cptNP, p1cm_V_triple]

lemma p1cm_NP_objEv {k : ℕ} {δ : ℝ} (s : Fin 3) (o : StableMap omS2 3 k δ) :
    p1cptNP s (p1cmObjEv o) = (o.u (o.dom.marked (p1NMain s)), o.u (o.dom.marked (p1NGhost s 0)),
      o.u (o.dom.marked (p1NGhost s 1))) :=
  p1cm_NP_triple s fun i => o.u (o.dom.marked i)

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {m₁ : ℝ} (hM : EtaGRad A m₁)

include hδ0 in
/-- **The chart-level family of `N_s`** (`p1cm_N_chart_cfg`): for `δ₀ < 2π`, `s₀ ≥ 0` and
`r > 0` there is `ε > 0` such that `x(a) ∈ O_r` for `|a| < ε`, `a ↦ x(a)` is continuous on
`|a| < ε`, and for every parameter `z = (k, q, a) ∈ P1cmNDom m` with `|a| < ε` and every radius
`r` of the chart at `Q = (k, e_m, q)`, the marked values of the chart object at `x(a)` are
`p1cmNTrip m z` in the order `p1cptNP s`. -/
theorem p1cm_N_chart_cfg (hs0 : ∀ j, 0 ≤ A.s0 j) (hδ : δ 0 < 2 * Real.pi) {r : ℝ}
    (hr : 0 < r) :
    ∃ ε > 0, ∃ hO : ∀ a : ℂ, ‖a‖ < ε →
        p1ceX hA δ h0 hmono hD hG hσ hβ hM a ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r,
      ContinuousOn (p1ceX hA δ h0 hmono hD hG hσ hβ hM) (ball 0 ε) ∧
      ∀ (s m : Fin 3) (z : S2 × S2 × ℂ) (hz : P1cmNDom m z)
        (h : P1NFRad hA δ h0 hmono hD ⟨(z.1, pt m, z.2.1), hz.1⟩ r) (ha : ‖z.2.2‖ < ε),
        p1cptNP s (p1cmObjEv (p1nfObj s h
          ⟨p1ceX hA δ h0 hmono hD hG hσ hβ hM z.2.2, hO _ ha⟩)) = p1cmNTrip m z := by
  obtain ⟨ε₀, hε₀, hO⟩ := p1ce_mem_O hA δ h0 hmono hD hG hσ hδ0 hβ hM hδ hr
  refine ⟨min ε₀ (saA1 hG), lt_min hε₀ (saA1_pos hG),
    fun a ha => hO a (ha.trans_le (min_le_left _ _)), ?_, ?_⟩
  · exact (p1ce_continuousOn_X hA δ h0 hmono hD hG hσ hδ0 hβ hM hδ).mono
      (ball_subset_ball (min_le_right _ _))
  · intro s m z hz h ha
    set c : p1Conf3 := ⟨(z.1, pt m, z.2.1), hz.1⟩ with hc
    obtain ⟨v0, v1, v2⟩ := p1ce_ev hA δ h0 hmono hD hG hσ hβ hM hs0 s c hz.2
    rw [p1cm_NP_objEv, p1nfObj_ev s h _ (p1NMain s), p1nfObj_ev s h _ (p1NGhost s 0),
      p1nfObj_ev s h _ (p1NGhost s 1)]
    change (p1nfEv hA δ h0 hmono hD s c (p1ceX hA δ h0 hmono hD hG hσ hβ hM z.2.2).2 (p1NMain s),
      p1nfEv hA δ h0 hmono hD s c (p1ceX hA δ h0 hmono hD hG hσ hβ hM z.2.2).2 (p1NGhost s 0),
      p1nfEv hA δ h0 hmono hD s c (p1ceX hA δ h0 hmono hD hG hσ hβ hM z.2.2).2
        (p1NGhost s 1)) = _
    rw [v0, v1, v2, p1cmNTrip, p1cfMob_of hz.1, p1cfMob_of hz.1, p1Mob_eval]
    rfl

/-- **Witness** for the hypotheses of `p1cm_N_chart_cfg`: an atlas of the constant map `e₂` with
the standard neck charts, gluing charts, the stabilization point in a disc and `s₀ = 1 ≥ 0`, the
weights `nodeWeights` with `δ₀ < 2π`, a depth `m₁` with `EtaGRad`, and a radius `P1NFRad` at
every centre; the parameter `(e₀, e₂, 0)` lies in `P1cmNDom 1`. -/
theorem p1cm_N_chart_witness :
    (∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hG : GlueCharts A), P1NSigDisc A ∧ (∀ j, 0 ≤ A.s0 j) ∧ (∃ m₁, EtaGRad A m₁) ∧
      ∀ c : p1Conf3, ∃ r, P1NFRad hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
        (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) c r) ∧
      nodeWeights 0 < 2 * Real.pi ∧ P1cmNDom 1 ((pt 0 : S2), (pt 2 : S2), (0 : ℂ)) := by
  obtain ⟨A, hA, hG, hσ, h1, hR⟩ := p1nf_exists_chart
  refine ⟨⟨A, hA, hG, hσ, fun j => by rw [h1 j]; norm_num, exists_etaGRad hG, hR⟩,
    nodeWeights_spec.2.2 0, p1cm_NDom_witness⟩

/-! ## The corner families -/

lemma p1cm_CP_objEv {k : ℕ} {δ : ℝ} (m : Fin 3) (o : StableMap omS2 3 k δ) :
    p1cptCP m (p1cmObjEv o) = (o.u (o.dom.marked m), o.u (o.dom.marked (p1cdTau m 0)),
      o.u (o.dom.marked (p1cdTau m 1))) := by
  rw [p1cptCP, p1cmObjEv, p1cm_V_triple (fun i => o.u (o.dom.marked i))]

section Corner

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {m₁ : ℝ} (hM : P1cecRad C.A m₁)

/-- **The chart-level family of the corners** (`p1cm_C_chart_cfg`): for `r > 0` there is
`ε > 0` such that `x(a) = (a, π_a τ(a)) ∈ O_C` for `|a| < ε` (`a = (a₁, a₂)`, both `0` allowed),
and for every parameter `z = (q, a₁, a₂) ∈ P1cmCDom i j` with `|a| < ε` and every radius `r` of
the corner chart with labelling `p1cdTau m` at the centre `(e_i, e_j, q)`, the marked values of
the chart object at `x(a)`, in the order `p1cptCP m`, are `p1cmCTrip i j z`. -/
theorem p1cm_C_chart_cfg {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∃ hO : ∀ a : ℂ × ℂ, ‖a‖ < ε → p1cecX C hβ hM a ∈ p1cuO C hβ r,
      ∀ (m i j : Fin 3) (z : S2 × ℂ × ℂ) (hz : P1cmCDom i j z)
        (ha : ‖((z.2.1, z.2.2) : ℂ × ℂ)‖ < ε) (hR : P1coRad C ⟨(pt i, pt j, z.1), hz.1⟩ r)
        (hD : P1csgRad C r),
        p1cptCP m (p1cmObjEv ((p1CornerUnif C h1 hL hβ hR hD (p1cdTau m)).obj
          (ULift.up ⟨p1cecX C hβ hM (z.2.1, z.2.2), hO _ ha⟩)).1) = p1cmCTrip i j z := by
  obtain ⟨ε₀, hε₀, hO⟩ := p1cec_mem_O C hβ hM hr
  refine ⟨ε₀, hε₀, hO, fun m i j z hz ha hR hD => ?_⟩
  set κ : p1Conf3 := ⟨(pt i, pt j, z.1), hz.1⟩ with hκ
  set w : (p1CornerUnif C h1 hL hβ hR hD (p1cdTau m)).O :=
    ULift.up ⟨p1cecX C hβ hM (z.2.1, z.2.2), hO _ ha⟩
  have hev : ∀ l, ((p1CornerUnif C h1 hL hβ hR hD (p1cdTau m)).obj w).1.u
      (((p1CornerUnif C h1 hL hβ hR hD (p1cdTau m)).obj w).1.dom.marked l) =
      p1Mob κ (nodeU_chart.symm (p1cecTgt (nodeDef212_cc z.2.1) (nodeDef212_cc z.2.2)
        (p1cdTau m l))) := fun l => by
    refine (congrFun (congrArg ULift.down (p1CornerUnif_ev C h1 hL hβ hR hD (p1cdTau m) w)) l).trans
      ?_
    change p1cEv C κ (p1cdTau m) (p1cecX C hβ hM (z.2.1, z.2.2)) l = _
    exact p1cec_ev C hβ hM κ (p1cdTau m) hz.2.1 hz.2.2 l
  rw [p1cm_CP_objEv, hev, hev, hev, p1cdTau_self, p1cdTau, Equiv.swap_apply_self,
    Equiv.swap_apply_self, p1cmCTrip, p1cfMob_of hz.1, p1cfMob_of hz.1, p1cfMob_of hz.1]
  rfl

end Corner

/-- **Witness** for the hypotheses of `p1cm_C_chart_cfg`: a chain chart with `s₀ = 1` and the
local addition `p1NLoc`, a depth `m₁` with `P1cecRad`, and for every centre and cut-off a radius
with `P1coRad` and `P1csgRad`; the parameter `(e₂, 0, 0)` lies in `P1cmCDom 0 1`. -/
theorem p1cm_C_chart_witness :
    (∃ (C : NTChart chain3 ntCentre3) (_ : ∀ j, C.A.s0 j = 1) (_ : C.L = p1NLoc),
      (∃ m₁, P1cecRad C.A m₁) ∧ ∀ (κ : p1Conf3) {β : ℝ → ℝ} (_ : IsCutoff β), ∃ r,
        P1coRad C κ r ∧ P1csgRad C r) ∧ P1cmCDom 0 1 ((pt 2 : S2), (0 : ℂ), (0 : ℂ)) := by
  obtain ⟨C, h1, hL, H⟩ := p1cEv_exists_chart
  refine ⟨⟨C, h1, hL, exists_p1cecRad C.hG, fun κ β hβ => ?_⟩, p1cm_CDom_witness⟩
  obtain ⟨r, -, hR, hD, -⟩ := H κ hβ
  exact ⟨r, hR, hD⟩

end GWMemoir
