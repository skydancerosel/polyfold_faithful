import GWMemoir.P1GlGl52

/-!
# The corner charts at glued points into a model at a smooth centre: the base points
`Θ_C⁻¹(eⱼ)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1GlGl52`.

At a point `x = ((a₁, a₂), x')` of the corner chart with `0 < |a₁|, |a₂| < 1/2`, write
`Θ_C = Θ_C(a₁, a₂) = S_{a₁} ∘ M_{W(a₂)}` and `P_x` for the map of the main sphere (`p1g52P`).

* `p1g53_gl_local`: the glued map of type `11` at `z` with `z` of height `< 1/2` and `S_{a₁} z` of
  height `≤ 4/5` is `ex(S_{a₁} z, η(A S_{a₁} z))`;
* **`p1g53_Tx_local`**: away from the necks, `T_x(y) = M_κ(P_x(Θ_C y))`;
* `p1g53_ht_neg`: `S_{a₁}⁻¹(eⱼ)` has height `≤ 0`; **`p1g53_Tx_Ys`**: `T_x(Θ_C⁻¹ eⱼ) = M_κ(eⱼ)`
  for a chart with the constraints at `A e₀`, `A e₁`;
* **`p1g53_Tx_mfderiv_inj`**: under the radius condition `P1g52Rad eⱼ` at a radius `> ‖x'‖`,
  `T_x` is differentiable at `Θ_C⁻¹ eⱼ` with an injective derivative;
* **`p1g53_base`**: the base point `ψ_{zᵢ}(Θ_C⁻¹ eⱼ)` for `W_v` at a centre where `T_x` is
  represented (as `p1g40_base`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The glued map away from the necks -/

/-- **The glued map of type `11` away from the necks.** -/
theorem p1g53_gl_local {L : LocalAddition E2 S2} {η : Section E2 chain3.X} {a₁ a₂ : ℂ}
    (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ) {z : S2} (hz : p1nsHt z < 1 / 2)
    (hS : p1nsHt (p1tsS a₁ z) ≤ 4 / 5) :
    p1cgGl11 (ntExp ntCentre3 L η) stdCutoff a₁ a₂ z =
      L.ex ⟨p1tsS a₁ z, η (NTSph.comp chain3.k 0 (p1tsS a₁ z))⟩ := by
  rw [p1cg11_eq_10 _ isCutoff_stdCutoff (p1cs_far2 ha₂ hz), p1cgGl10_inl,
    p1cgSc_eq_S ha₁, p1ns_gl_far isCutoff_stdCutoff ha₁ _ hS]
  exact p1cg_cmp_main _ _ _

/-- `S_{a₁}⁻¹(eⱼ)` has height `≤ 0`, `j = 0, 1`. -/
lemma p1g53_ht_neg {a₁ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (l : Fin 2) :
    p1nsHt ((p1tsS a₁).symm (pt (Fin.castSucc l))) ≤ 0 := by
  have hnj : ‖nodeU_chart (pt (Fin.castSucc l))‖ = 1 := by
    fin_cases l
    · exact p1ce_norm_chi_pt0
    · exact p1ce_norm_chi_pt1
  have hc := nodeSa_norm_c_lt ha₁.1 ha₁.2
  have hc0 := nodeSa_c_ne_zero a₁
  by_contra h
  have h1 := (p1cs_ht_pos (not_le.1 h)).2
  rw [p1cs_S_symm_pt ha₁, nodeSa_chi_chi_symm, norm_div, hnj,
    div_le_iff₀ (norm_pos_iff.2 hc0), one_mul] at h1
  linarith

section Loc

variable (C : NTChart chain3 ntCentre3) (τ : Equiv.Perm (Fin 3)) (κ : p1Conf3)

local notation "DC" => parDom (ℂ × ℂ) (ntEuSc C)

/-- **The glued point away from the necks**: `T_x(y) = M_κ(P_x(Θ_C y))`. -/
theorem p1g53_Tx_local (hL : C.L = p1NLoc) {x : DC 0} (ha : x.1 ∈ t4kΛ ×ˢ t4kΛ) {y : S2}
    (hz : p1nsHt (p1csTh τ x.1.2 y) < 1 / 2) (hS : p1nsHt (p1csThm τ x.1.1 x.1.2 y) ≤ 4 / 5) :
    p1g49Tx C τ κ x y = p1Mob κ (p1g52P C x.2 (p1csThm τ x.1.1 x.1.2 y)) := by
  rw [p1g51_Tx_eq C τ κ hL ha y]
  change p1Mob κ (p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C x.2)) stdCutoff x.1.1 x.1.2
    (p1csTh τ x.1.2 y)) = _
  rw [p1g53_gl_local ha.1 ha.2 hz hS]
  rfl

lemma p1g53_Th_thi (a₁ a₂ : ℂ) (y : S2) :
    p1csTh τ a₂ (p1csThi τ a₁ a₂ y) = (p1tsS a₁).symm y := by
  rw [p1csThi, p1csTh, p1Mob_p1MobInv]

/-- **`T_x(Θ_C⁻¹ eⱼ) = M_κ(eⱼ)`**, `j = 0, 1`, for a chart with the constraints at `A e₀`,
`A e₁`. -/
theorem p1g53_Tx_Ys (hL : C.L = p1NLoc) {e : C.s = 2} (he : C.σ = ntSig3 ∘ Fin.cast e)
    {x : DC 0} (ha : x.1 ∈ t4kΛ ×ˢ t4kΛ) (l : Fin 2) :
    p1g49Tx C τ κ x (p1csThi τ x.1.1 x.1.2 (pt (Fin.castSucc l))) =
      p1Mob κ (pt (Fin.castSucc l)) := by
  have hz : p1nsHt (p1csTh τ x.1.2 (p1csThi τ x.1.1 x.1.2 (pt (Fin.castSucc l)))) < 1 / 2 := by
    rw [p1g53_Th_thi]
    exact (p1g53_ht_neg ha.1 l).trans_lt (by norm_num)
  have hS : p1nsHt (p1csThm τ x.1.1 x.1.2 (p1csThi τ x.1.1 x.1.2 (pt (Fin.castSucc l)))) ≤
      4 / 5 := by
    rw [p1csThm_p1csThi]
    fin_cases l
    · simp [p1nsHt_pt0]; norm_num
    · simp [p1nsHt_pt1]; norm_num
  rw [p1g53_Tx_local C τ κ hL ha hz hS, p1csThm_p1csThi, p1g52P_eq C (p1g52_eta C he x.2 l)]

/-- `Θ_C` as a diffeomorphism. -/
def p1g53ThD {a₁ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (a₂ : ℂ) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  p1MAutDiffeo (p1crThAut τ ha₁ a₂)

lemma p1g53ThD_eq {a₁ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (a₂ : ℂ) :
    (p1g53ThD τ ha₁ a₂ : S2 → S2) = p1csThm τ a₁ a₂ :=
  funext fun y => p1crThAut_φ τ ha₁ a₂ y

/-- **`T_x` has an injective derivative at `Θ_C⁻¹ eⱼ`** under the radius condition at `eⱼ`. -/
theorem p1g53_Tx_mfderiv_inj (hL : C.L = p1NLoc) {x : DC 0} (ha : x.1 ∈ t4kΛ ×ˢ t4kΛ)
    (l : Fin 2) {r : ℝ}
    (hR : P1g52Rad C (pt (Fin.castSucc l)) r) (hx : ‖x.2‖ < r) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1g49Tx C τ κ x)
        (p1csThi τ x.1.1 x.1.2 (pt (Fin.castSucc l))) ∧
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1g49Tx C τ κ x)
        (p1csThi τ x.1.1 x.1.2 (pt (Fin.castSucc l)))) := by
  set Θ := p1g53ThD τ ha.1 x.1.2
  have hΘe : (Θ : S2 → S2) = p1csThm τ x.1.1 x.1.2 := p1g53ThD_eq τ ha.1 x.1.2
  set P := p1g52P C x.2
  set M := p1MAutDiffeo (p1MobAut κ)
  set y₀ := p1csThi τ x.1.1 x.1.2 (pt (Fin.castSucc l))
  have hΘ : Θ y₀ = pt (Fin.castSucc l) := by rw [hΘe]; exact p1csThm_p1csThi _ _ _ _
  obtain ⟨hPd, hPi⟩ := hR _ hx
  have hev : p1g49Tx C τ κ x =ᶠ[𝓝 y₀] (M ∘ P ∘ Θ) := by
    have hc1 : ContinuousAt (fun y => p1nsHt (p1csTh τ x.1.2 y)) y₀ :=
      p1g26_continuous_Ht.continuousAt.comp (continuous_p1csTh τ x.1.2).continuousAt
    have hc2 : ContinuousAt (fun y => p1nsHt (Θ y)) y₀ :=
      p1g26_continuous_Ht.continuousAt.comp Θ.continuous.continuousAt
    have hlt1 : p1nsHt (p1csTh τ x.1.2 y₀) < 1 / 2 := by
      rw [p1g53_Th_thi]
      exact (p1g53_ht_neg ha.1 l).trans_lt (by norm_num)
    have hlt2 : p1nsHt (Θ y₀) < 4 / 5 := by
      rw [hΘ]
      fin_cases l
      · simp [p1nsHt_pt0]
      · simp [p1nsHt_pt1]
    filter_upwards [hc1.preimage_mem_nhds (Iio_mem_nhds hlt1),
      hc2.preimage_mem_nhds (Iio_mem_nhds hlt2)] with y hy1 hy2
    have hy2' : p1nsHt (p1csThm τ x.1.1 x.1.2 y) ≤ 4 / 5 := by
      rw [← hΘe]; exact le_of_lt hy2
    rw [p1g53_Tx_local C τ κ hL ha hy1 hy2']
    change _ = p1Mob κ (P (Θ y))
    rw [hΘe]
  have hΘd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ y₀ :=
    Θ.contMDiff.mdifferentiableAt (by simp)
  have hPd' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) P (Θ y₀) := by rw [hΘ]; exact hPd
  have hMd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) M (P (Θ y₀)) :=
    M.contMDiff.mdifferentiableAt (by simp)
  have hPΘ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (P ∘ Θ) y₀ := hPd'.comp y₀ hΘd
  refine ⟨(hMd.comp y₀ hPΘ).congr_of_eventuallyEq hev, ?_⟩
  rw [hev.mfderiv_eq, mfderiv_comp y₀ hMd hPΘ, mfderiv_comp y₀ hPd' hΘd]
  have hPi' : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) P (Θ y₀)) := by rw [hΘ]; exact hPi
  exact (p1g26_mfderiv_diffeo_inj M _).comp (hPi'.comp (p1g26_mfderiv_diffeo_inj Θ y₀))

end Loc

/-! ## 2. The base points -/

section Base

variable (C : NTChart chain3 ntCentre3) (τ : Equiv.Perm (Fin 3)) (κ : p1Conf3)

local notation "DC" => parDom (ℂ × ℂ) (ntEuSc C)

/-- **The base point `Θ_C⁻¹ eⱼ` at a glued point of the corner chart**, `j = 0, 1`. -/
theorem p1g53_base (hL : C.L = p1NLoc) {e : C.s = 2} (he : C.σ = ntSig3 ∘ Fin.cast e)
    {x : DC 0} (ha : x.1 ∈ t4kΛ ×ˢ t4kΛ) (l : Fin 2) {r : ℝ}
    (hR : P1g52Rad C (pt (Fin.castSucc l)) r) (hx : ‖x.2‖ < r)
    {Cs : P1ggCentre} (i : Fin Cs.A.nd) {v : Cs.W 0}
    (hh : ∀ y, p1g49Tx C τ κ x y ∈ ncM_hemi (Cs.u y))
    (hc : IsContSection (X := sphere3) Cs.u (p1g6Eta Cs.u (p1g49Tx C τ κ x)))
    (hr : IsRep (p1g6Eta Cs.u (p1g49Tx C τ κ x)) v.1)
    (hys : p1csThi τ x.1.1 x.1.2 (pt (Fin.castSucc l)) ∈
      (extChartAt 𝓘(ℝ, E2) (Cs.A.center i)).source)
    (hcore : extChartAt 𝓘(ℝ, E2) (Cs.A.center i)
      (p1csThi τ x.1.1 x.1.2 (pt (Fin.castSucc l))) ∈ p1g23O Cs i)
    (hUd : extChartAt 𝓘(ℝ, E2) (Cs.A.center i)
      (p1csThi τ x.1.1 x.1.2 (pt (Fin.castSucc l))) ∈ S2DegLin.s2UDom Cs.u (Cs.A.center i))
    (hpos : 0 ≤ inner ℝ ((Cs.u (p1csThi τ x.1.1 x.1.2 (pt (Fin.castSucc l))) : S2) : E3)
      ((Cs.u (Cs.A.center i) : S2) : E3)) :
    p1g24Ok i v (extChartAt 𝓘(ℝ, E2) (Cs.A.center i)
        (p1csThi τ x.1.1 x.1.2 (pt (Fin.castSucc l)))) ∧
      Injective (p1g24D i v (extChartAt 𝓘(ℝ, E2) (Cs.A.center i)
        (p1csThi τ x.1.1 x.1.2 (pt (Fin.castSucc l))))) ∧
      p1g24W i v (extChartAt 𝓘(ℝ, E2) (Cs.A.center i)
        (p1csThi τ x.1.1 x.1.2 (pt (Fin.castSucc l)))) =
        extChartAt 𝓘(ℝ, E2) (Cs.u (Cs.A.center i)) (p1Mob κ (pt (Fin.castSucc l))) := by
  set ψ := extChartAt 𝓘(ℝ, E2) (Cs.A.center i)
  set y₀ := p1csThi τ x.1.1 x.1.2 (pt (Fin.castSucc l))
  have hq : ψ.symm (ψ y₀) = y₀ := ψ.left_inv hys
  have hdom : p1g24P i v (ψ y₀) ∈ s2Dom (Cs.u (Cs.A.center i)) := by
    rw [p1g26_P_mem_iff i hh hc hr hUd, hq, p1g26_mem_source_iff]
    exact p1g26_ne_neg_of_hemi (hh _) hpos
  have hok : p1g24Ok i v (ψ y₀) := ⟨hcore, hUd, hdom⟩
  refine ⟨hok, p1g26_D_inj i hh hc hr hok ?_, ?_⟩
  · rw [hq]
    exact (p1g53_Tx_mfderiv_inj C τ κ hL ha l hR hx).2
  · rw [p1g26_W_eq i hh hc hr hUd, hq, p1g53_Tx_Ys C τ κ hL he ha l]

end Base

end GWMemoir
