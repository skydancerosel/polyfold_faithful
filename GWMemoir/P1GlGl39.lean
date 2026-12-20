import GWMemoir.P1GlGl38

/-!
# The chart of `D₁₂₃` into the model at a smooth centre: the radius conditions at `e₀`, `e₁`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1GlGl38`.

The inverse of the chart `T_j` of `D₁₂₃` into the model at a smooth centre reads the parameters
`(a, κ)` from the two points `y♯ⱼ = Θ_T⁻¹(eⱼ)`, `j = 0, 1`, where the map of the model takes the
values `M_c(eⱼ)` (as in `GWMemoir.P1TSmInv6`).  These are regular solutions when the pre-glued
map `P_x` of the main sphere (`p1g18P`) has an injective derivative at `e₀` and at `e₁`.

* `P1g39Rad y r`: for `‖x‖ < r` with `η_x(inl y) = 0`, `P_x` is differentiable at `y` with an
  injective derivative; `P1g39Rad.mono`;
* `p1g39_pt0_core`: for the standard neck charts and `s₀ = 1`, `e₀` lies in a disc core;
  `p1g39_center_inl`: a disc whose core contains `inl y` is centred on the main sphere;
* **`p1g39_exists_rad`**: `P1g39Rad y r` for some `r > 0` when `inl y` lies in a disc core (the
  argument of `p1g18_exists_rad`); `p1g39_exists_rad0`, `p1g39_exists_rad1` for `e₀`, `e₁`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. The condition -/

section Def

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **The radius condition at a point `y` of the main sphere**: for `‖x‖ < r` with
`η_x(inl y) = 0` the pre-glued map of the main sphere is differentiable at `y` with an injective
derivative. -/
def P1g39Rad (y : S2) (r : ℝ) : Prop :=
  ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r → p1NEta hA δ h0 hmono hD x (Sum.inl y) = 0 →
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1g18P hA δ h0 hmono hD x) y ∧
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1g18P hA δ h0 hmono hD x) y)

variable {hA δ h0 hmono hD} in
lemma P1g39Rad.mono {y : S2} {r r' : ℝ} (h : P1g39Rad hA δ h0 hmono hD y r) (hle : r' ≤ r) :
    P1g39Rad hA δ h0 hmono hD y r' := fun x hx => h x (hx.trans_le hle)

/-- `P_x(y) = y` where `η_x(inl y) = 0`. -/
lemma p1g39P_eq {x : (p1NEuSc hA δ h0 hmono hD) 0} {y : S2}
    (h : p1NEta hA δ h0 hmono hD x (Sum.inl y) = 0) : p1g18P hA δ h0 hmono hD x y = y := by
  change p1NLoc.ex ⟨p1NFold (Sum.inl y), p1NEta hA δ h0 hmono hD x (Sum.inl y)⟩ = y
  rw [h]
  exact p1NLoc.ex_zero _

end Def

/-! ## 2. Disc cores -/

section Core

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}

/-- **The marked point `e₀` lies in a disc core** when the necks start at `s₀ = 1`. -/
theorem p1g39_pt0_core (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1) :
    ∃ i p, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 ∧
      (Sum.inl (pt 0) : twoSpheres.S) = twoSpheres.discPt (A.center i) (A.ε i) p := by
  rcases A.cover (Sum.inl (pt 0)) with ⟨i, p, hp, hx⟩ | ⟨j, hj | ⟨p, hp, hx⟩⟩
  · exact ⟨i, p, hp, hx⟩
  · exfalso
    rcases twoSpheres_nodal_cases (p1n_node_nodal j) with h | h
    · exact inl_pt_ne (by decide : (0 : Fin 3) ≠ 2) (hj.trans h)
    · exact Sum.inl_ne_inr (hj.trans h)
  · exfalso
    rw [NodalSurface.polar_eq, hA j] at hx
    rcases twoSpheres_nodal_cases (p1n_node_nodal j) with h | h
    · rw [h] at hx
      change (Sum.inl (pt 0) : S22) = holChartInl.symm _ at hx
      rw [nodeSec_holChartInl_symm] at hx
      have e : nodeU_chart (pt 0) = expPolar p := by
        rw [Sum.inl_injective hx]
        exact nodeU_chart.right_inv (mem_univ _)
      have hn : ‖nodeU_chart (pt 0)‖ = 1 := by
        change ‖stereoC (-1) (pt 0)‖ = 1
        simp [stereoC, pt]
      rw [e, norm_expPolar] at hn
      have hp1 : (0 : ℝ) < p.1 := by rw [h1 j] at hp; linarith
      have : Real.exp (-2 * Real.pi * p.1) < 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
      linarith
    · rw [h] at hx
      change (Sum.inl (pt 0) : S22) = holChartInr.symm _ at hx
      rw [nodeSec_holChartInr_symm] at hx
      exact Sum.inl_ne_inr hx


/-- A disc whose core contains `inl y` has its centre on the main sphere, and `y` is read at
the placed point. -/
theorem p1g39_center_inl {y : S2} {c : twoSpheres.S} {ε : ℝ} {p : ℝ × ℝ}
    (hx : (Sum.inl y : twoSpheres.S) = twoSpheres.discPt c ε p) :
    ∃ z₀ : S2, c = Sum.inl z₀ ∧ (extChartAt 𝓘(ℝ, E2) z₀).symm (twoSpheres.place c ε p) = y := by
  rcases c with z₀ | z₀
  · refine ⟨z₀, rfl, ?_⟩
    change (Sum.inl y : S22) =
      (extChartAt 𝓘(ℝ, E2) (Sum.inl z₀ : S22)).symm (twoSpheres.place (Sum.inl z₀) ε p) at hx
    rw [extChartAt_inl_symm] at hx
    exact (Sum.inl_injective hx).symm
  · exfalso
    change (Sum.inl y : S22) =
      (extChartAt 𝓘(ℝ, E2) (Sum.inr z₀ : S22)).symm (twoSpheres.place (Sum.inr z₀) ε p) at hx
    rw [extChartAt_inr_symm] at hx
    exact Sum.inl_ne_inr hx

end Core

/-! ## 3. The witness -/

section Wit

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

set_option maxHeartbeats 1600000 in
include hA in
/-- **The radius condition at a point of a disc core holds for a small radius.** -/
theorem p1g39_exists_rad {y : S2} (hy : ∃ i p, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 ∧
    (Sum.inl y : twoSpheres.S) = twoSpheres.discPt (A.center i) (A.ε i) p) :
    ∃ r > 0, P1g39Rad hA δ h0 hmono hD y r := by
  obtain ⟨i, p, hp, hx⟩ := hy
  obtain ⟨z₀, hc, hz₀⟩ := p1g39_center_inl hx
  obtain ⟨K, hK0, hK⟩ := p1NEta_bound hA δ h0 hmono hD
  rw [hc] at hz₀
  set ψ := extChartAt 𝓘(ℝ, E2) z₀
  set w₁ := twoSpheres.place (Sum.inl z₀ : twoSpheres.S) (A.ε i) p
  have hpt : y ∈ ψ.source := by rw [← hz₀]; exact s2_symm_mem_source z₀ w₁
  have hw₁ : ψ y = w₁ := by rw [← hz₀]; exact ψ.right_inv (s2_mem_target z₀ w₁)
  -- the derivative of `Φ` at `(w₁, 0)`
  set L := fderiv ℝ (p1g18Phi z₀) (w₁, 0)
  have hΦd : HasFDerivAt (p1g18Phi z₀) L (w₁, 0) :=
    ((contDiff_p1g18Phi z₀).differentiable (by simp) _).hasFDerivAt
  -- `L(v, 0) = Dι(w₁) v`
  have hL0 : ∀ v : E2, L (v, 0) = fderiv ℝ (s2Inc z₀) w₁ v := by
    have hin : HasFDerivAt (fun w : E2 => (w, (0 : E2)))
        ((ContinuousLinearMap.id ℝ E2).prod 0) w₁ :=
      (hasFDerivAt_id w₁).prodMk (hasFDerivAt_const 0 w₁)
    have hc := hΦd.comp w₁ hin
    have e : (p1g18Phi z₀ ∘ fun w : E2 => (w, (0 : E2))) = s2Inc z₀ :=
      funext fun w => p1g18Phi_zero z₀ w
    rw [e] at hc
    intro v
    rw [hc.fderiv]
    rfl
  -- `Dι(w₁)` is injective, hence bounded below
  have hIinj : Injective (fderiv ℝ (s2Inc z₀) w₁) := by
    refine p1nsi_inj_of_leftInv (g := fun e : E3 => ψ (retr e))
      ((contDiff_s2Inc z₀).differentiable (by simp) w₁) ?_ ?_
    · have hne : s2Inc z₀ w₁ ≠ 0 := ne_zero_of_mem_unit_sphere _
      have hsrc : retr (s2Inc z₀ w₁) ∈ ψ.source := by
        change retr ((ψ.symm w₁ : S2) : E3) ∈ ψ.source
        rw [retr_coe]; exact s2_symm_mem_source z₀ w₁
      have h := (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E2))
        (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hsrc)).comp (s2Inc z₀ w₁)
        (ncM_contMDiffAt_retr hne)
      exact (contMDiffAt_iff_contDiffAt.1 h).differentiableAt (by simp)
    · exact Eventually.of_forall fun w => by
        change ψ (retr ((ψ.symm w : S2) : E3)) = w
        rw [retr_coe]; exact ψ.right_inv (s2_mem_target z₀ w)
  obtain ⟨μ, hμ, hanti⟩ :=
    (fderiv ℝ (s2Inc z₀) w₁).toLinearMap.injective_iff_antilipschitz.1 hIinj
  have hlow : ∀ v : E2, ‖v‖ ≤ μ * ‖fderiv ℝ (s2Inc z₀) w₁ v‖ := fun v => by
    have h := hanti.le_mul_dist v 0
    simpa [dist_zero_right] using h
  set M : ℝ := (μ : ℝ) * ‖L‖ * K
  have hM : 0 ≤ M := by positivity
  refine ⟨1 / (M + 1), by positivity, fun x hxr hη1 => ?_⟩
  set η := p1NEta hA δ h0 hmono hD x
  set c := p1nzRd p1NFold (Sum.inl z₀ : twoSpheres.S) η
  obtain ⟨hcd, -, hDc⟩ := (hK x).1 i p hp
  rw [hc] at hcd hDc
  -- `c(w₁) = 0`
  have hc0 : c w₁ = 0 := by
    change p1nzRd p1NFold (Sum.inl z₀ : twoSpheres.S) η w₁ = 0
    rw [p1g18_rd_eq, hz₀, hη1, map_zero]
  -- the reading `F(w) = Φ(w, c(w))`
  set F : E2 → E3 := fun w => p1g18Phi z₀ (w, c w)
  have hin : HasFDerivAt (fun w : E2 => (w, c w))
      ((ContinuousLinearMap.id ℝ E2).prod (fderiv ℝ c w₁)) w₁ :=
    (hasFDerivAt_id w₁).prodMk hcd.hasFDerivAt
  have hΦd' : HasFDerivAt (p1g18Phi z₀) L (w₁, c w₁) := by rw [hc0]; exact hΦd
  have hF : HasFDerivAt F (L.comp ((ContinuousLinearMap.id ℝ E2).prod (fderiv ℝ c w₁))) w₁ :=
    HasFDerivAt.comp (g := p1g18Phi z₀) (f := fun w : E2 => (w, c w)) w₁ hΦd' hin
  have hxM : M * ‖x‖ < 1 := by
    have h1' : M * ‖x‖ ≤ (M + 1) * ‖x‖ := by nlinarith [norm_nonneg x]
    have h2 : (M + 1) * ‖x‖ < (M + 1) * (1 / (M + 1)) :=
      mul_lt_mul_of_pos_left hxr (by linarith)
    rw [mul_one_div_cancel (by linarith : M + 1 ≠ 0)] at h2
    linarith
  have hFinj : Injective (fderiv ℝ F w₁) := by
    rw [hF.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    change L ((v, fderiv ℝ c w₁ v)) = 0 at hv
    have hsplit : L (v, fderiv ℝ c w₁ v) = L (v, 0) + L (0, fderiv ℝ c w₁ v) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit, hL0] at hv
    have hb : ‖fderiv ℝ (s2Inc z₀) w₁ v‖ ≤ ‖L‖ * (K * ‖x‖) * ‖v‖ := by
      rw [eq_neg_of_add_eq_zero_left hv, norm_neg]
      refine (L.le_opNorm _).trans ?_
      have h1' : ‖((0 : E2), fderiv ℝ c w₁ v)‖ ≤ K * ‖x‖ * ‖v‖ := by
        rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
        exact ((fderiv ℝ c w₁).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hDc (norm_nonneg v))
      calc ‖L‖ * ‖((0 : E2), fderiv ℝ c w₁ v)‖ ≤ ‖L‖ * (K * ‖x‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left h1' (norm_nonneg _)
        _ = ‖L‖ * (K * ‖x‖) * ‖v‖ := by ring
    have hv' : ‖v‖ ≤ M * ‖x‖ * ‖v‖ := by
      refine (hlow v).trans ?_
      calc (μ : ℝ) * ‖fderiv ℝ (s2Inc z₀) w₁ v‖ ≤ μ * (‖L‖ * (K * ‖x‖) * ‖v‖) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = M * ‖x‖ * ‖v‖ := by ring
    have : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
    exact norm_eq_zero.1 this
  refine p1g18_mfderiv_inj (z := z₀) hpt (F := F) (fun w => p1g18_P_eq hA δ h0 hmono hD x z₀ w)
    ?_ ?_
  · rw [hw₁]; exact hF.differentiableAt
  · rw [hw₁]; exact hFinj

include hA in
/-- **The radius condition at `e₀`** for the standard neck charts with `s₀ = 1`. -/
theorem p1g39_exists_rad0 (h1 : ∀ j, A.s0 j = 1) :
    ∃ r > 0, P1g39Rad hA δ h0 hmono hD (pt 0) r :=
  p1g39_exists_rad hA δ h0 hmono hD (p1g39_pt0_core hA h1)

include hA in
/-- **The radius condition at `e₁`** for the standard neck charts with `s₀ = 1`. -/
theorem p1g39_exists_rad1 (h1 : ∀ j, A.s0 j = 1) :
    ∃ r > 0, P1g39Rad hA δ h0 hmono hD (pt 1) r :=
  p1g39_exists_rad hA δ h0 hmono hD (p1g18_pt1_core hA h1)

end Wit

end GWMemoir
