import GWMemoir.P1GlGl51

/-!
# The corner charts at glued points into a model at a smooth centre: the radius conditions at
`A e₀`, `A e₁`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1GlGl51`.

The inverse of the corner chart `C_{s,j}` into the model at a smooth centre reads the gluing
parameters `(a₁, a₂)` from the two points `Θ_C⁻¹(eⱼ)`, `j = 0, 1`, where the glued map takes the
values `M_κ(eⱼ)`.  These are regular solutions when the map of the main sphere `A` of the chain,
`P_x(z) = ex(z, η_x(A z))` (`p1g52P`), has an injective derivative at `e₀` and at `e₁`.

* `P1g52Rad C y r`: for `‖x‖ < r`, `P_x` is differentiable at `y` with an injective derivative;
  `P1g52Rad.mono`; `p1g52P_eq`: `P_x(y) = y` where `η_x(A y) = 0`;
* `p1g52_core`: a point off the caps of height `19/25` lies in a disc core of the atlas of the
  chart; `p1g52_center`: a disc whose core contains `A y` is centred on `A`;
* `p1g52_rd_eq`, `p1g52_P_eq`: the readings of `η_x` and of `P_x` in the chart at a centre on
  `A`;
* **`p1g52_exists_rad`**: `P1g52Rad C y r` for some `r > 0` when `A y` is a stabilization point
  of the chart and `C.L = p1NLoc` (the argument of `p1g39_exists_rad`).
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

variable (C : NTChart chain3 ntCentre3)

/-- **The map of the main sphere** `P_x(z) = ex(z, η_x(A z))`. -/
def p1g52P (x : (ntEuSc C) 0) (z : S2) : S2 :=
  C.L.ex ⟨z, ntocEta C x (NTSph.comp chain3.k 0 z)⟩

/-- `P_x` is the component of the map `exp(η_x)` on the main sphere. -/
lemma p1g52P_eq_cmp (x : (ntEuSc C) 0) (z : S2) :
    p1g52P C x z = p1cgCmp (ntExp ntCentre3 C.L (ntocEta C x)) 0 z :=
  (p1cg_cmp_main _ _ z).symm

/-- **The radius condition at a point `y` of the main sphere**: for `‖x‖ < r` the map `P_x` is
differentiable at `y` with an injective derivative. -/
def P1g52Rad (y : S2) (r : ℝ) : Prop :=
  ∀ x : (ntEuSc C) 0, ‖x‖ < r →
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1g52P C x) y ∧
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1g52P C x) y)

variable {C} in
lemma P1g52Rad.mono {y : S2} {r r' : ℝ} (h : P1g52Rad C y r) (hle : r' ≤ r) :
    P1g52Rad C y r' := fun x hx => h x (hx.trans_le hle)

/-- `P_x(y) = y` where `η_x(A y) = 0`. -/
lemma p1g52P_eq {x : (ntEuSc C) 0} {y : S2}
    (h : ntocEta C x (NTSph.comp chain3.k 0 y) = 0) : p1g52P C x y = y := by
  unfold p1g52P
  rw [h]
  exact C.L.ex_zero _

/-- The sections `η_x` vanish at `A e₀`, `A e₁` for a chart with the constraints there. -/
lemma p1g52_eta {e : C.s = 2} (he : C.σ = ntSig3 ∘ Fin.cast e) (x : (ntEuSc C) 0) (l : Fin 2) :
    ntocEta C x (NTSph.comp chain3.k 0 (pt (Fin.castSucc l))) = 0 := by
  have := (ntocEta_spec C x).2.2.2 (Fin.cast e.symm l)
  rwa [he] at this

/-- `A e₀`, `A e₁` are stabilization points of a chart with the constraints there. -/
lemma p1g52_sig {e : C.s = 2} (he : C.σ = ntSig3 ∘ Fin.cast e) (l : Fin 2) :
    C.σ (Fin.cast e.symm l) = NTSph.comp chain3.k 0 (pt (Fin.castSucc l)) := by
  rw [he]
  rfl

end Def

/-! ## 2. Disc cores -/

section Core

variable (C : NTChart chain3 ntCentre3)

/-- **A point off the caps of height `19/25` lies in a disc core** of the atlas of the chart. -/
theorem p1g52_core {y : chain3.X.S} (hy : ∀ vb, y ∉ ntCap chain3 (19 / 25) vb) :
    ∃ i p, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 ∧
      y = chain3.X.discPt (C.A.center i) (C.A.ε i) p := by
  rcases C.A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · exact ⟨i, p, hp, rfl⟩
  · obtain ⟨vb, hvb⟩ := nt_node_endPt (A := C.A) j
    refine absurd ?_ (hy vb)
    rw [hvb, SphTree.endPt, mem_ntCap_comp]
    exact ⟨rfl, by rw [ntHt_signPt]; norm_num⟩
  · obtain ⟨vb, hvb⟩ := nt_node_endPt (A := C.A) j
    obtain ⟨z, hz, hh⟩ := nt_neck_ht C.hA C.hs0 j hvb p (by linarith)
    refine absurd ?_ (hy vb)
    rw [hz, mem_ntCap_comp]
    exact ⟨rfl, (by norm_num : (19 / 25 : ℝ) ≤ 9 / 10).trans hh⟩

/-- A disc whose core contains `A y` has its centre on `A`, and `y` is read at the placed point. -/
theorem p1g52_center {y : S2} {c : chain3.X.S} {ε : ℝ} {p : ℝ × ℝ}
    (hx : NTSph.comp chain3.k 0 y = chain3.X.discPt c ε p) :
    ∃ z₀ : S2, c = NTSph.comp chain3.k 0 z₀ ∧
      (extChartAt 𝓘(ℝ, E2) z₀).symm (chain3.X.place c ε p) = y := by
  obtain ⟨v, z₀, rfl⟩ := NTSph.exists_comp c
  rw [p1cec_discPt_comp] at hx
  obtain ⟨h1, h2⟩ := NTSph.comp_inj.1 hx
  subst h1
  exact ⟨z₀, rfl, h2.symm⟩

/-- **The reading of a section in the disc with centre `A z₀`** is
`w ↦ Γ_{q → z₀} η(A q)`, `q = ψ_{z₀}⁻¹ w`. -/
lemma p1g52_rd_eq (z₀ : S2) (η : Section E2 chain3.X) (w : E2) :
    p1nzRd ntCentre3.fold (NTSph.comp chain3.k 0 z₀) η w =
      tangentCoordChange 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) z₀).symm w) z₀
        ((extChartAt 𝓘(ℝ, E2) z₀).symm w)
        (η (NTSph.comp chain3.k 0 ((extChartAt 𝓘(ℝ, E2) z₀).symm w))) := by
  change tangentCoordChange 𝓘(ℝ, E2)
      (ntCentre3.fold ((extChartAt 𝓘(ℝ, E2) (NTSph.comp chain3.k 0 z₀)).symm w))
      (ntCentre3.fold (NTSph.comp chain3.k 0 z₀))
      (ntCentre3.fold ((extChartAt 𝓘(ℝ, E2) (NTSph.comp chain3.k 0 z₀)).symm w))
      (η ((extChartAt 𝓘(ℝ, E2) (NTSph.comp chain3.k 0 z₀)).symm w)) = _
  rw [p1cec_extChartAt_symm_comp]
  have key : ∀ (a b c' : S2) (v : E2), a = b → c' = z₀ →
      tangentCoordChange 𝓘(ℝ, E2) a c' a v = tangentCoordChange 𝓘(ℝ, E2) b z₀ b v := by
    rintro a b c' v rfl rfl; rfl
  exact key _ _ _ _ (p1cs_fold_A _) (p1cs_fold_A _)

/-- **The map of the main sphere read in the chart at `z₀`**: `ι P_x(ψ⁻¹ w) = Φ(w, c̃(w))`. -/
lemma p1g52_P_eq (hL : C.L = p1NLoc) (x : (ntEuSc C) 0) (z₀ : S2) (w : E2) :
    ((p1g52P C x ((extChartAt 𝓘(ℝ, E2) z₀).symm w) : S2) : E3) =
      p1g18Phi z₀ (w, p1nzRd ntCentre3.fold (NTSph.comp chain3.k 0 z₀) (ntocEta C x) w) := by
  rw [p1g52_rd_eq]
  unfold p1g52P
  rw [hL]
  exact p1g18Phi_ex z₀ w _

end Core

/-! ## 3. The witness -/

section Wit

variable (C : NTChart chain3 ntCentre3)

set_option maxHeartbeats 1600000 in
-- the proof elaborates the readings in the chart of `S²` at `z₀`
/-- **The radius condition at a stabilization point `A y` holds for a small radius**, for
`C.L = p1NLoc`. -/
theorem p1g52_exists_rad (hL : C.L = p1NLoc) {y : S2}
    (hy : ∃ l, C.σ l = NTSph.comp chain3.k 0 y) : ∃ r > 0, P1g52Rad C y r := by
  obtain ⟨l₀, hl₀⟩ := hy
  obtain ⟨i, p, hp, hx⟩ := p1g52_core C (y := NTSph.comp chain3.k 0 y) (hl₀ ▸ C.hσcap l₀)
  obtain ⟨z₀, hc, hz₀⟩ := p1g52_center hx
  obtain ⟨K, hK0, hK⟩ := p1nz_disc_bound chain3.chartsOnto ntCentre3.contMDiff_fold
    (nt_discsInCharts C) C.δ C.h0 C.hmono
  set ψ := extChartAt 𝓘(ℝ, E2) z₀
  set w₁ := chain3.X.place (C.A.center i) (C.A.ε i) p
  have hpt : y ∈ ψ.source := by rw [← hz₀]; exact s2_symm_mem_source z₀ w₁
  have hw₁ : ψ y = w₁ := by rw [← hz₀]; exact ψ.right_inv (s2_mem_target z₀ w₁)
  -- the derivative of `Φ` at `(w₁, 0)`
  set L := fderiv ℝ (p1g18Phi z₀) (w₁, 0)
  have hΦd : HasFDerivAt (p1g18Phi z₀) L (w₁, 0) :=
    ((contDiff_p1g18Phi z₀).differentiable (by simp) _).hasFDerivAt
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
  refine ⟨1 / (M + 1), by positivity, fun x hxr => ?_⟩
  set η := ntocEta C x
  obtain ⟨hcs, -, hrep, hσ0⟩ := ntocEta_spec C x
  have hη1 : η (NTSph.comp chain3.k 0 y) = 0 := by rw [← hl₀]; exact hσ0 l₀
  set c := p1nzRd ntCentre3.fold (NTSph.comp chain3.k 0 z₀) η
  obtain ⟨hcd, -, hDc⟩ := hK η x.1 hcs hrep i p hp
  have hcf : p1nzRd ntCentre3.fold (C.A.center i) η = c := by rw [hc]
  have hcd' : DifferentiableAt ℝ c w₁ := by
    have h : DifferentiableAt ℝ (p1nzRd ntCentre3.fold (C.A.center i) η) w₁ := hcd
    rwa [hcf] at h
  have hDc' : ‖fderiv ℝ c w₁‖ ≤ K * ‖x‖ := by
    have h : ‖fderiv ℝ (p1nzRd ntCentre3.fold (C.A.center i) η) w₁‖ ≤ K * ‖x.1‖ := hDc
    rwa [hcf] at h
  -- `c(w₁) = 0`
  have hc0 : c w₁ = 0 := by
    change p1nzRd ntCentre3.fold (NTSph.comp chain3.k 0 z₀) η w₁ = 0
    rw [p1g52_rd_eq]
    have e : (extChartAt 𝓘(ℝ, E2) z₀).symm w₁ = y := hz₀
    rw [e, hη1, map_zero]
  -- the reading `F(w) = Φ(w, c(w))`
  set F : E2 → E3 := fun w => p1g18Phi z₀ (w, c w)
  have hin : HasFDerivAt (fun w : E2 => (w, c w))
      ((ContinuousLinearMap.id ℝ E2).prod (fderiv ℝ c w₁)) w₁ :=
    (hasFDerivAt_id w₁).prodMk hcd'.hasFDerivAt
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
          (mul_le_mul_of_nonneg_right hDc' (norm_nonneg v))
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
  refine p1g18_mfderiv_inj (z := z₀) hpt (F := F) (fun w => p1g52_P_eq C hL x z₀ w) ?_ ?_
  · rw [hw₁]; exact hF.differentiableAt
  · rw [hw₁]; exact hFinj

/-- **The radius conditions at `e₀` and `e₁`** for a chart with the constraints at `A e₀`,
`A e₁` and `C.L = p1NLoc`. -/
theorem p1g52_exists_rad01 (hL : C.L = p1NLoc) {e : C.s = 2}
    (he : C.σ = ntSig3 ∘ Fin.cast e) :
    ∃ r > 0, P1g52Rad C (pt 0) r ∧ P1g52Rad C (pt 1) r := by
  obtain ⟨r₀, hr₀, h₀⟩ := p1g52_exists_rad C hL ⟨_, p1g52_sig C he 0⟩
  obtain ⟨r₁, hr₁, h₁⟩ := p1g52_exists_rad C hL ⟨_, p1g52_sig C he 1⟩
  exact ⟨min r₀ r₁, lt_min hr₀ hr₁, h₀.mono (min_le_left _ _), h₁.mono (min_le_right _ _)⟩

end Wit

end GWMemoir
