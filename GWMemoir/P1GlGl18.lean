import GWMemoir.P1GlGl17

/-!
# The one-node chart into the model at a smooth centre: a radius for the stabilization point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1GlGl17`.

The inverse of the one-node chart into the model at a smooth centre reads the gluing parameter
`a` from the point `y♯` where the map of the model takes the value `M_c(e₁)`, the image of the
stabilization point `e₁` of the main sphere (as in `GWMemoir.P1NSmInv8`).  This point is a
regular solution when the pre-glued map `P_x(z) = exp_z(η_x(z))` of the main sphere has an
injective derivative at `e₁` (`η_x(e₁) = 0`, so `P_x(e₁) = e₁`).  Near the smooth chart this is
automatic; at the other glued points it is a condition on the radius of the chart.

* `p1g18P x`: the pre-glued map `z ↦ p1NPre p1NLoc η_x (inl z)` of the main sphere;
* `P1g18Rad r`: for `‖x‖ < r` it is differentiable at `e₁` with an injective derivative;
  `P1g18Rad.mono`.

## The witness

* `p1g18_pt1_core`: for an atlas with the standard neck charts and `s₀ = 1`, the stabilization
  point lies in the core `r² ≤ 1/16` of a disc (the argument of `p1n_sigDisc_of_one`);
* `p1g18Phi z`: the local addition `p1NLoc` read in the chart at `z` and in `ℝ³`,
  `(w, c) ↦ σ⁻¹(σ(ι q) + dσ(ι q) Dι(w) c)`, `q = ψ_z⁻¹(w)`, `C^∞` (`contDiff_p1g18Phi`), with
  `ι P_x(ψ_z⁻¹ w) = p1g18Phi z (w, c̃(w))` for the reading `c̃` of `η_x` (`p1g18_P_eq`) and
  `p1g18Phi z (w, 0) = ι(ψ_z⁻¹ w)`;
* **`p1g18_exists_rad`**: `P1g18Rad r` for some `r > 0`.  The derivative of
  `w ↦ ι P_x(ψ_z⁻¹ w)` at `ψ_z(e₁)` is `Dι(w₁) + L(0, Dc̃(w₁))` with `‖Dc̃(w₁)‖ ≤ K ‖x‖`
  (`p1NEta_bound`), and `Dι(w₁)` is injective, hence bounded below.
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

/-- **The pre-glued map of the main sphere**: `z ↦ exp_z(η_x(z))`. -/
def p1g18P (x : (p1NEuSc hA δ h0 hmono hD) 0) (z : S2) : S2 :=
  p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inl z)

/-- **The radius condition at the stabilization point**: for `‖x‖ < r` the pre-glued map of the
main sphere is differentiable at `e₁` with an injective derivative. -/
def P1g18Rad (r : ℝ) : Prop :=
  ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r →
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1g18P hA δ h0 hmono hD x) (pt 1) ∧
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1g18P hA δ h0 hmono hD x) (pt 1))

variable {hA δ h0 hmono hD} in
lemma P1g18Rad.mono {r r' : ℝ} (h : P1g18Rad hA δ h0 hmono hD r) (hle : r' ≤ r) :
    P1g18Rad hA δ h0 hmono hD r' := fun x hx => h x (hx.trans_le hle)

/-- `P_x(e₁) = e₁`. -/
lemma p1g18P_pt1 (x : (p1NEuSc hA δ h0 hmono hD) 0) : p1g18P hA δ h0 hmono hD x (pt 1) = pt 1 := by
  change p1NLoc.ex ⟨p1NFold (Sum.inl (pt 1)), p1NEta hA δ h0 hmono hD x (Sum.inl (pt 1))⟩ = pt 1
  rw [(p1NEta_spec hA δ h0 hmono hD x).2.2.2]
  exact p1NLoc.ex_zero _

end Def

/-! ## 2. The stabilization point in a disc core -/

section Core

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}

/-- **The stabilization point lies in a disc core** when the necks start at `s₀ = 1`. -/
theorem p1g18_pt1_core (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1) :
    ∃ i p, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 ∧
      (Sum.inl (pt 1) : twoSpheres.S) = twoSpheres.discPt (A.center i) (A.ε i) p := by
  rcases A.cover (Sum.inl (pt 1)) with ⟨i, p, hp, hx⟩ | ⟨j, hj | ⟨p, hp, hx⟩⟩
  · exact ⟨i, p, hp, hx⟩
  · exfalso
    rcases twoSpheres_nodal_cases (p1n_node_nodal j) with h | h
    · exact inl_pt_ne (by decide : (1 : Fin 3) ≠ 2) (hj.trans h)
    · exact Sum.inl_ne_inr (hj.trans h)
  · exfalso
    rw [NodalSurface.polar_eq, hA j] at hx
    rcases twoSpheres_nodal_cases (p1n_node_nodal j) with h | h
    · rw [h] at hx
      change (Sum.inl (pt 1) : S22) = holChartInl.symm _ at hx
      rw [nodeSec_holChartInl_symm] at hx
      have e : nodeU_chart (pt 1) = expPolar p := by
        rw [Sum.inl_injective hx]
        exact nodeU_chart.right_inv (mem_univ _)
      have hn : ‖nodeU_chart (pt 1)‖ = 1 := by
        change ‖stereoC (-1) (pt 1)‖ = 1
        simp [stereoC, pt]
      rw [e, norm_expPolar] at hn
      have hp1 : (0 : ℝ) < p.1 := by rw [h1 j] at hp; linarith
      have : Real.exp (-2 * Real.pi * p.1) < 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
      linarith
    · rw [h] at hx
      change (Sum.inl (pt 1) : S22) = holChartInr.symm _ at hx
      rw [nodeSec_holChartInr_symm] at hx
      exact Sum.inl_ne_inr hx

/-- A disc whose core contains `inl e₁` has its centre on the main sphere, and `e₁` is read at
the placed point. -/
theorem p1g18_center_inl {c : twoSpheres.S} {ε : ℝ} {p : ℝ × ℝ}
    (hx : (Sum.inl (pt 1) : twoSpheres.S) = twoSpheres.discPt c ε p) :
    ∃ z₀ : S2, c = Sum.inl z₀ ∧ (extChartAt 𝓘(ℝ, E2) z₀).symm (twoSpheres.place c ε p) = pt 1 := by
  rcases c with z₀ | z₀
  · refine ⟨z₀, rfl, ?_⟩
    change (Sum.inl (pt 1) : S22) =
      (extChartAt 𝓘(ℝ, E2) (Sum.inl z₀ : S22)).symm (twoSpheres.place (Sum.inl z₀) ε p) at hx
    rw [extChartAt_inl_symm] at hx
    exact (Sum.inl_injective hx).symm
  · exfalso
    change (Sum.inl (pt 1) : S22) =
      (extChartAt 𝓘(ℝ, E2) (Sum.inr z₀ : S22)).symm (twoSpheres.place (Sum.inr z₀) ε p) at hx
    rw [extChartAt_inr_symm] at hx
    exact Sum.inl_ne_inr hx

end Core

/-! ## 3. The local addition `p1NLoc` read in a chart -/

section Phi

/-- **`p1NLoc` read in the chart at `z` and in `ℝ³`**: `(w, c) ↦ p1lG (p1lCen ι) ι (Dι(w) c)`,
`ι = s2Inc z w`. -/
def p1g18Phi (z : S2) (wc : E2 × E2) : E3 :=
  p1lG (p1lCen (s2Inc z wc.1)) (s2Inc z wc.1) (fderiv ℝ (s2Inc z) wc.1 wc.2)

theorem contDiff_p1g18Phi (z : S2) : ContDiff ℝ ∞ (p1g18Phi z) := by
  refine contDiff_iff_contDiffAt.2 fun wc => ?_
  set q : S2 := (extChartAt 𝓘(ℝ, E2) z).symm wc.1
  have hI : ContDiff ℝ ∞ (fun wc : E2 × E2 => s2Inc z wc.1) := (contDiff_s2Inc z).comp contDiff_fst
  have hCq : ContDiffAt ℝ ∞ p1lCen (s2Inc z wc.1) := contDiffAt_p1lCen q
  have hC : ContDiffAt ℝ ∞ (fun wc : E2 × E2 => p1lCen (s2Inc z wc.1)) wc :=
    ContDiffAt.comp (g := p1lCen) wc hCq hI.contDiffAt
  have hDI : ContDiff ℝ ∞ (fderiv ℝ (s2Inc z)) :=
    (contDiff_s2Inc z).fderiv_right (m := ∞) (by simp)
  have hV : ContDiffAt ℝ ∞ (fun wc : E2 × E2 => fderiv ℝ (s2Inc z) wc.1 wc.2) wc :=
    ((hDI.comp contDiff_fst).clm_apply contDiff_snd).contDiffAt
  have hne : 1 + inner ℝ (p1lCen (s2Inc z wc.1)) (s2Inc z wc.1) ≠ 0 := p1lCen_ne q
  have hG : ContDiffAt ℝ ∞ (fun t : E3 × E3 × E3 => p1lG t.1 t.2.1 t.2.2)
      (p1lCen (s2Inc z wc.1), s2Inc z wc.1, fderiv ℝ (s2Inc z) wc.1 wc.2) :=
    contDiffAt_p1lG hne
  change ContDiffAt ℝ ∞ ((fun t : E3 × E3 × E3 => p1lG t.1 t.2.1 t.2.2) ∘
    (fun wc : E2 × E2 => (p1lCen (s2Inc z wc.1), s2Inc z wc.1, fderiv ℝ (s2Inc z) wc.1 wc.2))) wc
  exact hG.comp wc (hC.prodMk (hI.contDiffAt.prodMk hV))

/-- `p1g18Phi z (w, 0) = ι(ψ_z⁻¹ w)`. -/
lemma p1g18Phi_zero (z : S2) (w : E2) : p1g18Phi z (w, 0) = s2Inc z w := by
  set q : S2 := (extChartAt 𝓘(ℝ, E2) z).symm w
  rw [p1g18Phi, map_zero, p1lG_zero]
  exact p1lSinv_p1lS (norm_p1lCen q) (norm_eq_of_mem_sphere q) (p1lCen_ne q)

/-- **The local addition in the chart**: `ι ex(q, v) = p1g18Phi z (w, Γ_{q → z} v)`,
`q = ψ_z⁻¹ w`. -/
lemma p1g18Phi_ex (z : S2) (w : E2) (v : E2) :
    ((p1NLocEx ⟨(extChartAt 𝓘(ℝ, E2) z).symm w, v⟩ : S2) : E3) =
      p1g18Phi z (w, tangentCoordChange 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) z).symm w) z
        ((extChartAt 𝓘(ℝ, E2) z).symm w) v) := by
  set q : S2 := (extChartAt 𝓘(ℝ, E2) z).symm w
  rw [p1NLocEx_coe, p1g18Phi, fderiv_s2Inc, ContinuousLinearMap.comp_apply,
    s2_tcc_inv z q (s2_symm_mem_source z w)]
  rfl

end Phi

/-! ## 4. The witness -/

section Wit

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- The reading of `η_x` in the disc with centre `inl z₀` is `w ↦ Γ_{q → z₀} η_x(inl q)`,
`q = ψ_{z₀}⁻¹ w`. -/
lemma p1g18_rd_eq (z₀ : S2) (η : Section E2 twoSpheres) (w : E2) :
    p1nzRd p1NFold (Sum.inl z₀ : twoSpheres.S) η w =
      tangentCoordChange 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) z₀).symm w) z₀
        ((extChartAt 𝓘(ℝ, E2) z₀).symm w) (η (Sum.inl ((extChartAt 𝓘(ℝ, E2) z₀).symm w))) := by
  change tangentCoordChange 𝓘(ℝ, E2)
      (p1NFold ((extChartAt 𝓘(ℝ, E2) (Sum.inl z₀ : S22)).symm w)) z₀
      (p1NFold ((extChartAt 𝓘(ℝ, E2) (Sum.inl z₀ : S22)).symm w))
      (η ((extChartAt 𝓘(ℝ, E2) (Sum.inl z₀ : S22)).symm w)) = _
  rw [extChartAt_inl_symm]
  rfl

/-- **The pre-glued map read in the chart at `z₀`**: `ι P_x(ψ⁻¹ w) = Φ(w, c̃(w))`. -/
lemma p1g18_P_eq (x : (p1NEuSc hA δ h0 hmono hD) 0) (z₀ : S2) (w : E2) :
    ((p1g18P hA δ h0 hmono hD x ((extChartAt 𝓘(ℝ, E2) z₀).symm w) : S2) : E3) =
      p1g18Phi z₀ (w, p1nzRd p1NFold (Sum.inl z₀ : twoSpheres.S) (p1NEta hA δ h0 hmono hD x) w) := by
  rw [p1g18_rd_eq]
  exact p1g18Phi_ex z₀ w _

/-- An injective `C¹` reading in a chart gives an injective `mfderiv`: if `ι ∘ f ∘ ψ⁻¹ = F` near
`ψ(y)` and `DF(ψ y)` is injective, then `f` is differentiable at `y` with injective derivative. -/
theorem p1g18_mfderiv_inj {z : S2} {f : S2 → S2} {F : E2 → E3} {y : S2}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hF : ∀ w, ((f ((extChartAt 𝓘(ℝ, E2) z).symm w) : S2) : E3) = F w)
    (hFd : DifferentiableAt ℝ F (extChartAt 𝓘(ℝ, E2) z y))
    (hinj : Injective (fderiv ℝ F (extChartAt 𝓘(ℝ, E2) z y))) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y ∧ Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y) := by
  set ψ := extChartAt 𝓘(ℝ, E2) z
  set w₁ := ψ y
  have hyw : ψ.symm w₁ = y := ψ.left_inv hy
  -- `ι ∘ f = F ∘ ψ` near `y`
  have hev : ∀ᶠ y' in 𝓝 y, ((f y' : S2) : E3) = F (ψ y') := by
    filter_upwards [(isOpen_extChartAt_source z).mem_nhds hy] with y' hy'
    rw [← hF, ψ.left_inv hy']
  have hev' : ∀ᶠ y' in 𝓝 y, f y' = retr (F (ψ y')) := by
    filter_upwards [hev] with y' hy'
    rw [← hy', retr_coe]
  have hψd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ y := s2_mdifferentiableAt_chart z y hy
  have hFm : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) F w₁ := hFd.mdifferentiableAt
  have hFψ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (F ∘ ψ) y := hFm.comp y hψd
  have hFy : F w₁ = ((f y : S2) : E3) := (hF w₁).symm.trans (by rw [hyw])
  have hne : F w₁ ≠ 0 := by rw [hFy]; exact ne_zero_of_mem_unit_sphere _
  have hr : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr (F w₁) :=
    (ncM_contMDiffAt_retr hne).mdifferentiableAt (by simp)
  have hmd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y := by
    have h := hr.comp y hFψ
    exact h.congr_of_eventuallyEq hev'
  refine ⟨hmd, fun v v' hvv => ?_⟩
  -- `D(ι ∘ f)(y) = DF(w₁) ∘ Dψ(y)`
  have hval : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (f y) :=
    (contMDiff_coe_sphere (m := ∞) (n := 2)).mdifferentiableAt (by simp)
  have e1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) ((Subtype.val : S2 → E3) ∘ f) y =
      (fderiv ℝ F w₁).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ y) := by
    have e := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E3))
      (f₁ := (Subtype.val : S2 → E3) ∘ f) (f := F ∘ ψ) hev
    rw [e, mfderiv_comp y hFm hψd, mfderiv_eq_fderiv]
    rfl
  have e2 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) ((Subtype.val : S2 → E3) ∘ f) y =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (f y)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y) := mfderiv_comp y hval hmd
  have h3 : fderiv ℝ F w₁ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ y v) =
      fderiv ℝ F w₁ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ y v') := by
    have a := congrArg (fun L : TangentSpace 𝓘(ℝ, E2) y →L[ℝ] E3 => L v) (e1.symm.trans e2)
    have b := congrArg (fun L : TangentSpace 𝓘(ℝ, E2) y →L[ℝ] E3 => L v') (e1.symm.trans e2)
    simp only [ContinuousLinearMap.comp_apply] at a b
    exact a.trans ((congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (f y)) hvv).trans
      b.symm)
  have h4 := hinj h3
  rw [s2_mfderiv_chart z y hy] at h4
  exact (s2_tcc_inv z y hy v).symm.trans ((congrArg (tangentCoordChange 𝓘(ℝ, E2) z y y) h4).trans
    (s2_tcc_inv z y hy v'))

set_option maxHeartbeats 1600000 in
include hA in
/-- **The radius condition at the stabilization point holds for a small radius**, for an atlas
with the standard neck charts and `s₀ = 1`. -/
theorem p1g18_exists_rad (h1 : ∀ j, A.s0 j = 1) : ∃ r > 0, P1g18Rad hA δ h0 hmono hD r := by
  obtain ⟨i, p, hp, hx⟩ := p1g18_pt1_core hA h1
  obtain ⟨z₀, hc, hz₀⟩ := p1g18_center_inl hx
  obtain ⟨K, hK0, hK⟩ := p1NEta_bound hA δ h0 hmono hD
  rw [hc] at hz₀
  set ψ := extChartAt 𝓘(ℝ, E2) z₀
  set w₁ := twoSpheres.place (Sum.inl z₀ : twoSpheres.S) (A.ε i) p
  have hpt : pt 1 ∈ ψ.source := by rw [← hz₀]; exact s2_symm_mem_source z₀ w₁
  have hw₁ : ψ (pt 1) = w₁ := by rw [← hz₀]; exact ψ.right_inv (s2_mem_target z₀ w₁)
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
  refine ⟨1 / (M + 1), by positivity, fun x hxr => ?_⟩
  set η := p1NEta hA δ h0 hmono hD x
  set c := p1nzRd p1NFold (Sum.inl z₀ : twoSpheres.S) η
  obtain ⟨hcd, -, hDc⟩ := (hK x).1 i p hp
  rw [hc] at hcd hDc
  -- `c(w₁) = 0`
  have hc0 : c w₁ = 0 := by
    change p1nzRd p1NFold (Sum.inl z₀ : twoSpheres.S) η w₁ = 0
    have hη1 : η (Sum.inl (pt 1)) = 0 := (p1NEta_spec hA δ h0 hmono hD x).2.2.2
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

end Wit

end GWMemoir
