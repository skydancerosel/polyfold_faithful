import GWMemoir.P1Cls7Reg

/-!
# Classification of the solutions of `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the holomorphic chart objects over
`a = 0` of small chart norm are in normal form

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9),
Proposition 3.12 (p. 69) and Remark 4.10, for genus `0`, three marked points, `Q = S² = ℙ¹`,
`J = jStd`.  `GWMemoir.P1Cls2` and `GWMemoir.P1Cls6` classify the holomorphic objects of the
ghost-bubble charts and of the charts at `D₁₂₃` over `a = 0` under three conditions on the map
`u = M_c ∘ exp_{u₀}(η_x)`: differentiable on both spheres, `C⁰`-close to a Möbius map on the main
sphere, missing a point on the ghost sphere.  Here these conditions are derived from the
holomorphy of the object and the smallness of the chart norm `‖x‖` alone:

* the `C⁰` conditions from the sup bound `p1c7_map0_close` (`GWMemoir.P1Cls7Sup`): `u` is within
  `ε` of `M_c` on the main sphere and of the constant `c₂` on the ghost, which then misses `-c₂`;
* differentiability from `p1c7_map0_mdiff` (`GWMemoir.P1Cls7Reg`): `H³ ⊂ C¹` off the nodal
  points, the removable singularity theorem at the nodal points.

## Main results

* **`p1c7_map0_hyps`**: for every centre `c` and `ε > 0` there is `r > 0` such that for
  `x ∈ E_{u₀}` with `‖x‖ < r` and `∂̄_{jStd}(M_c ∘ exp_{u₀}(η_x)) = 0` the map is differentiable on
  both spheres, within `ε` of `M_c` on the main sphere, and misses a point on the ghost;
* **`p1c7_N0_nf`**: for every stratum `s` and centre `c` there is `r > 0` such that every
  `jStd`-holomorphic object `p1nfObj s h x` of the ghost-bubble chart at `c` over `a = 0` with
  `‖x.2‖ < r` is in the normal form `P1ClsNNF` of the stratum `s` (`p1cls_N0_nf`);
* **`p1c7_TripObjF_nf`**: for every centre `c` there is `r > 0` such that every
  `jStd`-holomorphic object `p1TripObjF h hR x` of the chart at `D₁₂₃` over `a = 0` with
  `‖x.2‖ < r` is in the normal form `P1ClsTNF λ κ` (`p1cls_TripObjF_nf`);
* witnesses: `p1c7_N0_nf_hyps`, `p1c7_TripObjF_nf_hyps`: the centre `(0, 0)` of the chart meets
  the hypotheses for every `r > 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

section Hyps

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono) (L : LocalAddition E2 S2)

/-- **The hypotheses of `p1cls_two_nf` from the chart norm**: for every centre `c` and `ε > 0`
there is `r > 0` such that for every `x ∈ E_{u₀}` with `‖x‖ < r` and
`∂̄_{jStd}(M_c ∘ exp_{u₀}(η_x)) = 0`, the map `u = M_c ∘ exp_{u₀}(η_x)` is differentiable on both
spheres, `d(u(y, main), M_c(y)) < ε` for all `y`, and `u` misses a point on the ghost sphere. -/
theorem p1c7_map0_hyps (c : p1Conf3) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r →
      (∀ z, twoSpheres.dbar jStd (p1NMap0 L c (p1NEta hA δ h0 hmono hD x)) z = 0) →
      (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
        (p1NMap0 L c (p1NEta hA δ h0 hmono hD x) ∘ Sum.inl) y) ∧
      (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
        (p1NMap0 L c (p1NEta hA δ h0 hmono hD x) ∘ Sum.inr) y) ∧
      (∀ y, dist (p1NMap0 L c (p1NEta hA δ h0 hmono hD x) (Sum.inl y)) ((p1MobAut c).φ y) < ε) ∧
      ∃ p₀, ∀ y, p1NMap0 L c (p1NEta hA δ h0 hmono hD x) (Sum.inr y) ≠ p₀ := by
  obtain ⟨r₁, hr₁, hcl⟩ := p1c7_map0_close hA δ h0 hmono hD L c
    (lt_min hε one_pos : 0 < min ε 1)
  obtain ⟨r₂, hr₂, hdf⟩ := p1c7_map0_mdiff hA δ h0 hmono hD L
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x hx hcr => ?_⟩
  obtain ⟨hcm, hcg⟩ := hcl x (hx.trans_le (min_le_left _ _))
  obtain ⟨hdl, hdr⟩ := hdf c x (hx.trans_le (min_le_right _ _)) hcr
  exact ⟨hdl, hdr, fun y => (hcm y).trans_le (min_le_left _ _),
    p1c7_map0_miss (min_le_right ε 1) hcg⟩

end Hyps

section Obj

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono)

/-- **The holomorphic objects over `a = 0` of the ghost-bubble charts of small chart norm are in
normal form**: for every stratum `s` and centre `c` there is `r > 0` such that every object
`p1nfObj s h x` of the chart at `c` (any radius `h : P1NFRad c r'`) at a point `x = (0, η)` with
`‖η‖ < r` which is `jStd`-holomorphic is in the normal form `P1ClsNNF` of the stratum `s`. -/
theorem p1c7_N0_nf (s : Fin 3) (c : p1Conf3) : ∃ r > 0, ∀ {hG : GlueCharts A}
    {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {rc : ℝ}
    (h : P1NFRad hA δ h0 hmono hD c rc) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ rc),
    x.1.1 = 0 → ‖x.1.2‖ < r → (p1nfObj s h x).IsHolomorphic jStd →
      ∃ c' : p1Conf3, P1ClsNNF (p1nfObj s h x) s c' := by
  obtain ⟨ε, hε, H⟩ := p1cls_N0_nf s (p1MobAut c)
  obtain ⟨r, hr, hh⟩ := p1c7_map0_hyps hA δ h0 hmono hD p1NLoc c hε
  refine ⟨r, hr, fun {hG hσ hδ0 β hβ rc} h x ha0 hx hhol => ?_⟩
  rw [p1nfObj_of_zero s h x ha0] at hhol ⊢
  obtain ⟨hdl, hdr, hcl, hgh⟩ := hh x.1.2 hx fun z => hhol z
  obtain ⟨hc, hnf⟩ := H _ _ _ _ hhol hdl hdr hcl hgh
  exact ⟨_, hnf⟩

/-- **The hypotheses of `p1c7_N0_nf` are met** at the centre `(0, 0)` of the chart, for every
`r > 0`: there the object is `p1NCentre s c δ₀`, which is holomorphic. -/
theorem p1c7_N0_nf_hyps (s : Fin 3) {c : p1Conf3} {hG : GlueCharts A} {hσ : P1NSigDisc A}
    {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {rc : ℝ} (h : P1NFRad hA δ h0 hmono hD c rc)
    (hd : δ 0 < 2 * Real.pi) {r : ℝ} (hr : 0 < r) :
    (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h.pos).1.1 = 0 ∧
      ‖(p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h.pos).1.2‖ < r ∧
      (p1nfObj s h (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h.pos)).IsHolomorphic jStd := by
  refine ⟨rfl, by simpa [p1NO0] using hr, ?_⟩
  rw [p1nfObj_centre s h hd]
  intro z
  exact (p1cls_two_nf_hyps c).2.2.1 z

/-- **The holomorphic objects over `a = 0` of the charts at `D₁₂₃` of small chart norm are in
normal form**: for every centre `c` there is `r > 0` such that every object `p1TripObjF h hR x`
of the chart at `c` at a point `x = (0, η)` with `‖η‖ < r` which is `jStd`-holomorphic is in the
normal form `P1ClsTNF λ κ`. -/
theorem p1c7_TripObjF_nf (c : p1Conf3) : ∃ r > 0, ∀ {hG : GlueCharts A}
    {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {l κ : ℂ}
    (h : P1TripLam l κ) {rc : ℝ} (hR : P1NFRad hA δ h0 hmono hD c rc)
    (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ rc),
    x.1.1 = 0 → ‖x.1.2‖ < r → (p1TripObjF h hR x).IsHolomorphic jStd →
      ∃ c' : p1Conf3, P1ClsTNF (p1TripObjF h hR x) l κ h c' := by
  obtain ⟨ε, hε, H⟩ := p1cls_T0_nf (p1MobAut c)
  obtain ⟨r, hr, hh⟩ := p1c7_map0_hyps hA δ h0 hmono hD p1NLoc c hε
  refine ⟨r, hr, fun {hG hσ hδ0 β hβ l κ} h {rc} hR x ha0 hx hhol => ?_⟩
  obtain ⟨hst, e⟩ := p1cls_forget_congr p1TripLab (p1TripObj_of_zero h hR x ha0)
    (p1TripObj_forget_stable h hR x)
  have e' : p1TripObjF h hR x = _ := e
  rw [e'] at hhol ⊢
  obtain ⟨hdl, hdr, hcl, hgh⟩ := hh x.1.2 hx fun z => hhol z
  obtain ⟨hc, hnf⟩ := H h _ _ _ _ hst hhol hdl hdr hcl hgh
  exact ⟨_, hnf⟩

/-- **The hypotheses of `p1c7_TripObjF_nf` are met** at the centre `(0, 0)` of the chart, for
every `r > 0`: there the map is the centre `u_c`, which is holomorphic. -/
theorem p1c7_TripObjF_nf_hyps {c : p1Conf3} {hG : GlueCharts A} {hσ : P1NSigDisc A}
    {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {l κ : ℂ} (h : P1TripLam l κ) {rc : ℝ}
    (hR : P1NFRad hA δ h0 hmono hD c rc) {r : ℝ} (hr : 0 < r) :
    (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ hR.pos).1.1 = 0 ∧
      ‖(p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ hR.pos).1.2‖ < r ∧
      (p1TripObjF h hR (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ hR.pos)).IsHolomorphic jStd := by
  refine ⟨rfl, by simpa [p1NO0] using hr, ?_⟩
  set x := p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ hR.pos
  obtain ⟨hst, e⟩ := p1cls_forget_congr p1TripLab (p1TripObj_of_zero h hR x rfl)
    (p1TripObj_forget_stable h hR x)
  have e' : p1TripObjF h hR x = _ := e
  rw [e']
  have e2 : p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2) = p1NCentreU c :=
    (p1NMap0_eta p1NLoc hA δ h0 hmono hD c 0).2.2
  intro z
  change twoSpheres.dbar jStd (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2)) z = 0
  rw [e2]
  exact (p1cls_two_nf_hyps c).2.2.1 z

end Obj

end GWMemoir
