import GWMemoir.P1GlGl26

/-!
# The one-node chart into the model at a smooth centre: the gluing parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1GlGl26`.

The gluing parameter `a` of a point of the model at a smooth centre `C` is read from the point
`y♯(v)` where `ex(u, ξ_v)` takes the value `M_c(e₁)` (`p1g25_exists_sharp`), as in
`GWMemoir.P1NSmInv8`: `a = μ(χ(L_s(y♯)))` (`p1nsiAY`), `μ` a local inverse of `a ↦ κ(c(a))`.

* **`p1g27_exists_aOf`**: at a base point `λ₀ = ψ_z(y*(a₀))` of `W_{v₀}` with injective
  derivative and `W_{v₀}(λ₀) = τ`, there are an open `O ∋ v₀`, an open `S ∋ a₀` in
  `0 < |a| < 1/2`, `e > 0` and an sc-smooth `α : O → ℂ` with `α(v₀) = a₀`, such that
  `W_v(ψ_z(y*(α v))) = τ` with `ψ_z(y*(α v))` in `closedBall λ₀ e`, and `α(v)` is the only
  `a ∈ S` with this property.
* **`p1g27_exists_centre`**: at a glued point `x₀` of `N_s` there is a smooth centre `u` with
  `T_{x₀}` in the hemispheres of `u` and an atlas as in `p1g26_exists_atlas`.

The hypotheses of `p1g27_exists_aOf` at the base point are supplied by `p1g26_base`; the two are
combined in `p1g33_inv` (`GWMemoir.P1GlGl33`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The gluing parameter on the model -/

section Aof

variable {C : P1ggCentre} (i : Fin C.A.nd)

/-- **The gluing parameter as an sc-smooth function on the model at a smooth centre.** -/
theorem p1g27_exists_aOf (s : Fin 3) {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) {v₀ : C.W 0} {τ : E2}
    (hys : p1nsiYs s a₀ ∈ (extChartAt 𝓘(ℝ, E2) (C.A.center i)).source)
    (h : p1g24Ok i v₀ (extChartAt 𝓘(ℝ, E2) (C.A.center i) (p1nsiYs s a₀)))
    (hinj : Injective (p1g24D i v₀ (extChartAt 𝓘(ℝ, E2) (C.A.center i) (p1nsiYs s a₀))))
    (hτ : p1g24W i v₀ (extChartAt 𝓘(ℝ, E2) (C.A.center i) (p1nsiYs s a₀)) = τ) :
    ∃ (O : Set (C.W 0)) (S : Set ℂ) (e : ℝ) (α : C.W 0 → (ScBanach.const ℂ) 0),
      IsOpen O ∧ v₀ ∈ O ∧ IsOpen S ∧ a₀ ∈ S ∧ S ⊆ t4kΛ ∧ 0 < e ∧ α v₀ = a₀ ∧
      (∀ v ∈ O, α v ∈ S ∧ p1nsiYs s (α v) ∈ (extChartAt 𝓘(ℝ, E2) (C.A.center i)).source ∧
        extChartAt 𝓘(ℝ, E2) (C.A.center i) (p1nsiYs s (α v)) ∈
          closedBall (extChartAt 𝓘(ℝ, E2) (C.A.center i) (p1nsiYs s a₀)) e ∧
        p1g24W i v (extChartAt 𝓘(ℝ, E2) (C.A.center i) (p1nsiYs s (α v))) = τ) ∧
      (∀ v ∈ O, ∀ a ∈ S, p1nsiYs s a ∈ (extChartAt 𝓘(ℝ, E2) (C.A.center i)).source →
        extChartAt 𝓘(ℝ, E2) (C.A.center i) (p1nsiYs s a) ∈
          closedBall (extChartAt 𝓘(ℝ, E2) (C.A.center i) (p1nsiYs s a₀)) e →
        p1g24W i v (extChartAt 𝓘(ℝ, E2) (C.A.center i) (p1nsiYs s a)) = τ → α v = a) ∧
      IsScSmooth (F := ScBanach.const ℂ) O α := by
  set z : S2 := C.A.center i
  set ψ := extChartAt 𝓘(ℝ, E2) z
  set l₁ := ψ (p1nsiYs s a₀)
  obtain ⟨S, T, μ, hSo, hTo, ha₀S, hSΛ, hST, hμT, hμl, hμr, hμs⟩ :=
    t4n_lam_localInv ha₀.1 ha₀.2
  have hSΛ' : S ⊆ t4kΛ := fun a ha => hSΛ a ha
  obtain ⟨O₁, e, g, hO₁, hv₀O₁, he, hgv₀, hgsol, hguniq, hgc, hgs⟩ :=
    p1g25_exists_sharp i h hinj hτ
  set Λ' := p1nsiLam s z T
  have hΛ'o : IsOpen Λ' := isOpen_p1nsiLam s z hTo
  set O := O₁ ∩ g ⁻¹' Λ'
  have hO : IsOpen O := hgc.isOpen_inter_preimage hO₁ hΛ'o
  set α : C.W 0 → (ScBanach.const ℂ) 0 := fun v => p1nsiAY s μ (ψ.symm (g v))
  -- the base point
  have hY₀ := p1nsiLs_Ys s ha₀
  have hl₁Λ : l₁ ∈ Λ' := by
    refine ⟨ψ.map_source hys, ?_, ?_, ?_⟩
    · change ψ.symm (ψ (p1nsiYs s a₀)) ∈ _
      rw [ψ.left_inv hys]
      exact hY₀.1
    · change p1nsiLs s (ψ.symm (ψ (p1nsiYs s a₀))) ≠ _
      rw [ψ.left_inv hys, hY₀.2]
      exact nodeSa_chi_symm_ne _
    · change nodeU_chart (p1nsiLs s (ψ.symm (ψ (p1nsiYs s a₀)))) ∈ T
      rw [ψ.left_inv hys, hY₀.2, p1nsi_chi_K]
      exact hST ha₀S
  have hv₀O : v₀ ∈ O := ⟨hv₀O₁, by change g v₀ ∈ Λ'; rw [hgv₀]; exact hl₁Λ⟩
  have hαv₀ : α v₀ = a₀ := by
    change p1nsiAY s μ (ψ.symm (g v₀)) = a₀
    rw [hgv₀]
    change p1nsiAY s μ (ψ.symm (ψ (p1nsiYs s a₀))) = a₀
    rw [ψ.left_inv hys]
    exact p1nsiAY_Ys s hμl ha₀ ha₀S
  -- the solution property
  have hsolα : ∀ v ∈ O, α v ∈ S ∧ p1nsiYs s (α v) ∈ ψ.source ∧
      ψ (p1nsiYs s (α v)) ∈ closedBall l₁ e ∧ p1g24W i v (ψ (p1nsiYs s (α v))) = τ := by
    intro v hv
    have hl : g v ∈ Λ' := hv.2
    obtain ⟨hαS, hαY⟩ := p1nsiYs_AY s hSΛ' hμT hμr hl.2.1 hl.2.2.1 hl.2.2.2
    have hY : p1nsiYs s (α v) = ψ.symm (g v) := hαY
    rw [hY, ψ.right_inv hl.1]
    exact ⟨hαS, ψ.map_target hl.1, (hgsol v hv.1).1, (hgsol v hv.1).2⟩
  -- uniqueness
  have huα : ∀ v ∈ O, ∀ a ∈ S, p1nsiYs s a ∈ ψ.source → ψ (p1nsiYs s a) ∈ closedBall l₁ e →
      p1g24W i v (ψ (p1nsiYs s a)) = τ → α v = a := by
    intro v hv a haS has hal hGa
    have e' := hguniq v hv.1 _ hal hGa
    change p1nsiAY s μ (ψ.symm (g v)) = a
    rw [← e', ψ.left_inv has]
    exact p1nsiAY_Ys s hμl (hSΛ' haS) haS
  -- sc-smoothness
  have hsm : IsScSmooth (F := ScBanach.const ℂ) O α := by
    have hAE := isScSmooth_of_contDiffOn_const_finiteDim (F := ScBanach.const ℂ)
      (p1nsi_isScDomain hΛ'o) (contDiffOn_p1nsiAE s z hTo hμs)
    have hg' : IsScSmooth (F := ScBanach.const E2) O g :=
      IsScSmooth.of_subset (p1nsi_isScDomain hO) inter_subset_left hgs
    exact IsScSmooth.comp (p1nsi_isScDomain hO) (p1nsi_isScDomain hΛ'o) hAE hg'
      fun v hv => hv.2
  exact ⟨O, S, e, α, hO, hv₀O, hSo, ha₀S, hSΛ', he, hαv₀, hsolα, huα, hsm⟩

end Aof

/-! ## 2. The centre at a glued point -/

section Centre

variable {c : p1Conf3}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}

/-- **A centre at a glued point with an atlas as in `p1g26_exists_atlas`.** -/
theorem p1g27_exists_centre (s : Fin 3)
    {x₀ : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0} (ha₀ : x₀.1 ∈ t4kΛ) :
    ∃ (u : sphere3.S → S2) (_ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
      (As : SectionAtlas (E := E2) sphere3 ncMU), DiscsInCharts As ∧ DiscsInChartsAt u As ∧
        P1g26Atlas u As ∧ ∀ y, p1g14Tx c hA δ h0 hmono hD s x₀ y ∈ ncM_hemi (u y) := by
  obtain ⟨u, hu, hh⟩ := p1g6_exists_smooth_hemi (p1g14_continuous_Tx (c := c) s ha₀)
  obtain ⟨As, hAs, hDu, hAt⟩ := p1g26_exists_atlas hu.continuous
  exact ⟨u, hu, As, hAs, hDu, hAt, hh⟩

end Centre

end GWMemoir
