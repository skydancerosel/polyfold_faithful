import GWMemoir.P1GlGl40

/-!
# The chart of `D₁₂₃` into the model at a smooth centre: the parameters `(a, κ)` on the model

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1GlGl40`.

**`p1g41_exists_aOf`**: at a smooth centre `C`, let the two points `y♯ⱼ = Θ_T(a₀, κ₀)⁻¹(eⱼ)`,
`j = 0, 1`, be base points for the maps `W_v` of the discs `i₀`, `i₁` at `v₀` (`p1g24Ok`,
injective derivative, values `τⱼ`).  Then there are an open `O ∋ v₀` and `α : O → ℂ²`,
sc-smooth, with `α(v₀) = (a₀, κ₀)`, such that for `v ∈ O`, `α(v) = (a, κ)` has `0 < |a| < 1/2`,
`P1TripLam λ κ`, and `W_v(ψ(Θ_T(a, κ)⁻¹ eⱼ)) = τⱼ` (two applications of `p1g25_exists_sharp` and
the reading `p1tvAK` of `GWMemoir.P1TSmInv5`; as `p1tst_exists_aOf` for the smooth chart).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Aof

variable {C : P1ggCentre} (i₀ i₁ : Fin C.A.nd)

/-- **The parameters `(a, κ)` as an sc-smooth function on the model at a smooth centre.** -/
theorem p1g41_exists_aOf {l a₀ κ₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) (hκ₀ : P1TripLam l κ₀) {v₀ : C.W 0}
    {τ₀ τ₁ : E2}
    (hys0 : p1tsThi l a₀ κ₀ (pt 0) ∈ (extChartAt 𝓘(ℝ, E2) (C.A.center i₀)).source)
    (hys1 : p1tsThi l a₀ κ₀ (pt 1) ∈ (extChartAt 𝓘(ℝ, E2) (C.A.center i₁)).source)
    (h0 : p1g24Ok i₀ v₀ (extChartAt 𝓘(ℝ, E2) (C.A.center i₀) (p1tsThi l a₀ κ₀ (pt 0))))
    (hinj0 : Injective
      (p1g24D i₀ v₀ (extChartAt 𝓘(ℝ, E2) (C.A.center i₀) (p1tsThi l a₀ κ₀ (pt 0)))))
    (hτ0 : p1g24W i₀ v₀ (extChartAt 𝓘(ℝ, E2) (C.A.center i₀) (p1tsThi l a₀ κ₀ (pt 0))) = τ₀)
    (h1 : p1g24Ok i₁ v₀ (extChartAt 𝓘(ℝ, E2) (C.A.center i₁) (p1tsThi l a₀ κ₀ (pt 1))))
    (hinj1 : Injective
      (p1g24D i₁ v₀ (extChartAt 𝓘(ℝ, E2) (C.A.center i₁) (p1tsThi l a₀ κ₀ (pt 1)))))
    (hτ1 : p1g24W i₁ v₀ (extChartAt 𝓘(ℝ, E2) (C.A.center i₁) (p1tsThi l a₀ κ₀ (pt 1))) = τ₁) :
    ∃ (O : Set (C.W 0)) (α : C.W 0 → (ScBanach.const (ℂ × ℂ)) 0),
      IsOpen O ∧ v₀ ∈ O ∧ α v₀ = (a₀, κ₀) ∧
      (∀ v ∈ O, (α v).1 ∈ t4kΛ ∧ P1TripLam l (α v).2 ∧
        p1tsThi l (α v).1 (α v).2 (pt 0) ∈ (extChartAt 𝓘(ℝ, E2) (C.A.center i₀)).source ∧
        p1g24W i₀ v (extChartAt 𝓘(ℝ, E2) (C.A.center i₀)
          (p1tsThi l (α v).1 (α v).2 (pt 0))) = τ₀ ∧
        p1tsThi l (α v).1 (α v).2 (pt 1) ∈ (extChartAt 𝓘(ℝ, E2) (C.A.center i₁)).source ∧
        p1g24W i₁ v (extChartAt 𝓘(ℝ, E2) (C.A.center i₁)
          (p1tsThi l (α v).1 (α v).2 (pt 1))) = τ₁) ∧
      IsScSmooth (F := ScBanach.const (ℂ × ℂ)) O α := by
  obtain ⟨S, Tset, μ, hSo, hTo, ha₀S, hSΛ, hST, hμT, hμl, hμr, hμs⟩ :=
    t4n_lam_localInv ha₀.1 ha₀.2
  have hSΛ' : S ⊆ t4kΛ := fun a ha => hSΛ a ha
  set z₀ := C.A.center i₀
  set z₁ := C.A.center i₁
  set ψ₀ := extChartAt 𝓘(ℝ, E2) z₀
  set ψ₁ := extChartAt 𝓘(ℝ, E2) z₁
  set y₀ := p1tvYs l a₀ κ₀
  obtain ⟨O₀, e₀, g₀, hO₀, hv₀O₀, -, hg₀v₀, hg₀sol, -, -, hg₀s⟩ :=
    p1g25_exists_sharp i₀ h0 hinj0 hτ0
  obtain ⟨O₁, e₁, g₁, hO₁, hv₀O₁, -, hg₁v₀, hg₁sol, -, -, hg₁s⟩ :=
    p1g25_exists_sharp i₁ h1 hinj1 hτ1
  set Λ' := p1tvLam z₀ z₁ l Tset
  have hΛ'o : IsOpen Λ' := isOpen_p1tvLam z₀ z₁ l hTo
  set G : C.W 0 → (ScBanach.const (E2 × E2)) 0 := fun v => (g₀ v, g₁ v) with hG
  have hGc : ContinuousOn G (O₀ ∩ O₁) :=
    ((hg₀s 0).continuousOn_base.mono inter_subset_left).prodMk
      ((hg₁s 0).continuousOn_base.mono inter_subset_right)
  set O := (O₀ ∩ O₁) ∩ G ⁻¹' Λ' with hOdef
  have hO : IsOpen O := hGc.isOpen_inter_preimage (hO₀.inter hO₁) hΛ'o
  set α : C.W 0 → (ScBanach.const (ℂ × ℂ)) 0 := fun v => p1tvAK μ l (p1tvCh z₀ z₁ (G v))
    with hαdef
  -- the base point
  have hGv₀ : G v₀ = (ψ₀ y₀.1, ψ₁ y₀.2) := Prod.ext hg₀v₀ hg₁v₀
  have hCh₀ : p1tvCh z₀ z₁ (G v₀) = y₀ := by
    rw [hGv₀]
    exact Prod.ext (ψ₀.left_inv hys0) (ψ₁.left_inv hys1)
  have hgood₀ : y₀ ∈ p1tvGood l Tset := p1tvYs_good ha₀ hκ₀ (hST ha₀S)
  have hv₀O : v₀ ∈ O := by
    refine ⟨⟨hv₀O₀, hv₀O₁⟩, ?_, ?_, ?_⟩
    · change (G v₀).1 ∈ ψ₀.target
      rw [hGv₀]; exact ψ₀.map_source hys0
    · change (G v₀).2 ∈ ψ₁.target
      rw [hGv₀]; exact ψ₁.map_source hys1
    · change p1tvCh z₀ z₁ (G v₀) ∈ _
      rw [hCh₀]; exact hgood₀
  have hαv₀ : α v₀ = (a₀, κ₀) := by
    change p1tvAK μ l (p1tvCh z₀ z₁ (G v₀)) = _
    rw [hCh₀]
    exact p1tvAK_Ys ha₀ hκ₀ (hμl a₀ ha₀S)
  -- the solution property
  have hsolα : ∀ v ∈ O, (α v).1 ∈ t4kΛ ∧ P1TripLam l (α v).2 ∧
      p1tsThi l (α v).1 (α v).2 (pt 0) ∈ ψ₀.source ∧
      p1g24W i₀ v (ψ₀ (p1tsThi l (α v).1 (α v).2 (pt 0))) = τ₀ ∧
      p1tsThi l (α v).1 (α v).2 (pt 1) ∈ ψ₁.source ∧
      p1g24W i₁ v (ψ₁ (p1tsThi l (α v).1 (α v).2 (pt 1))) = τ₁ := by
    intro v hv
    obtain ⟨⟨hv0, hv1⟩, ht0, ht1, hgood⟩ := hv
    obtain ⟨haS, hK, -⟩ := p1tvAK_spec hSΛ' hμT hμr hgood
    obtain ⟨e0, e1⟩ := p1tvAK_thi hSΛ' hμT hμr hgood
    have ht0' : g₀ v ∈ ψ₀.target := ht0
    have ht1' : g₁ v ∈ ψ₁.target := ht1
    have e0' : p1tsThi l (α v).1 (α v).2 (pt 0) = ψ₀.symm (g₀ v) := e0
    have e1' : p1tsThi l (α v).1 (α v).2 (pt 1) = ψ₁.symm (g₁ v) := e1
    refine ⟨hSΛ' haS, hK, ?_, ?_, ?_, ?_⟩
    · rw [e0']; exact ψ₀.map_target ht0'
    · rw [e0', ψ₀.right_inv ht0']; exact (hg₀sol v hv0).2
    · rw [e1']; exact ψ₁.map_target ht1'
    · rw [e1', ψ₁.right_inv ht1']; exact (hg₁sol v hv1).2
  -- sc-smoothness
  have hOd : IsScDomain C.W O := p1nfi_isScDomain hO
  have hAE := isScSmooth_of_contDiffOn_const_finiteDim (F := ScBanach.const (ℂ × ℂ))
    (p1nfi_isScDomain hΛ'o) (contDiffOn_p1tvAE (μ := μ) (l := l) z₀ z₁ hTo hμs)
  have hg₀' : IsScSmooth (F := ScBanach.const E2) O g₀ :=
    IsScSmooth.of_subset hOd (fun x hx => hx.1.1) hg₀s
  have hg₁' : IsScSmooth (F := ScBanach.const E2) O g₁ :=
    IsScSmooth.of_subset hOd (fun x hx => hx.1.2) hg₁s
  have hpair := hg₀'.scPair hOd hg₁'
  have hGs : IsScSmooth (E := C.W) (F := ScBanach.const (E2 × E2)) O
      (p1tvPairOp 0 ∘ scPair g₀ g₁) :=
    IsScSmooth.comp hOd (isScDomain_univ _)
      (p1tvPairOp.isScSmooth (isScDomain_univ _)) hpair
      (mapsTo_univ _ _)
  have hGs' : IsScSmooth (E := C.W) (F := ScBanach.const (E2 × E2)) O G :=
    hGs.congr hOd fun _ _ => rfl
  have hsm : IsScSmooth (E := C.W) (F := ScBanach.const (ℂ × ℂ)) O α :=
    IsScSmooth.comp hOd (p1nfi_isScDomain hΛ'o) hAE hGs' fun x hx => hx.2
  exact ⟨O, α, hO, hv₀O, hαv₀, hsolα, hsm⟩

end Aof

end GWMemoir
