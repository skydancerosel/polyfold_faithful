import GWMemoir.P1NN46

/-!
# Two ghost-bubble charts of one stratum: the overlap over `a = 0` for nearby centres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (the transitions between charts of the same type), for the
ghost-bubble charts `N_s(c)`, `N_s(c')` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

`GWMemoir.p1nl_pair_hyps` (all hypotheses for every `c'` near `c`, the base point conditions for
every `x₁` near `0`) and `GWMemoir.p1nl_zero_slice_u` (the radius `p1nlRsU` independent of the
pair) give, with no hypothesis on the pair other than `c'` near `c`:

**`p1nl_zero_slice_near`**: for every `c'` in a neighbourhood of `c` (depending only on `c` and
the atlas) and all radii and families, there is `ε > 0` such that every point `(0, x₁)` of the
overlap of `N_s(c)` and `N_s(c')` with `‖x₁‖ < ε` has an open `V ∋ x₁` and an sc-smooth `v'` on
`V` with: every `(0, x)`, `x ∈ V`, lies in the overlap, and `τ(0, x) = (0, v'(x))`.

This is the part over `a = 0` of the forward half `P1nnFwdOff` (and of `P1nnOpenOff`) for
nearby centres, at base points with small `‖x₁‖`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

section Near

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- **The overlap over `a = 0` for nearby centres**: for every `c'` near `c`, all radii `r, r'`
and every family containing `N_s(c)` and `N_s(c')`, there is `ε > 0` such that every point
`(0, x₁)` of the overlap with `‖x₁‖ < ε` has an open `V ∋ x₁` of points with `‖x‖ < r`, and an
sc-smooth `v'` on `V` with `‖v'(x)‖ < r'`, such that every `(0, x)` with `x ∈ V` lies in the
overlap and `τ(0, x) = (0, v'(x))`. -/
theorem p1nl_zero_slice_near (s : Fin 3) (h1 : ∀ j, A.s0 j = 1) (hδ : ∀ n, δ n < 2 * Real.pi)
    (c : p1Conf3) :
    ∀ᶠ c' in 𝓝 c, ∀ {r r' : ℝ} (h : P1NFRad hA δ h0 hmono hD c r)
      (hS : P1NPSig hA δ h0 hmono hD r) (h' : P1NFRad hA δ h0 hmono hD c' r')
      (hS' : P1NPSig hA δ h0 hmono hD r') {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
      {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
      (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
      (hN' : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h' ⊆ ⋃ i, Ob i),
      ∃ ε : ℝ, 0 < ε ∧ ∀ q₁ : (p1nstN s h hS h1 hN (haut := haut)).O,
        q₁ ∈ p1nstV (p1nstN s h hS h1 hN (haut := haut)) (p1nstN s h' hS' h1 hN' (haut := haut)) →
        q₁.down.1.1 = 0 → ‖q₁.down.1.2‖ < ε →
        ∃ (V : Set ((p1NEuSc hA δ h0 hmono hD) 0))
          (v' : (p1NEuSc hA δ h0 hmono hD) 0 → (p1NEuSc hA δ h0 hmono hD) 0),
          IsOpen V ∧ q₁.down.1.2 ∈ V ∧ IsScSmooth V v' ∧ (∀ x ∈ V, ‖x‖ < r ∧ ‖v' x‖ < r') ∧
          ∀ q : (p1nstN s h hS h1 hN (haut := haut)).O, q.down.1.1 = 0 → q.down.1.2 ∈ V →
            q ∈ p1nstV (p1nstN s h hS h1 hN (haut := haut))
                (p1nstN s h' hS' h1 hN' (haut := haut)) ∧
              (p1nstTau (p1nstN s h hS h1 hN (haut := haut))
                (p1nstN s h' hS' h1 hN' (haut := haut)) q).down.1.1 = 0 ∧
              (p1nstTau (p1nstN s h hS h1 hN (haut := haut))
                (p1nstN s h' hS' h1 hN' (haut := haut)) q).down.1.2 = v' q.down.1.2 := by
  filter_upwards [p1nl_pair_hyps hA δ h0 hmono hD hG h1 c] with c' hc'
  intro r r' h hS h' hS' ι Ob haut hN hN'
  obtain ⟨hg, r₀, z, κ₀, G, -, hQe, hQ, hGc, hGs, ρF, Λ, dd, hΛ, hd, hΛb, hF, m, hm, hx⟩ := hc'
  obtain ⟨ε, hε, hεx⟩ := Metric.eventually_nhds_iff.1 hx
  have hRs := p1nlRsU_pos hA δ h0 hmono hD s h1
  refine ⟨min ε (p1nlRsU hA δ h0 hmono hD s h1), lt_min hε hRs, fun q₁ hq₁ ha₁ hx₁ => ?_⟩
  have hd₁ : dist q₁.down.1.2 0 < ε := by
    rw [dist_zero_right]; exact lt_of_lt_of_le hx₁ (min_le_left _ _)
  obtain ⟨hx₁', hb₁, hmar₁⟩ := hεx hd₁
  exact p1nl_zero_slice_u s h hS h' hS' h1 hN hN' hδ hg hQe hQ hGc hGs hd hΛ hΛb hF hq₁ ha₁
    (lt_of_lt_of_le hx₁ (min_le_right _ _)) hx₁' hb₁ hm hmar₁

end Near

/-! ## Witnesses -/

section Witness

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **Witness for the hypotheses of `GWMemoir.p1nl_pair_margin`**: at `c' = c` the data of
`GWMemoir.p1nl_pair_data` have `ψ_z⁻¹(κ₀) = e₁ ≠ e₀, e₂`, `G 0 = 0`, and the margin at `x = 0`
is `≥ 4 · 1/8`. -/
theorem p1nl_pair_margin_witness (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1) (c : p1Conf3) :
    ∃ (r₀ : ℝ) (z : S2) (κ₀ : E2) (G : (p1NEuSc hA δ h0 hmono hD) 0 → E2), 0 < r₀ ∧
      ContinuousOn G {x | ‖x‖ < r₀} ∧ G 0 = 0 ∧
      (extChartAt 𝓘(ℝ, E2) z).symm κ₀ ≠ pt 0 ∧ (extChartAt 𝓘(ℝ, E2) z).symm κ₀ ≠ pt 2 ∧
      ∀ y : S2, 4 * (1 / 8 : ℝ) ≤
        p1nnIP (p1nnQc z) (p1MobInv c ∘ p1Mob c) (t4zlR.symm κ₀, y, 0, 0) := by
  obtain ⟨-, r₀, z, κ₀, G, hr₀, -, -, hGc, -, hG0, hκ, -⟩ :=
    (p1nl_pair_data hA δ h0 hmono hD hG h1 c).self_of_nhds
  have hκ1 : (extChartAt 𝓘(ℝ, E2) z).symm κ₀ = pt 1 := by rw [hκ, p1MobInv_eval]
  refine ⟨r₀, z, κ₀, G, hr₀, hGc, hG0, by rw [hκ1]; exact p1nn_pt01.symm,
    by rw [hκ1]; exact p1nn_pt12, (p1nl_pair_margin0 c).self_of_nhds z κ₀ hκ⟩

end Witness

end GWMemoir
