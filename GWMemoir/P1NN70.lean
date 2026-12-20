import GWMemoir.P1NN69
import GWMemoir.P1NN60

/-!
# Two ghost-bubble charts of one stratum: Theorem 2.57 for the inverse neck data

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.1, (5.4)–(5.5)
and §2.6, Theorem 2.57, for the inverse neck data of the transition between the ghost-bubble
charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` (`GWMemoir.P1NN69`): the parameter is the gluing parameter `a′`
of the second chart, `b = B(a′, Z(v))` the one of the first chart, and the neck maps are those
of the inverse coefficients `κ′₁, κ′₂, d′₊, d′₋`.

The decay estimate `p1nc_lf_RP_bound` and the normal form `p1nc_lf_nfGermDecay` of
`GWMemoir.P1NN59`, `GWMemoir.P1NN60` are stated for any smooth coefficients, so they apply.

## Main results

* **`p1nex_data_nf`**: for `p1nexIB z₀ h ρ`, smooth `Z` and compact `K` there are `M, δ, h₀` such
  that for every open `V ⊆ K` with `|Z − z₀| < δ` on `V` and every `h₁ ≥ h₀` there are data
  `p1ncLfData H` for the inverse coefficients with `germ257_NFGermDecay`.
* **`p1nex_theorem_2_57`**: Theorem 2.57 for these data: the map `Φ` is sc-smooth on an open
  neighbourhood of `{0} × V`; witness `p1nex_data_nf_witness` (`z₀ = i`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter Metric Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (glLength glTwist IsCutoff famDom scPair)
open Neck.Trans257

section Thm

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

variable {z₀ : ℂ}

/-- **The inverse neck data in the normal form with germ decay.** -/
theorem p1nex_data_nf {h : ℂ × ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hIB : p1nexIB z₀ h ρ)
    {Z : W → ℂ} (hZ : ContDiff ℝ ∞ Z) {Kv : Set W} (hKv : IsCompact Kv) :
    ∃ M, 0 ≤ M ∧ ∃ δ > 0, ∃ h₀, 1 ≤ h₀ ∧ ∀ V : Set W, IsOpen V → V ⊆ Kv →
      (∀ v ∈ V, ‖Z v - z₀‖ < δ) → ∀ h₁, h₀ ≤ h₁ → ∃ ε > 0,
      ∃ H : p1ncLfHyp ε V h₁ (p1nexB h Z) (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
          (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSp h) Z)
          (p1ncLfKc z₀ ρ (p1nexSm h) Z) M,
        germ257_NFGermDecay (p1ncLfData H) := by
  obtain ⟨M, hM, δ, hδ, -, hall⟩ := p1nex_hyp hρ hIB hZ
  have hsm : ∀ f : ℂ × ℂ → ℂ, (∀ x : ℂ × ℂ, dist x (0, z₀) < ρ → AnalyticAt ℂ f x) →
      ∀ x, dist x (0, z₀) < ρ → ContDiffAt ℝ ∞ f x :=
    fun f hf x hx => (hf x hx).contDiffAt.restrict_scalars ℝ
  have hk1 := p1nc_lf_contDiff_Kc hρ (hsm _ fun x hx => (hIB x hx).1.2.2.2.2.2.2.2.2.2.1) hZ
  have hk2 := p1nc_lf_contDiff_Kc hρ (hsm _ fun x hx => (hIB x hx).1.2.2.2.2.2.2.2.2.2.2.1) hZ
  obtain ⟨Cζ, hCζ0, hCζ⟩ := p1nc_lf_RP_bound ((isCompact_closedBall (0 : ℂ) 1).prod hKv) hk1 hk2
  have hη := wide257_η_pos
  set h₀ := max (3 * M + 1) (1 + (Cζ + 1) / lift257_η) with hh₀
  refine ⟨M, hM, δ, hδ, h₀, le_max_of_le_left (by linarith), fun V hV hVK hZV h₁ hh => ?_⟩
  have hb : 3 * M + 1 ≤ h₁ := (le_max_left _ _).trans hh
  have hc : 1 + (Cζ + 1) / lift257_η ≤ h₁ := (le_max_right _ _).trans hh
  obtain ⟨ε, hε, H⟩ := hall V hV hZV h₁ hb
  refine ⟨ε, hε, H, p1nc_lf_nfGermDecay H hKv hVK hCζ0 hCζ (by linarith) ?_⟩
  have : (Cζ + 1) / lift257_η ≤ h₁ - 1 := by linarith
  rw [div_le_iff₀ hη] at this
  linarith

/-- **Theorem 2.57 for the inverse neck data** (`h₁ ≥ h₀`): on an open neighbourhood of
`{0} × V` the transition map `Φ` of the data is sc-smooth. -/
theorem p1nex_theorem_2_57 (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β') (hδ : 0 < δ 0)
    {h : ℂ × ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hIB : p1nexIB z₀ h ρ)
    {Z : W → ℂ} (hZ : ContDiff ℝ ∞ Z) {Kv : Set W} (hKv : IsCompact Kv) :
    ∃ M, 0 ≤ M ∧ ∃ δ' > 0, ∃ h₀, 1 ≤ h₀ ∧ ∀ V : Set W, IsOpen V → V ⊆ Kv →
      (∀ v ∈ V, ‖Z v - z₀‖ < δ') → ∀ h₁, h₀ ≤ h₁ → ∃ ε > 0,
      ∃ H : p1ncLfHyp ε V h₁ (p1nexB h Z) (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
          (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSp h) Z)
          (p1ncLfKc z₀ ρ (p1nexSm h) Z) M,
        ∃ O : Set (ℂ × W), IsOpen O ∧ O ⊆ (p1ncLfData H).dom ∧
          (∀ v ∈ V, ((0 : ℂ), v) ∈ O) ∧
          IsScSmooth (famDom (scPair δ h0 hmono) O) (h257_Φ δ h0 hmono hβ hβ' (p1ncLfData H)) := by
  obtain ⟨M, hM, δ', hδ', h₀, hh₀, hall⟩ := p1nex_data_nf hρ hIB hZ hKv
  refine ⟨M, hM, δ', hδ', h₀, hh₀, fun V hV hVK hZV h₁ hh => ?_⟩
  obtain ⟨ε, hε, H, hG⟩ := hall V hV hVK hZV h₁ hh
  exact ⟨ε, hε, H, memoir_theorem_2_57_h_germ_decay δ h0 hmono hβ hβ' hδ (hh₀.trans hh) hG⟩

/-- **The hypotheses are satisfiable**: at `z₀ = i`, `Z = i` constant, `K = V` the closed and
open unit discs of `ℂ`. -/
theorem p1nex_data_nf_witness :
    ∃ h : ℂ × ℂ → ℂ, ∃ ρ > 0, p1nexIB Complex.I h ρ ∧ ∃ M, 0 ≤ M ∧ ∃ h₀, 1 ≤ h₀ ∧
      ∀ h₁, h₀ ≤ h₁ → ∃ ε > 0,
      ∃ H : p1ncLfHyp ε (ball (0 : ℂ) 1) h₁ (p1nexB h (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexK1 h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexK2 h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexSp h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexSm h) (fun _ : ℂ => Complex.I)) M,
        germ257_NFGermDecay (p1ncLfData H) := by
  obtain ⟨h0, hD, hl, hs⟩ := p1nc_lf_G_witness
  obtain ⟨h, ρ, hρ, hIB⟩ := p1nex_inv_ball h0 hD hl hs
  obtain ⟨M, hM, δ, hδ, h₀, hh₀, hall⟩ :=
    p1nex_data_nf (W := ℂ) hρ hIB (Z := fun _ => Complex.I) contDiff_const
      (isCompact_closedBall (0 : ℂ) 1)
  exact ⟨h, ρ, hρ, hIB, M, hM, h₀, hh₀, fun h₁ hh => hall _ isOpen_ball ball_subset_closedBall
    (fun v _ => by simpa using hδ) h₁ hh⟩

end Thm

end GWMemoir
