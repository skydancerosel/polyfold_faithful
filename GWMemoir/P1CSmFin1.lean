import GWMemoir.P1CSmInv19
import GWMemoir.P1Glob2Trans

/-!
# The transition between a corner chart and the smooth chart of `Z̄_{0,3}(ℙ¹, [ℙ¹])`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12,
Theorem 3.13 and Lemma 3.17 (pp. 69–74), for the pair of a corner chart `C` on the chain of three
spheres and the smooth chart `Ψ_sm` (`GWMemoir.P1CSmTo1`), `β = stdCutoff`, for a corner chart
with the stabilization constraints at `σ = (A e₀, A e₁)`.

* **`p1cst_localTrans'`**: the chart map `C → Ψ_sm` and the local transition properties of
  `(C, Ψ_sm)` and `(Ψ_sm, C)`, from the inverse half `p1cst_invLoc` and `p1cst_localTrans_of_inv`;
* **`p1cst_localTrans_min`**: the same for the radius `r' = min(p1SmRad, p1nsiRad)`, with only the
  open-cores condition on the atlas of `sphere3`;
* **`p1cst_sig_witness`**: a corner chart with `s₀ = 1`, `C.L = p1NLoc` and the constraints at
  `σ = (A e₀, A e₁)` exists (`p1corner_exists_chart`);
* **`p1g2_csmInv`**: the input `csmInv` of `P1G2TransIn` for the corner charts of a family
  `P1GData2` whose corner chart has its constraints at `σ = (A e₀, A e₁)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Fin

variable {C : NTChart chain3 ntCentre3} {h1 : ∀ j, C.A.s0 j = 1} {hL : C.L = p1NLoc}
  {hβ : IsCutoff stdCutoff} {κ : p1Conf3} {r : ℝ} {hR : P1coRad C κ r}
  {hD : P1csgRad C r} {τ : Equiv.Perm (Fin 3)}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hC : p1cuOb C hβ hR τ ⊆ ⋃ i, Ob i}

local notation "ΦC" => p1cstT C h1 hL hβ hR hD τ hC (haut := haut)

section Rad

variable {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ i, Ob i)

local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- **The chart map and the local transition properties of `(C, Ψ_sm)` and `(Ψ_sm, C)`**
(Theorem 3.13 for the pair), for `r' ≤ p1nsiRad` and an atlas of `sphere3` with open cores. -/
theorem p1cst_localTrans' (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
    (hrad : r' ≤ p1nsiRad hAs δs h0s hmonos) (hcov : P1OpenCores As) :
    (∃ g, T4gChartTo ΦC Φs (p1nstV ΦC Φs) (p1nstTau ΦC Φs) g) ∧
      T4gLocalTrans Ob haut ΦC Φs ∧ T4gLocalTrans Ob haut Φs ΦC :=
  p1cst_localTrans_of_inv hr' hrR' h₂ (p1cst_invLoc hr' hrR' h₂ hσ hrad hcov)

end Rad

section Min

variable (h₂ : p1SmOb hAs δs h0s hmonos (min_le_left (p1SmRad hAs δs h0s hmonos)
    (p1nsiRad hAs δs h0s hmonos)) (C.δ 0) ⊆ ⋃ i, Ob i)

/-- **The chart map and the local transition properties of `(C, Ψ_sm)` and `(Ψ_sm, C)` at
`r' = min(p1SmRad, p1nsiRad)`**, for an atlas of `sphere3` with open cores. -/
theorem p1cst_localTrans_min (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
    (hcov : P1OpenCores As) :
    (∃ g, T4gChartTo ΦC (p1ssLift (δ := δs) (p1nst_aOf_hyp_witness hAs δs h0s hmonos).1
        (min_le_left _ _) h₂ (haut := haut))
      (p1nstV ΦC (p1ssLift (δ := δs) (p1nst_aOf_hyp_witness hAs δs h0s hmonos).1
        (min_le_left _ _) h₂ (haut := haut)))
      (p1nstTau ΦC (p1ssLift (δ := δs) (p1nst_aOf_hyp_witness hAs δs h0s hmonos).1
        (min_le_left _ _) h₂ (haut := haut))) g) ∧
    T4gLocalTrans Ob haut ΦC (p1ssLift (δ := δs) (p1nst_aOf_hyp_witness hAs δs h0s hmonos).1
        (min_le_left _ _) h₂ (haut := haut)) ∧
    T4gLocalTrans Ob haut (p1ssLift (δ := δs) (p1nst_aOf_hyp_witness hAs δs h0s hmonos).1
        (min_le_left _ _) h₂ (haut := haut)) ΦC :=
  p1cst_localTrans' (p1nst_aOf_hyp_witness hAs δs h0s hmonos).1 (min_le_left _ _) h₂ hσ
    (min_le_right _ _) hcov

end Min

end Fin

/-- **The hypotheses on the corner chart are satisfiable**: a chart on the chain with `s₀ = 1`,
`C.L = p1NLoc` and the stabilization constraints at `σ = (A e₀, A e₁)`, with radii `P1coRad`,
`P1csgRad` at every centre. -/
theorem p1cst_sig_witness :
    ∃ (C : NTChart chain3 ntCentre3), (∀ j, C.A.s0 j = 1) ∧ C.L = p1NLoc ∧
      (∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) ∧
      ∀ (κ : p1Conf3) {β : ℝ → ℝ} (_ : IsCutoff β), ∃ r, ∃ (_ : P1coRad C κ r), P1csgRad C r := by
  obtain ⟨C, h1, hL, -, -, -, hσ, -, -, HC⟩ := p1corner_exists_chart
  exact ⟨C, h1, hL, hσ, fun κ β hβ => by
    obtain ⟨r, -, hR, hD, -⟩ := HC κ hβ
    exact ⟨r, hR, hD⟩⟩

/-- **The input `csmInv` of `P1G2TransIn`** for a family whose corner chart has its
stabilization constraints at `σ = (A e₀, A e₁)` (as the chart of `p1corner_exists_chart`,
`p1cst_sig_witness`). -/
theorem p1g2_csmInv {nN nT nC : ℕ} (D : P1GData2 nN nT nC)
    (hσ : ∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) (s : Fin 3) (j : Fin nC) :
    P1CSmInvLoc D.CC D.hC1 D.hL isCutoff_stdCutoff (D.hRC s j) (D.hDC s j)
      (p1cdTau s) (p1g2Sub D (.C s j)) D.rSm_pos D.rSm_le (p1g2Sub D .sm)
      (haut := p1g2_haut D) :=
  p1cst_invLoc (hC := p1g2Sub D (.C s j)) (haut := p1g2_haut D) D.rSm_pos D.rSm_le
    (p1g2Sub D .sm) hσ D.rSm_le_nsi D.hcov

end GWMemoir
