import GWMemoir.P1GlGl58
import GWMemoir.P1GlGl47
import GWMemoir.P1Inp14

/-!
# All charts at glued points on one covering family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1GlGl58`.

* `p1g59_exists_radC`: the radius conditions `P1g52Rad` at `e₀` and `e₁` for the corner chart
  `p1gCC p1mob8CC p1mob8CT` hold below some positive radius;
* **`p1g59_exists_radii`**: there are positive radii `ρN`, `ρT`, `ρC` such that every family `D`
  on the tree charts `p1mob8CT`, `p1mob8CN`, `p1mob8CC` (with the constraints of the corner chart
  at `σ = (A e₀, A e₁)`) whose radii are at most `ρN`, `ρT`, `ρC` has
  `∀ i, P1g10CChartsOne D i`;
* **`p1g59_exists_cover`**: a covering family of `p1mob8_exists_cover` with
  `∀ i, P1g10CChartsOne D i`;
* **`p1g59_exists_cover2`**: the same on the family of `p1inu_exists_cover2` (charts at `D₁₂₃` at
  the centres of a regular family `R`, with `P1InuFar D NF` and `P1InuTCov D (⋃ k, R.Λ k)`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- **The corner radius conditions at `e₀` and `e₁`** for the corner chart of the families on the
tree charts `p1mob8CT`, `p1mob8CC`. -/
theorem p1g59_exists_radC :
    ∃ r > 0, P1g52Rad (p1gCC p1mob8CC p1mob8CT) (pt 0) r ∧
      P1g52Rad (p1gCC p1mob8CC p1mob8CT) (pt 1) r := by
  obtain ⟨-, hL, -, -, -, ⟨e, hσe⟩, -⟩ := p1corner_exists_chart.choose_spec
  exact p1g52_exists_rad01 (p1gCC p1mob8CC p1mob8CT) hL (e := e) hσe

/-- **Radii below which every family on the tree charts of `GWMemoir.P1Mob8` has all charts at
glued points.** -/
theorem p1g59_exists_radii :
    ∃ ρN > (0 : ℝ), ∃ ρT > (0 : ℝ), ∃ ρC > (0 : ℝ), ∀ {nN nT nC : ℕ} (D : P1GData2 nN nT nC),
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) → D.CT = p1mob8CT →
      D.CC₀ = p1mob8CC → ∀ NF : P1GBNFit D, NF.C = p1mob8CN →
      (∀ s j, D.rN s j ≤ ρN) → (∀ j, D.rT j ≤ ρT) → (∀ s j, D.rC s j ≤ ρC) →
      ∀ i, P1g10CChartsOne D i := by
  obtain ⟨hT1, -⟩ := p1nb_D123.choose_spec
  obtain ⟨-, h1N, -⟩ := p1gb10_chart.choose_spec
  have hT1' : ∀ j, (ntA2 p1mob8CT).s0 j = 1 := hT1
  have h1N' : ∀ j, (ntA2 p1mob8CN).s0 j = 1 := h1N
  have hDN := p1n_dense (p1nb_isStdNeck p1mob8CN) p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono
    (p1nb_glueCharts p1mob8CN) p1mob8CT.hδ p1mob8CT.hδ0
  obtain ⟨r₃, hr₃, hY₃⟩ := p1g18_exists_rad (p1nb_isStdNeck p1mob8CN) p1mob8CT.δ p1mob8CT.h0
    p1mob8CT.hmono hDN h1N'
  obtain ⟨r₄, hr₄, hR₄⟩ := p1g39_exists_rad0 (p1nb_isStdNeck p1mob8CT) p1mob8CT.δ p1mob8CT.h0
    p1mob8CT.hmono (p1nb_dense p1mob8CT) hT1'
  obtain ⟨r₅, hr₅, hR₅⟩ := p1g39_exists_rad1 (p1nb_isStdNeck p1mob8CT) p1mob8CT.δ p1mob8CT.h0
    p1mob8CT.hmono (p1nb_dense p1mob8CT) hT1'
  obtain ⟨r₆, hr₆, hC₀, hC₁⟩ := p1g59_exists_radC
  refine ⟨r₃, hr₃, min r₄ r₅, lt_min hr₄ hr₅, r₆, hr₆, fun D hσ hCT hCC NF hNC hrN hrT hrC => ?_⟩
  refine p1g47_cChartsOne_of_C D (p1g10_cChartsOne_sm D) (fun s j => ?_) (fun j => ?_)
    (fun s j => ?_)
  · exact p1g34_cChartsOne_N D s j
      (p1g47_rad18 hY₃ D.CT D.A D.hA D.hDN hCT (NF.hA.trans (by rw [hNC])) _ (hrN s j))
  · have h0 : P1g39Rad (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)
        (pt 0) (D.rT j) := by
      rw [hCT]; exact hR₄.mono ((hrT j).trans (min_le_left _ _))
    have h1 : P1g39Rad (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)
        (pt 1) (D.rT j) := by
      rw [hCT]; exact hR₅.mono ((hrT j).trans (min_le_right _ _))
    exact p1g46_cChartsOne_T D j h0 h1
  · have h0 : P1g52Rad D.CC (pt 0) (D.rC s j) := by
      change P1g52Rad (p1gCC D.CC₀ D.CT) (pt 0) (D.rC s j)
      rw [hCC, hCT]; exact hC₀.mono (hrC s j)
    have h1 : P1g52Rad D.CC (pt 1) (D.rC s j) := by
      change P1g52Rad (p1gCC D.CC₀ D.CT) (pt 1) (D.rC s j)
      rw [hCC, hCT]; exact hC₁.mono (hrC s j)
    exact p1g58_cChartsOne_C D hσ s j h0 h1

/-- **A covering family with all charts at glued points**: the family of `p1mob8_exists_cover`
for the radii of `p1g59_exists_radii`, with `∀ i, P1g10CChartsOne D i`. -/
theorem p1g59_exists_cover (nT : ℕ) :
    ∃ (nN nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      D.CT = p1mob8CT ∧ D.CC₀ = p1mob8CC ∧
      ∀ i, P1g10CChartsOne D i := by
  obtain ⟨ρN, hρN, ρT, hρT, ρC, hρC, H⟩ := p1g59_exists_radii
  obtain ⟨nN, nC, D, hcov, hmid, hends, hσ, hCT, hCC, NF, -, -, hNC, hrN, hrT, hrC⟩ :=
    p1mob8_exists_cover nT (fun _ _ => ρN) (fun _ _ => hρN) (fun _ => ρT) (fun _ => hρT)
      (fun _ _ => ρC) (fun _ _ => hρC)
  exact ⟨nN, nC, D, hcov, hmid, hends, hσ, hCT, hCC, H D hσ hCT hCC NF hNC hrN hrT hrC⟩

/-- **A covering family with charts at `D₁₂₃` at the centres of a regular family and all charts
at glued points**: the family of `p1inu_exists_cover2` for the radii of `p1g59_exists_radii`,
with `∀ i, P1g10CChartsOne D i`. -/
theorem p1g59_exists_cover2 {nK : ℕ} (R : P1InuKReg nK) :
    ∃ (nN nT nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      D.CT = p1mob8CT ∧ D.CC₀ = p1mob8CC ∧
      ∃ (NF : P1GBNFit D) (_ : P1GBTFit D) (_ : P1GBCFit D), NF.C = p1mob8CN ∧
        P1InuFar D NF ∧ P1InuTCov D (⋃ k, R.Λ k) ∧ ∀ i, P1g10CChartsOne D i := by
  obtain ⟨ρN, hρN, ρT, hρT, ρC, hρC, H⟩ := p1g59_exists_radii
  obtain ⟨nN, nT, nC, D, hcov, hmid, hends, hσ, hCT, hCC, NF, TF, CF, hNC, hrN, hrT, hrC, hfar,
    htc⟩ := p1inu_exists_cover2 R (fun _ _ => ρN) (fun _ _ => hρN) (fun _ => ρT) (fun _ => hρT)
      (fun _ _ => ρC) (fun _ _ => hρC)
  exact ⟨nN, nT, nC, D, hcov, hmid, hends, hσ, hCT, hCC, NF, TF, CF, hNC, hfar, htc,
    H D hσ hCT hCC NF hNC hrN hrT hrC⟩

end GWMemoir
