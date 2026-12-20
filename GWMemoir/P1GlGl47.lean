import GWMemoir.P1GlGl46
import GWMemoir.P1Mob8

/-!
# A covering family with the charts at glued points for `Ψ_sm`, `N_{s,j}` and `T_j`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1GlGl46`.

The covering family of `p1mob8_exists_cover` takes positive bounds on the radii of the chosen
charts.  With the radius `r₃` of `p1g18_exists_rad` for the one-node charts and the minimum of
the radii of `p1g39_exists_rad0`, `p1g39_exists_rad1` for the charts at `D₁₂₃` (all for the
chosen tree charts `p1mob8CN`, `p1mob8CT`), the radius conditions `P1g18Rad` and `P1g39Rad` hold
on every chart of the family.

* **`p1g47_exists_cover`**: a covering family `D` (with the further data of
  `p1mob8_exists_cover`) with `P1g10CChartsOne D i` for `i = Ψ_sm`, every `N_{s,j}` and every
  `T_j`;
* **`p1g47_cChartsOne_of_C`**: on that family, `∀ i, P1g10CChartsOne D i` once it holds for the
  corner charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The one-node radius condition on a family whose tree charts are those of `GWMemoir.P1Mob8`. -/
theorem p1g47_rad18 {r₃ : ℝ}
    (hY : P1g18Rad (p1nb_isStdNeck p1mob8CN) p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono
      (p1n_dense (p1nb_isStdNeck p1mob8CN) p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono
        (p1nb_glueCharts p1mob8CN) p1mob8CT.hδ p1mob8CT.hδ0) r₃) :
    ∀ (C : NTChart sphTree2 ntCentre2) (A : SectionAtlas (E := E2) twoSpheres
      (fun _ => (pt 2 : S2))) (hA : IsStdNeck A) (hD : P1NDense hA C.δ C.h0 C.hmono),
      C = p1mob8CT → A = ntA2 p1mob8CN → ∀ r, r ≤ r₃ → P1g18Rad hA C.δ C.h0 C.hmono hD r := by
  rintro C A hA hD rfl rfl r hr
  exact hY.mono hr

/-- **A covering family with the charts at glued points for `Ψ_sm`, `N_{s,j}`, `T_j`.** -/
theorem p1g47_exists_cover (nT : ℕ) :
    ∃ (nN nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      D.CT = p1mob8CT ∧ D.CC₀ = p1mob8CC ∧
      P1g10CChartsOne D .sm ∧ (∀ s j, P1g10CChartsOne D (.N s j)) ∧
      ∀ j, P1g10CChartsOne D (.T j) := by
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
  obtain ⟨nN, nC, D, hcov, hmid, hends, hσ, hCT, hCC, NF, -, -, hNC, hrN, hrT, -⟩ :=
    p1mob8_exists_cover nT (fun _ _ => r₃) (fun _ _ => hr₃) (fun _ => min r₄ r₅)
      (fun _ => lt_min hr₄ hr₅) (fun _ _ => 1) (fun _ _ => one_pos)
  refine ⟨nN, nC, D, hcov, hmid, hends, hσ, hCT, hCC, p1g10_cChartsOne_sm D, fun s j => ?_,
    fun j => ?_⟩
  · refine p1g34_cChartsOne_N D s j ?_
    exact p1g47_rad18 hY₃ D.CT D.A D.hA D.hDN hCT (NF.hA.trans (by rw [hNC])) _ (hrN s j)
  · have h0 : P1g39Rad (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)
        (pt 0) (D.rT j) := by
      rw [hCT]; exact hR₄.mono ((hrT j).trans (min_le_left _ _))
    have h1 : P1g39Rad (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)
        (pt 1) (D.rT j) := by
      rw [hCT]; exact hR₅.mono ((hrT j).trans (min_le_right _ _))
    exact p1g46_cChartsOne_T D j h0 h1

/-- **All charts at glued points from the corner charts**: on a family with the charts at glued
points for `Ψ_sm`, `N_{s,j}`, `T_j` (as in `p1g47_exists_cover`), `∀ i, P1g10CChartsOne D i`
follows from the corner charts. -/
theorem p1g47_cChartsOne_of_C {nN nT nC : ℕ} (D : P1GData2 nN nT nC)
    (hsm : P1g10CChartsOne D .sm) (hN : ∀ s j, P1g10CChartsOne D (.N s j))
    (hT : ∀ j, P1g10CChartsOne D (.T j)) (hC : ∀ s j, P1g10CChartsOne D (.C s j)) :
    ∀ i, P1g10CChartsOne D i
  | .sm => hsm
  | .N s j => hN s j
  | .T j => hT j
  | .C s j => hC s j

end GWMemoir
