import GWMemoir.P1BunW10
import GWMemoir.P1BunW11B

/-!
# The zeros of the Cauchy–Riemann section on all nodal charts of a covering family, with no
named inputs

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116),
Propositions 4.7, 4.23 (pp. 102–118), Definitions 3.9, 3.11, Theorem 3.13 (p. 70) and
Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

On the corner charts `C_{s,j}` over `(a₁, a₂) ≠ 0` the object is of type `10`, `01` or `11`
(`GWMemoir.p1CObj`); the two clauses of `GWMemoir.P1BW12Glued` hold on each type for radii
`rC s j ≤ p1bw12Rad D` (`GWMemoir.p1bw11_glued10`, `GWMemoir.p1bw11_glued01`,
`GWMemoir.p1bw10_glued11`).

* **`p1bw13_glued`**: `P1BW12Glued CF In h322` for `rC s j ≤ p1bw12Rad D`;
* **`p1bw13_zeros`**: `P1GBCZeros CF In h322` for such radii;
* **`p1bw13Nodal`**: `P1GBNodal D In h322` on a family with the radius bounds of
  `GWMemoir.p1bw12_exists_cover`;
* **`p1bw13_exists_nodal`**: for every `nT` a covering family `D` (with the conclusions of
  `GWMemoir.p1gb11_exists_cover`) and fits `NF`, `TF`, `CF` such that for every `In`, `h322` the
  zeros hold on `N_{s,j}`, `T_j`, `C_{s,j}` and `P1GBNodal D In h322` is inhabited.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

section C

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (CF : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **The zeros over `(a₁, a₂) ≠ 0` on the corner charts**: for radii `rC s j ≤ p1bw12Rad D`
the two clauses of `P1BW12Glued` hold at every point of `C_{s,j}` over `(a₁, a₂) ≠ 0` (types
`10`, `01`, `11`). -/
theorem p1bw13_glued (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D) : P1BW12Glued CF In h322 := by
  intro s j x h0
  by_cases h₁ : x.down.1.1.1 = 0
  · have h₂ : x.down.1.1.2 ≠ 0 := fun h₂ => h0 (Prod.ext h₁ h₂)
    exact p1bw11_glued01 CF In h322 hrC s j x h₁ h₂
  · by_cases h₂ : x.down.1.1.2 = 0
    · exact p1bw11_glued10 CF In h322 hrC s j x h₁ h₂
    · obtain ⟨H1, H2⟩ := p1bw10_glued11 CF In h322 hrC s j x h₁ h₂
      exact ⟨H1, fun hs h _ => H2 hs h⟩

/-- **The zeros on the corner charts**: `P1GBCZeros` for radii `rC s j ≤ p1bw12Rad D`. -/
theorem p1bw13_zeros (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D) : P1GBCZeros CF In h322 :=
  p1bw12_zeros In h322 (fun s j => (hrC s j).trans (p1bw12Rad_le_C D))
    (p1bw13_glued CF In h322 hrC)

include CF in
/-- **The holomorphic objects over `(a₁, a₂) ≠ 0` are smooth points**: for radii
`rC s j ≤ p1bw12Rad D`, the section `η` of a holomorphic object of `C_{s,j}` over
`(a₁, a₂) ≠ 0` is a smooth point of `E_c`. -/
theorem p1bw13_holSmooth (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D) (s : Fin 3) (j : Fin nC)
    (x : (p1gbΨ D In h322 (.C s j)).O) (ha0 : x.down.1.1 ≠ 0)
    (h : ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0) :
    x.down.1.2 ∈ (ntEuSc D.CC).smooth :=
  p1bwC_eta_smooth_of_zero CF In h322 s j x ((p1bw13_glued CF In h322 hrC s j x ha0).1 h)

end C

section Nodal

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

/-- **`P1GBNodal` on all nodal charts** for radii below the radii of the zeros, with no named
inputs. -/
def p1bw13Nodal : P1GBNodal D In h322 :=
  p1bw12Nodal (CF := CF) In h322 hrN hrT (fun s j => (hrC s j).trans (p1bw12Rad_le_C D))
    (p1bw13_glued CF In h322 hrC)

/-- **`P1GBChartCR` on all charts** for the data of `p1bw13Nodal`. -/
theorem p1bw13_chartCR :
    P1GBChartCR D In h322 (p1gbAllB (p1bw13Nodal CF In h322 hrN hrT hrC))
      (p1gbAllG (p1bw13Nodal CF In h322 hrN hrT hrC)) :=
  p1bw12_chartCR (CF := CF) In h322 hrN hrT (fun s j => (hrC s j).trans (p1bw12Rad_le_C D))
    (p1bw13_glued CF In h322 hrC)

end Nodal

/-- **`P1GBNodal` on a covering family, with no named inputs**: for every `nT` a family `D`
with the conclusions of `GWMemoir.p1gb11_exists_cover` and fits `NF`, `TF`, `CF` such that for
every `In`, `h322` the zeros hold on `N_{s,j}`, `T_j` and `C_{s,j}`, and `P1GBNodal D In h322`
is inhabited. -/
theorem p1bw13_exists_nodal (nT : ℕ) :
    ∃ (nN nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      ∃ (NF : P1GBNFit D) (TF : P1GBTFit D) (CF : P1GBCFit D),
        ∀ (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)),
          P1GBNZeros NF In h322 ∧ P1GBTZeros TF In h322 ∧ P1GBCZeros CF In h322 ∧
            Nonempty (P1GBNodal D In h322) := by
  obtain ⟨nN, nC, D, h1, h2, h3, h4, NF, TF, CF, hrC, H⟩ := p1bw12_exists_nodal nT
  refine ⟨nN, nC, D, h1, h2, h3, h4, NF, TF, CF, fun In h322 => ?_⟩
  obtain ⟨hN, hT, hC⟩ := H In h322
  exact ⟨hN, hT, hC (p1bw13_glued CF In h322 hrC)⟩

end GWMemoir
