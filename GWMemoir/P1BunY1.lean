import GWMemoir.P1BunZ13
import GWMemoir.P1Ori22

/-!
# The two forms of the complex structure on the fibres agree

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8: the complex
anti-linear forms `ξ`, on which `ξ ∘ j = −J ∘ ξ`) and Theorem 1.11 = Theorem 4.6 (p. 101: the
orientation induced by complex structures), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the family `P1GData2`.

`p1bz9J` (`GWMemoir.P1BunZ9`) and `p1ohJA` (`GWMemoir.P1Ori22`) are complex structures on the fibres
`L_i(x)` of all charts, each built from `ξ ↦ −J ∘ ξ` on the blocks.

* `p1by1_JB`: the two operators on the blocks agree on the fibre: both represent `−J ∘ ξ`;
* **`p1by1_J`**: `p1bz9J = p1ohJA`, on every fibre of every chart, with the same sign;
* **`p1by1_ordTrans`**: the transitions of `GWMemoir.p1bz13_ordTrans` are complex linear for
  `p1ohJA`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

section Blocks

variable {m : ℕ} {X : NodalSurface m} {u : X.S → S2} {A : SectionAtlas (E := E2) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The two operators `ξ ↦ −J ∘ ξ` on the blocks agree on the fibre.** -/
theorem p1by1_JB {v : (fibreBlocks A δ h0 hmono) 0} (hv : v ∈ fibreSpace jStd A δ h0 hmono) :
    p1bz9JB A δ h0 hmono 0 v = p1ohJB A δ h0 hmono 0 v := by
  obtain ⟨ξ, -, hr⟩ := p1bz9_ex_form hv
  exact (p1bz9_isFormRep hr).unique (p1ohJB_isFormRep hr)

/-- On the space `F_c` of a tree chart. -/
theorem p1by1_JC {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (v : (ntFib C) 0) :
    p1bz9JC C 0 v = p1ohJC C v := Subtype.ext (p1by1_JB v.2)

end Blocks

section Family

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

/-- **`p1bz9J = p1ohJA`** on every fibre of every chart. -/
theorem p1by1_J : p1bz9J (TF := TF) (CF := CF) (p1bz6_zeros In h322 hrN)
    (p1bwT_zeros In h322 hrT) (p1bw13_zeros CF In h322 hrC) = p1ohJA CF In h322 hrN hrT hrC := by
  funext i x
  refine ContinuousLinearMap.ext fun v => ?_
  cases i with
  | sm => rfl
  | N s j => exact Subtype.ext (ULift.ext _ _ (p1by1_JC NF.C v.1.down))
  | T j => exact Subtype.ext (ULift.ext _ _ (p1by1_JC D.CT v.1.down))
  | C s j => exact Subtype.ext (ULift.ext _ _ (p1by1_JC D.CC v.1.down))

/-- **The explicit cocycle is complex linear for `p1ohJA`**, under the hypotheses of
`GWMemoir.p1bz13_ordTrans`. -/
theorem p1by1_ordTrans (K : P1Bz13Cor CF In h322) (H : P1Bt5Data NF In h322)
    (HG : P1Bz7ChGeo (p1bz13Real CF In h322 hrN hrT hrC K)
      (p1bt3Φ (p1bt5Charts (TF := TF) (CF := CF) (hzN := p1bz6_zeros In h322 hrN)
        (hzT := p1bwT_zeros In h322 hrT) (hzC := p1bw13_zeros CF In h322 hrC) H))
      (p1bt3Φi (p1bt5Charts (TF := TF) (CF := CF) (hzN := p1bz6_zeros In h322 hrN)
        (hzT := p1bwT_zeros In h322 hrT) (hzC := p1bw13_zeros CF In h322 hrC) H)))
    (HL : P1Bz8LocW CF In h322 hrN hrT hrC (p1bz13Real CF In h322 hrN hrT hrC K)) :
    P1ordTrans D In h322 (p1gbAllB (p1bw13Nodal CF In h322 hrN hrT hrC))
        (p1gbAllG (p1bw13Nodal CF In h322 hrN hrT hrC))
        (p1bz8Cocycle CF In h322 hrN hrT hrC H HL) ∧
      P1Bu1CxFor (p1ohJA CF In h322 hrN hrT hrC) (p1bz8Cocycle CF In h322 hrN hrT hrC H HL) := by
  have h := p1bz13_ordTrans CF In h322 hrN hrT hrC K H HG HL
  rw [p1by1_J CF In h322 hrN hrT hrC] at h
  exact h

end Family

end GWMemoir
