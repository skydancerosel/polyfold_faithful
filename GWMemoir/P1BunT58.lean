import GWMemoir.P1BunT57

/-!
# The bundle transitions on the covering families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8 and §4
(pp. 101–121).

* **`p1bv_fin_data`**: on every covering family `F : P1FinFam` the ambient fibre maps over the
  overlaps with the smooth chart exist (`P1Bt5Data`), carry the sections to the section, and their
  fibre charts are the pull-back of forms (`P1Bz7ChGeo`);
* **`p1bv_fin_ordTrans`**: the bundle transitions `T` with `P1ordTrans` and `P1TransCx`, complex
  linear for `p1ohJA`, from the local pull-backs of forms between nodal charts (`P1Bz8LocW`) alone.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

section Fin

variable (F : P1FinFam) (In : P1G2TransIn F.D) (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In))

/-- **The ambient fibre maps on `F : P1FinFam`**: `P1Bt5Data` with `P1Bz7ChGeo`. -/
theorem p1bv_fin_data : ∃ H : P1Bt5Data F.NF In h322,
    P1Bz7ChGeo (p1byReal F.CF In h322 F.hrN F.hrT F.hrC)
      (p1bt3Φ (p1bt5Charts (TF := F.TF) (CF := F.CF) (hzN := p1bz6_zeros In h322 F.hrN)
        (hzT := p1bwT_zeros In h322 F.hrT) (hzC := p1bw13_zeros F.CF In h322 F.hrC) H))
      (p1bt3Φi (p1bt5Charts (TF := F.TF) (CF := F.CF) (hzN := p1bz6_zeros In h322 F.hrN)
        (hzT := p1bwT_zeros In h322 F.hrT) (hzC := p1bw13_zeros F.CF In h322 F.hrC) H)) :=
  p1bv_exists_data_all F.CF In h322 F.hrC F.hrN F.hrT

/-- **The bundle transitions on `F : P1FinFam`** with their complex linearity, from `P1Bz8LocW`. -/
theorem p1bv_fin_ordTrans (HL : P1Bz8LocW F.CF In h322 F.hrN F.hrT F.hrC
    (p1byReal F.CF In h322 F.hrN F.hrT F.hrC)) :
    ∃ T, P1ordTrans F.D In h322 (p1gbAllB (p1bw13Nodal F.CF In h322 F.hrN F.hrT F.hrC))
        (p1gbAllG (p1bw13Nodal F.CF In h322 F.hrN F.hrT F.hrC)) T ∧
      P1Bu1CxFor (p1ohJA F.CF In h322 F.hrN F.hrT F.hrC) T ∧ P1TransCx F.D In h322 T := by
  obtain ⟨T, h1, h2⟩ := p1bv_ordTrans F.CF In h322 F.hrC F.hrN F.hrT HL
  exact ⟨T, h1, h2, _, h2⟩

end Fin

end GWMemoir
