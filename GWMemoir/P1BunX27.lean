import GWMemoir.P1BunX26

/-!
# The bundle transitions between the nodal charts: the pairs with a corner chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8, Theorem 1.10
(pp. 14–16) and Lemma 3.17 (pp. 72–74), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* `P1bx27HalvesC`: the local pull-backs of forms at the points with a gluing parameter `= 0`, for
  the pairs of nodal charts with a corner chart;
* **`p1bx_small_halvesZ`**: on families with small sizes the pairs `N–N` and `T–T` hold, so
  `GWMemoir.P1bvgHalvesZ` follows from `P1bx27HalvesC`;
* **`p1bx_small_loc`**: `GWMemoir.P1Bz8LocW` from `P1bx27HalvesC` alone.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

section All

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

set_option hygiene false in
local notation "ΦN" => p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam NF.C)
set_option hygiene false in
local notation "ΦT" => p1bcTFam D.CT
set_option hygiene false in
local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC)
set_option hygiene false in
local notation "RR" => p1byReal (NF := NF) (TF := TF) CF In h322 hrN hrT hrC
set_option hygiene false in
local notation "ZB" => p1btZ D In h322

/-- **The fields of `P1bvgHalvesZ` for the pairs with a corner chart.** -/
structure P1bx27HalvesC : Prop where
  NC : ∀ s j s' j', ∀ x, ZB (.N s j) x → x.down.1.1 = 0 →
    x ∈ p1bz8V D (.N s j) (.C s' j') →
    P1byHalf (ΦN) (ΦC) (p1bz8Tau D (.N s j) (.C s' j')) (p1bz8V D (.N s j) (.C s' j'))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .N s j) (j := .C s' j') y y' t) x
  CN : ∀ s j s' j', ∀ x, ZB (.C s' j') x → (x.down.1.1.1 = 0 ∨ x.down.1.1.2 = 0) →
    x ∈ p1bz8V D (.C s' j') (.N s j) →
    P1byHalf (ΦC) (ΦN) (p1bz8Tau D (.C s' j') (.N s j)) (p1bz8V D (.C s' j') (.N s j))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .C s' j') (j := .N s j) y y' t) x
  TC : ∀ j s j', ∀ x, ZB (.T j) x → p1bvTa In h322 j x = 0 →
    x ∈ p1bz8V D (.T j) (.C s j') →
    P1byHalf (ΦT) (ΦC) (p1bz8Tau D (.T j) (.C s j')) (p1bz8V D (.T j) (.C s j'))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .T j) (j := .C s j') y y' t) x
  CT : ∀ j s j', ∀ x, ZB (.C s j') x → (x.down.1.1.1 = 0 ∨ x.down.1.1.2 = 0) →
    x ∈ p1bz8V D (.C s j') (.T j) →
    P1byHalf (ΦC) (ΦT) (p1bz8Tau D (.C s j') (.T j)) (p1bz8V D (.C s j') (.T j))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .C s j') (j := .T j) y y' t) x
  CC : ∀ s j s' j', P1g2CLt s j s' j' ∨ P1g2CLt s' j' s j → ∀ x, ZB (.C s j) x →
    (x.down.1.1.1 = 0 ∨ x.down.1.1.2 = 0) → x ∈ p1bz8V D (.C s j) (.C s' j') →
    P1byHalf (ΦC) (ΦC) (p1bz8Tau D (.C s j) (.C s' j')) (p1bz8V D (.C s j) (.C s' j'))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .C s j) (j := .C s' j') y y' t) x

end All

/-- **`P1bx27HalvesC` holds on families without corner charts.** -/
theorem p1bx27_nil {nN nT : ℕ} {D : P1GData2 nN nT 0} {NF : P1GBNFit D} {TF : P1GBTFit D}
    (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
    (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
    (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D) :
    P1bx27HalvesC (NF := NF) (TF := TF) CF In h322 hrN hrT hrC where
  NC _ _ _ j' := j'.elim0
  CN _ _ _ j' := j'.elim0
  TC _ _ j' := j'.elim0
  CT _ _ j' := j'.elim0
  CC _ j := j.elim0

/-! ## The families -/

/-- **`P1bvgHalvesZ` from the pairs with a corner chart**, on families with small sizes. -/
theorem p1bx_small_halvesZ : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
    (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)),
    P1bx27HalvesC (NF := F.NF) (TF := F.TF) F.CF In h322 F.hrN F.hrT F.hrC →
      P1bvgHalvesZ (NF := F.NF) (TF := F.TF) F.CF In h322 F.hrN F.hrT F.hrC :=
  (p1bx_small_NN.and p1bx_small_TT).mono fun _ H In h322 K =>
    { NN := fun s j j' _ x _ ha hx => H.1 In h322 s j j' x ha hx
      NC := K.NC
      CN := K.CN
      TT := fun j j' _ x _ ha hx => H.2 In h322 j j' x ha hx
      TC := K.TC
      CT := K.CT
      CC := K.CC }

/-- **`P1Bz8LocW` from the pairs with a corner chart** at the points with a gluing parameter `= 0`,
on families with small sizes. -/
theorem p1bx_small_loc : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
    (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)),
    P1bx27HalvesC (NF := F.NF) (TF := F.TF) F.CF In h322 F.hrN F.hrT F.hrC →
      P1Bz8LocW F.CF In h322 F.hrN F.hrT F.hrC (p1byReal F.CF In h322 F.hrN F.hrT F.hrC) :=
  (p1bvg_small_loc.and p1bx_small_halvesZ).mono fun _ H In h322 K => H.1 In h322 (H.2 In h322 K)

end GWMemoir
