import GWMemoir.P1BunY7
import GWMemoir.P1Fin2

/-!
# The realisation of the fibres at all points of the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8: the fibre of
`W` over a stable map consists of the `(0,1)`-forms along it, and `∂̄_J` is the section), (4.18)
(p. 116) and Theorem 1.12 (p. 9), for the corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* `p1byAt10`, `p1byAt01`, `p1byAt11`: the realisations over `(a₁, 0)`, `(0, a₂)`, `(a₁, a₂)`;
* **`p1byCor`**: the realisation `P1Bz13Cor` at the points of the corner charts with a gluing
  parameter `≠ 0`, for `rC s j ≤ p1bw12Rad D`; `p1byCorF`: for every `F : P1FinFam`;
* **`p1by_ordTrans'`**: the explicit bundle transitions with their complex linearity for the
  complex structures `p1ohJA`, from the description of the charts over the overlaps (`P1Bz7ChGeo`)
  and the local ambient maps (`P1Bz8LocW`) for this realisation.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff stdCutoff glLength glTwist)

/-! ## 1. The gluings with their sections -/

section Gl

variable {C : NTChart chain3 ntCentre3} {hcap : NTNodeDiscs ntCentre3}
  {p : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0} (hL : C.L = p1NLoc)
  (hs0 : ∀ o, C.A.s0 o = 1) (hb : NTCapBall C (ntPtdRad C hcap))
  (hp : p ∈ ppDom (Fin chain3.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap})
  (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
  (H : NTZeroHypO C hcap p.2) (hh : ∀ j, ‖p.1 j‖ < 1 / 2)
  (Hc : P1bw7Cmp 1 (ntExp ntCentre3 C.L (ntKEta C p.2)))

/-- Type `10`. -/
def p1byA10 (h1 : p.1 p1ccrMG ≠ 0) (h2 : p.1 p1ccrGG = 0) : P1byGl C p.1 twoSpheres
    (p1cgGl10 (p1byU (ntKEta C p.2)) stdCutoff (p.1 p1ccrMG))
    (ntFillG C hcap (fun _ => ntcE C) p) where
  H := p1byH10 (p1by_unit hL H) ⟨h1, hh _⟩
  B := p1byB10 (p1by_unit hL H) ⟨h1, hh _⟩
  HB := p1by_HB10 _ _
  BH F := (p1by_BH10 _ _ F).trans (by rw [p1byTau, if_neg h1, if_pos h2, add_zero])
  HJ := p1by_H10_J _ _
  Hj := p1by_H10_j _ _
  Hn := p1by_H10_neg _ _
  sec := p1by_sec10 hL hs0 hb hp hpa hO H hh Hc ⟨h1, hh _⟩ h2

/-- Type `01`. -/
def p1byA01 (h1 : p.1 p1ccrMG = 0) (h2 : p.1 p1ccrGG ≠ 0) : P1byGl C p.1 twoSpheres
    (p1cgGl01 (p1byU (ntKEta C p.2)) stdCutoff (p.1 p1ccrGG))
    (ntFillG C hcap (fun _ => ntcE C) p) where
  H := p1byH01 (p1by_unit hL H) ⟨h2, hh _⟩
  B := p1byB01 (p1by_unit hL H) ⟨h2, hh _⟩
  HB := p1by_HB01 _ _
  BH F := (p1by_BH01 _ _ F).trans (by rw [p1byTau, if_pos h1, if_neg h2, zero_add])
  HJ := p1by_H01_J _ _
  Hj := p1by_H01_j _ _
  Hn := p1by_H01_neg _ _
  sec := p1by_sec01 hL hs0 hb hp hpa hO H hh Hc h1 ⟨h2, hh _⟩

/-- Type `11`. -/
def p1byA11 (h1 : p.1 p1ccrMG ≠ 0) (h2 : p.1 p1ccrGG ≠ 0) : P1byGl C p.1 sphere3
    (p1cgGl11 (p1byU (ntKEta C p.2)) stdCutoff (p.1 p1ccrMG) (p.1 p1ccrGG))
    (ntFillG C hcap (fun _ => ntcE C) p) where
  H := p1byH11 (p1by_unit hL H) ⟨h1, hh _⟩ ⟨h2, hh _⟩
  B := p1byB11 (p1by_unit hL H) ⟨h1, hh _⟩ ⟨h2, hh _⟩
  HB := p1by_HB11 _ _ _
  BH F := (p1by_BH11 _ _ _ F).trans (by rw [p1byTau, if_neg h1, if_neg h2, sub_sub])
  HJ := p1by_H11_J _ _ _
  Hj := p1by_H11_j _ _ _
  Hn := p1by_H11_neg _ _ _
  sec := p1by_sec11 hL hs0 hb hp hpa hO H hh Hc ⟨h1, hh _⟩ ⟨h2, hh _⟩

end Gl

/-! ## 2. The corner charts -/

section C

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (CF : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)
  (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O)

/-- The gluing parameters are `< 1/2`. -/
lemma p1by_half (i : Fin chain3.k) : ‖(p1bcCL D.CC 0 x.down.1).1 i‖ < 1 / 2 := by
  rcases p1bw9_fin2 i with rfl | rfl
  · exact p1co_half₁ (p1cuPt x.down)
  · exact p1co_half₂ (p1cuPt x.down)

/-- The vectors of the fibre of `C_{s,j}` are the forms with `ρ_a w = w`. -/
lemma p1byC_fix (v : (p1bcCB CF In h322 s j).rep.L x) :
    p1b3Rho D.CC (p1bcCL D.CC 0 x.down.1).1 0 v.1.down = v.1.down := by
  have h := (p1f_mem_LU (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC))).1 v.2
  exact h

/-- The section of the bundle at `x` is `f′(a, η)`. -/
lemma p1byC_g : (p1bcCg CF In h322 s j x).1.down =
    ntFillG D.CC ntNodeDiscs_centre3 (fun _ => ntcE D.CC) (p1bcCL D.CC 0 x.down.1) := rfl

/-- The reading of the fibre of `C_{s,j}` in the forms of the chart. -/
def p1byRd3 (v : (p1bcCB CF In h322 s j).rep.L x) : (ntFib D.CC) 0 := v.1.down

lemma p1byRd3_inj : Injective (p1byRd3 CF In h322 s j x) := fun _ _ h =>
  Subtype.ext (ULift.ext _ _ h)

lemma p1byRd3_J (v : (p1bcCB CF In h322 s j).rep.L x) :
    p1byRd3 CF In h322 s j x (p1bz13JC CF In h322 s j x v) =
      p1bz9JC D.CC 0 (p1byRd3 CF In h322 s j x v) := rfl

/-- The realisation of the fibre of `C_{s,j}` at `x` along `M_κ ∘ G` from a gluing along `G`. -/
def p1byAt {m : ℕ} {X : NodalSurface m} {G : X.S → S2}
    (Q : P1byGl D.CC (p1bcCL D.CC 0 x.down.1).1 X G
      (ntFillG D.CC ntNodeDiscs_centre3 (fun _ => ntcE D.CC) (p1bcCL D.CC 0 x.down.1))) :
    P1Bz10At ((p1bcCB CF In h322 s j).rep.L x) (p1bcCg CF In h322 s j x)
      (p1bz13JC CF In h322 s j x) X ((p1MobAut (D.κC s j)).φ ∘ G) :=
  have hg : ntFillG D.CC ntNodeDiscs_centre3 (fun _ => ntcE D.CC) (p1bcCL D.CC 0 x.down.1) =
      p1byRd3 CF In h322 s j x (p1bcCg CF In h322 s j x) := (p1byC_g CF In h322 s j x).symm
  let Q' : P1byGl D.CC (p1bcCL D.CC 0 x.down.1).1 X G
      (p1byRd3 CF In h322 s j x (p1bcCg CF In h322 s j x)) :=
    { H := Q.H, B := Q.B, HB := Q.HB, BH := Q.BH, HJ := Q.HJ, Hj := Q.Hj, Hn := Q.Hn
      sec := hg ▸ Q.sec }
  p1byGlu (C := D.CC) (L := (p1bcCB CF In h322 s j).rep.L x) (g₀ := p1bcCg CF In h322 s j x)
    (J := fun v => p1bz13JC CF In h322 s j x v) D.hC1
    (p1bw11_data CF In h322 s j x).2.1 (p1by_half In h322 s j x)
    (p1byRd3 CF In h322 s j x) (p1byRd3_inj CF In h322 s j x) (p1byC_fix CF In h322 s j x)
    (p1byRd3_J CF In h322 s j x) Q' (p1MobAut (D.κC s j))

include hrC in
/-- The conditions of the gluings at the points of `C_{s,j}`. -/
lemma p1by_regC : NTZeroHypO D.CC ntNodeDiscs_centre3 (p1bcCL D.CC 0 x.down.1).2 ∧
    P1bw7Cmp 1 (ntExp ntCentre3 D.CC.L (ntKEta D.CC (p1bcCL D.CC 0 x.down.1).2)) :=
  ⟨(p1bw11_reg In h322 hrC s j x).1, (p1bw11_reg In h322 hrC s j x).2.1⟩

/-- **The realisation over `(a₁, 0)`.** -/
def p1byAt10 (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 = 0) :
    P1Bz10At ((p1bcCB CF In h322 s j).rep.L x) (p1bcCg CF In h322 s j x) (p1bz13JC CF In h322 s j x)
      (p1bz13ObC In h322 s j x).dom (p1bz13ObC In h322 s j x).u :=
  have hd := p1bw11_data CF In h322 s j x
  have hr := p1by_regC In h322 hrC s j x
  let P := p1byAt CF In h322 s j x (p1byA10 D.hL D.hC1 p1bcC_capBall hd.1 hd.2.1 hd.2.2 hr.1
    (p1by_half In h322 s j x) hr.2 h1 h2)
  p1bz13Eq (p1CObj_of_10 _ _ _ h1 h2) (p1bz13Map (X := (p1CObj10 _ _ _ h1 _).dom)
    (congrArg (fun L => p1CMap10 L (D.κC s j) stdCutoff x.down.1.1.1
      (ntKEta D.CC x.down.1.2)) D.hL) ⟨P.Rep, P.ex, P.uniq, P.sec, P.cx⟩)

/-- **The realisation over `(0, a₂)`.** -/
def p1byAt01 (h1 : x.down.1.1.1 = 0) (h2 : x.down.1.1.2 ≠ 0) :
    P1Bz10At ((p1bcCB CF In h322 s j).rep.L x) (p1bcCg CF In h322 s j x) (p1bz13JC CF In h322 s j x)
      (p1bz13ObC In h322 s j x).dom (p1bz13ObC In h322 s j x).u :=
  have hd := p1bw11_data CF In h322 s j x
  have hr := p1by_regC In h322 hrC s j x
  let P := p1byAt CF In h322 s j x (p1byA01 D.hL D.hC1 p1bcC_capBall hd.1 hd.2.1 hd.2.2 hr.1
    (p1by_half In h322 s j x) hr.2 h1 h2)
  p1bz13Eq (p1CObj_of_01 _ _ _ h1 h2) (p1bz13Map (X := (p1CObj01 _ _ _ h2 _).dom)
    (congrArg (fun L => p1CMap01 L (D.κC s j) stdCutoff x.down.1.1.2
      (ntKEta D.CC x.down.1.2)) D.hL) ⟨P.Rep, P.ex, P.uniq, P.sec, P.cx⟩)

/-- **The realisation over `(a₁, a₂)`.** -/
def p1byAt11 (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 ≠ 0) :
    P1Bz10At ((p1bcCB CF In h322 s j).rep.L x) (p1bcCg CF In h322 s j x) (p1bz13JC CF In h322 s j x)
      (p1bz13ObC In h322 s j x).dom (p1bz13ObC In h322 s j x).u :=
  have hd := p1bw11_data CF In h322 s j x
  have hr := p1by_regC In h322 hrC s j x
  let P := p1byAt CF In h322 s j x (p1byA11 D.hL D.hC1 p1bcC_capBall hd.1 hd.2.1 hd.2.2 hr.1
    (p1by_half In h322 s j x) hr.2 h1 h2)
  p1bz13Eq (p1CObj_of_11 _ _ _ h1 h2) (p1bz13Map (X := (p1CObj11 _ _ _ h1 _ h2 _).dom)
    (congrArg (fun L => p1CMap11 L (D.κC s j) stdCutoff x.down.1.1.1 x.down.1.1.2
      (ntKEta D.CC x.down.1.2)) D.hL) ⟨P.Rep, P.ex, P.uniq, P.sec, P.cx⟩)

open scoped Classical in
/-- **The realisation at the points of the corner charts with a gluing parameter `≠ 0`.** -/
def p1byCor : P1Bz13Cor CF In h322 := fun s j x h0 =>
  let P : P1Bz10At ((p1bcCB CF In h322 s j).rep.L x) (p1bcCg CF In h322 s j x)
      (p1bz13JC CF In h322 s j x) (p1bz13ObC In h322 s j x).dom (p1bz13ObC In h322 s j x).u :=
    if h1 : x.down.1.1.1 = 0 then
      if h2 : x.down.1.1.2 = 0 then absurd (Prod.ext h1 h2) h0
      else p1byAt01 CF In h322 hrC s j x h1 h2
    else if h2 : x.down.1.1.2 = 0 then p1byAt10 CF In h322 hrC s j x h1 h2
      else p1byAt11 CF In h322 hrC s j x h1 h2
  ⟨P.Rep, P.ex, P.uniq, P.sec, P.cx⟩

end C

/-! ## 3. The transitions of the covering family -/

section All

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

set_option hygiene false in
local notation "NW" => p1bw13Nodal CF In h322 hrN hrT hrC
set_option hygiene false in
local notation "CW" => p1bt5Charts (TF := TF) (CF := CF) (hzN := p1bz6_zeros In h322 hrN)
  (hzT := p1bwT_zeros In h322 hrT) (hzC := p1bw13_zeros CF In h322 hrC) H

/-- **The realisation of all fibres of the covering family by forms.** -/
def p1byReal : P1Bz8Real CF In h322 hrN hrT hrC :=
  p1bz13Real CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)

variable (H : P1Bt5Data NF In h322)
  (HG : P1Bz7ChGeo (p1byReal CF In h322 hrN hrT hrC) (p1bt3Φ (CW)) (p1bt3Φi (CW)))
  (HL : P1Bz8LocW CF In h322 hrN hrT hrC (p1byReal CF In h322 hrN hrT hrC))

include HG in
/-- **The explicit bundle transitions with their complex linearity**, for the complex structures
`ξ ↦ ξ ∘ j` (`p1ohJA`). -/
theorem p1by_ordTrans' :
    P1ordTrans D In h322 (p1gbAllB (NW)) (p1gbAllG (NW)) (p1bz8Cocycle CF In h322 hrN hrT hrC H HL)
      ∧ P1Bu1CxFor (p1ohJA CF In h322 hrN hrT hrC) (p1bz8Cocycle CF In h322 hrN hrT hrC H HL) :=
  p1by1_ordTrans CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC) H HG HL

end All

/-- **`P1Bz13Cor` holds for every family `F : P1FinFam`.** -/
def p1byCorF (F : P1FinFam) (In : P1G2TransIn F.D)
    (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)) : P1Bz13Cor F.CF In h322 :=
  p1byCor F.CF In h322 F.hrC

end GWMemoir
