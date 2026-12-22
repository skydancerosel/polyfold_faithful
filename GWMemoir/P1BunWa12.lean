import GWMemoir.P1BunWa11

/-!
# The bundle transitions at `a₁ = 0`, `a₂ ≠ 0`, on the covering families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8, Theorem 1.10
(pp. 14–16) and Lemma 3.17 (pp. 72–74), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* `p1bwt_CT_type`: a point of `C_{s,j'}` in the overlap with `T_j` has `a₂ ≠ 0`;
* **`p1bwt_small_TC`**, **`p1bwt_small_CT`**, **`p1bwt_small_CC01`**: on families with small sizes
  the fields `TC` and `CT` of `GWMemoir.P1bx27HalvesC`, and the part of the field `CC` at the
  points with `a₁ = 0`, `a₂ ≠ 0`;
* `P1bwtHalvesC`: the remaining fields, i.e. the pairs `N–C`, `C–N`, and `C–C` at `a₂ = 0`;
* **`p1bwt_small_halvesC`**, **`p1bwt_small_loc`**: on families with small sizes
  `GWMemoir.P1bx27HalvesC` and `GWMemoir.P1Bz8LocW` follow from `P1bwtHalvesC`;
* witnesses: `p1bwt_exists_fam`, `p1bwtHalvesC_empty`, and `GWMemoir.p1tc1_transition_CC_witness`
  for a point of `C_{s,j}` with `a₁ = 0`, `a₂ ≠ 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The type of the overlap points -/

/-- **A point of `C_{s,j'}` in the overlap with `T_j` has `a₂ ≠ 0`.** -/
theorem p1bwt_CT_type {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (j : Fin nT) (s : Fin 3)
    (j' : Fin nC) {x : (p1g2Psi D (.C s j')).O}
    (hx : x ∈ p1nstV (p1g2Psi D (.C s j')) (p1g2Psi D (.T j))) : x.down.1.1.2 ≠ 0 := by
  have := p1g2_hG D (.C s j')
  obtain ⟨y, ⟨g⟩⟩ := hx
  have h := (p1g2_TC_overlap j s j' (q := y) ⟨x, ⟨g.symm⟩⟩).1
  rwa [← p1nstTau_eq_of_iso g.symm] at h

/-! ## 2. The families -/

/-- **The conditions of `GWMemoir.p1bwt_half_TC`, `p1bwt_half_CT`, `p1bwt_half_CC` are small.** -/
theorem p1bwt_small_rad : P1faSmall fun F => (∀ o, F.D.CT.A.s0 o = 1) ∧
    (∃ R R' : p1Conf3 → ℝ, P1tc1RadD F.D R R' ∧ (∀ j, F.D.rT j ≤ R (F.D.cT j)) ∧
      ∀ s j, F.D.rC s j ≤ R' (F.D.κC s j)) ∧
    ∃ r r' : ℝ, P1bwtRadD F.D.CT F.D.CC₀ F.D.hC1 r r' ∧ (∀ j, F.D.rT j ≤ r) ∧
      ∀ s j, F.D.rC s j ≤ r' := by
  obtain ⟨r, hr, r', hr', H⟩ := p1bwt_exists_radD
  have h : P1faSmall fun F => (∀ o, F.D.CT.A.s0 o = 1) ∧
      ∃ r r' : ℝ, P1bwtRadD F.D.CT F.D.CC₀ F.D.hC1 r r' ∧ (∀ j, F.D.rT j ≤ r) ∧
        ∀ s j, F.D.rC s j ≤ r' :=
    ⟨{ p1faOne with
        T := fun _ _ => r, hT := fun _ _ _ _ => hr, C := fun _ _ => r', hC := fun _ _ => hr' },
      fun F hF => ⟨(H F.D hF.CT hF.CC₀).1, r, r', (H F.D hF.CT hF.CC₀).2, hF.rT, hF.rC⟩⟩
  exact (h.and p1tc1_small_rad).mono fun _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3, h2⟩

/-- **The pull-back of forms from `T_j` to `C_{s,j'}`** at the points over `a = 0`, on families
with small sizes (the field `TC` of `GWMemoir.P1bx27HalvesC`). -/
theorem p1bwt_small_TC : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
    (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)) (j : Fin F.nT) (s : Fin 3) (j' : Fin F.nC)
    (x : (p1gbΨ F.D In h322 (.T j)).O), p1bvTa In h322 j x = 0 → x ∈ p1bz8V F.D (.T j) (.C s j') →
    P1byHalf (p1bcTFam F.D.CT) (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam F.D.CC))
      (p1bz8Tau F.D (.T j) (.C s j')) (p1bz8V F.D (.T j) (.C s j')) (fun y y' t => P1Bz7Real.Geo
        (p1byReal F.CF In h322 F.hrN F.hrT F.hrC) (i := .T j) (j := .C s j') y y' t) x :=
  p1bwt_small_rad.mono fun F ⟨h1, ⟨_, _, HR, hT, hC⟩, _, _, Hb, hr, hr'⟩ In h322 j s j' x ha hx =>
    p1bwt_half_TC F.CF In h322 F.hrN F.hrT F.hrC h1 HR hT hC Hb hr hr' j s j' x ha hx

/-- **The pull-back of forms from `C_{s,j'}` to `T_j`** at the points with a gluing parameter
`= 0`, on families with small sizes (the field `CT` of `GWMemoir.P1bx27HalvesC`). -/
theorem p1bwt_small_CT : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
    (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)) (j : Fin F.nT) (s : Fin 3) (j' : Fin F.nC)
    (x : (p1gbΨ F.D In h322 (.C s j')).O), (x.down.1.1.1 = 0 ∨ x.down.1.1.2 = 0) →
    x ∈ p1bz8V F.D (.C s j') (.T j) →
    P1byHalf (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam F.D.CC)) (p1bcTFam F.D.CT)
      (p1bz8Tau F.D (.C s j') (.T j)) (p1bz8V F.D (.C s j') (.T j)) (fun y y' t => P1Bz7Real.Geo
        (p1byReal F.CF In h322 F.hrN F.hrT F.hrC) (i := .C s j') (j := .T j) y y' t) x :=
  p1bwt_small_rad.mono fun F ⟨h1, ⟨_, _, HR, hT, hC⟩, _, _, Hb, hr, hr'⟩ In h322 j s j' x ha hx =>
    have h₂ := p1bwt_CT_type F.D j s j' hx
    p1bwt_half_CT F.CF In h322 F.hrN F.hrT F.hrC h1 HR hT hC Hb hr hr' j s j' x
      (ha.resolve_right h₂) h₂ hx

/-- **The pull-back of forms between two corner charts** at the points with `a₁ = 0`, `a₂ ≠ 0`, on
families with small sizes (the field `CC` of `GWMemoir.P1bx27HalvesC` at these points). -/
theorem p1bwt_small_CC01 : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
    (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)) (s : Fin 3) (j : Fin F.nC) (s' : Fin 3)
    (j' : Fin F.nC) (x : (p1gbΨ F.D In h322 (.C s j)).O), x.down.1.1.1 = 0 → x.down.1.1.2 ≠ 0 →
    x ∈ p1bz8V F.D (.C s j) (.C s' j') →
    P1byHalf (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam F.D.CC)) (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam F.D.CC))
      (p1bz8Tau F.D (.C s j) (.C s' j')) (p1bz8V F.D (.C s j) (.C s' j'))
      (fun y y' t => P1Bz7Real.Geo (p1byReal F.CF In h322 F.hrN F.hrT F.hrC)
        (i := .C s j) (j := .C s' j') y y' t) x :=
  p1bwt_small_rad.mono fun F ⟨h1, ⟨_, _, HR, _, hC⟩, _, _, Hb, _, hr'⟩ In h322 s j s' j' x h₁ h₂ hx
    => p1bwt_half_CC F.CF In h322 F.hrN F.hrT F.hrC h1 HR hC Hb hr' s j s' j' x h₁ h₂ hx

/-! ## 3. The remaining pairs -/

section All

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

set_option hygiene false in
local notation "ΦN" => p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam NF.C)
set_option hygiene false in
local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC)
set_option hygiene false in
local notation "RR" => p1byReal (NF := NF) (TF := TF) CF In h322 hrN hrT hrC
set_option hygiene false in
local notation "ZB" => p1btZ D In h322

/-- **The fields of `GWMemoir.P1bx27HalvesC` for `N–C`, `C–N`, and for `C–C` at `a₂ = 0`.** -/
structure P1bwtHalvesC : Prop where
  NC : ∀ s j s' j', ∀ x, ZB (.N s j) x → x.down.1.1 = 0 →
    x ∈ p1bz8V D (.N s j) (.C s' j') →
    P1byHalf (ΦN) (ΦC) (p1bz8Tau D (.N s j) (.C s' j')) (p1bz8V D (.N s j) (.C s' j'))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .N s j) (j := .C s' j') y y' t) x
  CN : ∀ s j s' j', ∀ x, ZB (.C s' j') x → (x.down.1.1.1 = 0 ∨ x.down.1.1.2 = 0) →
    x ∈ p1bz8V D (.C s' j') (.N s j) →
    P1byHalf (ΦC) (ΦN) (p1bz8Tau D (.C s' j') (.N s j)) (p1bz8V D (.C s' j') (.N s j))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .C s' j') (j := .N s j) y y' t) x
  CC : ∀ s j s' j', P1g2CLt s j s' j' ∨ P1g2CLt s' j' s j → ∀ x, ZB (.C s j) x →
    x.down.1.1.2 = 0 → x ∈ p1bz8V D (.C s j) (.C s' j') →
    P1byHalf (ΦC) (ΦC) (p1bz8Tau D (.C s j) (.C s' j')) (p1bz8V D (.C s j) (.C s' j'))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .C s j) (j := .C s' j') y y' t) x

end All

/-- **Witness for `P1bwtHalvesC`** on the data without corner charts. -/
theorem p1bwtHalvesC_empty {nN nT : ℕ} {D : P1GData2 nN nT 0} {NF : P1GBNFit D} {TF : P1GBTFit D}
    (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
    (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
    (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D) :
    P1bwtHalvesC (NF := NF) (TF := TF) CF In h322 hrN hrT hrC where
  NC _ _ _ j' := j'.elim0
  CN _ _ _ j' := j'.elim0
  CC _ j := j.elim0

/-- **`GWMemoir.P1bx27HalvesC` from the remaining pairs**, on families with small sizes. -/
theorem p1bwt_small_halvesC : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
    (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)),
    P1bwtHalvesC (NF := F.NF) (TF := F.TF) F.CF In h322 F.hrN F.hrT F.hrC →
      P1bx27HalvesC (NF := F.NF) (TF := F.TF) F.CF In h322 F.hrN F.hrT F.hrC :=
  ((p1bwt_small_TC.and p1bwt_small_CT).and p1bwt_small_CC01).mono fun F ⟨⟨h1, h2⟩, h3⟩ In h322 K =>
    { NC := K.NC
      CN := K.CN
      TC := fun j s j' x _ ha hx => h1 In h322 j s j' x ha hx
      CT := fun j s j' x _ ha hx => h2 In h322 j s j' x ha hx
      CC := fun s j s' j' h x hz ha hx => by
        by_cases h₂ : x.down.1.1.2 = 0
        · exact K.CC s j s' j' h x hz h₂ hx
        · exact h3 In h322 s j s' j' x (ha.resolve_right h₂) h₂ hx }

/-- **`GWMemoir.P1Bz8LocW` from the remaining pairs**, on families with small sizes. -/
theorem p1bwt_small_loc : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
    (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)),
    P1bwtHalvesC (NF := F.NF) (TF := F.TF) F.CF In h322 F.hrN F.hrT F.hrC →
      P1Bz8LocW F.CF In h322 F.hrN F.hrT F.hrC (p1byReal F.CF In h322 F.hrN F.hrT F.hrC) :=
  (p1bx_small_loc.and p1bwt_small_halvesC).mono fun _ H In h322 K => H.1 In h322 (H.2 In h322 K)

/-- **Families with the conditions of the three statements exist below all sizes.** -/
theorem p1bwt_exists_fam (ρ : P1faSize) : ∃ F : P1FinFam, P1faFit ρ F ∧
    (∀ o, F.D.CT.A.s0 o = 1) ∧
    (∃ R R' : p1Conf3 → ℝ, P1tc1RadD F.D R R' ∧ (∀ j, F.D.rT j ≤ R (F.D.cT j)) ∧
      ∀ s j, F.D.rC s j ≤ R' (F.D.κC s j)) ∧
    ∃ r r' : ℝ, P1bwtRadD F.D.CT F.D.CC₀ F.D.hC1 r r' ∧ (∀ j, F.D.rT j ≤ r) ∧
      ∀ s j, F.D.rC s j ≤ r' :=
  p1bwt_small_rad.exists_fit ρ

end GWMemoir
