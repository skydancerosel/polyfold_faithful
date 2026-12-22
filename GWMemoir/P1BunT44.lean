import GWMemoir.P1BunT43

/-!
# The ambient fibre maps of all nodal charts from those of the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8 (pp. 14–15) and
§4 (pp. 101–121), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* `P1BvCor`: ambient fibre maps of the corner charts `C_{s,j}` over their overlaps with the smooth
  chart, which carry the section to the section and are the pull-back of forms;
* **`p1bv_exists_data`**: with the ambient fibre maps of `N_{s,j}` and `T_j` of `GWMemoir.P1BunT35`,
  `GWMemoir.P1BunT42` they give `P1Bt5Data` together with `P1Bz7ChGeo` for the realisation
  `p1bz13Real`: all fibre charts over the overlaps with the smooth chart are the pull-back of forms;
* `p1bv_exists_data_nil`: `P1BvCor` holds on the families without corner charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

section All

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D) (K : P1Bz13Cor CF In h322)

set_option hygiene false in
local notation "FS" => s2FibSc jStd D.hAs D.δs D.h0s D.hmonos
set_option hygiene false in
local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC)

/-- **Ambient fibre maps of the corner charts**, carrying the section to the section, which are
the pull-back of forms in both directions for the realisation given by `K`. -/
structure P1BvCor where
  HC : ∀ s j, P1Bt5Amb (p1cuO D.CC isCutoff_stdCutoff (D.rC s j)) (ΦC) (FS) (p1g2V D (.C s j))
  secC : ∀ s j, ∀ x ∈ p1g2V D (.C s j),
    (HC s j).A x.down.1 (p1bcCG D.CC ntNodeDiscs_centre3 (fun _ => ntcE D.CC) x.down.1) =
      ((p1gbGsm D In h322 (p1bt3Tau (.C s j) x)).1).down
  out : ∀ s j (x : (p1gbΨ D In h322 (.C s j)).O) (z : (p1gbΨ D In h322 .sm).O)
    (f : (p1bz7Ob D (.C s j) x).Iso (p1bz7Ob D .sm z)) (v : (p1bcCB CF In h322 s j).rep.L x)
    (ζ : Form E2 (p1bz7Ob D (.C s j) x).dom),
    (p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC K (.C s j) x).Rep v ζ →
      ∀ w : (p1gbBsm D In h322).rep.L z, w.1.down = (HC s j).A x.down.1 v.1.down →
        (p1bz10Sm D In h322 z).Rep w (f.symm.φ.pullbackForm ζ)
  into : ∀ s j (x : (p1gbΨ D In h322 (.C s j)).O) (z : (p1gbΨ D In h322 .sm).O)
    (f : (p1bz7Ob D .sm z).Iso (p1bz7Ob D (.C s j) x)) (w : (p1gbBsm D In h322).rep.L z)
    (ζ : Form E2 (p1bz7Ob D .sm z).dom), (p1bz10Sm D In h322 z).Rep w ζ →
      ∀ v : (p1bcCB CF In h322 s j).rep.L x, v.1.down = (HC s j).B x.down.1 w.1.down →
        (p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC K (.C s j) x).Rep v
          (f.symm.φ.pullbackForm ζ)

set_option hygiene false in
local notation "CW" => p1bt5Charts (TF := TF) (CF := CF) (hzN := p1bz6_zeros In h322 hrN)
  (hzT := p1bwT_zeros In h322 hrT) (hzC := p1bw13_zeros CF In h322 hrC) H

/-- **The ambient fibre maps of all nodal charts**, with the section conditions (`P1Bt5Data`), and
**the fibre charts are the pull-back of forms** (`P1Bz7ChGeo`), from those of the corner
charts. -/
theorem p1bv_exists_data (HK : P1BvCor (NF := NF) (TF := TF) CF In h322 hrN hrT hrC K) :
    ∃ H : P1Bt5Data NF In h322,
      P1Bz7ChGeo (p1bz13Real CF In h322 hrN hrT hrC K) (p1bt3Φ (CW)) (p1bt3Φi (CW)) := by
  choose HN hN using fun s j => p1bv_exists_HN NF s j
  choose HT hT using fun j => p1bv_exists_HT (D := D) j
  refine ⟨{
    HN := HN
    secN := fun s j x hx => p1bv_HN_sec NF In h322 s j (hrN s j) hx (hN s j x hx).1
    HT := HT
    secT := fun j x hx => p1bv_HT_sec TF In h322 j (hrT j) hx (hT j x hx).1
    HC := HK.HC
    secC := HK.secC }, ⟨?_, ?_⟩⟩
  · rintro (_ | ⟨s, j⟩ | j | ⟨s, j⟩) x z h
    · obtain rfl := mb_eq_of_rel (p1gb_hG D In h322 .sm) h
      exact P1Bz7Real.geo_refl .sm x
    · intro f v ζ hv
      have hx : x ∈ p1g2V D (.N s j) := ⟨z, ⟨f⟩⟩
      exact p1bv_geo_N_out NF In h322 s j (hrN s j) (hN s j x hx).1 f v ζ hv _ rfl
    · intro f v ζ hv
      have hx : x ∈ p1g2V D (.T j) := ⟨z, ⟨f⟩⟩
      exact p1bv_geo_T_out TF In h322 (hrT j) (hT j x hx).1 f v ζ hv _ rfl
    · intro f v ζ hv
      exact HK.out s j x z f v ζ hv _ rfl
  · rintro (_ | ⟨s, j⟩ | j | ⟨s, j⟩) x z h
    · obtain rfl := mb_eq_of_rel (p1gb_hG D In h322 .sm) h
      exact P1Bz7Real.geo_refl .sm x
    · intro f w ζ hw
      have hx : x ∈ p1g2V D (.N s j) := ⟨z, ⟨f.symm⟩⟩
      exact p1bv_geo_N_into NF In h322 s j (hrN s j) (hN s j x hx).2 f w ζ hw _ rfl
    · intro f w ζ hw
      have hx : x ∈ p1g2V D (.T j) := ⟨z, ⟨f.symm⟩⟩
      exact p1bv_geo_T_into TF In h322 (hrT j) (hT j x hx).2 f w ζ hw _ rfl
    · intro f w ζ hw
      exact HK.into s j x z f w ζ hw _ rfl

end All

section Nil

variable {nN nT : ℕ} {D : P1GData2 nN nT 0} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

/-- **On the families without corner charts the ambient fibre maps exist** and are the pull-back
of forms, without further hypotheses. -/
theorem p1bv_exists_data_nil : ∃ (K : P1Bz13Cor CF In h322) (H : P1Bt5Data NF In h322),
    P1Bz7ChGeo (p1bz13Real CF In h322 hrN hrT hrC K)
      (p1bt3Φ (p1bt5Charts (TF := TF) (CF := CF) (hzN := p1bz6_zeros In h322 hrN)
        (hzT := p1bwT_zeros In h322 hrT) (hzC := p1bw13_zeros CF In h322 hrC) H))
      (p1bt3Φi (p1bt5Charts (TF := TF) (CF := CF) (hzN := p1bz6_zeros In h322 hrN)
        (hzT := p1bwT_zeros In h322 hrT) (hzC := p1bw13_zeros CF In h322 hrC) H)) :=
  ⟨fun _ j => j.elim0, p1bv_exists_data CF In h322 hrN hrT hrC _
    ⟨fun _ j => j.elim0, fun _ j => j.elim0, fun _ j => j.elim0, fun _ j => j.elim0⟩⟩

end Nil

end GWMemoir
