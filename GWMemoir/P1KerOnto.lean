import GWMemoir.P1KerDisc
import GWMemoir.P1KerHol
import GWMemoir.P1SmCROnto

/-!
# `ker D f_id(0) ∩ H₀ = 0`: transversality at the solutions of the smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) for
genus `0`, three marked points, `Q = ℙ¹ = S²`, `J = jStd`, in the smooth chart `Conf₃ × H₀` of
`GWMemoir.P1SmCR`.  `GWMemoir.P1SmCROnto` reduces transversality at the solutions `(c, 0)` to

  `P1KerH0`: `v ∈ H₀`, `D f_id(0) v = 0` ⟹ `v = 0`.

This file proves `P1KerH0` for every atlas with discs in the charts of `S²`, glue data and
weights.  Let `ξ` be the continuous section represented by `v`.

* In every disc chart the reading `c̃_i` of `ξ` satisfies `D c̃_i J̃ = J̃ D c̃_i` on `r² < 1/8`
  (`GWMemoir.p1k_disc_comm`); the cores `r² ≤ 1/16` of the discs cover `S²`, so `ξ` is a
  holomorphic vector field (`P1KHol`, **`p1k_hol_of_ker`**).
* It vanishes at `e₀, e₁, e₂` (`GWMemoir.mem_p1H0Sub_iff`), so `ξ = 0`
  (`GWMemoir.p1k_vf_eq_zero`), and `v = 0` since the blocks are determined by the section
  (`p1k_isRep_unique`).

## Main results

* **`p1k_hol_of_ker`**: an element of `ker D f_id(0)` represents a holomorphic vector field;
* **`p1_kerH0`**: `P1KerH0` holds;
* **`p1D_onto`**: `D f_id(0)` is onto, `dim ker D f_id(0) = 6`, and `ker D f_id(0) ⊕ H₀` is the
  section space (`0 < δ₀`);
* **`p1SmF_transversal`**, **`p1SmF_shift_transversal`**: at every solution `(c, 0)` of the
  smooth chart (and in the chart re-centred at a solution) the linearization of the section is
  onto, with kernel `V × 0`, the tangent space of the solution set `Conf₃ × {0}` (`0 < δ₀`);
* `p1SmF_transversal_witness`: the hypotheses can be met (an atlas with discs in the charts,
  glue data, `δ_n = n + 1`, the open set `univ` and the solution `0`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold

noncomputable section

namespace GWMemoir

/-- **The blocks are determined by the section** (at `u = id`). -/
lemma p1k_isRep_unique {A : SectionAtlas (E := E2) sphere3 ncMU} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
    {hmono : StrictMono δ} {η : Section E2 sphere3} {v w : (blocks A δ h0 hmono) 0}
    (h : IsRep η v) (h' : IsRep η w) : v = w := by
  refine Prod.ext (funext fun ik => H_ext_ae ((h.1 ik.1 ik.2).trans (h'.1 ik.1 ik.2).symm))
    (funext fun jk => Prod.ext ((h.2 jk.1 jk.2).1.trans (h'.2 jk.1 jk.2).1.symm)
      (H_ext_ae (((h.2 jk.1 jk.2).2).trans ((h'.2 jk.1 jk.2).2).symm)))

section Ker

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hA in
/-- **An element of the kernel of `D f_id(0)` represents a holomorphic vector field.** -/
theorem p1k_hol_of_ker {v : (s2SecSc hA δ h0 hmono) 0} (hv : s2DF jStd hA G δ h0 hmono v = 0)
    {η : Section E2 sphere3} (hc : IsContSection ncMU η) (hr : IsRep η v.1) : P1KHol η := by
  intro y
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, -⟩
  swap
  · exact (isEmpty_neck_of_nodes_empty rfl A).elim j
  set z := A.center i
  set ε := A.ε i
  have hε : ε ≠ 0 := (A.ε_pos i).ne'
  refine ⟨z, discPt_mem_source sphere3_chartsOnto z ε p, ?_⟩
  have hpD : p ∈ discD := mem_discD_of_core hp
  have hcont : ContinuousAt (placeInv (X := sphere3) z ε)
      (extChartAt 𝓘(ℝ, E2) z (sphere3.discPt z ε p)) :=
    (continuous_placeInv (X := sphere3) z ε).continuousAt
  have hmem : discD ∈ 𝓝 (placeInv (X := sphere3) z ε
      (extChartAt 𝓘(ℝ, E2) z (sphere3.discPt z ε p))) := by
    rw [extChartAt_discPt sphere3_chartsOnto z ε p, placeInv_place z hε]
    exact isOpen_discD.mem_nhds hpD
  filter_upwards [hcont.preimage_mem_nhds hmem] with x hx
  have h := p1k_disc_comm hA G δ h0 hmono hv hc hr i hx
  have e : sphere3.place (A.center i) (A.ε i) (placeInv (X := sphere3) z ε x) = x :=
    place_placeInv z hε x
  simp only [p1kL, p1kR] at h
  rw [e] at h
  exact h

include hA in
/-- **`P1KerH0`**: an element `v` of the kernel of `D = D f_id(0)` with `v(e₀) = v(e₁) = v(e₂) =
0` is `0`. -/
theorem p1_kerH0 : P1KerH0 hA G δ h0 hmono := by
  intro v hv hDv
  rw [p1D_zero_eq] at hDv
  obtain ⟨η, hc, hr⟩ := s2_exists_rep hA δ h0 hmono v
  have hz := (mem_p1H0Sub_iff hA δ h0 hmono hc hr).1 hv
  have hη : η = 0 := p1k_vf_eq_zero (p1k_hol_of_ker hA G δ h0 hmono hDv hc hr) hz
  subst hη
  have h := p1k_isRep_unique hr isRep_zero
  exact Subtype.ext (by rw [h]; rfl)

/-- **`D f_id(0)` is onto, its kernel has dimension `6` and is a complement of `H₀`**
(`0 < δ₀`). -/
theorem p1D_onto (hδ : 0 < δ 0) :
    Surjective (p1D hA G δ h0 hmono 0) ∧
      finrank ℝ (LinearMap.ker (p1D hA G δ h0 hmono 0 : (s2SecSc hA δ h0 hmono) 0 →ₗ[ℝ]
        (s2FibSc jStd hA δ h0 hmono) 0)) = 6 ∧
      IsCompl (LinearMap.ker (p1D hA G δ h0 hmono 0 : (s2SecSc hA δ h0 hmono) 0 →ₗ[ℝ]
        (s2FibSc jStd hA δ h0 hmono) 0)) (p1H0Sub hA δ h0 hmono) :=
  p1_kerH0_consequences hA G δ h0 hmono hδ (p1_kerH0 hA G δ h0 hmono)

/-- **Transversality in the smooth chart**: at every solution `(c, 0)` the linearization of
`(c, ξ) ↦ s2F ξ` is onto, and its kernel is `V × 0`, the tangent space of the solution set
`Conf₃ × {0}` (`0 < δ₀`). -/
theorem p1SmF_transversal (hδ : 0 < δ 0) {W : Set ((p1SmX hA δ h0 hmono) 0)} (hW : IsOpen W)
    (hgs : IsScSmooth W (p1SmF hA G δ h0 hmono)) {x : (p1SmX hA δ h0 hmono) 1}
    (hx : x ∈ (p1SmX hA δ h0 hmono).lvlSet W 1) (hs : x ∈ (p1SmX hA δ h0 hmono).smoothLvl 1)
    (hP : p1SmP hA δ h0 hmono 1 x = 0) :
    Surjective (derivOpAt hgs hx hs 0) ∧
      ∀ y, derivOpAt hgs hx hs 0 y = 0 ↔ p1SmP hA δ h0 hmono 0 y = 0 := by
  obtain ⟨h1, -, h3⟩ := p1SmF_onto hA G δ h0 hmono hδ hW hgs hx hs hP
  exact ⟨h1.2 (p1_kerH0 hA G δ h0 hmono), h3 (p1_kerH0 hA G δ h0 hmono)⟩

/-- **Transversality in the chart re-centred at a solution `e`** (`P e = 0`, `e` smooth): the
linearization at a smooth `x` with `P x = 0` is onto with kernel `V × 0` (`0 < δ₀`). -/
theorem p1SmF_shift_transversal (hδ : 0 < δ 0) {e : (p1SmX hA δ h0 hmono) 0}
    (he : e ∈ (p1SmX hA δ h0 hmono).smooth) (heP : p1SmP hA δ h0 hmono 0 e = 0)
    {W : Set ((p1SmX hA δ h0 hmono) 0)} (hW : IsOpen W)
    (hgs : IsScSmooth W (ncMap_shift (p1SmF hA G δ h0 hmono) e)) {x : (p1SmX hA δ h0 hmono) 1}
    (hx : x ∈ (p1SmX hA δ h0 hmono).lvlSet W 1) (hs : x ∈ (p1SmX hA δ h0 hmono).smoothLvl 1)
    (hP : p1SmP hA δ h0 hmono 1 x = 0) :
    Surjective (derivOpAt hgs hx hs 0) ∧
      ∀ y, derivOpAt hgs hx hs 0 y = 0 ↔ p1SmP hA δ h0 hmono 0 y = 0 := by
  obtain ⟨h1, -, h3⟩ := p1SmF_shift_onto hA G δ h0 hmono hδ he heP hW hgs hx hs hP
  exact ⟨h1.2 (p1_kerH0 hA G δ h0 hmono), h3 (p1_kerH0 hA G δ h0 hmono)⟩

/-- `p1SmF` is sc-smooth on the whole model space. -/
lemma p1SmF_isScSmooth_univ : IsScSmooth univ (p1SmF hA G δ h0 hmono) :=
  ncMap_isScSmooth_of
    (p1c_mem_comp (E2 × E2 × E2) (p1h0_isScSubspace hA δ h0 hmono)
      (mapsTo_level_s2F jStd hA G δ h0 hmono))
    (p1c_cd_comp (E2 × E2 × E2) (p1h0_isScSubspace hA δ h0 hmono)
      (mapsTo_level_s2F jStd hA G δ h0 hmono) (contDiff_levelMap_s2F jStd hA G δ h0 hmono))

end Ker

/-- **The hypotheses of `p1SmF_transversal` can be met**: there are an atlas with discs in the
charts of `S²` and glue data; with the weights `δ_n = n + 1` (`0 < δ₀`), `W = univ`, `p1SmF` is
sc-smooth on `W` and `x = 0` is a smooth point of level `1` of `W` with `P x = 0`. -/
theorem p1SmF_transversal_witness :
    ∃ (A : SectionAtlas (E := E2) sphere3 ncMU) (hA : DiscsInCharts A) (G : GlueData A),
      0 < s2EtaW8 0 ∧
      ∃ hgs : IsScSmooth univ (p1SmF hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono),
        IsOpen (univ : Set ((p1SmX hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) 0)) ∧
        ∃ (hx : (0 : (p1SmX hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) 1) ∈
            (p1SmX hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono).lvlSet univ 1)
          (hs : (0 : (p1SmX hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) 1) ∈
            (p1SmX hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono).smoothLvl 1),
          p1SmP hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono 1 0 = 0 ∧
          Surjective (derivOpAt hgs hx hs 0) := by
  obtain ⟨A, hA⟩ := ncM_discsInCharts_atlas
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  have hδ : 0 < s2EtaW8 0 := by norm_num [s2EtaW8]
  have hgs := p1SmF_isScSmooth_univ hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono
  have hx : (0 : (p1SmX hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) 1) ∈
      (p1SmX hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono).lvlSet univ 1 := mem_univ _
  have hs := (p1SmX hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono).zero_mem_smoothLvl_one
  have hP : p1SmP hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono 1 0 = 0 := map_zero _
  exact ⟨A, hA, G, hδ, hgs, isOpen_univ, hx, hs, hP,
    (p1SmF_transversal hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono hδ isOpen_univ hgs hx hs hP).1⟩

end GWMemoir
