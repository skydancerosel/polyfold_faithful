import GWMemoir.P1CSmInv8
import GWMemoir.P1TSmInv4

/-!
# The inverse of the corner chart map into the smooth chart: sc-operators with values in `E_c`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 68) and
Lemma 3.17 (pp. 72–74), for the inverse of the chart map `τ_C : C → Ψ_sm` of
`GWMemoir.P1CSmTo1`.

The corner chart `C` has the space `E_c` of the sections of `chain3` vanishing at the
stabilization points `A(e₀)`, `A(e₁)`.  As for the chart `T` (`GWMemoir.P1TSmInv4`):

* `p1ciS1 ζ` and `p1ciS2 ζ` are continuous along `u_c` with matching values for `ζ` continuous
  (along `u₀` for `p1ciS1`) with matching values (`isContSection_p1ciS1`, `p1ciS1_matching`, …);
  hence **`p1ciTr1_mem_Eu`**: the transfer `Tr₁ v` of a representative of such a `ζ` vanishing
  at `inl e₀`, `inl e₁` lies in `E_c`, and **`p1ciTr2_mem_Eu`**: `Tr₂ v` always does;
* **`p1ciFar`**: the far part `Tr₁ ∘ p1nseFar` after the projection `p1tvK01` onto the sections
  vanishing at `e₀`, `e₁`, an sc-operator into `E_c` (`p1ciFar_coe`);
* **`p1ciNk1`**, **`p1ciNk2`**: the two neck families `Tr₁ ∘ Γ₁(a) ∘ P`, `Tr₂ ∘ Γ₂(a) ∘ P` into
  `E_c`, in the class `IsScFam n` (`isScFam_p1ciNk1`, `isScFam_p1ciNk2`), equal to
  `Tr ∘ Γ(a)` on representatives of continuous maps (`p1ciNk1_coe`, `p1ciNk2_coe`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Continuity and matching of the two readings -/

section Read

lemma p1ci_cont_inr {ζ : Section E2 twoSpheres} (hc : IsContSection p1NFold ζ) :
    Continuous fun y => ζ (Sum.inr y) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  have h := (Topology.IsOpenEmbedding.inr.continuousAt_iff).2 (hc (Sum.inr y₀))
  refine h.congr (Eventually.of_forall fun y => ?_)
  change tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) (ζ (Sum.inr y)) =
    ζ (Sum.inr y)
  rw [tangentCoordChange_self (mem_extChartAt_source _)]

lemma isContSection_p1ciS1 {ζ : Section E2 twoSpheres} (hc : IsContSection p1NFold ζ) :
    IsContSection ntCentre3.fold (p1ciS1 ζ) := by
  refine p1ci_isContSection (fun z => ?_) ?_ ?_
  · have h := (Topology.IsOpenEmbedding.inl.continuousAt_iff).2 (hc (Sum.inl z))
    refine h.congr (Eventually.of_forall fun y => ?_)
    rfl
  · have hχ : Continuous p1nsChit := (contMDiff_p1nsCut _ _).continuous
    exact hχ.smul (p1ci_cont_inr hc)
  · exact continuous_const

lemma isContSection_p1ciS2 {ζ : Section E2 twoSpheres} (hc : Continuous ζ) :
    IsContSection ntCentre3.fold (p1ciS2 ζ) := by
  refine p1ci_isContSection (fun z => ?_) ?_ ?_
  · refine (continuousAt_const (y := (0 : E2))).congr (Eventually.of_forall fun y => ?_)
    change (0 : E2) = tangentCoordChange 𝓘(ℝ, E2) y z y 0
    rw [map_zero]
  · have hχ : Continuous p1nsChit := (contMDiff_p1nsCut _ _).continuous
    exact (continuous_const.sub hχ).smul
      (hc.comp (continuous_inl.comp gwIso_R.continuous))
  · exact hc.comp continuous_inr

lemma p1ci_chit_pt2 : p1nsChit (pt 2) = 1 := p1nsChit_one (by rw [p1nsHt_pt2]; norm_num)
lemma p1ci_chit_neg : p1nsChit (-pt 2) = 0 := p1nsChit_zero (by rw [p1nsHt_neg_two]; norm_num)

/-- Matching values on `chain3` from the values at the four points of its two nodes. -/
lemma p1ci_matching_of {η : Section E2 chain3.X}
    (h1 : η (NTSph.comp 2 0 (pt 2)) = η (NTSph.comp 2 1 (pt 2)))
    (h2 : η (NTSph.comp 2 1 (-pt 2)) = η (NTSph.comp 2 2 (pt 2))) :
    IsMatchingSection chain3.X η := by
  intro x y hxy
  rw [chain3_nodes] at hxy
  rcases hxy with h | h
  · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · exact h1.symm
  · have h' : s(x, y) = s(NTSph.comp 2 1 (-pt 2), NTSph.comp 2 2 (pt 2)) := h
    rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h2
    · exact h2.symm

lemma p1ciS1_matching {ζ : Section E2 twoSpheres} (hm : IsMatchingSection twoSpheres ζ) :
    IsMatchingSection chain3.X (p1ciS1 ζ) := by
  have hn : s(Sum.inl (pt 2), Sum.inr (pt 2)) ∈ twoSpheres.nodes := mem_singleton _
  have e1 := hm _ _ hn
  refine p1ci_matching_of ?_ ?_
  · change ζ (Sum.inl (pt 2)) = p1nsChit (pt 2) • ζ (Sum.inr (pt 2))
    rw [p1ci_chit_pt2, one_smul]
    exact e1
  · change p1nsChit (-pt 2) • ζ (Sum.inr (-pt 2)) = 0
    rw [p1ci_chit_neg, zero_smul]

lemma p1ciS2_matching {ζ : Section E2 twoSpheres} (hm : IsMatchingSection twoSpheres ζ) :
    IsMatchingSection chain3.X (p1ciS2 ζ) := by
  have hn : s(Sum.inl (pt 2), Sum.inr (pt 2)) ∈ twoSpheres.nodes := mem_singleton _
  have e1 := hm _ _ hn
  refine p1ci_matching_of ?_ ?_
  · change (0 : E2) = (1 - p1nsChit (pt 2)) • ζ (Sum.inl (gwIso_R (pt 2)))
    rw [p1ci_chit_pt2, sub_self, zero_smul]
  · change (1 - p1nsChit (-pt 2)) • ζ (Sum.inl (gwIso_R (-pt 2))) = ζ (Sum.inr (pt 2))
    rw [p1ci_chit_neg, sub_zero, one_smul, gwIso_R_neg_pt2]
    exact e1

end Read

/-! ## 2. The two transfers into `E_c` -/

section Eu

variable {C : NTChart chain3 ntCentre3}

/-- **The transfer from the first node lies in `E_c`** for a representative of a section `ζ`
continuous along `u₀`, with matching values, vanishing at `inl e₀`, `inl e₁`. -/
theorem p1ciTr1_mem_Eu (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
    {ζ : Section E2 twoSpheres} (hc : IsContSection p1NFold ζ)
    (hm : IsMatchingSection twoSpheres ζ) (h0 : ζ (Sum.inl (pt 0)) = 0)
    (h1 : ζ (Sum.inl (pt 1)) = 0) {v : (blocks (p1ciA1 C) C.δ C.h0 C.hmono) 0}
    (hv : IsRep (A := p1ciA1 C) ζ v) : p1ciTr1 C 0 v ∈ ntEu C := by
  obtain ⟨e, he⟩ := hσ
  refine (mem_ntEu_iff C).2 ⟨_, isContSection_p1ciS1 hc, p1ciS1_matching hm, p1ciTr1_isRep hv,
    fun l => ?_⟩
  have h2 : ∀ l' : Fin 2, p1ciS1 ζ (ntSig3 l') = 0 := by
    intro l'
    fin_cases l'
    · exact h0
    · exact h1
  rw [he, Function.comp_apply]
  exact h2 _

/-- **The transfer from the second node lies in `E_c`** for a representative of a continuous
section `ζ` with matching values. -/
theorem p1ciTr2_mem_Eu (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
    {ζ : Section E2 twoSpheres} (hc : Continuous ζ) (hm : IsMatchingSection twoSpheres ζ)
    {v : (blocks (p1ciA2 C) C.δ C.h0 C.hmono) 0} (hv : IsRep (A := p1ciA2 C) ζ v) :
    p1ciTr2 C 0 v ∈ ntEu C := by
  obtain ⟨e, he⟩ := hσ
  refine (mem_ntEu_iff C).2 ⟨_, isContSection_p1ciS2 hc, p1ciS2_matching hm, p1ciTr2_isRep hv,
    fun l => ?_⟩
  rw [he, Function.comp_apply]
  rfl

/-- `η_x` is the continuous section represented by `x`. -/
lemma p1ci_eta_eq {x : (ntEuSc C) 0} {η : Section E2 chain3.X}
    (hc : IsContSection ntCentre3.fold η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1) :
    ntocEta C x = η :=
  (p1cev_eta x).trans (p1teSec_eq C hc hr)

lemma p1ciA1_s0 (h1 : ∀ j, C.A.s0 j = 1) : ∀ j, (p1csA1 C).s0 j = 1 := fun j => by
  fin_cases j
  · exact h1 _
  · exact h1 _

end Eu

/-! ## 3. The far part into `E_c` -/

section FarOp

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)

/-- The far part on the section space, after the projection `p1tvK01`, transferred to the
chain. -/
def p1ciFarB : ScOperator (s2SecSc hAs δs h0s hmonos) (blocks C.ntAtlas C.δ C.h0 C.hmono) :=
  (p1ciTr1 C).comp
    ((p1nseFar (p1csA1_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos).comp
      ((ScBanach.IsScSubspace.inclOp (ncM_sectionsDense δs h0s hmonos As hAs)).comp
        ((ScBanach.IsScSubspace.inclOp
          (p1h0_isScSubspace_ker _ (p1tvE01 hAs δs h0s hmonos))).comp
          (p1tvK01 hAs δs h0s hmonos))))

lemma p1ciFarB_apply (x : (s2SecSc hAs δs h0s hmonos) 0) :
    p1ciFarB C hAs δs h0s hmonos 0 x =
      p1ciTr1 C 0 (p1nseFar (p1csA1_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos 0
        (x - p1tvR01 hAs δs h0s hmonos (p1tvE01 hAs δs h0s hmonos x)).1) := by
  change p1ciTr1 C 0 (p1nseFar (p1csA1_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos 0
    ((p1tvK01 hAs δs h0s hmonos 0 x).1).1) = _
  rw [p1tvK01, scKerProj_zero_coe]

include hσ h1 in
/-- **The values of `p1ciFarB` lie in `E_c`.** -/
theorem p1ciFarB_mem (x : (s2SecSc hAs δs h0s hmonos) 0) :
    p1ciFarB C hAs δs h0s hmonos 0 x ∈ ntEu C := by
  rw [p1ciFarB_apply]
  set y := x - p1tvR01 hAs δs h0s hmonos (p1tvE01 hAs δs h0s hmonos x) with hy
  obtain ⟨hc, hr⟩ := p1H0Sec_spec hAs δs h0s hmonos y
  have hy01 : p1tvE01 hAs δs h0s hmonos y = 0 := by
    rw [hy, map_sub, p1tv_E01_R01, sub_self]
  have hy0 : p1H0Sec hAs δs h0s hmonos y (pt 0) = 0 := congrArg Prod.fst hy01
  have hy1 : p1H0Sec hAs δs h0s hmonos y (pt 1) = 0 := congrArg Prod.snd hy01
  have hφc : Continuous (fun y : S2 => p1nsPhi y) := p1nsPhi.contMDiff.continuous
  have hrep := p1nfi_far_isRep (p1csA1_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos
    (p1ciA1_s0 h1) hr
  refine p1ciTr1_mem_Eu hσ (p1nfi_isCont_F0 (p1nfi_isCont_smul hφc hc)) ?_ ?_ ?_ hrep
  · have hn : ∀ x y : S22, s(x, y) ∈ twoSpheres.nodes →
        x = Sum.inl (pt 2) ∧ y = Sum.inr (pt 2) ∨ x = Sum.inr (pt 2) ∧ y = Sum.inl (pt 2) :=
      fun x y h => Sym2.eq_iff.1 (mem_singleton_iff.1 h)
    have e : p1nseF0 (fun y' => p1nsPhi y' • p1H0Sec hAs δs h0s hmonos y y') (Sum.inl (pt 2)) =
        0 := by
      change p1nsPhi (pt 2) • p1H0Sec hAs δs h0s hmonos y (pt 2) = 0
      rw [p1nfi_phi_zero (by rw [p1nsHt_pt2]; norm_num), zero_smul]
    intro x' y' h
    rcases hn x' y' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact e.trans rfl
    · exact (e.trans rfl).symm
  · change p1nsPhi (pt 0) • p1H0Sec hAs δs h0s hmonos y (pt 0) = 0
    rw [hy0, smul_zero]
  · change p1nsPhi (pt 1) • p1H0Sec hAs δs h0s hmonos y (pt 1) = 0
    rw [hy1, smul_zero]

/-- **The far part as an sc-operator into `E_c`.** -/
def p1ciFar : ScOperator (s2SecSc hAs δs h0s hmonos) (ntEuSc C) :=
  scCodRestrict (nt_isScSubspace_Eu C) (p1ciFarB C hAs δs h0s hmonos)
    (p1ciFarB_mem C hσ h1 hAs δs h0s hmonos)

/-- **On a section vanishing at `e₀` and `e₁` the operator is the transferred far part.** -/
lemma p1ciFar_coe {x : (s2SecSc hAs δs h0s hmonos) 0}
    (hx0 : p1H0Sec hAs δs h0s hmonos x (pt 0) = 0)
    (hx1 : p1H0Sec hAs δs h0s hmonos x (pt 1) = 0) :
    (p1ciFar C hσ h1 hAs δs h0s hmonos 0 x).1 =
      p1ciTr1 C 0 (p1nseFar (p1csA1_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos 0 x.1) := by
  change p1ciFarB C hAs δs h0s hmonos 0 x = _
  rw [p1ciFarB_apply]
  have e : p1tvE01 hAs δs h0s hmonos x = 0 := Prod.ext hx0 hx1
  rw [e, map_zero, sub_zero]

end FarOp

/-! ## 4. The two neck families into `E_c` -/

section NeckOp

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (As : SectionAtlas (E := E2) sphere3 ncMU) {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {B : Set ℂ}

/-- The hypotheses on the second neck family (the conclusion of `p1ci_exists_neckFam`). -/
def P1ciNeckRep2 (B : Set ℂ)
    (Γ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
      (blocks (p1ciA2 C) C.δ C.h0 C.hmono)) : Prop :=
  ∀ a ∈ B, ∀ (Z : S2 → E2) (v : (blocks (p1nsCst E2 As) δs h0s hmonos) 0),
    IsRep (A := p1nsCst E2 As) Z v → Continuous Z →
      IsRep (A := p1nsCst E2 (p1csA2 C)) (t4mEta stdCutoff a Z) (Γ a 0 v) ∧
      SaK (p1csA2 C) C.δ C.h0 C.hmono isCutoff_stdCutoff a (Γ a 0 v) ∧
      Continuous (t4mEta stdCutoff a Z) ∧
      IsMatchingSection twoSpheres (t4mEta stdCutoff a Z) ∧
      nodeSec_G stdCutoff a (t4mEta stdCutoff a Z) = Z

lemma p1ci_th_pt1 : p1neTh (pt 1) = 0 :=
  p1nsCut_eq_zero (by norm_num) (by rw [p1nsHt_pt1]; norm_num)

variable {Γ₁ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
    (blocks (p1ciA1 C) C.δ C.h0 C.hmono)}
  {Γ₂ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
    (blocks (p1ciA2 C) C.δ C.h0 C.hmono)}

include hσ in
lemma p1ciNk1_mem
    (hΓ : P1nfiNeckRep (p1csA1_isStdNeck C) C.δ C.h0 C.hmono As B Γ₁) {a : ℂ}
    (ha : a ∈ B) (x : (blocks (p1nsCst E2 As) δs h0s hmonos) 0) :
    ((p1ciTr1 C).comp ((Γ₁ a).comp (p1nfiPZ As))) 0 x ∈ ntEu C := by
  obtain ⟨Z, hZ, hr⟩ := p1nfi_secSpace_rep As (p1nfiPZ_mem As x)
  obtain ⟨hrep, -, hc, hm, -⟩ := hΓ a ha Z _ hr hZ
  have hmar : ∀ y : S2, id y ∈ p1NLocImg y := fun y => by
    convert p1NLocEx_mem_img y 0 using 1
    exact (p1NLocEx_zero y).symm
  have hcs : IsContSection p1NFold (p1nseZinv p1neTh (t4mEta stdCutoff a Z)) := by
    rw [← p1nfi_zinv_eq]
    exact isContSection_p1neSec continuous_id hmar hc
  have hms : IsMatchingSection twoSpheres (p1nseZinv p1neTh (t4mEta stdCutoff a Z)) := by
    rw [← p1nfi_zinv_eq]
    exact p1neSec_matching hm
  refine p1ciTr1_mem_Eu hσ hcs hms ?_ ?_ hrep
  · change p1neTh (pt 0) • _ = 0
    rw [p1tv_th_pt0, zero_smul]
  · change p1neTh (pt 1) • _ = 0
    rw [p1ci_th_pt1, zero_smul]

include hσ in
lemma p1ciNk2_mem (hΓ : P1ciNeckRep2 C As B Γ₂) {a : ℂ} (ha : a ∈ B)
    (x : (blocks (p1nsCst E2 As) δs h0s hmonos) 0) :
    ((p1ciTr2 C).comp ((Γ₂ a).comp (p1nfiPZ As))) 0 x ∈ ntEu C := by
  obtain ⟨Z, hZ, hr⟩ := p1nfi_secSpace_rep As (p1nfiPZ_mem As x)
  obtain ⟨hrep, -, hc, hm, -⟩ := hΓ a ha Z _ hr hZ
  exact p1ciTr2_mem_Eu hσ hc hm hrep

variable (Γ₁) in
/-- **The first neck family into `E_c`**: `Tr₁ ∘ Γ₁(a) ∘ P`. -/
def p1ciNk1 (a : ℂ) : ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos) (ntEuSc C) :=
  famCodRestrict (nt_isScSubspace_Eu C) (fun a => (p1ciTr1 C).comp ((Γ₁ a).comp (p1nfiPZ As))) a

variable (Γ₂) in
/-- **The second neck family into `E_c`**: `Tr₂ ∘ Γ₂(a) ∘ P`. -/
def p1ciNk2 (a : ℂ) : ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos) (ntEuSc C) :=
  famCodRestrict (nt_isScSubspace_Eu C) (fun a => (p1ciTr2 C).comp ((Γ₂ a).comp (p1nfiPZ As))) a

include hσ in
/-- **On the representatives of a continuous map the first family is `Tr₁ ∘ Γ₁(a)`.** -/
lemma p1ciNk1_coe (hΓ : P1nfiNeckRep (p1csA1_isStdNeck C) C.δ C.h0 C.hmono As B Γ₁) {a : ℂ}
    (ha : a ∈ B) {Z : S2 → E2} (hZ : Continuous Z)
    {v : (blocks (p1nsCst E2 As) δs h0s hmonos) 0} (hv : IsRep (A := p1nsCst E2 As) Z v) :
    (p1ciNk1 C As Γ₁ a 0 v).1 = p1ciTr1 C 0 (Γ₁ a 0 v) := by
  refine (famCodRestrict_apply (nt_isScSubspace_Eu C)
    (T := fun a => (p1ciTr1 C).comp ((Γ₁ a).comp (p1nfiPZ As))) (a := a)
    (p1ciNk1_mem C hσ As hΓ ha) 0 v).trans ?_
  change p1ciTr1 C 0 (Γ₁ a 0 (p1nfiPZ As 0 v)) = _
  rw [p1nfiPZ_fix As (p1nfi_mem_secSpace As hZ hv)]

include hσ in
/-- **On the representatives of a continuous map the second family is `Tr₂ ∘ Γ₂(a)`.** -/
lemma p1ciNk2_coe (hΓ : P1ciNeckRep2 C As B Γ₂) {a : ℂ} (ha : a ∈ B) {Z : S2 → E2}
    (hZ : Continuous Z) {v : (blocks (p1nsCst E2 As) δs h0s hmonos) 0}
    (hv : IsRep (A := p1nsCst E2 As) Z v) :
    (p1ciNk2 C As Γ₂ a 0 v).1 = p1ciTr2 C 0 (Γ₂ a 0 v) := by
  refine (famCodRestrict_apply (nt_isScSubspace_Eu C)
    (T := fun a => (p1ciTr2 C).comp ((Γ₂ a).comp (p1nfiPZ As))) (a := a)
    (p1ciNk2_mem C hσ As hΓ ha) 0 v).trans ?_
  change p1ciTr2 C 0 (Γ₂ a 0 (p1nfiPZ As 0 v)) = _
  rw [p1nfiPZ_fix As (p1nfi_mem_secSpace As hZ hv)]

include hσ in
/-- **The first neck family into `E_c` is in the class `IsScFam n`.** -/
theorem isScFam_p1ciNk1 (hB : IsOpen B)
    (hΓ : P1nfiNeckRep (p1csA1_isStdNeck C) C.δ C.h0 C.hmono As B Γ₁)
    (hΓf : ∀ n, IsScFam n ℂ (blocks (p1nsCst E2 As) δs h0s hmonos)
      (blocks (p1ciA1 C) C.δ C.h0 C.hmono) B Γ₁) (n : ℕ) :
    IsScFam n ℂ (blocks (p1nsCst E2 As) δs h0s hmonos) (ntEuSc C) B (p1ciNk1 C As Γ₁) :=
  IsScFam.codRestrict (nt_isScSubspace_Eu C) hB
    (fun _ ha x => p1ciNk1_mem C hσ As hΓ ha x)
    (IsScFam.comp hB (isScFam_const n B (p1ciTr1 C))
      (IsScFam.comp hB (hΓf n) (isScFam_const n B (p1nfiPZ As))))

include hσ in
/-- **The second neck family into `E_c` is in the class `IsScFam n`.** -/
theorem isScFam_p1ciNk2 (hB : IsOpen B) (hΓ : P1ciNeckRep2 C As B Γ₂)
    (hΓf : ∀ n, IsScFam n ℂ (blocks (p1nsCst E2 As) δs h0s hmonos)
      (blocks (p1ciA2 C) C.δ C.h0 C.hmono) B Γ₂) (n : ℕ) :
    IsScFam n ℂ (blocks (p1nsCst E2 As) δs h0s hmonos) (ntEuSc C) B (p1ciNk2 C As Γ₂) :=
  IsScFam.codRestrict (nt_isScSubspace_Eu C) hB
    (fun _ ha x => p1ciNk2_mem C hσ As hΓ ha x)
    (IsScFam.comp hB (isScFam_const n B (p1ciTr2 C))
      (IsScFam.comp hB (hΓf n) (isScFam_const n B (p1nfiPZ As))))

end NeckOp

end GWMemoir
