import GWMemoir.P1NSmInv18

/-!
# The inverse chart map `Ψ_sm → N_s`: sc-operators with values in `E_{u₀}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and
Lemma 3.17 (pp. 72–74), for the inverse of the chart map `τ : N_s → Ψ_sm` of
`GWMemoir.P1NSmTo2`.

The vector `v = Far(v_F) + v_N` of the inverse (`p1neVec`) lies in `E_{u₀}` for the actual
inputs.  To read the inverse as an sc-smooth map into `ℂ ⊕ E_{u₀}`, its two parts are written
with sc-operators whose values lie in `E_{u₀}` for *all* inputs:

* the far part on the section space of `sphere3`: first the sc-projection `x ↦ x - R(x(e₁))`
  onto the sections vanishing at `e₁` (`p1nfiK1`), then `p1nseFar`.  For every continuous
  tangent field `F` the far part represents `φ F ⊔ 0`, `φ = 1 - cut(9/10, 19/20)`
  (`p1nfi_far_isRep`), which lies in `E_{u₀}` when `F(e₁) = 0` (`p1nfi_far_mem`).  The result is
  **`p1nfiFar`**, an sc-operator into `E_{u₀}`, equal to `p1nseFar` on sections vanishing at `e₁`
  (`p1nfiFar_coe`);
* the neck part: a family `Γ(a)` as given by `p1nse_exists_neckFam` (`θ = p1neTh`), precomposed
  with a projection of the blocks of the constant atlas onto their section space
  (`p1nfiPZ`), takes values in `E_{u₀}` (`p1nfi_zinv_mem`); **`p1nfiNk`** is the family into
  `E_{u₀}`, in the class `IsScFam n` (`isScFam_p1nfiNk`), equal to `Γ(a)` on the representatives
  of continuous maps (`p1nfiNk_coe`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Sections of `twoSpheres` vanishing on the second sphere -/

section Sec

lemma p1nfi_phi_zero {y : S2} (hy : 19 / 20 ≤ p1nsHt y) : p1nsPhi y = 0 := by
  change 1 - p1nsCut (9 / 10) (19 / 20) y = 0
  rw [p1nsCut_eq_one (by norm_num) hy, sub_self]

/-- On `‖w‖ ≤ e^{-2π}` the height is at least `19/20`. -/
lemma p1nfi_ht_neck {w : ℂ} (hw : ‖w‖ ≤ Real.exp (-2 * Real.pi)) :
    19 / 20 ≤ p1nsHt (nodeU_chart.symm w) := by
  rw [p1nsHt_symm]
  have hn : ‖w‖ ^ 2 ≤ 1 / 49 := by nlinarith [norm_nonneg w, p1ns_exp_lt]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖w‖]

/-- `y ↦ φ(y) F(y)` is continuous along `id` for `φ` continuous. -/
lemma p1nfi_isCont_smul {φ : S2 → ℝ} (hφ : Continuous φ) {F : S2 → E2}
    (hF : IsContSection (X := sphere3) ncMU F) :
    IsContSection (X := sphere3) ncMU (fun y => φ y • F y) := by
  intro x
  refine ((hφ.continuousAt (x := x)).smul (hF x)).congr (Eventually.of_forall fun y => ?_)
  exact ((tangentCoordChange 𝓘(ℝ, E2) (ncMU y) (ncMU x) (ncMU y)).map_smul (φ y) (F y)).symm

/-- **`F ⊔ 0` is continuous along `u₀`** for `F` continuous along `id`. -/
lemma p1nfi_isCont_F0 {F : S2 → E2} (hF : IsContSection (X := sphere3) ncMU F) :
    IsContSection p1NFold (p1nseF0 F) := by
  intro x
  rcases x with y₀ | y₀
  · refine (Topology.IsOpenEmbedding.inl.continuousAt_iff).1 ?_
    exact hF y₀
  · refine (Topology.IsOpenEmbedding.inr.continuousAt_iff).1 ?_
    refine (continuousAt_const (y := (0 : E2))).congr (Eventually.of_forall fun y => ?_)
    change (0 : E2) = tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) 0
    rw [map_zero]

end Sec

/-! ## 2. The far part on all continuous tangent fields -/

section Far

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (As : SectionAtlas (E := E2) sphere3 ncMU) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

/-- **The far part maps the representatives of `F` to those of `φ F ⊔ 0`**, for every tangent
field `F` (with `s₀ = 1`), `φ = 1 - cut(9/10, 19/20)`. -/
theorem p1nfi_far_isRep (hs : ∀ j, A.s0 j = 1) {F : S2 → E2} {v : (blocks As δs h0s hmonos) 0}
    (hv : IsRep (A := As) F v) :
    IsRep (A := p1NAtlas A hA) (p1nseF0 (fun y => p1nsPhi y • F y))
      (p1nseFar hA δ h0 hmono As δs h0s hmonos 0 v) := by
  have h1 := p1nseMi_isRep As δs h0s hmonos hv
  have h2 := p1nseTr_spec hA δ h0 hmono As δs h0s hmonos _ _ h1
  have e : t4kkExt true (fun y => p1nsPhi y • incD y (F y)) =
      p1nseIF (fun y => p1nsPhi y • F y) := by
    funext x
    rcases x with y | y
    · change p1nsPhi y • incD y (F y) = incD y (p1nsPhi y • F y)
      rw [map_smul]
    · rfl
  rw [e] at h2
  refine p1nseMp_isRep hA δ h0 hmono hs (fun w hw => ?_) h2
  rw [p1nfi_phi_zero (p1nfi_ht_neck hw), zero_smul]

/-- **The far part of a continuous tangent field vanishing at `e₁` lies in `E_{u₀}`.** -/
theorem p1nfi_far_mem (hs : ∀ j, A.s0 j = 1) {F : S2 → E2}
    (hc : IsContSection (X := sphere3) ncMU F) (hF1 : F (pt 1) = 0)
    {v : (blocks As δs h0s hmonos) 0} (hv : IsRep (A := As) F v) :
    p1nseFar hA δ h0 hmono As δs h0s hmonos 0 v ∈ p1NEu hA δ h0 hmono := by
  have e : p1nseF0 (fun y => p1nsPhi y • F y) (Sum.inl (pt 2)) = 0 := by
    change p1nsPhi (pt 2) • F (pt 2) = 0
    rw [p1nfi_phi_zero (by rw [p1nsHt_pt2]; norm_num), zero_smul]
  have hφc : Continuous (fun y : S2 => p1nsPhi y) := p1nsPhi.contMDiff.continuous
  refine (mem_p1NEu_iff hA δ h0 hmono).2 ⟨p1nseF0 (fun y => p1nsPhi y • F y),
    p1nfi_isCont_F0 (p1nfi_isCont_smul hφc hc), fun x y hxy => ?_,
    p1nfi_far_isRep hA δ h0 hmono As δs h0s hmonos hs hv, ?_⟩
  · have hxy' : s(x, y) = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hxy
    rcases Sym2.eq_iff.1 hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [e]; rfl
    · rw [e]; rfl
  · change p1nsPhi (pt 1) • F (pt 1) = 0
    rw [hF1, smul_zero]

end Far

/-! ## 3. The far part as an sc-operator into `E_{u₀}` -/

section FarOp

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)

/-- The evaluation at `e₁` on the section space of `sphere3`. -/
abbrev p1nfiE1 : (s2SecSc hAs δs h0s hmonos) 0 →L[ℝ] E2 := p1H0Ev hAs δs h0s hmonos (pt 1)

/-- A right inverse of the evaluation at `e₁`, with smooth values. -/
def p1nfiR1 : E2 →L[ℝ] (s2SecSc hAs δs h0s hmonos) 0 :=
  (p1H0R hAs δs h0s hmonos).comp (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => E2) 1)

lemma p1nfiR1_smooth (c : E2) :
    p1nfiR1 hAs δs h0s hmonos c ∈ (s2SecSc hAs δs h0s hmonos).smooth :=
  p1H0R_mem_smooth hAs δs h0s hmonos _

lemma p1nfi_E1_R1 (c : E2) : p1nfiE1 hAs δs h0s hmonos (p1nfiR1 hAs δs h0s hmonos c) = c := by
  have h := congrFun (p1H0EvL_R hAs δs h0s hmonos (Pi.single 1 c)) 1
  rw [Pi.single_eq_same] at h
  exact h

/-- **The sc-projection onto the sections vanishing at `e₁`**: `x ↦ x - R(x(e₁))`. -/
def p1nfiK1 : ScOperator (s2SecSc hAs δs h0s hmonos)
    ((s2SecSc hAs δs h0s hmonos).ofSubspace
      (p1h0_isScSubspace_ker _ (p1nfiE1 hAs δs h0s hmonos))) :=
  scKerProj (p1nfiR1_smooth hAs δs h0s hmonos) (p1nfi_E1_R1 hAs δs h0s hmonos)

/-- The far part on the section space, after the projection `p1nfiK1`. -/
def p1nfiFarB : ScOperator (s2SecSc hAs δs h0s hmonos) (blocks (p1NAtlas A hA) δ h0 hmono) :=
  (p1nseFar hA δ h0 hmono As δs h0s hmonos).comp
    ((ScBanach.IsScSubspace.inclOp (ncM_sectionsDense δs h0s hmonos As hAs)).comp
      ((ScBanach.IsScSubspace.inclOp
        (p1h0_isScSubspace_ker _ (p1nfiE1 hAs δs h0s hmonos))).comp
        (p1nfiK1 hAs δs h0s hmonos)))

lemma p1nfiFarB_apply (x : (s2SecSc hAs δs h0s hmonos) 0) :
    p1nfiFarB hA δ h0 hmono hAs δs h0s hmonos 0 x =
      p1nseFar hA δ h0 hmono As δs h0s hmonos 0
        (x - p1nfiR1 hAs δs h0s hmonos (p1nfiE1 hAs δs h0s hmonos x)).1 := by
  change p1nseFar hA δ h0 hmono As δs h0s hmonos 0 ((p1nfiK1 hAs δs h0s hmonos 0 x).1).1 = _
  rw [p1nfiK1, scKerProj_zero_coe]

/-- **The values of `p1nfiFarB` lie in `E_{u₀}`.** -/
theorem p1nfiFarB_mem (h1 : ∀ j, A.s0 j = 1) (x : (s2SecSc hAs δs h0s hmonos) 0) :
    p1nfiFarB hA δ h0 hmono hAs δs h0s hmonos 0 x ∈ p1NEu hA δ h0 hmono := by
  rw [p1nfiFarB_apply]
  set y := x - p1nfiR1 hAs δs h0s hmonos (p1nfiE1 hAs δs h0s hmonos x) with hy
  obtain ⟨hc, hr⟩ := p1H0Sec_spec hAs δs h0s hmonos y
  have hy1 : p1H0Sec hAs δs h0s hmonos y (pt 1) = 0 := by
    change p1nfiE1 hAs δs h0s hmonos y = 0
    rw [hy, map_sub, p1nfi_E1_R1, sub_self]
  exact p1nfi_far_mem hA δ h0 hmono As δs h0s hmonos h1 hc hy1 hr

/-- **The far part as an sc-operator into `E_{u₀}`.** -/
def p1nfiFar (h1 : ∀ j, A.s0 j = 1) :
    ScOperator (s2SecSc hAs δs h0s hmonos) (p1NEuSc hA δ h0 hmono hD) :=
  scCodRestrict (p1n_isScSubspace_Eu hA δ h0 hmono hD)
    (p1nfiFarB hA δ h0 hmono hAs δs h0s hmonos) (p1nfiFarB_mem hA δ h0 hmono hAs δs h0s hmonos h1)

/-- **On a section vanishing at `e₁` the operator is the far part.** -/
lemma p1nfiFar_coe (h1 : ∀ j, A.s0 j = 1) {x : (s2SecSc hAs δs h0s hmonos) 0}
    (hx : p1H0Sec hAs δs h0s hmonos x (pt 1) = 0) :
    (p1nfiFar hA δ h0 hmono hD hAs δs h0s hmonos h1 0 x).1 =
      p1nseFar hA δ h0 hmono As δs h0s hmonos 0 x.1 := by
  change p1nfiFarB hA δ h0 hmono hAs δs h0s hmonos 0 x = _
  rw [p1nfiFarB_apply]
  have e : p1nfiE1 hAs δs h0s hmonos x = 0 := hx
  rw [e, map_zero, sub_zero]

end FarOp

/-! ## 4. The neck family with values in `E_{u₀}` -/

section NeckOp

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (As : SectionAtlas (E := E2) sphere3 ncMU) {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}

/-- **A projection of the blocks of the constant atlas onto their section space**
(`t4r4_exists_proj`). -/
def p1nfiPZ : ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
    (blocks (p1nsCst E2 As) δs h0s hmonos) :=
  (t4r4_exists_proj (X := sphere3) rfl sphere3_chartsOnto (u := fun _ => (0 : E2))
    (fun _ => rfl) (p1nsCst E2 As) δs h0s hmonos).choose

lemma p1nfiPZ_mem (w : (blocks (p1nsCst E2 As) δs h0s hmonos) 0) :
    p1nfiPZ As 0 w ∈ sectionSpace (p1nsCst E2 As) δs h0s hmonos :=
  (t4r4_exists_proj (X := sphere3) rfl sphere3_chartsOnto (u := fun _ => (0 : E2))
    (fun _ => rfl) (p1nsCst E2 As) δs h0s hmonos).choose_spec.1 w

lemma p1nfiPZ_fix {v : (blocks (p1nsCst E2 As) δs h0s hmonos) 0}
    (hv : v ∈ sectionSpace (p1nsCst E2 As) δs h0s hmonos) : p1nfiPZ As 0 v = v :=
  (t4r4_exists_proj (X := sphere3) rfl sphere3_chartsOnto (u := fun _ => (0 : E2))
    (fun _ => rfl) (p1nsCst E2 As) δs h0s hmonos).choose_spec.2 v hv

/-- An element of the section space of the constant atlas represents a continuous map. -/
lemma p1nfi_secSpace_rep {v : (blocks (p1nsCst E2 As) δs h0s hmonos) 0}
    (hv : v ∈ sectionSpace (p1nsCst E2 As) δs h0s hmonos) :
    ∃ Z : S2 → E2, Continuous Z ∧ IsRep (A := p1nsCst E2 As) Z v := by
  rw [sectionSpace_eq_of_nodes_empty continuous_const rfl _ δs h0s hmonos] at hv
  obtain ⟨η, hc, -, hr⟩ := hv
  exact ⟨η, continuous_of_isContSection (fun _ => rfl) hc, hr⟩

/-- The representatives of a continuous map lie in the section space of the constant atlas. -/
lemma p1nfi_mem_secSpace {Z : S2 → E2} (hZ : Continuous Z)
    {v : (blocks (p1nsCst E2 As) δs h0s hmonos) 0} (hv : IsRep (A := p1nsCst E2 As) Z v) :
    v ∈ sectionSpace (p1nsCst E2 As) δs h0s hmonos := by
  rw [sectionSpace_eq_of_nodes_empty continuous_const rfl _ δs h0s hmonos]
  refine ⟨Z, fun x => ?_, fun x y hxy => (notMem_empty _ hxy).elim, hv⟩
  refine (hZ.continuousAt (x := x)).congr (Eventually.of_forall fun y => ?_)
  exact (tangentCoordChange_self (mem_extChartAt_source (0 : E2))).symm

/-- The representatives of a continuous tangent field lie in the section space of `sphere3`. -/
lemma p1nfi_mem_secSpaceT {F : S2 → E2} (hF : IsContSection (X := sphere3) ncMU F)
    {v : (blocks As δs h0s hmonos) 0} (hv : IsRep (A := As) F v) :
    v ∈ sectionSpace As δs h0s hmonos := by
  rw [sectionSpace_eq_of_nodes_empty contMDiff_ncMU.continuous rfl _ δs h0s hmonos]
  exact ⟨F, hF, fun x y hxy => (notMem_empty _ hxy).elim, hv⟩

/-- `θ Γ_{e₂ → ·} ζ ⊔ ζ` is `p1neSec` of the identity. -/
lemma p1nfi_zinv_eq (ζ : Section E2 twoSpheres) :
    p1neSec id ζ = p1nseZinv p1neTh ζ := by
  funext x
  rcases x with y | y
  · rw [p1neSec_inl, p1neFarT, id, p1NLocInv_self, smul_zero, zero_add]
    rfl
  · rw [p1neSec_inr]
    rfl

/-- **`θ Γ_{e₂ → ·} ζ ⊔ ζ` lies in `E_{u₀}`** for `ζ` continuous and matching. -/
theorem p1nfi_zinv_mem {ζ : Section E2 twoSpheres} (hζ : Continuous ζ)
    (hm : IsMatchingSection twoSpheres ζ) {v : (blocks A δ h0 hmono) 0}
    (hv : IsRep (A := p1NAtlas A hA) (p1nseZinv p1neTh ζ) v) : v ∈ p1NEu hA δ h0 hmono := by
  have hmar : ∀ y : S2, id y ∈ p1NLocImg y := fun y => by
    convert p1NLocEx_mem_img y 0 using 1
    exact (p1NLocEx_zero y).symm
  refine (mem_p1NEu_iff hA δ h0 hmono).2 ⟨_, isContSection_p1neSec continuous_id hmar hζ,
    p1neSec_matching hm, ?_, p1neSec_pt1 ζ rfl⟩
  rw [p1nfi_zinv_eq]
  exact hv

/-- The hypotheses on the neck family (the conclusion of `p1nse_exists_neckFam`, `θ = p1neTh`). -/
def P1nfiNeckRep (B : Set ℂ)
    (Γ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
      (blocks (p1NAtlas A hA) δ h0 hmono)) : Prop :=
  ∀ a ∈ B, ∀ (Z : S2 → E2) (v : (blocks (p1nsCst E2 As) δs h0s hmonos) 0),
    IsRep (A := p1nsCst E2 As) Z v → Continuous Z →
      IsRep (A := p1NAtlas A hA) (p1nseZinv p1neTh (t4mEta stdCutoff a Z)) (Γ a 0 v) ∧
      SaK A δ h0 hmono isCutoff_stdCutoff a (Γ a 0 v) ∧
      Continuous (t4mEta stdCutoff a Z) ∧
      IsMatchingSection twoSpheres (t4mEta stdCutoff a Z) ∧
      nodeSec_G stdCutoff a (t4mEta stdCutoff a Z) = Z

variable {B : Set ℂ}
  {Γ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos) (blocks (p1NAtlas A hA) δ h0 hmono)}

lemma p1nfiNk_mem (hΓ : P1nfiNeckRep hA δ h0 hmono As B Γ) {a : ℂ} (ha : a ∈ B)
    (x : (blocks (p1nsCst E2 As) δs h0s hmonos) 0) :
    ((Γ a).comp (p1nfiPZ As)) 0 x ∈ p1NEu hA δ h0 hmono := by
  obtain ⟨Z, hZ, hr⟩ := p1nfi_secSpace_rep As (p1nfiPZ_mem As x)
  obtain ⟨hrep, -, hc, hm, -⟩ := hΓ a ha Z _ hr hZ
  exact p1nfi_zinv_mem hA δ h0 hmono hc hm hrep

variable (Γ) in
/-- **The neck family into `E_{u₀}`**: `Γ(a) ∘ P`, `P` the projection onto the section space. -/
def p1nfiNk (a : ℂ) :
    ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos) (p1NEuSc hA δ h0 hmono hD) :=
  famCodRestrict (p1n_isScSubspace_Eu hA δ h0 hmono hD) (fun a => (Γ a).comp (p1nfiPZ As)) a

/-- **On the representatives of a continuous map the family is `Γ(a)`.** -/
lemma p1nfiNk_coe (hΓ : P1nfiNeckRep hA δ h0 hmono As B Γ) {a : ℂ} (ha : a ∈ B) {Z : S2 → E2}
    (hZ : Continuous Z) {v : (blocks (p1nsCst E2 As) δs h0s hmonos) 0}
    (hv : IsRep (A := p1nsCst E2 As) Z v) :
    (p1nfiNk hA δ h0 hmono hD As Γ a 0 v).1 = Γ a 0 v := by
  refine (famCodRestrict_apply (p1n_isScSubspace_Eu hA δ h0 hmono hD)
    (T := fun a => (Γ a).comp (p1nfiPZ As)) (a := a) (p1nfiNk_mem hA δ h0 hmono As hΓ ha) 0
    v).trans ?_
  change Γ a 0 (p1nfiPZ As 0 v) = _
  rw [p1nfiPZ_fix As (p1nfi_mem_secSpace As hZ hv)]

/-- **The neck family into `E_{u₀}` is in the class `IsScFam n`.** -/
theorem isScFam_p1nfiNk (hB : IsOpen B) (hΓ : P1nfiNeckRep hA δ h0 hmono As B Γ)
    (hΓf : ∀ n, IsScFam n ℂ (blocks (p1nsCst E2 As) δs h0s hmonos)
      (blocks (p1NAtlas A hA) δ h0 hmono) B Γ) (n : ℕ) :
    IsScFam n ℂ (blocks (p1nsCst E2 As) δs h0s hmonos) (p1NEuSc hA δ h0 hmono hD) B
      (p1nfiNk hA δ h0 hmono hD As Γ) :=
  IsScFam.codRestrict (p1n_isScSubspace_Eu hA δ h0 hmono hD) hB
    (fun _ ha x => p1nfiNk_mem hA δ h0 hmono As hΓ ha x)
    (IsScFam.comp hB (hΓf n) (isScFam_const n B (p1nfiPZ As)))

end NeckOp

end GWMemoir
