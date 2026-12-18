import GWMemoir.P1TSmInv3

/-!
# The inverse chart map `Ψ_sm → T`: sc-operators with values in `E_c`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 68) and
Lemma 3.17 (pp. 72–74), for the inverse of the chart map `τ : T → Ψ_sm` of `GWMemoir.P1TSmTo1`.

The chart `T` at `D₁₂₃` has the space `E_c = {η | η(inl e₀) = 0, η(inl e₁) = 0}` (the
stabilization points of the tree chart `C`; `p1nb_D123`).  The vector of the inverse must lie
in `E_c` for all inputs, so (as for `E_{u₀}` in `GWMemoir.P1NSmInv19`):

* `P1TripEc C`: a vector of `E_{u₀}` whose section vanishes at `inl e₀` lies in `E_c` (the
  converse of `P1TripObjE0`); **`p1tv_ec_witness`**: it holds, with all the other hypotheses on
  the tree chart, for the chart of `p1nb_D123`;
* the far part on the section space of `sphere3`, after the sc-projection
  `x ↦ x - R(x(e₀), x(e₁))` onto the sections vanishing at `e₀` and `e₁` (`p1tvK01`): an
  sc-operator **`p1tvFar`** into `E_c`, equal to `p1nseFar` on sections vanishing at `e₀`, `e₁`
  (`p1tvFar_coe`);
* the neck family `Γ(a)` precomposed with the projection `p1nfiPZ` takes values in `E_c`
  (`θ = cut(3/5, 4/5)` vanishes at `e₀`); **`p1tvNk`**, in the class `IsScFam n`
  (`isScFam_p1tvNk`), equal to `Γ(a)` on the representatives of continuous maps (`p1tvNk_coe`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. `E_c` from the value at `inl e₀` -/

section Ec

variable (C : NTChart sphTree2 ntCentre2)

/-- **`E_c` contains the vectors of `E_{u₀}` whose section vanishes at `inl e₀`** (the converse
of `P1TripObjE0`). -/
def P1TripEc : Prop :=
  ∀ v, v ∈ p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono →
    (∃ η : Section E2 twoSpheres, IsContSection p1NFold η ∧
      IsRep (A := p1NAtlas (ntA2 C) (p1nb_isStdNeck C)) (δ := C.δ) (h0 := C.h0)
        (hmono := C.hmono) η v ∧ η (Sum.inl (pt 0)) = 0) → v ∈ ntEu C

/-- **Witness for `P1TripEc`**: the tree chart of `p1nb_D123` satisfies `P1NBLe`, `s₀ = 1`,
`P1TripObjE0` and `P1TripEc`, and for every centre `c` and cut-off `β` there is a radius `r > 0`
with `P1NFRad` and `P1NSGSig p1nsgD` (the hypotheses of the chart `T`). -/
theorem p1tv_ec_witness :
    ∃ (C : NTChart sphTree2 ntCentre2) (_ : P1NBLe C) (_ : ∀ j, (ntA2 C).s0 j = 1)
      (_ : P1TripObjE0 C), P1TripEc C ∧
      ∀ (c : p1Conf3), ∃ r, 0 < r ∧
        P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r ∧
        P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r := by
  obtain ⟨C, h1, -, -, -, -, -, hle, hiff, -, -⟩ := p1nb_D123
  have hE : P1TripObjE0 C := fun v hv => ((hiff v).1 hv).2
  refine ⟨C, hle, h1, hE, fun v hv hη => (hiff v).2 ⟨hv, hη⟩, fun c => ?_⟩
  obtain ⟨r, hR, hS⟩ := p1trip_exists_rad (p1nb_isStdNeck C) C.δ C.h0 C.hmono
    (p1nb_dense C) (fun j => (h1 j).ge) C.hδ0 (C.hδ 0) c
  exact ⟨r, hR.pos, hR.rad, hS⟩

end Ec

/-! ## 2. The far part into `E_c` -/

lemma p1nsHt_pt0 : p1nsHt (pt 0) = 0 := by
  rw [p1nsHt_eq]
  simp [pt]

/-- `θ = cut(3/5, 4/5)` vanishes at `e₀`. -/
lemma p1tv_th_pt0 : p1neTh (pt 0) = 0 :=
  p1nsCut_eq_zero (by norm_num) (by rw [p1nsHt_pt0]; norm_num)

section FarOp

variable (C : NTChart sphTree2 ntCentre2) (hEc : P1TripEc C) (h1 : ∀ j, (ntA2 C).s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)

/-- The evaluation at `e₀` and `e₁` on the section space of `sphere3`. -/
def p1tvE01 : (s2SecSc hAs δs h0s hmonos) 0 →L[ℝ] E2 × E2 :=
  (p1H0Ev hAs δs h0s hmonos (pt 0)).prod (p1H0Ev hAs δs h0s hmonos (pt 1))

/-- The values `(c₀, c₁, 0)` at `(e₀, e₁, e₂)`. -/
def p1tvL01 : E2 × E2 →L[ℝ] (Fin 3 → E2) :=
  (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => E2) 0).comp (ContinuousLinearMap.fst ℝ E2 E2) +
    (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => E2) 1).comp (ContinuousLinearMap.snd ℝ E2 E2)

/-- A right inverse of the evaluation at `e₀`, `e₁`, with smooth values. -/
def p1tvR01 : E2 × E2 →L[ℝ] (s2SecSc hAs δs h0s hmonos) 0 :=
  (p1H0R hAs δs h0s hmonos).comp p1tvL01

lemma p1tvR01_smooth (c : E2 × E2) :
    p1tvR01 hAs δs h0s hmonos c ∈ (s2SecSc hAs δs h0s hmonos).smooth :=
  p1H0R_mem_smooth hAs δs h0s hmonos _

lemma p1tv_E01_R01 (c : E2 × E2) :
    p1tvE01 hAs δs h0s hmonos (p1tvR01 hAs δs h0s hmonos c) = c := by
  have h := p1H0EvL_R hAs δs h0s hmonos (p1tvL01 c)
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  refine Prod.ext ?_ ?_
  · change p1H0EvL hAs δs h0s hmonos (p1tvR01 hAs δs h0s hmonos c) 0 = c.1
    rw [show p1tvR01 hAs δs h0s hmonos c = p1H0R hAs δs h0s hmonos (p1tvL01 c) from rfl, h0]
    simp [p1tvL01]
  · change p1H0EvL hAs δs h0s hmonos (p1tvR01 hAs δs h0s hmonos c) 1 = c.2
    rw [show p1tvR01 hAs δs h0s hmonos c = p1H0R hAs δs h0s hmonos (p1tvL01 c) from rfl, h1]
    simp [p1tvL01]

/-- **The sc-projection onto the sections vanishing at `e₀` and `e₁`**:
`x ↦ x - R(x(e₀), x(e₁))`. -/
def p1tvK01 : ScOperator (s2SecSc hAs δs h0s hmonos)
    ((s2SecSc hAs δs h0s hmonos).ofSubspace
      (p1h0_isScSubspace_ker _ (p1tvE01 hAs δs h0s hmonos))) :=
  scKerProj (p1tvR01_smooth hAs δs h0s hmonos) (p1tv_E01_R01 hAs δs h0s hmonos)

/-- The far part on the section space, after the projection `p1tvK01`. -/
def p1tvFarB : ScOperator (s2SecSc hAs δs h0s hmonos)
    (blocks (p1NAtlas (ntA2 C) (p1nb_isStdNeck C)) C.δ C.h0 C.hmono) :=
  (p1nseFar (p1nb_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos).comp
    ((ScBanach.IsScSubspace.inclOp (ncM_sectionsDense δs h0s hmonos As hAs)).comp
      ((ScBanach.IsScSubspace.inclOp
        (p1h0_isScSubspace_ker _ (p1tvE01 hAs δs h0s hmonos))).comp
        (p1tvK01 hAs δs h0s hmonos)))

lemma p1tvFarB_apply (x : (s2SecSc hAs δs h0s hmonos) 0) :
    p1tvFarB C hAs δs h0s hmonos 0 x =
      p1nseFar (p1nb_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos 0
        (x - p1tvR01 hAs δs h0s hmonos (p1tvE01 hAs δs h0s hmonos x)).1 := by
  change p1nseFar (p1nb_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos 0
    ((p1tvK01 hAs δs h0s hmonos 0 x).1).1 = _
  rw [p1tvK01, scKerProj_zero_coe]

include hEc h1 in
/-- **The values of `p1tvFarB` lie in `E_c`.** -/
theorem p1tvFarB_mem (x : (s2SecSc hAs δs h0s hmonos) 0) :
    p1tvFarB C hAs δs h0s hmonos 0 x ∈ ntEu C := by
  rw [p1tvFarB_apply]
  set y := x - p1tvR01 hAs δs h0s hmonos (p1tvE01 hAs δs h0s hmonos x) with hy
  obtain ⟨hc, hr⟩ := p1H0Sec_spec hAs δs h0s hmonos y
  have hy01 : p1tvE01 hAs δs h0s hmonos y = 0 := by
    rw [hy, map_sub, p1tv_E01_R01, sub_self]
  have hy0 : p1H0Sec hAs δs h0s hmonos y (pt 0) = 0 := congrArg Prod.fst hy01
  have hy1 : p1H0Sec hAs δs h0s hmonos y (pt 1) = 0 := congrArg Prod.snd hy01
  have hEu := p1nfi_far_mem (p1nb_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos h1 hc hy1 hr
  have hφc : Continuous (fun y : S2 => p1nsPhi y) := p1nsPhi.contMDiff.continuous
  refine hEc _ hEu ⟨p1nseF0 (fun y' => p1nsPhi y' • p1H0Sec hAs δs h0s hmonos y y'),
    p1nfi_isCont_F0 (p1nfi_isCont_smul hφc hc),
    p1nfi_far_isRep (p1nb_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos h1 hr, ?_⟩
  change p1nsPhi (pt 0) • p1H0Sec hAs δs h0s hmonos y (pt 0) = 0
  rw [hy0, smul_zero]

/-- **The far part as an sc-operator into `E_c`.** -/
def p1tvFar : ScOperator (s2SecSc hAs δs h0s hmonos) (ntEuSc C) :=
  scCodRestrict (nt_isScSubspace_Eu C) (p1tvFarB C hAs δs h0s hmonos)
    (p1tvFarB_mem C hEc h1 hAs δs h0s hmonos)

/-- **On a section vanishing at `e₀` and `e₁` the operator is the far part.** -/
lemma p1tvFar_coe {x : (s2SecSc hAs δs h0s hmonos) 0}
    (hx0 : p1H0Sec hAs δs h0s hmonos x (pt 0) = 0)
    (hx1 : p1H0Sec hAs δs h0s hmonos x (pt 1) = 0) :
    (p1tvFar C hEc h1 hAs δs h0s hmonos 0 x).1 =
      p1nseFar (p1nb_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos 0 x.1 := by
  change p1tvFarB C hAs δs h0s hmonos 0 x = _
  rw [p1tvFarB_apply]
  have e : p1tvE01 hAs δs h0s hmonos x = 0 := Prod.ext hx0 hx1
  rw [e, map_zero, sub_zero]

end FarOp

/-! ## 3. The neck family into `E_c` -/

section NeckOp

variable (C : NTChart sphTree2 ntCentre2) (hEc : P1TripEc C)
  (As : SectionAtlas (E := E2) sphere3 ncMU) {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {B : Set ℂ}
  {Γ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
    (blocks (p1NAtlas (ntA2 C) (p1nb_isStdNeck C)) C.δ C.h0 C.hmono)}

include hEc in
lemma p1tvNk_mem (hΓ : P1nfiNeckRep (p1nb_isStdNeck C) C.δ C.h0 C.hmono As B Γ) {a : ℂ}
    (ha : a ∈ B) (x : (blocks (p1nsCst E2 As) δs h0s hmonos) 0) :
    ((Γ a).comp (p1nfiPZ As)) 0 x ∈ ntEu C := by
  obtain ⟨Z, hZ, hr⟩ := p1nfi_secSpace_rep As (p1nfiPZ_mem As x)
  obtain ⟨hrep, -, hc, hm, -⟩ := hΓ a ha Z _ hr hZ
  have hEu := p1nfi_zinv_mem (p1nb_isStdNeck C) C.δ C.h0 C.hmono hc hm hrep
  have hmar : ∀ y : S2, id y ∈ p1NLocImg y := fun y => by
    convert p1NLocEx_mem_img y 0 using 1
    exact (p1NLocEx_zero y).symm
  have hcs : IsContSection p1NFold (p1nseZinv p1neTh (t4mEta stdCutoff a Z)) := by
    rw [← p1nfi_zinv_eq]
    exact isContSection_p1neSec continuous_id hmar hc
  refine hEc _ hEu ⟨_, hcs, hrep, ?_⟩
  change p1neTh (pt 0) • _ = 0
  rw [p1tv_th_pt0, zero_smul]

variable (Γ) in
/-- **The neck family into `E_c`**: `Γ(a) ∘ P`, `P` the projection onto the section space. -/
def p1tvNk (a : ℂ) : ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos) (ntEuSc C) :=
  famCodRestrict (nt_isScSubspace_Eu C) (fun a => (Γ a).comp (p1nfiPZ As)) a

include hEc in
/-- **On the representatives of a continuous map the family is `Γ(a)`.** -/
lemma p1tvNk_coe (hΓ : P1nfiNeckRep (p1nb_isStdNeck C) C.δ C.h0 C.hmono As B Γ) {a : ℂ}
    (ha : a ∈ B) {Z : S2 → E2} (hZ : Continuous Z)
    {v : (blocks (p1nsCst E2 As) δs h0s hmonos) 0} (hv : IsRep (A := p1nsCst E2 As) Z v) :
    (p1tvNk C As Γ a 0 v).1 = Γ a 0 v := by
  refine (famCodRestrict_apply (nt_isScSubspace_Eu C)
    (T := fun a => (Γ a).comp (p1nfiPZ As)) (a := a) (p1tvNk_mem C hEc As hΓ ha) 0 v).trans ?_
  change Γ a 0 (p1nfiPZ As 0 v) = _
  rw [p1nfiPZ_fix As (p1nfi_mem_secSpace As hZ hv)]

include hEc in
/-- **The neck family into `E_c` is in the class `IsScFam n`.** -/
theorem isScFam_p1tvNk (hB : IsOpen B)
    (hΓ : P1nfiNeckRep (p1nb_isStdNeck C) C.δ C.h0 C.hmono As B Γ)
    (hΓf : ∀ n, IsScFam n ℂ (blocks (p1nsCst E2 As) δs h0s hmonos)
      (blocks (p1NAtlas (ntA2 C) (p1nb_isStdNeck C)) C.δ C.h0 C.hmono) B Γ) (n : ℕ) :
    IsScFam n ℂ (blocks (p1nsCst E2 As) δs h0s hmonos) (ntEuSc C) B (p1tvNk C As Γ) :=
  IsScFam.codRestrict (nt_isScSubspace_Eu C) hB
    (fun _ ha x => p1tvNk_mem C hEc As hΓ ha x)
    (IsScFam.comp hB (hΓf n) (isScFam_const n B (p1nfiPZ As)))

end NeckOp

end GWMemoir
