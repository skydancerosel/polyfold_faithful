import GWMemoir.P1Ori24
import GWMemoir.P1Ori23

/-!
# The complex linear operators `D f_id(0) ∘ C_ξ` of the smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: the linearizations of `∂̄_J` are complex linear up to an sc⁺-operator) and Proposition
4.23 (1) (p. 118), for the smooth chart `Conf₃ × (H₀ ∩ B_r)` of `Z_{0,3}(ℙ¹, [ℙ¹])`.

At a smooth section `ξ` of `TS²` with `‖ξ‖ < s2EtaRad`, the linearization of the section is
`D_Z ∘ C_ξ + (sc⁺)`, with `C_ξ(y) = Γ(ex ξ(y), y)⁻¹ ∘ D ex(ξ(y))` (`GWMemoir.s2MIso`).  Since the
transport `Γ` is complex linear, `C_ξ⁻¹ j C_ξ` is the complex structure of `u*TS²`,
`u = ex ∘ ξ`, read by `D ex`.  Here:

* `p1okC`: `C_ξ` as an sc-isomorphism, for a smooth point `ξ`; `p1okC_isRep`; `p1okC_H0`,
  `p1okC_symm_H0`: `C_ξ^{±1}` preserve the sections vanishing at the marked points;
  `p1okC_zero`: `C₀ = 1`;
* **`p1okC_scPlus`**: `D f_id(ξ) = D f_id(0) ∘ C_ξ + (sc⁺)`;
* `p1okMT q`: `j` on `(T S²)³` in the chart at `q ∈ Conf₃`; `p1okJH`: `C_ξ⁻¹ j C_ξ` on `H₀`;
  **`p1okJT`**: `p1okMT q ⊕ p1okJH` on the model space `ℝ⁶ ⊕ H₀`; `p1okJT_sq`;
* **`p1okDD`**: `D_ξ = D f_id(0) ∘ C_ξ ∘ P`; **`p1okDD_J`**: `D_ξ ∘ J_T = -J₀ ∘ D_ξ`, where `J₀`
  is `ζ ↦ ζ ∘ j`, that is, `D_ξ` is complex linear for `J_T` and `ζ ↦ j ∘ ζ = -ζ ∘ j`;
* **`p1okDD_ker`**, **`p1okDD_onto`**: `ker D_ξ = ℝ⁶ ⊕ 0 = p1KerS`, and `D_ξ` is onto.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-- `S₂ ∘ C - S₁` as an sc⁺-operator. -/
theorem p1ok_scPlus_sub {E E' F : ScBanach} (S₁ : ScPlus E F) (S₂ : ScPlus E' F)
    (C : ScOperator E E') : ∃ S : ScPlus E F, ∀ v,
      S.toScOperator 0 v = S₂.toScOperator 0 (C 0 v) - S₁.toScOperator 0 v := by
  let T₁ : ScOperator E F.shift := S₁
  let T₂ : ScOperator E' F.shift := S₂
  let S : ScOperator E F.shift :=
    { lvl := fun m => (T₂ m).comp (C m) - T₁ m
      incl_comm := fun m x => by
        simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub, T₁.incl_comm, T₂.incl_comm,
          C.incl_comm] }
  exact ⟨S, fun v => map_sub (F.shiftIncl 0) (T₂ 0 (C 0 v)) (T₁ 0 v)⟩

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-! ## 1. The isomorphism `C_ξ` at a smooth point -/

/-- A smooth `ζ : S² → ℂ²` with `x₀` represented by `Ψ⁻¹ ζ`. -/
def p1okZe (x₀ : (s2SecSc hA δ h0 hmono) 0) (hx : x₀ ∈ (s2SecSc hA δ h0 hmono).smooth) :
    sphere3.S → C2 := (s2_smooth_rep hA δ h0 hmono x₀ hx).choose

/-- The continuous section represented by the smooth point `x₀`. -/
def p1okEt (x₀ : (s2SecSc hA δ h0 hmono) 0) (hx : x₀ ∈ (s2SecSc hA δ h0 hmono).smooth) :
    Section E2 sphere3 := fun y => s2PsiInv y (p1okZe hA δ h0 hmono x₀ hx y)

variable {x₀ : (s2SecSc hA δ h0 hmono) 0} (hx : x₀ ∈ (s2SecSc hA δ h0 hmono).smooth)

theorem p1okEt_smooth (z : S2) : ContDiff ℝ ∞ (s2C z (p1okEt hA δ h0 hmono x₀ hx)) :=
  contDiff_s2C_psi (s2_smooth_rep hA δ h0 hmono x₀ hx).choose_spec.1 z

theorem p1okEt_cont : IsContSection ncMU (p1okEt hA δ h0 hmono x₀ hx) :=
  isContSection_psi (s2_smooth_rep hA δ h0 hmono x₀ hx).choose_spec.1

theorem p1okEt_isRep : IsRep (p1okEt hA δ h0 hmono x₀ hx) x₀.1 :=
  (s2_smooth_rep hA δ h0 hmono x₀ hx).choose_spec.2

variable (hn : ‖x₀.1‖ < s2EtaRad jStd A)

include hn in
theorem p1okEt_small : S2EtaSmall jStd (A := A) (p1okEt hA δ h0 hmono x₀ hx) :=
  s2_small_of_etaRad jStd (p1okEt_cont hA δ h0 hmono hx) (p1okEt_isRep hA δ h0 hmono hx) hn

/-- **`C_ξ`** at a smooth point `ξ = x₀` with `‖x₀‖ < s2EtaRad`, as an sc-isomorphism. -/
def p1okC : ScIso (s2SecSc hA δ h0 hmono) (s2SecSc hA δ h0 hmono) :=
  s2MIso hA δ h0 hmono (p1okEt_smooth hA δ h0 hmono hx) (p1okEt_small hA δ h0 hmono hx hn)

theorem p1okC_isRep {ξ : Section E2 sphere3} {v : (s2SecSc hA δ h0 hmono) 0}
    (hr : IsRep ξ v.1) :
    IsRep (fun y => s2Cg jStd (p1okEt hA δ h0 hmono x₀ hx) y (ξ y))
      (p1okC hA δ h0 hmono hx hn 0 v).1 :=
  s2MIso_isRep hA δ h0 hmono _ _ hr

theorem p1okC_mem_iff (v : (s2SecSc hA δ h0 hmono) 0) :
    p1okC hA δ h0 hmono hx hn 0 v ∈ p1H0Sub hA δ h0 hmono ↔ v ∈ p1H0Sub hA δ h0 hmono := by
  obtain ⟨ξ, hc, hr⟩ := s2_exists_rep hA δ h0 hmono v
  have hs := p1okEt_small hA δ h0 hmono hx hn
  rw [mem_p1H0Sub_iff hA δ h0 hmono hc hr, mem_p1H0Sub_iff hA δ h0 hmono
    (s2_isCont_Cg (p1okEt_smooth hA δ h0 hmono hx) hs hc) (p1okC_isRep hA δ h0 hmono hx hn hr)]
  refine forall_congr' fun i => ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  rw [← s2_inv_apply (isUnit_s2Cg hs (pt i)) (ξ (pt i)), h, map_zero]

theorem p1okC_H0 {v : (s2SecSc hA δ h0 hmono) 0} (hv : v ∈ p1H0Sub hA δ h0 hmono) :
    p1okC hA δ h0 hmono hx hn 0 v ∈ p1H0Sub hA δ h0 hmono :=
  (p1okC_mem_iff hA δ h0 hmono hx hn v).2 hv

theorem p1okC_symm_H0 {v : (s2SecSc hA δ h0 hmono) 0} (hv : v ∈ p1H0Sub hA δ h0 hmono) :
    (p1okC hA δ h0 hmono hx hn 0).symm v ∈ p1H0Sub hA δ h0 hmono :=
  (p1okC_mem_iff hA δ h0 hmono hx hn _).1 (by
    rw [ContinuousLinearEquiv.apply_symm_apply]; exact hv)

/-- **`D f_id(ξ) = D f_id(0) ∘ C_ξ + (sc⁺)`** at a smooth point `ξ`: the difference factors
through an sc-operator into `F¹`. -/
theorem p1okC_scPlus (hb : x₀ ∈ ball 0 (s2Rad jStd A)) :
    ∃ S : ScPlus (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono), ∀ v,
      s2DF jStd hA G δ h0 hmono (p1okC hA δ h0 hmono hx hn 0 v) =
        s2DFv jStd hA G δ h0 hmono hb v + S.toScOperator 0 v := by
  have hZ := iok_isDiscSmooth_Z jC2 (isHoloProj_projK 2)
  have hZa := iok_isAntiZ_Z jC2 (isHoloProj_projK 2)
  set C := p1okC hA δ h0 hmono hx hn with hC
  let S₁ := s2EtaSc hA G δ h0 hmono hZ hZa (p1okEt_smooth hA δ h0 hmono hx)
    (p1okEt_small hA δ h0 hmono hx hn) hb (p1okEt_cont hA δ h0 hmono hx)
    (p1okEt_isRep hA δ h0 hmono hx)
  let S₂ := s2DfSc hA G δ h0 hmono hZ hZa
  obtain ⟨S, hS⟩ := p1ok_scPlus_sub S₁ S₂ C.toScOperator
  refine ⟨S, fun v => ?_⟩
  have h1 := s2DF_eq_add hA G δ h0 hmono hZ hZa (C 0 v)
  have h2 := s2DFv_eq_add' hA G δ h0 hmono hZ hZa (p1okEt_smooth hA δ h0 hmono hx)
    (p1okEt_small hA δ h0 hmono hx hn) hb (p1okEt_cont hA δ h0 hmono hx)
    (p1okEt_isRep hA δ h0 hmono hx) v
  rw [h1, h2, hS]
  change _ = s2CR hA G δ h0 hmono hZ hZa 0 (C 0 v) + S₁.toScOperator 0 v +
    (S₂.toScOperator 0 (C 0 v) - S₁.toScOperator 0 v)
  abel

/-! ## 2. The complex structure `J_T` of the model space -/

/-- **`j` on `T_{q₀}S² × T_{q₁}S² × T_{q₂}S²`** in the charts at `q = (q₀, q₁, q₂)`. -/
def p1okMT (q : p1Conf3) : (E2 × E2 × E2) →L[ℝ] (E2 × E2 × E2) :=
  (p1ordM (p1Pt q 0)).prodMap ((p1ordM (p1Pt q 1)).prodMap (p1ordM (p1Pt q 2)))

theorem p1okMT_sq (q : p1Conf3) (u : E2 × E2 × E2) : p1okMT q (p1okMT q u) = -u :=
  Prod.ext (p1ok_M_sq _ _) (Prod.ext (p1ok_M_sq _ _) (p1ok_M_sq _ _))

/-- **`C_ξ⁻¹ j C_ξ` on the section space**. -/
def p1okJC : (s2SecSc hA δ h0 hmono) 0 →L[ℝ] (s2SecSc hA δ h0 hmono) 0 :=
  ((p1okC hA δ h0 hmono hx hn 0).symm : (s2SecSc hA δ h0 hmono) 0 →L[ℝ] _).comp
    ((p1okJs hA δ h0 hmono 0).comp
      (p1okC hA δ h0 hmono hx hn 0 : (s2SecSc hA δ h0 hmono) 0 →L[ℝ] _))

theorem p1okJC_apply (v : (s2SecSc hA δ h0 hmono) 0) :
    p1okC hA δ h0 hmono hx hn 0 (p1okJC hA δ h0 hmono hx hn v) =
      p1okJs hA δ h0 hmono 0 (p1okC hA δ h0 hmono hx hn 0 v) :=
  (p1okC hA δ h0 hmono hx hn 0).apply_symm_apply _

theorem p1okJC_sq (v : (s2SecSc hA δ h0 hmono) 0) :
    p1okJC hA δ h0 hmono hx hn (p1okJC hA δ h0 hmono hx hn v) = -v :=
  (p1okC hA δ h0 hmono hx hn 0).injective (by
    rw [p1okJC_apply, p1okJC_apply, p1okJs_sq, map_neg])

theorem p1okJC_H0 {v : (s2SecSc hA δ h0 hmono) 0} (hv : v ∈ p1H0Sub hA δ h0 hmono) :
    p1okJC hA δ h0 hmono hx hn v ∈ p1H0Sub hA δ h0 hmono :=
  p1okC_symm_H0 hA δ h0 hmono hx hn (p1okJs_H0 (p1okC_H0 hA δ h0 hmono hx hn hv))

/-- **`C_ξ⁻¹ j C_ξ` on `H₀`.** -/
def p1okJH : (p1H0 hA δ h0 hmono) 0 →L[ℝ] (p1H0 hA δ h0 hmono) 0 :=
  ((p1okJC hA δ h0 hmono hx hn).comp
    ((s2SecSc hA δ h0 hmono).levelSub (p1H0Sub hA δ h0 hmono) 0).subtypeL).codRestrict
      ((s2SecSc hA δ h0 hmono).levelSub (p1H0Sub hA δ h0 hmono) 0)
      fun w => p1okJC_H0 hA δ h0 hmono hx hn w.2

/-- **The complex structure `J_T = j ⊕ C_ξ⁻¹ j C_ξ` of the model space `ℝ⁶ ⊕ H₀`** of the
product chart at `q`, at a point with second coordinate `ξ`. -/
def p1okJT (q : p1Conf3) : (p1SmX hA δ h0 hmono) 0 →L[ℝ] (p1SmX hA δ h0 hmono) 0 :=
  (p1okMT q).prodMap (p1okJH hA δ h0 hmono hx hn)

theorem p1okJT_sq (q : p1Conf3) (v : (p1SmX hA δ h0 hmono) 0) :
    p1okJT hA δ h0 hmono hx hn q (p1okJT hA δ h0 hmono hx hn q v) = -v :=
  Prod.ext (p1okMT_sq q v.1) (Subtype.ext (p1okJC_sq hA δ h0 hmono hx hn v.2.1))

theorem p1okJT_P (q : p1Conf3) (v : (p1SmX hA δ h0 hmono) 0) :
    p1SmP hA δ h0 hmono 0 (p1okJT hA δ h0 hmono hx hn q v) =
      p1okJC hA δ h0 hmono hx hn (p1SmP hA δ h0 hmono 0 v) := rfl

/-! ## 3. The operators `D_ξ` -/

/-- **`D_ξ = D f_id(0) ∘ C_ξ ∘ P`** on `ℝ⁶ ⊕ H₀`. -/
def p1okDD : (p1SmX hA δ h0 hmono) 0 →L[ℝ] (s2FibSc jStd hA δ h0 hmono) 0 :=
  (s2DF jStd hA G δ h0 hmono).comp
    ((p1okC hA δ h0 hmono hx hn 0 : (s2SecSc hA δ h0 hmono) 0 →L[ℝ] _).comp
      (p1SmP hA δ h0 hmono 0))

theorem p1okDD_apply (v : (p1SmX hA δ h0 hmono) 0) :
    p1okDD hA G δ h0 hmono hx hn v =
      s2DF jStd hA G δ h0 hmono (p1okC hA δ h0 hmono hx hn 0 (p1SmP hA δ h0 hmono 0 v)) := rfl

/-- **`D_ξ` is complex linear**: `D_ξ ∘ J_T = -J₀ ∘ D_ξ`, `-J₀ ζ = -ζ ∘ j = j ∘ ζ`. -/
theorem p1okDD_J (q : p1Conf3) (v : (p1SmX hA δ h0 hmono) 0) :
    p1okDD hA G δ h0 hmono hx hn (p1okJT hA δ h0 hmono hx hn q v) =
      -p1ordJF δ h0 hmono hA (p1okDD hA G δ h0 hmono hx hn v) := by
  rw [p1okDD_apply, p1okJT_P, p1okJC_apply, p1okD_J, p1okDD_apply]

theorem p1okDD_eq_zero_iff (v : (p1SmX hA δ h0 hmono) 0) :
    p1okDD hA G δ h0 hmono hx hn v = 0 ↔ v.2 = 0 := by
  constructor
  · intro h
    have h1 := p1_kerH0 hA G δ h0 hmono _
      (p1okC_H0 hA δ h0 hmono hx hn (v := p1SmP hA δ h0 hmono 0 v) v.2.2)
      (by rw [p1D_zero_eq]; exact h)
    exact Subtype.ext ((p1okC hA δ h0 hmono hx hn 0).map_eq_zero_iff.1 h1)
  · intro h
    have h1 : p1SmP hA δ h0 hmono 0 v = 0 := congrArg Subtype.val h
    rw [p1okDD_apply, h1, map_zero, map_zero]

/-- **`ker D_ξ = ker S = ℝ⁶ ⊕ 0`**, for every `ξ`. -/
theorem p1okDD_ker : LinearMap.ker (p1okDD hA G δ h0 hmono hx hn :
    (p1SmX hA δ h0 hmono) 0 →ₗ[ℝ] (s2FibSc jStd hA δ h0 hmono) 0) = p1KerS hA G δ h0 hmono := by
  ext v
  rw [p1_mem_kerS_iff]
  exact p1okDD_eq_zero_iff hA G δ h0 hmono hx hn v

/-- **`D_ξ` is onto** (`0 < δ₀`). -/
theorem p1okDD_onto (hδ : 0 < δ 0) : Surjective (p1okDD hA G δ h0 hmono hx hn) := by
  intro w
  obtain ⟨hs, -, hc⟩ := p1D_onto hA G δ h0 hmono hδ
  obtain ⟨u, hu⟩ := hs w
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
    (show u ∈ _ ⊔ _ by rw [hc.sup_eq_top]; exact Submodule.mem_top)
  refine ⟨(0, ⟨(p1okC hA δ h0 hmono hx hn 0).symm b, p1okC_symm_H0 hA δ h0 hmono hx hn hb⟩), ?_⟩
  have e : p1okC hA δ h0 hmono hx hn 0 ((p1okC hA δ h0 hmono hx hn 0).symm b) = b :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  refine (congrArg (s2DF jStd hA G δ h0 hmono) e).trans ?_
  rw [← p1D_zero_eq, ← hu, ← hab, map_add]
  rw [show p1D hA G δ h0 hmono 0 a = 0 from ha, zero_add]

/-! ## 4. The point `ξ = 0` -/

theorem p1okEt_eq : p1okEt hA δ h0 hmono x₀ hx = p1H0Sec hA δ h0 hmono x₀ :=
  (p1H0Sec_eq hA δ h0 hmono (p1okEt_cont hA δ h0 hmono hx) (p1okEt_isRep hA δ h0 hmono hx)).symm

/-- `C₀ = 1`. -/
theorem p1okC_zero (hx0 : x₀ = 0) (v : (s2SecSc hA δ h0 hmono) 0) :
    p1okC hA δ h0 hmono hx hn 0 v = v := by
  subst hx0
  obtain ⟨ξ, hc, hr⟩ := s2_exists_rep hA δ h0 hmono v
  have h2 : p1okEt hA δ h0 hmono 0 hx = 0 := by
    have h := p1H0Sec_smul hA δ h0 hmono 0 0
    rw [zero_smul, zero_smul] at h
    exact (p1okEt_eq hA δ h0 hmono hx).trans h
  have h := p1okC_isRep hA δ h0 hmono hx hn hr
  have e : (fun y => s2Cg jStd (p1okEt hA δ h0 hmono 0 hx) y (ξ y)) = ξ := funext fun y => by
    rw [h2]
    change (Ring.inverse (ncM_localAddition.transport jStd y 0) ∘L ncM_localAddition.dex y 0)
      (ξ y) = ξ y
    rw [ncM_localAddition.transport_zero, show ncM_localAddition.dex y 0 =
      ContinuousLinearMap.id ℝ E2 from ncM_localAddition.deriv_zero y]
    exact congrArg (fun L : E2 →L[ℝ] E2 => L (ξ y)) (Ring.inverse_one (E2 →L[ℝ] E2))
  exact Subtype.ext (p1k_isRep_unique (cast (congrArg (fun s : Section E2 sphere3 =>
    IsRep s (p1okC hA δ h0 hmono hx hn 0 v).1) e) h) hr)

/-- **`D₀ = S`**: at `ξ = 0` the operator `D_ξ` is the linearization `S` of the section. -/
theorem p1okDD_zero (hx0 : x₀ = 0) :
    p1okDD hA G δ h0 hmono hx hn = p1S hA G δ h0 hmono 0 :=
  ContinuousLinearMap.ext fun v => by
    rw [p1okDD_apply, p1okC_zero hA δ h0 hmono hx hn hx0, ← p1D_zero_eq]
    rfl

end GWMemoir
