import GWMemoir.P1Ori13

/-!
# The complex structure of the fibre of the smooth chart, and the transitions of the family with
the smooth chart alone as data

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.3 (p. 7: the fibre
`W_u` of `(0,1)`-forms `ξ(z) : T_z S → T_{u(z)} Q` with `J(u) ξ = -ξ j`), Proposition 3.39 and
Theorem 1.11 = Theorem 4.6 (p. 101: the natural orientation), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The hypothesis `P1TransCx` of `memoir_theorem_1_12_p1_main3` (`GWMemoir.P1Ori13`) asks for complex
structures `J_i(x)` on the fibres `L_i(x)` commuting with the transitions.  The fibres of `W` are
complex vector spaces: `ξ ↦ ξ ∘ j` (`= -J(u) ξ` on anti-linear forms) maps anti-linear forms to
anti-linear forms and squares to `-1`.  This file constructs it on the fibre `F₀` of the smooth
chart (the forms along `u = id : S² → S²`, read in the disc blocks of an atlas of `sphere3`):
in the disc chart at `z` the structure `j` of `S²` is a constant matrix `M_z`
(`S2DegLin.s2J_rot_const`), so `ξ ∘ j` is represented by the block operator
`(J₀ v)_{i,d,k} = ∑_{d'} (M_{z_i} e_d)_{d'} v_{i,d',k}` (`p1ord_isFormRep_j`).

On the family with the smooth chart alone the coordinates of `P1GBCoords` (the identity of `F₀`)
give the cocycle `p1ordTnil` (`T_{sm,sm}(x, y) = 1`), with `P1ordTrans` (`p1ordTnil_trans`),
`P1TransCx` for `J₀` (`p1ordTnil_cx`) and the orientation input `p1ordT.P1OriModel`
(`p1ordT.p1oriModel_nil`): the hypotheses on the transitions and the orientation of
`memoir_theorem_1_12_p1_main3` can be met together (`p1ord_nil_witness`).

## Main results

* `p1ordJ0`: the block operator; **`p1ord_isFormRep_j`** (it represents `ξ ∘ j`),
  `p1ord_isAntiOff_j`, `p1ordJ0_mem`, **`p1ordJ0_sq`** (`J₀² = -1` on the fibre);
* `p1ordJF`, `p1ordJW`, `p1ordJL`: the complex structure on level `0` of `s2FibSc`, on
  `F₀ = p1gbFsm D` and on the fibres `L_sm(x) = ⊤`, with `p1ordJF_sq`, `p1ordJW_sq`,
  `p1ordJL_sq`;
* `p1ordTnil`, **`p1ordTnil_trans`**, **`p1ordTnil_cx`**, **`p1ord_nil_witness`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. `ξ ↦ ξ ∘ j` on the fibre blocks -/

section Blocks

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- `j` read in the chart of `S²` at `z` (a constant matrix, `S2DegLin.s2J_rot_const`). -/
def p1ordM (z : S2) : E2 →L[ℝ] E2 := s2J jStd z 0

variable (A) in
/-- The coefficients `(M_{z_i} e_d)_{d'}` of `j` in the disc chart `i`. -/
def p1ordC (i : Fin A.nd) (d d' : Fin 2) : ℝ := p1ordM (A.center i) (EuclideanSpace.single d 1) d'

/-- **`ξ ↦ ξ ∘ j` on the fibre blocks**: `(J₀ v)_{i,d,k} = ∑_{d'} (M_{z_i} e_d)_{d'} v_{i,d',k}`
on the disc blocks, `0` on the neck blocks. -/
def p1ordJ0 : (fibreBlocks A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 :=
  (ContinuousLinearMap.pi fun o : Ix A =>
    p1ordC A o.1 o.2.1 0 •
        (ContinuousLinearMap.proj ((o.1, 0, o.2.2) : Ix A)).comp
          (ContinuousLinearMap.fst ℝ _ _) +
      p1ordC A o.1 o.2.1 1 •
        (ContinuousLinearMap.proj ((o.1, 1, o.2.2) : Ix A)).comp
          (ContinuousLinearMap.fst ℝ _ _)).prod 0

theorem p1ordJ0_disc (v : (fibreBlocks A δ h0 hmono) 0) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) :
    fDiscBlock (p1ordJ0 δ h0 hmono v) i d k =
      p1ordC A i d 0 • fDiscBlock v i 0 k + p1ordC A i d 1 • fDiscBlock v i 1 k := rfl

/-- `j` read in the chart at `z` is `M_z` at every point of the chart domain. -/
theorem p1ord_qJMat_eq {z y : S2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) :
    qJMat jStd z y = p1ordM z := by
  obtain ⟨b, -, hb⟩ := S2DegLin.s2J_rot_const z
  have e : qJMat jStd z y = s2J jStd z (extChartAt 𝓘(ℝ, E2) z y) := by
    rw [s2J, (extChartAt 𝓘(ℝ, E2) z).left_inv hy]
  rw [e, p1ordM, hb, hb]

/-- **`ξ ∘ j` read in the chart at `z`** is `ξ` read in the chart composed with `M_z`. -/
theorem p1ord_formAt_j (ξ : Form E2 sphere3) {z y : S2}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) :
    formAt ncMU z (fun y => (ξ y).comp (sphere3.j.J y)) y =
      (formAt ncMU z ξ y).comp (p1ordM z) := by
  rw [← p1ord_qJMat_eq hy]
  ext1 w
  simp only [formAt, qJMat, ContinuousLinearMap.comp_apply]
  congr 2
  have h := tangentCoordChange_comp (I := 𝓘(ℝ, E2)) (w := y) (x := z) (y := y) (z := y)
    (v := jStd.J y (tangentCoordChange 𝓘(ℝ, E2) z y y w))
    ⟨⟨mem_extChartAt_source _, hy⟩, mem_extChartAt_source _⟩
  exact (h.trans (tangentCoordChange_self (mem_extChartAt_source _))).symm

theorem p1ord_vec (w : E2) :
    w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

/-- **`J₀` represents `ξ ∘ j`.** -/
theorem p1ord_isFormRep_j {ξ : Form E2 sphere3} {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : IsFormRep ξ v) :
    IsFormRep (fun y => (ξ y).comp (sphere3.j.J y)) (p1ordJ0 δ h0 hmono v) := by
  refine ⟨fun i d k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl A).elim j⟩
  rw [p1ordJ0_disc]
  filter_upwards [val_add_ae (p1ordC A i d 0 • fDiscBlock v i 0 k)
      (p1ordC A i d 1 • fDiscBlock v i 1 k), val_smul_ae (p1ordC A i d 0) (fDiscBlock v i 0 k),
    val_smul_ae (p1ordC A i d 1) (fDiscBlock v i 1 k), hv.1 i 0 k, hv.1 i 1 k]
    with p h1 h2 h3 h4 h5
  rw [h1, h2, h3]
  simp only [smul_eq_mul]
  rw [h4, h5]
  simp only [formDiscRep]
  by_cases hc : discCut p = 0
  · simp [hc]
  have hy : sphere3.discPt (A.center i) (A.ε i) p ∈ (extChartAt 𝓘(ℝ, E2) (A.center i)).source :=
    (A.disc_chart i p (discD_of_discCut_ne hc)).2
  rw [show formAt ncMU (A.center i) (fun y => (ξ y).comp (sphere3.j.J y))
      (sphere3.discPt (A.center i) (A.ε i) p) = _ from p1ord_formAt_j ξ hy,
    ContinuousLinearMap.comp_apply,
    p1ord_vec (p1ordM (A.center i) (EuclideanSpace.single d 1))]
  simp only [map_add, map_smul, smul_eq_mul, p1ordC]
  ring

/-- `ξ ∘ j` is anti-linear when `ξ` is. -/
theorem p1ord_isAntiOff_j {ξ : Form E2 sphere3} (h : IsAntiOff jStd sphere3 ncMU ξ) :
    IsAntiOff jStd sphere3 ncMU (fun y => (ξ y).comp (sphere3.j.J y)) := by
  intro x hx
  have h' := h x hx
  rw [NodalSurface.mem_antiLinearForms] at h' ⊢
  intro w
  have hj := congrArg (fun L : E2 →L[ℝ] E2 => L w) (sphere3.j.sq x)
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply] at hj ⊢
  rw [h', hj, map_neg]

theorem p1ordJ0_mem {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ fibreSpace jStd A δ h0 hmono) :
    p1ordJ0 δ h0 hmono v ∈ fibreSpace jStd A δ h0 hmono := by
  rw [fibreSpace_eq_formsSub] at hv ⊢
  obtain ⟨ξ, ha, hr⟩ := hv
  exact ⟨_, p1ord_isAntiOff_j ha, p1ord_isFormRep_j δ h0 hmono hr⟩

/-- **`J₀² = -1` on the fibre.** -/
theorem p1ordJ0_sq {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ fibreSpace jStd A δ h0 hmono) :
    p1ordJ0 δ h0 hmono (p1ordJ0 δ h0 hmono v) = -v := by
  rw [fibreSpace_eq_formsSub] at hv
  obtain ⟨ξ, -, hr⟩ := hv
  have h2 := p1ord_isFormRep_j δ h0 hmono (p1ord_isFormRep_j δ h0 hmono hr)
  have e : (fun y => ((ξ y).comp (sphere3.j.J y)).comp (sphere3.j.J y)) =
      ((-1 : ℝ) • ξ : Form E2 sphere3) := by
    funext y
    rw [ContinuousLinearMap.comp_assoc, sphere3.j.sq y]
    ext w; simp
  rw [e] at h2
  rw [h2.unique (hr.smul (-1)), neg_one_smul]

end Blocks

/-! ## 2. The complex structure on the fibre of the smooth chart -/

section Fibre

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (hA : DiscsInCharts A)

/-- **The complex structure on level `0` of the fibre `s2FibSc`**: `J₀` restricted. -/
def p1ordJF : (s2FibSc jStd hA δ h0 hmono) 0 →L[ℝ] (s2FibSc jStd hA δ h0 hmono) 0 :=
  ((p1ordJ0 δ h0 hmono).comp
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace jStd A δ h0 hmono) 0).subtypeL).codRestrict
    _ fun x => p1ordJ0_mem δ h0 hmono x.2

theorem p1ordJF_sq (x : (s2FibSc jStd hA δ h0 hmono) 0) :
    p1ordJF δ h0 hmono hA (p1ordJF δ h0 hmono hA x) = -x :=
  Subtype.ext (p1ordJ0_sq δ h0 hmono x.2)

/-- **The complex structure on `F₀ = cpFF (s2FibSc …)`.** -/
def p1ordJW : cpFF (s2FibSc jStd hA δ h0 hmono) →L[ℝ] cpFF (s2FibSc jStd hA δ h0 hmono) :=
  (ContinuousLinearEquiv.ulift.symm : (s2FibSc jStd hA δ h0 hmono) 0 ≃L[ℝ]
      cpFF (s2FibSc jStd hA δ h0 hmono)).toContinuousLinearMap.comp
    ((p1ordJF δ h0 hmono hA).comp ContinuousLinearEquiv.ulift.toContinuousLinearMap)

theorem p1ordJW_sq (x : cpFF (s2FibSc jStd hA δ h0 hmono)) :
    p1ordJW δ h0 hmono hA (p1ordJW δ h0 hmono hA x) = -x :=
  ULift.ext _ _ (p1ordJF_sq δ h0 hmono hA x.down)

end Fibre

/-! ## 3. The fibres of the smooth chart -/

section Chart

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **The complex structure `J_sm(x)` on the fibre `L_sm(x) = F₀`** of the smooth chart. -/
def p1ordJL (x : (p1gbΨ D In h322 .sm).O) :
    (p1gbBsm D In h322).rep.L x →L[ℝ] (p1gbBsm D In h322).rep.L x :=
  ((p1ordJW D.δs D.h0s D.hmonos D.hAs).comp
    ((p1gbBsm D In h322).rep.L x).subtypeL).codRestrict _ fun _ => Submodule.mem_top

theorem p1ordJL_sq (x : (p1gbΨ D In h322 .sm).O) (v : (p1gbBsm D In h322).rep.L x) :
    p1ordJL D In h322 x (p1ordJL D In h322 x v) = -v :=
  Subtype.ext (p1ordJW_sq D.δs D.h0s D.hmonos D.hAs v.1)

end Chart

/-! ## 4. The family with the smooth chart alone -/

section Nil

variable (D : P1GData2 0 0 0) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

local notation "N0" => p1gbNodal_nil D In h322

/-- The coordinates `L_sm(x) = F₀ → F₀` (the identity). -/
def p1ordE : ∀ i (x : (p1gbΨ D In h322 i).O), (p1gbAllB (N0) i).rep.L x →L[ℝ] p1gbFsm D
  | .sm, x => p1gb0E D In h322 .sm x
  | .N _ j, _ => j.elim0
  | .T j, _ => j.elim0
  | .C _ j, _ => j.elim0

/-- The inverse coordinates. -/
def p1ordR : ∀ i (x : (p1gbΨ D In h322 i).O), p1gbFsm D →L[ℝ] (p1gbAllB (N0) i).rep.L x
  | .sm, x => p1gb0R D In h322 .sm x
  | .N _ j, _ => j.elim0
  | .T j, _ => j.elim0
  | .C _ j, _ => j.elim0

theorem p1ord_hre : ∀ i x v, p1ordR D In h322 i x (p1ordE D In h322 i x v) = v := by
  rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x v
  · rfl
  all_goals exact j.elim0

theorem p1ord_hproj : ∀ i x j y, MBRel (p1gbΨ D In h322) i x j y → ∀ v,
    p1ordE D In h322 j y (p1ordR D In h322 j y (p1ordE D In h322 i x v)) =
      p1ordE D In h322 i x v := by
  rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x (_ | ⟨_, j'⟩ | j' | ⟨_, j'⟩) y _ v
  all_goals first | rfl | exact j.elim0 | exact j'.elim0

/-- **The identity cocycle of the family with the smooth chart alone**:
`T_{sm,sm}(x, y) = r(y) ∘ e(x)`, the identity of `F₀`. -/
def p1ordTnil : MBCocycle (p1gbΨ D In h322) (p1gbAllB (N0)) :=
  mbCocycleOfCoords (p1ordE D In h322) (p1ordR D In h322) (p1ord_hre D In h322)
    (p1ord_hproj D In h322)

/-- **`P1ordTrans` for the identity cocycle** (as `p1gbNodal_nil_trans`, with the cocycle
explicit). -/
theorem p1ordTnil_trans :
    P1ordTrans D In h322 (p1gbAllB (N0)) (p1gbAllG (N0)) (p1ordTnil D In h322) := by
  have hG := p1gb_hG D In h322
  have hsec : ∀ i x j y, MBRel (p1gbΨ D In h322) i x j y →
      p1ordE D In h322 i x (p1gbAllG (N0) i x) = p1ordE D In h322 j y (p1gbAllG (N0) j y) := by
    rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x (_ | ⟨_, j'⟩ | j' | ⟨_, j'⟩) y h
    all_goals first | exact j.elim0 | exact j'.elim0 | skip
    obtain rfl := mb_eq_of_rel (hG .sm) h
    rfl
  have hcd : ∀ i j x y, MBRel (p1gbΨ D In h322) i x j y →
      MBCoordData (p1ordE D In h322) (p1ordR D In h322) i j x := by
    rintro i j x y -
    rcases i with _ | ⟨_, i⟩ | i | ⟨_, i⟩
    all_goals first | exact i.elim0 | skip
    rcases j with _ | ⟨_, j⟩ | j | ⟨_, j⟩
    all_goals first | exact j.elim0 | skip
    exact MBCoordData.refl (p1ord_hre D In h322) .sm x
  exact ⟨mb_trans_of_local fun i j a => mbLocalData_of_coord (p1ord_hre D In h322)
      (p1ord_hproj D In h322) _ (p1gb_memS D In h322) hG a
      (hcd i j _ _ (mbRel_of_tr _ (p1gb_memS D In h322) a)),
    fun i j x y h => mbCocycleOfCoords_sec _ _ (p1ord_hre D In h322) (p1ord_hproj D In h322)
      _ (hsec i x j y h)⟩

/-- The complex structures `J₀` on the fibres of the family with the smooth chart alone. -/
def p1ordJnil : ∀ i (x : (p1gbΨ D In h322 i).O),
    (p1gbAllB (N0) i).rep.L x →L[ℝ] (p1gbAllB (N0) i).rep.L x
  | .sm, x => p1ordJL D In h322 x
  | .N _ j, _ => j.elim0
  | .T j, _ => j.elim0
  | .C _ j, _ => j.elim0

/-- **`P1TransCx` for the identity cocycle**: `J₀` is a complex structure on `F₀` and commutes
with the identity. -/
theorem p1ordTnil_cx : P1TransCx D In h322 (p1ordTnil D In h322) := by
  refine ⟨p1ordJnil D In h322, ?_, ?_⟩
  · rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x v
    · exact p1ordJL_sq D In h322 x v
    all_goals exact j.elim0
  · rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) (_ | ⟨_, j'⟩ | j' | ⟨_, j'⟩) x y - v
    all_goals first | exact j.elim0 | exact j'.elim0 | rfl

/-- **The hypotheses on the transitions and on the orientation of
`memoir_theorem_1_12_p1_main3` can be met together**: on the family with the smooth chart alone,
the identity cocycle satisfies `P1ordTrans` and `P1TransCx`, and the orientation input
`p1ordT.P1OriModel` holds for it. -/
theorem p1ord_nil_witness (k' : ℕ) (δ' : ℝ) :
    ∃ (T : MBCocycle (p1gbΨ D In h322) (p1gbAllB (N0)))
      (hTr : P1ordTrans D In h322 (p1gbAllB (N0)) (p1gbAllG (N0)) T),
      P1TransCx D In h322 T ∧ p1ordT.P1OriModel D In h322 (N0) T hTr k' δ' :=
  ⟨p1ordTnil D In h322, p1ordTnil_trans D In h322, p1ordTnil_cx D In h322,
    p1ordT.p1oriModel_nil D In h322 (N0) _ _ k' δ'⟩

end Nil

end GWMemoir
