import GWMemoir.P1BunT31
import GWMemoir.P1BunT32
import GWMemoir.P1BunT28
import GWMemoir.P1BunZ11

/-!
# The operators of the fibre map from the tree chart `S² ∪ S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), Lemma 3.17 (pp. 72–74) and §4.3 (pp. 83–84): the parts of the fibre map
`NA F = L₁ · Θ_a^*(T ι (1 - χ) F₁) + L₂ · Hat(Q F)` and of its inverse which do not depend on the
gluing parameter, between the fibre `F_c` of a tree chart `C` over `(id, e₂)` and the fibre blocks
over constant maps.

The cut-offs `χ = p1bu1Chi`, `χ₃ = p1bu1Chi3` of the first sphere are extended by `1` on the second
sphere (`p1bvCut`); there the centre is the constant `e₂` and the transports are the identity.

## Main results

* **`p1bvCut_for`**: `p1bvCut lo hi` satisfies `NTCutFor` for the necks of the node;
* `p1bv_cst_rep`: the representatives along the constant maps `e₂ ∈ S²` and `0 ∈ ℝ²` agree;
* **`p1bv_exists_dn`**: an sc-operator `F ↦ Q F`; **`p1bv_exists_up`**: an sc-operator `ν ↦ U ν`
  into the fibre `F_c`;
* **`p1bv_exists_in`**: an sc-operator `F ↦ T ι (1 - χ) F₁`; **`p1bv_exists_ext`**: an sc-operator
  `ζ ↦ ((1 - χ²) T retr ζ, 0)` into the fibre `F_c`, for `T retr ζ` anti-linear.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The cut-offs extended by `1` -/

section Cut

/-- The cut-off of the height on the first sphere, `1` on the second. -/
def p1bvCut (lo hi : ℝ) : sphTree2.X.S → ℝ := fun x => match (show S2 ⊕ S2 from x) with
  | Sum.inl z => p1nsCut lo hi z
  | Sum.inr _ => 1

lemma p1bvCut_of_node {lo hi : ℝ} {x : sphTree2.X.S}
    (h : ntNodeCut sphTree2 lo hi p1nbJ x = 1) : p1bvCut lo hi x = 1 := by
  change S2 ⊕ S2 at x
  rcases x with z | w
  · exact (p1bz11_cut z).1.symm.trans h
  · rfl

/-- Every neck of a tree chart on two spheres is a neck of the node. -/
lemma p1bv_neckOf (C : NTChart sphTree2 ntCentre2) (o : Fin C.A.nn) : ntNeckOf C p1nbJ o := by
  obtain ⟨j', ho⟩ := ntg1_neck_node C o
  rw [p1nb_fin_eq j'] at ho
  rcases ho with rfl | rfl
  exacts [ntPtd_neckOf_X C p1nbJ, ntPtd_neckOf_Y C p1nbJ]

theorem p1bvCut_for (C : NTChart sphTree2 ntCentre2) {lo hi : ℝ} (h1 : 3 / 4 ≤ lo) (h2 : lo < hi)
    (h3 : hi ≤ 9 / 10) : NTCutFor C (p1bvCut lo hi) (ntNeckOf C p1nbJ) := by
  have H := ntNodeCut_for C h1 h2 h3 p1nbJ
  have hl : IsOpen (range (Sum.inl : S2 → S2 ⊕ S2)) := isOpen_range_inl
  have hr : IsOpen (range (Sum.inr : S2 → S2 ⊕ S2)) := isOpen_range_inr
  have el : ∀ z : S2, p1bvCut lo hi =ᶠ[𝓝 (Sum.inl z : S2 ⊕ S2)]
      ntNodeCut sphTree2 lo hi p1nbJ := fun z => by
    filter_upwards [hl.mem_nhds ⟨z, rfl⟩] with y hy
    obtain ⟨y, rfl⟩ := hy
    exact (p1bz11_cut y).1.symm
  have er : ∀ z : S2, p1bvCut lo hi =ᶠ[𝓝 (Sum.inr z : S2 ⊕ S2)] fun _ => (1 : ℝ) := fun z => by
    filter_upwards [hr.mem_nhds ⟨z, rfl⟩] with y hy
    obtain ⟨y, rfl⟩ := hy
    rfl
  refine ⟨fun x => ?_, fun x hx => ?_, fun j' => ?_, fun j' p hp => ?_, fun x y h => ?_⟩
  · change S2 ⊕ S2 at x
    rcases x with z | w
    · exact (H.smooth _).congr_of_eventuallyEq (el z)
    · exact contMDiffAt_const.congr_of_eventuallyEq (er w)
  · change S2 ⊕ S2 at x
    rcases x with z | w
    · refine H.supp _ ?_
      by_contra hc
      have hz := (notMem_tsupport_iff_eventuallyEq.1 hc)
      exact (notMem_tsupport_iff_eventuallyEq.2 ((el z).trans hz)) hx
    · rw [show ntCentre2.fold (Sum.inr w : S2 ⊕ S2) = pt 2 from ntg4_fold_inr w]
      exact mem_extChartAt_source _
  · rw [if_pos (p1bv_neckOf C j')]
    exact p1bvCut_of_node ((H.node j').trans (if_pos (p1bv_neckOf C j')))
  · rw [if_pos (p1bv_neckOf C j')]
    exact p1bvCut_of_node ((H.neck j' p hp).trans (if_pos (p1bv_neckOf C j')))
  · have key : ∀ x ∈ sphTree2.X.nodalPts, p1bvCut lo hi x = 1 := fun x hx => by
      obtain ⟨q, hq, hxq⟩ := hx
      obtain ⟨j', rfl⟩ := C.A.nodal_node q hq x hxq
      exact p1bvCut_of_node ((H.node j').trans (if_pos (p1bv_neckOf C j')))
    rw [key x ⟨_, h, Sym2.mem_mk_left _ _⟩, key y ⟨_, h, Sym2.mem_mk_right _ _⟩]

end Cut

/-! ## 2. Forms along the constant maps `e₂` and `0` -/

section Cst

variable (C : NTChart sphTree2 ntCentre2)

/-- The atlas of the constant map `0 : S² ∪ S² → ℝ²` with the discs and necks of `C.A`. -/
abbrev p1bvA0 : SectionAtlas (E := E2) twoSpheres (fun _ => (0 : E2)) := p1nsCst E2 (ntA2 C)

/-- The complex structure `J₀` of `T_{e₂}S²`. -/
abbrev p1bvJ0 : AlmostComplexStructure E2 E2 :=
  torus4NodeJ p1ncJ0 (ContinuousLinearMap.ext fun v => p1ncJ0_sq v)

lemma p1bvA0_std : IsStdNeck (p1bvA0 C) := p1nb_isStdNeck C

lemma p1bvA0_glue : GlueCharts (p1bvA0 C) :=
  let h := p1nb_glueCharts C
  ⟨h.target, h.smooth, h.smooth_symm, h.disjoint, h.avoid⟩

/-- **The representatives along the constant maps `e₂ ∈ S²` and `0 ∈ ℝ²` agree.** -/
theorem p1bv_cst_rep {ξ : Form E2 twoSpheres} {v : (fibreBlocks C.A C.δ C.h0 C.hmono) 0} :
    IsFormRep (A := C.A) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (ξ : Form E2 sphTree2.X) v ↔
      IsFormRep (A := p1bvA0 C) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ v := by
  have e1 : ∀ i d k, formDiscRep C.A i d k (ξ : Form E2 sphTree2.X) =
      formDiscRep (p1bvA0 C) i d k ξ := fun i d k => funext fun p => by
    refine congrArg (fun r : E2 => discCut p * crd k r) ?_
    refine (tangentCoordChange_self (I := 𝓘(ℝ, E2)) (x := (pt 2 : S2)) (z := (pt 2 : S2))
      (mem_extChartAt_source _)).trans ?_
    exact (tangentCoordChange_self (I := 𝓘(ℝ, E2)) (x := (0 : E2)) (z := (0 : E2))
      (mem_extChartAt_source _)).symm
  have e2 : ∀ j k, formNeckRep C.A j k (ξ : Form E2 sphTree2.X) =
      formNeckRep (p1bvA0 C) j k ξ := fun j k => funext fun p => by
    refine congrArg (fun r : E2 => Real.smoothTransition (p.1 - C.A.s0 j) * crd k r) ?_
    refine (tangentCoordChange_self (I := 𝓘(ℝ, E2)) (x := (pt 2 : S2)) (z := (pt 2 : S2))
      (mem_extChartAt_source _)).trans ?_
    exact (tangentCoordChange_self (I := 𝓘(ℝ, E2)) (x := (0 : E2)) (z := (0 : E2))
      (mem_extChartAt_source _)).symm
  constructor
  · intro h
    exact ⟨fun i d k => (h.1 i d k).trans (EventuallyEq.of_eq (e1 i d k)),
      fun j k => (h.2 j k).trans (EventuallyEq.of_eq (e2 j k))⟩
  · intro h
    exact ⟨fun i d k => (h.1 i d k).trans (EventuallyEq.of_eq (e1 i d k).symm),
      fun j k => (h.2 j k).trans (EventuallyEq.of_eq (e2 j k).symm)⟩

lemma p1bv_node_iff (x : S2 ⊕ S2) :
    (∀ q ∈ sphTree2.X.nodes, (x : sphTree2.X.S) ∉ q) ↔ ∀ q ∈ twoSpheres.nodes, x ∉ q := by
  rw [p1nb_nodes]
  exact Iff.rfl

/-- Anti-linearity along `e₂` is anti-linearity for `J₀`. -/
theorem p1bv_cst_anti {ξ : Form E2 twoSpheres} :
    IsAntiOff jStd sphTree2.X (fun _ => (pt 2 : S2)) (ξ : Form E2 sphTree2.X) ↔
      IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) ξ := by
  have key : ∀ x : S2 ⊕ S2, (ξ x ∈ sphTree2.X.antiLinearForms jStd (pt 2 : S2) x) ↔
      ξ x ∈ twoSpheres.antiLinearForms p1bvJ0 (0 : E2) x := fun x => by
    have e : jStd.J (pt 2 : S2) = p1ncJ0 := ContinuousLinearMap.ext fun v => p1ncg_j_pt v
    change (jStd.J (pt 2 : S2)).comp (ξ x) = -((ξ x).comp (sphTree2.X.j.J x)) ↔
      p1ncJ0.comp (ξ x) = -((ξ x).comp (twoSpheres.j.J x))
    rw [e]
    exact Iff.rfl
  constructor
  · exact fun h x hx => (key x).1 (h x ((p1bv_node_iff x).2 hx))
  · exact fun h x hx => (key x).2 (h x ((p1bv_node_iff x).1 hx))

/-- The fibre over `0` is the fibre over `e₂`. -/
theorem p1bv_cst_fibre (v : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) :
    v ∈ fibreSpace p1bvJ0 (p1bvA0 C) C.δ C.h0 C.hmono ↔
      v ∈ fibreSpace jStd C.A C.δ C.h0 C.hmono := by
  rw [fibreSpace_eq_formsSub jStd C.A]
  have e0 := fibreSpace_eq_formsSub p1bvJ0 (p1bvA0 C) C.δ C.h0 C.hmono
  constructor
  · intro h
    obtain ⟨ξ, ha, hr⟩ := e0.le h
    exact ⟨ξ, p1bv_cst_anti.2 ha, (p1bv_cst_rep C).2 hr⟩
  · rintro ⟨ξ, ha, hr⟩
    exact e0.ge ⟨ξ, p1bv_cst_anti.1 ha, (p1bv_cst_rep C).1 hr⟩

theorem p1bv_cst_dense : FormsDense p1bvJ0 (p1bvA0 C) C.δ C.h0 C.hmono := by
  have h := ntRegFD C
  have e : fibreSpace p1bvJ0 (p1bvA0 C) C.δ C.h0 C.hmono = fibreSpace jStd C.A C.δ C.h0 C.hmono :=
    Submodule.ext (p1bv_cst_fibre C)
  change (fibreBlocks C.A C.δ C.h0 C.hmono).IsScSubspace
    (fibreSpace p1bvJ0 (p1bvA0 C) C.δ C.h0 C.hmono)
  rw [e]
  exact h

end Cst

/-! ## 3. The transports near the node -/

section Node

/-- `Q F = (χ Γ F₁, F₂)`. -/
def p1bvQf (F : Form E2 twoSpheres) : Form E2 twoSpheres := fun x => match x with
  | Sum.inl z => p1bu1Chi z • (tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) z).comp (F (Sum.inl z))
  | Sum.inr w => F (Sum.inr w)

/-- `U ν = (χ₃ Γ⁻¹ ν₁, ν₂)`. -/
def p1bvUf (ν : Form E2 twoSpheres) : Form E2 twoSpheres := fun x => match x with
  | Sum.inl z => p1bu1Chi3 z • (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z z).comp (ν (Sum.inl z))
  | Sum.inr w => ν (Sum.inr w)

lemma p1bvQf_eq {a : ℂ} (ha : a ∈ t4kΛ) (η : Section E2 twoSpheres)
    (hU : ∀ z : S2, IsUnit (p1bu1M η z)) (F : Form E2 twoSpheres) :
    (p1bu1TrN ha η hU).Q F = p1bvQf F := by
  funext x; rcases x with z | w <;> rfl

lemma p1bvUf_eq {a : ℂ} (ha : a ∈ t4kΛ) (η : Section E2 twoSpheres)
    (hU : ∀ z : S2, IsUnit (p1bu1M η z)) (ν : Form E2 twoSpheres) :
    (p1bu1TrN ha η hU).U ν = p1bvUf ν := by
  funext x; rcases x with z | w <;> rfl

lemma p1bvQf_down (F : Form E2 twoSpheres) :
    p1bvQf F = (ntDownF ntCentre2 (p1bvCut (21 / 25) (43 / 50)) F : Form E2 sphTree2.X) := by
  funext x
  rcases x with z | w
  · change _ = p1bu1Chi z • (tangentCoordChange 𝓘(ℝ, E2) (ntCentre2.fold (Sum.inl z)) (pt 2 : S2)
      (ntCentre2.fold (Sum.inl z))).comp (F (Sum.inl z))
    rw [ntg4_fold_inl]
    rfl
  · change F (Sum.inr w) = (1 : ℝ) • (tangentCoordChange 𝓘(ℝ, E2) (ntCentre2.fold (Sum.inr w))
      (pt 2 : S2) (ntCentre2.fold (Sum.inr w))).comp (F (Sum.inr w))
    rw [ntg4_fold_inr, one_smul]
    exact ContinuousLinearMap.ext fun v => (tangentCoordChange_self (I := 𝓘(ℝ, E2))
      (x := (pt 2 : S2)) (z := (pt 2 : S2)) (mem_extChartAt_source _)).symm

lemma p1bvUf_up (ν : Form E2 twoSpheres) :
    p1bvUf ν = (ntUpF ntCentre2 (p1bvCut (19 / 25) (39 / 50)) ν : Form E2 sphTree2.X) := by
  funext x
  rcases x with z | w
  · change _ = p1bu1Chi3 z • (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (ntCentre2.fold (Sum.inl z))
      (ntCentre2.fold (Sum.inl z))).comp (ν (Sum.inl z))
    rw [ntg4_fold_inl]
    rfl
  · change ν (Sum.inr w) = (1 : ℝ) • (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
      (ntCentre2.fold (Sum.inr w)) (ntCentre2.fold (Sum.inr w))).comp (ν (Sum.inr w))
    rw [ntg4_fold_inr, one_smul]
    exact ContinuousLinearMap.ext fun v => (tangentCoordChange_self (I := 𝓘(ℝ, E2))
      (x := (pt 2 : S2)) (z := (pt 2 : S2)) (mem_extChartAt_source _)).symm

variable (C : NTChart sphTree2 ntCentre2)

lemma p1bvCut4_for : NTCutFor C (p1bvCut (21 / 25) (43 / 50)) (ntNeckOf C p1nbJ) :=
  p1bvCut_for C (by norm_num) (by norm_num) (by norm_num)

lemma p1bvCut3_for : NTCutFor C (p1bvCut (19 / 25) (39 / 50)) (ntNeckOf C p1nbJ) :=
  p1bvCut_for C (by norm_num) (by norm_num) (by norm_num)

/-- `Q F` is anti-linear for `J₀`. -/
lemma p1bvQf_anti {F : Form E2 twoSpheres}
    (h : IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X)) :
    IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) (p1bvQf F) := by
  rw [← p1bv_cst_anti, p1bvQf_down]
  exact ntDownF_anti (p1bvCut4_for p1mob8CN).supp h

/-- `U ν` is anti-linear along `(id, e₂)`. -/
lemma p1bvUf_anti {ν : Form E2 twoSpheres}
    (h : IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) ν) :
    IsAntiOff jStd sphTree2.X ntCentre2.fold (p1bvUf ν : Form E2 sphTree2.X) := by
  rw [← p1bv_cst_anti] at h
  rw [p1bvUf_up]
  exact ntUpF_anti (p1bvCut3_for p1mob8CN).supp h

/-- **`F ↦ Q F`** from the fibre to the blocks over `0`. -/
theorem p1bv_exists_dn : ∃ T : ScOperator (ntFib C) (fibreBlocks (p1bvA0 C) C.δ C.h0 C.hmono),
    ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (F : Form E2 sphTree2.X) w.1 →
      IsFormRep (A := p1bvA0 C) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (p1bvQf F) (T 0 w) := by
  refine ⟨((ntDnFB C (p1bvCut4_for C)).comp (p1ncbIncl (nt_formsDense C)) :), fun F w hr => ?_⟩
  refine (p1bv_cst_rep C).1 ?_
  rw [p1bvQf_down]
  have h := ntDownF_isFormRep C (p1bvCut4_for C) hr
  rw [← ntDnFB_zero] at h
  exact h

/-- **`ν ↦ U ν`** from the fibre over `0` to the fibre. -/
theorem p1bv_exists_up : ∃ T : ScOperator
      (fibreSc p1bvJ0 (p1bvA0 C) C.δ C.h0 C.hmono (p1bv_cst_dense C)) (ntFib C),
    ∀ (ν : Form E2 twoSpheres) v, IsFormRep (A := p1bvA0 C) (δ := C.δ) (h0 := C.h0)
        (hmono := C.hmono) ν v.1 →
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (p1bvUf ν : Form E2 sphTree2.X) (T 0 v).1 := by
  have hrep : ∀ (ν : Form E2 twoSpheres) (v : (fibreBlocks C.A C.δ C.h0 C.hmono) 0),
      IsFormRep (A := p1bvA0 C) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ν v →
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (p1bvUf ν : Form E2 sphTree2.X) (ntUpFB C (p1bvCut3_for C) 0 v) := fun ν v hr => by
    rw [ntUpFB_zero, p1bvUf_up]
    exact ntUpF_isFormRep C (p1bvCut3_for C) ((p1bv_cst_rep C).2 hr)
  have hm : ∀ v ∈ fibreSpace p1bvJ0 (p1bvA0 C) C.δ C.h0 C.hmono,
      ntUpFB C (p1bvCut3_for C) 0 v ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono := by
    intro v hv
    rw [fibreSpace_eq_formsSub] at hv ⊢
    obtain ⟨ν, ha, hr⟩ := hv
    exact ⟨p1bvUf ν, p1bvUf_anti ha, hrep ν v hr⟩
  exact ⟨(ntUpFB C (p1bvCut3_for C)).restrict (p1bv_cst_dense C) (nt_formsDense C) hm,
    fun ν v hr => hrep ν v.1 hr⟩

end Node

/-! ## 4. The part on the first sphere -/

section First

/-- `T ι (1 - χ) F₁`, a form with values in `ℝ³`. -/
def p1bvIf (F : Form E2 twoSpheres) : Form E3 sphere3 :=
  p1bvMl incD (zwM (fun z => 1 - p1bu1Chi z) (zwSide Sum.inl F))

/-- `((1 - χ²) T retr ζ, 0)`. -/
def p1bvEf (ζ : Form E3 sphere3) : Form E2 twoSpheres :=
  p1bu1Ext true (zwM (fun z => 1 - p1bu1Chi z ^ 2) (p1bvMl retrD ζ))

lemma p1bv_cutS (z : S2) : ntCutS (21 / 25) (43 / 50) true z = p1bu1Chi z := by
  change Real.smoothTransition _ = p1nsCut (21 / 25) (43 / 50) z
  rw [p1nsCut, p1nsHt_eq, ntHt_true]

lemma p1bv_endW : ntEndW sphTree2 0 true = 1 ∧ ntEndW sphTree2 0 false = 0 := by
  constructor
  · exact if_pos ⟨p1nbJ, Or.inl rfl⟩
  · refine if_neg ?_
    rintro ⟨j, h | h⟩
    · exact Bool.false_ne_true (congrArg Prod.snd h)
    · exact Fin.succ_ne_zero j (congrArg Prod.fst h).symm

lemma p1bv_compChi (z : S2) : ntCompChi sphTree2 0 z = p1bu1Chi z := by
  unfold ntCompChi
  rw [Fintype.sum_bool, p1bv_endW.1, p1bv_endW.2, one_mul, zero_mul, add_zero, p1bv_cutS]

lemma p1bv_compForm (F : Form E2 twoSpheres) :
    ntCompForm sphTree2 0 (F : Form E2 sphTree2.X) =
      zwM (fun z => 1 - p1bu1Chi z) (zwSide Sum.inl F) := by
  refine funext fun z : S2 => ?_
  change (1 - ntCompChi sphTree2 0 z) • F (Sum.inl z) = (1 - p1bu1Chi z) • F (Sum.inl z)
  rw [p1bv_compChi]

lemma p1bv_extForm (ζ : Form E2 sphere3) :
    ntExtForm sphTree2 0 (ntCompMulSq sphTree2 0) ζ =
      (p1bu1Ext true (zwM (fun z => 1 - p1bu1Chi z ^ 2) ζ) : Form E2 twoSpheres) := by
  funext x
  change S2 ⊕ S2 at x
  rcases x with z | w
  · have h : ntCompMulSq sphTree2 0 (Sum.inl z : S2 ⊕ S2) = 1 - p1bu1Chi z ^ 2 := by
      have e : ∀ b, ntChi4 sphTree2 (0, b) (Sum.inl z : S2 ⊕ S2) =
          ntCutS (21 / 25) (43 / 50) b z := fun b => ntChi4_comp_self (T := sphTree2) 0 b z
      change 1 - ∑ b : Bool, ntEndW sphTree2 0 b *
        ntChi4 sphTree2 (0, b) (Sum.inl z : S2 ⊕ S2) ^ 2 = _
      rw [Fintype.sum_bool, p1bv_endW.1, p1bv_endW.2, one_mul, zero_mul, add_zero, e,
        p1bv_cutS]
    refine (ntExtForm_comp (T := sphTree2) 0 (ntCompMulSq sphTree2 0) ζ z).trans ?_
    exact congrArg (fun r : ℝ => r • ζ z) h
  · exact ntExtForm_comp_ne (T := sphTree2) (v := 0) (v' := 1) (by decide) _ ζ w

variable (As : SectionAtlas (E := E2) sphere3 ncMU) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

/-- `ζ ↦ T ι ζ`, with a change of atlas and weights. -/
theorem p1bv_inc_op {u : S2 → S2} (hu : u = ncMU) (A : SectionAtlas (E := E2) sphere3 u)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ∃ T : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks (p1nsCst E3 As) δs h0s hmonos),
      ∀ (ζ : Form E2 sphere3) (v : (fibreBlocks A δ h0 hmono) 0), IsFormRep (A := A) ζ v →
        IsFormRep (A := p1nsCst E3 As) (p1bvMl incD ζ) (T 0 v) := by
  subst hu
  obtain ⟨G, hG⟩ := p1bv_exists_transfer (p1nsCst E3 A) δ h0 hmono (p1nsCst E3 As) δs h0s hmonos
  refine ⟨G.comp (p1bt9IncOp A (p1nsCst E3 A) (δ := δ) (h0 := h0) (hmono := hmono) id),
    fun ζ v hv => ?_⟩
  exact hG _ _ (p1bt9IncOp_isFormRep (A := A) (A' := p1nsCst E3 A) (σ := id)
    (fun _ => ⟨rfl, rfl⟩) hv)

/-- `ζ ↦ T retr ζ`, with a change of atlas and weights. -/
theorem p1bv_ret_op {u : S2 → S2} (hu : u = ncMU) (A : SectionAtlas (E := E2) sphere3 u)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ∃ T : ScOperator (fibreBlocks (p1nsCst E3 As) δs h0s hmonos) (fibreBlocks A δ h0 hmono),
      ∀ (ζ : Form E3 sphere3) (v : (fibreBlocks (p1nsCst E3 As) δs h0s hmonos) 0),
        IsFormRep (A := p1nsCst E3 As) ζ v → IsFormRep (A := A) (p1bvMl retrD ζ) (T 0 v) := by
  subst hu
  obtain ⟨G, hG⟩ := p1bv_exists_transfer (p1nsCst E3 As) δs h0s hmonos (p1nsCst E3 A) δ h0 hmono
  refine ⟨(p1bt9RetOp (p1nsCst E3 A) A (δ := δ) (h0 := h0) (hmono := hmono) id).comp G,
    fun ζ v hv => ?_⟩
  exact p1bt9RetOp_isFormRep (A := A) (A' := p1nsCst E3 A) (σ := id) (fun _ => ⟨rfl, rfl⟩)
    (hG _ _ hv)

lemma p1bv_u0 : ntCentre2.u 0 = ncMU := NTCentre.std_u_main (Finset.mem_singleton_self 0)

variable (C : NTChart sphTree2 ntCentre2)

local notation "CA" => ntCompAtlas (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre2 0
local notation "HD" => ntCompAtlas_discsInCharts (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre2 0
  (ntPart_discsInCharts C)

/-- **`F ↦ T ι (1 - χ) F₁`** from the fibre to blocks with values in `ℝ³`. -/
theorem p1bv_exists_in :
    ∃ T : ScOperator (ntFib C) (fibreBlocks (p1nsCst E3 As) δs h0s hmonos),
      ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (F : Form E2 sphTree2.X) w.1 →
        IsFormRep (A := p1nsCst E3 As) (p1bvIf F) (T 0 w) := by
  obtain ⟨I, hI⟩ := p1bv_inc_op As δs h0s hmonos p1bv_u0 (CA) C.δ C.h0 C.hmono
  refine ⟨I.comp ((ntQ₁B (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre2 0 C.δ C.h0 C.hmono).comp
    (p1ncbIncl (nt_formsDense C))), fun F w hr => ?_⟩
  have h := ntQ₁B_rep (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre2 0 C.δ C.h0 C.hmono hr
  rw [p1bv_compForm] at h
  exact hI _ _ h

/-- **`ζ ↦ ((1 - χ²) T retr ζ, 0)`** from blocks with values in `ℝ³` to the fibre, where `T retr ζ`
is anti-linear. -/
theorem p1bv_exists_ext :
    ∃ T : ScOperator (fibreBlocks (p1nsCst E3 As) δs h0s hmonos) (ntFib C),
      ∀ (ζ : Form E3 sphere3) (v : (fibreBlocks (p1nsCst E3 As) δs h0s hmonos) 0),
        IsAntiOff jStd sphere3 ncMU (p1bvMl retrD ζ) →
        IsFormRep (A := p1nsCst E3 As) ζ v →
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (p1bvEf ζ : Form E2 sphTree2.X) (T 0 v).1 := by
  obtain ⟨R, hR⟩ := p1bv_ret_op As δs h0s hmonos p1bv_u0 (CA) C.δ C.h0 C.hmono
  obtain ⟨P, hP⟩ := p1bu1_exists_fibProj rfl sphere3_chartsOnto (ntCentre2.contMDiff_u 0) jStd
    (CA) (HD) C.δ C.h0 C.hmono (formsDense_of_discsInCharts rfl sphere3_chartsOnto
      (ntCentre2.contMDiff_u 0) jStd (CA) (HD) C.δ C.h0 C.hmono)
  refine ⟨(ntFiRFF C ntNodeDiscs_centre2 0).comp (P.comp R), fun ζ v ha hr => ?_⟩
  have h1 := hR ζ v hr
  have hm : R 0 v ∈ fibreSpace jStd (CA) C.δ C.h0 C.hmono :=
    formsSub_le jStd (CA) C.δ C.h0 C.hmono ⟨p1bvMl retrD ζ, by rw [p1bv_u0]; exact ha, h1⟩
  have h2 := ntRFB_rep (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre2 0 C.δ C.h0 C.hmono h1
  rw [p1bv_extForm] at h2
  have e : (P 0 (R 0 v)).1 = R 0 v := congrArg Subtype.val (hP _ hm)
  change IsFormRep (A := C.ntAtlas) _ (ntRFB (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre2 0
    C.δ C.h0 C.hmono 0 (P 0 (R 0 v)).1)
  rw [e]
  exact h2

end First

end GWMemoir
