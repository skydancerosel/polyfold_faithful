import GWMemoir.P1Ori31

/-!
# The orientation over the glued points and the complex orientation on the smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: the natural orientation) and Theorem 1.12 (p. 9), on the model of a family of charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`; 2021 book, Definitions 6.6.16 (p. 225) and 12.5.4 (p. 594).

`P1ohGlued` (`GWMemoir.P1Ori18`) asks for an orientation of `∂̄_J` over the glued points `R` of
the model, continuous, invariant under the morphisms between points of `R`, with the value
`p1OrMz p` at the points `(p, 0)` of `O_sm`.  By `GWMemoir.P1Ori31` such an orientation is the
complex orientation at every smooth point of `O_sm`, for the complex structures
`J_T = j ⊕ C_ξ⁻¹ j C_ξ`, `J_K ζ = -ζ ∘ j` (`p1okCxSm`).

* **`p1ok_model_cx`**: this on the model;
* `P1okSmCx 𝒥 o`: `o_x` is the complex orientation for `𝒥` at every smooth `x ∈ O_sm`;
* **`P1okNodal 𝒥`**: over the glued points of the nodal charts there is a continuous orientation
  which every morphism from `O_sm` reaches from the complex orientation, and which the morphisms
  between glued points of nodal charts preserve;
* **`p1ok_glued_iff_nodal`**: `P1ohGlued ↔ P1okNodal`.  The smooth chart and the values at `(p, 0)`
  do not enter the right-hand side any more except through the explicit complex orientation;
* `p1okNodal_nil`: `P1okNodal` holds on the family with the smooth chart alone.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint

noncomputable section

namespace GWMemoir

section Ep

universe u

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] {E : EpStrongBundle X B} {f : Obj → W}

/-- Over `R` the set `Lin(f, x)` has a complex linear member. -/
theorem p1ok_ex_cx {R : Set Obj} (𝒥 : P1ohCxStr E f R) (x : Obj) (hs : x ∈ X.PObj.smoothSet)
    (hx : x ∈ R) : ∃ L ∈ (orPt B x hs).linSet f, ∀ v, L (𝒥.JT x hs v) = 𝒥.JK x hs (L v) := by
  obtain ⟨L, hL, ha⟩ := 𝒥.lin x hs hx
  exact p1oh_exists_cx (orPt B x hs) (𝒥.JT_sq x hs hx) (𝒥.JK_sq x hs hx) hL ha

/-- `φ_* o = o'` from `(φ⁻¹)_* o' = o`. -/
theorem p1ok_orMor_of_inv (hF : E.IsScFredholmSectionFunctor f)
    (hsec : B.HasScPlusSectionsThrough) {φ : Mor} {x x' : Obj} (hx : X.src φ = x)
    (hx' : X.tgt φ = x') (hs : x ∈ X.PObj.smoothSet) (hs' : x' ∈ X.PObj.smoothSet)
    {o : Orx f hF.2 x hs} {o' : Orx f hF.2 x' hs'}
    (h : E.orMor hF hsec (X.inv φ) ((X.src_inv φ).trans hx') ((X.tgt_inv φ).trans hx) hs' hs o' =
      o) : E.orMor hF hsec φ hx hx' hs hs' o = o' := by
  rw [E.orMor_inv hF hsec hx hx' hs hs'] at h
  exact ((Equiv.symm_apply_eq _).1 h).symm

/-- A unit preserves every orientation. -/
theorem p1ok_orMor_unit (hF : E.IsScFredholmSectionFunctor f)
    (hsec : B.HasScPlusSectionsThrough) {φ : Mor} {x x' : Obj} (hu : φ = X.unit (X.src φ))
    (hx : X.src φ = x) (hx' : X.tgt φ = x') (hs : x ∈ X.PObj.smoothSet)
    (hs' : x' ∈ X.PObj.smoothSet) (o : ∀ x (hs : x ∈ X.PObj.smoothSet), Orx f hF.2 x hs) :
    E.orMor hF hsec φ hx hx' hs hs' (o x hs) = o x' hs' := by
  subst hx
  have ht : X.tgt φ = X.src φ := by
    conv_lhs => rw [hu]
    exact X.tgt_unit _
  obtain rfl : X.src φ = x' := ht.symm.trans hx'
  rw [E.orMor_unit hF hsec hu]
  rfl

end Ep

open Polyfold.GroupoidalCategory
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

section Model

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)
  (J : ∀ i (x : (p1gbΨ D In h322 i).O), (p1gbAllB N i).rep.L x →L[ℝ] (p1gbAllB N i).rep.L x)
  (hJ : ∀ y v, J .sm y v = -((1 : ℝ) • p1ordJL D In h322 y v))

local notation "MX" => p1ohMX D In h322 N hT
local notation "CR" => p1gb_crProps D In h322 hT (p1gbAll_chartCR N) k' δ'
local notation "LM" => p1onL (p1ori_isTame D In h322 N hT) (p1ori_bump D In h322 N hT)
  (p1ori_fredholmTame D In h322 N hT k' δ')
local notation "SM" => p1okSm D In h322 N hT
local notation "RR" => p1ohR D In h322 N hT
local notation "OT" => p1Or_fredholmTame D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d
  D.hδs D.rSm_le_reg
local notation "OBu" => p1Or_bump D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d

/-- **`o_x` is the complex orientation for `𝒥` at every smooth `x ∈ O_sm`.** -/
def P1okSmCx (𝒥 : P1okCxT D In h322 N hT k' δ') (o : P1Ori7Or D In h322 N hT k' δ') : Prop :=
  ∀ (x : (MX).Obj) (hx : x ∈ SM) (hs : x ∈ (MX).X.PObj.smoothSet) h,
    o x hs = p1ohOr (orPt (MX).B x hs)
      (p1ori_fredholmTame D In h322 N hT k' δ').toIsScFredholmSection
      (𝒥.JT_sq x hs hx) (𝒥.JK_sq x hs hx) h

/-- The orientation of the smooth chart with the complex values. -/
def p1okOsm := (p1ok_section_cx_exists D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d
  D.hδs D.rSm_le_reg).choose

/-- The orientation of the smooth chart carried to the model. -/
def p1okOc : P1Ori7Or D In h322 N hT k' δ' :=
  (p1oriL D In h322 N hT).pullOrx
    (p1ori_fredholmTame D In h322 N hT k' δ').toIsScFredholmSection
    (OT).toIsScFredholmSection (p1ori_hfL D In h322 N hT k' δ')
    (p1ori_bump D In h322 N hT).hasScPlusSectionsThrough (OBu).hasScPlusSectionsThrough
    (p1okOsm D)

theorem p1okOc_cont : IsContOrOn (LM) (SM) (p1okOc D In h322 N hT k' δ') :=
  p1ori7_contOr_sm D In h322 N hT k' δ' (p1ok_section_cx_exists D.hAs D.GS D.δs D.h0s D.hmonos
    D.rSm_pos D.rSm_le D.d D.hδs D.rSm_le_reg).choose_spec.1

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- The orientation carried from the smooth chart has the complex values on `O_sm`. -/
theorem p1okOc_cx : P1okSmCx D In h322 N hT k' δ'
    (p1okCxSm D In h322 N hT k' δ' J 1 (one_mul 1) hJ) (p1okOc D In h322 N hT k' δ') :=
  fun x hx hs h => (dif_pos hx).trans (p1okCxStr_or
    (p1ori_fredholmTame D In h322 N hT k' δ').toIsScFredholmSection
    (p1ori_bump D In h322 N hT).hasScPlusSectionsThrough
    (OT).toIsScFredholmSection (OBu).hasScPlusSectionsThrough (p1oriL D In h322 N hT)
    (p1ori_hfL D In h322 N hT k' δ') (p1okPy D) (p1okJTy D 1) (p1okJKy D 1)
    (p1okTy_sq D 1 (one_mul 1)) (p1okKy_sq D 1 (one_mul 1)) (p1okLy D 1)
    hx hs rfl (p1okJK_eq D In h322 N hT J 1 hJ x hx hs) _ _ h _
    ((p1ok_section_cx_exists D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs
      D.rSm_le_reg).choose_spec.2.2 _ _)).symm

theorem p1okOsm_mz (p : p1Conf3) (hp) :
    p1okOsm D (p1Mz D.hAs D.δs D.h0s D.hmonos D.rSm_pos p) hp =
      p1OrMz D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs D.rSm_le_reg p :=
  (p1ok_section_cx_exists D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs
    D.rSm_le_reg).choose_spec.2.1 p hp

/-- **The value of `o` at the points `(p, 0)` of `O_sm`**, as in `P1ohGlued`. -/
def P1okMzCl (o : P1Ori7Or D In h322 N hT k' δ') : Prop :=
  ∀ osm : ∀ y (hy : y ∈ (p1SmUnif D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d).P.smoothSet),
      Orx (p1OrSec D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d)
        (OT).toIsScFredholmSection y hy,
    (∀ p, osm (p1Mz D.hAs D.δs D.h0s D.hmonos D.rSm_pos p)
        (p1Mz_mem_smoothSet D.hAs D.δs D.h0s D.hmonos D.rSm_pos p) =
      p1OrMz D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs D.rSm_le_reg p) →
    ∀ p (hs : p1ohMz D In h322 N hT p ∈ (MX).X.PObj.smoothSet),
      o (p1ohMz D In h322 N hT p) hs = (p1oriL D In h322 N hT).orxVia
        (p1ori_fredholmTame D In h322 N hT k' δ').toIsScFredholmSection
        (OT).toIsScFredholmSection (p1ori_hfL D In h322 N hT k' δ')
        (p1ori_bump D In h322 N hT).hasScPlusSectionsThrough (OBu).hasScPlusSectionsThrough
        (p1ohMz_mem D In h322 N hT p) hs (osm ((p1oriL D In h322 N hT).ϕ _)
          (((p1oriL D In h322 N hT).mem_smoothSet_iff (p1ohMz_mem D In h322 N hT p)).1 hs))

/-- **On the model a continuous orientation over `O_sm` with the value `p1OrMz p` at `(p, 0)` is
the complex orientation at every smooth point of `O_sm`.** -/
theorem p1ok_model_cx {o : P1Ori7Or D In h322 N hT k' δ'} (ho : IsContOrOn (LM) (SM) o)
    (hmz : P1okMzCl D In h322 N hT k' δ' o) :
    P1okSmCx D In h322 N hT k' δ' (p1okCxSm D In h322 N hT k' δ' J 1 (one_mul 1) hJ) o :=
  fun x hx hs h => by
    refine (p1oh_sm_eq D In h322 N hT k' δ' ho (p1okOc_cont D In h322 N hT k' δ')
      (fun p hp => ?_) x hx hs).trans (p1okOc_cx D In h322 N hT k' δ' J hJ x hx hs h)
    refine (hmz (p1okOsm D) (fun p => p1okOsm_mz D p _) p hp).trans (Eq.symm ?_)
    exact dif_pos (p1ohMz_mem D In h322 N hT p)

/-- **The orientation over the glued points of the nodal charts**, for complex structures `𝒥` over
`O_sm`: an orientation `o`, on `O_sm` the complex orientation for `𝒥`, which is continuous over
the glued points of the nodal charts and carried to itself by every morphism `x → x'` between
glued points for which `x'` lies in a nodal chart. -/
def P1okNodal (𝒥 : P1okCxT D In h322 N hT k' δ') : Prop :=
  ∃ o : P1Ori7Or D In h322 N hT k' δ', P1okSmCx D In h322 N hT k' δ' 𝒥 o ∧
    IsContOrOn (LM) ((RR) ∩ (SM)ᶜ) o ∧
    ∀ (φ : (MX).Mor) {x x' : (MX).Obj} (hx : (MX).X.src φ = x) (hx' : (MX).X.tgt φ = x')
      (hs : x ∈ (MX).X.PObj.smoothSet) (hs' : x' ∈ (MX).X.PObj.smoothSet),
      x ∈ RR → x' ∈ RR → x' ∉ SM →
        (MX).E.orMor (dbarFunctor_mem_fredholm (CR))
          (p1ori_bump D In h322 N hT).hasScPlusSectionsThrough φ hx hx' hs hs' (o x hs) = o x' hs'

theorem p1ok_isClopen_sm : IsClopen (SM) := isClopen_range_sigmaMk

/-- **From the glued points to the nodal charts.** -/
theorem p1ok_nodal_of_glued (H : P1ohGlued D In h322 N hT k' δ') :
    P1okNodal D In h322 N hT k' δ' (p1okCxSm D In h322 N hT k' δ' J 1 (one_mul 1) hJ) := by
  obtain ⟨o, hc, hinv, hmz⟩ := H
  have hcl := p1ok_isClopen_sm D In h322 N hT
  exact ⟨o, p1ok_model_cx D In h322 N hT k' δ' J hJ
      (hc.mono_or hcl.isOpen (p1oh_sm_subset D In h322 N hT)) hmz,
    hc.mono_or (hc.1.inter hcl.compl.isOpen) inter_subset_left,
    fun φ x x' hx hx' hs hs' h h' _ => hinv φ hx hx' hs hs' h h'⟩

/-- **From the nodal charts to the glued points.** -/
theorem p1ok_glued_of_nodal
    (H : P1okNodal D In h322 N hT k' δ' (p1okCxSm D In h322 N hT k' δ' J 1 (one_mul 1) hJ)) :
    P1ohGlued D In h322 N hT k' δ' := by
  obtain ⟨o, hsm, hc, hinv⟩ := H
  have hcl := p1ok_isClopen_sm D In h322 N hT
  have hcs : IsContOrOn (LM) (SM) o := (p1okOc_cont D In h322 N hT k' δ').congr_or
    fun x hx hs => (p1okOc_cx D In h322 N hT k' δ' J hJ x hx hs
      (p1ok_ex_cx _ x hs hx)).trans (hsm x hx hs _).symm
  have hne : ∀ (φ : (MX).Mor) {x x' : (MX).Obj} (hx : (MX).X.src φ = x)
      (hx' : (MX).X.tgt φ = x') (hs : x ∈ (MX).X.PObj.smoothSet)
      (hs' : x' ∈ (MX).X.PObj.smoothSet), x ∈ RR → x' ∈ RR →
        (MX).E.orMor (dbarFunctor_mem_fredholm (CR))
          (p1ori_bump D In h322 N hT).hasScPlusSectionsThrough φ hx hx' hs hs' (o x hs) =
            o x' hs' := by
    intro φ x x' hx hx' hs hs' h h'
    by_cases hS' : x' ∈ SM
    · by_cases hS : x ∈ SM
      · exact p1ok_orMor_unit _ _ (p1ok_unit D In h322 N hT φ (hx.symm ▸ hS) (hx'.symm ▸ hS'))
          hx hx' hs hs' o
      · exact p1ok_orMor_of_inv _ _ hx hx' hs hs' (hinv _ _ _ hs' hs h' h hS)
    · exact hinv φ hx hx' hs hs' h h' hS'
  refine ⟨o, isContOrOn_of_local_or (p1oh_thin D In h322 N hT).isOpen fun x hx _ => ?_, hne,
    fun osm hosm p hs => ?_⟩
  · by_cases hS : x ∈ SM
    · exact ⟨SM, hS, hcs⟩
    · exact ⟨(RR) ∩ (SM)ᶜ, mem_inter hx hS, hc⟩
  · have hex := p1ok_ex_cx (p1okCxSm D In h322 N hT k' δ' J 1 (one_mul 1) hJ) _ hs
      (p1ohMz_mem D In h322 N hT p)
    exact (hsm _ (p1ohMz_mem D In h322 N hT p) hs hex).trans
      (p1okCxSm_mz D In h322 N hT k' δ' J hJ p hs osm (hosm p) hex)

/-- **The orientation over the glued points of the model is an orientation over the glued points
of the nodal charts compatible with the complex orientation of `O_sm`.** -/
theorem p1ok_glued_iff_nodal : P1ohGlued D In h322 N hT k' δ' ↔
    P1okNodal D In h322 N hT k' δ' (p1okCxSm D In h322 N hT k' δ' J 1 (one_mul 1) hJ) :=
  ⟨p1ok_nodal_of_glued D In h322 N hT k' δ' J hJ, p1ok_glued_of_nodal D In h322 N hT k' δ' J hJ⟩

end Model

/-- **`P1okNodal` can be met**: on the family with the smooth chart alone. -/
theorem p1okNodal_nil (D : P1GData2 0 0 0) (In : P1G2TransIn D)
    (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
    (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)
    (J : ∀ i (x : (p1gbΨ D In h322 i).O), (p1gbAllB N i).rep.L x →L[ℝ] (p1gbAllB N i).rep.L x)
    (hJ : ∀ y v, J .sm y v = -((1 : ℝ) • p1ordJL D In h322 y v)) :
    P1okNodal D In h322 N hT k' δ' (p1okCxSm D In h322 N hT k' δ' J 1 (one_mul 1) hJ) :=
  p1ok_nodal_of_glued D In h322 N hT k' δ' J hJ (p1ohGlued_nil D In h322 N hT k' δ')

end GWMemoir
