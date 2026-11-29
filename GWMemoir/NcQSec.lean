import GWMemoir.NcQBase
import GWMemoir.NcAnyLocMain

/-!
# The section spaces and the fibres along a centre in an open `V ⊊ E`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7) and §3.1
(pp. 66–68), for `sphere3`, `Q = V` open in `E` and a centre `u : S² → V`.

The atlas `A` of `sphere3`, built at the constant centre `0` of `E`, is read at `u`
(`ncQ_atlas`): the chart of `V` is global.  The tangent coordinate changes of `V` and of `E` are
the identity (`GWMemoir.ncQ_tcc`, `GWMemoir.ncJ_tcc`), so the representatives of a section of
`u*TV` are those of the same section of `(ι ∘ u)*TE`, `ι : V → E` the inclusion.  Hence

* `ncQ_secSc_eq`: `H^{3,δ₀}_c(S², u*TV)` is `H^{3,δ₀}_c(S², (ι ∘ u)*TE)`;
* `ncQ_fibreSpace_eq`: if `J_V(u(y)) = J(u(y))` for all `y`, the fibre at `u` for `J_V` is the
  fibre at `ι ∘ u` for `J`, and `ncQ_formsDense`, `ncQ_fibreSc_eq` follow.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : TopologicalSpace.Opens E}

lemma ncQ_mem_source (a b : V) : a ∈ (extChartAt 𝓘(ℝ, E) b).source := by
  rw [extChartAt_source]; exact ncQ_mem_chart_source a b

/-- **The atlas of semi-norms at a centre `u : S² → V`**: the data of `A`, read at `u`. -/
def ncQ_atlas (u : sphere3.S → V) (A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))) :
    SectionAtlas (E := E) sphere3 u where
  nd := A.nd
  center := A.center
  ε := A.ε
  ε_pos := A.ε_pos
  disc_chart i p hp := ⟨(A.disc_chart i p hp).1, ncQ_mem_source _ _⟩
  disc_avoid := A.disc_avoid
  nn := A.nn
  node := A.node
  hol := A.hol
  s0 := A.s0
  isHol := A.isHol
  neck_chart j p hp := ⟨(A.neck_chart j p hp).1, ncQ_mem_source _ _⟩
  node_nodal := A.node_nodal
  nodal_node := A.nodal_node
  cover := A.cover

variable (u : sphere3.S → V) (A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E)))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

lemma ncQ_discRep (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) (η : Section E sphere3) :
    discRep (ncQ_atlas u A) i k η = discRep A i k η := by
  funext p; simp only [discRep, ncQ_tcc, ncJ_tcc]; rfl

lemma ncQ_neckRep (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) (η : Section E sphere3) :
    neckRep (ncQ_atlas u A) j k η = neckRep A j k η := by
  funext p; simp only [neckRep, ncQ_tcc, ncJ_tcc]; rfl

lemma ncQ_isRep_iff (η : Section E sphere3) (v : (blocks A δ h0 hmono) 0) :
    IsRep (A := ncQ_atlas u A) η v ↔ IsRep (A := A) η v := by
  have hd := ncQ_discRep u A (η := η)
  have hn := ncQ_neckRep u A (η := η)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i k => (h1 i k).trans (EventuallyEq.of_eq (hd i k)),
      fun j k => ⟨(h2 j k).1, (h2 j k).2.trans (EventuallyEq.of_eq (hn j k))⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i k => (h1 i k).trans (EventuallyEq.of_eq (hd i k).symm),
      fun j k => ⟨(h2 j k).1, (h2 j k).2.trans (EventuallyEq.of_eq (hn j k).symm)⟩⟩

lemma ncQ_isContSection_iff (η : Section E sphere3) :
    IsContSection u η ↔ IsContSection (fun _ : sphere3.S => (0 : E)) η := by
  unfold IsContSection
  simp only [ncQ_tcc, ncJ_tcc]

theorem ncQ_sectionsSub_eq :
    sectionsSub (ncQ_atlas u A) δ h0 hmono = sectionsSub A δ h0 hmono := by
  ext v
  constructor
  · rintro ⟨η, hc, hm, hr⟩
    exact ⟨η, (ncQ_isContSection_iff u η).1 hc, hm, (ncQ_isRep_iff u A δ h0 hmono η v).1 hr⟩
  · rintro ⟨η, hc, hm, hr⟩
    exact ⟨η, (ncQ_isContSection_iff u η).2 hc, hm, (ncQ_isRep_iff u A δ h0 hmono η v).2 hr⟩

theorem ncQ_sectionSpace_eq :
    sectionSpace (ncQ_atlas u A) δ h0 hmono = sectionSpace A δ h0 hmono := by
  unfold sectionSpace; rw [ncQ_sectionsSub_eq]; rfl

theorem ncQ_sectionsDense : SectionsDense (ncQ_atlas u A) δ h0 hmono := by
  unfold SectionsDense
  rw [ncQ_sectionSpace_eq]
  exact sphere3_sectionsDense (0 : E) A δ h0 hmono

/-- **`H^{3,δ₀}_c(S², u*TV)`**, levels `H^{3+m,δ_m}`, built with the atlas at `u`. -/
abbrev ncQ_secSc : ScBanach :=
  sectionSc (ncQ_atlas u A) δ h0 hmono (ncQ_sectionsDense u A δ h0 hmono)

/-- **`H^{3,δ₀}_c(S², u*TV)` is `H^{3,δ₀}_c(S², (ι ∘ u)*TE)`.** -/
theorem ncQ_secSc_eq :
    ncQ_secSc u A δ h0 hmono = ncJ_secSc (Subtype.val ∘ u) A δ h0 hmono :=
  ncMap_ofSubspace_congr (E := blocks A δ h0 hmono)
    ((ncQ_sectionSpace_eq u A δ h0 hmono).trans
      (ncJ_sectionSpace_eq (Subtype.val ∘ u) A δ h0 hmono).symm) _ _

lemma ncQ_formAt (z : sphere3.S) (ξ : Form E sphere3) (y : sphere3.S) :
    formAt u z ξ y = formAt (fun _ : sphere3.S => (0 : E)) z ξ y := by
  simp only [formAt, ncQ_tcc, ncJ_tcc]

lemma ncQ_formDiscRep (i : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E))
    (ξ : Form E sphere3) :
    formDiscRep (ncQ_atlas u A) i d k ξ = formDiscRep A i d k ξ := by
  funext p; simp only [formDiscRep, ncQ_formAt]; rfl

lemma ncQ_formNeckRep (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) (ξ : Form E sphere3) :
    formNeckRep (ncQ_atlas u A) j k ξ = formNeckRep A j k ξ := by
  funext p; simp only [formNeckRep, NodalSurface.formInPolar, ncQ_tcc, ncJ_tcc]; rfl

lemma ncQ_isFormRep_iff (ξ : Form E sphere3) (v : (fibreBlocks A δ h0 hmono) 0) :
    IsFormRep (A := ncQ_atlas u A) ξ v ↔ IsFormRep (A := A) ξ v := by
  have hd := ncQ_formDiscRep u A (ξ := ξ)
  have hn := ncQ_formNeckRep u A (ξ := ξ)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i d k => (h1 i d k).trans (EventuallyEq.of_eq (hd i d k)),
      fun j k => (h2 j k).trans (EventuallyEq.of_eq (hn j k))⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i d k => (h1 i d k).trans (EventuallyEq.of_eq (hd i d k).symm),
      fun j k => (h2 j k).trans (EventuallyEq.of_eq (hn j k).symm)⟩

/-- The representatives at `u : S² → V` are those at `ι ∘ u : S² → E`. -/
lemma ncQ_isFormRep_iff' (ξ : Form E sphere3) (v : (fibreBlocks A δ h0 hmono) 0) :
    IsFormRep (A := ncQ_atlas u A) ξ v ↔ IsFormRep (A := ncJ_atlas (Subtype.val ∘ u) A) ξ v :=
  (ncQ_isFormRep_iff u A δ h0 hmono ξ v).trans
    (ncJ_isFormRep_iff (Subtype.val ∘ u) A δ h0 hmono ξ v).symm

lemma ncQ_isRep_iff' (η : Section E sphere3) (v : (blocks A δ h0 hmono) 0) :
    IsRep (A := ncQ_atlas u A) η v ↔ IsRep (A := ncJ_atlas (Subtype.val ∘ u) A) η v :=
  (ncQ_isRep_iff u A δ h0 hmono η v).trans
    (ncJ_isRep_iff (Subtype.val ∘ u) A δ h0 hmono η v).symm

lemma ncQ_isContSection_iff' (η : Section E sphere3) :
    IsContSection u η ↔ IsContSection (Subtype.val ∘ u) η :=
  (ncQ_isContSection_iff u η).trans (ncJ_isContSection_iff (Subtype.val ∘ u) η).symm

variable {u}

/-- If `J_V(u(y)) = J(u(y))` for all `y`, the forms anti-linear along `u` for `J_V` are those
anti-linear along `ι ∘ u` for `J`. -/
theorem ncQ_formsSub_eq {JV : AlmostComplexStructure E V} {J : AlmostComplexStructure E E}
    (hJ : ∀ y, JV.J (u y) = J.J (u y)) :
    formsSub JV (ncQ_atlas u A) δ h0 hmono =
      formsSub J (ncJ_atlas (Subtype.val ∘ u) A) δ h0 hmono := by
  ext v
  constructor <;> rintro ⟨ξ, ha, hv⟩
  · refine ⟨ξ, fun x hx => ?_, (ncQ_isFormRep_iff' u A δ h0 hmono ξ v).1 hv⟩
    have h := ha x hx
    change (JV.J (u x)).comp (ξ x) = _ at h
    change (J.J (u x)).comp (ξ x) = _
    rwa [← hJ]
  · refine ⟨ξ, fun x hx => ?_, (ncQ_isFormRep_iff' u A δ h0 hmono ξ v).2 hv⟩
    have h := ha x hx
    change (J.J (u x)).comp (ξ x) = _ at h
    change (JV.J (u x)).comp (ξ x) = _
    rwa [hJ]

theorem ncQ_fibreSpace_eq {JV : AlmostComplexStructure E V} {J : AlmostComplexStructure E E}
    (hJ : ∀ y, JV.J (u y) = J.J (u y)) :
    fibreSpace JV (ncQ_atlas u A) δ h0 hmono =
      fibreSpace J (ncJ_atlas (Subtype.val ∘ u) A) δ h0 hmono :=
  congrArg Submodule.topologicalClosure (ncQ_formsSub_eq A δ h0 hmono hJ)

theorem ncQ_formsDense {JV : AlmostComplexStructure E V} {J : AlmostComplexStructure E E}
    (hJ : ∀ y, JV.J (u y) = J.J (u y))
    (hd : FormsDense J (ncJ_atlas (Subtype.val ∘ u) A) δ h0 hmono) :
    FormsDense JV (ncQ_atlas u A) δ h0 hmono := by
  unfold FormsDense
  rw [ncQ_fibreSpace_eq A δ h0 hmono hJ]
  exact hd

theorem ncQ_fibreSc_eq {JV : AlmostComplexStructure E V} {J : AlmostComplexStructure E E}
    (hJ : ∀ y, JV.J (u y) = J.J (u y))
    (hd : FormsDense J (ncJ_atlas (Subtype.val ∘ u) A) δ h0 hmono) :
    fibreSc JV (ncQ_atlas u A) δ h0 hmono (ncQ_formsDense A δ h0 hmono hJ hd) =
      fibreSc J (ncJ_atlas (Subtype.val ∘ u) A) δ h0 hmono hd :=
  ncMap_ofSubspace_congr (E := fibreBlocks A δ h0 hmono)
    (ncQ_fibreSpace_eq A δ h0 hmono hJ) _ _

end GWMemoir
