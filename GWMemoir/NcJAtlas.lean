import GWMemoir.NcJReg
import GWMemoir.NcMapShift
import GWMemoir.NcGenFibre

/-!
# The section of the class `NcJData` at a smooth centre `u`: atlas, section and fibre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7), §2.4 (p. 51),
(4.2) (p. 102) and (4.28) (p. 124), on `sphere3`, for `Q = E` with `J(w) = Φ(λ w) J₀ Φ(λ w)⁻¹`
(`GWMemoir.NcJBase`), `ex = +`, and a smooth centre `u : S² → E` with no further condition.

## The section at `u`

`f_u(η)(y) = Γ(u(y) + η(y), u(y))⁻¹ ∂̄_J(u + η)(y)` (`NcJData.Fu`), `Γ` the complex transport of
`ex = +` (`Fu_apply_transport`).  With `a = λ(u(y))`, `t = λ(η(y))`:

* `Fu_eq`: `f_u(η) = Φ(a) C(t) Φ(a)⁻¹ ∂̄_J(u + η)`;
* `Fu_mem`: `f_u(η)(y)` is anti-linear for `(j, J(u(y)))`;
* `Fu_zero`: `f_u(0) = ∂̄_J u`.

## The atlas at `u` (independent of `J`)

`ncJ_atlas u A` is the atlas `A`, built at the constant centre, read at `u`; the charts of `E`
are global and its tangent coordinate changes are the identity (`ncJ_tcc`), so the
representatives at `u` are those at `0` and `ncJ_secSc_eq`: `H^{3,δ₀}_c(S², u*TQ)` at `u` is the
one at `0`.

## The fibre at `u`

Pointwise multiplication by `Φ(λ u)` carries forms anti-linear for `J₀` to forms anti-linear for
`J(u(y)) = Φ(λ u) J₀ Φ(λ u)⁻¹` (`Phi_mem`, `PhiInv_mem`).  So the fibre at `u` is an sc-subspace
(`formsDenseU`), `fibScU` is the fibre as an sc-Banach space, and `fibIso` is an sc-isomorphism
from the fibre at `0` onto the fibre at `u`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The atlas and the sc-spaces at the centre `u` -/

section Atlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The tangent coordinate changes of `E` are the identity. -/
lemma ncJ_tcc (a b c : E) :
    tangentCoordChange 𝓘(ℝ, E) a b c = ContinuousLinearMap.id ℝ E := by
  rw [tangentCoordChange_def]
  simp [fderivWithin_univ, chartAt_self_eq]

lemma ncJ_mem_source (a b : E) : a ∈ (extChartAt 𝓘(ℝ, E) b).source := by
  simp [chartAt_self_eq]

/-- **The atlas of semi-norms at the centre `u`**: the data of `A`, read at `u`.  The charts of
`E` are global, so the conditions on `u` hold. -/
def ncJ_atlas (u : Section E sphere3)
    (A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))) :
    SectionAtlas (E := E) sphere3 u where
  nd := A.nd
  center := A.center
  ε := A.ε
  ε_pos := A.ε_pos
  disc_chart i p hp := ⟨(A.disc_chart i p hp).1, ncJ_mem_source _ _⟩
  disc_avoid := A.disc_avoid
  nn := A.nn
  node := A.node
  hol := A.hol
  s0 := A.s0
  isHol := A.isHol
  neck_chart j p hp := ⟨(A.neck_chart j p hp).1, ncJ_mem_source _ _⟩
  node_nodal := A.node_nodal
  nodal_node := A.nodal_node
  cover := A.cover

variable (u : Section E sphere3)
  (A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E)))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

lemma ncJ_discRep (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) (η : Section E sphere3) :
    discRep (ncJ_atlas u A) i k η = discRep A i k η := by
  funext p; simp only [discRep, ncJ_tcc]; rfl

lemma ncJ_neckRep (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) (η : Section E sphere3) :
    neckRep (ncJ_atlas u A) j k η = neckRep A j k η := by
  funext p; simp only [neckRep, ncJ_tcc]; rfl

lemma ncJ_isRep_iff (η : Section E sphere3) (v : (blocks A δ h0 hmono) 0) :
    IsRep (A := ncJ_atlas u A) η v ↔ IsRep (A := A) η v := by
  have hd := ncJ_discRep u A (η := η)
  have hn := ncJ_neckRep u A (η := η)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i k => (h1 i k).trans (EventuallyEq.of_eq (hd i k)),
      fun j k => ⟨(h2 j k).1, (h2 j k).2.trans (EventuallyEq.of_eq (hn j k))⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i k => (h1 i k).trans (EventuallyEq.of_eq (hd i k).symm),
      fun j k => ⟨(h2 j k).1, (h2 j k).2.trans (EventuallyEq.of_eq (hn j k).symm)⟩⟩

lemma ncJ_isContSection_iff (η : Section E sphere3) :
    IsContSection u η ↔ IsContSection (fun _ : sphere3.S => (0 : E)) η := by
  unfold IsContSection
  simp only [ncJ_tcc]

/-- **`H^{3,δ₀}_c(S², u*TQ)` at `u` is the one at `0`** (`Q = E`, `TQ` trivial). -/
theorem ncJ_sectionsSub_eq :
    sectionsSub (ncJ_atlas u A) δ h0 hmono = sectionsSub A δ h0 hmono := by
  ext v
  constructor
  · rintro ⟨η, hc, hm, hr⟩
    exact ⟨η, (ncJ_isContSection_iff u η).1 hc, hm, (ncJ_isRep_iff u A δ h0 hmono η v).1 hr⟩
  · rintro ⟨η, hc, hm, hr⟩
    exact ⟨η, (ncJ_isContSection_iff u η).2 hc, hm, (ncJ_isRep_iff u A δ h0 hmono η v).2 hr⟩

theorem ncJ_sectionSpace_eq :
    sectionSpace (ncJ_atlas u A) δ h0 hmono = sectionSpace A δ h0 hmono := by
  unfold sectionSpace; rw [ncJ_sectionsSub_eq]; rfl

lemma ncJ_formAt (z : sphere3.S) (ξ : Form E sphere3) (y : sphere3.S) :
    formAt u z ξ y = formAt (fun _ : sphere3.S => (0 : E)) z ξ y := by
  simp only [formAt, ncJ_tcc]

lemma ncJ_formDiscRep (i : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E))
    (ξ : Form E sphere3) :
    formDiscRep (ncJ_atlas u A) i d k ξ = formDiscRep A i d k ξ := by
  funext p; simp only [formDiscRep, ncJ_formAt]; rfl

lemma ncJ_formNeckRep (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) (ξ : Form E sphere3) :
    formNeckRep (ncJ_atlas u A) j k ξ = formNeckRep A j k ξ := by
  funext p; simp only [formNeckRep, NodalSurface.formInPolar, ncJ_tcc]; rfl

lemma ncJ_isFormRep_iff (ξ : Form E sphere3) (v : (fibreBlocks A δ h0 hmono) 0) :
    IsFormRep (A := ncJ_atlas u A) ξ v ↔ IsFormRep (A := A) ξ v := by
  have hd := ncJ_formDiscRep u A (ξ := ξ)
  have hn := ncJ_formNeckRep u A (ξ := ξ)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i d k => (h1 i d k).trans (EventuallyEq.of_eq (hd i d k)),
      fun j k => (h2 j k).trans (EventuallyEq.of_eq (hn j k))⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i d k => (h1 i d k).trans (EventuallyEq.of_eq (hd i d k).symm),
      fun j k => (h2 j k).trans (EventuallyEq.of_eq (hn j k).symm)⟩

theorem ncJ_sectionsDense : SectionsDense (ncJ_atlas u A) δ h0 hmono := by
  unfold SectionsDense
  rw [ncJ_sectionSpace_eq]
  exact sphere3_sectionsDense (0 : E) A δ h0 hmono

/-- **The base at the centre `u`**: `H^{3,δ₀}_c(S², u*TQ)` with levels `H^{3+m,δ_m}`, built
with the atlas at `u`. -/
abbrev ncJ_secSc : ScBanach :=
  sectionSc (ncJ_atlas u A) δ h0 hmono (ncJ_sectionsDense u A δ h0 hmono)

theorem ncJ_secSc_eq : ncJ_secSc u A δ h0 hmono = secSc A δ h0 hmono :=
  ncMap_ofSubspace_congr (E := blocks A δ h0 hmono) (ncJ_sectionSpace_eq u A δ h0 hmono) _ _


end Atlas

namespace NcJData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (D : NcJData E)

/-! ## 2. The section at a centre `u` -/

section Sec

/-- **The filled section in the chart at the centre `u`** (Memoir (4.2), p. 102; (4.28), p. 124):
`f_u(η)(y) = Γ(u(y) + η(y), u(y))⁻¹ ∂̄_J(u + η)(y)`. -/
def Fu (u η : Section E sphere3) : Form E sphere3 :=
  fun y => Ring.inverse (gammaFlat D.acs (u y + η y) (u y)) ∘L sphere3.dbar D.acs (u + η) y

/-- `Γ(u + η, u)` is the complex transport of the local addition `ex = +` at `u(y)`, `v = η(y)`. -/
theorem Fu_apply_transport (u η : Section E sphere3) (y : sphere3.S) :
    D.Fu u η y = Ring.inverse ((modelLocalAddition E).transport D.acs (u y) (η y)) ∘L
      sphere3.dbar D.acs (u + η) y := by
  rw [modelLocalAddition_transport]; rfl

/-- `Γ(u + η, u)` as a unit, with inverse `Φ(a) C(t) Φ(a)⁻¹`. -/
def gamUnit (a t : ℝ) : (E →L[ℝ] E)ˣ where
  val := D.Phi a ∘L D.gam t ∘L D.PhiInv a
  inv := D.Phi a ∘L D.C t ∘L D.PhiInv a
  val_inv := by
    ext1 x
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, PhiInv_Phi_apply,
      gam_C_apply, Phi_PhiInv_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  inv_val := by
    ext1 x
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, PhiInv_Phi_apply,
      C_gam_apply, Phi_PhiInv_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]

/-- **The section at `u` in the frame `Φ(λ u)`**:
`f_u(η)(y) = Φ(a) C(t) Φ(a)⁻¹ ∂̄_J(u + η)(y)`, `a = λ(u(y))`, `t = λ(η(y))`. -/
theorem Fu_eq (u η : Section E sphere3) (y : sphere3.S) :
    D.Fu u η y = D.Phi (D.lam (u y)) ∘L D.C (D.lam (η y)) ∘L D.PhiInv (D.lam (u y)) ∘L
      sphere3.dbar D.acs (u + η) y := by
  have e : gammaFlat D.acs (u y + η y) (u y) =
      ((D.gamUnit (D.lam (u y)) (D.lam (η y)) : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) :=
    D.gammaFlat_add (u y) (η y)
  rw [Fu, e, Ring.inverse_unit]
  rfl

/-- **`f_u(η)` takes values in the fibre at `u`**: it is anti-linear for `(j, J(u(y)))`. -/
theorem Fu_mem (u η : Section E sphere3) (y : sphere3.S) :
    D.Fu u η y ∈ sphere3.antiLinearForms D.acs (u y) y := by
  have h := (NodalSurface.mem_antiLinearForms D.acs sphere3).1
    (NodalSurface.dbar_mem_antiLinearForms D.acs sphere3 (u + η) y)
  rw [NodalSurface.mem_antiLinearForms]
  intro v
  have hv := h v
  rw [show (u + η) y = u y + η y from rfl, acs_J, map_add] at hv
  rw [Fu_eq, acs_J]
  simp only [ContinuousLinearMap.comp_apply]
  rw [Jt_Phi, C_conj_apply, ← PhiInv_Jt_add, hv, map_neg, map_neg, map_neg]

/-- **At `η = 0` the section is `∂̄_J u`**: `Γ(u, u) = 1`. -/
theorem Fu_zero (u : Section E sphere3) : D.Fu u 0 = sphere3.dbar D.acs u := by
  funext y
  have h := D.Fu_eq u 0 y
  simp only [Pi.zero_apply, map_zero, C_zero, add_zero] at h
  rw [h]
  ext1 v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Phi_PhiInv_apply]

end Sec

/-! ## 3. The frame `Φ(λ u)` -/

section Frame

/-- `y ↦ Φ(λ(u(y)))`. -/
def Phiv (u : Section E sphere3) (y : sphere3.S) : E →L[ℝ] E := D.Phi (D.lam (u y))

/-- `y ↦ Φ(λ(u(y)))⁻¹`. -/
def PhiInvv (u : Section E sphere3) (y : sphere3.S) : E →L[ℝ] E := D.PhiInv (D.lam (u y))

variable {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

include hus in
lemma isSmoothMat_Phiv : IsSmoothMat (D.Phiv u) :=
  D.contDiff_Phi.comp_contMDiff (D.lam.contDiff.contMDiff.comp hus)

include hus in
lemma isSmoothMat_PhiInvv : IsSmoothMat (D.PhiInvv u) :=
  D.contDiff_PhiInv.comp_contMDiff (D.lam.contDiff.contMDiff.comp hus)

lemma PhiInvv_Phiv (y : sphere3.S) :
    (D.PhiInvv u y).comp (D.Phiv u y) = ContinuousLinearMap.id ℝ E :=
  D.PhiInv_Phi _

lemma Phiv_PhiInvv (y : sphere3.S) :
    (D.Phiv u y).comp (D.PhiInvv u y) = ContinuousLinearMap.id ℝ E :=
  D.Phi_PhiInv _

/-- `Φ(λ u)` carries forms anti-linear for `J₀` to forms anti-linear for `J(u(y))`. -/
lemma Phi_mem {L : E2 →L[ℝ] E} {y : sphere3.S}
    (h : L ∈ sphere3.antiLinearForms D.acs 0 y) :
    (D.Phiv u y).comp L ∈ sphere3.antiLinearForms D.acs (u y) y := by
  rw [NodalSurface.mem_antiLinearForms] at h ⊢
  intro v
  have hv := h v
  rw [acs_J_zero] at hv
  rw [acs_J]
  simp only [ContinuousLinearMap.comp_apply, Phiv, Jt_Phi]
  rw [hv, map_neg]

/-- `Φ(λ u)⁻¹` carries forms anti-linear for `J(u(y))` to forms anti-linear for `J₀`. -/
lemma PhiInv_mem {L : E2 →L[ℝ] E} {y : sphere3.S}
    (h : L ∈ sphere3.antiLinearForms D.acs (u y) y) :
    (D.PhiInvv u y).comp L ∈ sphere3.antiLinearForms D.acs 0 y := by
  rw [NodalSurface.mem_antiLinearForms] at h ⊢
  intro v
  have hv := h v
  rw [acs_J] at hv
  rw [acs_J_zero]
  simp only [ContinuousLinearMap.comp_apply, PhiInvv]
  rw [← PhiInv_Jt, hv, map_neg]

end Frame

/-! ## 4. The fibre at `u` -/

section Fibre

variable {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
  (A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E)))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

variable (u) in
/-- The representatives of the forms anti-linear for `J(u(y))`, in the fibre blocks of `A`. -/
abbrev formsSubU : Submodule ℝ ((fibreBlocks A δ h0 hmono) 0) :=
  formsSub D.acs (ncJ_atlas u A) δ h0 hmono

variable (u) in
/-- **The fibre at `u`, level `0`**, as a subspace of the fibre blocks of `A`. -/
abbrev fibreSpaceU : Submodule ℝ ((fibreBlocks A δ h0 hmono) 0) :=
  fibreSpace D.acs (ncJ_atlas u A) δ h0 hmono

lemma isClosed_fibreSpaceU :
    IsClosed (D.fibreSpaceU u A δ h0 hmono : Set ((fibreBlocks A δ h0 hmono) 0)) :=
  isClosed_fibreSpace D.acs (ncJ_atlas u A) δ h0 hmono

lemma fibreSpaceU_eq :
    D.fibreSpaceU u A δ h0 hmono = (D.formsSubU u A δ h0 hmono).topologicalClosure := rfl

/-- Multiplication by `Φ(λ u)` on the fibre blocks of level `n`. -/
abbrev mulPhi (n : ℕ) : (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  ncGen_mulF δ h0 hmono (D.isSmoothMat_Phiv hus) n

/-- Multiplication by `Φ(λ u)⁻¹` on the fibre blocks of level `n`. -/
abbrev mulPhiInv (n : ℕ) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  ncGen_mulF δ h0 hmono (D.isSmoothMat_PhiInvv hus) n

lemma formsSubU_iff (v : (fibreBlocks A δ h0 hmono) 0) :
    v ∈ D.formsSubU u A δ h0 hmono ↔
      ∃ ξ : Form E sphere3, (∀ y, ξ y ∈ sphere3.antiLinearForms D.acs (u y) y) ∧
        IsFormRep (A := A) ξ v := by
  constructor
  · rintro ⟨ξ, ha, hr⟩
    exact ⟨ξ, fun y => ha y (fun p hp => absurd hp (notMem_empty _)), (ncJ_isFormRep_iff u A δ h0
        hmono ξ v).1 hr⟩
  · rintro ⟨ξ, ha, hr⟩
    exact ⟨ξ, fun y _ => ha y, (ncJ_isFormRep_iff u A δ h0 hmono ξ v).2 hr⟩

lemma formsSub0_iff (v : (fibreBlocks A δ h0 hmono) 0) :
    v ∈ formsSub D.acs A δ h0 hmono ↔
      ∃ ξ : Form E sphere3, (∀ y, ξ y ∈ sphere3.antiLinearForms D.acs 0 y) ∧
        IsFormRep (A := A) ξ v := by
  constructor
  · rintro ⟨ξ, ha, hr⟩
    exact ⟨ξ, fun y => ha y (fun p hp => absurd hp (notMem_empty _)), hr⟩
  · rintro ⟨ξ, ha, hr⟩
    exact ⟨ξ, fun y _ => ha y, hr⟩

lemma mulPhi_formsSub {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ formsSub D.acs A δ h0 hmono) :
    D.mulPhi hus A δ h0 hmono 0 v ∈ D.formsSubU u A δ h0 hmono := by
  obtain ⟨ξ, ha, hr⟩ := (D.formsSub0_iff A δ h0 hmono v).1 hv
  exact (D.formsSubU_iff A δ h0 hmono _).2
    ⟨_, fun y => D.Phi_mem (ha y), ncGen_isFormRep_mulF δ h0 hmono _ hr⟩

lemma mulPhiInv_formsSub {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ D.formsSubU u A δ h0 hmono) :
    D.mulPhiInv hus A δ h0 hmono 0 v ∈ formsSub D.acs A δ h0 hmono := by
  obtain ⟨ξ, ha, hr⟩ := (D.formsSubU_iff A δ h0 hmono v).1 hv
  exact (D.formsSub0_iff A δ h0 hmono _).2
    ⟨_, fun y => D.PhiInv_mem (ha y), ncGen_isFormRep_mulF δ h0 hmono _ hr⟩

lemma ncJ_closure_mapsTo {S T : Set ((fibreBlocks A δ h0 hmono) 0)}
    (L : (fibreBlocks A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0)
    (h : ∀ x ∈ S, L x ∈ T) : ∀ x ∈ closure S, L x ∈ closure T := fun _ hx =>
  map_mem_closure L.continuous hx h

/-- **`Φ(λ u)` maps the fibre at `0` into the fibre at `u`.** -/
theorem mulPhi_mem {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ fibreSpace D.acs A δ h0 hmono) :
    D.mulPhi hus A δ h0 hmono 0 v ∈ D.fibreSpaceU u A δ h0 hmono := by
  have hv' : v ∈ closure (formsSub D.acs A δ h0 hmono : Set _) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  have := ncJ_closure_mapsTo A δ h0 hmono _
    (fun _ hx => D.mulPhi_formsSub hus A δ h0 hmono hx) v hv'
  change _ ∈ (((D.formsSubU u A δ h0 hmono).topologicalClosure :
    Submodule ℝ ((fibreBlocks A δ h0 hmono) 0)) : Set ((fibreBlocks A δ h0 hmono) 0))
  rw [Submodule.topologicalClosure_coe]; exact this

/-- **`Φ(λ u)⁻¹` maps the fibre at `u` into the fibre at `0`.** -/
theorem mulPhiInv_mem {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ D.fibreSpaceU u A δ h0 hmono) :
    D.mulPhiInv hus A δ h0 hmono 0 v ∈ fibreSpace D.acs A δ h0 hmono := by
  have hv' : v ∈ closure (D.formsSubU u A δ h0 hmono : Set _) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  have := ncJ_closure_mapsTo A δ h0 hmono _
    (fun _ hx => D.mulPhiInv_formsSub hus A δ h0 hmono hx) v hv'
  change _ ∈ (((formsSub D.acs A δ h0 hmono).topologicalClosure :
    Submodule ℝ ((fibreBlocks A δ h0 hmono) 0)) : Set ((fibreBlocks A δ h0 hmono) 0))
  rw [Submodule.topologicalClosure_coe]; exact this

lemma ncJ_eqOn_closure {S : Set ((fibreBlocks A δ h0 hmono) 0)}
    (L : (fibreBlocks A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0)
    (h : ∀ x ∈ S, L x = x) : ∀ x ∈ closure S, L x = x := fun _ hx =>
  (show EqOn L id S from h).closure L.continuous continuous_id hx

/-- `Φ Φ⁻¹ = 1` on the fibre at `u`. -/
theorem mulPhi_mulPhiInv {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ D.fibreSpaceU u A δ h0 hmono) :
    D.mulPhi hus A δ h0 hmono 0 (D.mulPhiInv hus A δ h0 hmono 0 v) = v := by
  have hv' : v ∈ closure (D.formsSubU u A δ h0 hmono : Set _) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  refine ncJ_eqOn_closure A δ h0 hmono
    ((D.mulPhi hus A δ h0 hmono 0).comp (D.mulPhiInv hus A δ h0 hmono 0)) ?_ v hv'
  intro x hx
  obtain ⟨ξ, -, hr⟩ := (D.formsSubU_iff A δ h0 hmono x).1 hx
  have h2 := ncGen_isFormRep_mulF δ h0 hmono (D.isSmoothMat_Phiv hus)
    (ncGen_isFormRep_mulF δ h0 hmono (D.isSmoothMat_PhiInvv hus) hr)
  have e : (fun y => (D.Phiv u y).comp ((D.PhiInvv u y).comp (ξ y))) = ξ := funext fun y => by
    rw [← ContinuousLinearMap.comp_assoc, D.Phiv_PhiInvv, ContinuousLinearMap.id_comp]
  rw [e] at h2
  exact h2.unique hr

/-- `Φ⁻¹ Φ = 1` on the fibre at `0`. -/
theorem mulPhiInv_mulPhi {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ fibreSpace D.acs A δ h0 hmono) :
    D.mulPhiInv hus A δ h0 hmono 0 (D.mulPhi hus A δ h0 hmono 0 v) = v := by
  have hv' : v ∈ closure (formsSub D.acs A δ h0 hmono : Set _) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  refine ncJ_eqOn_closure A δ h0 hmono
    ((D.mulPhiInv hus A δ h0 hmono 0).comp (D.mulPhi hus A δ h0 hmono 0)) ?_ v hv'
  intro x hx
  obtain ⟨ξ, -, hr⟩ := (D.formsSub0_iff A δ h0 hmono x).1 hx
  have h2 := ncGen_isFormRep_mulF δ h0 hmono (D.isSmoothMat_PhiInvv hus)
    (ncGen_isFormRep_mulF δ h0 hmono (D.isSmoothMat_Phiv hus) hr)
  have e : (fun y => (D.PhiInvv u y).comp ((D.Phiv u y).comp (ξ y))) = ξ := funext fun y => by
    rw [← ContinuousLinearMap.comp_assoc, D.PhiInvv_Phiv, ContinuousLinearMap.id_comp]
  rw [e] at h2
  exact h2.unique hr

include hus in
/-- **The fibre at an arbitrary smooth centre `u` is an sc-subspace of the fibre blocks.** -/
theorem isScSubspaceU :
    (fibreBlocks A δ h0 hmono).IsScSubspace (D.fibreSpaceU u A δ h0 hmono) :=
  ncGen_isScSubspace_of (sphere3_formsDense D.acs (0 : E) A δ h0 hmono)
    (D.isClosed_fibreSpaceU A δ h0 hmono)
    (D.mulPhi hus A δ h0 hmono) (D.mulPhiInv hus A δ h0 hmono)
    (ncGen_toBase_mulF δ h0 hmono _) (ncGen_toBase_mulF δ h0 hmono _)
    (fun _ hx => D.mulPhi_mem hus A δ h0 hmono hx)
    (fun _ hx => D.mulPhiInv_mem hus A δ h0 hmono hx)
    (fun _ hx => D.mulPhi_mulPhiInv hus A δ h0 hmono hx)

include hus in
/-- **`FormsDense` at an arbitrary smooth centre `u`**, with the atlas at `u`. -/
theorem formsDenseU : FormsDense D.acs (ncJ_atlas u A) δ h0 hmono :=
  D.isScSubspaceU hus A δ h0 hmono

/-- **The fibre at the centre `u`**: the forms along `u` anti-linear for `(j, J(u(y)))`, of class
`(2+m, δ_m)` on level `m`, built with the atlas `ncJ_atlas u A` (`fibScU_eq`). -/
abbrev fibScU : ScBanach :=
  (fibreBlocks A δ h0 hmono).ofSubspace (D.isScSubspaceU hus A δ h0 hmono)

/-- `fibScU` is the fibre sc-space `fibreSc` of the atlas at `u`. -/
theorem fibScU_eq :
    D.fibScU hus A δ h0 hmono = fibreSc D.acs (ncJ_atlas u A) δ h0 hmono
      (D.formsDenseU hus A δ h0 hmono) := rfl

lemma fibScU_coe_toBase (m : ℕ) (x : (D.fibScU hus A δ h0 hmono) m) :
    ((D.fibScU hus A δ h0 hmono).toBase m x).1 = (fibreBlocks A δ h0 hmono).toBase m x.1 :=
  (fibreBlocks A δ h0 hmono).ofSubspaceScale_coe_toBase
    (D.isClosed_fibreSpaceU A δ h0 hmono) m x

lemma fibScU_ext {m : ℕ} {x y : (D.fibScU hus A δ h0 hmono) m}
    (h : (fibreBlocks A δ h0 hmono).toBase m x.1 = (fibreBlocks A δ h0 hmono).toBase m y.1) :
    x = y :=
  (D.fibScU hus A δ h0 hmono).toBase_injective m
    (Subtype.ext (by rw [D.fibScU_coe_toBase, D.fibScU_coe_toBase]; exact h))

/-- `Φ(λ u)` on level `m`, from the fibre at `0` to the fibre at `u`. -/
def PhiLvl (m : ℕ) : (fibSc D.acs A δ h0 hmono) m →L[ℝ] (D.fibScU hus A δ h0 hmono) m :=
  ((D.mulPhi hus A δ h0 hmono m).comp
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace D.acs A δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (fibreBlocks A δ h0 hmono).toBase m (D.mulPhi hus A δ h0 hmono m x.1) ∈
        D.fibreSpaceU u A δ h0 hmono
      rw [ncGen_toBase_mulF]
      exact D.mulPhi_mem hus A δ h0 hmono x.2

/-- `Φ(λ u)⁻¹` on level `m`, from the fibre at `u` to the fibre at `0`. -/
def PhiInvLvl (m : ℕ) :
    (D.fibScU hus A δ h0 hmono) m →L[ℝ] (fibSc D.acs A δ h0 hmono) m :=
  ((D.mulPhiInv hus A δ h0 hmono m).comp
    ((fibreBlocks A δ h0 hmono).levelSub
      (D.fibreSpaceU u A δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (fibreBlocks A δ h0 hmono).toBase m (D.mulPhiInv hus A δ h0 hmono m x.1) ∈
        fibreSpace D.acs A δ h0 hmono
      rw [ncGen_toBase_mulF]
      exact D.mulPhiInv_mem hus A δ h0 hmono x.2

lemma PhiLvl_val (m : ℕ) (x : (fibSc D.acs A δ h0 hmono) m) :
    (D.PhiLvl hus A δ h0 hmono m x).1 = D.mulPhi hus A δ h0 hmono m x.1 := rfl

lemma PhiInvLvl_val (m : ℕ) (x : (D.fibScU hus A δ h0 hmono) m) :
    (D.PhiInvLvl hus A δ h0 hmono m x).1 = D.mulPhiInv hus A δ h0 hmono m x.1 := rfl

lemma PhiInvLvl_PhiLvl (m : ℕ) (x : (fibSc D.acs A δ h0 hmono) m) :
    D.PhiInvLvl hus A δ h0 hmono m (D.PhiLvl hus A δ h0 hmono m x) = x :=
  fibSc_ext D.acs A δ h0 hmono (by
    rw [D.PhiInvLvl_val, ncGen_toBase_mulF, D.PhiLvl_val, ncGen_toBase_mulF]
    exact D.mulPhiInv_mulPhi hus A δ h0 hmono x.2)

lemma PhiLvl_PhiInvLvl (m : ℕ) (x : (D.fibScU hus A δ h0 hmono) m) :
    D.PhiLvl hus A δ h0 hmono m (D.PhiInvLvl hus A δ h0 hmono m x) = x :=
  D.fibScU_ext hus A δ h0 hmono (by
    rw [D.PhiLvl_val, ncGen_toBase_mulF, D.PhiInvLvl_val, ncGen_toBase_mulF]
    exact D.mulPhi_mulPhiInv hus A δ h0 hmono x.2)

/-- **Multiplication by `Φ(λ u)` is an sc-isomorphism from the fibre at `0` onto the fibre at
`u`**, with inverse multiplication by `Φ(λ u)⁻¹`. -/
def fibIso : ScIso (fibSc D.acs A δ h0 hmono) (D.fibScU hus A δ h0 hmono) where
  lvl m := ContinuousLinearEquiv.equivOfInverse (D.PhiLvl hus A δ h0 hmono m)
    (D.PhiInvLvl hus A δ h0 hmono m) (D.PhiInvLvl_PhiLvl hus A δ h0 hmono m)
    (D.PhiLvl_PhiInvLvl hus A δ h0 hmono m)
  incl_comm m x := D.fibScU_ext hus A δ h0 hmono (by
    change (fibreBlocks A δ h0 hmono).toBase m ((fibreBlocks A δ h0 hmono).incl m
      (D.PhiLvl hus A δ h0 hmono (m + 1) x).1) =
        (fibreBlocks A δ h0 hmono).toBase m
          (D.PhiLvl hus A δ h0 hmono m ((fibSc D.acs A δ h0 hmono).incl m x)).1
    rw [show (fibreBlocks A δ h0 hmono).toBase m ((fibreBlocks A δ h0 hmono).incl m
      (D.PhiLvl hus A δ h0 hmono (m + 1) x).1) = (fibreBlocks A δ h0 hmono).toBase (m + 1)
        (D.PhiLvl hus A δ h0 hmono (m + 1) x).1 from rfl, D.PhiLvl_val, D.PhiLvl_val,
      ncGen_toBase_mulF, ncGen_toBase_mulF]
    rfl)

lemma fibIso_zero_val (x : (fibSc D.acs A δ h0 hmono) 0) :
    (D.fibIso hus A δ h0 hmono 0 x).1 = D.mulPhi hus A δ h0 hmono 0 x.1 := rfl

end Fibre

end NcJData

end GWMemoir
