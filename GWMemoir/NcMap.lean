import GWMemoir.NcMapShift
import GWMemoir.NcSmoothPts
import GWMemoir.NcFrozenReg

/-!
# The Cauchy–Riemann section at a nonconstant centre `u`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), (4.28)
(p. 124), on `sphere3`, `Q = ℝ⁴` with the non-integrable `J = jR4`, the local addition
`ex = +`, and a smooth centre `u : S² → ℝ⁴` that need not be constant or `J`-holomorphic.

## The section at `u`

Sections of `u*TQ` are maps `S² → ℝ⁴`, the chart is `η ↦ u + η`, and the section is

  `f_u(η)(y) = Γ(u(y) + η(y), u(y))⁻¹ ∂̄_J(u + η)(y)`

(`ncMapF`), `Γ` the complex transport of `ex = +` (`ncMapF_apply_transport`).  For every `u`,
`f_u(η)(y)` is anti-linear for `(j, J(u(y)))` whenever `Γ` is invertible there
(`ncMapF_mem_of_isUnit`), and `f_u(0) = ∂̄_J u` (`ncMapF_zero`).

## Centres in the hyperplane `y₂ = 0`

`jR4` depends only on the coordinate `y₂` (`jR4_J_apply`), so it is invariant under translations
in the hyperplane `{y₂ = 0}`.  For a centre `u` with values there (`NcMapFlat u`):

* `J(u(y) + e) = J(e)` and `Γ(u + η, u) = Γ(u + η, 0)`, so **`f_u(η) = f_0(u + η)`**
  (`ncMapF_eq`), with `f_0 = ncF` the section at the constant centre of
  `GWMemoir.NonconstSection`;
* the fibre at `u` is the fibre at `0` (`ncMap_antiLinearForms_eq`);
* `ncMapF_mem`: `f_u(η)` takes values in the fibre at `u`;
* `hasDerivAt_ncMapF`: the derivative along a smooth `ξ` is `D₃f_0(u + η) ξ` (memoir (4.29)).

## The sc-spaces at `u`

`ncMap_atlas u A` is the atlas of semi-norms `A` (built at the constant centre) read at the
centre `u`: the charts of `ℝ⁴` are global, so every condition on `u` holds.  The local
representatives at `u` are those at `0` (the tangent coordinate changes of `ℝ⁴` are the
identity, `ncMap_tcc`), so

* `ncMap_sectionSpace_eq`: `H^{3,δ₀}_c(S², u*TQ)` at `u` is the one at `0`;
* `ncMap_fibreSpace_eq` (for `NcMapFlat u`): the fibre at `u` is the one at `0`;
* `ncMap_secSc`, `ncMap_fibSc`: the sc-spaces at `u`, built with `ncMap_atlas u A`, and
  `ncMap_secSc_eq`, `ncMap_fibSc_eq`: they are those at `0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The section at a centre `u` -/

section Sec

/-- **The filled section in the chart at the centre `u`** (Memoir (4.2), p. 102; (4.28), p. 124)
for `Q = ℝ⁴`, `J = jR4`, `ex = +`: `f_u(η)(y) = Γ(u(y) + η(y), u(y))⁻¹ ∂̄_J(u + η)(y)`. -/
def ncMapF (u η : Section Euc4 sphere3) : Form Euc4 sphere3 :=
  fun y => Ring.inverse (gammaFlat jR4 (u y + η y) (u y)) ∘L sphere3.dbar jR4 (u + η) y

/-- `Γ(u + η, u)` is the complex transport of the local addition `ex = +` at `u(y)`, `v = η(y)`. -/
theorem ncMapF_apply_transport (u η : Section Euc4 sphere3) (y : sphere3.S) :
    ncMapF u η y = Ring.inverse ((modelLocalAddition Euc4).transport jR4 (u y) (η y)) ∘L
      sphere3.dbar jR4 (u + η) y := by
  rw [modelLocalAddition_transport]; rfl

/-- **`f_u(η)` lies in the fibre at `u`** wherever `Γ(u + η, u)` is invertible: it is anti-linear
for `(j, J(u(y)))`. -/
theorem ncMapF_mem_of_isUnit (u η : Section Euc4 sphere3) (y : sphere3.S)
    (hU : IsUnit (gammaFlat jR4 (u y + η y) (u y))) :
    ncMapF u η y ∈ sphere3.antiLinearForms jR4 (u y) y := by
  obtain ⟨Γ, hΓ⟩ := hU
  have h := (NodalSurface.mem_antiLinearForms jR4 sphere3).1
    (NodalSurface.dbar_mem_antiLinearForms jR4 sphere3 (u + η) y)
  have hc := gammaFlat_comp jR4 (u y + η y) (u y)
  rw [← hΓ] at hc
  have hl : ∀ x, ((Γ⁻¹ : (Euc4 →L[ℝ] Euc4)ˣ) : Euc4 →L[ℝ] Euc4) ((Γ : Euc4 →L[ℝ] Euc4) x) = x :=
    fun x => by
      have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) Γ.inv_mul
      exact this
  have hr : ∀ x, (Γ : Euc4 →L[ℝ] Euc4) (((Γ⁻¹ : (Euc4 →L[ℝ] Euc4)ˣ) : Euc4 →L[ℝ] Euc4) x) = x :=
    fun x => by
      have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) Γ.mul_inv
      exact this
  have hc' : (jR4.J (u y)) ∘L (Γ⁻¹ : (Euc4 →L[ℝ] Euc4)ˣ) =
      ((Γ⁻¹ : (Euc4 →L[ℝ] Euc4)ˣ) : Euc4 →L[ℝ] Euc4) ∘L jR4.J (u y + η y) := by
    ext1 x
    have e1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 =>
      ((Γ⁻¹ : (Euc4 →L[ℝ] Euc4)ˣ) : Euc4 →L[ℝ] Euc4) (L (((Γ⁻¹ : (Euc4 →L[ℝ] Euc4)ˣ) :
        Euc4 →L[ℝ] Euc4) x))) hc
    simp only [ContinuousLinearMap.comp_apply, hl, hr] at e1
    simpa only [ContinuousLinearMap.comp_apply] using e1
  rw [NodalSurface.mem_antiLinearForms]
  intro v
  rw [ncMapF, ← hΓ, Ring.inverse_unit]
  have hv := congrArg (fun L => L (sphere3.dbar jR4 (u + η) y v)) hc'
  simp only [ContinuousLinearMap.comp_apply] at hv ⊢
  rw [hv, show (u + η) y = u y + η y from rfl] at *
  rw [h, map_neg]

/-- **At `η = 0` the section is `∂̄_J u`**: `Γ(u, u) = 1`. -/
theorem ncMapF_zero (u : Section Euc4 sphere3) : ncMapF u 0 = sphere3.dbar jR4 u := by
  funext y
  have hg : gammaFlat jR4 (u y) (u y) = ContinuousLinearMap.id ℝ Euc4 := by
    have hsq := jR4.sq (u y)
    ext v i
    have := congrArg (fun L => L v) hsq
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply] at this
    simp only [gammaFlat, complexPart, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, this]
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul]
    ring
  simp only [ncMapF, Pi.zero_apply, add_zero, hg]
  rw [show (ContinuousLinearMap.id ℝ Euc4) = ((1 : (Euc4 →L[ℝ] Euc4)ˣ) : Euc4 →L[ℝ] Euc4) from rfl,
    Ring.inverse_unit]
  rfl

/-- **The centre lies in the hyperplane `y₂ = 0`**, along whose translations `jR4` is
invariant. -/
def NcMapFlat (u : Section Euc4 sphere3) : Prop := ∀ y, u y 2 = 0

variable {u : Section Euc4 sphere3} (hu : NcMapFlat u)

include hu in
lemma ncMap_J_add (y : sphere3.S) (e : Euc4) : jR4.J (u y + e) = jR4.J e := by
  rw [jR4_J_apply, jR4_J_apply, PiLp.add_apply, hu y, zero_add]

include hu in
lemma ncMap_J_centre (y : sphere3.S) : jR4.J (u y) = jR4.J 0 := by
  simpa using ncMap_J_add hu y 0

include hu in
/-- **At a centre in the hyperplane, `f_u(η) = f_0(u + η)`.** -/
theorem ncMapF_eq (η : Section Euc4 sphere3) : ncMapF u η = ncF (u + η) := by
  funext y
  simp only [ncMapF, ncF, gammaFlat, ncMap_J_centre hu y]
  rfl

include hu in
/-- At such a centre the fibre is the fibre at `0`. -/
theorem ncMap_antiLinearForms_eq (y : sphere3.S) :
    sphere3.antiLinearForms jR4 (u y) y = sphere3.antiLinearForms jR4 0 y := by
  ext L
  rw [NodalSurface.mem_antiLinearForms, NodalSurface.mem_antiLinearForms, ncMap_J_centre hu y]

include hu in
/-- **`f_u(η)` takes values in the fibre at `u`.** -/
theorem ncMapF_mem (η : Section Euc4 sphere3) (y : sphere3.S) :
    ncMapF u η y ∈ sphere3.antiLinearForms jR4 (u y) y := by
  rw [ncMap_antiLinearForms_eq hu, ncMapF_eq hu]
  exact ncF_mem _ y

include hu in
/-- **The linearization at the centre `u`** (Memoir (4.29), p. 124): for smooth `u`, `η`, `ξ`,
`d/ds f_u(η + sξ)(y)` at `s = 0` is `D₃f_0(u + η) ξ (y)`. -/
theorem hasDerivAt_ncMapF (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ u)
    {η ξ : Section Euc4 sphere3} (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ η)
    (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ ξ) (y : sphere3.S) :
    HasDerivAt (fun s : ℝ => ncMapF u (η + s • ξ) y) (ncLin (u + η) ξ y) 0 := by
  have h := hasDerivAt_ncF (hus.add hη) hξ y
  simp only [ncMapF_eq hu, ← add_assoc]
  exact h

end Sec

/-! ## 2. The atlas and the sc-spaces at the centre `u` -/

section Atlas

/-- The tangent coordinate changes of `ℝ⁴` are the identity. -/
lemma ncMap_tcc (a b c : Euc4) :
    tangentCoordChange 𝓘(ℝ, Euc4) a b c = ContinuousLinearMap.id ℝ Euc4 := by
  rw [tangentCoordChange_def]
  simp [fderivWithin_univ, chartAt_self_eq]

lemma ncMap_mem_source (a b : Euc4) : a ∈ (extChartAt 𝓘(ℝ, Euc4) b).source := by
  simp [chartAt_self_eq]

/-- **The atlas of semi-norms at the centre `u`**: the data of `A`, read at `u`.  The charts of
`ℝ⁴` are global, so the conditions on `u` hold. -/
def ncMap_atlas (u : Section Euc4 sphere3)
    (A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))) :
    SectionAtlas (E := Euc4) sphere3 u where
  nd := A.nd
  center := A.center
  ε := A.ε
  ε_pos := A.ε_pos
  disc_chart i p hp := ⟨(A.disc_chart i p hp).1, ncMap_mem_source _ _⟩
  disc_avoid := A.disc_avoid
  nn := A.nn
  node := A.node
  hol := A.hol
  s0 := A.s0
  isHol := A.isHol
  neck_chart j p hp := ⟨(A.neck_chart j p hp).1, ncMap_mem_source _ _⟩
  node_nodal := A.node_nodal
  nodal_node := A.nodal_node
  cover := A.cover

variable (u : Section Euc4 sphere3) (hu : NcMapFlat u)
  (A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4)))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

lemma ncMap_discRep (i : Fin A.nd) (k : Fin (Module.finrank ℝ Euc4)) (η : Section Euc4 sphere3) :
    discRep (ncMap_atlas u A) i k η = discRep A i k η := by
  funext p; simp only [discRep, ncMap_tcc]; rfl

lemma ncMap_neckRep (j : Fin A.nn) (k : Fin (Module.finrank ℝ Euc4)) (η : Section Euc4 sphere3) :
    neckRep (ncMap_atlas u A) j k η = neckRep A j k η := by
  funext p; simp only [neckRep, ncMap_tcc]; rfl

lemma ncMap_isRep_iff (η : Section Euc4 sphere3) (v : (blocks A δ h0 hmono) 0) :
    IsRep (A := ncMap_atlas u A) η v ↔ IsRep (A := A) η v := by
  have hd := ncMap_discRep u A (η := η)
  have hn := ncMap_neckRep u A (η := η)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i k => (h1 i k).trans (EventuallyEq.of_eq (hd i k)),
      fun j k => ⟨(h2 j k).1, (h2 j k).2.trans (EventuallyEq.of_eq (hn j k))⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i k => (h1 i k).trans (EventuallyEq.of_eq (hd i k).symm),
      fun j k => ⟨(h2 j k).1, (h2 j k).2.trans (EventuallyEq.of_eq (hn j k).symm)⟩⟩

lemma ncMap_isContSection_iff (η : Section Euc4 sphere3) :
    IsContSection u η ↔ IsContSection (fun _ : sphere3.S => (0 : Euc4)) η := by
  unfold IsContSection
  simp only [ncMap_tcc]

/-- **`H^{3,δ₀}_c(S², u*TQ)` at `u` is the one at `0`** (`Q = ℝ⁴`, `TQ` trivial). -/
theorem ncMap_sectionsSub_eq :
    sectionsSub (ncMap_atlas u A) δ h0 hmono = sectionsSub A δ h0 hmono := by
  ext v
  constructor
  · rintro ⟨η, hc, hm, hr⟩
    exact ⟨η, (ncMap_isContSection_iff u η).1 hc, hm, (ncMap_isRep_iff u A δ h0 hmono η v).1 hr⟩
  · rintro ⟨η, hc, hm, hr⟩
    exact ⟨η, (ncMap_isContSection_iff u η).2 hc, hm, (ncMap_isRep_iff u A δ h0 hmono η v).2 hr⟩

theorem ncMap_sectionSpace_eq :
    sectionSpace (ncMap_atlas u A) δ h0 hmono = sectionSpace A δ h0 hmono := by
  unfold sectionSpace; rw [ncMap_sectionsSub_eq]; rfl

lemma ncMap_formAt (z : sphere3.S) (ξ : Form Euc4 sphere3) (y : sphere3.S) :
    formAt u z ξ y = formAt (fun _ : sphere3.S => (0 : Euc4)) z ξ y := by
  simp only [formAt, ncMap_tcc]

lemma ncMap_formDiscRep (i : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ Euc4))
    (ξ : Form Euc4 sphere3) :
    formDiscRep (ncMap_atlas u A) i d k ξ = formDiscRep A i d k ξ := by
  funext p; simp only [formDiscRep, ncMap_formAt]; rfl

lemma ncMap_formNeckRep (j : Fin A.nn) (k : Fin (Module.finrank ℝ Euc4)) (ξ : Form Euc4 sphere3) :
    formNeckRep (ncMap_atlas u A) j k ξ = formNeckRep A j k ξ := by
  funext p; simp only [formNeckRep, NodalSurface.formInPolar, ncMap_tcc]; rfl

lemma ncMap_isFormRep_iff (ξ : Form Euc4 sphere3) (v : (fibreBlocks A δ h0 hmono) 0) :
    IsFormRep (A := ncMap_atlas u A) ξ v ↔ IsFormRep (A := A) ξ v := by
  have hd := ncMap_formDiscRep u A (ξ := ξ)
  have hn := ncMap_formNeckRep u A (ξ := ξ)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i d k => (h1 i d k).trans (EventuallyEq.of_eq (hd i d k)),
      fun j k => (h2 j k).trans (EventuallyEq.of_eq (hn j k))⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i d k => (h1 i d k).trans (EventuallyEq.of_eq (hd i d k).symm),
      fun j k => (h2 j k).trans (EventuallyEq.of_eq (hn j k).symm)⟩

variable {u}

include hu in
lemma ncMap_isAntiOff_iff (ξ : Form Euc4 sphere3) :
    IsAntiOff jR4 sphere3 u ξ ↔ IsAntiOff jR4 sphere3 (fun _ : sphere3.S => (0 : Euc4)) ξ := by
  unfold IsAntiOff
  simp only [ncMap_antiLinearForms_eq hu]

include hu in
/-- **For a centre in the hyperplane, the fibre at `u` is the one at `0`.** -/
theorem ncMap_formsSub_eq :
    formsSub jR4 (ncMap_atlas u A) δ h0 hmono = formsSub jR4 A δ h0 hmono := by
  ext v
  constructor
  · rintro ⟨ξ, ha, hr⟩
    exact ⟨ξ, (ncMap_isAntiOff_iff hu ξ).1 ha, (ncMap_isFormRep_iff u A δ h0 hmono ξ v).1 hr⟩
  · rintro ⟨ξ, ha, hr⟩
    exact ⟨ξ, (ncMap_isAntiOff_iff hu ξ).2 ha, (ncMap_isFormRep_iff u A δ h0 hmono ξ v).2 hr⟩

include hu in
theorem ncMap_fibreSpace_eq :
    fibreSpace jR4 (ncMap_atlas u A) δ h0 hmono = fibreSpace jR4 A δ h0 hmono := by
  unfold fibreSpace; rw [ncMap_formsSub_eq hu]; rfl

variable (u)

theorem ncMap_sectionsDense : SectionsDense (ncMap_atlas u A) δ h0 hmono := by
  unfold SectionsDense
  rw [ncMap_sectionSpace_eq]
  exact sphere3_sectionsDense (0 : Euc4) A δ h0 hmono

variable {u}

include hu in
theorem ncMap_formsDense : FormsDense jR4 (ncMap_atlas u A) δ h0 hmono := by
  unfold FormsDense
  rw [ncMap_fibreSpace_eq hu]
  exact sphere3_formsDense jR4 (0 : Euc4) A δ h0 hmono

variable (u)

/-- **The base at the centre `u`**: `H^{3,δ₀}_c(S², u*TQ)` with levels `H^{3+m,δ_m}`, built
with the atlas at `u`. -/
abbrev ncMap_secSc : ScBanach :=
  sectionSc (ncMap_atlas u A) δ h0 hmono (ncMap_sectionsDense u A δ h0 hmono)

variable {u}

/-- **The fibre at the centre `u`**: the `(0,1)`-forms along `u` of class `(2+m, δ_m)`, built
with the atlas at `u`. -/
abbrev ncMap_fibSc : ScBanach :=
  fibreSc jR4 (ncMap_atlas u A) δ h0 hmono (ncMap_formsDense hu A δ h0 hmono)

variable (u) in
theorem ncMap_secSc_eq : ncMap_secSc u A δ h0 hmono = secSc A δ h0 hmono :=
  ncMap_ofSubspace_congr (E := blocks A δ h0 hmono) (ncMap_sectionSpace_eq u A δ h0 hmono) _ _

theorem ncMap_fibSc_eq : ncMap_fibSc hu A δ h0 hmono = fibSc jR4 A δ h0 hmono :=
  ncMap_ofSubspace_congr (E := fibreBlocks A δ h0 hmono) (ncMap_fibreSpace_eq hu A δ h0 hmono) _ _

end Atlas

end GWMemoir
