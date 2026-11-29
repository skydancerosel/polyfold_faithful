import GWMemoir.NcAnyBase

/-!
# The section near the diagonal at an arbitrary smooth almost complex structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7), §2.4 (p. 51),
(4.2) (p. 102), (4.28) (p. 124) and p. 114, on `sphere3`, for a target `Q = E`, a
finite-dimensional real inner-product space, the local addition `ex = +` and its complex
transport `Γ(w, u) = ½ (1 − J(w) J(u))` (`gammaFlat`).

The memoir asks `Γ(w, u)` to be invertible for `w` near `u` (p. 114), and the filled section is
defined for `η` small.  `GWMemoir.NcAnyData` asks it for all `w, u`.  Here only the local
condition is used.

## The data

`NcLocData E`:

* a smooth almost complex structure `J` on `E` (`acs`);
* a smooth frame `P(w)`, with smooth inverse `Q(w)`, `P(w) J(w) = J₀ P(w)`, `J₀ = J(0)`,
  `P(0) = 1`;
* a smooth `C(w, u)` with `C(w, u) J(w) = J(u) C(w, u)` and `C(u, u) = 1`, which is the inverse
  of `Γ(w, u)` for `‖w − u‖ < ε` (`C_gam`, `gam_C`, `C_eq_inverse`): a cutoff inverse.

For `Γ(w, 0)` invertible for all `w` one may take `P = Γ(·, 0)⁻¹`.  In general `P` is a product of
cutoff inverses along the segment from `0` (`GWMemoir.NcAnyLocCons`), and every smooth `J` gives
such data agreeing with `J` on a given ball.

## The section at `u`

`f_u(η)(y) = C(u(y) + η(y), u(y)) ∂̄_J(u + η)(y)` (`Fu`), which is the memoir's
`Γ(u(y) + η(y), u(y))⁻¹ ∂̄_J(u + η)(y)` where `‖η(y)‖ < ε` (`Fu_eq_inverse`), with

* `Fu_mem`: `f_u(η)(y)` is anti-linear for `(j, J(u(y)))`;
* `Fu_zero`: `f_u(0) = ∂̄_J u`;
* **`Fu_decomp`**: with `M₁(w, u) = C(w, u) − 1`, `M₂(w, u) = C(w, u) J(w) − J₀` and `w = η + u`,
  `f_u(η) = ½ (dw + J₀ dw j) + ½ (M₁(w, u) dw + M₂(w, u) dw j)`.

## The fibre at `u`

`Ψ(y) = Q(u(y))` satisfies `Ψ J₀ = J(u(y)) Ψ` (`Q_conj`), so the fibre at `u` is an
sc-subspace (`isScSubspaceU`), `fibScU` is the fibre as an sc-Banach space and `fibIso` is an
sc-isomorphism from the fibre at `0` onto the fibre at `u`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-- **A smooth almost complex structure on `E` with a complex frame and a cutoff inverse of `Γ`
near the diagonal.** -/
structure NcLocData (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  /-- The almost complex structure. -/
  acs : AlmostComplexStructure E E
  /-- The frame `P(w) : (E, J(w)) → (E, J₀)`. -/
  P : E → E →L[ℝ] E
  /-- Its inverse. -/
  Q : E → E →L[ℝ] E
  contDiff_P : ContDiff ℝ ∞ P
  contDiff_Q : ContDiff ℝ ∞ Q
  P_Q : ∀ w, P w ∘L Q w = ContinuousLinearMap.id ℝ E
  Q_P : ∀ w, Q w ∘L P w = ContinuousLinearMap.id ℝ E
  P_conj : ∀ w, P w ∘L acs.J w = acs.J 0 ∘L P w
  P_zero : P 0 = ContinuousLinearMap.id ℝ E
  /-- The cutoff inverse of `Γ`. -/
  C : E → E → E →L[ℝ] E
  contDiff_C : ContDiff ℝ ∞ (Function.uncurry C)
  C_conj : ∀ w u, C w u ∘L acs.J w = acs.J u ∘L C w u
  C_self : ∀ u, C u u = ContinuousLinearMap.id ℝ E
  /-- The radius of the neighbourhood of the diagonal where `C = Γ⁻¹`. -/
  eps : ℝ
  eps_pos : 0 < eps
  C_gam : ∀ w u, ‖w - u‖ < eps → C w u ∘L gammaFlat acs w u = ContinuousLinearMap.id ℝ E
  gam_C : ∀ w u, ‖w - u‖ < eps → gammaFlat acs w u ∘L C w u = ContinuousLinearMap.id ℝ E

namespace NcLocData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (D : NcLocData E)

/-! ## 1. The coefficients -/

section Coef

/-- `J₀ = J(0)`. -/
def J0 : E →L[ℝ] E := D.acs.J 0

lemma C_gam_apply {w u : E} (h : ‖w - u‖ < D.eps) (x : E) : D.C w u (gammaFlat D.acs w u x) = x :=
  congrArg (fun T : E →L[ℝ] E => T x) (D.C_gam w u h)

lemma gam_C_apply {w u : E} (h : ‖w - u‖ < D.eps) (x : E) : gammaFlat D.acs w u (D.C w u x) = x :=
  congrArg (fun T : E →L[ℝ] E => T x) (D.gam_C w u h)

/-- **Near the diagonal `C = Γ⁻¹`.** -/
theorem C_eq_inverse {w u : E} (h : ‖w - u‖ < D.eps) :
    Ring.inverse (gammaFlat D.acs w u) = D.C w u := by
  let U : (E →L[ℝ] E)ˣ := ⟨gammaFlat D.acs w u, D.C w u, D.gam_C w u h, D.C_gam w u h⟩
  change Ring.inverse (U : E →L[ℝ] E) = _
  rw [Ring.inverse_unit]; rfl

lemma C_conj_apply (w u : E) (x : E) : D.C w u (D.acs.J w x) = D.acs.J u (D.C w u x) :=
  congrArg (fun T : E →L[ℝ] E => T x) (D.C_conj w u)

lemma P_conj_apply (w : E) (x : E) : D.P w (D.acs.J w x) = D.acs.J 0 (D.P w x) :=
  congrArg (fun T : E →L[ℝ] E => T x) (D.P_conj w)

lemma P_Q_apply (w : E) (x : E) : D.P w (D.Q w x) = x :=
  congrArg (fun T : E →L[ℝ] E => T x) (D.P_Q w)

lemma Q_P_apply (w : E) (x : E) : D.Q w (D.P w x) = x :=
  congrArg (fun T : E →L[ℝ] E => T x) (D.Q_P w)

/-- `Q(w) J₀ = J(w) Q(w)`. -/
theorem Q_conj (w : E) : D.Q w ∘L D.acs.J 0 = D.acs.J w ∘L D.Q w := by
  ext1 x
  simp only [ContinuousLinearMap.comp_apply]
  rw [← D.P_Q_apply w x, ← P_conj_apply, Q_P_apply, P_Q_apply]

theorem Q_zero : D.Q 0 = ContinuousLinearMap.id ℝ E := by
  rw [← D.P_Q 0, D.P_zero, ContinuousLinearMap.id_comp]

lemma contDiff_J : ContDiff ℝ ∞ D.acs.J := D.acs.contDiff_model

/-- `M₁(w, u) = C(w, u) − 1`. -/
def M1 (w u : E) : E →L[ℝ] E := D.C w u - ContinuousLinearMap.id ℝ E

/-- `M₂(w, u) = C(w, u) J(w) − J₀`. -/
def M2 (w u : E) : E →L[ℝ] E := D.C w u ∘L D.acs.J w - D.J0

lemma contDiff_M1 : ContDiff ℝ ∞ (Function.uncurry D.M1) :=
  D.contDiff_C.sub contDiff_const

lemma contDiff_M2 : ContDiff ℝ ∞ (Function.uncurry D.M2) :=
  (D.contDiff_C.clm_comp (D.contDiff_J.comp contDiff_fst)).sub contDiff_const

lemma M1_zero : D.M1 0 0 = 0 := by rw [M1, C_self, sub_self]

lemma M2_zero : D.M2 0 0 = 0 := by
  rw [M2, C_self, ContinuousLinearMap.id_comp, J0, sub_self]

end Coef


/-! ## 2. The section at a centre `u` -/

section Sec

/-- **The section in the chart at the centre `u`**, with the cutoff inverse `C`:
`f_u(η)(y) = C(u(y) + η(y), u(y)) ∂̄_J(u + η)(y)`.  Where `‖η(y)‖ < ε`, `C = Γ⁻¹` and this is the
section of Memoir (4.2), p. 102 (`Fu_eq_inverse`). -/
def Fu (u η : Section E sphere3) : Form E sphere3 :=
  fun y => D.C (u y + η y) (u y) ∘L sphere3.dbar D.acs (u + η) y

lemma Fu_apply (u η : Section E sphere3) (y : sphere3.S) :
    D.Fu u η y = D.C (u y + η y) (u y) ∘L sphere3.dbar D.acs (u + η) y := rfl

/-- **Near the diagonal `f_u` is the memoir's section**: if `‖η(y)‖ < ε` then
`f_u(η)(y) = Γ(u(y) + η(y), u(y))⁻¹ ∂̄_J(u + η)(y)`, `Γ` the transport of `ex = +`. -/
theorem Fu_eq_inverse (u η : Section E sphere3) (y : sphere3.S) (h : ‖η y‖ < D.eps) :
    D.Fu u η y = Ring.inverse ((modelLocalAddition E).transport D.acs (u y) (η y)) ∘L
      sphere3.dbar D.acs (u + η) y := by
  rw [modelLocalAddition_transport, Fu_apply]
  change _ = Ring.inverse (gammaFlat D.acs (u y + η y) (u y)) ∘L _
  rw [D.C_eq_inverse (by rwa [add_sub_cancel_left])]

/-- **`f_u(η)` takes values in the fibre at `u`**: it is anti-linear for `(j, J(u(y)))`. -/
theorem Fu_mem (u η : Section E sphere3) (y : sphere3.S) :
    D.Fu u η y ∈ sphere3.antiLinearForms D.acs (u y) y := by
  have h := (NodalSurface.mem_antiLinearForms D.acs sphere3).1
    (NodalSurface.dbar_mem_antiLinearForms D.acs sphere3 (u + η) y)
  rw [NodalSurface.mem_antiLinearForms]
  intro v
  have hv := h v
  rw [show (u + η) y = u y + η y from rfl] at hv
  rw [Fu_apply]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← C_conj_apply, hv, map_neg]

/-- **At `η = 0` the section is `∂̄_J u`**: `Γ(u, u) = 1`. -/
theorem Fu_zero (u : Section E sphere3) : D.Fu u 0 = sphere3.dbar D.acs u := by
  funext y
  rw [Fu_apply]
  simp only [Pi.zero_apply, add_zero, C_self, ContinuousLinearMap.id_comp]

/-- **The decomposition of the section at `u`**: with `w = η + u`,
`f_u(η) = ½ (dw + J₀ dw j) + ½ (M₁(w, u) dw + M₂(w, u) dw j)`. -/
theorem Fu_decomp (u η : Section E sphere3) :
    D.Fu u η = projF D.J0 (dForm (η + u)) + (1 / 2 : ℝ) •
      ((fun y => (D.M1 ((η + u) y) (u y)).comp (dForm (η + u) y)) +
        fun y => (D.M2 ((η + u) y) (u y)).comp
          (twist (ContinuousLinearMap.id ℝ E) (dForm (η + u)) y)) := by
  funext y
  ext w : 1
  rw [Fu_apply, add_comm u η, add_comm (u y) (η y)]
  simp only [NodalSurface.dbar, NcJData.tu_eq_dForm, projF, twist, M1, M2, Pi.add_apply,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply, sub_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, ContinuousLinearMap.id_comp]
  module

end Sec

/-! ## 3. The frame `Ψ = Q(u)` -/

section Frame

/-- `y ↦ Ψ(y) = Q(u(y))`. -/
def Psiv (u : Section E sphere3) (y : sphere3.S) : E →L[ℝ] E := D.Q (u y)

/-- `y ↦ Ψ(y)⁻¹ = P(u(y))`. -/
def PsiInvv (u : Section E sphere3) (y : sphere3.S) : E →L[ℝ] E := D.P (u y)

variable {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

include hus in
lemma isSmoothMat_Psiv : IsSmoothMat (D.Psiv u) := by
  exact D.contDiff_Q.comp_contMDiff hus

include hus in
lemma isSmoothMat_PsiInvv : IsSmoothMat (D.PsiInvv u) := by
  exact D.contDiff_P.comp_contMDiff hus

lemma PsiInvv_Psiv (y : sphere3.S) :
    (D.PsiInvv u y).comp (D.Psiv u y) = ContinuousLinearMap.id ℝ E :=
  D.P_Q _

lemma Psiv_PsiInvv (y : sphere3.S) :
    (D.Psiv u y).comp (D.PsiInvv u y) = ContinuousLinearMap.id ℝ E :=
  D.Q_P _

/-- `Ψ` carries forms anti-linear for `J₀` to forms anti-linear for `J(u(y))`. -/
lemma Psi_mem {L : E2 →L[ℝ] E} {y : sphere3.S}
    (h : L ∈ sphere3.antiLinearForms D.acs 0 y) :
    (D.Psiv u y).comp L ∈ sphere3.antiLinearForms D.acs (u y) y := by
  rw [NodalSurface.mem_antiLinearForms] at h ⊢
  intro v
  have hv := h v
  have hc := congrArg (fun T : E →L[ℝ] E => T (L v)) (D.Q_conj (u y))
  simp only [ContinuousLinearMap.comp_apply] at hc ⊢
  rw [Psiv, ← hc, hv, map_neg]

/-- `Ψ⁻¹` carries forms anti-linear for `J(u(y))` to forms anti-linear for `J₀`. -/
lemma PsiInv_mem {L : E2 →L[ℝ] E} {y : sphere3.S}
    (h : L ∈ sphere3.antiLinearForms D.acs (u y) y) :
    (D.PsiInvv u y).comp L ∈ sphere3.antiLinearForms D.acs 0 y := by
  rw [NodalSurface.mem_antiLinearForms] at h ⊢
  intro v
  have hv := h v
  simp only [ContinuousLinearMap.comp_apply]
  rw [PsiInvv, ← P_conj_apply, hv, map_neg]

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

/-- Multiplication by `Ψ` on the fibre blocks of level `n`. -/
abbrev mulPsi (n : ℕ) : (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  ncGen_mulF δ h0 hmono (D.isSmoothMat_Psiv hus) n

/-- Multiplication by `Ψ⁻¹` on the fibre blocks of level `n`. -/
abbrev mulPsiInv (n : ℕ) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  ncGen_mulF δ h0 hmono (D.isSmoothMat_PsiInvv hus) n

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

lemma mulPsi_formsSub {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ formsSub D.acs A δ h0 hmono) :
    D.mulPsi hus A δ h0 hmono 0 v ∈ D.formsSubU u A δ h0 hmono := by
  obtain ⟨ξ, ha, hr⟩ := (D.formsSub0_iff A δ h0 hmono v).1 hv
  exact (D.formsSubU_iff A δ h0 hmono _).2
    ⟨_, fun y => D.Psi_mem (ha y), ncGen_isFormRep_mulF δ h0 hmono _ hr⟩

lemma mulPsiInv_formsSub {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ D.formsSubU u A δ h0 hmono) :
    D.mulPsiInv hus A δ h0 hmono 0 v ∈ formsSub D.acs A δ h0 hmono := by
  obtain ⟨ξ, ha, hr⟩ := (D.formsSubU_iff A δ h0 hmono v).1 hv
  exact (D.formsSub0_iff A δ h0 hmono _).2
    ⟨_, fun y => D.PsiInv_mem (ha y), ncGen_isFormRep_mulF δ h0 hmono _ hr⟩

/-- **`Ψ` maps the fibre at `0` into the fibre at `u`.** -/
theorem mulPsi_mem {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ fibreSpace D.acs A δ h0 hmono) :
    D.mulPsi hus A δ h0 hmono 0 v ∈ D.fibreSpaceU u A δ h0 hmono := by
  have hv' : v ∈ closure (formsSub D.acs A δ h0 hmono : Set _) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  have := NcJData.ncJ_closure_mapsTo A δ h0 hmono _
    (fun _ hx => D.mulPsi_formsSub hus A δ h0 hmono hx) v hv'
  change _ ∈ (((D.formsSubU u A δ h0 hmono).topologicalClosure :
    Submodule ℝ ((fibreBlocks A δ h0 hmono) 0)) : Set ((fibreBlocks A δ h0 hmono) 0))
  rw [Submodule.topologicalClosure_coe]; exact this

/-- **`Ψ⁻¹` maps the fibre at `u` into the fibre at `0`.** -/
theorem mulPsiInv_mem {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ D.fibreSpaceU u A δ h0 hmono) :
    D.mulPsiInv hus A δ h0 hmono 0 v ∈ fibreSpace D.acs A δ h0 hmono := by
  have hv' : v ∈ closure (D.formsSubU u A δ h0 hmono : Set _) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  have := NcJData.ncJ_closure_mapsTo A δ h0 hmono _
    (fun _ hx => D.mulPsiInv_formsSub hus A δ h0 hmono hx) v hv'
  change _ ∈ (((formsSub D.acs A δ h0 hmono).topologicalClosure :
    Submodule ℝ ((fibreBlocks A δ h0 hmono) 0)) : Set ((fibreBlocks A δ h0 hmono) 0))
  rw [Submodule.topologicalClosure_coe]; exact this

/-- `Ψ Ψ⁻¹ = 1` on the fibre at `u`. -/
theorem mulPsi_mulPsiInv {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ D.fibreSpaceU u A δ h0 hmono) :
    D.mulPsi hus A δ h0 hmono 0 (D.mulPsiInv hus A δ h0 hmono 0 v) = v := by
  have hv' : v ∈ closure (D.formsSubU u A δ h0 hmono : Set _) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  refine NcJData.ncJ_eqOn_closure A δ h0 hmono
    ((D.mulPsi hus A δ h0 hmono 0).comp (D.mulPsiInv hus A δ h0 hmono 0)) ?_ v hv'
  intro x hx
  obtain ⟨ξ, -, hr⟩ := (D.formsSubU_iff A δ h0 hmono x).1 hx
  have h2 := ncGen_isFormRep_mulF δ h0 hmono (D.isSmoothMat_Psiv hus)
    (ncGen_isFormRep_mulF δ h0 hmono (D.isSmoothMat_PsiInvv hus) hr)
  have e : (fun y => (D.Psiv u y).comp ((D.PsiInvv u y).comp (ξ y))) = ξ := funext fun y => by
    rw [← ContinuousLinearMap.comp_assoc, D.Psiv_PsiInvv, ContinuousLinearMap.id_comp]
  rw [e] at h2
  exact h2.unique hr

/-- `Ψ⁻¹ Ψ = 1` on the fibre at `0`. -/
theorem mulPsiInv_mulPsi {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ fibreSpace D.acs A δ h0 hmono) :
    D.mulPsiInv hus A δ h0 hmono 0 (D.mulPsi hus A δ h0 hmono 0 v) = v := by
  have hv' : v ∈ closure (formsSub D.acs A δ h0 hmono : Set _) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  refine NcJData.ncJ_eqOn_closure A δ h0 hmono
    ((D.mulPsiInv hus A δ h0 hmono 0).comp (D.mulPsi hus A δ h0 hmono 0)) ?_ v hv'
  intro x hx
  obtain ⟨ξ, -, hr⟩ := (D.formsSub0_iff A δ h0 hmono x).1 hx
  have h2 := ncGen_isFormRep_mulF δ h0 hmono (D.isSmoothMat_PsiInvv hus)
    (ncGen_isFormRep_mulF δ h0 hmono (D.isSmoothMat_Psiv hus) hr)
  have e : (fun y => (D.PsiInvv u y).comp ((D.Psiv u y).comp (ξ y))) = ξ := funext fun y => by
    rw [← ContinuousLinearMap.comp_assoc, D.PsiInvv_Psiv, ContinuousLinearMap.id_comp]
  rw [e] at h2
  exact h2.unique hr

include hus in
/-- **The fibre at an arbitrary smooth centre `u` is an sc-subspace of the fibre blocks.** -/
theorem isScSubspaceU :
    (fibreBlocks A δ h0 hmono).IsScSubspace (D.fibreSpaceU u A δ h0 hmono) :=
  ncGen_isScSubspace_of (sphere3_formsDense D.acs (0 : E) A δ h0 hmono)
    (D.isClosed_fibreSpaceU A δ h0 hmono)
    (D.mulPsi hus A δ h0 hmono) (D.mulPsiInv hus A δ h0 hmono)
    (ncGen_toBase_mulF δ h0 hmono _) (ncGen_toBase_mulF δ h0 hmono _)
    (fun _ hx => D.mulPsi_mem hus A δ h0 hmono hx)
    (fun _ hx => D.mulPsiInv_mem hus A δ h0 hmono hx)
    (fun _ hx => D.mulPsi_mulPsiInv hus A δ h0 hmono hx)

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

/-- `Ψ` on level `m`, from the fibre at `0` to the fibre at `u`. -/
def PsiLvl (m : ℕ) : (fibSc D.acs A δ h0 hmono) m →L[ℝ] (D.fibScU hus A δ h0 hmono) m :=
  ((D.mulPsi hus A δ h0 hmono m).comp
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace D.acs A δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (fibreBlocks A δ h0 hmono).toBase m (D.mulPsi hus A δ h0 hmono m x.1) ∈
        D.fibreSpaceU u A δ h0 hmono
      rw [ncGen_toBase_mulF]
      exact D.mulPsi_mem hus A δ h0 hmono x.2

/-- `Ψ⁻¹` on level `m`, from the fibre at `u` to the fibre at `0`. -/
def PsiInvLvl (m : ℕ) :
    (D.fibScU hus A δ h0 hmono) m →L[ℝ] (fibSc D.acs A δ h0 hmono) m :=
  ((D.mulPsiInv hus A δ h0 hmono m).comp
    ((fibreBlocks A δ h0 hmono).levelSub
      (D.fibreSpaceU u A δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (fibreBlocks A δ h0 hmono).toBase m (D.mulPsiInv hus A δ h0 hmono m x.1) ∈
        fibreSpace D.acs A δ h0 hmono
      rw [ncGen_toBase_mulF]
      exact D.mulPsiInv_mem hus A δ h0 hmono x.2

lemma PsiLvl_val (m : ℕ) (x : (fibSc D.acs A δ h0 hmono) m) :
    (D.PsiLvl hus A δ h0 hmono m x).1 = D.mulPsi hus A δ h0 hmono m x.1 := rfl

lemma PsiInvLvl_val (m : ℕ) (x : (D.fibScU hus A δ h0 hmono) m) :
    (D.PsiInvLvl hus A δ h0 hmono m x).1 = D.mulPsiInv hus A δ h0 hmono m x.1 := rfl

lemma PsiInvLvl_PsiLvl (m : ℕ) (x : (fibSc D.acs A δ h0 hmono) m) :
    D.PsiInvLvl hus A δ h0 hmono m (D.PsiLvl hus A δ h0 hmono m x) = x :=
  fibSc_ext D.acs A δ h0 hmono (by
    rw [D.PsiInvLvl_val, ncGen_toBase_mulF, D.PsiLvl_val, ncGen_toBase_mulF]
    exact D.mulPsiInv_mulPsi hus A δ h0 hmono x.2)

lemma PsiLvl_PsiInvLvl (m : ℕ) (x : (D.fibScU hus A δ h0 hmono) m) :
    D.PsiLvl hus A δ h0 hmono m (D.PsiInvLvl hus A δ h0 hmono m x) = x :=
  D.fibScU_ext hus A δ h0 hmono (by
    rw [D.PsiLvl_val, ncGen_toBase_mulF, D.PsiInvLvl_val, ncGen_toBase_mulF]
    exact D.mulPsi_mulPsiInv hus A δ h0 hmono x.2)

/-- **Multiplication by `Ψ = Q(u)` is an sc-isomorphism from the fibre at `0` onto the fibre
at `u`**, with inverse multiplication by `Ψ⁻¹`. -/
def fibIso : ScIso (fibSc D.acs A δ h0 hmono) (D.fibScU hus A δ h0 hmono) where
  lvl m := ContinuousLinearEquiv.equivOfInverse (D.PsiLvl hus A δ h0 hmono m)
    (D.PsiInvLvl hus A δ h0 hmono m) (D.PsiInvLvl_PsiLvl hus A δ h0 hmono m)
    (D.PsiLvl_PsiInvLvl hus A δ h0 hmono m)
  incl_comm m x := D.fibScU_ext hus A δ h0 hmono (by
    change (fibreBlocks A δ h0 hmono).toBase m ((fibreBlocks A δ h0 hmono).incl m
      (D.PsiLvl hus A δ h0 hmono (m + 1) x).1) =
        (fibreBlocks A δ h0 hmono).toBase m
          (D.PsiLvl hus A δ h0 hmono m ((fibSc D.acs A δ h0 hmono).incl m x)).1
    rw [show (fibreBlocks A δ h0 hmono).toBase m ((fibreBlocks A δ h0 hmono).incl m
      (D.PsiLvl hus A δ h0 hmono (m + 1) x).1) = (fibreBlocks A δ h0 hmono).toBase (m + 1)
        (D.PsiLvl hus A δ h0 hmono (m + 1) x).1 from rfl, D.PsiLvl_val, D.PsiLvl_val,
      ncGen_toBase_mulF, ncGen_toBase_mulF]
    rfl)

lemma fibIso_zero_val (x : (fibSc D.acs A δ h0 hmono) 0) :
    (D.fibIso hus A δ h0 hmono 0 x).1 = D.mulPsi hus A δ h0 hmono 0 x.1 := rfl

end Fibre

end NcLocData

end GWMemoir
