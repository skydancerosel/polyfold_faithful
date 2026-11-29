import GWMemoir.NcMapGeneral

/-!
# The fibre at an arbitrary smooth centre `u`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7), §2.4 (p. 51)
and (4.2) (p. 102), on `sphere3`, `Q = ℝ⁴`, `J = jR4`, at a smooth centre `u : S² → ℝ⁴` with no
condition on `u₂`.

The fibre of `W` over `u` consists of the `(0,1)`-forms along `u`: anti-linear for
`(j, J(u(y)))`, with `J(u(y)) = Φ_{a(y)} J(0) Φ_{a(y)}⁻¹`, `a = u₂`, `Φ_a = 1 + aN`
(`ncMap_jmat_conj`).  So pointwise multiplication by `Φ_a` carries the fibre at `0` onto the
fibre at `u`.

* `ncGen_mulF hC n`: multiplication of the fibre blocks of level `n` by a smooth matrix function
  `C : S² → End ℝ⁴`, `(C w)_{i,d,k} = ∑_l χ · e_k*(C(z_p) e_l) · w_{i,d,l}`
  (`fOp` with the identity chart change); `ncGen_isFormRep_mulF`: it represents `ξ ↦ C ξ`.
* `ncGen_Phi u`, `ncGen_PhiInv u`: the matrix functions `y ↦ Φ_{u₂(y)}`, `Φ_{u₂(y)}⁻¹`, smooth for
  smooth `u`.
* `ncGen_isScSubspace_of`: a closed subspace which is carried onto an sc-subspace by level-wise
  operators commuting with the inclusions is an sc-subspace.
* **`ncGen_formsDense`**: for every smooth centre `u`, the fibre at `u` (built with the atlas
  `ncMap_atlas u A`) is an sc-subspace of the fibre blocks: `FormsDense jR4 (ncMap_atlas u A)`.
* **`ncGen_fibSc`**: the fibre at `u` as an sc-Banach space, levels the forms of class
  `(2+m, δ_m)` anti-linear for `J(u(y))`.
* **`ncGen_fibIso`**: multiplication by `Φ_{u₂}` is an sc-isomorphism from the fibre at `0` onto
  the fibre at `u`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Multiplication of the fibre blocks by a smooth matrix function -/

section MulF

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) sphere3 (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {C : sphere3.S → E →L[ℝ] E} (hC : IsSmoothMat C)

/-- **Multiplication by `C` on the fibre blocks of level `n`**:
`(C w)_{i,d,k} = ∑_l χ · e_k*(C(z_p) e_l) · w_{i,d,l}`, `0` on the neck blocks. -/
def ncGen_mulF (n : ℕ) : (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  fOp δ h0 hmono (fun _ _ => idCC) (fun o l => mulCoef A C o.1 o.2.2 l)
    (fun o l => contDiff_mulCoef A hC o.1 o.2.2 l) (fun o l => tsupport_mulCoef A C o.1 o.2.2 l)
    (fun o l => ((o.1, o.2.1, l) : Ix A)) n

lemma ncGen_toBase_mulF (n : ℕ) (w : (fibreBlocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (ncGen_mulF δ h0 hmono hC n w) =
      ncGen_mulF δ h0 hmono hC 0 ((fibreBlocks A δ h0 hmono).toBase n w) :=
  toBase_fOp _ _ _ _ _ (isEmpty_neck_of_nodes_empty rfl A) n w

lemma ncGen_mulF_pt (ξ : Form E sphere3) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E)) (x : ℝ × ℝ) :
    ∑ l, mulCoef A C i k l x * formDiscRep A i d l ξ x =
      formDiscRep A i d k (fun y => (C y).comp (ξ y)) x := by
  simp only [formDiscRep, formAt_of_const (fun _ => rfl), ContinuousLinearMap.comp_apply, mulCoef]
  rw [← sum_Jc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := discCut_mul_chiP x
  linear_combination (Jc (C (sphere3.discPt (A.center i) (A.ε i) x)) k l *
    crd l (ξ (sphere3.discPt (A.center i) (A.ε i) x) (tangentCoordChange 𝓘(ℝ, E2) (A.center i)
      (sphere3.discPt (A.center i) (A.ε i) x) (sphere3.discPt (A.center i) (A.ε i) x)
        (EuclideanSpace.single d 1)))) * this

/-- **`ncGen_mulF` represents `ξ ↦ C ξ`.** -/
theorem ncGen_isFormRep_mulF {ξ : Form E sphere3} {w : (fibreBlocks A δ h0 hmono) 0}
    (hw : IsFormRep ξ w) :
    IsFormRep (fun y => (C y).comp (ξ y)) (ncGen_mulF δ h0 hmono hC 0 w) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine ⟨fun i d k => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_fOp (fun _ (_ : Fin (Module.finrank ℝ E)) => idCC)
      (fun o l => mulCoef A C o.1 o.2.2 l) (fun o l => contDiff_mulCoef A hC o.1 o.2.2 l)
      (fun o l => tsupport_mulCoef A C o.1 o.2.2 l) (fun o l => ((o.1, o.2.1, l) : Ix A)) w
      (i, d, k), ae_all_iff.2 fun l => hw.1 i d l] with x h1 h2
  refine h1.trans ((Finset.sum_congr rfl fun l _ => ?_).trans (ncGen_mulF_pt (A := A) ξ i d k x))
  have h2' : (H.val (w.1 (i, d, l)) : ℝ × ℝ → ℝ) x = formDiscRep A i d l ξ x := h2 l
  change mulCoef A C i k l x * H.val (w.1 (i, d, l)) x = _
  rw [h2']

end MulF

/-! ## 2. The frame `Φ_{u₂}` -/

section Frame

/-- `y ↦ Φ_{u₂(y)}`. -/
def ncGen_Phi (u : Section Euc4 sphere3) (y : sphere3.S) : Euc4 →L[ℝ] Euc4 := ncMap_Phi (u y 2)

/-- `y ↦ Φ_{u₂(y)}⁻¹`. -/
def ncGen_PhiInv (u : Section Euc4 sphere3) (y : sphere3.S) : Euc4 →L[ℝ] Euc4 :=
  ncMap_PhiInv (u y 2)

variable {u : Section Euc4 sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ u)

include hus in
lemma ncGen_contMDiff_a : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun y => u y 2 :=
  (pr4 2).contDiff.contMDiff.comp hus

include hus in
lemma ncGen_isSmoothMat_Phi : IsSmoothMat (ncGen_Phi u) :=
  contMDiff_const.add ((ncGen_contMDiff_a hus).smul contMDiff_const)

include hus in
lemma ncGen_isSmoothMat_PhiInv : IsSmoothMat (ncGen_PhiInv u) :=
  contMDiff_const.sub ((ncGen_contMDiff_a hus).smul contMDiff_const)

lemma ncGen_PhiInv_Phi (y : sphere3.S) :
    (ncGen_PhiInv u y).comp (ncGen_Phi u y) = ContinuousLinearMap.id ℝ Euc4 :=
  ncMap_PhiInv_Phi _

lemma ncGen_Phi_PhiInv (y : sphere3.S) :
    (ncGen_Phi u y).comp (ncGen_PhiInv u y) = ContinuousLinearMap.id ℝ Euc4 :=
  ncMap_Phi_PhiInv _

/-- `J(a) Φ_a = Φ_a J(0)`. -/
lemma ncGen_jmat_Phi (a : ℝ) (x : Euc4) : jmat a (ncMap_Phi a x) = ncMap_Phi a (jmat 0 x) := by
  have h := ncMap_jmat_conj a 0
  rw [add_zero] at h
  rw [h]
  simp only [ContinuousLinearMap.comp_apply, ncMap_PhiInv_Phi_apply]

/-- `Φ_a⁻¹ J(a) = J(0) Φ_a⁻¹`. -/
lemma ncGen_PhiInv_jmat (a : ℝ) (x : Euc4) :
    ncMap_PhiInv a (jmat a x) = jmat 0 (ncMap_PhiInv a x) := by
  have h := ncMap_jmat_conj a 0
  rw [add_zero] at h
  rw [h]
  simp only [ContinuousLinearMap.comp_apply, ncMap_PhiInv_Phi_apply]

/-- `Φ_a` carries forms anti-linear for `J(0)` to forms anti-linear for `J(u(y))`. -/
lemma ncGen_Phi_mem {L : E2 →L[ℝ] Euc4} {y : sphere3.S}
    (h : L ∈ sphere3.antiLinearForms jR4 0 y) :
    (ncGen_Phi u y).comp L ∈ sphere3.antiLinearForms jR4 (u y) y := by
  rw [NodalSurface.mem_antiLinearForms] at h ⊢
  intro v
  have hv := h v
  rw [jR4_J_apply] at hv ⊢
  simp only [ContinuousLinearMap.comp_apply, ncGen_Phi, ncGen_jmat_Phi]
  rw [show (0 : Euc4) 2 = 0 from rfl] at hv
  rw [hv, map_neg]

/-- `Φ_a⁻¹` carries forms anti-linear for `J(u(y))` to forms anti-linear for `J(0)`. -/
lemma ncGen_PhiInv_mem {L : E2 →L[ℝ] Euc4} {y : sphere3.S}
    (h : L ∈ sphere3.antiLinearForms jR4 (u y) y) :
    (ncGen_PhiInv u y).comp L ∈ sphere3.antiLinearForms jR4 0 y := by
  rw [NodalSurface.mem_antiLinearForms] at h ⊢
  intro v
  have hv := h v
  rw [jR4_J_apply] at hv ⊢
  simp only [ContinuousLinearMap.comp_apply, ncGen_PhiInv]
  rw [show (0 : Euc4) 2 = 0 from rfl, ← ncGen_PhiInv_jmat, hv, map_neg]

end Frame

/-! ## 3. Transport of sc-subspaces -/

section Transport

variable {E : ScBanach} {B B' : Submodule ℝ (E 0)}

/-- **A closed subspace carried onto an sc-subspace is an sc-subspace**: if `Φ_n, Ψ_n` are
operators on the levels commuting with the inclusions, `Ψ_0` maps `B'` into `B`, `Φ_0` maps `B`
into `B'`, and `Φ_0 Ψ_0 = 1` on `B'`, then `B'` is an sc-subspace when `B` is. -/
theorem ncGen_isScSubspace_of (hB : E.IsScSubspace B) (hB' : IsClosed (B' : Set (E 0)))
    (Φ Ψ : ∀ n, E n →L[ℝ] E n) (hΦ : ∀ n x, E.toBase n (Φ n x) = Φ 0 (E.toBase n x))
    (hΨ : ∀ n x, E.toBase n (Ψ n x) = Ψ 0 (E.toBase n x))
    (hΦB : ∀ x ∈ B, Φ 0 x ∈ B') (hΨB : ∀ x ∈ B', Ψ 0 x ∈ B)
    (hΦΨ : ∀ x ∈ B', Φ 0 (Ψ 0 x) = x) : E.IsScSubspace B' := by
  refine ⟨hB', fun k x hx => ?_⟩
  have hx' : E.toBase k x ∈ B' := hx
  have hfx : Φ k (Ψ k x) = x :=
    E.toBase_injective k (by rw [hΦ, hΨ, hΦΨ _ hx'])
  have hΨx : Ψ k x ∈ E.levelSub B k := by
    rw [ScBanach.mem_levelSub, hΨ]; exact hΨB _ hx'
  have hsm : (E.levelSub B k : Set (E k)) ∩ E.smoothLvl k ⊆
      Φ k ⁻¹' ((E.levelSub B' k : Set (E k)) ∩ E.smoothLvl k) :=
    fun y hy => by
      refine ⟨?_, E.mem_smoothLvl_iff.2 fun j => ?_⟩
      · change E.toBase k (Φ k y) ∈ B'
        rw [hΦ]; exact hΦB _ hy.1
      · obtain ⟨y', hy'⟩ := E.mem_smoothLvl_iff.1 hy.2 j
        exact ⟨Φ j y', by rw [hΦ, hΦ, hy']⟩
  rw [← hfx]
  exact closure_mono (image_subset_iff.2 hsm) (image_closure_subset_closure_image
    (Φ k).continuous ⟨Ψ k x, hB.2 k hΨx, rfl⟩)

end Transport

/-! ## 4. The fibre at `u` -/

section Fibre

variable {u : Section Euc4 sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ u)
  (A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4)))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

variable (u) in
/-- The representatives of the forms anti-linear for `J(u(y))`, in the fibre blocks of `A`. -/
abbrev ncGen_formsSub : Submodule ℝ ((fibreBlocks A δ h0 hmono) 0) :=
  formsSub jR4 (ncMap_atlas u A) δ h0 hmono

variable (u) in
/-- **The fibre at `u`, level `0`**, as a subspace of the fibre blocks of `A`. -/
abbrev ncGen_fibreSpace : Submodule ℝ ((fibreBlocks A δ h0 hmono) 0) :=
  fibreSpace jR4 (ncMap_atlas u A) δ h0 hmono

lemma ncGen_isClosed_fibreSpace :
    IsClosed (ncGen_fibreSpace u A δ h0 hmono : Set ((fibreBlocks A δ h0 hmono) 0)) :=
  isClosed_fibreSpace jR4 (ncMap_atlas u A) δ h0 hmono

lemma ncGen_fibreSpace_eq :
    ncGen_fibreSpace u A δ h0 hmono = (ncGen_formsSub u A δ h0 hmono).topologicalClosure := rfl

/-- Multiplication by `Φ_{u₂}` on the fibre blocks of level `n`. -/
abbrev ncGen_mulPhi (n : ℕ) : (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  ncGen_mulF δ h0 hmono (ncGen_isSmoothMat_Phi hus) n

/-- Multiplication by `Φ_{u₂}⁻¹` on the fibre blocks of level `n`. -/
abbrev ncGen_mulPhiInv (n : ℕ) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  ncGen_mulF δ h0 hmono (ncGen_isSmoothMat_PhiInv hus) n

lemma ncGen_formsSub_u_iff (v : (fibreBlocks A δ h0 hmono) 0) :
    v ∈ ncGen_formsSub u A δ h0 hmono ↔
      ∃ ξ : Form Euc4 sphere3, (∀ y, ξ y ∈ sphere3.antiLinearForms jR4 (u y) y) ∧
        IsFormRep (A := A) ξ v := by
  constructor
  · rintro ⟨ξ, ha, hr⟩
    exact ⟨ξ, fun y => ha y (fun p hp => absurd hp (notMem_empty _)), (ncMap_isFormRep_iff u A δ h0 hmono ξ v).1 hr⟩
  · rintro ⟨ξ, ha, hr⟩
    exact ⟨ξ, fun y _ => ha y, (ncMap_isFormRep_iff u A δ h0 hmono ξ v).2 hr⟩

lemma ncGen_formsSub_0_iff (v : (fibreBlocks A δ h0 hmono) 0) :
    v ∈ formsSub jR4 A δ h0 hmono ↔
      ∃ ξ : Form Euc4 sphere3, (∀ y, ξ y ∈ sphere3.antiLinearForms jR4 0 y) ∧
        IsFormRep (A := A) ξ v := by
  constructor
  · rintro ⟨ξ, ha, hr⟩
    exact ⟨ξ, fun y => ha y (fun p hp => absurd hp (notMem_empty _)), hr⟩
  · rintro ⟨ξ, ha, hr⟩
    exact ⟨ξ, fun y _ => ha y, hr⟩

lemma ncGen_mulPhi_formsSub {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ formsSub jR4 A δ h0 hmono) :
    ncGen_mulPhi hus A δ h0 hmono 0 v ∈ ncGen_formsSub u A δ h0 hmono := by
  obtain ⟨ξ, ha, hr⟩ := (ncGen_formsSub_0_iff A δ h0 hmono v).1 hv
  exact (ncGen_formsSub_u_iff A δ h0 hmono _).2
    ⟨_, fun y => ncGen_Phi_mem (ha y), ncGen_isFormRep_mulF δ h0 hmono _ hr⟩

lemma ncGen_mulPhiInv_formsSub {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ ncGen_formsSub u A δ h0 hmono) :
    ncGen_mulPhiInv hus A δ h0 hmono 0 v ∈ formsSub jR4 A δ h0 hmono := by
  obtain ⟨ξ, ha, hr⟩ := (ncGen_formsSub_u_iff A δ h0 hmono v).1 hv
  exact (ncGen_formsSub_0_iff A δ h0 hmono _).2
    ⟨_, fun y => ncGen_PhiInv_mem (ha y), ncGen_isFormRep_mulF δ h0 hmono _ hr⟩

lemma ncGen_closure_mapsTo {S T : Set ((fibreBlocks A δ h0 hmono) 0)}
    (L : (fibreBlocks A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0)
    (h : ∀ x ∈ S, L x ∈ T) : ∀ x ∈ closure S, L x ∈ closure T := fun _ hx =>
  map_mem_closure L.continuous hx h

/-- **`Φ_{u₂}` maps the fibre at `0` into the fibre at `u`.** -/
theorem ncGen_mulPhi_mem {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ fibreSpace jR4 A δ h0 hmono) :
    ncGen_mulPhi hus A δ h0 hmono 0 v ∈ ncGen_fibreSpace u A δ h0 hmono := by
  have hv' : v ∈ closure (formsSub jR4 A δ h0 hmono : Set _) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  have := ncGen_closure_mapsTo A δ h0 hmono _
    (fun _ hx => ncGen_mulPhi_formsSub hus A δ h0 hmono hx) v hv'
  change _ ∈ (((ncGen_formsSub u A δ h0 hmono).topologicalClosure :
    Submodule ℝ ((fibreBlocks A δ h0 hmono) 0)) : Set ((fibreBlocks A δ h0 hmono) 0))
  rw [Submodule.topologicalClosure_coe]; exact this

/-- **`Φ_{u₂}⁻¹` maps the fibre at `u` into the fibre at `0`.** -/
theorem ncGen_mulPhiInv_mem {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ ncGen_fibreSpace u A δ h0 hmono) :
    ncGen_mulPhiInv hus A δ h0 hmono 0 v ∈ fibreSpace jR4 A δ h0 hmono := by
  have hv' : v ∈ closure (ncGen_formsSub u A δ h0 hmono : Set _) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  have := ncGen_closure_mapsTo A δ h0 hmono _
    (fun _ hx => ncGen_mulPhiInv_formsSub hus A δ h0 hmono hx) v hv'
  change _ ∈ (((formsSub jR4 A δ h0 hmono).topologicalClosure :
    Submodule ℝ ((fibreBlocks A δ h0 hmono) 0)) : Set ((fibreBlocks A δ h0 hmono) 0))
  rw [Submodule.topologicalClosure_coe]; exact this

lemma ncGen_eqOn_closure {S : Set ((fibreBlocks A δ h0 hmono) 0)}
    (L : (fibreBlocks A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0)
    (h : ∀ x ∈ S, L x = x) : ∀ x ∈ closure S, L x = x := fun x hx =>
  (show EqOn L id S from h).closure L.continuous continuous_id hx

/-- `Φ Φ⁻¹ = 1` on the fibre at `u`. -/
theorem ncGen_mulPhi_mulPhiInv {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ ncGen_fibreSpace u A δ h0 hmono) :
    ncGen_mulPhi hus A δ h0 hmono 0 (ncGen_mulPhiInv hus A δ h0 hmono 0 v) = v := by
  have hv' : v ∈ closure (ncGen_formsSub u A δ h0 hmono : Set _) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  refine ncGen_eqOn_closure A δ h0 hmono
    ((ncGen_mulPhi hus A δ h0 hmono 0).comp (ncGen_mulPhiInv hus A δ h0 hmono 0)) ?_ v hv'
  intro x hx
  obtain ⟨ξ, -, hr⟩ := (ncGen_formsSub_u_iff A δ h0 hmono x).1 hx
  have h2 := ncGen_isFormRep_mulF δ h0 hmono (ncGen_isSmoothMat_Phi hus)
    (ncGen_isFormRep_mulF δ h0 hmono (ncGen_isSmoothMat_PhiInv hus) hr)
  have e : (fun y => (ncGen_Phi u y).comp ((ncGen_PhiInv u y).comp (ξ y))) = ξ := funext fun y => by
    rw [← ContinuousLinearMap.comp_assoc, ncGen_Phi_PhiInv, ContinuousLinearMap.id_comp]
  rw [e] at h2
  exact h2.unique hr

/-- `Φ⁻¹ Φ = 1` on the fibre at `0`. -/
theorem ncGen_mulPhiInv_mulPhi {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ fibreSpace jR4 A δ h0 hmono) :
    ncGen_mulPhiInv hus A δ h0 hmono 0 (ncGen_mulPhi hus A δ h0 hmono 0 v) = v := by
  have hv' : v ∈ closure (formsSub jR4 A δ h0 hmono : Set _) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  refine ncGen_eqOn_closure A δ h0 hmono
    ((ncGen_mulPhiInv hus A δ h0 hmono 0).comp (ncGen_mulPhi hus A δ h0 hmono 0)) ?_ v hv'
  intro x hx
  obtain ⟨ξ, -, hr⟩ := (ncGen_formsSub_0_iff A δ h0 hmono x).1 hx
  have h2 := ncGen_isFormRep_mulF δ h0 hmono (ncGen_isSmoothMat_PhiInv hus)
    (ncGen_isFormRep_mulF δ h0 hmono (ncGen_isSmoothMat_Phi hus) hr)
  have e : (fun y => (ncGen_PhiInv u y).comp ((ncGen_Phi u y).comp (ξ y))) = ξ := funext fun y => by
    rw [← ContinuousLinearMap.comp_assoc, ncGen_PhiInv_Phi, ContinuousLinearMap.id_comp]
  rw [e] at h2
  exact h2.unique hr

include hus in
/-- **The fibre at an arbitrary smooth centre `u` is an sc-subspace of the fibre blocks.** -/
theorem ncGen_isScSubspace :
    (fibreBlocks A δ h0 hmono).IsScSubspace (ncGen_fibreSpace u A δ h0 hmono) :=
  ncGen_isScSubspace_of (sphere3_formsDense jR4 (0 : Euc4) A δ h0 hmono)
    (ncGen_isClosed_fibreSpace A δ h0 hmono)
    (ncGen_mulPhi hus A δ h0 hmono) (ncGen_mulPhiInv hus A δ h0 hmono)
    (ncGen_toBase_mulF δ h0 hmono _) (ncGen_toBase_mulF δ h0 hmono _)
    (fun _ hx => ncGen_mulPhi_mem hus A δ h0 hmono hx)
    (fun _ hx => ncGen_mulPhiInv_mem hus A δ h0 hmono hx)
    (fun _ hx => ncGen_mulPhi_mulPhiInv hus A δ h0 hmono hx)

include hus in
/-- **`FormsDense` at an arbitrary smooth centre `u`**, with the atlas at `u`. -/
theorem ncGen_formsDense : FormsDense jR4 (ncMap_atlas u A) δ h0 hmono :=
  ncGen_isScSubspace hus A δ h0 hmono

/-- **The fibre at the centre `u`**: the forms along `u` anti-linear for `(j, J(u(y)))`, of class
`(2+m, δ_m)` on level `m`, built with the atlas `ncMap_atlas u A` (`ncGen_fibSc_eq`). -/
abbrev ncGen_fibSc : ScBanach :=
  (fibreBlocks A δ h0 hmono).ofSubspace (ncGen_isScSubspace hus A δ h0 hmono)

/-- `ncGen_fibSc` is the fibre sc-space `fibreSc` of the atlas at `u`. -/
theorem ncGen_fibSc_eq :
    ncGen_fibSc hus A δ h0 hmono = fibreSc jR4 (ncMap_atlas u A) δ h0 hmono
      (ncGen_formsDense hus A δ h0 hmono) := rfl

lemma ncGen_fibSc_coe_toBase (m : ℕ) (x : (ncGen_fibSc hus A δ h0 hmono) m) :
    ((ncGen_fibSc hus A δ h0 hmono).toBase m x).1 = (fibreBlocks A δ h0 hmono).toBase m x.1 :=
  (fibreBlocks A δ h0 hmono).ofSubspaceScale_coe_toBase
    (ncGen_isClosed_fibreSpace A δ h0 hmono) m x

lemma ncGen_fibSc_ext {m : ℕ} {x y : (ncGen_fibSc hus A δ h0 hmono) m}
    (h : (fibreBlocks A δ h0 hmono).toBase m x.1 = (fibreBlocks A δ h0 hmono).toBase m y.1) :
    x = y :=
  (ncGen_fibSc hus A δ h0 hmono).toBase_injective m
    (Subtype.ext (by rw [ncGen_fibSc_coe_toBase, ncGen_fibSc_coe_toBase]; exact h))

/-- `Φ_{u₂}` on level `m`, from the fibre at `0` to the fibre at `u`. -/
def ncGen_PhiLvl (m : ℕ) : (fibSc jR4 A δ h0 hmono) m →L[ℝ] (ncGen_fibSc hus A δ h0 hmono) m :=
  ((ncGen_mulPhi hus A δ h0 hmono m).comp
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace jR4 A δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (fibreBlocks A δ h0 hmono).toBase m (ncGen_mulPhi hus A δ h0 hmono m x.1) ∈
        ncGen_fibreSpace u A δ h0 hmono
      rw [ncGen_toBase_mulF]
      exact ncGen_mulPhi_mem hus A δ h0 hmono x.2

/-- `Φ_{u₂}⁻¹` on level `m`, from the fibre at `u` to the fibre at `0`. -/
def ncGen_PhiInvLvl (m : ℕ) :
    (ncGen_fibSc hus A δ h0 hmono) m →L[ℝ] (fibSc jR4 A δ h0 hmono) m :=
  ((ncGen_mulPhiInv hus A δ h0 hmono m).comp
    ((fibreBlocks A δ h0 hmono).levelSub
      (ncGen_fibreSpace u A δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (fibreBlocks A δ h0 hmono).toBase m (ncGen_mulPhiInv hus A δ h0 hmono m x.1) ∈
        fibreSpace jR4 A δ h0 hmono
      rw [ncGen_toBase_mulF]
      exact ncGen_mulPhiInv_mem hus A δ h0 hmono x.2

lemma ncGen_PhiLvl_val (m : ℕ) (x : (fibSc jR4 A δ h0 hmono) m) :
    (ncGen_PhiLvl hus A δ h0 hmono m x).1 = ncGen_mulPhi hus A δ h0 hmono m x.1 := rfl

lemma ncGen_PhiInvLvl_val (m : ℕ) (x : (ncGen_fibSc hus A δ h0 hmono) m) :
    (ncGen_PhiInvLvl hus A δ h0 hmono m x).1 = ncGen_mulPhiInv hus A δ h0 hmono m x.1 := rfl

lemma ncGen_PhiInvLvl_PhiLvl (m : ℕ) (x : (fibSc jR4 A δ h0 hmono) m) :
    ncGen_PhiInvLvl hus A δ h0 hmono m (ncGen_PhiLvl hus A δ h0 hmono m x) = x :=
  fibSc_ext jR4 A δ h0 hmono (by
    rw [ncGen_PhiInvLvl_val, ncGen_toBase_mulF, ncGen_PhiLvl_val, ncGen_toBase_mulF]
    exact ncGen_mulPhiInv_mulPhi hus A δ h0 hmono x.2)

lemma ncGen_PhiLvl_PhiInvLvl (m : ℕ) (x : (ncGen_fibSc hus A δ h0 hmono) m) :
    ncGen_PhiLvl hus A δ h0 hmono m (ncGen_PhiInvLvl hus A δ h0 hmono m x) = x :=
  ncGen_fibSc_ext hus A δ h0 hmono (by
    rw [ncGen_PhiLvl_val, ncGen_toBase_mulF, ncGen_PhiInvLvl_val, ncGen_toBase_mulF]
    exact ncGen_mulPhi_mulPhiInv hus A δ h0 hmono x.2)

/-- **Multiplication by `Φ_{u₂}` is an sc-isomorphism from the fibre at `0` onto the fibre at
`u`**, with inverse multiplication by `Φ_{u₂}⁻¹`. -/
def ncGen_fibIso : ScIso (fibSc jR4 A δ h0 hmono) (ncGen_fibSc hus A δ h0 hmono) where
  lvl m := ContinuousLinearEquiv.equivOfInverse (ncGen_PhiLvl hus A δ h0 hmono m)
    (ncGen_PhiInvLvl hus A δ h0 hmono m) (ncGen_PhiInvLvl_PhiLvl hus A δ h0 hmono m)
    (ncGen_PhiLvl_PhiInvLvl hus A δ h0 hmono m)
  incl_comm m x := ncGen_fibSc_ext hus A δ h0 hmono (by
    change (fibreBlocks A δ h0 hmono).toBase m ((fibreBlocks A δ h0 hmono).incl m
      (ncGen_PhiLvl hus A δ h0 hmono (m + 1) x).1) =
        (fibreBlocks A δ h0 hmono).toBase m
          (ncGen_PhiLvl hus A δ h0 hmono m ((fibSc jR4 A δ h0 hmono).incl m x)).1
    rw [show (fibreBlocks A δ h0 hmono).toBase m ((fibreBlocks A δ h0 hmono).incl m
      (ncGen_PhiLvl hus A δ h0 hmono (m + 1) x).1) = (fibreBlocks A δ h0 hmono).toBase (m + 1)
        (ncGen_PhiLvl hus A δ h0 hmono (m + 1) x).1 from rfl, ncGen_PhiLvl_val, ncGen_PhiLvl_val,
      ncGen_toBase_mulF, ncGen_toBase_mulF]
    rfl)

lemma ncGen_fibIso_zero_val (x : (fibSc jR4 A δ h0 hmono) 0) :
    (ncGen_fibIso hus A δ h0 hmono 0 x).1 = ncGen_mulPhi hus A δ h0 hmono 0 x.1 := rfl

end Fibre

end GWMemoir
