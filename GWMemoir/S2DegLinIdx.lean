import GWMemoir.S2DegLinLin
import GWMemoir.S2DegIndex
import GWMemoir.S2IdxRep

/-!
# `Ψ_u⁻¹ (1 − P₂) ∂̄ Ψ_u` in two charts, and `D_Z` on representatives, at a smooth centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101) and
Proposition 4.23 (1) (p. 118) on `sphere3`, `J = jStd`, at a smooth centre `u : S² → S²`.  The
point is read in the chart at `z`, the value in the chart at `u(z)`; `U = φ_{u z} ∘ u ∘ φ_z⁻¹`
(`GWMemoir.S2DegLin.s2U`).  With `Ψ̃_u(x) = Ψ̃_{u z}(U x)` (`s2PsiU`, the reading of `Ψ_u` used by
`GWMemoir.S2Deg.degSecIso`):

* `s2PsiU_s2C`: `Ψ̃_u(x) c̃(x) = Ψ(u y) η(y)`, `y = φ_z⁻¹ x`, `c̃ = GWMemoir.S2DegLin.s2C`;
* **`s2_conj_dbar`**: for `c̃` differentiable at `x ∈ dom U`,

    `Ψ̃_u⁻¹ (1 − P₂) ½ (d(Ψ̃_u c̃) + i d(Ψ̃_u c̃) j̃_z) = Q(x, 0)(dc̃) + Z̃_u(x) c̃(x)`,

  `Q(x, 0) L = ½ (L + J̃_{u z}(U x) L j̃_z(x))` the coefficient of `Dc̃` in the linearization
  at `η = 0` (`GWMemoir.S2DegLin.s2Qm_zero`), `Z̃_u` of order zero (`s2ZU`);
* **`s2_index_of_scPlus`**: if on level `0`, `D f_u(0) = D_Z + S` for one `D_Z` of
  `GWMemoir.S2Deg.degCR` (`P_k = P₂ ∘ u`) and an sc⁺-operator `S`, the linearization of `f_u` at
  `0` is sc-Fredholm of index `2 + 2k`;
* **`s2CR_isFormRep`**: `D_Z v` represents `Ψ_u⁻¹ (½ (dξ + i dξ j) + Z ξ)`, `ξ = Ψ_u η`, for `η`
  continuous represented by `v`.

At `u = id` this is `GWMemoir.S2IdxChart`, `GWMemoir.S2IdxRed` and `GWMemoir.S2IdxRep`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

namespace S2DegLin

/-! ## 1. `Ψ_u` in two charts -/

section Chart

variable (u : sphere3.S → S2)

/-- **`Ψ_u` read in two charts**: `Ψ̃_u(x) = Ψ̃_{u z}(U x)`. -/
def s2PsiU (z : S2) (x : E2) : E2 →L[ℝ] C2 := s2PsiC (u z) (s2U u z x)

/-- **The zeroth-order term** `Z̃_u(x) e w = Ψ̃_u(x)⁻¹ ½ (dΨ̃_u(w) e + i dΨ̃_u(j̃_z w) e)`. -/
def s2ZU (z : S2) (x e w : E2) : E2 :=
  s2PsiInvC (u z) (s2U u z x) ((1 / 2 : ℝ) • (fderiv ℝ (s2PsiU u z) x w e +
    J0C (fderiv ℝ (s2PsiU u z) x (s2J jStd z x w) e)))

variable {u}

lemma contDiffOn_s2PsiU (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (z : S2) :
    ContDiffOn ℝ ∞ (s2PsiU u z) (s2UDom u z) :=
  (contDiff_s2PsiC (u z)).comp_contDiffOn (contDiffOn_s2U hu z)

lemma contDiffOn_s2PsiInvU (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (z : S2) :
    ContDiffOn ℝ ∞ (fun x => s2PsiInvC (u z) (s2U u z x)) (s2UDom u z) :=
  (contDiff_s2PsiInvC (u z)).comp_contDiffOn (contDiffOn_s2U hu z)

lemma differentiableAt_s2PsiU (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {z : S2} {x : E2}
    (hx : x ∈ s2UDom u z) : DifferentiableAt ℝ (s2PsiU u z) x :=
  ((contDiffOn_s2PsiU hu z).contDiffAt
    ((isOpen_s2UDom hu.continuous z).mem_nhds hx)).differentiableAt (by simp)

/-- `Ψ̃_u(x) c̃(x) = Ψ(u y) η(y)`, `y = φ_z⁻¹ x`. -/
lemma s2PsiU_s2C {z : S2} (η : Section E2 sphere3) {x : E2} (hx : x ∈ s2UDom u z) :
    s2PsiU u z x (s2C u z η x) =
      s2Psi (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) (η ((extChartAt 𝓘(ℝ, E2) z).symm x)) := by
  simp only [s2PsiU, s2PsiC, ContinuousLinearMap.comp_apply]
  rw [s2ci_eq, s2U_symm hx, s2C_tcc η hx]

/-- `Ψ̃_u(x)⁻¹ = T_{u y → u z} ∘ Ψ(u y)⁻¹`, `y = φ_z⁻¹ x`. -/
lemma s2PsiInvU_eq {z : S2} {x : E2} (hx : x ∈ s2UDom u z) (c : C2) :
    s2PsiInvC (u z) (s2U u z x) c =
      tangentCoordChange 𝓘(ℝ, E2) (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) (u z)
        (u ((extChartAt 𝓘(ℝ, E2) z).symm x))
        (s2PsiInv (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) c) := by
  simp only [s2PsiInvC, ContinuousLinearMap.comp_apply]
  rw [s2ci_eq, s2U_symm hx]

lemma fderiv_s2PsiU_apply (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {z : S2} {c : E2 → E2}
    {x : E2} (hx : x ∈ s2UDom u z) (hc : DifferentiableAt ℝ c x) (w : E2) :
    fderiv ℝ (fun x' => s2PsiU u z x' (c x')) x w =
      s2PsiU u z x (fderiv ℝ c x w) + fderiv ℝ (s2PsiU u z) x w (c x) := by
  have hP : HasFDerivAt (s2PsiU u z) (fderiv ℝ (s2PsiU u z) x) x :=
    (differentiableAt_s2PsiU hu hx).hasFDerivAt
  rw [(hP.clm_apply hc.hasFDerivAt).fderiv]
  simp

/-- **`Ψ_u⁻¹ (1 − P₂) ∂̄ Ψ_u = Q(·, 0) d + Z̃_u` in two charts**: for `c̃` differentiable at
`x ∈ dom U`, the conjugate of the Cauchy–Riemann operator applied to `Ψ̃_u c̃` is the first-order
part `Q(x, 0)(dc̃) = ½ (dc̃ + J̃_{u z}(U x) dc̃ j̃_z(x))` of the linearization of `f_u` at `η = 0`,
plus `Z̃_u(x) c̃(x)`. -/
theorem s2_conj_dbar (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {z : S2} {c : E2 → E2} {x : E2}
    (hx : x ∈ s2UDom u z) (hc : DifferentiableAt ℝ c x) (w : E2) :
    s2PsiInvC (u z) (s2U u z x) ((1 - P2 (s2ci (u z) (s2U u z x))) ((1 / 2 : ℝ) •
      (fderiv ℝ (fun x' => s2PsiU u z x' (c x')) x w +
        J0C (fderiv ℝ (fun x' => s2PsiU u z x' (c x')) x (s2J jStd z x w))))) =
      s2Qm jStd u z (x, 0) (fderiv ℝ c x) w + s2ZU u z x (c x) w := by
  rw [s2PsiInvC_one_sub, fderiv_s2PsiU_apply hu hx hc, fderiv_s2PsiU_apply hu hx hc,
    map_add J0C, s2PsiU, ← s2PsiC_s2J, s2Qm_zero, s2ZU]
  simp only [map_smul, map_add, s2PsiInvC_s2PsiC, _root_.smul_apply,
    _root_.add_apply, ContinuousLinearMap.comp_apply, smul_add]
  abel

end Chart

/-! ## 2. The index from a level-`0` identity -/

section Red

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {k : ℕ} (hk : ∀ y : sphere3.S, projK k y = P2 (u y))
  {Z : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2} (hZ : IsDiscSmooth Z) (hZa : IsAntiZ (jC2.J 0) Z)

/-- The linearization operator of Proposition 4.23 at `η = 0`, for `J = jStd`, at `u`. -/
abbrev s2LinOp : ScOperator (s2SecSc hu hA δ h0 hmono) (s2FibSc jStd hu hA δ h0 hmono) :=
  derivOpAt (isScSmooth_s2F jStd hu hA G δ h0 hmono) (s2_zero_mem_lvlSet hu hA δ h0 hmono)
    (s2SecSc hu hA δ h0 hmono).zero_mem_smoothLvl_one

/-- **Proposition 4.23 (1) at `0` from `D f_u(0) = D_Z + S`**, `S` an sc⁺-operator: index
`2 + 2k`. -/
theorem s2_index_of_scPlus (hδ : 0 < δ 0)
    (S : ScPlus (s2SecSc hu hA δ h0 hmono) (s2FibSc jStd hu hA δ h0 hmono))
    (h : ∀ v, s2DF jStd hu hA G δ h0 hmono v =
      S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa 0 v + S.toScOperator 0 v) :
    IsScFredholm (s2LinOp hu hA G δ h0 hmono) ∧
      scIndex (s2LinOp hu hA G δ h0 hmono) = 2 + 2 * k := by
  have e : s2LinOp hu hA G δ h0 hmono =
      S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa + S.toScOperator :=
    ScOperator.ext_base (ContinuousLinearMap.ext fun v => by
      rw [derivOpAt_s2F_zero]; exact h v)
  obtain ⟨h1, h2⟩ := S2Deg.degCR_index hu hA G δ h0 hmono hk hZ hZa hδ
  rw [e]
  exact ⟨proposition_1_1_11_preprint h1 S, (proposition_1_1_11_index h1 S).trans h2⟩

/-- **Proposition 4.23 (1) at `0` from `D f_u(0) = D_Z`** on level `0`. -/
theorem s2_index_of_eq (hδ : 0 < δ 0)
    (h : ∀ v, s2DF jStd hu hA G δ h0 hmono v = S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa 0 v) :
    IsScFredholm (s2LinOp hu hA G δ h0 hmono) ∧
      scIndex (s2LinOp hu hA G δ h0 hmono) = 2 + 2 * k := by
  have e : s2LinOp hu hA G δ h0 hmono = S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa :=
    ScOperator.ext_base (ContinuousLinearMap.ext fun v => by
      rw [derivOpAt_s2F_zero]; exact h v)
  rw [e]
  exact S2Deg.degCR_index hu hA G δ h0 hmono hk hZ hZa hδ

/-! ## 3. `D_Z` on representatives -/

/-- **`D_Z` on representatives**: for `η` continuous, represented by `v`, `D_Z v` represents
`Ψ_u⁻¹ (½ (dξ + i dξ j) + Z ξ)`, `ξ = Ψ_u η`. -/
theorem s2CR_isFormRep {η : Section E2 sphere3} (hc : IsContSection u η)
    {v : (s2SecSc hu hA δ h0 hmono) 0} (hr : IsRep η v.1) :
    IsFormRep (fun y => (s2PsiInv (u y)).comp (s2CRForm Z (fun y => s2Psi (u y) (η y)) y))
      (S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa 0 v).1 := by
  set ξ : Section C2 sphere3 := fun y => s2Psi (u y) (η y)
  set x := S2Deg.degSecIso hu hA δ h0 hmono hk 0 v
  obtain ⟨hr', hD⟩ := S2Deg.degCR_rep hu hA G δ h0 hmono hk hZ hZa hr
  have hc' := S2Deg.isCont_T hu hc
  have hP := (isHoloProj_projK k).smooth
  have h1 : IsFormRep (projF J0C (dForm ξ))
      (crSc jC2 (S2Deg.degGlueC G) δ h0 hmono 0 x.1).1 := by
    rw [crSc_zero, crBase_apply]
    exact isFormRep_linOp rfl sphere3_chartsOnto (fun _ => rfl) (S2Deg.degGlueC G) hc' hr' J0C
  have h2 : IsFormRep (zerForm Z ξ)
      ((zerSc jC2 (S2Deg.cAtlas A) δ h0 hmono hZ hZa).toScOperator 0 x.1).1 := by
    rw [zerSc_zero_val]
    exact isFormRep_zerOp (S2Deg.cAtlas A) δ h0 hmono hZ hr'
  have h1' := h1.sub (ncGen_isFormRep_mulF δ h0 hmono hP h1)
  have h2' := h2.sub (ncGen_isFormRep_mulF δ h0 hmono hP h2)
  have h3 := h1'.add h2'
  have hv : ((okOp k (S2Deg.cAtlas A) (S2Deg.degGlueC G) δ h0 hmono +
      (iokPert jC2 (S2Deg.cAtlas A) δ h0 hmono (isHoloProj_projK k) hZ hZa).toScOperator) 0
        x).1.1 =
      ((crSc jC2 (S2Deg.degGlueC G) δ h0 hmono 0 x.1).1 -
        ncGen_mulF δ h0 hmono hP 0 (crSc jC2 (S2Deg.degGlueC G) δ h0 hmono 0 x.1).1) +
      (((zerSc jC2 (S2Deg.cAtlas A) δ h0 hmono hZ hZa).toScOperator 0 x.1).1 -
        ncGen_mulF δ h0 hmono hP 0
          ((zerSc jC2 (S2Deg.cAtlas A) δ h0 hmono hZ hZa).toScOperator 0 x.1).1) := by
    change ((okOp k (S2Deg.cAtlas A) (S2Deg.degGlueC G) δ h0 hmono 0 x).1 +
      ((iokPert jC2 (S2Deg.cAtlas A) δ h0 hmono (isHoloProj_projK k) hZ hZa).toScOperator 0
        x).1).1 = _
    have a1 := congrArg Subtype.val
      (iokOp_val jC2 (S2Deg.cAtlas A) (S2Deg.degGlueC G) δ h0 hmono (isHoloProj_projK k) 0 x)
    have a2 := congrArg Subtype.val (iokPert_zero_val _ _ _ _ _ _ hZ hZa x)
    exact congrArg₂ (· + ·) a1 a2
  rw [← hv] at h3
  convert hD _ h3 using 1
  funext y
  refine ContinuousLinearMap.ext fun w => ?_
  change s2PsiInv (u y) ((projF J0C (dForm ξ) y + zerForm Z ξ y) w) =
    s2PsiInv (u y) (((projF J0C (dForm ξ) y - (projK k y).comp (projF J0C (dForm ξ) y)) +
      (zerForm Z ξ y - (projK k y).comp (zerForm Z ξ y))) w)
  have hP0 : ∀ c : C2, s2PsiInv (u y) (projK k y c) = 0 := fun c => by
    rw [hk y]; exact s2PsiInv_P2 (u y) c
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.sub_apply, map_add,
    map_sub, hP0, sub_zero]

end Red

end S2DegLin

end GWMemoir
