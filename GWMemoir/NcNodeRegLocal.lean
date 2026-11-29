import GWMemoir.NcNodeRegFrozen
import GWMemoir.NcNodeDerCoef

/-!
# Localizing the nonlinear part near the nonconstant nodal map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102)
and Theorem 4.17 (p. 110), for the data of `GWMemoir.NcNodeBase`.

The nonlinear part `Ñ(η)` of the section only sees `η` near the support of the cut-off `χ`:
where `χ = 0`, `Ñ(η) = 0` (`ncDer_Nform_eq_zero`).  With a smooth `ρ`, equal to `1` near the
support of `χ` and to `0` near the closure of the polar regions and the nodal points
(`nreg_exists_bump`), multiplication by `ρ` is a map `M_ρ` of the nodal blocks
(`GWMemoir.NcNodeFrMul`), and

* **`nreg_Nform_loc`**: `Ñ(ρ η) = Ñ(η)`;
* **`nreg_NL_loc`**: on the blocks, `Ñ(M_ρ v) = Ñ(v)` for every `v ∈ H^{3,δ₀}_c`;
* **`nreg_mul_up`**: if every disc block of `v` (level `m`) is of class `H^{4+m,0}`, then
  `M_ρ v` is on level `m + 1`.  Its neck blocks are `0`, so no regularity on the necks enters.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace NcNodeData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}

/-! ## 1. The bump -/

section Bump

variable (N : NcNodeData E A)

/-- **A smooth `ρ`, `= 1` near the support of `χ` and `= 0` near the closure of the polar
regions and the nodal points**, when `χ` vanishes near that closure. -/
theorem nreg_exists_bump (hχc : ∀ y ∈ closure (ncFrPol A), ∀ᶠ y' in 𝓝 y, N.chi y' = 0) :
    ∃ ρ : twoSpheres.S → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ ρ ∧
      (∀ y ∈ closure (ncFrPol A), ∀ᶠ y' in 𝓝 y, ρ y' = 0) ∧
      ∀ y ∈ tsupport N.chi, ∀ᶠ y' in 𝓝 y, ρ y' = 1 := by
  have hK : tsupport N.chi ⊆ (closure (ncFrPol A))ᶜ := fun y hy hc =>
    (notMem_tsupport_iff_eventuallyEq.2 (hχc y hc)) hy
  obtain ⟨U, hU, hKU, hUc⟩ := normal_exists_closure_subset (isClosed_tsupport N.chi)
    isClosed_closure.isOpen_compl hK
  obtain ⟨V, hV, hUV, hVc⟩ := normal_exists_closure_subset isClosed_closure
    isClosed_closure.isOpen_compl hUc
  obtain ⟨ρ, hρ, -, hsupp, h1⟩ := exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, E2)
    (n := (⊤ : ℕ∞)) hV isClosed_closure hUV
  refine ⟨ρ, hρ, fun y hy => ?_, fun y hy => ?_⟩
  · have hy' : y ∉ tsupport ρ := by
      rw [tsupport, hsupp]
      exact fun h => hVc h hy
    exact notMem_tsupport_iff_eventuallyEq.1 hy'
  · filter_upwards [hU.mem_nhds (hKU hy)] with y' hy'
    exact (h1 y').1 (subset_closure hy')

end Bump

/-- The coefficient `c(y) = ρ(y) · 1`. -/
def nregC (ρ : twoSpheres.S → ℝ) (y : twoSpheres.S) : E →L[ℝ] E :=
  ρ y • ContinuousLinearMap.id ℝ E

lemma nregC_core {ρ : twoSpheres.S → ℝ} (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ ρ)
    (hρ0 : ∀ y ∈ closure (ncFrPol A), ∀ᶠ y' in 𝓝 y, ρ y' = 0) :
    NcFrCoreMat A (nregC (E := E) ρ) := by
  refine ⟨hρ.smul contMDiff_const, fun y hy => ?_⟩
  filter_upwards [hρ0 y (subset_closure hy)] with y' hy'
  rw [nregC, hy', zero_smul]

/-! ## 2. Locality of the nonlinear part -/

section Loc

variable (N : NcNodeData E A)

/-- **`Ñ(ρ η) = Ñ(η)`** when `ρ = 1` near the support of `χ`. -/
theorem nreg_Nform_loc {ρ : twoSpheres.S → ℝ}
    (hρ1 : ∀ y ∈ tsupport N.chi, ∀ᶠ y' in 𝓝 y, ρ y' = 1) (η : Section E twoSpheres) :
    N.Nform (fun y => nregC ρ y (η y)) = N.Nform η := by
  funext y
  by_cases hy : y ∈ tsupport N.chi
  · have hev : (fun y => nregC ρ y (η y)) =ᶠ[𝓝 y] η := by
      filter_upwards [hρ1 y hy] with y' hy'
      simp [nregC, hy']
    have e0 : nregC ρ y (η y) = η y := hev.self_of_nhds
    have e1 : dForm (X := twoSpheres) (fun y => nregC ρ y (η y)) y =
        dForm (X := twoSpheres) η y := hev.mfderiv_eq
    have hev2 : N.wv (fun y => nregC ρ y (η y)) =ᶠ[𝓝 y] N.wv η := by
      filter_upwards [hev] with y' hy'
      exact congrArg (· + N.u y') hy'
    have e2 : dForm (X := twoSpheres) (N.wv (fun y => nregC ρ y (η y))) y =
        dForm (X := twoSpheres) (N.wv η) y := hev2.mfderiv_eq
    have e3 : N.chiEta (fun y => nregC ρ y (η y)) y = N.chiEta η y := by
      change N.chi y • nregC ρ y (η y) = N.chi y • η y
      rw [e0]
    have hG : N.G (fun y => nregC ρ y (η y)) y = N.G η y := by
      dsimp only [G]
      rw [e2, e3]
    change N.G _ y - projF N.J0 (dForm _) y = N.G η y - projF N.J0 (dForm η) y
    rw [ncDer_projF_apply, ncDer_projF_apply, e1, hG]
  · have h0 : N.chi y = 0 := image_eq_zero_of_notMem_tsupport hy
    rw [N.ncDer_Nform_eq_zero h0, N.ncDer_Nform_eq_zero h0]

variable (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi)

include hsm in
/-- **`Ñ(M_ρ v) = Ñ(v)`** on the blocks of level `0`, for every `v ∈ H^{3,δ₀}_c`. -/
theorem nreg_NL_loc {ρ : twoSpheres.S → ℝ} (hcc : NcFrCoreMat A (nregC (E := E) ρ))
    (hρ1 : ∀ y ∈ tsupport N.chi, ∀ᶠ y' in 𝓝 y, ρ y' = 1) {v : (blocks A δ h0 hmono) 0}
    (hv : v ∈ sectionSpace A δ h0 hmono) :
    N.NL G δ h0 hmono hA hδ 0 (ncFrMulL A δ h0 hmono hcc.1 0 v) = N.NL G δ h0 hmono hA hδ 0 v := by
  rw [sectionSpace_eq_sectionsSub continuous_const A δ h0 hmono] at hv
  obtain ⟨η, hc, -, hr⟩ := hv
  have h1 := N.isFormRep_NL hsm G δ h0 hmono hA hδ (ncFr_isContSection_mul hcc.1 hc)
    (ncFr_isRep_mul hcc hr)
  have h2 := N.isFormRep_NL hsm G δ h0 hmono hA hδ hc hr
  rw [N.nreg_Nform_loc hρ1 η] at h1
  exact ncFr_isFormRep_unique A δ h0 hmono h1 h2

end Loc

/-! ## 3. The multiplication on level `m + 1` -/

section Up

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {c : twoSpheres.S → E →L[ℝ] E} (hc : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ c)

/-- **`M_c v` is on level `m + 1`** when every disc block of `v` (level `m`) is of class
`H^{4+m,0}`. -/
theorem nreg_mul_up (m : ℕ) (z : (blocks A δ h0 hmono) m)
    (hz : ∀ il, ∃ u : H (2 + m + 2) (le_refl (0 : ℝ)), H.val u = H.val (z.1 il)) :
    ncFrMulL A δ h0 hmono hc 0 ((blocks A δ h0 hmono).toBase m z) ∈
      range ((blocks A δ h0 hmono).toBase (m + 1)) := by
  choose u hu using hz
  set hd := Neck.δ_nonneg δ h0 hmono (m + 1)
  let w : (blocks A δ h0 hmono) (m + 1) :=
    ⟨fun ik => ∑ l, inclH hd hd (by omega : 3 + (m + 1) ≤ 2 + m + 2) le_rfl
      (idCC.op (2 + m + 2) (le_refl 0) (contDiff_ncFrMulCoef A hc ik.1 ik.2 l)
        (tsupport_ncFrMulCoef A c ik.1 ik.2 l) hd (u (ik.1, l))), 0⟩
  refine ⟨w, ?_⟩
  rw [← toBase_ncFrMulL A δ h0 hmono hc m z]
  refine Prod.ext (funext fun ik => ?_) ?_
  · apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    change H.val (((blocks A δ h0 hmono).toBase (m + 1) w).1 ik) =
      H.val (((blocks A δ h0 hmono).toBase m (ncFrMulL A δ h0 hmono hc m z)).1 ik)
    rw [val_blocks_toBase, val_blocks_toBase, val_ncFrMulL]
    have e : H.val (w.1 ik) = ∑ l, idCC.compMul (ncFrMulCoef A c ik.1 ik.2 l)
        (H.val (z.1 (ik.1, l))) := by
      refine (map_sum (valCLM (3 + (m + 1)) hd) _ _).trans
        (Finset.sum_congr rfl fun l _ => ?_)
      exact (ChartChange.val_op (contDiff_ncFrMulCoef A hc ik.1 ik.2 l)
        (tsupport_ncFrMulCoef A c ik.1 ik.2 l) hd (u (ik.1, l))).trans
          (congrArg _ (hu (ik.1, l)))
    exact e
  · rw [blocks_toBase_snd_zero A δ h0 hmono (m + 1) (w := w) rfl,
      blocks_toBase_snd_zero A δ h0 hmono m (ncFrMulL_snd A δ h0 hmono hc m z)]

end Up

end NcNodeData

end GWMemoir
