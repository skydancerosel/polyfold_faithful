import GWMemoir.P1NN28

/-!
# Two ghost-bubble charts of one stratum: the far rest on the ghost sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56),
§3.1 (p. 66), Prop 4.12 and Thm 5.7 (the composition with smooth functions) and Lemmas 3.14–3.17
(the transitions between charts of the same type), for the ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

On the ghost sphere the new section of the transition over `a = 0` is `η' = G(η)`
(`GWMemoir.p1nn_ghost_read_small`, `G` smooth on `ℝ²`).  The far part
`p1nnGF χ η' = 0 ⊔ χ η'(inr ·)` of the rest (`GWMemoir.P1NN27`), `χ = p1nnChiN`, is carried by
the ghost sphere away from the node.  Its blocks in the constant atlas of `twoSpheres` are
produced through `sphere3`:

1. the section `η(inr ·)`, cut off near the node, is moved to the blocks of a constant atlas of
   `sphere3` (the multiplier `p1nsMul2` of `GWMemoir.P1NSmTo6`, the transfer
   `t4kk_transOut_side` on the ghost side, and the inclusion `p1nsJ` of `ℝ²` in `ℝ³`):
   `ξ = φ η(inr ·) + (1 − φ) η(inr e₂)` with `φ = p1nnPhiG = 1` where `χ ≠ 0`
   (**`p1nn_ghost_inputs`**);
2. the composition operator of `GWMemoir.P1NSmTo5` with the coefficients
   `λ e_k*(G(0)) + e_k*(G(Z) − G(0))` (**`p1nnGhCoef`**), at the parameter `λ = 1`, gives the
   blocks of `G ∘ ξ` (**`p1nn_ghSB_isRep`**);
3. the transfer `t4kk_transIn_side` on the ghost side and the cut-off `χ` gives the blocks of
   `0 ⊔ χ G(ξ) = 0 ⊔ χ G(η(inr ·))`.

**`p1nn_ghostFar`**: an sc-smooth map `F` from the blocks of `p1NAtlas` to those of the constant
atlas with `F(v)` representing `p1nnGF p1nnChiN η'` whenever `v` represents `η` and
`η' = G(η)` on the ghost sphere.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold MeasureTheory
open Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The cut-off `φ` on the ghost sphere -/

section Phi

lemma p1nn_Hs_218_114 : p1nnHs (21 / 8) < p1nnHs (11 / 4) := p1nnHs_strictMono (by norm_num)

/-- **The cut-off of the transfer on the ghost sphere**: `1` at height `≤ H(21/8)`, `0` at height
`≥ H(11/4)`. -/
def p1nnPhiG : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ := p1nsCutS' (p1nnHs (21 / 8)) (p1nnHs (11 / 4))

/-- `φ` vanishes near `e₂`. -/
lemma p1nnPhiG_near : ∀ᶠ y in 𝓝 (pt 2), p1nnPhiG y = 0 := by
  have hc : Continuous p1nsHt := contMDiff_p1nsHt.continuous
  have hm : ∀ᶠ y in 𝓝 (pt 2), p1nnHs (11 / 4) < p1nsHt y :=
    hc.continuousAt.eventually (lt_mem_nhds (by rw [p1nsHt_pt2]; exact p1nnHs_lt_one _))
  filter_upwards [hm] with y hy
  change 1 - p1nsCut _ _ y = 0
  rw [p1nsCut_eq_one p1nn_Hs_218_114 hy.le, sub_self]

/-- **`φ = 1` where `χ ≠ 0`**, `χ = p1nnChiN`. -/
lemma p1nnPhiG_one {y : S2} (hy : p1nnChiN y ≠ 0) : p1nnPhiG y = 1 := by
  have hle : p1nsHt y ≤ p1nnHs (21 / 8) := by
    by_contra h
    apply hy
    change 1 - p1nsCut _ _ y = 0
    rw [p1nsCut_eq_one p1nnChiN_lohi (not_le.1 h).le, sub_self]
  change 1 - p1nsCut _ _ y = 1
  rw [p1nsCut_eq_zero p1nn_Hs_218_114 hle, sub_zero]

end Phi

/-! ## 2. The inputs on `sphere3` -/

section Inputs

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hGl : GlueCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (As : SectionAtlas (E := E2) sphere3 ncMU)

lemma p1nn_cutZ_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (p1nsCut (-1 / 2) 0) := contMDiff_p1nsCut _ _

lemma p1nn_cutZ_zero (y : S2) (hy : p1nsHt y ≤ -1 / 2) : p1nsCut (-1 / 2) 0 y = 0 :=
  p1nsCut_eq_zero (by norm_num) hy

lemma p1nn_cutZ_one (y : S2) (hy : 9 / 10 ≤ p1nsHt y) : p1nsCut (-1 / 2) 0 y = 1 :=
  p1nsCut_eq_one (by norm_num) (by linarith)

include hA hGl in
/-- **The ghost section on `sphere3`**: for `φ` smooth and vanishing near `e₂`, an sc-operator
from the blocks of `p1NAtlas` to those of the constant atlas of `sphere3` with values in `ℝ³`
mapping the representatives of `η` to those of `ι(φ η(inr ·) + (1 − φ) η(inr e₂))`. -/
theorem p1nn_ghost_inputs (hs : ∀ j, A.s0 j = 1) (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯)
    (hφ : ∀ᶠ y in 𝓝 (pt 2), φ y = 0) :
    ∃ X : ScOperator (blocks (p1NAtlas A hA) δ h0 hmono) (blocks (p1nsCst E3 As) δ h0 hmono),
      ∀ (η : Section E2 twoSpheres) (v : (blocks (p1NAtlas A hA) δ h0 hmono) 0),
        IsRep (A := p1NAtlas A hA) η v →
        IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (φ y • η (Sum.inr y) +
          (1 - φ y) • η (Sum.inr (pt 2)))) (X 0 v) := by
  obtain ⟨T, hT⟩ := t4kk_transOut_side (p1nsCst E2 As) δ h0 hmono (p1nsCst E2 A) δ h0 hmono
    (p1nsCst_isStdNeck hA) (p1nsCst_glueCharts hGl) false φ hφ
  refine ⟨(p1nsJ δ h0 hmono).comp (T.comp
    (p1nsMul2 hA δ h0 hmono p1nn_cutZ_smooth p1nn_cutZ_zero)), fun η v hv => ?_⟩
  have h1 := p1ns_mul2_isRep hA δ h0 hmono p1nn_cutZ_smooth p1nn_cutZ_zero hs p1nn_cutZ_one hv
  have h2 := hT _ _ h1
  exact p1nsJ_isRep h2

end Inputs

/-! ## 3. The coefficients of the composition -/

section Coef

/-- The section of the coefficients read in `ℝ²` through the first two coordinates of `ℝ³`
(one parameter). -/
def p1nnGhZ : (Fin 2 ⊕ P1nsIx 1 → ℝ) →L[ℝ] E2 :=
  ∑ l : Fin (Module.finrank ℝ E2),
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ P1nsIx 1 => ℝ)
      (Sum.inr (Sum.inr (0, Fin.castLE p1ns_finrank_le l)))).smulRight (Module.finBasis ℝ E2 l)

lemma p1nnGhZ_eq (P : Fin 2 ⊕ P1nsIx 1 → ℝ) {Z : E2}
    (h : ∀ l, P (Sum.inr (Sum.inr (0, l))) = crd l (p1nsI23 Z)) : p1nnGhZ P = Z := by
  simp only [p1nnGhZ, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, h]
  have e : ∀ l : Fin (Module.finrank ℝ E2),
      crd (Fin.castLE p1ns_finrank_le l : Fin (Module.finrank ℝ E3)) (p1nsI23 Z) = crd l Z :=
    fun l => crd_p1nsI23_castLE l Z
  simp only [e]
  exact (Module.finBasis ℝ E2).sum_repr Z

variable {Gf : E2 → E2} (hGf : ContDiff ℝ ∞ Gf)

/-- The coefficient `λ e_k*(G(0)) + e_k*(G(Z) − G(0))`. -/
def p1nnGhG (Gf : E2 → E2) (k : Fin (Module.finrank ℝ E2)) (P : Fin 2 ⊕ P1nsIx 1 → ℝ) : ℝ :=
  P (Sum.inr (Sum.inl 0)) * crd k (Gf 0) + (crd k (Gf (p1nnGhZ P)) - crd k (Gf 0))

include hGf in
lemma contDiff_p1nnGhG (k : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1nnGhG Gf k) := by
  have h1 : ContDiff ℝ ∞ fun P : Fin 2 ⊕ P1nsIx 1 → ℝ => P (Sum.inr (Sum.inl 0)) :=
    contDiff_apply ℝ ℝ _
  have h2 : ContDiff ℝ ∞ fun P : Fin 2 ⊕ P1nsIx 1 → ℝ => crd k (Gf (p1nnGhZ P)) :=
    (LinearMap.toContinuousLinearMap (crd (E := E2) k)).contDiff.comp
      (hGf.comp p1nnGhZ.contDiff)
  exact (h1.mul contDiff_const).add (h2.sub contDiff_const)

/-- **The coefficients of the composition with `G` on the ghost sphere.** -/
def p1nnGhCoef (As : SectionAtlas (E := E2) sphere3 ncMU) : P1nsCoef As 1 where
  g _ k := p1nnGhG Gf k
  cd _ k := contDiff_p1nnGhG hGf k
  g0 _ k := by simp [p1nnGhG]

end Coef

/-! ## 4. The output of the composition -/

section SB

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (GB : GlueData (p1nsCst E3 As))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {Gf : E2 → E2} (hGf : ContDiff ℝ ∞ Gf)

/-- **The output blocks represent `G ∘ ξ`**, in the constant atlas of `sphere3` with values in
`ℝ²`, for inputs `(1, v, ·, ·)` with `v` representing `ι ξ`. -/
theorem p1nn_ghSB_isRep {ξ : S2 → E2} {X : (p1nsX 1 As δ h0 hmono) 0}
    (hX1 : (X.1 : Fin 1 → ℝ) = 1)
    (hXv : IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (ξ y)) X.2.1) :
    IsRep (A := p1nsCst E2 As) (fun y : sphere3.S => Gf (ξ y))
      (p1nsSB GB δ h0 hmono (p1nnGhCoef hGf As) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
  filter_upwards [coeFn_p1nsSB GB δ h0 hmono (p1nnGhCoef hGf As) 0 X (i, k),
    ae_all_iff.2 fun l => p1ns_rec_rep GB hXv i l] with p hp h1p
  change (H.val ((p1nsSB GB δ h0 hmono _ 0 X).1 (i, k)) : ℝ × ℝ → ℝ) p = _
  rw [hp, p1ns_discRep_cst3]
  set y := sphere3.discPt (As.center i) (As.ε i) p with hy
  change discCut p * p1nnGhG Gf k _ = discCut p * crd k (Gf (ξ y))
  by_cases hdc : discCut p = 0
  · rw [hdc, zero_mul, zero_mul]
  have hchi : chiP p = 1 := by
    have e := discCut_mul_chiP p
    have : discCut p * (chiP p - 1) = 0 := by rw [mul_sub, e, mul_one, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdc)
  set P := p1nsPt GB δ h0 hmono 0 (X.1 : Fin 1 → ℝ) (p1nsV X) i p with hPdef
  have hlam : P (Sum.inr (Sum.inl 0)) = 1 := by
    change (X.1 : Fin 1 → ℝ) 0 * chiP p = 1
    rw [hchi, hX1, mul_one]; rfl
  have hZ : p1nnGhZ P = ξ y := by
    refine p1nnGhZ_eq P fun l => ?_
    change (H.val ((p1nsRecOp GB δ h0 hmono 0 X.2.1).1 (i, l)) : ℝ × ℝ → ℝ) p = _
    rw [h1p l, hchi, one_mul]
  rw [p1nnGhG, hlam, hZ]
  ring

end SB

/-! ## 5. The far rest on the ghost sphere -/

section Far

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hGl : GlueCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (As : SectionAtlas (E := E2) sphere3 ncMU)

include hA hGl As in
/-- **The far rest on the ghost sphere as an sc-smooth map**: for every smooth `G : ℝ² → ℝ²`
there is an sc-smooth `F` from the blocks of `p1NAtlas` to those of the constant atlas of
`twoSpheres` with `F(v)` representing `p1nnGF p1nnChiN η' = 0 ⊔ χ η'(inr ·)` whenever `v`
represents `η` and `η' = G(η)` on the ghost sphere. -/
theorem p1nn_ghostFar (hs : ∀ j, A.s0 j = 1) {Gf : E2 → E2} (hGf : ContDiff ℝ ∞ Gf) :
    ∃ F : (blocks (p1NAtlas A hA) δ h0 hmono) 0 → (blocks (p1nsCst E2 A) δ h0 hmono) 0,
      IsScSmooth (E := blocks (p1NAtlas A hA) δ h0 hmono) univ F ∧
      ∀ (η η' : Section E2 twoSpheres) (v : (blocks (p1NAtlas A hA) δ h0 hmono) 0),
        IsRep (A := p1NAtlas A hA) η v → (∀ y, η' (Sum.inr y) = Gf (η (Sum.inr y))) →
        IsRep (A := p1nsCst E2 A) (p1nnGF p1nnChiN η') (F v) := by
  obtain ⟨X, hX⟩ := p1nn_ghost_inputs hA hGl δ h0 hmono As hs p1nnPhiG p1nnPhiG_near
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  have hχ : ∀ᶠ y in 𝓝 (pt 2), p1nnChiN y = 0 := (p1nn_chiN_spec hA hs).1
  obtain ⟨T, hT⟩ := t4kk_transIn_side (p1nsCst E2 As) δ h0 hmono (p1nsCst E2 A) δ h0 hmono
    (p1nsCst_isStdNeck hA) false p1nnChiN hχ
  let U := blocks (p1NAtlas A hA) δ h0 hmono
  let In : U 0 → (p1nsX 1 As δ h0 hmono) 0 := fun v => ((1 : Fin 1 → ℝ), (X 0 v, (0, 0)))
  refine ⟨fun v => T 0 (p1nsSB GB δ h0 hmono (p1nnGhCoef hGf As) 0 (In v)), ?_,
    fun η η' v hv hη' => ?_⟩
  · have hD := isScDomain_univ U
    have h1 : IsScSmooth (E := U) (F := ScBanach.const (Fin 1 → ℝ)) univ
        fun _ => (1 : Fin 1 → ℝ) :=
      isScSmooth_const_of_mem_smooth hD
        ((ScScale.mem_smooth_iff _).2 fun m => ⟨1, ScBanach.const_toBase _ m 1⟩)
    have h2 : IsScSmooth (E := U) (F := blocks (p1nsCst E3 As) δ h0 hmono) univ (X 0) :=
      X.isScSmooth hD
    have h3 : IsScSmooth (E := U) (F := (blocks (p1nsCst E3 As) δ h0 hmono).prod
        (blocks (p1nsCst E3 As) δ h0 hmono)) univ fun _ => 0 :=
      isScSmooth_const_of_mem_smooth hD (Submodule.zero_mem _)
    have hin : IsScSmooth (E := U) (F := p1nsX 1 As δ h0 hmono) univ In :=
      h1.scPair hD (h2.scPair hD h3)
    have hsb := IsScSmooth.comp hD (isScDomain_univ _)
      (isScSmooth_p1nsSB GB δ h0 hmono (p1nnGhCoef hGf As) isOpen_univ) hin (mapsTo_univ _ _)
    exact IsScSmooth.comp hD (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) hsb
      (mapsTo_univ _ _)
  · set ξ : S2 → E2 := fun y => p1nnPhiG y • η (Sum.inr y) +
      (1 - p1nnPhiG y) • η (Sum.inr (pt 2)) with hξ
    have hr1 : IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (ξ y)) (In v).2.1 := hX η v hv
    have hr2 := p1nn_ghSB_isRep GB δ h0 hmono hGf (ξ := ξ) (X := In v) rfl hr1
    have hr3 := hT (fun y => Gf (ξ y)) _ hr2
    refine p1ns_isRep_congr ?_ hr3
    funext w
    rcases w with y | y
    · rfl
    · change p1nnChiN y • Gf (ξ y) = p1nnChiN y • η' (Sum.inr y)
      by_cases hy : p1nnChiN y = 0
      · rw [hy, zero_smul, zero_smul]
      · have e : ξ y = η (Sum.inr y) := by
          rw [hξ]; simp only [p1nnPhiG_one hy, one_smul, sub_self, zero_smul, add_zero]
        rw [e, hη']

end Far

end GWMemoir
