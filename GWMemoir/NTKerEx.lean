import GWMemoir.NTKerStd
import GWMemoir.NTTreeSB
import GWMemoir.P1NCRKer

/-!
# Holomorphic fields in `E_c` at the centre `NTCentre.std` of a tree chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118),
at the centre `NTCentre.std T main hm` of a nodal chart on a tree of round spheres; the
generalization of `GWMemoir.P1NCRKer` §2 (`p1ncExt`, `p1ncBlk`, `p1nc_exists_field`) from
`twoSpheres` to trees.

A vector field `ξ` of `S²` gives the section `ntKExt main ξ` along the centre: `ξ` on every main
component and the constant `ξ(e₂)` on the other components.  It has matching values at the nodal
pairs (every nodal point of a main component is its point `e₂`).  For a smooth field its blocks
are the disc representatives, which are smooth, and on the necks the blocks of the smooth
section `χ Γ⁻¹ η` along the constant map `e₂` (`ntSmoothBlocksL`).

## Main results

* `ntKExt`, `ntKExt_main`, `ntKExt_ghost`, `ntKExt_nodal`, `ntKExt_matching`;
* `ntKExt_cont`: `ntKExt main ξ` is a continuous section along the centre;
* `ntKExtBlk`, **`ntKExtBlk_isRep`**: its blocks;
* **`nt_exists_ext`**: a smooth field vanishing at the points of `S²` of the stabilization points
  gives a point `x` of `E_c` with `ntKEta C x = ntKExt main ξ`;
* **`nt_holStd_ext`**: for a field complex differentiable in the two holomorphic charts,
  `ntKExt main ξ` satisfies `NTHolStd`; **`nt_exists_ker_ext`**: the point `x` then lies in the
  kernel of `ntD C 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {m : ℕ} {T : SphTree m}

/-! ## 1. The section of a vector field -/

/-- **The section along the centre of a vector field `ξ` of `S²`**: `ξ` on the components of
`main`, the constant `ξ(e₂)` on the others. -/
def ntKExt (main : Finset (Fin (T.k + 1))) (ξ : S2 → E2) : Section E2 T.X := fun y =>
  if (NTSph.proj T.k y).1 ∈ main then ξ (NTSph.proj T.k y).2 else ξ (pt 2)

lemma ntKExt_main {main : Finset (Fin (T.k + 1))} (ξ : S2 → E2) {v : Fin (T.k + 1)}
    (hv : v ∈ main) (z : S2) : ntKExt main ξ (NTSph.comp T.k v z) = ξ z := by
  simp only [ntKExt, NTSph.proj_comp, if_pos hv]

lemma ntKExt_ghost {main : Finset (Fin (T.k + 1))} (ξ : S2 → E2) {v : Fin (T.k + 1)}
    (hv : v ∉ main) (z : S2) : ntKExt main ξ (NTSph.comp T.k v z) = ξ (pt 2) := by
  simp only [ntKExt, NTSph.proj_comp, if_neg hv]

/-- At every nodal point the section takes the value `ξ(e₂)`. -/
lemma ntKExt_nodal {main : Finset (Fin (T.k + 1))}
    (hm : ∀ v ∈ main, T.endPt (v, false) ∉ T.X.nodalPts) (ξ : S2 → E2) {x : T.X.S}
    (hx : x ∈ T.X.nodalPts) : ntKExt main ξ x = ξ (pt 2) := by
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := T.k) x
  by_cases hv : v ∈ main
  · rw [ntKExt_main ξ hv]
    rcases T.nodal_on_comp hx with h | h
    · rw [h]; rfl
    · exact absurd (by rw [SphTree.endPt, ← h]; exact hx) (hm v hv)
  · exact ntKExt_ghost ξ hv z

lemma ntKExt_matching {main : Finset (Fin (T.k + 1))}
    (hm : ∀ v ∈ main, T.endPt (v, false) ∉ T.X.nodalPts) (ξ : S2 → E2) :
    IsMatchingSection T.X (ntKExt main ξ) := fun x y hxy => by
  rw [ntKExt_nodal hm ξ ⟨_, hxy, Sym2.mem_mk_left x y⟩,
    ntKExt_nodal hm ξ ⟨_, hxy, Sym2.mem_mk_right x y⟩]

/-! ## 2. Continuity and smoothness -/

section Smooth

variable {mn : Finset (Fin (T.k + 1))} {hmn : ∀ v ∈ mn, T.endPt (v, false) ∉ T.X.nodalPts}
  {ξ : S2 → E2}

/-- **The section of a smooth field is continuous along the centre.** -/
theorem ntKExt_cont (hξ : P1NCSm ξ) : IsContSection (NTCentre.std T mn hmn).fold (ntKExt mn ξ) := by
  intro x
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := T.k) x
  refine ((NTSph.isOpenEmbedding_comp T.k v).continuousAt_iff).1 ?_
  by_cases hv : v ∈ mn
  · have e : ((fun y => tangentCoordChange 𝓘(ℝ, E2) ((NTCentre.std T mn hmn).fold y)
        ((NTCentre.std T mn hmn).fold (NTSph.comp T.k v z)) ((NTCentre.std T mn hmn).fold y)
        (ntKExt mn ξ y)) ∘ NTSph.comp T.k v) =
        fun y => tangentCoordChange 𝓘(ℝ, E2) y z y (ξ y) := by
      funext y
      simp only [Function.comp_apply, nt_std_fold_main hv, ntKExt_main ξ hv]
    rw [e]
    exact ((hξ z).contMDiffAt ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) z).mem_nhds
      (mem_extChartAt_source _))).continuousAt
  · have e : ((fun y => tangentCoordChange 𝓘(ℝ, E2) ((NTCentre.std T mn hmn).fold y)
        ((NTCentre.std T mn hmn).fold (NTSph.comp T.k v z)) ((NTCentre.std T mn hmn).fold y)
        (ntKExt mn ξ y)) ∘ NTSph.comp T.k v) =
        fun _ => tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2) (pt 2) (ξ (pt 2)) := by
      funext y
      simp only [Function.comp_apply, nt_std_fold_ghost hv, ntKExt_ghost ξ hv]
    rw [e]
    exact continuousAt_const

/-- The readings of the section along the discs are smooth. -/
lemma ntKExt_contDiff_disc (hξ : P1NCSm ξ) (z₀ : T.X.S) (ε : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => tangentCoordChange 𝓘(ℝ, E2)
      ((NTCentre.std T mn hmn).fold (T.X.discPt z₀ ε p)) ((NTCentre.std T mn hmn).fold z₀)
      ((NTCentre.std T mn hmn).fold (T.X.discPt z₀ ε p)) (ntKExt mn ξ (T.X.discPt z₀ ε p)) := by
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := T.k) z₀
  by_cases hv : v ∈ mn
  · have e : (fun p : ℝ × ℝ => tangentCoordChange 𝓘(ℝ, E2)
        ((NTCentre.std T mn hmn).fold (T.X.discPt (NTSph.comp T.k v z) ε p))
        ((NTCentre.std T mn hmn).fold (NTSph.comp T.k v z))
        ((NTCentre.std T mn hmn).fold (T.X.discPt (NTSph.comp T.k v z) ε p))
        (ntKExt mn ξ (T.X.discPt (NTSph.comp T.k v z) ε p))) = fun p : ℝ × ℝ =>
        (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) y z y (ξ y)) (sphere3.discPt z ε p) := by
      funext p
      rw [ntDiscPt_comp]
      erw [nt_std_fold_main hv, nt_std_fold_main hv, ntKExt_main ξ hv]
    rw [e]
    have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ fun p : ℝ × ℝ =>
        (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) y z y (ξ y)) (sphere3.discPt z ε p) :=
      (hξ z).comp_contMDiff (contMDiff_discPt sphere3_chartsOnto z ε) fun p =>
        discPt_mem_source sphere3_chartsOnto z ε p
    exact contMDiff_iff_contDiff.1 h
  · have e : (fun p : ℝ × ℝ => tangentCoordChange 𝓘(ℝ, E2)
        ((NTCentre.std T mn hmn).fold (T.X.discPt (NTSph.comp T.k v z) ε p))
        ((NTCentre.std T mn hmn).fold (NTSph.comp T.k v z))
        ((NTCentre.std T mn hmn).fold (T.X.discPt (NTSph.comp T.k v z) ε p))
        (ntKExt mn ξ (T.X.discPt (NTSph.comp T.k v z) ε p))) = fun _ : ℝ × ℝ =>
        tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2) (pt 2) (ξ (pt 2)) := by
      funext p
      rw [ntDiscPt_comp]
      erw [nt_std_fold_ghost hv, nt_std_fold_ghost hv, ntKExt_ghost ξ hv]
    rw [e]
    exact contDiff_const

/-- **`χ Γ⁻¹` of the section of a smooth field is smooth**, for a cut-off `χ` supported where the
centre lies in the chart at `e₂`. -/
lemma ntKExt_contMDiff_down (hξ : P1NCSm ξ) {χ : T.X.S → ℝ}
    (hχs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ χ)
    (hχ : ∀ x ∈ tsupport χ, (NTCentre.std T mn hmn).fold x ∈
      (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (ntDown (NTCentre.std T mn hmn) χ (ntKExt mn ξ)) := by
  intro y
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := T.k) y
  rw [NTSph.contMDiffAt_comp_iff]
  have hχv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (χ ∘ NTSph.comp T.k v) :=
    hχs.comp (NTSph.contMDiff_comp T.k v)
  by_cases hv : v ∈ mn
  · have e : ntDown (NTCentre.std T mn hmn) χ (ntKExt mn ξ) ∘ NTSph.comp T.k v =
        fun y : S2 => χ (NTSph.comp T.k v y) •
          tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (ξ y) := by
      funext y
      simp only [Function.comp_apply, ntDown, nt_std_fold_main hv, ntKExt_main ξ hv]
    rw [e]
    refine (contMDiff_of_tsupport fun y hy => ?_).contMDiffAt
    have hy1 : y ∈ tsupport fun y : S2 => χ (NTSph.comp T.k v y) :=
      tsupport_smul_subset_left _ _ hy
    have hy2 : NTSph.comp T.k v y ∈ tsupport χ :=
      closure_minimal (s := Function.support fun y : S2 => χ (NTSph.comp T.k v y))
        (t := NTSph.comp T.k v ⁻¹' tsupport χ) (fun z hz => subset_closure hz)
        ((isClosed_tsupport χ).preimage (NTSph.continuous_comp T.k v)) hy1
    have hy3 := hχ _ hy2
    rw [nt_std_fold_main hv] at hy3
    exact (hχv.contMDiffAt).smul
      ((hξ (pt 2)).contMDiffAt ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) _).mem_nhds hy3))
  · have e : ntDown (NTCentre.std T mn hmn) χ (ntKExt mn ξ) ∘ NTSph.comp T.k v =
        fun y : S2 => χ (NTSph.comp T.k v y) •
          tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2) (pt 2) (ξ (pt 2)) := by
      funext y
      simp only [Function.comp_apply, ntDown, nt_std_fold_ghost hv, ntKExt_ghost ξ hv]
    rw [e]
    exact (hχv.smul contMDiff_const).contMDiffAt

end Smooth

/-! ## 3. The blocks -/

section Blocks

variable {mn : Finset (Fin (T.k + 1))} {hmn : ∀ v ∈ mn, T.endPt (v, false) ∉ T.X.nodalPts}
  (C : NTChart T (NTCentre.std T mn hmn)) {ξ : S2 → E2} (hξ : P1NCSm ξ)

local notation "χ₄" => ntSumCut T (21 / 25) (43 / 50)

include hξ in
lemma ntKExt_contDiff_discRep (i : Fin C.A.nd) (k : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (discRep C.ntAtlas i k (ntKExt mn ξ)) :=
  contDiff_discCut.mul ((contDiff_crd k).comp
    (ntKExt_contDiff_disc (hmn := hmn) hξ (C.A.center i) (C.A.ε i)))

lemma ntKExt_tsupport_discRep (i : Fin C.A.nd) (k : Fin (Module.finrank ℝ E2)) :
    tsupport (discRep C.ntAtlas i k (ntKExt mn ξ)) ⊆ closedDisc :=
  (tsupport_mul_subset_left).trans tsupport_discCut

include C hξ in
lemma ntKExt_smooth_down :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (ntDown (NTCentre.std T mn hmn) χ₄ (ntKExt mn ξ)) :=
  ntKExt_contMDiff_down hξ (ntSum4_for C).smooth (ntSum4_for C).supp

/-- **The blocks of the section of a smooth field**: the disc representatives, and on the necks
the blocks of the smooth section `χ Γ⁻¹ η` along the constant map `e₂`. -/
def ntKExtBlk : (blocks C.A C.δ C.h0 C.hmono) 0 :=
  (fun ik => toHdisc (ntKExt_contDiff_discRep C hξ ik.1 ik.2)
      (ntKExt_tsupport_discRep C (ξ := ξ) ik.1 ik.2) (3 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0),
    (ntSmoothBlocksL T.chartsOnto (ntKExt_smooth_down C hξ) (T.ntNeckSymmSmooth C.hA)
      C.δ C.h0 C.hmono 0 (C.hδ 0)).2)

/-- **The blocks represent the section.** -/
theorem ntKExtBlk_isRep :
    IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (ntKExt mn ξ)
      (ntKExtBlk C hξ) := by
  have hz := ntIsRep_smoothBlocksL T.chartsOnto (ntKExt_smooth_down C hξ)
    (T.ntNeckSymmSmooth C.hA) C.δ C.h0 C.hmono (C.hδ 0)
  refine ⟨fun i k => val_toHdisc (ntKExt_contDiff_discRep C hξ i k)
    (ntKExt_tsupport_discRep C i k) _ _, fun j k => ⟨(hz.2 j k).1.trans ?_,
      (hz.2 j k).2.trans (EventuallyEq.of_eq (ntDown_neckRep C (ntSum4_for C) _ trivial k))⟩⟩
  change crd k (ntDown (NTCentre.std T mn hmn) χ₄ (ntKExt mn ξ) (C.A.node j)) =
    crd k (ntKExt mn ξ (C.A.node j))
  rw [ntDown_nodal _ (C.node_nodal j), (ntSum4_for C).node j, if_pos trivial, one_smul]

include hξ in
/-- **A smooth field vanishing at the points of `S²` of the stabilization points gives a point of
`E_c`** whose section is `ntKExt main ξ`. -/
theorem nt_exists_ext (hσ : ∀ l, ξ (NTSph.proj T.k (C.σ l)).2 = 0) :
    ∃ x : (ntEuSc C) 0, ntKEta C x = ntKExt mn ξ := by
  have hc := ntKExt_cont (hmn := hmn) hξ
  have hr := ntKExtBlk_isRep C hξ
  have hmem : ntKExtBlk C hξ ∈ ntEu C := (mem_ntEu_iff C).2 ⟨ntKExt mn ξ, hc,
    ntKExt_matching hmn ξ, hr, fun l => by
      change (if (NTSph.proj T.k (C.σ l)).1 ∈ mn then ξ (NTSph.proj T.k (C.σ l)).2
        else ξ (pt 2)) = 0
      rw [if_pos (show (NTSph.proj T.k (C.σ l)).1 ∈ mn from C.hσmain l)]
      exact hσ l⟩
  exact ⟨⟨ntKExtBlk C hξ, hmem⟩, ntKEta_eq C hc hr⟩

end Blocks

/-! ## 4. Holomorphic fields -/

lemma nt_sq_eq_one {s : ℝ} (hs : s ^ 2 = 1) : s = 1 ∨ s = -1 := by
  have h0 : (s - 1) * (s + 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.1 h0 with h0 | h0
  · left; linarith
  · right; linarith

/-- **The section of a holomorphic field satisfies `NTHolStd`.** -/
theorem nt_holStd_ext {mn : Finset (Fin (T.k + 1))} {ξ : S2 → E2}
    (h1 : Differentiable ℂ (p1kF 1 (by norm_num) ξ))
    (h2 : Differentiable ℂ (p1kF (-1) (by norm_num) ξ)) : NTHolStd mn (ntKExt mn ξ) := by
  refine ⟨fun v hv s hs => ?_, fun v hv z => by rw [ntKExt_ghost ξ hv, ntKExt_ghost ξ hv]⟩
  have e : p1kF s hs (ntKExt mn ξ ∘ NTSph.comp T.k v) = p1kF s hs ξ := by
    funext w
    unfold p1kF
    congr 1
    exact ntKExt_main ξ hv _
  rw [e]
  rcases nt_sq_eq_one hs with rfl | rfl
  exacts [h1, h2]

/-- **A holomorphic field vanishing at the points of `S²` of the stabilization points gives a
point of the kernel of `ntD C 0`** whose section is `ntKExt main ξ`. -/
theorem nt_exists_ker_ext {mn : Finset (Fin (T.k + 1))}
    {hmn : ∀ v ∈ mn, T.endPt (v, false) ∉ T.X.nodalPts} (C : NTChart T (NTCentre.std T mn hmn))
    {ξ : S2 → E2} (hξ : P1NCSm ξ) (h1 : Differentiable ℂ (p1kF 1 (by norm_num) ξ))
    (h2 : Differentiable ℂ (p1kF (-1) (by norm_num) ξ))
    (hσ : ∀ l, ξ (NTSph.proj T.k (C.σ l)).2 = 0) :
    ∃ x : (ntEuSc C) 0, ntKEta C x = ntKExt mn ξ ∧ ntD C 0 x = 0 := by
  obtain ⟨x, hx⟩ := nt_exists_ext C hξ hσ
  refine ⟨x, hx, (nt_ker_iff C x).2 ?_⟩
  rw [hx]
  exact nt_holStd_ext h1 h2

end GWMemoir
