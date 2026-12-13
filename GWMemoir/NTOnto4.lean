import GWMemoir.NTOnto3
import GWMemoir.NTChartEx

/-!
# The operator along the centre of a tree chart is onto

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) and Theorem 1.12 (p. 9), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, for the operator
`D' = ntD C : E_c → F_c` along the centre `c = NTCentre.std T {v₀} hmn` of a tree chart with one
main component `v₀` carrying a nodal point (its point `e₂`); the generalization of
`GWMemoir.P1NCWMain` §3 from `twoSpheres` to trees.

`GWMemoir.nt_onto_iff_main` reduces ontoness of `D'` to `NTOntoMain C`: the elements `f` of the
fibre representing a form `ξ` vanishing on the ghost components and above the height `43/50` of
`v₀`.  For such an `f`:

* its transfer `ntPFB f` lies in the fibre of the atlas `ntCompAtlas` of `v₀`
  (`GWMemoir.nt_pfb_mem`), and the operator `D` of an input `NTMainInput` at `u = id`
  (`GWMemoir.nt_reg_input_id`) is onto on level `0`: `D s = ntPFB f` for a section `ζ` of `S²`
  with blocks `s`;
* the disc of scale `1` at `e₂` of that atlas carries the block `0`, so the reading of `ζ` in the
  chart at `e₂` is smooth on `r² < 1/8` with `ntTw = 0` there (`NTMainInput.reg`); that disc
  covers the heights `> 31/33` (`GWMemoir.nt_cover_high`);
* the section `η = ntKExt {v₀} ζ` along `c` (`ζ` on `v₀`, the constant `ζ(e₂)` on the other
  components) is continuous, holomorphic on the ghost components and above the height `31/33` of
  `v₀`, `κ Γ⁻¹ η` is smooth for the cut-off `κ = ntGhCut v₀ (19/20) (24/25)`, and `η` has the
  blocks `ntMnBlk` in `H^{3,δ₀}_c(c*TS²)`: the blocks `s` on the discs of `v₀`, the disc
  representatives of a constant on the other discs, the blocks of `κ Γ⁻¹ η` on the necks;
* `ntForm c η` is represented by `f`: on the discs of `v₀` both are `½ ntTw` of `ζ`, on the other
  discs and on the necks both forms vanish.  Hence `ntOp (ntMnBlk) = f`.

## Main results

* **`nt_onto_main`**: `NTOntoMain C` when `endPt (v₀, e₂)` is a nodal point;
* **`nt_onto_std`**: for `s ≤ 3` stabilization points on `v₀`, `D'` is onto on every level;
* **`nt_onto_sphTree2`**, **`nt_onto_chain3`**: at the centres `ntCentre2`, `ntCentre3`, with
  the witnesses `nt_exists_onto_sphTree2`, `nt_exists_onto_chain3` for the charts of
  `GWMemoir.nt_exists_chart_sphTree2` and `GWMemoir.nt_exists_chart_chain3`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {m : ℕ} {T : SphTree m} {v₀ : Fin (T.k + 1)}
  {hmn : ∀ v ∈ ({v₀} : Finset (Fin (T.k + 1))), T.endPt (v, false) ∉ T.X.nodalPts}

set_option quotPrecheck false in
local notation "cs" => NTCentre.std T {v₀} hmn

/-! ## 1. The section along the centre -/

section Sec

variable {ζ : Section E2 sphere3} (hc : IsContSection ((NTCentre.std T {v₀} hmn).u v₀) ζ)
  (hsm : ContDiffOn ℝ ∞ (S2Q.qC ((NTCentre.std T {v₀} hmn).u v₀) (pt 2) ζ)
    (placeInv (X := sphere3) (pt 2 : S2) 1 ⁻¹' discD))
  (htw : ∀ p ∈ discD, ntTw ((NTCentre.std T {v₀} hmn).u v₀) ζ (pt 2)
    (sphere3.place (pt 2 : S2) 1 p) = 0)

lemma nt_std_u (z : S2) : (cs).u v₀ z = z := by
  rw [NTCentre.std_u_main (Finset.mem_singleton_self v₀)]
  rfl

include hc in
/-- **The section `ntKExt {v₀} ζ` is continuous along the centre.** -/
theorem ntMn_cont : IsContSection (cs).fold (ntKExt {v₀} ζ) := by
  intro x
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := T.k) x
  refine ((NTSph.isOpenEmbedding_comp T.k v).continuousAt_iff).1 ?_
  by_cases hv : v = v₀
  · subst v
    have e : ((fun y => tangentCoordChange 𝓘(ℝ, E2) ((cs).fold y)
        ((cs).fold (NTSph.comp T.k v₀ z)) ((cs).fold y)
        (ntKExt {v₀} ζ y)) ∘ NTSph.comp T.k v₀) =
        fun y => tangentCoordChange 𝓘(ℝ, E2) ((cs).u v₀ y) ((cs).u v₀ z) ((cs).u v₀ y) (ζ y) := by
      funext y
      simp only [Function.comp_apply, NTCentre.fold_comp_apply,
        ntKExt_main ζ (Finset.mem_singleton_self v₀)]
    rw [e]
    exact hc z
  · have hv' : v ∉ ({v₀} : Finset (Fin (T.k + 1))) := by rwa [Finset.mem_singleton]
    have e : ((fun y => tangentCoordChange 𝓘(ℝ, E2) ((cs).fold y)
        ((cs).fold (NTSph.comp T.k v z)) ((cs).fold y)
        (ntKExt {v₀} ζ y)) ∘ NTSph.comp T.k v) =
        fun _ => tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2) (pt 2) (ζ (pt 2)) := by
      funext y
      simp only [Function.comp_apply, nt_std_fold_ghost hv', ntKExt_ghost ζ hv']
    rw [e]
    exact continuousAt_const

include hsm in
/-- The reading of `ζ` in the chart at `e₂` is smooth on the core of the disc. -/
lemma ntMn_qC_diff {p : ℝ × ℝ} (hp : p ∈ discD) :
    ContDiffAt ℝ ∞ (S2Q.qC ((cs).u v₀) (pt 2) ζ) (sphere3.place (pt 2 : S2) 1 p) := by
  refine hsm.contDiffAt (IsOpen.mem_nhds ?_ ?_)
  · exact isOpen_discD.preimage (contDiff_placeInv (X := sphere3) (pt 2 : S2) 1).continuous
  · change placeInv (X := sphere3) (pt 2 : S2) 1 (sphere3.place (pt 2 : S2) 1 p) ∈ discD
    erw [placeInv_place _ one_ne_zero]
    exact hp

include hsm htw in
/-- **The section is holomorphic on the ghost components and above the height `31/33` of
`v₀`.** -/
theorem ntMn_holAt {w : Fin (T.k + 1)} {z : S2} (h : w ≠ v₀ ∨ 31 / 33 < ntHt true z) :
    NTHolAt (cs) (ntKExt {v₀} ζ) (NTSph.comp T.k w z) := by
  by_cases hv : w = v₀
  · subst w
    obtain ⟨p, hp, rfl⟩ := nt_cover_high true (h.resolve_left (not_not.2 rfl))
    set zz : S2 := sphere3.discPt (ntSignPt true) 1 p
    have hy : NTSph.comp T.k v₀ zz ∈ (extChartAt 𝓘(ℝ, E2) (NTSph.comp T.k v₀ (pt 2))).source := by
      have := discPt_mem_source T.chartsOnto (NTSph.comp T.k v₀ (pt 2)) 1 p
      rwa [ntDiscPt_comp] at this
    have hw : zz ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
      discPt_mem_source sphere3_chartsOnto (pt 2 : S2) 1 p
    have hq : (cs).fold (NTSph.comp T.k v₀ zz) ∈
        (extChartAt 𝓘(ℝ, E2) ((cs).u v₀ (pt 2))).source := by
      rw [NTCentre.fold_comp_apply, nt_std_u, nt_std_u]
      exact hw
    have hX : extChartAt 𝓘(ℝ, E2) (pt 2 : S2) zz = sphere3.place (pt 2 : S2) 1 p :=
      extChartAt_discPt sphere3_chartsOnto (pt 2 : S2) 1 p
    have hξ : (fun q => ntKExt {v₀} ζ (NTSph.comp T.k v₀ q)) = ζ :=
      funext fun q => ntKExt_main ζ (Finset.mem_singleton_self v₀) q
    refine (ntHolAt_iff (cs) _ hy hq).2 ⟨?_, ?_⟩
    · erw [nt_reg_rd, ntExtChart_apply, hξ, hX]
      exact (ntMn_qC_diff hsm hp).differentiableAt (by simp)
    · erw [nt_reg_tw_eq (cs) v₀ _ hw, hξ, hX]
      exact htw p hp
  · have hv' : w ∉ ({v₀} : Finset (Fin (T.k + 1))) := by rwa [Finset.mem_singleton]
    have e : ntKExt {v₀} ζ ∘ NTSph.comp T.k w = fun _ => ζ (pt 2) :=
      funext fun y => ntKExt_ghost ζ hv' y
    refine (ntHolAt_ghost_iff (hm := hmn) _ hv' z).2 ⟨?_, fun u => ?_⟩
    · rw [e]
      exact mdifferentiableAt_const
    · rw [e, mfderiv_const]
      exact (map_zero p1ncJ0).symm

include hsm htw in
/-- **The form of the section vanishes on the ghost components and above the height `31/33` of
`v₀`.** -/
theorem ntMn_form_zero {w : Fin (T.k + 1)} {z : S2} (h : w ≠ v₀ ∨ 31 / 33 < ntHt true z) :
    ntForm (cs) (ntKExt {v₀} ζ) (NTSph.comp T.k w z) = 0 := by
  change (1 / 2 : ℝ) • ntTwAt (cs).fold ((cs).fold (NTSph.comp T.k w z)) (NTSph.comp T.k w z)
    (ntKExt {v₀} ζ) (NTSph.comp T.k w z) = 0
  rw [(ntMn_holAt hsm htw h).2, smul_zero]

local notation "κW" => ntGhCut T v₀ (19 / 20) (24 / 25)

include hsm in
/-- **`κ Γ⁻¹` of the section is smooth** for `κ = ntGhCut v₀ (19/20) (24/25)`. -/
theorem ntMn_contMDiff_down : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (ntDown (cs) κW (ntKExt {v₀} ζ)) := by
  intro y
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := T.k) y
  rw [NTSph.contMDiffAt_comp_iff]
  by_cases hv : v = v₀
  · subst v
    have e : ntDown (cs) κW (ntKExt {v₀} ζ) ∘ NTSph.comp T.k v₀ =
        fun y : S2 => ntCutS (19 / 20) (24 / 25) true y •
          tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (ζ y) := by
      funext y
      simp only [Function.comp_apply, ntDown, NTCentre.fold_comp_apply, nt_std_u,
        ntKExt_main ζ (Finset.mem_singleton_self v₀), ntGhCut_comp_self]
    rw [e]
    refine (contMDiff_of_tsupport fun y hy => ?_).contMDiffAt
    have hy1 : y ∈ tsupport (ntCutS (19 / 20) (24 / 25) true) := tsupport_smul_subset_left _ _ hy
    have hht : 19 / 20 ≤ ntHt true y :=
      closure_minimal (s := Function.support (ntCutS (19 / 20) (24 / 25) true))
        (t := {y | 19 / 20 ≤ ntHt true y}) (fun _ hx => (ntCutS_pos (by norm_num) hx).le)
        (isClosed_le continuous_const (contMDiff_ntHt true).continuous) hy1
    obtain ⟨p, hp, rfl⟩ := nt_cover_high true (by linarith : (31 / 33 : ℝ) < ntHt true y)
    set zz : S2 := sphere3.discPt (ntSignPt true) 1 p
    have hw : zz ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
      discPt_mem_source sphere3_chartsOnto (pt 2 : S2) 1 p
    have hX : extChartAt 𝓘(ℝ, E2) (pt 2 : S2) zz = sphere3.place (pt 2 : S2) 1 p :=
      extChartAt_discPt sphere3_chartsOnto (pt 2 : S2) 1 p
    have hev : (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (ζ y)) =ᶠ[𝓝 zz]
        S2Q.qC ((cs).u v₀) (pt 2) ζ ∘ extChartAt 𝓘(ℝ, E2) (pt 2 : S2) := by
      filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2)).mem_nhds hw]
        with y' hy'
      simp only [Function.comp_apply, S2Q.qC, (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).left_inv hy',
        nt_std_u]
    refine (contMDiff_ntCutS _ _ true zz).smul (ContMDiffAt.congr_of_eventuallyEq ?_ hev)
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (S2Q.qC ((cs).u v₀) (pt 2) ζ)
        (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) zz) := by
      rw [hX]
      exact (ntMn_qC_diff hsm hp).contMDiffAt
    exact h1.comp zz (contMDiffAt_extChartAt' (by
      rw [extChartAt_source] at hw
      exact hw))
  · have hv' : v ∉ ({v₀} : Finset (Fin (T.k + 1))) := by rwa [Finset.mem_singleton]
    have e : ntDown (cs) κW (ntKExt {v₀} ζ) ∘ NTSph.comp T.k v =
        fun _ => tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) (ζ (pt 2)) := by
      funext y
      simp only [Function.comp_apply, ntDown, nt_std_fold_ghost hv', ntKExt_ghost ζ hv',
        ntGhCut_comp_ne hv, one_smul]
    rw [e]
    exact contMDiffAt_const

end Sec

/-! ## 2. The blocks of the section -/

section Blocks

variable (C : NTChart T (NTCentre.std T {v₀} hmn))

set_option quotPrecheck false in
local notation "CA" => ntCompAtlas (ntPart_hA C) (ntPart_hs0 C) (ntNodeDiscs_std {v₀} hmn) v₀

local notation "κW" => ntGhCut T v₀ (19 / 20) (24 / 25)

/-- `κ = ntGhCut v₀ (19/20) (24/25)` is adapted to all necks. -/
theorem ntGhCutW_for : NTCutFor C κW (fun _ => True) where
  smooth := ntGhCut_contMDiff v₀ _ _
  supp x hx := by
    obtain ⟨v, z, rfl⟩ := NTSph.exists_comp x
    by_cases hv : v = v₀
    · subst v
      rw [nt_std_fold_main (Finset.mem_singleton_self _)]
      rcases ntGhCut_tsupport (by norm_num) hx with h | h
      · exact absurd ⟨z, rfl⟩ h
      · obtain ⟨-, hz⟩ := mem_ntCap_comp.1 h
        exact ntE2_mem_source (by change -1 < ntHt true z; linarith)
    · rw [nt_std_fold_ghost (by rwa [Finset.mem_singleton])]
      exact mem_extChartAt_source _
  node j' := by
    rw [if_pos trivial]
    exact ntGhCut_nodal (hmn := hmn) (by norm_num) (by norm_num) (C.node_nodal j')
  neck j' p hp := by
    obtain ⟨vb, hvb⟩ := nt_node_endPt (A := C.A) j'
    obtain ⟨z, hz, hh⟩ := ntNeck_ht C.hA C.hs0 j' hvb p hp
    rw [if_pos trivial, hz]
    exact ntGhCut_end (hmn := hmn) (by norm_num) (hvb ▸ C.node_nodal j') (by linarith)
  matching x y h := by
    rw [ntGhCut_nodal (hmn := hmn) (by norm_num) (by norm_num) ⟨_, h, Sym2.mem_mk_left x y⟩,
      ntGhCut_nodal (hmn := hmn) (by norm_num) (by norm_num) ⟨_, h, Sym2.mem_mk_right x y⟩]

variable {ζ : Section E2 sphere3} {a b c' : ℂ}
  (hd : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
    (ntDown (NTCentre.std T {v₀} hmn) (ntGhCut T v₀ (19 / 20) (24 / 25)) (ntKExt {v₀} ζ)))
  (s : (blocks (ntCompAtlas (ntPart_hA C) (ntPart_hs0 C) (ntNodeDiscs_std {v₀} hmn) v₀)
    C.δ C.h0 C.hmono) 0)

/-- **The blocks of the section**: the blocks `s` of the atlas of `v₀` on the discs of `C.A`
centred on `v₀`, the disc representatives of the constant `ζ(e₂)` on the other discs, and on
the necks the blocks of the smooth section `κ Γ⁻¹ η` along the constant map `e₂`. -/
def ntMnBlk (a b c' : ℂ) : (blocks C.A C.δ C.h0 C.hmono) 0 :=
  (fun ik => if h : (NTSph.proj T.k (C.A.center ik.1)).1 = v₀ then
      s.1 (ntCompEquiv C.ntAtlas v₀ (Sum.inl ⟨ik.1, h⟩), ik.2)
    else (ntKExtBlk C (p1ncPoly_sm a b c')).1 ik,
    (ntSmoothBlocksL T.chartsOnto hd (T.ntNeckSymmSmooth C.hA) C.δ C.h0 C.hmono 0 (C.hδ 0)).2)

/-- **The blocks represent the section** `ntKExt {v₀} ζ`, for blocks `s` representing `ζ` in the
atlas of `v₀`. -/
theorem ntMnBlk_isRep (hP : p1ncPoly a b c' (pt 2) = ζ (pt 2))
    (hr : IsRep (A := ntCompAtlas (ntPart_hA C) (ntPart_hs0 C) (ntNodeDiscs_std {v₀} hmn) v₀)
      (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ζ s) :
    IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (ntKExt {v₀} ζ)
      (ntMnBlk C hd s a b c') := by
  have hz := ntIsRep_smoothBlocksL T.chartsOnto hd (T.ntNeckSymmSmooth C.hA) C.δ C.h0 C.hmono
    (C.hδ 0)
  refine ⟨fun i k => ?_, fun j k => ⟨(hz.2 j k).1.trans ?_,
    (hz.2 j k).2.trans (EventuallyEq.of_eq (ntDown_neckRep C (ntGhCutW_for C) _ trivial k))⟩⟩
  · by_cases hi : (NTSph.proj T.k (C.A.center i)).1 = v₀
    · set i' : {i : Fin C.ntAtlas.nd // (NTSph.proj T.k (C.ntAtlas.center i)).1 = v₀} := ⟨i, hi⟩
      set n := ntCompEquiv C.ntAtlas v₀ (Sum.inl i')
      have e : discBlock (A := C.ntAtlas) (ntMnBlk C hd s a b c') i k =
          s.1 (n, k) := dif_pos hi
      rw [e]
      refine (hr.1 n k).trans (EventuallyEq.of_eq (funext fun p => ?_))
      have hcen : (CA).center n = ntCompCen (Sum.inl i') := by
        change ntCompCen ((ntCompEquiv C.ntAtlas v₀).symm n) = _
        rw [Equiv.symm_apply_apply]
      have hsc : (CA).ε n = C.A.ε i := by
        change ntCompSc ((ntCompEquiv C.ntAtlas v₀).symm n) = _
        rw [Equiv.symm_apply_apply]
        rfl
      change discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2)
          ((cs).u v₀ (sphere3.discPt ((CA).center n) ((CA).ε n) p)) ((cs).u v₀ ((CA).center n))
          ((cs).u v₀ (sphere3.discPt ((CA).center n) ((CA).ε n) p))
          (ζ (sphere3.discPt ((CA).center n) ((CA).ε n) p))) =
        discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2)
          ((cs).fold (T.X.discPt (C.A.center i) (C.A.ε i) p)) ((cs).fold (C.A.center i))
          ((cs).fold (T.X.discPt (C.A.center i) (C.A.ε i) p))
          (ntKExt {v₀} ζ (T.X.discPt (C.A.center i) (C.A.ε i) p)))
      rw [hcen, hsc, show T.X.discPt (C.A.center i) (C.A.ε i) p =
        T.X.discPt (C.ntAtlas.center i'.1) (C.ntAtlas.ε i'.1) p from rfl,
        ntDiscPt_inl (A := C.ntAtlas) i', show C.A.center i = C.ntAtlas.center i'.1 from rfl,
        ntCompCen_inl (A := C.ntAtlas) i']
      erw [NTCentre.fold_comp_apply, NTCentre.fold_comp_apply,
        ntKExt_main ζ (Finset.mem_singleton_self v₀)]
      rfl
    · have e : discBlock (A := C.ntAtlas) (ntMnBlk C hd s a b c') i k =
          (ntKExtBlk C (p1ncPoly_sm a b c')).1 (i, k) := dif_neg hi
      rw [e]
      refine ((ntKExtBlk_isRep C (p1ncPoly_sm a b c')).1 i k).trans
        (EventuallyEq.of_eq (funext fun p => ?_))
      have h1 := ntDiscPt_comp T (NTSph.proj T.k (C.A.center i)).1
        (NTSph.proj T.k (C.A.center i)).2 (C.A.ε i) p
      rw [NTSph.comp_proj] at h1
      have hi' : (NTSph.proj T.k (C.A.center i)).1 ∉ ({v₀} : Finset (Fin (T.k + 1))) := by
        rwa [Finset.mem_singleton]
      change discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2)
          ((cs).fold (T.X.discPt (C.A.center i) (C.A.ε i) p)) ((cs).fold (C.A.center i))
          ((cs).fold (T.X.discPt (C.A.center i) (C.A.ε i) p))
          (ntKExt {v₀} (p1ncPoly a b c') (T.X.discPt (C.A.center i) (C.A.ε i) p))) =
        discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2)
          ((cs).fold (T.X.discPt (C.A.center i) (C.A.ε i) p)) ((cs).fold (C.A.center i))
          ((cs).fold (T.X.discPt (C.A.center i) (C.A.ε i) p))
          (ntKExt {v₀} ζ (T.X.discPt (C.A.center i) (C.A.ε i) p)))
      rw [h1]
      erw [ntKExt_ghost _ hi', ntKExt_ghost _ hi', hP]
  · change crd k (ntDown (cs) κW (ntKExt {v₀} ζ) (C.A.node j)) = crd k (ntKExt {v₀} ζ (C.A.node j))
    rw [ntDown_nodal _ (C.node_nodal j), (ntGhCutW_for C).node j, if_pos trivial, one_smul]

end Blocks

/-! ## 3. The main step -/

section Main

variable (C : NTChart T (NTCentre.std T {v₀} hmn))

set_option quotPrecheck false in
local notation "CA" => ntCompAtlas (ntPart_hA C) (ntPart_hs0 C) (ntNodeDiscs_std {v₀} hmn) v₀

set_option quotPrecheck false in
local notation "PF" => ntPFB (ntPart_hA C) (ntPart_hs0 C) (ntNodeDiscs_std {v₀} hmn) v₀ C.δ
  C.h0 C.hmono

/-- **The form of the section is represented by `f`**: for `f` representing a form `ξ`
vanishing on the ghost components and above the height `43/50` of `v₀`, whose disc blocks on
the discs of `v₀` are `½ ntTw` of `ζ`, with `ζ` holomorphic above the height `31/33`. -/
theorem ntMn_isFormRep {f : (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) 0} {ξ : Form E2 T.X}
    (hξ : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ f)
    (hξ0 : ∀ w z, (w ≠ v₀ ∨ 43 / 50 ≤ ntHt true z) → ξ (NTSph.comp T.k w z) = 0)
    {ζ : Section E2 sphere3}
    (hsm : ContDiffOn ℝ ∞ (S2Q.qC ((NTCentre.std T {v₀} hmn).u v₀) (pt 2) ζ)
      (placeInv (X := sphere3) (pt 2 : S2) 1 ⁻¹' discD))
    (htw : ∀ p ∈ discD, ntTw ((NTCentre.std T {v₀} hmn).u v₀) ζ (pt 2)
      (sphere3.place (pt 2 : S2) 1 p) = 0)
    (hD : ∀ (i' : {i : Fin C.ntAtlas.nd // (NTSph.proj T.k (C.ntAtlas.center i)).1 = v₀})
      (d : Fin 2) (k : Fin (Module.finrank ℝ E2)),
      (H.val (f.1 (i'.1, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => discCut p * crd k (((1 / 2 : ℝ) •
        ntTw ((NTCentre.std T {v₀} hmn).u v₀) ζ (ntCompCen (A := C.ntAtlas) (Sum.inl i'))
          (sphere3.place (ntCompCen (A := C.ntAtlas) (Sum.inl i')) (C.A.ε i'.1) p))
            (EuclideanSpace.single d 1))) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (ntForm (NTCentre.std T {v₀} hmn) (ntKExt {v₀} ζ)) f := by
  refine ⟨fun i d k => ?_, fun j k => ?_⟩
  · by_cases hi : (NTSph.proj T.k (C.A.center i)).1 = v₀
    · set i' : {i : Fin C.ntAtlas.nd // (NTSph.proj T.k (C.ntAtlas.center i)).1 = v₀} := ⟨i, hi⟩
      set z := ntCompCen (A := C.ntAtlas) (Sum.inl i')
      have hz : C.A.center i = NTSph.comp T.k v₀ z := ntCompCen_inl (A := C.ntAtlas) i'
      refine (hD i' d k).trans ?_
      filter_upwards [ae_disc_or_ext] with p hp
      rcases hp.2 with hpD | hpE
      · set w : S2 := sphere3.discPt z (C.A.ε i) p
        have hw : w ∈ (extChartAt 𝓘(ℝ, E2) z).source :=
          discPt_mem_source sphere3_chartsOnto z _ p
        have hX : extChartAt 𝓘(ℝ, E2) z w = sphere3.place z (C.A.ε i) p :=
          extChartAt_discPt sphere3_chartsOnto z _ p
        have hdT : T.X.discPt (C.A.center i) (C.A.ε i) p = NTSph.comp T.k v₀ w := by
          rw [hz, ntDiscPt_comp]
        have hK : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 3 / 16 :=
          closedDisc_sub_KP (discD_sub_closedDisc hpD)
        have h1 := ntForm_disc C (ntKExt {v₀} ζ) i hK
        rw [hdT, hz] at h1
        have hξ' : (fun q => ntKExt {v₀} ζ (NTSph.comp T.k v₀ q)) = ζ :=
          funext fun q => ntKExt_main ζ (Finset.mem_singleton_self v₀) q
        simp only [formDiscRep]
        rw [show T.X.discPt (C.ntAtlas.center i) (C.ntAtlas.ε i) p = NTSph.comp T.k v₀ w from hdT,
          show C.ntAtlas.center i = NTSph.comp T.k v₀ z from hz, h1, NTCentre.fold_comp_apply,
          nt_reg_tw_eq (cs) v₀ _ hw]
        erw [hξ', hX]
      · have h0' := discCut_eq_zero (not_mem_closedDisc_of_extD hpE)
        simp [formDiscRep, h0']
    · have hdp : ∀ p, T.X.discPt (C.A.center i) (C.A.ε i) p = NTSph.comp T.k
          (NTSph.proj T.k (C.A.center i)).1
          (sphere3.discPt (NTSph.proj T.k (C.A.center i)).2 (C.A.ε i) p) := fun p => by
        have h1 := ntDiscPt_comp T (NTSph.proj T.k (C.A.center i)).1
          (NTSph.proj T.k (C.A.center i)).2 (C.A.ε i) p
        rwa [NTSph.comp_proj] at h1
      have hz1 : formDiscRep C.ntAtlas i d k ξ = 0 :=
        p1ncq_formDiscRep_zero (A := C.ntAtlas) i d k fun p => by
          change ξ (T.X.discPt (C.A.center i) (C.A.ε i) p) = 0
          rw [hdp]
          exact hξ0 _ _ (Or.inl hi)
      have hz2 : formDiscRep C.ntAtlas i d k (ntForm (cs) (ntKExt {v₀} ζ)) = 0 :=
        p1ncq_formDiscRep_zero (A := C.ntAtlas) i d k fun p => by
          change ntForm (cs) (ntKExt {v₀} ζ) (T.X.discPt (C.A.center i) (C.A.ε i) p) = 0
          rw [hdp]
          exact ntMn_form_zero hsm htw (Or.inl hi)
      exact (hξ.1 i d k).trans (by rw [hz1, hz2])
  · refine (hξ.2 j k).trans (EventuallyEq.of_eq (nt_formNeckRep_congr C j (fun p hp => ?_) k))
    obtain ⟨vb, hvb⟩ := nt_node_endPt (A := C.A) j
    obtain ⟨z, hz, hh⟩ := ntNeck_ht C.hA C.hs0 j hvb p hp.le
    rw [hz]
    by_cases hv : vb.1 = v₀
    · have hb : vb.2 = true := by
        rcases vb with ⟨v, b⟩
        cases b
        · exact absurd (hvb ▸ C.node_nodal j) (hmn v (Finset.mem_singleton.2 hv))
        · rfl
      rw [hb] at hh
      rw [hv, hξ0 _ _ (Or.inr (by linarith)), ntMn_form_zero hsm htw (Or.inr (by linarith))]
    · rw [hξ0 _ _ (Or.inl hv), ntMn_form_zero hsm htw (Or.inl hv)]

/-- **The main step** (`GWMemoir.P1NCWMain` §3 on a tree): when the point `e₂` of `v₀` is a
nodal point, every element of the fibre representing a form vanishing on the ghost components
and above the height `43/50` of `v₀` is `ntOp v` for some `v ∈ H^{3,δ₀}_c(c*TS²)`. -/
theorem nt_onto_main (hend : T.endPt (v₀, true) ∈ T.X.nodalPts) : NTOntoMain C := by
  rintro f hf ⟨ξ, hξ, hξ0⟩
  have HD := ntCompAtlas_discsInCharts (ntPart_hA C) (ntPart_hs0 C) (ntNodeDiscs_std {v₀} hmn)
    v₀ (ntPart_discsInCharts C)
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto (CA) rfl
  obtain ⟨I, -⟩ := nt_reg_input_id C.L ((cs).contMDiff_u v₀) HD G C.δ C.h0 C.hmono C.hδ0
    (nt_std_main_id v₀ (Finset.mem_singleton_self v₀))
  obtain ⟨s, hs⟩ := I.onto 0 ⟨PF 0 f, nt_pfb_mem C hf hξ hξ0⟩
  have hs' : (I.D 0 s).1 = PF 0 f := congrArg Subtype.val hs
  have hsS : s.1 ∈ sectionSpace (CA) C.δ C.h0 C.hmono := s.2
  obtain ⟨ζ, hc, -, hr⟩ := (sectionSpace_eq_sectionsSub ((cs).contMDiff_u v₀).continuous (CA)
    C.δ C.h0 C.hmono).le hsS
  -- the disc of scale `1` at `e₂` carries the block `0`
  set nE := ntCompEquiv C.ntAtlas v₀ (Sum.inr ⟨true, ntIsEnd_iff.2 hend⟩)
  have hcen : (CA).center nE = pt 2 := by
    change ntCompCen ((ntCompEquiv C.ntAtlas v₀).symm nE) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hsc : (CA).ε nE = 1 := by
    change ntCompSc ((ntCompEquiv C.ntAtlas v₀).symm nE) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hz : ∀ d k, (H.val ((I.D 0 s).1.1 (nE, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] 0 := by
    intro d k
    have hQ : ntIxQ C.ntAtlas v₀ (nE, d, k) = none := by simp [ntIxQ, nE]
    have e : (I.D 0 s).1.1 (nE, d, k) = 0 := by
      rw [hs']
      exact p1ncbPull_none _ (f := ntIxQ C.ntAtlas v₀) (k := (nE, d, k)) hQ 0 f.1
    rw [e]
    exact val_zero_ae
  obtain ⟨hsm, htw⟩ := I.reg hc hr nE hz
  rw [hcen, hsc] at hsm htw
  -- a holomorphic field with the value `ζ(e₂)` at `e₂`
  obtain ⟨a, b, c', hP⟩ := nt_sl2_onto (m := 1) (by norm_num) (y := fun _ => (pt 2 : S2))
    (fun x y _ => Subsingleton.elim x y) (fun _ => ζ (pt 2))
  have hd := ntMn_contMDiff_down hsm
  have hrη := ntMnBlk_isRep C hd s.1 (hP 0) hr
  have hcη := ntMn_cont hc
  have hmη := ntKExt_matching hmn ζ
  refine ⟨ntMnBlk C hd s.1 a b c', (mem_ntFu_iff C).2 ⟨_, hcη, hmη, hrη⟩, ?_⟩
  have hF := ntMn_isFormRep C hξ hξ0 hsm htw fun i' d k => by
    set n := ntCompEquiv C.ntAtlas v₀ (Sum.inl i')
    have hQ : ntIxQ C.ntAtlas v₀ (n, d, k) = some (i'.1, d, k) := by simp [ntIxQ, n]
    have e : f.1 (i'.1, d, k) = (I.D 0 s).1.1 (n, d, k) := by
      rw [hs']
      exact (p1ncbPull_some _ (f := ntIxQ C.ntAtlas v₀) (k := (n, d, k)) (i := (i'.1, d, k))
        hQ 0 f.1).symm
    have hcen' : (CA).center n = ntCompCen (A := C.ntAtlas) (Sum.inl i') := by
      change ntCompCen ((ntCompEquiv C.ntAtlas v₀).symm n) = _
      rw [Equiv.symm_apply_apply]
    have hsc' : (CA).ε n = C.A.ε i'.1 := by
      change ntCompSc ((ntCompEquiv C.ntAtlas v₀).symm n) = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [e]
    refine (I.disc hc hr n d k).trans (EventuallyEq.of_eq (funext fun p => ?_))
    erw [hcen', hsc']
  exact (ntForm_isFormRep C (ntLD C) hcη hrη).unique hF

/-- **Theorem 1.12 along the centre of a tree chart (Memoir Prop 4.23 (1), p. 118)**: for a
tree chart at `NTCentre.std T {v₀} hmn` with `s ≤ 3` stabilization points, the point `e₂` of
`v₀` being a nodal point, `D' = ntD C` is onto on every level. -/
theorem nt_onto_std (hs : C.s ≤ 3) (hend : T.endPt (v₀, true) ∈ T.X.nodalPts) :
    ∀ n, Surjective (ntD C n) :=
  nt_onto_of_main C hs (nt_onto_main C hend)

end Main

/-! ## 4. The witnesses -/

/-- **`D'` is onto on every level** for the tree charts on `sphTree2` at `ntCentre2`. -/
theorem nt_onto_sphTree2 (C : NTChart sphTree2 ntCentre2) (hs : C.s ≤ 3) :
    ∀ n, Surjective (ntD C n) :=
  nt_onto_std C hs ((nt_endPt_nodal_iff sphTree2 (0, true)).2 ⟨⟨0, by decide⟩, Or.inl rfl⟩)

/-- **`D'` is onto on every level** for the tree charts on `chain3` at `ntCentre3`. -/
theorem nt_onto_chain3 (C : NTChart chain3 ntCentre3) (hs : C.s ≤ 3) :
    ∀ n, Surjective (ntD C n) :=
  nt_onto_std C hs ((nt_endPt_nodal_iff chain3 (0, true)).2 ⟨⟨0, by decide⟩, Or.inl rfl⟩)

/-- **Witness on `sphTree2`**: a tree chart at `ntCentre2` with one stabilization point, for
which `D'` is onto on every level. -/
theorem nt_exists_onto_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2, NeckSmooth C.A ∧ C.L = p1NLoc ∧ C.ρ = 1 ∧
      C.δ = nodeWeights ∧ (∃ e : C.s = 1, C.σ = ntSig2 ∘ Fin.cast e) ∧
      ∀ n, Surjective (ntD C n) := by
  obtain ⟨C, h1, h2, h3, h4, e, h5⟩ := nt_exists_chart_sphTree2
  exact ⟨C, h1, h2, h3, h4, ⟨e, h5⟩, nt_onto_sphTree2 C (by rw [e]; norm_num)⟩

/-- **Witness on `chain3`**: a tree chart at `ntCentre3` with the two stabilization points
`e₀, e₁` of the first sphere, for which `D'` is onto on every level. -/
theorem nt_exists_onto_chain3 :
    ∃ C : NTChart chain3 ntCentre3, NeckSmooth C.A ∧ C.L = p1NLoc ∧ C.ρ = 1 ∧
      C.δ = nodeWeights ∧ (∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) ∧
      ∀ n, Surjective (ntD C n) := by
  obtain ⟨C, h1, h2, h3, h4, e, h5⟩ := nt_exists_chart_chain3
  exact ⟨C, h1, h2, h3, h4, ⟨e, h5⟩, nt_onto_chain3 C (by rw [e]; norm_num)⟩

end GWMemoir
