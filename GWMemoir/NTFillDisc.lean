import GWMemoir.NTFillCut

/-!
# The section of a tree chart on a ball: the parts on the components and at the nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102),
Definition 3.6 (3) (p. 65) and Propositions 4.23, 4.25 (pp. 118, 121), for genus `0`,
`Q = ℙ¹ = S²`, `J = jStd`, at a normalized centre `c : NTCentre T` on a tree of round spheres
with the data `C : NTChart T c`; the generalization of `GWMemoir.P1NCSDisc`, `GWMemoir.P1NCBBlk`
and `GWMemoir.P1NCSLin` §3 from `twoSpheres` and `p1NLoc` to trees and to the local addition
`C.L`.

The section of the chart is `f_c(η) = ntSecF c C.L η`.  By the partition of the identity on the
forms (`GWMemoir.nt_form_partition`)

  `f_c(η) = Σ_v (1 − Σ_{ends at v} χ₄²) f_c(η)|_v + (Σⱼ χ₄ⱼ²) f_c(η)`.

* **Components.**  On the component `v`, where `1 − Σ χ₄² ≠ 0`, the section is the section of
  one sphere along `c.u v` (`S2Q.qFu`) of the section `μ η`, `μ = ntFiMul T v`
  (**`ntFi_secF_comp`**).  So the part on `v` is `R_F ∘ qF ∘ R_μ`, with `R_μ = ntFiRS` the
  transfer of the sections (`GWMemoir.ntFiR`), `qF` the section of the sphere
  (`GWMemoir.S2Q.qF`, sc-smooth on the whole space) and `R_F = ntFiRFF` the multiplication by
  `1 − Σ χ₄²` and the transfer back, as an sc-operator into the fibre `F_c`
  (**`ntFi_comp_rep`**, for `‖R_μ x‖ < qRad`).  This holds on ghost components (`c.u v`
  constant) and main components (`c.u v` a Möbius map) alike.
* **Nodes.**  Where some `χ₄ⱼ ≠ 0` the section is linear (`GWMemoir.nt_node_part_eq`), and the
  node part is `ntNodeLin C x`, under `NTNodeCap C η`.

## Main results

* `ntDiscN C hcap x = Σ_v R_F (qF (R_μ x))`, **`isScSmooth_ntDiscN`**, **`ntDiscN_rep`**;
* **`ntRad C hcap = min_v qRad_v / (‖R_μ,v‖ + 1) > 0`** (`ntRad_pos`);
* **`ntN C hcap x = ntNodeLin C x + ntDiscN C hcap x`**, sc-smooth on the whole of `E_c`
  (**`isScSmooth_ntN`**), and for `‖x‖ < ntRad C hcap` the tuple of representatives of
  `f_c(η_x)` (**`ntN_rep`**, under `NTNodeCap C η_x`); `ntN_eq_part`: on the fibre, the node
  part of the partition of `ntN x` is `ntNodeLin C x`;
* `NTCapBall C r`: `NTNodeCap` for the sections of the ball of radius `r`;
  **`ntCapBall_p1NLoc`**: it holds for every `r` when `C.L = p1NLoc` and `c` is `NTCentre.std`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The section on a component -/

section Pt

variable {m : ℕ} {T : SphTree m} (c : NTCentre T) (L : LocalAddition E2 S2)

/-- `∂̄` on a component of a tree is `∂̄` of the restriction. -/
theorem ntFi_dbar_comp (w : T.X.S → S2) (v : Fin (T.k + 1)) (y : S2) :
    T.X.dbar jStd w (NTSph.comp T.k v y) = sphere3.dbar jStd (w ∘ NTSph.comp T.k v) y := by
  have hT : T.X.Tu w (NTSph.comp T.k v y) = sphere3.Tu (w ∘ NTSph.comp T.k v) y :=
    NTSph.mfderiv_comp_eq (I' := 𝓘(ℝ, E2)) T.k v w y
  have hj : T.X.j.J (NTSph.comp T.k v y) = sphere3.j.J y := NTSph.ntJ_comp T.k v y
  unfold NodalSurface.dbar
  rw [hT, hj]
  rfl

/-- **On a component the section of the chart is the section of the sphere** of the cut-off
section: where `μ = 1` near `z`, `f_c(η)(z) = qFu(μ η)(z)` on the component `v`. -/
theorem ntFi_secF_comp (v : Fin (T.k + 1)) {μ : T.X.S → ℝ} (η : Section E2 T.X) {z : S2}
    (h : ∀ᶠ z' in 𝓝 z, μ (NTSph.comp T.k v z') = 1) :
    ntSecF c L η (NTSph.comp T.k v z) = S2Q.qFu jStd L (c.u v) (ntFiSec T v μ η) z := by
  have hev : ∀ᶠ z' in 𝓝 z, ntFiSec T v μ η z' = η (NTSph.comp T.k v z') := by
    filter_upwards [h] with z' hz'
    change μ (NTSph.comp T.k v z') • η (NTSph.comp T.k v z') = _
    rw [hz', one_smul]
  have hz : ntFiSec T v μ η z = η (NTSph.comp T.k v z) := hev.self_of_nhds
  have hd : T.X.dbar jStd (ntExp c L η) (NTSph.comp T.k v z) =
      sphere3.dbar jStd (fun x : S2 => L.ex ⟨c.u v x, ntFiSec T v μ η x⟩) z := by
    refine (ntFi_dbar_comp (ntExp c L η) v z).trans (p1ncs_dbar_congr ?_)
    filter_upwards [hev] with z' hz'
    change L.ex ⟨c.fold (NTSph.comp T.k v z'), η (NTSph.comp T.k v z')⟩ =
      L.ex ⟨c.u v z', ntFiSec T v μ η z'⟩
    rw [hz', c.fold_comp_apply]
  change Ring.inverse (L.transport jStd (c.fold (NTSph.comp T.k v z)) (η (NTSph.comp T.k v z))) ∘L
      T.X.dbar jStd (ntExp c L η) (NTSph.comp T.k v z) =
    Ring.inverse (L.transport jStd (c.u v z) (ntFiSec T v μ η z)) ∘L
      sphere3.dbar jStd (fun x : S2 => L.ex ⟨c.u v x, ntFiSec T v μ η x⟩) z
  rw [hd, hz, c.fold_comp_apply]

/-- **The part of the section on the component `v`**: with `μ = ntFiMul T v`,
`(1 − Σ χ₄²) f_c(η)|_v = (1 − Σ χ₄²) qFu(μ η)`, both extended by `0`. -/
theorem ntFi_extForm_eq (v : Fin (T.k + 1)) (η : Section E2 T.X) :
    ntExtForm T v (ntCompMulSq T v) (S2Q.qFu jStd L (c.u v) (ntFiSec T v (ntFiMul T v) η)) =
      ntExtForm T v (ntCompMulSq T v) (fun z => ntSecF c L η (NTSph.comp T.k v z)) := by
  funext y
  obtain ⟨v', z, rfl⟩ := NTSph.exists_comp y
  by_cases hv : v' = v
  · subst hv
    rw [ntExtForm_comp, ntExtForm_comp]
    by_cases h0 : ntCompMulSq T v' (NTSph.comp T.k v' z) = 0
    · rw [h0, zero_smul, zero_smul]
    · congr 1
      refine (ntFi_secF_comp c L v' η ?_).symm
      filter_upwards [ntFiMul_eventually_one h0] with z' hz'
      rw [ntFiMul_comp, hz']
  · rw [ntExtForm_comp_ne hv, ntExtForm_comp_ne hv]

/-- **A form of a component, anti-linear, extended by `0`, is anti-linear off the nodes.** -/
theorem ntFi_extForm_anti (v : Fin (T.k + 1)) (ρ : T.X.S → ℝ) {ζ : Form E2 sphere3}
    (h : IsAntiOff jStd sphere3 (c.u v) ζ) : IsAntiOff jStd T.X c.fold (ntExtForm T v ρ ζ) := by
  intro y _
  obtain ⟨v', z, rfl⟩ := NTSph.exists_comp y
  by_cases hv : v' = v
  · subst hv
    have h1 := h z fun q hq => absurd hq (notMem_empty q)
    have h2 : (jStd.J (c.u v' z)).comp (ζ z) = -((ζ z).comp (jStd.J z)) := h1
    change (jStd.J (c.fold (NTSph.comp T.k v' z))).comp
        (ntExtForm T v' ρ ζ (NTSph.comp T.k v' z)) =
      -((ntExtForm T v' ρ ζ (NTSph.comp T.k v' z)).comp
        ((NTSph.ntJ T.k).J (NTSph.comp T.k v' z)))
    rw [ntExtForm_comp, c.fold_comp_apply, NTSph.ntJ_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.smul_comp, h2, smul_neg]
    rfl
  · rw [ntExtForm_comp_ne hv]
    exact Submodule.zero_mem _

end Pt

/-! ## 2. The operators of a component -/

section Ops

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

local notation "CA" v => ntCompAtlas (ntPart_hA C) (ntPart_hs0 C) hcap v
local notation "HD" v => ntCompAtlas_discsInCharts (ntPart_hA C) (ntPart_hs0 C) hcap v
  (ntPart_discsInCharts C)
local notation "SB" v => S2Q.qSecSc (c.contMDiff_u v) (HD v) C.δ C.h0 C.hmono
local notation "FS" v => S2Q.qFibSc jStd (c.contMDiff_u v) (HD v) C.δ C.h0 C.hmono

/-- Glue data of the atlas of the component `v`. -/
def ntFiGlue (v : Fin (T.k + 1)) : GlueData (CA v) :=
  (exists_glueData sphere3_chartsOnto (CA v) rfl).some

/-- **`R_μ : η ↦ μ η`**, `μ = ntFiMul T v`, from `E_c` to `H^{3,δ₀}_c(S², (c.u v)*TS²)`. -/
def ntFiRS (v : Fin (T.k + 1)) : ScOperator (ntEuSc C) (SB v) :=
  ntFiR (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono (ntFiMul_smooth v)
    (fun _ hb _ hp => ntFiMul_disc hb hp) (ntPart_discsInCharts C) (nt_isScSubspace_Eu C)
    (ntEu_le C)

/-- `R_F` maps the fibre over `c.u v` into the fibre at `c.fold`. -/
theorem ntFi_RFB_mem (v : Fin (T.k + 1)) {w : (fibreBlocks (CA v) C.δ C.h0 C.hmono) 0}
    (hw : w ∈ fibreSpace jStd (CA v) C.δ C.h0 C.hmono) :
    ntRFB (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono 0 w ∈
      fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono := by
  have hw' : w ∈ formsSub jStd (CA v) C.δ C.h0 C.hmono :=
    (fibreSpace_eq_formsSub jStd (CA v) C.δ C.h0 C.hmono) ▸ hw
  rw [fibreSpace_eq_formsSub]
  obtain ⟨ζ, ha, hr⟩ := hw'
  exact ⟨_, ntFi_extForm_anti c v _ ha,
    ntRFB_rep (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono hr⟩

/-- **`R_F : ζ ↦ (1 − Σ χ₄²) ζ`**, extended by `0`, from the fibre over `c.u v` to the fibre
`F_c` at `c.fold`. -/
def ntFiRFF (v : Fin (T.k + 1)) : ScOperator (FS v) (ntFib C) :=
  (ntRFB (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono).restrict
    (formsDense_of_discsInCharts rfl sphere3_chartsOnto (c.contMDiff_u v) jStd (CA v) (HD v)
      C.δ C.h0 C.hmono)
    (nt_formsDense C) fun _ hw => ntFi_RFB_mem C hcap v hw

lemma ntFiRFF_coe (v : Fin (T.k + 1)) (w : (FS v) 0) :
    (ntFiRFF C hcap v 0 w).1 = ntRFB (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono 0 w.1 :=
  rfl

/-- **The section of the sphere of the component `v`**, `qF` along `c.u v` for `C.L`. -/
def ntFiQ (v : Fin (T.k + 1)) : (SB v) 0 → (FS v) 0 :=
  S2Q.qF jStd C.L (c.contMDiff_u v) (HD v) (ntFiGlue C hcap v) C.δ C.h0 C.hmono

/-- **The part of the section on the component `v`**, `R_F ∘ qF ∘ R_μ`. -/
def ntFiPart (v : Fin (T.k + 1)) (x : (ntEuSc C) 0) : (ntFib C) 0 :=
  ntFiRFF C hcap v 0 (ntFiQ C hcap v (ntFiRS C hcap v 0 x))

/-- **The part of the section on the component `v` is sc-smooth** on the whole of `E_c`. -/
theorem isScSmooth_ntFiPart (v : Fin (T.k + 1)) : IsScSmooth univ (ntFiPart C hcap v) := by
  have hU := isScDomain_univ (ntEuSc C)
  have h1 := IsScSmooth.comp hU (isScDomain_univ _)
    (S2Q.isScSmooth_qF jStd C.L (c.contMDiff_u v) (HD v) (ntFiGlue C hcap v) C.δ C.h0 C.hmono)
    ((ntFiRS C hcap v).isScSmooth hU) (mapsTo_univ _ _)
  exact (IsScSmooth.comp hU (isScDomain_univ _) ((ntFiRFF C hcap v).isScSmooth
    (isScDomain_univ _)) h1 (mapsTo_univ _ _)).congr hU fun x _ => rfl

/-- The radius of the component `v`: `qRad / (‖R_μ‖ + 1)`. -/
def ntFiRad (v : Fin (T.k + 1)) : ℝ :=
  S2Q.qRad (c.contMDiff_u v) (HD v) jStd C.L / (‖ntFiRS C hcap v 0‖ + 1)

lemma ntFiRad_pos (v : Fin (T.k + 1)) : 0 < ntFiRad C hcap v :=
  div_pos (S2Q.qRad_pos (c.contMDiff_u v) (HD v) jStd C.L) (by positivity)

/-- On the ball of radius `ntFiRad`, `R_μ x` lies in the ball of radius `qRad`. -/
lemma ntFiRS_norm_lt (v : Fin (T.k + 1)) {x : (ntEuSc C) 0} (hx : ‖x‖ < ntFiRad C hcap v) :
    ‖ntFiRS C hcap v 0 x‖ < S2Q.qRad (c.contMDiff_u v) (HD v) jStd C.L := by
  have h1 := (ntFiRS C hcap v 0).le_opNorm x
  have h2 : 0 < ‖ntFiRS C hcap v 0‖ + 1 := by positivity
  rw [ntFiRad, lt_div_iff₀ h2] at hx
  nlinarith [norm_nonneg x, norm_nonneg (ntFiRS C hcap v 0)]

/-- **The part of the section on the component `v` represents
`(1 − Σ χ₄²) f_c(η)|_v`**, extended by `0`, for `‖x‖ < ntFiRad`. -/
theorem ntFi_comp_rep (v : Fin (T.k + 1)) {x : (ntEuSc C) 0} (hx : ‖x‖ < ntFiRad C hcap v)
    {η : Section E2 T.X} (hc : IsContSection c.fold η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (ntExtForm T v (ntCompMulSq T v) (fun z => ntSecF c C.L η (NTSph.comp T.k v z)))
      (ntFiPart C hcap v x).1 := by
  have hc' := ntFiSec_cont c v (ntFiMul_smooth v).continuous hc
  have hr' : IsRep (A := CA v) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (ntFiSec T v (ntFiMul T v) η) (ntFiRS C hcap v 0 x).1 :=
    ntFiRB_rep (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono (ntFiMul_smooth v)
      (fun _ hb _ hp => ntFiMul_disc hb hp) hr
  have hball : ntFiRS C hcap v 0 x ∈
      ball (0 : (SB v) 0) (S2Q.qRad (c.contMDiff_u v) (HD v) jStd C.L) := by
    rw [mem_ball, dist_zero_right]; exact ntFiRS_norm_lt C hcap v hx
  have hq := S2Q.qF_rep_ball jStd C.L (c.contMDiff_u v) (HD v) (ntFiGlue C hcap v) C.δ C.h0
    C.hmono hc' hball hr'
  have h := ntRFB_rep (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono hq
  rw [ntFi_extForm_eq] at h
  exact h

end Ops

/-! ## 3. The section on a ball -/

section Ball

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

/-- **The part of the section on the components**, `Σ_v R_F (qF (R_μ x))`. -/
def ntDiscN (x : (ntEuSc C) 0) : (ntFib C) 0 := ∑ v, ntFiPart C hcap v x

/-- **The part on the components is sc-smooth** on the whole of `E_c`. -/
theorem isScSmooth_ntDiscN : IsScSmooth univ (ntDiscN C hcap) :=
  IsScSmooth.finsetSum (isScDomain_univ _) Finset.univ fun v _ => isScSmooth_ntFiPart C hcap v

/-- **The radius of the ball**: the least of the radii `ntFiRad` of the components. -/
def ntRad : ℝ := Finset.univ.inf' Finset.univ_nonempty (ntFiRad C hcap)

theorem ntRad_pos : 0 < ntRad C hcap :=
  (Finset.lt_inf'_iff _).2 fun v _ => ntFiRad_pos C hcap v

lemma ntRad_le (v : Fin (T.k + 1)) : ntRad C hcap ≤ ntFiRad C hcap v :=
  Finset.inf'_le _ (Finset.mem_univ v)

/-- **The part on the components represents `Σ_v (1 − Σ χ₄²) f_c(η)|_v`** on the ball. -/
theorem ntDiscN_rep {x : (ntEuSc C) 0} (hx : ‖x‖ < ntRad C hcap) {η : Section E2 T.X}
    (hc : IsContSection c.fold η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (∑ v, ntExtForm T v (ntCompMulSq T v) (fun z => ntSecF c C.L η (NTSph.comp T.k v z)))
      (ntDiscN C hcap x).1 := by
  have e : (ntDiscN C hcap x).1 = ∑ v, (ntFiPart C hcap v x).1 := by
    unfold ntDiscN
    exact Submodule.coe_sum _ _ _
  rw [e]
  exact ntIsFormRep_finsetSum _ fun v _ =>
    ntFi_comp_rep C hcap v (hx.trans_le (ntRad_le C hcap v)) hc hr

/-- **The section of the chart on the ball**, `ntN x = ntNodeLin C x + ntDiscN C x`. -/
def ntN (x : (ntEuSc C) 0) : (ntFib C) 0 := ntNodeLin C 0 x + ntDiscN C hcap x

/-- **`ntN` is sc-smooth** on the whole of `E_c`. -/
theorem isScSmooth_ntN : IsScSmooth univ (ntN C hcap) := by
  have hU := isScDomain_univ (ntEuSc C)
  exact (((ntNodeLin C).isScSmooth hU).add hU (isScSmooth_ntDiscN C hcap)).congr hU
    fun x _ => rfl

/-- **`ntN` is sc-smooth on the ball** of radius `r`. -/
theorem isScSmooth_ntN_ball (r : ℝ) : IsScSmooth {x : (ntEuSc C) 0 | ‖x‖ < r} (ntN C hcap) := by
  have hU : IsScDomain (ntEuSc C) {x : (ntEuSc C) 0 | ‖x‖ < r} := by
    have h := (isScDomain_univ (ntEuSc C)).inter_isOpen
      (isOpen_lt continuous_norm continuous_const : IsOpen {x : (ntEuSc C) 0 | ‖x‖ < r})
    rwa [univ_inter] at h
  exact IsScSmooth.of_subset hU (subset_univ _) (isScSmooth_ntN C hcap)

/-- **On the ball, `ntN x` is the tuple of representatives of the section `f_c(η_x)`** of the
chart, when the supports of the node cut-offs lie in the affine region for `η_x`. -/
theorem ntN_rep {x : (ntEuSc C) 0} (hx : ‖x‖ < ntRad C hcap) {η : Section E2 T.X}
    (hc : IsContSection c.fold η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1)
    (hη : NTNodeCap C η) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (ntSecF c C.L η)
      (ntN C hcap x).1 := by
  have h := (ntNodeLin_rep C x hc hr hη).add (ntDiscN_rep C hcap hx hc hr)
  have e : (fun y => (∑ j, ntNChi4 T j y ^ 2) • ntSecF c C.L η y) +
      (∑ v, ntExtForm T v (ntCompMulSq T v) (fun z => ntSecF c C.L η (NTSph.comp T.k v z))) =
      ntSecF c C.L η := by
    rw [add_comm]
    exact nt_form_partition (ntSecF c C.L η)
  rw [e] at h
  exact h

/-- **On the ball, the node part of the partition of `ntN x` is `ntNodeLin C x`.** -/
theorem ntN_eq_part {x : (ntEuSc C) 0} (hx : ‖x‖ < ntRad C hcap) {η : Section E2 T.X}
    (hc : IsContSection c.fold η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1)
    (hη : NTNodeCap C η) :
    ∑ j, ntPartUQ C j 0 (ntN C hcap x).1 = (ntNodeLin C 0 x).1 :=
  nt_node_part_eq C x hc hr hη (ntN_rep C hcap hx hc hr hη)

end Ball

/-! ## 4. The affine region on a ball -/

section Cap

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **`NTNodeCap` on the ball of radius `r`**: for every `x` with `‖x‖ < r` and every
continuous section `η` represented by `x`, the supports of the node cut-offs lie in the affine
region of the chart for `η`. -/
def NTCapBall (r : ℝ) : Prop :=
  ∀ x : (ntEuSc C) 0, ‖x‖ < r → ∀ η : Section E2 T.X, IsContSection c.fold η →
    IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1 → NTNodeCap C η

/-- **`NTCapBall` for `p1NLoc` and the centre `NTCentre.std`**, for every radius. -/
theorem ntCapBall_p1NLoc {main : Finset (Fin (T.k + 1))}
    {h : ∀ v ∈ main, T.endPt (v, false) ∉ T.X.nodalPts} (C : NTChart T (NTCentre.std T main h))
    (hL : C.L = p1NLoc) (r : ℝ) : NTCapBall C r :=
  fun _ _ η _ _ => ntNodeCap_p1NLoc C hL (fun _ _ hy => nt_std_phi_lt main h hy) η

end Cap

end GWMemoir
