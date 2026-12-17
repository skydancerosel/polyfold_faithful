import GWMemoir.NTPtd

/-!
# The first identity of the patching of a tree chart on `a = 0`: the pointwise identity

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.23 (p. 118), for the section `f_c = ntSecF c C.L` of a tree chart
`C : NTChart T c` and the section `qFu` of the sphere along `c.u v` on the component `v`; the
generalization of `GWMemoir.p1ncy_main_pt` from `twoSpheres` and `p1NLoc` to trees.

With `ρ = 1 − Σ_{ends at v} χ₄` on `S²`, `ξ = η ∘ comp v` and `ρ ξ = ntCompSec T v η`, read in
the chart `ψ_z` at a point `w = ψ_z⁻¹ X` of a disc of the component `v`:

  `qFu(ρ ξ)(w) − ρ(w) (f_c(η) − ntForm c η)(w) = ½ ntTw (c.u v) (ρ ξ) z X`.

* Where `ρ = 1` near `w`, `qFu(ρ ξ)(w) = f_c(η)(w)` (`GWMemoir.ntFi_secF_comp`), and
  `½ ntTw(ρ ξ) = ½ ntTw ξ` is the reading of `ntForm c η` (`GWMemoir.ntForm_disc`).
* Above the height `21/25` from a nodal point of `v` the point lies in the affine region of the
  chart (`NTPtzCapAt`), where `f_c = ntForm` (`GWMemoir.nt_secF_eq_form`) for `η` and for the
  cut section `ntCutSec T v η`, whose section on `v` is `qFu(ρ ξ)`.
* On the discs at the nodal points of `v`, `ρ = 0` near the point and `c.u v` is holomorphic,
  so both sides vanish.

## Main results

* `NTPtzCapAt C η`: the affine region contains the caps of height `21/25` of the components, for
  `η` and the cut sections of `η`; `ntPtzCapAt_p1NLoc`: it holds for `p1NLoc` and
  `NTCentre.std`;
* `ntPtz_dbar_u`: `∂̄ (c.u v) = 0`; `ntPtz_qFu_congr`, `ntPtz_tw_congr`: germ-locality;
* **`ntPtz_pt`**: the pointwise identity on a disc of `C.A` centred on `v`;
* **`ntPtz_pt_node`**: the pointwise identity on a disc at a nodal point of `v`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Germs and holomorphicity -/

section Germ

/-- **`qFu` at a point depends on the germ of the section.** -/
lemma ntPtz_qFu_congr (L : LocalAddition E2 S2) (u : S2 → S2) {s s' : Section E2 sphere3}
    {w : S2} (h : s =ᶠ[𝓝 w] s') : S2Q.qFu jStd L u s w = S2Q.qFu jStd L u s' w := by
  have hd : sphere3.dbar jStd (fun x => L.ex ⟨u x, s x⟩) w =
      sphere3.dbar jStd (fun x => L.ex ⟨u x, s' x⟩) w := by
    refine p1ncs_dbar_congr ?_
    filter_upwards [h] with x hx
    rw [hx]
  have hw : s w = s' w := h.self_of_nhds
  unfold S2Q.qFu
  rw [hd, hw]

/-- **`ntTw` depends on the germ of the section** at the point `ψ_z⁻¹ X`. -/
lemma ntPtz_tw_congr (u : S2 → S2) {s s' : Section E2 sphere3} {z : S2} {X : E2}
    (h : s =ᶠ[𝓝 ((extChartAt 𝓘(ℝ, E2) z).symm X)] s') : ntTw u s z X = ntTw u s' z X := by
  have hc : ContinuousAt (extChartAt 𝓘(ℝ, E2) z).symm X :=
    (s2_mdifferentiableAt_symm z X).continuousAt
  have hev : S2Q.qC u z s =ᶠ[𝓝 X] S2Q.qC u z s' := by
    filter_upwards [hc.eventually h] with x hx
    simp only [S2Q.qC]
    rw [hx]
  unfold ntTw
  rw [hev.fderiv_eq]

/-- `formAt` at a point depends on the value of the form at that point. -/
lemma ntPtz_formAt_congr {u : S2 → S2} {z w : S2} {ζ ζ' : Form E2 sphere3} (h : ζ w = ζ' w) :
    formAt u z ζ w = formAt u z ζ' w := by
  unfold formAt
  rw [h]

lemma ntPtz_formAt_sub {u : sphere3.S → S2} (z w : sphere3.S) (ζ ζ' : Form E2 sphere3) :
    formAt u z (ζ - ζ') w = formAt u z ζ w - formAt u z ζ' w := by
  unfold formAt
  rw [show (ζ - ζ') w = ζ w - ζ' w from rfl, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_sub]

variable {m : ℕ} {T : SphTree m} (c : NTCentre T)

/-- A form of the component read in a chart of `S²` is the form of the tree read in the chart of
the tree. -/
lemma ntPtz_formAt_comp (v : Fin (T.k + 1)) {ζ : Form E2 sphere3} {ξ : Form E2 T.X} {z w : S2}
    (h : ζ w = ξ (NTSph.comp T.k v w)) :
    formAt (c.u v) z ζ w = formAt c.fold (NTSph.comp T.k v z) ξ (NTSph.comp T.k v w) := by
  change (tangentCoordChange 𝓘(ℝ, E2) (c.u v w) (c.u v z) (c.u v w)).comp
      ((ζ w).comp (tangentCoordChange 𝓘(ℝ, E2) z w w)) =
    (tangentCoordChange 𝓘(ℝ, E2) (c.fold (NTSph.comp T.k v w))
      (c.fold (NTSph.comp T.k v z)) (c.fold (NTSph.comp T.k v w))).comp
      ((ξ (NTSph.comp T.k v w)).comp (tangentCoordChange 𝓘(ℝ, E2) (NTSph.comp T.k v z)
        (NTSph.comp T.k v w) (NTSph.comp T.k v w)))
  rw [ntTcc_comp, c.fold_comp_apply, c.fold_comp_apply, h]

/-- **The map on a component is holomorphic**: `∂̄ (c.u v) = 0`. -/
theorem ntPtz_dbar_u (v : Fin (T.k + 1)) : sphere3.dbar jStd (c.u v) = 0 := by
  funext y
  ext1 w
  have h1 := c.u_holo v y w
  have hsq := congrArg (fun L => L (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (c.u v) y w))
    (jStdMap_sq (c.u v y))
  simp only at hsq
  simp only [NodalSurface.dbar, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    Pi.zero_apply, zero_apply]
  have h1' : (sphere3.Tu (c.u v) y) ((sphere3.j.J y) w) =
      jStd.J (c.u v y) ((sphere3.Tu (c.u v) y) w) := h1
  have hsq' : jStd.J (c.u v y) (jStd.J (c.u v y) ((sphere3.Tu (c.u v) y) w)) =
      -(sphere3.Tu (c.u v) y) w := hsq
  rw [h1', hsq', add_neg_cancel, smul_zero]

end Germ

/-! ## 2. The affine region on the caps of the components -/

section Cap

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **The caps of height `21/25` of the components lie in the affine region of the chart** for
`η` and for its cut sections `ntCutSec T v η`. -/
def NTPtzCapAt (η : Section E2 T.X) : Prop :=
  ∀ (v : Fin (T.k + 1)) (b : Bool) (z : S2), ntIsEnd T v b → 21 / 25 ≤ ntHt b z →
    NTCapAt c C.L η (NTSph.comp T.k v z) ∧ NTCapAt c C.L (ntCutSec T v η) (NTSph.comp T.k v z)

lemma ntPtz_isOpen_phi : IsOpen {q : S2 | q ∈ (φp).source ∧ ‖φp q‖ < 1} := by
  have h := ContinuousOn.isOpen_inter_preimage (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) (pt 2 : S2))
    (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2))
    (Metric.isOpen_ball (x := (0 : E2)) (ε := 1))
  convert h using 1
  ext q
  simp

/-- **`NTPtzCapAt` for `p1NLoc` and the centre `NTCentre.std`**, for every section: on a main
component the caps lie in the upper hemisphere above the height `21/25`, on the others the map
is `e₂`. -/
theorem ntPtzCapAt_p1NLoc {main : Finset (Fin (T.k + 1))}
    {h : ∀ v ∈ main, T.endPt (v, false) ∉ T.X.nodalPts} (C : NTChart T (NTCentre.std T main h))
    (hL : C.L = p1NLoc) (η : Section E2 T.X) : NTPtzCapAt C η := by
  intro v b z hb hz
  have hpt : (NTCentre.std T main h).fold (NTSph.comp T.k v z) ∈
      {q : S2 | q ∈ (φp).source ∧ ‖φp q‖ < 1} := by
    rw [NTCentre.fold_comp_apply]
    by_cases hv : v ∈ main
    · rw [NTCentre.std_u_main hv]
      cases b
      · exact absurd (ntIsEnd_iff.1 hb) (h v hv)
      · have hz' : (21 / 25 : ℝ) ≤ (z : E3) 2 := hz
        exact p1ncs_phi_lt (x := z) (show (3 / 4 : ℝ) < (z : E3) 2 by linarith)
    · rw [(NTCentre.std T main h).u_ghost hv]
      refine ⟨mem_extChartAt_source (pt 2 : S2), ?_⟩
      rw [gwIso_extChartAt_self, norm_zero]
      exact one_pos
  have hev : ∀ᶠ y' in 𝓝 (NTSph.comp T.k v z), (NTCentre.std T main h).fold y' ∈ (φp).source ∧
      ‖φp ((NTCentre.std T main h).fold y')‖ < 1 :=
    (NTCentre.std T main h).contMDiff_fold.continuous.continuousAt.preimage_mem_nhds
      (ntPtz_isOpen_phi.mem_nhds hpt)
  rw [hL]
  exact ⟨ntCapAt_p1NLoc η hev, ntCapAt_p1NLoc _ hev⟩

end Cap

/-! ## 3. The pointwise identity -/

section Pt

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- Below the height `21/25` from the nodal points of `v`, `Σ χ₄ = 0` near the point. -/
lemma ntPtz_chi_eventually (v : Fin (T.k + 1)) {w : S2}
    (h : ∀ b, ntIsEnd T v b → ntHt b w < 21 / 25) : ∀ᶠ q in 𝓝 w, ntCompChi T v q = 0 := by
  have hall : ∀ b : Bool, ∀ᶠ q in 𝓝 w, ntEndW T v b * ntCutS (21 / 25) (43 / 50) b q = 0 := by
    intro b
    by_cases hb : ntIsEnd T v b
    · filter_upwards [(contMDiff_ntHt b).continuous.continuousAt.eventually
        (eventually_lt_nhds (h b hb))] with q hq
      have h0 : ntCutS (21 / 25) (43 / 50) b q = 0 := by
        by_contra hne
        exact absurd (ntCutS_pos (by norm_num) hne) (not_lt.2 hq.le)
      rw [h0, mul_zero]
    · exact Eventually.of_forall fun q => by simp [ntEndW, hb]
  filter_upwards [Filter.eventually_all.2 hall] with q hq
  exact Finset.sum_eq_zero fun b _ => hq b

/-- **The pointwise identity on a disc of `C.A` centred on the component `v`**: at
`w = ψ_z⁻¹ X` with `X = place z ε p`, `p` in the open disc,
`qFu(ρ ξ)(w) − ((1 − Σ χ₄) f_c(η) − (1 − Σ χ₄) ntForm c η)(w) = ½ ntTw (c.u v) (ρ ξ) z X`,
read in the chart `ψ_z`. -/
theorem ntPtz_pt (v : Fin (T.k + 1)) {η : Section E2 T.X} (hK : NTPtzCapAt C η)
    (i : Fin C.A.nd) {z : S2} (hz : C.A.center i = NTSph.comp T.k v z) {p : ℝ × ℝ}
    (hp : p ∈ discD) :
    formAt (c.u v) z (S2Q.qFu jStd C.L (c.u v) (ntCompSec T v η))
        (sphere3.discPt z (C.A.ε i) p) -
      (formAt (c.u v) z (ntCompForm T v (ntSecF c C.L η)) (sphere3.discPt z (C.A.ε i) p) -
        formAt (c.u v) z (ntCompForm T v (ntForm c η)) (sphere3.discPt z (C.A.ε i) p)) =
      (1 / 2 : ℝ) • ntTw (c.u v) (ntCompSec T v η) z (sphere3.place z (C.A.ε i) p) := by
  set ε := C.A.ε i
  set w := sphere3.discPt z ε p with hwdef
  set X := sphere3.place z ε p with hXdef
  have hw : w ∈ (extChartAt 𝓘(ℝ, E2) z).source := discPt_mem_source sphere3_chartsOnto z ε p
  have hX : extChartAt 𝓘(ℝ, E2) z w = X := extChartAt_discPt sphere3_chartsOnto z ε p
  have hdT : T.X.discPt (C.A.center i) ε p = NTSph.comp T.k v w := by
    rw [hz, ntDiscPt_comp]
  have hKP : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 3 / 16 :=
    closedDisc_sub_KP (discD_sub_closedDisc hp)
  have hForm : ∀ η' : Section E2 T.X,
      formAt c.fold (NTSph.comp T.k v z) (ntForm c η') (NTSph.comp T.k v w) =
        (1 / 2 : ℝ) • ntTw (c.u v) (fun q => η' (NTSph.comp T.k v q)) z X := by
    intro η'
    have h1 := ntForm_disc C η' i hKP
    rw [hdT, hz] at h1
    rw [h1, c.fold_comp_apply, nt_reg_tw_eq c v η' hw, hX]
  by_cases hcap : ∃ b, ntIsEnd T v b ∧ 21 / 25 ≤ ntHt b w
  · obtain ⟨b, hb, hh⟩ := hcap
    obtain ⟨h1, h2⟩ := hK v b w hb hh
    have e : ntFiSec T v (fun _ => 1) (ntCutSec T v η) = ntCompSec T v η := by
      funext q
      simp only [ntFiSec, one_smul, ntCompSec]
      exact ntCutSec_comp v η q
    have hq : S2Q.qFu jStd C.L (c.u v) (ntCompSec T v η) w =
        ntForm c (ntCutSec T v η) (NTSph.comp T.k v w) := by
      rw [← e]
      exact (ntFi_secF_comp c C.L v (ntCutSec T v η) (z := w)
        (Eventually.of_forall fun _ => rfl)).symm.trans (nt_secF_eq_form h2)
    have e1 : formAt (c.u v) z (S2Q.qFu jStd C.L (c.u v) (ntCompSec T v η)) w =
        (1 / 2 : ℝ) • ntTw (c.u v) (ntCompSec T v η) z X := by
      rw [ntPtz_formAt_comp c v hq, hForm]
      congr 2
      funext q
      exact ntCutSec_comp v η q
    have e2 : formAt (c.u v) z (ntCompForm T v (ntSecF c C.L η)) w =
        formAt (c.u v) z (ntCompForm T v (ntForm c η)) w := by
      refine ntPtz_formAt_congr ?_
      simp only [ntCompForm]
      rw [nt_secF_eq_form h1]
    rw [e1, e2, sub_self, sub_zero]
  · push Not at hcap
    have hchi := ntPtz_chi_eventually v hcap
    have hw0 : ntCompChi T v w = 0 := hchi.self_of_nhds
    have hev : ntCompSec T v η =ᶠ[𝓝 w] fun q => η (NTSph.comp T.k v q) := by
      filter_upwards [hchi] with q (hq : ntCompChi T v q = 0)
      simp only [ntCompSec, hq, sub_zero, one_smul]
    have hmul : ∀ᶠ q in 𝓝 w, ntCompMul T v (NTSph.comp T.k v q) = 1 := by
      filter_upwards [hchi] with q (hq : ntCompChi T v q = 0)
      rw [ntCompMul_comp, hq, sub_zero]
    have e0 : ntFiSec T v (ntCompMul T v) η = ntCompSec T v η := by
      funext q
      exact congrArg (fun r : ℝ => r • η (NTSph.comp T.k v q)) (ntCompMul_comp v q)
    have hq : S2Q.qFu jStd C.L (c.u v) (ntCompSec T v η) w =
        ntSecF c C.L η (NTSph.comp T.k v w) := by
      rw [← e0]
      exact (ntFi_secF_comp c C.L v η (z := w) hmul).symm
    have e1 : formAt (c.u v) z (S2Q.qFu jStd C.L (c.u v) (ntCompSec T v η)) w =
        formAt (c.u v) z (ntCompForm T v (ntSecF c C.L η)) w := by
      refine ntPtz_formAt_congr ?_
      simp only [ntCompForm, hq, hw0, sub_zero, one_smul]
    have e2 : formAt (c.u v) z (ntCompForm T v (ntForm c η)) w =
        (1 / 2 : ℝ) • ntTw (c.u v) (fun q => η (NTSph.comp T.k v q)) z X := by
      rw [ntCompForm_formAt c v (ntForm c η) z w, hw0, sub_zero, one_smul, hForm]
    have e3 : ntTw (c.u v) (ntCompSec T v η) z X =
        ntTw (c.u v) (fun q => η (NTSph.comp T.k v q)) z X := by
      refine ntPtz_tw_congr _ ?_
      rw [← hX, (extChartAt 𝓘(ℝ, E2) z).left_inv hw]
      exact hev
    rw [e1, e2, e3, sub_sub_cancel]

/-- **The pointwise identity on a disc at a nodal point of `v`**: there `Σ χ₄ = 1`, so both
sides vanish (`c.u v` is holomorphic). -/
theorem ntPtz_pt_node (v : Fin (T.k + 1)) (η : Section E2 T.X) {b : Bool} (hb : ntIsEnd T v b)
    {p : ℝ × ℝ} (hp : p ∈ discD) :
    formAt (c.u v) (ntSignPt b) (S2Q.qFu jStd C.L (c.u v) (ntCompSec T v η))
        (sphere3.discPt (ntSignPt b) 1 p) -
      (formAt (c.u v) (ntSignPt b) (ntCompForm T v (ntSecF c C.L η))
          (sphere3.discPt (ntSignPt b) 1 p) -
        formAt (c.u v) (ntSignPt b) (ntCompForm T v (ntForm c η))
          (sphere3.discPt (ntSignPt b) 1 p)) =
      (1 / 2 : ℝ) • ntTw (c.u v) (ntCompSec T v η) (ntSignPt b)
        (sphere3.place (ntSignPt b) 1 p) := by
  set z := ntSignPt b
  set w : S2 := sphere3.discPt z 1 p with hwdef
  set X := sphere3.place z 1 p with hXdef
  have hw : w ∈ (extChartAt 𝓘(ℝ, E2) z).source := discPt_mem_source sphere3_chartsOnto z 1 p
  have hX : extChartAt 𝓘(ℝ, E2) z w = X := extChartAt_discPt sphere3_chartsOnto z 1 p
  have hP : ∀ᶠ x' in 𝓝 X, ntCompSec T v η ((extChartAt 𝓘(ℝ, E2) z).symm x') = 0 :=
    p1ncq_eventually_disc one_ne_zero (P := fun q => ntCompSec T v η q = 0) (fun p' hp' => by
      simp only [ntCompSec]
      rw [show ntCompChi T v (sphere3.discPt z 1 p') = 1 from ntCompChi_disc hb hp', sub_self,
        zero_smul]) hp
  have hT : ntTw (c.u v) (ntCompSec T v η) z X = 0 := by
    refine nt_reg_tw_zero ?_
    filter_upwards [hP] with x' hx'
    simp only [S2Q.qC, Pi.zero_apply]
    rw [hx', map_zero]
  have hz0 : ntCompSec T v η =ᶠ[𝓝 w] 0 := by
    rw [← hX] at hP
    have h2 := (continuousAt_extChartAt' (I := 𝓘(ℝ, E2)) hw).eventually hP
    filter_upwards [h2, (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) z).mem_nhds hw] with q hq hs
    rwa [(extChartAt 𝓘(ℝ, E2) z).left_inv hs] at hq
  have hq : S2Q.qFu jStd C.L (c.u v) (ntCompSec T v η) w = 0 := by
    exact (ntPtz_qFu_congr C.L (c.u v) hz0).trans
      ((congrFun (S2Q.qFu_zero jStd C.L (c.u v)) w).trans (congrFun (ntPtz_dbar_u c v) w))
  have e1 : formAt (c.u v) z (S2Q.qFu jStd C.L (c.u v) (ntCompSec T v η)) w = 0 :=
    (ntPtz_formAt_congr (ζ' := 0) hq).trans (formAt_zero _ _ _)
  have hchi : ntCompChi T v w = 1 := ntCompChi_disc hb hp
  rw [e1, ntCompForm_formAt_of_chi c v _ _ hchi, ntCompForm_formAt_of_chi c v _ _ hchi, hT,
    smul_zero, sub_self, sub_zero]

end Pt

end GWMemoir
