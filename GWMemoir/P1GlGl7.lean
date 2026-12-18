import GWMemoir.P1GlGl6
import GWMemoir.GwIsoIsoLoc
import GWMemoir.P1NGluReg
import GWMemoir.GwIsoUnifReg

/-!
# Every stable map on `sphere3` of local class `H³` is represented at a smooth centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66: the section
spaces `H^{3,δ₀}(S², u*TS²)`), Definitions 1.1, 1.4 (pp. 3–4) and Lemmas 3.14–3.17
(pp. 72–75), for genus `0`, three marked points and `Q = S²`.

Let `w : S² → S²` be a map whose reading `ι ∘ w` in `ℝ³` is of local class `H³` at every point
(`SobInvHloc 3`), and `u` a smooth map with `w(y)` in the open hemisphere of `u(y)`
(`GWMemoir.P1GlGl6`).  Then the section `η = ex_u⁻¹ ∘ w` of `u*TS²` lies in
`H^{3,δ₀}(S², u*TS²)` for every atlas of `u` whose discs lie in the charts:

* **`p1g7_disc`**: every disc representative `β · e_k*(Γ_i η ∘ discPt)` lies in `H^{3,δ}`; in the
  chart `ψ` of `S²` at `u(zᵢ)` it is `β · e_k*(p1g6T (ψ ∘ u, ι ∘ w))`, a smooth function of a pair
  of local class `H³` (`nodeQH_sobInvAt_comp`), localized by `gwIsoIL_good`;
* `p1g7Blocks`, **`p1g7_isRep`**, **`p1g7_mem`**: the blocks represent `η` and lie in the
  section space (`sphere3` has no nodes, so no neck blocks).

## The representation

* **`p1g7_rep_of_sobInv`**: a stable map `α` with a domain isomorphism `φ : dom α ≅ sphere3`
  whose map read on `sphere3`, `w = α.u ∘ φ⁻¹`, has `ι ∘ w` of local class `H³` at every point,
  is represented (`p1ggcRep`) in the model at some smooth centre `C`, with any prescribed
  weights `δ`.

The hypothesis is met by the glued maps of the gluing charts through their local form
(`GWMemoir.P1GlGl8`: `p1g8_sobInvHloc_of_local`, `p1g8_rep_of_local`, and the witness
`p1g8_rep_id` for `(sphere3, id)`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The disc blocks of `η = ex_u⁻¹ ∘ w` -/

section Blocks

variable {u w : S2 → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  (hh : ∀ y, w y ∈ ncM_hemi (u y)) (hws : ∀ y, SobInvHloc 3 (fun y => (w y : E3)) y)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A)

/-- The pair `v ↦ (ψ_Z(u(e⁻¹ v)), ι w(e⁻¹ v))` read in the chart `e` of `S²` at `c`. -/
def p1g7G (u w : S2 → S2) (c Z : S2) (v : E2) : E2 × E3 :=
  (extChartAt 𝓘(ℝ, E2) Z (u ((extChartAt 𝓘(ℝ, E2) c).symm v)),
    ((w ((extChartAt 𝓘(ℝ, E2) c).symm v) : S2) : E3))

lemma p1g7_continuous_symm (c : S2) : Continuous (extChartAt 𝓘(ℝ, E2) c).symm := by
  have := continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) c
  rw [S2_target] at this
  exact continuousOn_univ.1 this

include hu hws in
/-- **The pair is of local class `H³`** at every `v` whose point lies in the chart at `Z`. -/
theorem p1g7_sobInvAt_G (c Z : S2) {v : E2}
    (hv : u ((extChartAt 𝓘(ℝ, E2) c).symm v) ∈ (extChartAt 𝓘(ℝ, E2) Z).source) :
    SobInvAt sobInv_LE2 3 (p1g7G u w c Z) v := by
  set e := extChartAt 𝓘(ℝ, E2) c with he
  -- the first component is smooth near `v`
  set U : Set E2 := e.symm ⁻¹' (u ⁻¹' (extChartAt 𝓘(ℝ, E2) Z).source) with hU
  have hUo : IsOpen U :=
    ((isOpen_extChartAt_source Z).preimage hu.continuous).preimage (p1g7_continuous_symm c)
  have hT : ∀ v' ∈ U, ContDiffAt ℝ ∞
      (fun v' : E2 => extChartAt 𝓘(ℝ, E2) Z (u (e.symm v'))) v' := by
    intro v' hv'
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ e.symm v' :=
      (contMDiffOn_extChartAt_symm (n := ∞) c).contMDiffAt
        ((isOpen_extChartAt_target c).mem_nhds (by rw [S2_target]; trivial))
    have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) Z) (u (e.symm v')) :=
      contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hv')
    exact ((h2.comp _ (hu _)).comp v' h1).contDiffAt
  have hA1 : SobInvAt sobInv_LE2 3
      (fun v' : E2 => extChartAt 𝓘(ℝ, E2) Z (u (e.symm v'))) v :=
    nodeQH_sobInvAt_comp (le_refl 3) (p1sr_sobInvAt_id v) hUo hv hT
  -- the second component, from the local class of `ι ∘ w` at `e⁻¹ v`
  have hφ : ∀ x ∈ (chartAt E2 c).source,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c) x := fun x hx =>
    (contMDiffOn_chart (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_source.mem_nhds hx)
  have hφs : ∀ w' ∈ (chartAt E2 c).target,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c).symm w' := fun w' hw' =>
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_target.mem_nhds hw')
  have hvt : v ∈ e.target := by rw [he, S2_target]; trivial
  have hy : e.symm v ∈ (chartAt E2 c).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, E2))]; exact e.map_target hvt
  have hA2 := (sobInvHloc_iff_chart sobInv_LE2 (chartAt E2 c) hφ hφs hy
    (fun y : S2 => ((w y : S2) : E3))).1 (hws _)
  rw [gwIsoU_chart_coe, gwIsoU_chart_symm_coe, e.right_inv hvt] at hA2
  have h1 := p1sr_sobInvAt_clm hA1 (ContinuousLinearMap.inl ℝ E2 E3)
  have h2 := p1sr_sobInvAt_clm hA2 (ContinuousLinearMap.inr ℝ E2 E3)
  refine (h1.add h2).congr (Eventually.of_forall fun v' => ?_)
  simp [p1g7G, he]

/-- The reading of the disc representative: `β(p) e_k*(p1g6T Z (G(pl p)))`. -/
def p1g7F (u w : S2 → S2) (c Z : S2) (ε : ℝ) (k : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) : ℝ :=
  discCut p * crdL k (p1g6T Z (p1g7G u w c Z
    (sobInv_pl sobInv_LE2 (extChartAt 𝓘(ℝ, E2) c c) ε p)))

include hh hA in
/-- **The disc representative is the reading `p1g7F`.** -/
theorem p1g7_discRep_eq (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) :
    discRep A i k (p1g6Eta u w) = p1g7F u w (A.center i) (u (A.center i)) (A.ε i) k := by
  funext p
  by_cases hp : p ∈ KP
  · have hq := hA i p hp
    simp only [discRep, p1g7F, p1g7G, p1g6Eta, crdL_apply]
    congr 2
    exact p1g6T_eq hq (hh _)
  · have hp' : p ∉ closedDisc := fun h => hp (closedDisc_sub_KP h)
    simp only [discRep, p1g7F, discCut_eq_zero hp', zero_mul]

include hu hh hws hA in
/-- **The disc representatives of `η = ex_u⁻¹ ∘ w` lie in `H^{3,δ}`.** -/
theorem p1g7_disc (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ v : H 3 hδ, (H.val v : ℝ × ℝ → ℝ) =ᵐ[cyl] discRep A i k (p1g6Eta u w) := by
  set c := A.center i
  set Z := u c
  set ε := A.ε i
  set z := extChartAt 𝓘(ℝ, E2) c c
  have hε : ε ≠ 0 := (A.ε_pos i).ne'
  have hF : ∀ p ∈ closedDisc, SobInvAt saGL 3 (p1g7F u w c Z ε k) p := by
    intro p hp
    set v := sobInv_pl sobInv_LE2 z ε p
    have hv : u ((extChartAt 𝓘(ℝ, E2) c).symm v) ∈ (extChartAt 𝓘(ℝ, E2) Z).source :=
      hA i p (closedDisc_sub_KP hp)
    have hG := p1g7_sobInvAt_G hu hws c Z hv
    have hin : inner ℝ (s2Inc Z (p1g7G u w c Z v).1) (p1g7G u w c Z v).2 ≠ 0 :=
      p1g6_inner_chart hv (hh _)
    set O : Set (E2 × E3) := {xW | inner ℝ (s2Inc Z xW.1) xW.2 ≠ 0} with hO
    have hOo : IsOpen O :=
      isOpen_ne_fun (((contDiff_s2Inc Z).continuous.comp continuous_fst).inner continuous_snd)
        continuous_const
    have hT := nodeQH_sobInvAt_comp (le_refl 3) hG hOo hin
      (fun xW hxW => contDiffAt_p1g6T Z hxW)
    have hK := p1sr_sobInvAt_clm hT (crdL k)
    have hS := hK.comp (L₁ := saGL) (ψ := sobInv_pl sobInv_LE2 z ε)
      (φ := sobInv_plInv sobInv_LE2 z ε) rfl
      (Eventually.of_forall fun q => ⟨(sobInv_contDiff_pl sobInv_LE2 z ε).contDiffAt,
        sobInv_plInv_pl sobInv_LE2 z hε q,
        (sobInv_contDiff_plInv sobInv_LE2 z ε).differentiable (by simp) _⟩)
    refine (hS.smul (h := discCut)
      (Eventually.of_forall fun _ => contDiff_discCut.contDiffAt)).congr
      (Eventually.of_forall fun q => rfl)
  obtain ⟨v, hv⟩ := gwIsoIL_good (k := 3) isCompact_closedDisc closedDisc_sub
    (fun x hx => by simp only [p1g7F, discCut_eq_zero hx, zero_mul]) hF hδ
  exact ⟨v, hv.trans (EventuallyEq.of_eq (p1g7_discRep_eq hh hA i k).symm)⟩

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The blocks of `η = ex_u⁻¹ ∘ w`.** -/
def p1g7Blocks : (blocks A δ h0 hmono) 0 :=
  (fun ik => (p1g7_disc hu hh hws hA ik.1 ik.2 (Neck.δ_nonneg δ h0 hmono 0)).choose,
    fun jk => ((isEmpty_neck_of_nodes_empty rfl A).false jk.1).elim)

/-- **The blocks represent `η`.** -/
theorem p1g7_isRep :
    IsRep (A := A) (p1g6Eta u w) (p1g7Blocks hu hh hws hA δ h0 hmono) :=
  ⟨fun i k => (p1g7_disc hu hh hws hA i k (Neck.δ_nonneg δ h0 hmono 0)).choose_spec,
    fun j => ((isEmpty_neck_of_nodes_empty rfl A).false j).elim⟩

include hws in
/-- `ι ∘ w` continuous gives `w` continuous. -/
lemma p1g7_continuous_w : Continuous w := by
  have hc : Continuous fun y => ((w y : S2) : E3) :=
    continuous_iff_continuousAt.2 fun y => (hws y).continuousAt
  exact continuous_induced_rng.2 hc

/-- **The blocks lie in the section space.** -/
theorem p1g7_mem :
    p1g7Blocks hu hh hws hA δ h0 hmono ∈ sectionSpace A δ h0 hmono :=
  Submodule.le_topologicalClosure _ ⟨p1g6Eta u w,
    p1g6_isContSection hu.continuous (p1g7_continuous_w hws) hh,
    fun _ _ h => absurd h (notMem_empty _), p1g7_isRep hu hh hws hA δ h0 hmono⟩

end Blocks

/-! ## 2. The representation at a smooth centre -/

section Rep

variable {d : ℝ}

/-- **A stable map on `sphere3` whose map is of local class `H³` in `ℝ³` is represented at a
smooth centre**: given `φ : dom α ≅ sphere3` and `w` with `w ∘ φ = α.u`, `ι ∘ w` of local class
`H³` at every point, for every choice of weights `δ` there are a smooth centre `C` with these
weights, a radius `R` and a point `z` of the ball model with `p1ggcRep C R α z`. -/
theorem p1g7_rep_of_sobInv {α : StableMap omS2 3 3 d} (φ : α.dom.Iso sphere3) {w : S2 → S2}
    (hw : ∀ x, w (φ.φ x) = α.u x) (hws : ∀ y, SobInvHloc 3 (fun y => (w y : E3)) y)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ∃ (C : P1ggCentre) (R : ℝ) (z : p1ggcO C.W R), C.δ = δ ∧ p1ggcRep C R α z := by
  obtain ⟨u, hu, hh⟩ := p1g6_exists_smooth_hemi (p1g7_continuous_w hws)
  set C := p1ggcAt hu δ h0 hmono with hC
  have hv := p1g7_mem hu hh hws C.hA δ h0 hmono
  set x : C.W 0 := ⟨p1g7Blocks hu hh hws C.hA δ h0 hmono, hv⟩ with hx
  have hxR : x ∈ ball (0 : C.W 0) (‖x‖ + 1) := by
    rw [mem_ball_zero_iff]; linarith
  refine ⟨C, ‖x‖ + 1, ULift.up ⟨x, hxR⟩, rfl, ?_⟩
  have hc := p1g6_isContSection hu.continuous (p1g7_continuous_w hws) hh
  have hr := p1g7_isRep hu hh hws C.hA δ h0 hmono
  refine ⟨⟨p1g6Eta u w, hc, hr⟩, φ, fun η hc' hr' y => ?_⟩
  have e : η = p1g6Eta u w := p1n_rep_unique δ h0 hmono hu.continuous C.A hc' hr' hc hr
  rw [e]
  exact (p1g6_ex_eta hh (φ.φ y)).trans (hw y)

end Rep

end GWMemoir
