import GWMemoir.P1Hi3
import GWMemoir.P1Hi6
import GWMemoir.NTTreeSB

/-!
# Smooth sections along the centre of a nodal chart, and the base section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.5 and Definition 3.9: the
centre of a chart is a smooth map, for which every level `H^{3+m,δ_m}` applies.  For a nodal surface
`X`, a smooth map `u₀ : X → S²` with the value `e₂` at the nodal points and a section atlas along
`u₀`:

* `p1kj_read_at`: the readings of a smooth section in the charts of `S²`;
* **`p1kj_smooth_rep`**: a section along `u₀` which is smooth, also at the nodal points, is
  represented by a smooth point of the blocks, for weights `δ_m < 2π`;
* **`p1kj_base`**: let `w : X → S²` be smooth, with values in the image of `ex_{u₀}` and matching at
  the nodes.  There is a smooth section `e` along `u₀`, represented by a smooth point of the blocks
  of norm `< ε`, zero on a given compact set off the nodal points, such that
  `φ(ex_{u₀}(e)) = φ(w) - κ` near the two points of a node, `κ` a constant of the node.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {m : ℕ} {X : NodalSurface m} {u₀ : X.S → S2}

local notation "Γ" => tangentCoordChange 𝓘(ℝ, E2)
local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The readings of a smooth section -/

/-- A section along `u₀` which is smooth as a map to `TS²`, on the whole surface. -/
def P1kjSm (u₀ : X.S → S2) (ξ : Section E2 X) : Prop :=
  ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent ∞ fun y => (⟨u₀ y, ξ y⟩ : TangentBundle 𝓘(ℝ, E2) S2)

/-- **The reading in the chart at `Z`** is smooth. -/
lemma p1kj_read_at (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₀) {ξ : Section E2 X} (hξ : P1kjSm u₀ ξ)
    {Z : S2} {y₀ : X.S} (hZ : u₀ y₀ ∈ (extChartAt 𝓘(ℝ, E2) Z).source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y => Γ (u₀ y) Z (u₀ y) (ξ y)) y₀ := by
  have h1 := p1hi_tot_read (hξ y₀)
  have hZ' : u₀ y₀ ∈ (chartAt E2 Z).source := by rwa [extChartAt_source] at hZ
  have h2 := (s2_contMDiffAt_tcc (mem_chart_source E2 (u₀ y₀)) hZ').comp y₀ (hu y₀)
  refine (h2.clm_apply h1).congr_of_eventuallyEq ?_
  filter_upwards [hu.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) Z).mem_nhds hZ),
    hu.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (u₀ y₀)).mem_nhds (mem_extChartAt_source _))]
    with y hy hy'
  exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hy'⟩, hy⟩).symm

lemma p1kj_sm_cont {ξ : Section E2 X} (hξ : P1kjSm u₀ ξ) : IsContSection u₀ ξ := fun y =>
  (p1hi_tot_read (hξ y)).continuousAt

lemma P1kjSm.sub (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₀) {ξ ζ : Section E2 X} (hξ : P1kjSm u₀ ξ)
    (hζ : P1kjSm u₀ ζ) : P1kjSm u₀ fun y => ξ y - ζ y := fun y => by
  refine p1hi_tot le_rfl hu (Z := u₀ y) (mem_extChartAt_source _) ?_
  refine ((p1hi_tot_read (hξ y)).sub (p1hi_tot_read (hζ y))).congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_)
  exact map_sub _ _ _

/-! ## 2. Smooth sections are smooth points -/

section Rep

variable {A : SectionAtlas (E := E2) X u₀} (hA : P1hiAt A) (hF : P1hiCap A)
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₀) {ξ : Section E2 X} (hξ : P1kjSm u₀ ξ)

include hA hu hξ in
lemma p1kj_disc_smooth (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (discRep A i k ξ) := by
  refine contMDiff_iff_contDiff.1 (contMDiff_of_tsupport fun p hp => ContDiffAt.contMDiffAt ?_)
  have hp' : p ∈ closedDisc := tsupport_discCut (tsupport_mul_subset_left hp)
  have h1 := p1kj_read_at hu hξ (hA.disc i p (closedDisc_sub_KP hp'))
  have h2 := h1.comp p ((contMDiff_discPt hA.onto (A.center i) (A.ε i)) p)
  exact contDiff_discCut.contDiffAt.mul ((contDiff_crd k).contDiffAt.comp p h2.contDiffAt)

lemma p1kj_disc_supp (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) :
    tsupport (discRep A i k ξ) ⊆ closedDisc :=
  (tsupport_mul_subset_left).trans tsupport_discCut

include hA hF hu hξ in
/-- **The neck representative** is `H ∘ ePol s₀` with `H` smooth, `H(0) = 0`. -/
lemma p1kj_neck_fun (j : Fin A.nn) : ∃ f : ℂ → E2, ContDiff ℝ ∞ f ∧
    ∀ k, neckRep A j k ξ = ntNeckFn f k (A.s0 j) ∘ ePol (A.s0 j) := by
  set r : ℂ → E2 := fun w => Γ (u₀ ((A.hol j).symm w)) (u₀ (A.node j)) (u₀ ((A.hol j).symm w))
    (ξ ((A.hol j).symm w)) with hr
  have hs : Continuous (A.hol j).symm := (hF.smooth_symm j).continuous
  have h0 : (A.hol j).symm 0 = A.node j := by
    rw [← (A.isHol j).2.1]; exact (A.hol j).left_inv (A.isHol j).1
  set O : Set ℂ := (fun w => u₀ ((A.hol j).symm w)) ⁻¹'
    (extChartAt 𝓘(ℝ, E2) (u₀ (A.node j))).source with hO
  have hOo : IsOpen O := (isOpen_extChartAt_source _).preimage (hu.continuous.comp hs)
  have hrs : ∀ w ∈ O, ContDiffAt ℝ ∞ r w := fun w hw =>
    ((p1kj_read_at hu hξ hw).comp w (hF.smooth_symm j w)).contDiffAt
  set K : Set ℂ := closedBall 0 (Real.exp (-2 * Real.pi * A.s0 j)) with hK
  have hKO : K ⊆ O := fun w hw => by
    rw [hK, mem_closedBall_zero_iff] at hw
    have hwt : w ∈ (A.hol j).target := by rw [hF.target j]; trivial
    have h := p1hi_cap_src hA (j := j) (y := (A.hol j).symm w)
      ⟨(A.hol j).map_target hwt, by rw [(A.hol j).right_inv hwt]; exact hw⟩
    change u₀ ((A.hol j).symm w) ∈ (extChartAt 𝓘(ℝ, E2) (u₀ (A.node j))).source
    rw [hA.node2 j]; exact h
  obtain ⟨χ, hχs, hχ0, hχ1⟩ : ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ w ∉ O, ∀ᶠ z in 𝓝 w, χ z = 0) ∧
      ∀ w ∈ K, χ w = 1 := by
    have hKc : IsCompact K := isCompact_closedBall _ _
    obtain ⟨V, hVo, hKV, hVO⟩ := normal_exists_closure_subset hKc.isClosed hOo hKO
    obtain ⟨χ, h1, h2, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℂ)
      (s := Vᶜ) (t := K) hVo.isClosed_compl hKc.isClosed
      (disjoint_left.2 fun w hw hw' => hw (hKV hw'))
    refine ⟨χ, contMDiff_iff_contDiff.1 χ.contMDiff, fun w hw => ?_, fun w hw => h2 hw⟩
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => hw (hVO h)] with z hz
    exact h1 fun h => hz (subset_closure h)
  refine ⟨fun w => χ w • r w, contDiff_iff_contDiffAt.2 fun w => ?_, fun k => funext fun p => ?_⟩
  · by_cases hw : w ∈ O
    · exact hχs.contDiffAt.smul (hrs w hw)
    · refine (contDiffAt_const (c := (0 : E2))).congr_of_eventuallyEq ?_
      filter_upwards [hχ0 w hw] with z hz
      rw [hz, zero_smul]
  · have hrz : r 0 = ξ (A.node j) := by
      rw [hr]; simp only [h0]
      exact tangentCoordChange_self (mem_extChartAt_source _)
    have h0K : (0 : ℂ) ∈ K := mem_closedBall_self (Real.exp_pos _).le
    have e2 : χ 0 • r 0 = ξ (A.node j) := by rw [hχ1 0 h0K, one_smul, hrz]
    change neckRep A j k ξ p = cutW (A.s0 j) (ePol (A.s0 j) p) *
      (crd k (χ (ePol (A.s0 j) p) • r (ePol (A.s0 j) p)) - crd k (χ 0 • r 0))
    rw [cutW_ePol, e2]
    by_cases hp : p.1 ≤ 0
    · simp only [neckRep, Real.smoothTransition.zero_of_nonpos hp, zero_mul]
    · have hpK : ePol (A.s0 j) p ∈ K := by
        rw [hK, mem_closedBall_zero_iff, norm_ePol, Real.exp_le_exp]
        nlinarith [Real.pi_pos, not_le.1 hp]
      rw [hχ1 _ hpK, one_smul]
      rfl

variable {δ : ℕ → ℝ} (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The neck components of the inclusion of the levels. -/
lemma p1kj_neck_toBase (n : ℕ) (w : (blocks A δ h0 hmono) n)
    (jk : Fin A.nn × Fin (Module.finrank ℝ E2)) :
    ((blocks A δ h0 hmono).toBase n w).2 jk =
      ((w.2 jk).1, (Neck.scCyl δ h0 hmono).toBase n (w.2 jk).2) := by
  have e1 := ScBanach.prod_toBase
    (finPiSc fun _ : Fin A.nd × Fin (Module.finrank ℝ E2) => Neck.scCyl δ h0 hmono)
    (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E2) => Neck.scCylC δ h0 hmono) n w
  have e2 := finPiScale_toBase
    (fun _ : Fin A.nn × Fin (Module.finrank ℝ E2) => (Neck.scCylC δ h0 hmono).toScScale) n w.2
  have e3 : ((blocks A δ h0 hmono).toBase n w).2 jk =
      (Neck.scCylC δ h0 hmono).toBase n (w.2 jk) := by
    change (((finPiSc _).prod (finPiSc _)).toBase n w).2 jk = _
    rw [e1]
    exact congrFun e2 jk
  rw [e3]
  refine (ScBanach.prod_toBase (ScBanach.const ℝ) (Neck.scCyl δ h0 hmono) n (w.2 jk)).trans ?_
  rw [ScBanach.const_toBase]

include hA hF hu hξ in
/-- **A smooth section is represented by a smooth point of the blocks**, for `δ_m < 2π`. -/
theorem p1kj_smooth_rep (hδ : ∀ n, δ n < 2 * Real.pi) : ∃ v : (blocks A δ h0 hmono) 0,
    IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) ξ v ∧
      ∀ n, ∃ w : (blocks A δ h0 hmono) n, (blocks A δ h0 hmono).toBase n w = v := by
  choose f hf hfn using fun j => p1kj_neck_fun hA hF hu hξ j
  have hcls := fun (jk : Fin A.nn × Fin (Module.finrank ℝ E2)) =>
    ntNeckCls_neckFn (hf jk.1) jk.2 (A.s0 jk.1)
  set B : ∀ n, (blocks A δ h0 hmono) n := fun n =>
    (fun ik => toHdisc (p1kj_disc_smooth hA hu hξ ik.1 ik.2) (p1kj_disc_supp ik.1 ik.2) (3 + n)
        (Neck.δ_nonneg δ h0 hmono n),
      fun jk => (crd jk.2 (ξ (A.node jk.1)),
        (⟨(memLp_comp_ePol (hcls jk)).toLp _, mem_Hsub_toLp _ (memLp_comp_ePol (hcls jk))
          (memH_comp_ePol (hcls jk) (3 + n) (hδ n))⟩ : Hsub _ _))) with hB
  refine ⟨B 0, ⟨fun i k => val_toHdisc (p1kj_disc_smooth hA hu hξ i k) (p1kj_disc_supp i k) _ _, fun j k => ⟨rfl, ?_⟩⟩, fun n => ⟨B n, ?_⟩⟩
  · have h1 := (memLp_comp_ePol (hcls (j, k))).coeFn_toLp
    rw [hfn j k]; exact h1
  · refine Prod.ext (funext fun ik => ?_) (funext fun jk => ?_)
    · apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
      exact (val_blocks_toBase n _ ik).trans (val_toHdisc_eq (k := 3 + n)
        (hd := Neck.δ_nonneg δ h0 hmono n) (l := 3 + 0) (he := Neck.δ_nonneg δ h0 hmono 0)
          (p1kj_disc_smooth hA hu hξ ik.1 ik.2) (p1kj_disc_supp ik.1 ik.2))
    · rw [p1kj_neck_toBase]
      refine Prod.ext rfl (valCLM_injective ?_)
      exact Neck.val_toBase δ h0 hmono n _

end Rep

/-! ## 3. The base section -/

section Base

variable {A : SectionAtlas (E := E2) X u₀} (hA : P1hiAt A) (hF : P1hiCap A)
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₀) {δ : ℕ → ℝ} (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The section `ex_{u₀}⁻¹(w)` of a smooth map is smooth. -/
lemma p1kj_sec_smooth (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₀) {w : X.S → S2}
    (hw : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ w)
    (hwi : ∀ y, w y ∈ p1NLocImg (u₀ y)) : P1kjSm u₀ (p1hiSec u₀ w) := fun y => by
  have hs : y ∈ u₀ ⁻¹' (extChartAt 𝓘(ℝ, E2) (u₀ y)).source := mem_extChartAt_source _
  refine p1hi_tot le_rfl hu (Z := u₀ y) hs ?_
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3 × E3) ∞ (fun z => ((u₀ z : E3), (w z : E3))) y :=
    (((contMDiff_coe_sphere (m := ∞) (n := 2)).comp hu) y).prodMk_space
      (((contMDiff_coe_sphere (m := ∞) (n := 2)).comp hw) y)
  have h2 := ContMDiffAt.comp (g := p1hiR (u₀ y)) y
    (p1hiR_smooth (p1hi_mem_dm hs (hwi y))).contMDiffAt h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hu.continuous.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (u₀ y)).mem_nhds hs)] with z hz
  exact p1hi_read hz (hwi z)

include hA hu in
/-- A flat section is smooth, also at the nodal points. -/
lemma p1kj_flat_sm {ζ : Section E2 X} (h : P1hiFlat X u₀ ζ)
    (hn : ∀ p ∈ X.nodes, ∀ z ∈ p, u₀ z = pt 2) : P1kjSm u₀ ζ ∧
      ∀ p ∈ X.nodes, ∃ κ : E2, ∀ z ∈ p, ∀ᶠ y in 𝓝 z, Γ (u₀ y) (pt 2) (u₀ y) (ζ y) = κ := by
  have key : ∀ p ∈ X.nodes, ∃ κ : E2, ∀ z ∈ p, ∀ᶠ y in 𝓝 z, Γ (u₀ y) (pt 2) (u₀ y) (ζ y) = κ := by
    intro p hp
    obtain ⟨c, w, hcw⟩ := h.flat p hp
    refine ⟨ContinuousLinearMap.adjoint (chartV (pt 2)) w, fun z hz => ?_⟩
    have hs : u₀ z ∈ (φ₂).source := by rw [hn p hp z hz]; exact mem_extChartAt_source _
    have hcz : c = ((pt 2 : S2) : E3) := by
      rw [← (hcw z hz).self_of_nhds.1, hn p hp z hz]
      exact p1lCen_eq_pt (by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (pt 2 : S2)]; norm_num)
    filter_upwards [hcw z hz, hu.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2)).mem_nhds hs)] with y ⟨h1, h2⟩ h3
    rw [p1hiW, h1, hcz, p1lT_eq_chartV (pt 2) h3] at h2
    rw [← h2, p1hi_adj]
  refine ⟨fun y => ?_, key⟩
  by_cases hy : y ∈ X.nodalPts
  · obtain ⟨p, hp, hyp⟩ := hy
    obtain ⟨κ, hκ⟩ := key p hp
    refine p1hi_tot le_rfl hu (Z := pt 2) (by rw [hn p hp y hyp]; exact mem_extChartAt_source _) ?_
    exact contMDiffAt_const.congr_of_eventuallyEq (hκ y hyp)
  · exact h.smooth y hy

include hA hF hu in
/-- **The base section.** -/
theorem p1kj_base (hδ : ∀ n, δ n < 2 * Real.pi) (hn : ∀ p ∈ X.nodes, ∀ z ∈ p, u₀ z = pt 2)
    {w : X.S → S2} (hw : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ w) (hwi : ∀ y, w y ∈ p1NLocImg (u₀ y))
    (hwm : ∀ x y, s(x, y) ∈ X.nodes → w x = w y) {K : Set X.S} (hK : IsCompact K)
    (hKn : ∀ j, A.node j ∉ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : Section E2 X) (v : (blocks A δ h0 hmono) 0), P1kjSm u₀ e ∧ IsMatchingSection X e ∧
      IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) e v ∧
      (∀ n, ∃ w : (blocks A δ h0 hmono) n, (blocks A δ h0 hmono).toBase n w = v) ∧ ‖v‖ < ε ∧
      (∀ y ∈ K, e y = 0) ∧
      ∀ p ∈ X.nodes, ∃ κ : E2, ∀ z ∈ p, ∀ᶠ y in 𝓝 z,
        φ₂ (p1NLoc.ex ⟨u₀ y, e y⟩) = φ₂ (w y) - κ := by
  have hu0 : ∀ x y, s(x, y) ∈ X.nodes → u₀ x = u₀ y := fun x y h =>
    (hn _ h x (Sym2.mem_mk_left _ _)).trans (hn _ h y (Sym2.mem_mk_right _ _)).symm
  set ξ := p1hiSec u₀ w with hξd
  have hξ : P1kjSm u₀ ξ := p1kj_sec_smooth hu hw hwi
  have hξm : IsMatchingSection X ξ := p1hi_sec_matching hu0 hwm
  obtain ⟨v, hrv, hv⟩ := p1kj_smooth_rep hA hF hu hξ h0 hmono hδ
  obtain ⟨ζ, v', hf, hc', hm', hr', hKe, hd⟩ := p1hi_flatten hA hF hu (p1kj_sm_cont hξ) hξm hrv hv
    hK hKn hε
  obtain ⟨hζ, hκ⟩ := p1kj_flat_sm hA hu hf hn
  have he : P1kjSm u₀ fun y => ξ y - ζ y := hξ.sub hu hζ
  obtain ⟨v₁, hr₁, hv₁⟩ := p1kj_smooth_rep hA hF hu he h0 hmono hδ
  have hrs : IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (fun y => ξ y - ζ y) (v - v') := by
    have h1 := hrv.add (hr'.smul (-1))
    have e1 : (ξ + (-1 : ℝ) • ζ : Section E2 X) = fun y => ξ y - ζ y := funext fun y => by
      change ξ y + (-1 : ℝ) • ζ y = _
      rw [neg_one_smul, sub_eq_add_neg]
    have e2 : v + (-1 : ℝ) • v' = v - v' := by rw [neg_one_smul, sub_eq_add_neg]
    rwa [e1, e2] at h1
  have hvv : v₁ = v - v' := Prod.ext
    (funext fun ik => H_ext_ae ((hr₁.1 ik.1 ik.2).trans (hrs.1 ik.1 ik.2).symm))
    (funext fun jk => Prod.ext ((hr₁.2 jk.1 jk.2).1.trans (hrs.2 jk.1 jk.2).1.symm)
      (H_ext_ae (((hr₁.2 jk.1 jk.2).2).trans ((hrs.2 jk.1 jk.2).2).symm)))
  refine ⟨_, v₁, he, fun x y hxy => ?_, hr₁, hv₁, by rw [hvv]; exact hd, fun y hy => ?_,
    fun p hp => ?_⟩
  · change ξ x - ζ x = ξ y - ζ y
    rw [hξm x y hxy, hm' x y hxy]
  · rw [hKe y hy]; exact sub_self _
  · obtain ⟨κ, hκ⟩ := hκ p hp
    refine ⟨κ, fun z hz => ?_⟩
    have hs : u₀ z ∈ (φ₂).source := by rw [hn p hp z hz]; exact mem_extChartAt_source _
    have h5 : ContinuousAt (fun y => inner ℝ ((u₀ y : S2) : E3) ((pt 2 : S2) : E3)) z :=
      ((continuous_subtype_val.comp hu.continuous).inner continuous_const).continuousAt
    have h6 : (1 / 2 : ℝ) < inner ℝ ((u₀ z : S2) : E3) ((pt 2 : S2) : E3) := by
      rw [hn p hp z hz, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (pt 2 : S2)]; norm_num
    filter_upwards [hκ z hz, h5.eventually (lt_mem_nhds h6),
      hu.continuous.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2)).mem_nhds hs)] with y h1 h2 h3
    have hc := p1lCen_eq_pt h2.le
    have h4 : Γ (u₀ y) (pt 2) (u₀ y) (ξ y) = φ₂ (w y) - φ₂ (u₀ y) := p1hi_read_affine h3 hc (hwi y)
    have h7 : Γ (u₀ y) (pt 2) (u₀ y) (ξ y - ζ y) = φ₂ (w y) - φ₂ (u₀ y) - κ := by
      rw [map_sub, h4, h1]
    rw [p1NLoc_chart h3 hc, (φ₂).right_inv (by rw [S2_target]; trivial), h7]
    abel

end Base

end GWMemoir
