import GWMemoir.P1Kt3
import GWMemoir.P1Hh4
import GWMemoir.P1Hg4
import GWMemoir.LinearModelFredholm

/-!
# The levels of the charts and the class of the maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.1 (p. 3),
Theorem 1.7 (the `m`-th level) and §3.1 (p. 66), for `Q = S²`.

The model of a chart is a retract in an sc-Banach space `E`; its point `x` is on level `m` if and
only if `x` lies in `E_m`.  In terms of the map of the point this is the class `(3+m, δ_m)`:

* **`p1kt_sm_level`**: for the charts of the smooth stratum, `z ↦ ex(u, η_z)`;
* **`p1kt_nt_level`**: for the section space `E_c` at a standard centre `c` on a tree of spheres,
  `x ↦ A · ex_c(η_x)`, `A` a twist;
* **`p1kt_two_level`**: for the section space `E_{u₀}` on two spheres, `x ↦ A · ex_{u₀}(η_x)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {K : ℕ} (hK : 3 ≤ K)

/-! ## 1. The local addition of the smooth stratum -/

section Sm

/-- The local addition of the smooth stratum read in the chart at `Z`, as a map to `ℝ³`. -/
def p1ktPhi (Z : S2) (wc : E2 × E2) : E3 :=
  ‖s2Inc Z wc.1 + fderiv ℝ (s2Inc Z) wc.1 wc.2‖⁻¹ • (s2Inc Z wc.1 + fderiv ℝ (s2Inc Z) wc.1 wc.2)

lemma p1ktPhi_ne (Z : S2) (wc : E2 × E2) :
    s2Inc Z wc.1 + fderiv ℝ (s2Inc Z) wc.1 wc.2 ≠ 0 := by
  rw [fderiv_s2Inc]
  exact ncM_lift_ne_zero ((extChartAt 𝓘(ℝ, E2) Z).symm wc.1) _

theorem contDiff_p1ktPhi (Z : S2) : ContDiff ℝ ∞ (p1ktPhi Z) := by
  have h1 : ContDiff ℝ ∞ fun wc : E2 × E2 => s2Inc Z wc.1 + fderiv ℝ (s2Inc Z) wc.1 wc.2 :=
    ((contDiff_s2Inc Z).comp contDiff_fst).add
      ((((contDiff_s2Inc Z).fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply
        contDiff_snd)
  exact ((h1.norm ℝ (p1ktPhi_ne Z)).inv fun wc => norm_ne_zero_iff.2 (p1ktPhi_ne Z wc)).smul h1

/-- `ex(q, v)` in the chart at `Z`. -/
lemma p1ktPhi_ex {Z q : S2} (hq : q ∈ (extChartAt 𝓘(ℝ, E2) Z).source) (v : E2) :
    ((ncM_localAddition.ex ⟨q, v⟩ : S2) : E3) =
      p1ktPhi Z (extChartAt 𝓘(ℝ, E2) Z q, tangentCoordChange 𝓘(ℝ, E2) q Z q v) := by
  have e1 : s2Inc Z (extChartAt 𝓘(ℝ, E2) Z q) = q :=
    congrArg Subtype.val ((extChartAt 𝓘(ℝ, E2) Z).left_inv hq)
  have e2 : fderiv ℝ (s2Inc Z) (extChartAt 𝓘(ℝ, E2) Z q)
      (tangentCoordChange 𝓘(ℝ, E2) q Z q v) = incD q v := by
    rw [fderiv_s2Inc, ContinuousLinearMap.comp_apply, (extChartAt 𝓘(ℝ, E2) Z).left_inv hq,
      s2_tcc_inv Z q hq]
  rw [p1ktPhi, e1, e2]
  exact ncM_ex_coe q v

/-- The inverse of the local addition of the smooth stratum, read in the chart at `Z`. -/
def p1ktR (Z : S2) (p : E3 × E3) : E2 :=
  fderiv ℝ (lbF Z) p.1 ((inner ℝ p.1 p.2)⁻¹ • p.2 - p.1)

/-- Where the reading `p1ktR` is smooth. -/
def p1ktDm (Z : S2) : Set (E3 × E3) := {p | p.1 ∈ lbO Z ∧ inner ℝ p.1 p.2 ≠ 0}

lemma isOpen_p1ktDm (Z : S2) : IsOpen (p1ktDm Z) :=
  ((isOpen_lbO Z).preimage continuous_fst).inter
    (isOpen_ne_fun (continuous_fst.inner continuous_snd) continuous_const)

theorem p1ktR_smooth {Z : S2} {p₀ : E3 × E3} (h : p₀ ∈ p1ktDm Z) : ContDiffAt ℝ ∞ (p1ktR Z) p₀ := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (lbF Z)) p₀.1 :=
    ((contDiffOn_lbF Z).fderiv_of_isOpen (isOpen_lbO Z) (m := ∞) (by simp)).contDiffAt
      ((isOpen_lbO Z).mem_nhds h.1)
  have h2 : ContDiffAt ℝ ∞ (fun p : E3 × E3 => inner ℝ p.1 p.2) p₀ :=
    contDiffAt_fst.inner ℝ contDiffAt_snd
  exact (h1.comp p₀ contDiffAt_fst).clm_apply
    (((h2.inv h.2).smul contDiffAt_snd).sub contDiffAt_fst)

lemma p1ktR_ex {Z q : S2} (hq : q ∈ (extChartAt 𝓘(ℝ, E2) Z).source) (v : E2) :
    tangentCoordChange 𝓘(ℝ, E2) q Z q v =
      p1ktR Z ((q : E3), ((ncM_localAddition.ex ⟨q, v⟩ : S2) : E3)) := by
  have h1 := lbM_incD Z (extChartAt 𝓘(ℝ, E2) Z q) v
  rw [(extChartAt 𝓘(ℝ, E2) Z).left_inv hq, lbM] at h1
  have e1 : s2Inc Z (extChartAt 𝓘(ℝ, E2) Z q) = q :=
    congrArg Subtype.val ((extChartAt 𝓘(ℝ, E2) Z).left_inv hq)
  rw [e1] at h1
  have h2 := incD_exInv q _ (ncM_ex_mem_hemi q v)
  rw [ncM_exInv_ex] at h2
  rw [← h1, h2]
  rfl

variable {m : ℕ} {X : NodalSurface m} {u₀ : X.S → S2} {A : SectionAtlas (E := E2) X u₀}

/-- **The disc representatives from the local class of the section.** -/
theorem p1kt_discRep_of (hT : ChartsOnto X) {ξ : Section E2 X} {δ : ℝ} (hδ : 0 ≤ δ) (i : Fin A.nd)
    (h : ∀ p ∈ closedDisc, SobInvHloc K (secAt u₀ (A.center i) ξ)
      (X.discPt (A.center i) (A.ε i) p)) (k : Fin (Module.finrank ℝ E2)) :
    P1WiH K δ (discRep A i k ξ) := by
  refine ⟨hδ, gwIsoIL_good (k := K) isCompact_closedDisc closedDisc_sub
    (fun x hx => by simp only [discRep, discCut_eq_zero hx, zero_mul]) (fun p hp => ?_) hδ⟩
  have h2 := gwIsoIR_sobInvAt_clm (p1kt_disc_read hT (A.ε_pos i).ne' (h p hp)) (crdL k)
  exact (h2.smul (h := discCut) (Eventually.of_forall fun _ => contDiff_discCut.contDiffAt)).congr
    (Eventually.of_forall fun q => rfl)

variable (hA : DiscsInCharts A) (hT : ChartsOnto X) (hn : X.nodes = ∅)
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₀) {ξ : Section E2 X} (hc : IsContSection u₀ ξ)
  {w : X.S → S2} (hw : ∀ y, ncM_localAddition.ex ⟨u₀ y, ξ y⟩ = w y) {δ : ℝ} (hδ : 0 ≤ δ)

include hK hA hT hn hu hc hw hδ in
/-- **The class of the map and of the section, for the smooth stratum**: on a surface without
nodes, for a smooth map `u₀` and a continuous section `ξ` along `u₀`, the map `ex(u₀, ξ)` is of class
`H^k_loc` if and only if the representatives of `ξ` lie in `H^{k,δ}(ℝ × S¹)`, `k ≥ 3`. -/
theorem p1kt_sm_iff : P1jcReg X K δ w ↔ P1ktBlk A K δ ξ := by
  have hco : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (Subtype.val : S2 → E3) := contMDiff_coe_sphere (n := 2)
  have hu3 : ∀ x, SobInvHloc K (fun y => (u₀ y : E3)) x := fun x =>
    p1kt_sobInvHloc_of_smooth hK isOpen_univ (mem_univ _) fun y _ => (hco (u₀ y)).comp y (hu y)
  have hnp : ∀ x, x ∉ X.nodalPts := by
    rintro x ⟨p, hp, -⟩
    rw [hn] at hp; exact hp
  have hnn : IsEmpty (Fin A.nn) := ⟨fun j => by
    obtain ⟨q, hq, h⟩ := A.node_nodal j
    exact hnp _ ⟨q, hq, h⟩⟩
  have hAt : P1hiAt A := ⟨hT, hA, fun _ _ _ => hnp _, fun _ _ _ => hnp _, fun j => hnn.elim j⟩
  have hwp : ∀ x, ContinuousAt u₀ x := fun x => hu.continuous.continuousAt
  constructor
  · intro hr
    refine ⟨fun i k => p1kt_discRep_of hT hδ i (fun p hp => ?_) k, fun j => hnn.elim j⟩
    set x := X.discPt (A.center i) (A.ε i) p
    have hx : u₀ x ∈ (extChartAt 𝓘(ℝ, E2) (u₀ (A.center i))).source :=
      hA i p (closedDisc_sub_KP hp)
    have h1 := p1kt_sobInvHloc_pair (hu3 x) (p1kt_hloc_of_isHlocNear hK hr.continuous
      (hr.regular x fun q hq h => hnp x ⟨q, hq, h⟩))
    refine p1kt_sobInvHloc_congr (p1kt_sobInvHloc_smooth_comp hK h1
      (isOpen_p1ktDm (u₀ (A.center i))) (T := p1ktR (u₀ (A.center i))) ⟨p1kt_mem_lbO hx, ?_⟩
      fun y hy => p1ktR_smooth hy) ?_
    · rw [← hw x]
      exact (show 0 < inner ℝ (u₀ x : E3) _ from ncM_ex_mem_hemi _ _).ne'
    · filter_upwards [(hwp x).preimage_mem_nhds
        ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) _).mem_nhds hx)] with y hy
      have h2 := p1ktR_ex hy (ξ y)
      rw [hw y] at h2
      exact h2.symm
  · intro hb
    have hrd : ∀ x Z, u₀ x ∈ (extChartAt 𝓘(ℝ, E2) Z).source → ∀ᶠ y in 𝓝 x,
        p1ktPhi Z (extChartAt 𝓘(ℝ, E2) Z (u₀ y),
          tangentCoordChange 𝓘(ℝ, E2) (u₀ y) Z (u₀ y) (ξ y)) = (w y : E3) := fun x Z hZ => by
      filter_upwards [(hwp x).preimage_mem_nhds
        ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) Z).mem_nhds hZ)] with y hy
      rw [← hw y]
      exact (p1ktPhi_ex hy (ξ y)).symm
    have hwc : Continuous w := continuous_iff_continuousAt.2 fun x => by
      have h1 : ContinuousAt (fun y => p1ktPhi (u₀ x) (extChartAt 𝓘(ℝ, E2) (u₀ x) (u₀ y),
          tangentCoordChange 𝓘(ℝ, E2) (u₀ y) (u₀ x) (u₀ y) (ξ y))) x :=
        ContinuousAt.comp (g := p1ktPhi (u₀ x)) (contDiff_p1ktPhi _).continuous.continuousAt
          ((ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E2) (u₀ x)) (continuousAt_extChartAt _)
            (hwp x)).prodMk (hc x))
      exact Topology.IsInducing.subtypeVal.continuousAt_iff.2
        (h1.congr (hrd x _ (mem_extChartAt_source _)))
    refine ⟨hwc, fun p hp => by rw [hn] at hp; exact hp.elim, fun x _ => ?_⟩
    obtain ⟨Z, hZ, h⟩ := p1kt_blk_at hAt hu.continuous hc hb (hnp x)
    exact p1kt_isHlocNear_of_coe hK hwc.continuousAt (p1kt_sobInvHloc_congr
      (p1kt_sobInvHloc_smooth_comp hK (p1kt_sobInvHloc_pair (p1kt_hloc_chart hK (hu3 x) hZ) h)
        isOpen_univ (mem_univ _) (T := p1ktPhi Z) fun _ _ => (contDiff_p1ktPhi Z).contDiffAt)
      (hrd x Z hZ))

end Sm

/-! ## 2. The levels of the models -/

section Models

/-- **The levels of the M-polyfold of a retract**: `x` is on level `m` if and only if it lies in
`W_m`. -/
theorem p1kt_level_retract {W : ScBanach} {C O : Set (W 0)} (hO : IsScRetract W C O) (o₀ : O)
    (m : ℕ) (x : ULift.{1} O) :
    x ∈ (saUPolyR hO o₀).levelSet m ↔ x.down.1 ∈ range (W.toBase m) :=
  (saUPolyR hO o₀).mem_levelSet_iff (φ := saURetractChart hO o₀)
    ((saUPolyR hO o₀).isChart_of_mem (mem_singleton _)) (mem_univ x)

/-- The levels of `V ⊕ E`, `V` of finite dimension. -/
theorem p1kt_level_parDom {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {E : ScBanach} (m : ℕ) (x : (parDom V E) 0) :
    x ∈ range ((parDom V E).toBase m) ↔ x.2 ∈ range (E.toBase m) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.2, by rw [ScBanach.prod_toBase]⟩
  · rintro ⟨y, hy⟩
    refine ⟨((x.1 : V), y), ?_⟩
    rw [ScBanach.prod_toBase, ScBanach.const_toBase]
    exact Prod.ext rfl hy

/-- **The smooth stratum**: a point `z` of the chart at the smooth centre `C` is on level `m` if and
only if the map `ex(u, η_z)` is of class `(3+m, δ_m)`. -/
theorem p1kt_sm_level (C : P1ggCentre) {R : ℝ} (hR : 0 < R) (m : ℕ) (z : p1ggcO C.W R) :
    z ∈ (p1ggcPoly C.W hR).levelSet m ↔ P1jcReg sphere3 (3 + m) (C.δ m) (p1hsU C z.down.1) := by
  obtain ⟨hc, hr⟩ := p1g20Sec_spec C z.down.1
  refine (p1kt_level_retract _ _ m z).trans
    ((mem_range_toBase_ofSubspace (blocks C.A C.δ C.h0 C.hmono) _ m z.down.1).trans ?_)
  exact (p1kt_lvl_iff m hr).trans (p1kt_sm_iff (Nat.le_add_right 3 m) C.hA sphere3_chartsOnto rfl
    C.hu hc (fun _ => rfl) (Neck.δ_nonneg C.δ C.h0 C.hmono m)).symm

/-- **A tree of spheres**: a point `x` of the section space `E_c` at a standard centre `c` is on level
`m` if and only if the map `A · ex_c(η_x)` is of class `(3+m, δ_m)`, for every twist `A`. -/
theorem p1kt_nt_level {k : ℕ} {T : SphTree k} {c : NTCentre T} (C : NTChart T c)
    (A : P1hdTw T.X) (m : ℕ) (x : (ntEuSc C) 0) :
    x ∈ range ((ntEuSc C).toBase m) ↔
      P1jcReg T.X (3 + m) (C.δ m) (A.act (ntExp c p1NLoc (ntocEta C x))) := by
  have hK : 3 ≤ 3 + m := Nat.le_add_right 3 m
  have h0 : 0 ≤ C.δ m := Neck.δ_nonneg C.δ C.h0 C.hmono m
  obtain ⟨hc, -, hr, -⟩ := ntocEta_spec C x
  rw [mem_range_toBase_ofSubspace, p1kt_act_iff hK h0]
  have hu := p1kt_reg_of_smooth hK (p1kt_atlas_chart C.ntAtlas) c.contMDiff_fold h0 (C.hδ m)
  exact (p1kt_lvl_iff (A := C.ntAtlas) m hr).trans
    (p1kt_blk_iff hK (p1hi_at_tree C) h0 hu hc fun _ => rfl).symm

/-- **Two spheres**: a point `x` of the section space `E_{u₀}` is on level `m` if and only if the map
`A · ex_{u₀}(η_x)` is of class `(3+m, δ_m)`, `δ_m < 2π`, for every twist `A`. -/
theorem p1kt_two_level {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    (hA : IsStdNeck A) (hG : GlueCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    (hD : P1NDense hA δ h0 hmono) (B : P1hdTw twoSpheres) (m : ℕ) (hδ : δ m < 2 * Real.pi)
    (x : (p1NEuSc hA δ h0 hmono hD) 0) :
    x ∈ range ((p1NEuSc hA δ h0 hmono hD).toBase m) ↔
      P1jcReg twoSpheres (3 + m) (δ m) (p1hfMap0 B (p1NEta hA δ h0 hmono hD x)) := by
  have hK : 3 ≤ 3 + m := Nat.le_add_right 3 m
  have h0' : 0 ≤ δ m := Neck.δ_nonneg δ h0 hmono m
  obtain ⟨hc, -, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  rw [mem_range_toBase_ofSubspace, p1hfMap0, p1kt_act_iff hK h0']
  have hu := p1kt_reg_of_smooth hK (p1kt_atlas_chart A) contMDiff_p1NFold h0' hδ
  exact (p1kt_lvl_iff (A := p1NAtlas A hA) m hr).trans
    (p1kt_blk_iff hK (p1hi_at_two hA hG) h0' hu hc fun _ => rfl).symm

end Models

end GWMemoir
