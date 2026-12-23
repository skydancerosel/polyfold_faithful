import GWMemoir.P1Hi2
import GWMemoir.GlueCut
import GWMemoir.P1BunW7

/-!
# Flat sections along a nodal centre are dense

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68, the spaces
`H^{3,δ₀}_c(u₀*TQ)` and `E_{u₀}`) and Theorem 3.13 (the charts centred at smooth maps).

Let `u₀ : S → S²` be a smooth map of a nodal surface with `u₀ = e₂` at the nodal points, and `A` an
atlas for the sections along `u₀` with discs and necks.  A section `ξ` is flat (`P1hiFlat`) when it is
smooth off the nodal points and parallel near them; the twist `A_ξ` of `GWMemoir.P1Hi1` is defined for
flat sections.

* **`p1hi_trunc`**: for `f ∈ H^{k,δ}(ℝ × S¹)` and the cut-offs `χ_σ(s) = χ₀(s - σ)`,
  `χ_σ f → 0` as `σ → ∞`;
* `p1hi_tot`, `p1hi_tot_read`: a section is `C^n` as a map to `TS²` where its reading in a chart is;
* **`p1hi_smooth_sec`**: the section represented by a smooth point of the blocks is `C^∞` off the nodal
  points;
* `p1hiFt σ ξ = ξ - ∑_j χ_j(ξ - ξ(x_j))`: the flattened section, parallel near the nodal points `x_j`
  (`p1hiFt_flat`), with the same values at the `x_j` (`p1hiFt_node`) and on every compact set off the
  nodal points for large `σ` (`p1hi_exists_far`); its blocks converge to those of `ξ`
  (`p1hiFtB_tendsto`, `p1hiFtB_rep`);
* **`p1hi_flatten`**: flat sections approximate the sections of smooth points;
* **`p1hi_dense_two`**, **`p1hi_dense_tree`**: the points of `E_{u₀}` (two spheres) and of `E_c` (trees
  of spheres) with flat sections are dense.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (mulHL)

/-! ## 1. The cut-off far out on a neck -/

section Trunc

/-- The cut-off on the neck is a translate: `χ_σ(s) = χ₀(s - σ)`. -/
lemma p1hi_chiN_shift (σ s : ℝ) : chiN σ s = chiN 0 (s - σ) := by
  have hb := Real.exp_pos (-4 * Real.pi * σ)
  have e1 : Real.exp (-4 * Real.pi * (σ + 1 / 2)) =
      Real.exp (-4 * Real.pi * σ) * Real.exp (-4 * Real.pi * (0 + 1 / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-4 * Real.pi * (σ + 1)) =
      Real.exp (-4 * Real.pi * σ) * Real.exp (-4 * Real.pi * (0 + 1)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-4 * Real.pi * s) =
      Real.exp (-4 * Real.pi * σ) * Real.exp (-4 * Real.pi * (s - σ)) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [chiN, gN]
  rw [e1, e2, e3, ← mul_sub, ← mul_sub, mul_div_mul_left _ _ hb.ne']

/-- `s ↦ χ_σ(s + s₀)`. -/
def p1hiCh (σ s₀ s : ℝ) : ℝ := chiN 0 (s + (s₀ - σ))

lemma p1hiCh_eq (σ s₀ s : ℝ) : p1hiCh σ s₀ s = chiN σ (s + s₀) := by
  rw [p1hi_chiN_shift σ, p1hiCh]; congr 1; ring

lemma p1hi_ch_deriv (σ s₀ : ℝ) (i : ℕ) (s : ℝ) :
    iteratedDeriv i (p1hiCh σ s₀) s = iteratedDeriv i (chiN 0) (s + (s₀ - σ)) :=
  congrFun (iteratedDeriv_comp_add_const i (chiN 0) (s₀ - σ)) s

lemma p1hi_ch_mult (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ σ s₀, ∀ i ≤ k, ∀ s,
    |iteratedDeriv i (p1hiCh σ s₀) s| ≤ M := by
  obtain ⟨M, hM⟩ := (mult_chiN 0 k).bdd
  exact ⟨M, (abs_nonneg _).trans (hM 0 (Nat.zero_le _) 0), fun σ s₀ i hi s => by
    rw [p1hi_ch_deriv]; exact hM i hi _⟩

lemma p1hiMult (σ s₀ : ℝ) (k : ℕ) : Mult k (p1hiCh σ s₀) :=
  ⟨(contDiff_chiN 0).comp (contDiff_id.add contDiff_const), by
    obtain ⟨M, -, hM⟩ := p1hi_ch_mult k; exact ⟨M, fun i hi s => hM σ s₀ i hi s⟩⟩

/-- **The far part of an element of `H^{k,δ}` tends to `0`.** -/
theorem p1hi_trunc {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (s₀ : ℝ) (u : H k hδ) :
    Tendsto (fun σ => mulHL (p1hiCh σ s₀) (p1hiMult σ s₀ k) u) atTop (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := p1hi_ch_mult k
  set C := Neck.multK k M * (Fintype.card (CylinderSobolev.idx k)) with hC
  have hC0 : 0 ≤ C := mul_nonneg (Neck.multK_nonneg k hM0) (Nat.cast_nonneg _)
  have hb : ∀ σ v, ‖mulHL (hδ := hδ) (p1hiCh σ s₀) (p1hiMult σ s₀ k) v‖ ≤ C * ‖v‖ := fun σ v => by
    rw [hC, mul_assoc]
    exact Neck.norm_mulHL_le (p1hiMult σ s₀ k) hM0 (fun i hi s => hM σ s₀ i hi s) v
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨φ, hφ, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 ((dense_test k hδ) u) (ε / (C + 1))
    (by positivity)
  obtain ⟨R, hR⟩ := hφ.bddSupp
  refine ⟨R + |s₀| + 1, fun σ hσ => ?_⟩
  have h0 : mulHL (hδ := hδ) (p1hiCh σ s₀) (p1hiMult σ s₀ k) (toH k hδ hφ) = 0 := by
    rw [Neck.mulHL_toH]
    apply valCLM_injective
    rw [map_zero]
    refine Lp.ext ?_
    filter_upwards [Neck.val_toH (m := k) (hδ := hδ) (hφ.mul_s (p1hiMult σ s₀ k).smooth),
      Lp.coeFn_zero ℝ 2 cyl] with x h1 h2
    rw [h1, h2, Pi.zero_apply]
    by_cases hx : R < |x.1|
    · rw [show φ x = 0 from hR x.1 x.2 hx, mul_zero]
    · push Not at hx
      rw [p1hiCh_eq, chiN_zero (by linarith [le_abs_self x.1, le_abs_self s₀]), zero_mul]
  rw [dist_zero_right]
  have h1 : mulHL (hδ := hδ) (p1hiCh σ s₀) (p1hiMult σ s₀ k) u =
      mulHL (p1hiCh σ s₀) (p1hiMult σ s₀ k) (u - toH k hδ hφ) := by
    rw [map_sub, h0, sub_zero]
  rw [h1]
  calc _ ≤ C * ‖u - toH k hδ hφ‖ := hb σ _
    _ ≤ (C + 1) * ‖u - toH k hδ hφ‖ := by nlinarith [norm_nonneg (u - toH k hδ hφ)]
    _ < (C + 1) * (ε / (C + 1)) := by
      rw [dist_eq_norm] at hd
      exact mul_lt_mul_of_pos_left hd (by positivity)
    _ = ε := by field_simp

end Trunc

/-! ## 2. Sections of `TS²` read in the charts -/

section Tot

variable {m : ℕ} {X : NodalSurface m} {u₀ : X.S → S2} {n : ℕ∞ω}

local notation "Γ" => tangentCoordChange 𝓘(ℝ, E2)

lemma p1hi_triv (Z q : S2) (v : E2) :
    (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2) : S2 → Type) Z ⟨q, v⟩).2 = Γ q Z q v := by
  rw [TangentBundle.trivializationAt_apply]; rfl

/-- **Smooth sections from their readings**: `y ↦ (u₀(y), ξ(y)) ∈ TS²` is `C^n` at `y₀` when the
reading of `ξ` in the chart at `Z` is, `u₀(y₀)` in the chart at `Z`. -/
theorem p1hi_tot (hn : n ≤ ∞) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₀) {ξ : Section E2 X} {Z : S2} {y₀ : X.S}
    (hZ : u₀ y₀ ∈ (extChartAt 𝓘(ℝ, E2) Z).source)
    (h : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) n (fun y => Γ (u₀ y) Z (u₀ y) (ξ y)) y₀) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent n
      (fun y => (⟨u₀ y, ξ y⟩ : TangentBundle 𝓘(ℝ, E2) S2)) y₀ := by
  rw [ModelWithCorners.tangent, Bundle.contMDiffAt_totalSpace]
  refine ⟨(hu y₀).of_le hn, ?_⟩
  have hZ' : u₀ y₀ ∈ (chartAt E2 Z).source := by rwa [extChartAt_source] at hZ
  have h1 := ((s2_contMDiffAt_tcc hZ' (mem_chart_source E2 (u₀ y₀))).comp y₀ (hu y₀)).of_le hn
  refine (h1.clm_apply h).congr_of_eventuallyEq ?_
  filter_upwards [hu.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) Z).mem_nhds hZ),
    hu.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (u₀ y₀)).mem_nhds (mem_extChartAt_source _))]
    with y hy hy'
  rw [p1hi_triv]
  exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hy⟩, hy'⟩).symm

/-- The reading of a section which is `C^n` as a map to `TS²`. -/
theorem p1hi_tot_read {ξ : Section E2 X} {y₀ : X.S} (h : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent n
      (fun y => (⟨u₀ y, ξ y⟩ : TangentBundle 𝓘(ℝ, E2) S2)) y₀) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) n (fun y => Γ (u₀ y) (u₀ y₀) (u₀ y) (ξ y)) y₀ := by
  rw [ModelWithCorners.tangent, Bundle.contMDiffAt_totalSpace] at h
  exact h.2.congr_of_eventuallyEq (Eventually.of_forall fun y => (p1hi_triv _ _ _).symm)

end Tot

/-! ## 3. The section of a smooth point -/

section Smooth

variable {m : ℕ} {X : NodalSurface m} {u₀ : X.S → S2} {A : SectionAtlas (E := E2) X u₀}

/-- **The conditions on the necks**: the neck charts are onto `ℂ`, smooth with smooth inverses, and
their closed caps are pairwise disjoint. -/
structure P1hiCap (A : SectionAtlas (E := E2) X u₀) : Prop where
  target : ∀ j, (A.hol j).target = univ
  smooth : ∀ j, ∀ y ∈ (A.hol j).source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (A.hol j) y
  smooth_symm : ∀ j, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (A.hol j).symm
  caps : ∀ j j', j ≠ j' → Disjoint
    {y | y ∈ (A.hol j).source ∧ ‖A.hol j y‖ ≤ Real.exp (-2 * Real.pi * A.s0 j)}
    {y | y ∈ (A.hol j').source ∧ ‖A.hol j' y‖ ≤ Real.exp (-2 * Real.pi * A.s0 j')}

local notation "Γ" => tangentCoordChange 𝓘(ℝ, E2)

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable (hA : P1hiAt A) (hF : P1hiCap A) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₀)
  {ξ : Section E2 X} {v : (blocks A δ h0 hmono) 0} (hc : IsContSection u₀ ξ)
  (hr : IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) ξ v)
  (hv : ∀ n, ∃ w : (blocks A δ h0 hmono) n, (blocks A δ h0 hmono).toBase n w = v)

include hA hu hc hr hv in
lemma p1hi_cU_smooth (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) {p : ℝ × ℝ}
    (hp : p ∈ discD) : ContDiffAt ℝ ∞ (cU A i k ξ) p := by
  obtain ⟨φ, hφc, hφs, hφae⟩ := ncSP_exists_smooth_rep (Neck.δ_nonneg δ h0 hmono) (v.1 (i, k))
    fun n => by
      obtain ⟨w, hw⟩ := hv n
      exact ⟨w.1 (i, k), by rw [← hw, val_blocks_toBase]⟩
  have hae : discRep A i k ξ =ᵐ[cyl] φ := (hr.1 i k).symm.trans hφae
  have hcU : ∀ p ∈ discD, ContinuousAt (cU A i k ξ) p := fun p hp =>
    continuousAt_cU hA.onto hu hA.disc hc i k (discD_sub_KP hp)
  have heq : ∀ p ∈ discD, discRep A i k ξ p = φ p := by
    intro p hp
    have hs := discD_sub hp
    refine ntg4_eq_of_ae hs.2.1 hs.2.2 ?_ hφc.continuousAt hae
    change ContinuousAt (fun p => discCut p * cU A i k ξ p) p
    exact continuous_discCut.continuousAt.mul (hcU p hp)
  have hev : (fun p => φ p / discCut p) =ᶠ[𝓝 p] cU A i k ξ := by
    filter_upwards [isOpen_discD.mem_nhds hp] with p' hp'
    rw [← heq p' hp']
    change discCut p' * cU A i k ξ p' / discCut p' = _
    field_simp [(discCut_pos hp').ne']
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev.symm
  exact (hφs.contDiffAt (isOpen_openStrip.mem_nhds (discD_sub hp))).div
    contDiff_discCut.contDiffAt (discCut_pos hp).ne'

include hA hu hc hr hv in
/-- **On a disc core the reading is `C^∞`.** -/
theorem p1hi_smooth_disc (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ discD) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y => Γ (u₀ y) (u₀ (A.center i)) (u₀ y) (ξ y))
      (X.discPt (A.center i) (A.ε i) p) := by
  set z := A.center i
  set y₀ := X.discPt z (A.ε i) p
  set e := extChartAt 𝓘(ℝ, E2) z with he
  have hε : A.ε i ≠ 0 := (A.ε_pos i).ne'
  have hsrc : y₀ ∈ e.source := discPt_mem_source hA.onto _ _ _
  have hey : e y₀ = X.place z (A.ε i) p := extChartAt_discPt hA.onto _ _ _
  have hpx : placeInv (X := X) z (A.ε i) (e y₀) = p := by rw [hey]; exact placeInv_place _ hε p
  have hpi : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) ∞ (fun y => placeInv (X := X) z (A.ε i) (e y)) y₀ :=
    (contDiff_placeInv (X := X) _ _).contDiffAt.contMDiffAt.comp y₀
      (contMDiffAt_extChartAt' (by rwa [he, extChartAt_source] at hsrc))
  have h1 : ContDiffAt ℝ ∞ (fun p => ∑ k, cU A i k ξ p • Module.finBasis ℝ E2 k) p :=
    ContDiffAt.sum fun k _ => (p1hi_cU_smooth hA hu hc hr hv i k hp).smul contDiffAt_const
  have h2 := ContMDiffAt.comp (g := fun p => ∑ k, cU A i k ξ p • Module.finBasis ℝ E2 k)
    (f := fun y => placeInv (X := X) z (A.ε i) (e y)) y₀ (by rw [hpx]; exact h1.contMDiffAt) hpi
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds' hsrc] with y hy
  have h3 : X.discPt z (A.ε i) (placeInv (X := X) z (A.ε i) (e y)) = y := by
    rw [NodalSurface.discPt, place_placeInv _ hε]; exact e.left_inv hy
  simp only [Function.comp_apply, cU]
  rw [crd_basis_sum]
  change _ = Γ (u₀ (X.discPt z (A.ε i) _)) (u₀ z) (u₀ (X.discPt z (A.ε i) _)) (ξ (X.discPt z (A.ε i) _))
  rw [h3]

include hu hc hr hv in
lemma p1hi_neckRep_smooth (j : Fin A.nn) (k : Fin (Module.finrank ℝ E2)) {p : ℝ × ℝ}
    (hp : 0 < p.1) : ContDiffAt ℝ ∞ (neckRep A j k ξ) p := by
  set N := neckRep A j k ξ
  have hN : ∀ s t, N (s, t + 1) = N (s, t) := neckRep_add_one A j k _
  refine ntg4_contDiffAt_of_rot hN (continuousOn_neckRep A hu.continuous hc j k) (fun ϑ => ?_) hp
  obtain ⟨φ, hφc, hφs, hφae⟩ := ncSP_exists_smooth_rep (Neck.δ_nonneg δ h0 hmono)
    (Neck.shH 0 ϑ (v.2 (j, k)).2) fun n => by
      obtain ⟨w, hw⟩ := hv n
      refine ⟨Neck.shH 0 ϑ (w.2 (j, k)).2, ?_⟩
      have h1 : H.val (w.2 (j, k)).2 = H.val (v.2 (j, k)).2 := by
        rw [← hw, ntg4_val_neck_toBase]
      change Neck.shLp 0 ϑ (H.val (w.2 (j, k)).2) = Neck.shLp 0 ϑ (H.val (v.2 (j, k)).2)
      rw [h1]
  refine ⟨φ, hφc, hφs, ?_⟩
  have h1 : (H.val (Neck.shH 0 ϑ (v.2 (j, k)).2) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun y => N (Neck.shT 0 ϑ y) := by
    have h := (hr.2 j k).2
    exact (Neck.val_shH 0 ϑ _).trans
      ((Neck.measurePreserving_shT 0 ϑ).quasiMeasurePreserving.ae_eq_comp h)
  refine EventuallyEq.trans ?_ (h1.symm.trans hφae)
  refine Eventually.of_forall fun y => ?_
  obtain ⟨kk, hk⟩ := Neck.rot_int ϑ y.2
  change N (y.1, y.2 - ϑ) = N (y.1 - 0, Neck.rot ϑ y.2)
  rw [hk, sub_zero, ntg4_periodic hN y.1 kk]

include hF hu hc hr hv in
/-- **On a neck, `s > s₀`, the reading at the nodal point is `C^∞`.** -/
theorem p1hi_smooth_neck (j : Fin A.nn) {q : ℝ × ℝ} (hq : A.s0 j < q.1) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y => Γ (u₀ y) (u₀ (A.node j)) (u₀ y) (ξ y))
      (X.polar (A.hol j) q) := by
  set R : X.S → E2 := fun y => Γ (u₀ y) (u₀ (A.node j)) (u₀ y) (ξ y) with hR
  have hb : ∀ k, ∀ y : ℝ × ℝ, A.s0 j < y.1 → crd k (R (X.polar (A.hol j) y)) =
      neckRep A j k ξ (y.1 - A.s0 j, y.2) / Real.smoothTransition (y.1 - A.s0 j) +
        neckConst A j k ξ := by
    intro k y hy
    have hpos : 0 < Real.smoothTransition (y.1 - A.s0 j) :=
      Real.smoothTransition.pos_of_pos (by linarith)
    have hy' : ((y.1 - A.s0 j + A.s0 j, y.2) : ℝ × ℝ) = y := Prod.ext (sub_add_cancel _ _) rfl
    have e1 : neckRep A j k ξ (y.1 - A.s0 j, y.2) = Real.smoothTransition (y.1 - A.s0 j) *
        (crd k (R (X.polar (A.hol j) y)) - neckConst A j k ξ) := by
      simp only [neckRep, hy', hR]
    rw [e1, mul_div_cancel_left₀ _ hpos.ne', sub_add_cancel]
  have hk : ∀ k, ContDiffAt ℝ ∞ (fun y => crd k (R (X.polar (A.hol j) y))) q := by
    intro k
    have hsh : ContDiff ℝ ∞ fun y : ℝ × ℝ => (y.1 - A.s0 j, y.2) := by fun_prop
    have h1 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => neckRep A j k ξ (y.1 - A.s0 j, y.2)) q :=
      (p1hi_neckRep_smooth hu hc hr hv j k (by simp only; linarith)).comp q hsh.contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => Real.smoothTransition (y.1 - A.s0 j)) q :=
      (Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)).contDiffAt
    refine ((h1.div h2 (Real.smoothTransition.pos_of_pos (by linarith)).ne').add
      (contDiffAt_const (c := neckConst A j k ξ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hq] with y hy
    exact hb k y hy
  have he : (fun y => R (X.polar (A.hol j) y)) =
      fun y => ∑ k, crd k (R (X.polar (A.hol j) y)) • Module.finBasis ℝ E2 k :=
    funext fun y => (crd_basis_sum _).symm
  have h3 : ContDiffAt ℝ ∞ (fun y => R (X.polar (A.hol j) y)) q := by
    rw [he]; exact ContDiffAt.sum fun k _ => (hk k).smul contDiffAt_const
  have hK : ContDiffAt ℝ ∞ (fun w => R ((A.hol j).symm w)) (expPolar q) := p1bw7_of_polar h3
  have hsrc : X.polar (A.hol j) q ∈ (A.hol j).source := A.polar_mem_source j hq.le
  have hhol : (A.hol j) (X.polar (A.hol j) q) = expPolar q :=
    (A.hol j).right_inv (by rw [hF.target j]; trivial)
  have hK' : ContDiffAt ℝ ∞ (fun w => R ((A.hol j).symm w)) ((A.hol j) (X.polar (A.hol j) q)) := by
    rw [hhol]; exact hK
  refine (hK'.contMDiffAt.comp _ (hF.smooth j _ hsrc)).congr_of_eventuallyEq ?_
  filter_upwards [(A.hol j).open_source.mem_nhds hsrc] with y hy
  simp only [Function.comp_apply, (A.hol j).left_inv hy]

include hA hF hu hc hr hv in
/-- **The section of a smooth point is smooth off the nodal points**, as a map to `TS²`. -/
theorem p1hi_smooth_sec {y : X.S} (hy : y ∉ X.nodalPts) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent ∞
      (fun y => (⟨u₀ y, ξ y⟩ : TangentBundle 𝓘(ℝ, E2) S2)) y := by
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · have hp' := mem_discD_of_core hp
    exact p1hi_tot le_rfl hu (hA.disc i p (discD_sub_KP hp'))
      (p1hi_smooth_disc hA hu hc hr hv i hp')
  · exact absurd (by obtain ⟨q, hq, h⟩ := A.node_nodal j; exact ⟨q, hq, h⟩) hy
  · exact p1hi_tot le_rfl hu (A.neck_chart j p (by linarith)).2
      (p1hi_smooth_neck hF hu hc hr hv j (by linarith))

end Smooth

/-! ## 4. The flattening of a section at the nodes -/

section Flatten

variable {m : ℕ} {X : NodalSurface m} {u₀ : X.S → S2} {A : SectionAtlas (E := E2) X u₀}

local notation "Γ" => tangentCoordChange 𝓘(ℝ, E2)
local notation "β" => Real.smoothTransition

/-- **The flattened section**: `ξ(y) - ∑_j χ_j(y)(ξ(y) - Γ_{e₂ → u₀(y)} ξ(x_j))`, with the cut-offs
`χ_j` at the level `σ` of the necks: near the nodal point `x_j` the parallel section with the value
`ξ(x_j)`. -/
def p1hiFt (A : SectionAtlas (E := E2) X u₀) (σ : ℝ) (ξ : Section E2 X) : Section E2 X := fun y =>
  ξ y - ∑ j, chiSN (A.hol j) σ y • (ξ y - Γ (pt 2) (u₀ y) (u₀ y) (ξ (A.node j)))

variable (hA : P1hiAt A) (hF : P1hiCap A) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₀)

include hF in
lemma p1hi_z_cap {σ : ℝ} {j : Fin A.nn} (hσ : A.s0 j ≤ σ) {y : X.S} (hy : y ∈ zSet (A.hol j) σ) :
    y ∈ (A.hol j).source ∧ ‖A.hol j y‖ ≤ Real.exp (-2 * Real.pi * A.s0 j) := by
  refine ⟨zSet_sub (hF.target j) hy, (norm_le_of_mem_zSet (hF.target j) hy).trans ?_⟩
  rw [rN, Real.exp_le_exp]; nlinarith [Real.pi_pos]

include hA in
/-- On the closed caps `u₀` stays in the chart at `e₂`. -/
lemma p1hi_cap_src {j : Fin A.nn} {y : X.S}
    (hy : y ∈ (A.hol j).source ∧ ‖A.hol j y‖ ≤ Real.exp (-2 * Real.pi * A.s0 j)) :
    u₀ y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := by
  by_cases h0 : A.hol j y = 0
  · have : y = A.node j := (A.hol j).injOn hy.1 (A.isHol j).1 (h0.trans (A.isHol j).2.1.symm)
    rw [this, hA.node2 j]; exact mem_extChartAt_source _
  · obtain ⟨p, hp, hp1⟩ := exists_expPolar_eq h0
    have hs : A.s0 j ≤ p.1 := by
      rw [hp1, le_div_iff₀ (by positivity)]
      have := (Real.log_le_iff_le_exp (norm_pos_iff.2 h0)).2 hy.2
      linarith
    have h := (A.neck_chart j p hs).2
    rw [hA.node2 j, NodalSurface.polar_eq, hp, (A.hol j).left_inv hy.1] at h
    exact h

include hF in
lemma p1hi_chi_other {σ : ℝ} (hσ : ∀ j, A.s0 j ≤ σ) {j j' : Fin A.nn} (h : j' ≠ j) {y : X.S}
    (hy : y ∈ (A.hol j).source ∧ ‖A.hol j y‖ ≤ Real.exp (-2 * Real.pi * A.s0 j)) :
    chiSN (A.hol j') σ y = 0 := by
  by_contra hne
  exact Set.disjoint_left.1 (hF.caps j' j h) (p1hi_z_cap hF (hσ j') (mem_zSet_of_chiSN_ne hne)) hy

include hF in
/-- On the cap `j` only one term is present. -/
lemma p1hiFt_cap {σ : ℝ} (hσ : ∀ j, A.s0 j ≤ σ) (ξ : Section E2 X) {j : Fin A.nn} {y : X.S}
    (hy : y ∈ (A.hol j).source ∧ ‖A.hol j y‖ ≤ Real.exp (-2 * Real.pi * A.s0 j)) :
    p1hiFt A σ ξ y = ξ y - chiSN (A.hol j) σ y • (ξ y - Γ (pt 2) (u₀ y) (u₀ y) (ξ (A.node j))) := by
  rw [p1hiFt, Finset.sum_eq_single j (fun j' _ h => by rw [p1hi_chi_other hF hσ h hy, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h)]

lemma p1hiFt_off {σ : ℝ} (ξ : Section E2 X) {y : X.S} (h : ∀ j, chiSN (A.hol j) σ y = 0) :
    p1hiFt A σ ξ y = ξ y := by
  rw [p1hiFt, Finset.sum_eq_zero (fun j _ => by rw [h j, zero_smul]), sub_zero]

include hA hF in
/-- The reading in the chart at `e₂` on a cap. -/
lemma p1hiFt_read {σ : ℝ} (hσ : ∀ j, A.s0 j ≤ σ) (ξ : Section E2 X) {j : Fin A.nn} {y : X.S}
    (hy : y ∈ (A.hol j).source ∧ ‖A.hol j y‖ ≤ Real.exp (-2 * Real.pi * A.s0 j)) :
    Γ (u₀ y) (pt 2) (u₀ y) (p1hiFt A σ ξ y) = Γ (u₀ y) (pt 2) (u₀ y) (ξ y) -
      chiSN (A.hol j) σ y • (Γ (u₀ y) (pt 2) (u₀ y) (ξ y) - ξ (A.node j)) := by
  have hs := p1hi_cap_src hA hy
  rw [p1hiFt_cap hF hσ ξ hy, map_sub, map_smul, map_sub,
    tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source _⟩, hs⟩, tangentCoordChange_self hs]

lemma p1hi_node_cap (j : Fin A.nn) : A.node j ∈ (A.hol j).source ∧
    ‖A.hol j (A.node j)‖ ≤ Real.exp (-2 * Real.pi * A.s0 j) :=
  ⟨(A.isHol j).1, by rw [(A.isHol j).2.1, norm_zero]; exact (Real.exp_pos _).le⟩

include hA hF in
/-- **The values at the nodal points are unchanged.** -/
lemma p1hiFt_node {σ : ℝ} (hσ : ∀ j, A.s0 j ≤ σ) (ξ : Section E2 X) (j : Fin A.nn) :
    p1hiFt A σ ξ (A.node j) = ξ (A.node j) := by
  rw [p1hiFt_cap hF hσ ξ (p1hi_node_cap j), hA.node2 j,
    tangentCoordChange_self (mem_extChartAt_source _), sub_self, smul_zero, sub_zero]

include hF in
/-- Near `x_j` the cut-off is `1`. -/
lemma p1hi_chi_one (σ : ℝ) (j : Fin A.nn) : ∀ᶠ y in 𝓝 (A.node j), chiSN (A.hol j) σ y = 1 := by
  have hs := (A.isHol j).1
  have h1 : ∀ᶠ y in 𝓝 (A.node j), ‖A.hol j y‖ < Real.exp (-2 * Real.pi * (σ + 1)) := by
    have h2 : ContinuousAt (fun y => ‖A.hol j y‖) (A.node j) :=
      ((A.hol j).continuousAt hs).norm
    refine h2.eventually (gt_mem_nhds ?_)
    change ‖A.hol j (A.node j)‖ < _
    rw [(A.isHol j).2.1, norm_zero]; exact Real.exp_pos _
  filter_upwards [h1, (A.hol j).open_source.mem_nhds hs] with y hy hy'
  rw [chiSN_of_mem hy']
  refine gN_eq_one ?_
  calc ‖A.hol j y‖ ^ 2 ≤ Real.exp (-2 * Real.pi * (σ + 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hy.le 2
    _ = Real.exp (-4 * Real.pi * (σ + 1)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

include hA hF hu in
/-- **The flattened section is flat near the nodal points.** -/
lemma p1hiFt_flat {σ : ℝ} (hσ : ∀ j, A.s0 j ≤ σ) (ξ : Section E2 X) (j : Fin A.nn) :
    ∀ᶠ y in 𝓝 (A.node j), p1lCen (u₀ y) = ((pt 2 : S2) : E3) ∧
      p1hiW (u₀ y) (p1hiFt A σ ξ y) = chartV (pt 2) (ξ (A.node j)) := by
  have h5 : ContinuousAt (fun y => inner ℝ ((u₀ y : S2) : E3) ((pt 2 : S2) : E3)) (A.node j) :=
    ((continuous_subtype_val.comp hu.continuous).inner continuous_const).continuousAt
  have h6 : (1 / 2 : ℝ) < inner ℝ ((u₀ (A.node j) : S2) : E3) ((pt 2 : S2) : E3) := by
    rw [hA.node2 j, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (pt 2 : S2)]; norm_num
  have h7 : ∀ᶠ y in 𝓝 (A.node j), y ∈ (A.hol j).source ∧
      ‖A.hol j y‖ ≤ Real.exp (-2 * Real.pi * A.s0 j) := by
    have h2 : ContinuousAt (fun y => ‖A.hol j y‖) (A.node j) :=
      ((A.hol j).continuousAt (A.isHol j).1).norm
    have h3 : ‖A.hol j (A.node j)‖ < Real.exp (-2 * Real.pi * A.s0 j) := by
      rw [(A.isHol j).2.1, norm_zero]; exact Real.exp_pos _
    filter_upwards [(A.hol j).open_source.mem_nhds (A.isHol j).1,
      h2.eventually (gt_mem_nhds h3)] with y h1 h3
    exact ⟨h1, h3.le⟩
  filter_upwards [h5.eventually (lt_mem_nhds h6), h7, p1hi_chi_one hF σ j] with y h1 h2 h3
  have hc := p1lCen_eq_pt h1.le
  refine ⟨hc, ?_⟩
  rw [p1hiW, hc, p1lT_eq_chartV (pt 2) (p1hi_cap_src hA h2), p1hiFt_read hA hF hσ ξ h2, h3, one_smul,
    sub_sub_cancel]

include hA hF hu in
/-- **Regularity of the flattened section**: `C^n` at a point where `ξ` is. -/
lemma p1hiFt_smooth {n : ℕ∞ω} (hn : n ≤ ∞) {σ : ℝ} (hσ : ∀ j, A.s0 j ≤ σ) {ξ : Section E2 X}
    {y₀ : X.S} (h : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent n
      (fun y => (⟨u₀ y, ξ y⟩ : TangentBundle 𝓘(ℝ, E2) S2)) y₀) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent n
      (fun y => (⟨u₀ y, p1hiFt A σ ξ y⟩ : TangentBundle 𝓘(ℝ, E2) S2)) y₀ := by
  refine p1hi_tot hn hu (Z := u₀ y₀) (mem_extChartAt_source _) ?_
  have hR := p1hi_tot_read h
  simp only [p1hiFt, map_sub, map_sum, map_smul]
  refine hR.sub (ContMDiffAt.sum fun j _ => ?_)
  by_cases hy : y₀ ∈ zSet (A.hol j) σ
  · have hs := p1hi_cap_src hA (p1hi_z_cap hF (hσ j) hy)
    have hχ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ) n (chiSN (A.hol j) σ) y₀ :=
      (contMDiff_chiSN (hF.target j) (hF.smooth_symm j).continuous (hF.smooth j) y₀).of_le hn
    have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) n
        (fun y => Γ (pt 2) (u₀ y₀) (u₀ y) (ξ (A.node j))) y₀ :=
      (((s2_contMDiffAt_tcc (by rwa [extChartAt_source] at hs)
        (mem_chart_source E2 (u₀ y₀))).comp y₀ (hu y₀)).of_le hn).clm_apply contMDiffAt_const
    refine (hχ.smul (hR.sub h2)).congr_of_eventuallyEq ?_
    filter_upwards [hu.continuous.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2)).mem_nhds hs),
      hu.continuous.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (u₀ y₀)).mem_nhds (mem_extChartAt_source _))]
      with y hy1 hy2
    rw [tangentCoordChange_comp ⟨⟨hy1, mem_extChartAt_source _⟩, hy2⟩]
    rfl
  · refine (contMDiffAt_const (c := (0 : E2))).congr_of_eventuallyEq ?_
    filter_upwards [(isCompact_zSet (hF.smooth_symm j).continuous).isClosed.isOpen_compl.mem_nhds hy]
      with y hy'
    have : chiSN (A.hol j) σ y = 0 := by
      by_contra hne; exact hy' (mem_zSet_of_chiSN_ne hne)
    rw [this, zero_smul]

/-- Continuous sections are continuous maps to `TS²`. -/
lemma p1hi_cont_iff (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₀) {ξ : Section E2 X} :
    IsContSection u₀ ξ ↔ ∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent 0
      (fun y => (⟨u₀ y, ξ y⟩ : TangentBundle 𝓘(ℝ, E2) S2)) y :=
  ⟨fun h => contMDiff_zero_iff.2 (continuous_iff_continuousAt.2 fun y => by
      rw [FiberBundle.continuousAt_totalSpace]
      refine ⟨hu.continuous.continuousAt, (h y).congr (Eventually.of_forall fun y' => ?_)⟩
      exact (p1hi_triv _ _ _).symm),
    fun h y => (p1hi_tot_read (h y)).continuousAt⟩

include hA hF hu in
lemma p1hiFt_cont {σ : ℝ} (hσ : ∀ j, A.s0 j ≤ σ) {ξ : Section E2 X} (hc : IsContSection u₀ ξ) :
    IsContSection u₀ (p1hiFt A σ ξ) :=
  (p1hi_cont_iff hu).2 fun y => p1hiFt_smooth hA hF hu (by simp) hσ ((p1hi_cont_iff hu).1 hc y)

include hA hF in
lemma p1hiFt_matching {σ : ℝ} (hσ : ∀ j, A.s0 j ≤ σ) {ξ : Section E2 X}
    (hm : IsMatchingSection X ξ) : IsMatchingSection X (p1hiFt A σ ξ) := by
  intro x y h
  obtain ⟨j, rfl⟩ := A.nodal_node _ h x (Sym2.mem_mk_left x y)
  obtain ⟨j', rfl⟩ := A.nodal_node _ h y (Sym2.mem_mk_right _ y)
  rw [p1hiFt_node hA hF hσ, p1hiFt_node hA hF hσ]
  exact hm _ _ h

include hF in
/-- **Far cut-offs vanish on compact sets off the nodal points.** -/
theorem p1hi_exists_far {K : Set X.S} (hK : IsCompact K) (hKn : ∀ j, A.node j ∉ K) :
    ∃ σ₀ : ℝ, ∀ σ, σ₀ ≤ σ → ∀ y ∈ K, ∀ j, chiSN (A.hol j) σ y = 0 := by
  have h1 : ∀ j, ∃ σ₀ : ℝ, ∀ σ, σ₀ ≤ σ → ∀ y ∈ K, chiSN (A.hol j) σ y = 0 := by
    intro j
    have hc := (hF.smooth_symm j).continuous
    have hs0 : (A.hol j).symm 0 = A.node j := by
      rw [← (A.isHol j).2.1]; exact (A.hol j).left_inv (A.isHol j).1
    have hn : (A.hol j).symm ⁻¹' Kᶜ ∈ 𝓝 (0 : ℂ) :=
      hc.continuousAt.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds (by
        rw [hs0]; exact hKn j))
    obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.1 hn
    have ht : Tendsto (fun σ : ℝ => rN σ) atTop (𝓝 0) := by
      unfold rN
      refine Real.tendsto_exp_atBot.comp ?_
      refine Tendsto.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]) ?_
      exact tendsto_atTop_add_const_right _ _ tendsto_id
    obtain ⟨σ₀, h0⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hρ))
    refine ⟨σ₀, fun σ hσ y hy => ?_⟩
    by_contra hne
    obtain ⟨ζ, hζ, rfl⟩ := mem_zSet_of_chiSN_ne hne
    exact hb (Metric.closedBall_subset_ball (h0 σ hσ) hζ) hy
  choose S hS using h1
  exact ⟨∑ j, |S j|, fun σ hσ y hy j => hS j σ (((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |S j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j))).trans hσ) y hy⟩

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The cut-off of the remainder of a neck block. -/
def p1hiCut {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (σ s₀ : ℝ) (x : ℝ × H k hd) : ℝ × H k hd :=
  (x.1, x.2 - mulHL (p1hiCh σ s₀) (p1hiMult σ s₀ k) x.2)

lemma p1hiCut_tendsto {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (s₀ : ℝ) (x : ℝ × H k hd) :
    Tendsto (fun σ => p1hiCut σ s₀ x) atTop (𝓝 x) := by
  refine Tendsto.prodMk_nhds tendsto_const_nhds ?_
  have h := (tendsto_const_nhds (x := x.2)).sub (p1hi_trunc s₀ x.2)
  rwa [sub_zero] at h

lemma p1hiCut_val {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (σ s₀ : ℝ) (x : ℝ × H k hd) :
    (H.val (p1hiCut σ s₀ x).2 : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => (1 - p1hiCh σ s₀ p.1) * (H.val x.2 : ℝ × ℝ → ℝ) p := by
  filter_upwards [Neck.val_mulHL (hδ := hd) (p1hiCh σ s₀) (p1hiMult σ s₀ k) x.2,
    val_sub_ae x.2 (mulHL (p1hiCh σ s₀) (p1hiMult σ s₀ k) x.2)] with p h2 h3
  refine h3.trans ?_
  have h2' : (H.val (mulHL (p1hiCh σ s₀) (p1hiMult σ s₀ k) x.2) : ℝ × ℝ → ℝ) p =
    p1hiCh σ s₀ p.1 * (H.val x.2 : ℝ × ℝ → ℝ) p := h2
  rw [h2']; ring

/-- The blocks of the flattened section. -/
def p1hiFtB (σ : ℝ) (v : (blocks A δ h0 hmono) 0) : (blocks A δ h0 hmono) 0 :=
  (v.1, fun jk => p1hiCut σ (A.s0 jk.1) (v.2 jk))

/-- **The flattened blocks converge.** -/
theorem p1hiFtB_tendsto (v : (blocks A δ h0 hmono) 0) :
    Tendsto (fun σ => p1hiFtB σ v) atTop (𝓝 v) := by
  exact Tendsto.prodMk_nhds tendsto_const_nhds (tendsto_pi_nhds.2 fun jk =>
    p1hiCut_tendsto (A.s0 jk.1) (v.2 jk))

include hA hF in
/-- **The flattened blocks represent the flattened section.** -/
theorem p1hiFtB_rep {σ : ℝ} (hσ : ∀ j, A.s0 j ≤ σ)
    (hd : ∀ i, ∀ p ∈ closedDisc, ∀ j, chiSN (A.hol j) σ (X.discPt (A.center i) (A.ε i) p) = 0)
    {ξ : Section E2 X} {v : (blocks A δ h0 hmono) 0}
    (hr : IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) ξ v) :
    IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (p1hiFt A σ ξ) (p1hiFtB σ v) := by
  refine ⟨fun i k => (hr.1 i k).trans (EventuallyEq.of_eq (funext fun p => ?_)), fun j k => ⟨?_, ?_⟩⟩
  · by_cases hp : p ∈ closedDisc
    · simp only [discRep, p1hiFt_off ξ (hd i p hp)]
    · simp only [discRep, discCut_eq_zero hp, zero_mul]
  · refine (hr.2 j k).1.trans ?_
    simp only [neckConst, p1hiFt_node hA hF hσ]
  · filter_upwards [(hr.2 j k).2, p1hiCut_val σ (A.s0 j) (v.2 (j, k))] with p h1 h2
    refine h2.trans ?_
    have h1' : (H.val (v.2 (j, k)).2 : ℝ × ℝ → ℝ) p = neckRep A j k ξ p := h1
    rw [h1', p1hiCh_eq]
    by_cases hp : p.1 ≤ 0
    · simp only [neckRep, Real.smoothTransition.zero_of_nonpos hp, zero_mul, mul_zero]
    · have hs : A.s0 j ≤ (p.1 + A.s0 j, p.2).1 := by simp only; linarith
      have hcap : X.polar (A.hol j) (p.1 + A.s0 j, p.2) ∈ (A.hol j).source ∧
          ‖A.hol j (X.polar (A.hol j) (p.1 + A.s0 j, p.2))‖ ≤
            Real.exp (-2 * Real.pi * A.s0 j) := by
        refine ⟨A.polar_mem_source j hs, ?_⟩
        rw [NodalSurface.polar_eq, (A.hol j).right_inv (by rw [hF.target j]; trivial), expPolar,
          Complex.norm_exp, Real.exp_le_exp]
        simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
          Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero, Complex.mul_im, zero_mul,
          add_zero, Complex.add_re, Complex.I_re, Complex.I_im, mul_one, sub_self, Complex.add_im]
        simp only at hs
        nlinarith [Real.pi_pos]
      have hrd := p1hiFt_read hA hF hσ ξ hcap
      rw [chiSN_polar (hF.target j)] at hrd
      simp only [neckRep, neckConst, hA.node2 j, p1hiFt_node hA hF hσ, hrd, map_sub, map_smul,
        smul_eq_mul]
      ring

include hA hF hu in
/-- **Flat smooth sections are dense**: let `ξ` be a continuous section with matching values,
represented by a smooth point `v` of the blocks, and `K` a compact set off the nodal points.  In
every neighbourhood of `v` there are the blocks of a flat section equal to `ξ` on `K`. -/
theorem p1hi_flatten {ξ : Section E2 X} {v : (blocks A δ h0 hmono) 0} (hc : IsContSection u₀ ξ)
    (hm : IsMatchingSection X ξ) (hr : IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) ξ v)
    (hv : ∀ n, ∃ w : (blocks A δ h0 hmono) n, (blocks A δ h0 hmono).toBase n w = v)
    {K : Set X.S} (hK : IsCompact K) (hKn : ∀ j, A.node j ∉ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ζ : Section E2 X) (v' : (blocks A δ h0 hmono) 0), P1hiFlat X u₀ ζ ∧ IsContSection u₀ ζ ∧
      IsMatchingSection X ζ ∧ IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) ζ v' ∧
      (∀ y ∈ K, ζ y = ξ y) ∧ ‖v - v'‖ < ε := by
  have hKd : IsCompact (⋃ i, X.discPt (A.center i) (A.ε i) '' closedDisc) :=
    isCompact_iUnion fun i => isCompact_closedDisc.image (continuous_discPt hA.onto _ _)
  obtain ⟨σ₁, h1⟩ := p1hi_exists_far hF (hK.union hKd) (fun j h => by
    rcases h with h | h
    · exact hKn j h
    · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h
      obtain ⟨q, hq, hx⟩ := A.node_nodal j
      exact hA.avoid i p hp (he ▸ ⟨q, hq, hx⟩))
  obtain ⟨σ₂, h2⟩ := Filter.eventually_atTop.1
    ((Metric.tendsto_nhds.1 (p1hiFtB_tendsto v)) ε hε)
  set σ := max (max σ₁ σ₂) (∑ j, |A.s0 j|)
  have hσ : ∀ j, A.s0 j ≤ σ := fun j => ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |A.s0 j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j))).trans (le_max_right _ _)
  have h1' := h1 σ ((le_max_left _ _).trans (le_max_left _ _))
  have hK' : ∀ y ∈ K, p1hiFt A σ ξ y = ξ y := fun y hy => p1hiFt_off ξ (h1' y (Or.inl hy))
  refine ⟨p1hiFt A σ ξ, p1hiFtB σ v, ⟨fun y hy => ?_, fun p hp => ?_⟩, p1hiFt_cont hA hF hu hσ hc,
    p1hiFt_matching hA hF hσ hm, p1hiFtB_rep hA hF hσ (fun i p hp => h1' _ (Or.inr
      (mem_iUnion.2 ⟨i, p, hp, rfl⟩))) hr, hK', ?_⟩
  · exact p1hiFt_smooth hA hF hu le_rfl hσ (p1hi_smooth_sec hA hF hu hc hr hv hy)
  · induction p using Sym2.ind with
    | _ a b =>
      refine ⟨((pt 2 : S2) : E3), chartV (pt 2) (ξ a), fun z hz => ?_⟩
      obtain ⟨j, rfl⟩ := A.nodal_node _ hp z hz
      have h3 := p1hiFt_flat hA hF hu hσ ξ j
      have h4 : ξ (A.node j) = ξ a := by
        rcases Sym2.mem_iff.1 hz with h | h
        · rw [h]
        · rw [h]; exact (hm _ _ hp).symm
      rwa [h4] at h3
  · have := h2 σ ((le_max_right _ _).trans (le_max_left _ _))
    rwa [dist_comm, dist_eq_norm] at this

end Flatten

/-! ## 5. Flat sections in the spaces `E_{u₀}` and `E_c` -/

section Dense

/-- Points of a disc avoid the nodal points. -/
lemma p1hi_disc_node {m : ℕ} {X : NodalSurface m} {q : S2} {A : SectionAtlas (E := E2) X (fun _ => q)}
    (H : NTGlueCharts A) {y : X.S} {i : Fin A.nd} (hy : y ∈ discSet (A.center i) (A.ε i))
    (j : Fin A.nn) : A.node j ≠ y := by
  intro h
  refine H.avoid i _ (discD_sub_closedDisc hy.2) j ?_
  rw [h, NodalSurface.discPt, place_placeInv _ (A.ε_pos i).ne']
  exact (extChartAt 𝓘(ℝ, E2) (A.center i)).left_inv hy.1

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hG : GlueCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono)

include hG in
lemma p1hi_cap_two : P1hiCap (p1NAtlas A hA) where
  target := hG.target
  smooth := hG.smooth
  smooth_symm := hG.smooth_symm
  caps := hG.ntGlue.capDisjoint

include hG in
/-- **The flat sections are dense in `E_{u₀}`**, two spheres. -/
theorem p1hi_dense_two (hS : P1NSigDisc A) (x : (p1NEuSc hA δ h0 hmono hD) 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ x' : (p1NEuSc hA δ h0 hmono hD) 0, ‖x - x'‖ < ε ∧
      P1hiFlat twoSpheres p1NFold (p1NEta hA δ h0 hmono hD x') := by
  obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.1
    (((p1NEuSc hA δ h0 hmono hD).dense_smooth 0) x) (ε / 2) (half_pos hε)
  rw [ScScale.smoothLvl_zero] at hz
  obtain ⟨hc, hm, hr, h1⟩ := p1NEta_spec hA δ h0 hmono hD z
  have hv : ∀ n, ∃ w : (blocks (p1NAtlas A hA) δ h0 hmono) n,
      (blocks (p1NAtlas A hA) δ h0 hmono).toBase n w = z.1 := fun n => by
    obtain ⟨y, hy⟩ := (ScScale.mem_smooth_iff _).1 hz n
    refine ⟨y.1, ?_⟩
    rw [← hy]
    exact (ScBanach.ofSubspaceScale_coe_toBase _
      (p1n_isScSubspace_Eu hA δ h0 hmono hD).isClosed n y).symm
  obtain ⟨i, hi⟩ := hS
  obtain ⟨ζ, v', hf, hc', hm', hr', hK, hd⟩ := p1hi_flatten (p1hi_at_two hA hG) (p1hi_cap_two hA hG)
    contMDiff_p1NFold hc hm hr hv (K := {Sum.inl (pt 1)}) isCompact_singleton
    (fun j h => p1hi_disc_node hG.ntGlue hi j h) (half_pos hε)
  have hv' : v' ∈ p1NEu hA δ h0 hmono := (mem_p1NEu_iff hA δ h0 hmono).2
    ⟨ζ, hc', hm', hr', (hK _ rfl).trans h1⟩
  obtain ⟨X', hX'⟩ : ∃ X' : (p1NEuSc hA δ h0 hmono hD) 0, X' = ⟨v', hv'⟩ := ⟨_, rfl⟩
  refine ⟨X', ?_, ?_⟩
  · have h2 : ‖z - X'‖ < ε / 2 := by rw [hX']; exact hd
    rw [dist_eq_norm] at hxz
    calc ‖x - X'‖ = ‖(x - z) + (z - X')‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ < ε := by linarith
  · rw [hX', p1NEta_eq hA δ h0 hmono hD (x := ⟨v', hv'⟩) hc' hr']; exact hf

section Tree

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

lemma p1hi_cap_tree : P1hiCap C.ntAtlas where
  target := C.hG.target
  smooth := C.hG.smooth
  smooth_symm := C.hG.smooth_symm
  caps := C.hG.capDisjoint

/-- **The flat sections are dense in `E_c`**, trees of spheres. -/
theorem p1hi_dense_tree (x : (ntEuSc C) 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ x' : (ntEuSc C) 0, ‖x - x'‖ < ε ∧ P1hiFlat T.X c.fold (ntocEta C x') := by
  obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.1
    (((ntEuSc C).dense_smooth 0) x) (ε / 2) (half_pos hε)
  rw [ScScale.smoothLvl_zero] at hz
  obtain ⟨hc, hm, hr, h1⟩ := ntocEta_spec C z
  obtain ⟨ζ, v', hf, hc', hm', hr', hK, hd⟩ := p1hi_flatten (p1hi_at_tree C) (p1hi_cap_tree C)
    c.contMDiff_fold hc hm hr (ntg4_lift C hz) (K := range C.σ) (finite_range _).isCompact
    (fun j ⟨l, h⟩ => by
      obtain ⟨i, hi⟩ := C.hσdisc l
      exact p1hi_disc_node C.hG hi j h.symm) (half_pos hε)
  have hv' : v' ∈ ntEu C := (mem_ntEu_iff C).2
    ⟨ζ, hc', hm', hr', fun l => (hK _ ⟨l, rfl⟩).trans (h1 l)⟩
  have hs := ntocEta_spec C ⟨v', hv'⟩
  obtain ⟨X', hX'⟩ : ∃ X' : (ntEuSc C) 0, X' = ⟨v', hv'⟩ := ⟨_, rfl⟩
  refine ⟨X', ?_, ?_⟩
  · have h2 : ‖z - X'‖ < ε / 2 := by rw [hX']; exact hd
    rw [dist_eq_norm] at hxz
    calc ‖x - X'‖ = ‖(x - z) + (z - X')‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ < ε := by linarith
  · rw [hX', p1n_rep_unique C.δ C.h0 C.hmono c.contMDiff_fold.continuous C.ntAtlas hs.1 hs.2.2.1 hc' hr']
    exact hf

end Tree

end Dense

end GWMemoir
