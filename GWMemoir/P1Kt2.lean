import GWMemoir.P1Kt1

/-!
# The map `ex_{u₀}(ξ)` is of class `(k, δ)` exactly when the blocks of `ξ` are

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.1 (p. 3),
Theorem 1.7 (the levels) and §3.1 (p. 66), for `Q = S²` and the local addition `ex = p1NLoc`.

`u₀` is a map of a noded surface of class `(k, δ)`, with the value `e₂` at the nodal points, and
`A` an atlas as in `GWMemoir.P1hiAt`.  For a continuous section `ξ` along `u₀`:

* `P1ktBlk`: all the representatives of `ξ` in the atlas lie in `H^{k,δ}(ℝ × S¹)`;
* **`p1kt_blk_at`**, **`p1kt_blk_end`**: then `ξ` is of class `H^k_loc` off the nodal points and of
  class `(k, δ)` at the nodal points;
* **`p1kt_ex_reg`**: then `ex_{u₀}(ξ)` is of class `(k, δ)`;
* **`p1kt_blk_iff`**: `ex_{u₀}(ξ)` is of class `(k, δ)` if and only if the representatives of `ξ`
  lie in `H^{k,δ}(ℝ × S¹)`.  No smallness of `ξ` is used.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "β" => Real.smoothTransition

variable {K : ℕ} (hK : 3 ≤ K)

/-! ## 1. Maps to `S²` read in `ℝ³` and in the charts -/

section Coe

variable {m : ℕ} {X : NodalSurface m} {w : X.S → S2} {x : X.S}

lemma p1kt_lbF_coe (Z q : S2) : lbF Z (q : E3) = extChartAt 𝓘(ℝ, E2) Z q := by
  rw [lbF, retr_coe]

lemma p1kt_mem_lbO {Z q : S2} (h : q ∈ (extChartAt 𝓘(ℝ, E2) Z).source) : (q : E3) ∈ lbO Z :=
  ⟨ne_zero_of_mem_unit_sphere q, by rw [mem_preimage, retr_coe]; exact h⟩

include hK in
/-- A map of class `H^k_loc` in `ℝ³` is of this class in every chart of `S²`. -/
theorem p1kt_hloc_chart (h : SobInvHloc K (fun y => (w y : E3)) x) {Z : S2}
    (hZ : w x ∈ (extChartAt 𝓘(ℝ, E2) Z).source) :
    SobInvHloc K (fun y => extChartAt 𝓘(ℝ, E2) Z (w y)) x :=
  p1kt_sobInvHloc_congr (p1kt_sobInvHloc_smooth_comp hK h (isOpen_lbO Z) (p1kt_mem_lbO hZ)
    (T := lbF Z) fun _ hy => (contDiffOn_lbF Z).contDiffAt ((isOpen_lbO Z).mem_nhds hy))
    (Eventually.of_forall fun y => p1kt_lbF_coe Z (w y))

include hK in
/-- **The memoir's local class from the class of the map to `ℝ³`.** -/
theorem p1kt_isHlocNear_of_coe (hw : ContinuousAt w x) (h : SobInvHloc K (fun y => (w y : E3)) x) :
    X.IsHlocNear (E := E2) K w x :=
  p1jc_isHlocNear_of hw (p1kt_hloc_chart hK h (mem_extChartAt_source _))

end Coe

/-! ## 2. The local class in charts and polar coordinates -/

section Charts

variable {m : ℕ} {X : NodalSurface m} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The class `SobInvAt` read in the chart at `c` gives the class `H^k_loc` at the points of
its source. -/
lemma p1kt_hloc_of_chart {c y : X.S} (hy : y ∈ (chartAt E2 c).source) {f : X.S → F}
    (h : SobInvAt sobInv_LE2 K (f ∘ (extChartAt 𝓘(ℝ, E2) c).symm) (extChartAt 𝓘(ℝ, E2) c y)) :
    SobInvHloc K f y := by
  have hφ : ∀ x ∈ (chartAt E2 c).source,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c) x := fun x hx =>
    (contMDiffOn_chart (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_source.mem_nhds hx)
  have hφs : ∀ w ∈ (chartAt E2 c).target,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c).symm w := fun w hw =>
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_target.mem_nhds hw)
  have e1 : (⇑(chartAt E2 c) : X.S → E2) = ⇑(extChartAt 𝓘(ℝ, E2) c) := by simp
  have e2 : (⇑(chartAt E2 c).symm : E2 → X.S) = ⇑(extChartAt 𝓘(ℝ, E2) c).symm := by simp
  exact (sobInvHloc_iff_chart sobInv_LE2 (chartAt E2 c) hφ hφs hy f).2 (by
    rw [e1, e2]; exact h)

/-- The class `SobInvAt` read in polar coordinates gives the class `H^k_loc`. -/
lemma p1kt_hloc_of_polar {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) {f : X.S → F}
    {p₀ : ℝ × ℝ} (ht : expPolar p₀ ∈ φ.target)
    (hS : SobInvAt saGL K (fun p => f (X.polar φ p)) p₀) : SobInvHloc K f (X.polar φ p₀) := by
  have hL : SobInvAt sobInv_Lℂ K (f ∘ φ.symm) (expPolar p₀) :=
    saG_sobInvAt_expPolar (F := f ∘ φ.symm) hS
  refine (sobInvHloc_iff_chart sobInv_Lℂ φ hφ.smooth hφ.smooth_symm (φ.map_target ht) f).2 ?_
  rw [φ.right_inv ht]; exact hL

end Charts

/-! ## 3. The class of a section -/

section Defs

variable {m : ℕ} {X : NodalSurface m}

/-- **The local class of a section `ξ` along `u₀` at `x`**: its reading in some chart of `S²` at
`u₀(x)` is of class `H^k_loc`. -/
def P1ktAt (K : ℕ) (u₀ : X.S → S2) (ξ : Section E2 X) (x : X.S) : Prop :=
  ∃ Z : S2, u₀ x ∈ (extChartAt 𝓘(ℝ, E2) Z).source ∧
    SobInvHloc K (fun y => tangentCoordChange 𝓘(ℝ, E2) (u₀ y) Z (u₀ y) (ξ y)) x

/-- **The class `(k, δ)` of a section `ξ` along `u₀` at `x`**, in some holomorphic polar coordinates
at `x`. -/
def P1ktEnd (K : ℕ) (δ : ℝ) (u₀ : X.S → S2) (ξ : Section E2 X) (x : X.S) : Prop :=
  ∃ φ, X.IsHolChart φ x ∧ P1WiEnd K δ fun p =>
    tangentCoordChange 𝓘(ℝ, E2) (u₀ (X.polar φ p)) (u₀ x) (u₀ (X.polar φ p)) (ξ (X.polar φ p)) - ξ x

/-- **The representatives of `ξ` in the atlas `A` lie in `H^{k,δ}(ℝ × S¹)`.** -/
def P1ktBlk {u₀ : X.S → S2} (A : SectionAtlas (E := E2) X u₀) (K : ℕ) (δ : ℝ)
    (ξ : Section E2 X) : Prop :=
  (∀ i k, P1WiH K δ (discRep A i k ξ)) ∧ ∀ j k, P1WiH K δ (neckRep A j k ξ)

end Defs

/-! ## 4. From the representatives to the class of the section -/

section Blk

variable {m : ℕ} {X : NodalSurface m} {u₀ : X.S → S2} {A : SectionAtlas (E := E2) X u₀}
  (hA : P1hiAt A) (hu : Continuous u₀) {ξ : Section E2 X} (hc : IsContSection u₀ ξ) {δ : ℝ}

include hA hu hc in
/-- The reading at the points of the discs `r² ≤ 3/16` is continuous. -/
lemma p1kt_rd_cont (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ KP) :
    ContinuousAt (p1nzRd u₀ (A.center i) ξ) (X.place (A.center i) (A.ε i) p) := by
  have h1 : ContinuousAt (secAt u₀ (A.center i) ξ) (X.discPt (A.center i) (A.ε i) p) :=
    continuousAt_secAt hu hc (hA.disc i p hp)
  have h2 : ContinuousAt (extChartAt 𝓘(ℝ, E2) (A.center i)).symm
      (X.place (A.center i) (A.ε i) p) :=
    continuousAt_extChartAt_symm'' (by rw [hA.onto]; exact mem_univ _)
  exact ContinuousAt.comp (g := secAt u₀ (A.center i) ξ) h1 h2

include hA hu hc in
/-- **The class of the section on the disc cores.** -/
theorem p1kt_disc_at (hb : P1ktBlk A K δ ξ) (i : Fin A.nd) {p₁ : ℝ × ℝ}
    (hp₁ : p₁.1 ^ 2 + (p₁.2 - 1 / 2) ^ 2 ≤ 1 / 16) :
    P1ktAt K u₀ ξ (X.discPt (A.center i) (A.ε i) p₁) := by
  have hd := fun k => hb.1 i k
  choose hδ v hv using hd
  have hd0 : 0 ≤ δ := hδ ⟨0, by simp⟩
  set c := A.center i
  set ε := A.ε i
  set g : E2 → E2 := p1nzRd u₀ c ξ
  set z := extChartAt 𝓘(ℝ, E2) c c
  have hk : ∀ k, (H.val (v k) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      sobInv_cut sobInv_LE2 g (crdL k) z ε := fun k =>
    (hv k).trans (Eventually.of_forall fun p => by
      simp only [discRep_eq_cU, cU_eq_p1nzRd, sobInv_cut, crdL_apply, sobInv_place_eq]
      rfl)
  have hℓ : ∀ ℓ : E2 →L[ℝ] ℝ, SobInvGood K (sobInv_cut sobInv_LE2 g ℓ z ε) := fun ℓ =>
    saG_good_of_ae hd0 _ ((saG_val_sum hd0 Finset.univ (fun k => ℓ (Module.finBasis ℝ E2 k))
      v hk).trans (Eventually.of_forall fun p => by
        simp only [sobInv_cut, crdL_apply]
        rw [saG_clm_expand ℓ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring))
  set w₁ := sobInv_pl sobInv_LE2 z ε p₁
  have hw₁ : w₁ = X.place c ε p₁ := (sobInv_place_eq X c ε p₁).symm
  have hcont : ContinuousAt g w₁ := by
    rw [hw₁]
    exact p1kt_rd_cont hA hu hc i (discD_sub_KP (mem_discD_of_core hp₁))
  have hAt : SobInvAt sobInv_LE2 K g w₁ :=
    saG_sobInvAt_of_cut hcont (mul_pos (A.ε_pos i) (by norm_num)) fun ℓ => saG_recentre (hℓ ℓ) hp₁
  refine ⟨u₀ c, hA.disc i p₁ (discD_sub_KP (mem_discD_of_core hp₁)), ?_⟩
  refine p1kt_hloc_of_chart (c := c) (by
    rw [← extChartAt_source (I := 𝓘(ℝ, E2))]; exact discPt_mem_source hA.onto _ _ _) ?_
  rw [extChartAt_discPt hA.onto, ← hw₁]
  exact hAt

include hu hc in
/-- **The class of the section on the necks.** -/
theorem p1kt_neck_at (hb : P1ktBlk A K δ ξ) (j : Fin A.nn) {p₀ : ℝ × ℝ}
    (hp₀ : A.s0 j + 1 ≤ p₀.1) : P1ktAt K u₀ ξ (X.polar (A.hol j) p₀) := by
  have hd := fun k => hb.2 j k
  choose hδ v hv using hd
  have hd0 : 0 ≤ δ := hδ ⟨0, by simp⟩
  set f : ℝ × ℝ → E2 := fun p => secAt u₀ (A.node j) ξ (X.polar (A.hol j) p)
  have hper : ∀ s t (n : ℤ), f (s, t + n) = f (s, t) := fun s t n => by
    simp only [f, polar_add_int]
  have hcont : ContinuousAt f p₀ := by
    have hU : {p : ℝ × ℝ | A.s0 j ≤ p.1} ∈ 𝓝 p₀ :=
      Filter.mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds
        (show A.s0 j < p₀.1 by linarith)) fun p (hp : A.s0 j < p.1) =>
        (le_of_lt hp : A.s0 j ≤ p.1)
    exact ContinuousAt.comp (g := secAt u₀ (A.node j) ξ)
      (continuousAt_secAt hu hc (A.neck_chart j p₀ (by linarith)).2)
      ((A.continuousOn_polar j).continuousAt hU)
  have hS : SobInvAt saGL K f p₀ := saG_neck_sobInvAt (c := ξ (A.node j)) hp₀ hper hcont hd0 v hv
  exact ⟨u₀ (A.node j), (A.neck_chart j p₀ (by linarith)).2,
    p1kt_hloc_of_polar (p1jc_holChart (A.isHol j)) (A.neck_chart j p₀ (by linarith)).1 hS⟩

include hA hu hc in
/-- **The class of the section off the nodal points.** -/
theorem p1kt_blk_at (hb : P1ktBlk A K δ ξ) {x : X.S} (hx : x ∉ X.nodalPts) : P1ktAt K u₀ ξ x := by
  rcases A.cover x with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · exact p1kt_disc_at hA hu hc hb i hp
  · obtain ⟨q, hq, h⟩ := A.node_nodal j
    exact absurd ⟨q, hq, h⟩ hx
  · exact p1kt_neck_at hu hc hb j hp

include hu hc in
/-- **The class of the section at the nodal points.** -/
theorem p1kt_blk_end (hb : P1ktBlk A K δ ξ) (j : Fin A.nn) : P1ktEnd K δ u₀ ξ (A.node j) := by
  have hd := fun k => hb.2 j k
  choose hδ v hv using hd
  have hd0 : 0 ≤ δ := hδ ⟨0, by simp⟩
  set f : ℝ × ℝ → E2 := fun p => secAt u₀ (A.node j) ξ (X.polar (A.hol j) p) with hf
  have hsh : ∀ k, (H.val (Neck.shH (A.s0 j) 0 (v k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      β (p.1 - A.s0 j) * (crd k (f p) - crd k (ξ (A.node j))) := fun k => by
    have h1 : (H.val (Neck.shH (A.s0 j) 0 (v k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun x => (H.val (v k) : ℝ × ℝ → ℝ) (Neck.shT (A.s0 j) 0 x) := Neck.val_shH _ _ _
    have h2 := (Neck.measurePreserving_shT (A.s0 j) 0).quasiMeasurePreserving.ae_eq_comp (hv k)
    refine h1.trans (h2.trans (Eventually.of_forall fun p => ?_))
    obtain ⟨n, hn⟩ := Neck.rot_int 0 p.2
    simp only [Function.comp, Neck.shT, p1nz_neckRep_eq]
    rw [hn, polar_add_int, sub_zero, sub_add_cancel]
  refine ⟨A.hol j, A.isHol j, p1wi_end_of hd0 (s₀ := A.s0 j + 1) (fun p hp => ?_)
    (fun s t _ => by simp only [NodalSurface.polar_add_one]) fun ℓ => ?_⟩
  · have hU : {p : ℝ × ℝ | A.s0 j ≤ p.1} ∈ 𝓝 p :=
      Filter.mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds
        (show A.s0 j < p.1 by linarith)) fun p (hp : A.s0 j < p.1) =>
        (le_of_lt hp : A.s0 j ≤ p.1)
    exact (ContinuousAt.comp (g := secAt u₀ (A.node j) ξ)
      (continuousAt_secAt hu hc (A.neck_chart j p (by linarith)).2)
      ((A.continuousOn_polar j).continuousAt hU)).sub continuousAt_const
  · have hs := saG_val_sum hd0 Finset.univ (fun k => ℓ (Module.finBasis ℝ E2 k))
      (fun k => Neck.shH (A.s0 j) 0 (v k)) hsh
    have h1 : P1WiH K δ fun p : ℝ × ℝ => β (p.1 - A.s0 j) * ℓ (f p - ξ (A.node j)) := by
      refine P1WiH.congr ⟨hd0, _, hs⟩ (Eventually.of_forall fun p => ?_)
      beta_reduce
      rw [saG_clm_expand ℓ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_sub]
      ring
    refine ((h1.cut (A.s0 j + 1)).congr' fun p => ?_).memH
    exact p1wi_beta_mul (by linarith) _

end Blk

/-! ## 5. From the class of the section to the class of the map -/

section Ex

variable {m : ℕ} {X : NodalSurface m} {u₀ w : X.S → S2} (hu : Continuous u₀)
  {ξ : Section E2 X} (hw : ∀ y, p1NLoc.ex ⟨u₀ y, ξ y⟩ = w y) {δ : ℝ} {x : X.S}

/-- `ex_{u₀}(ξ)` in the charts of `S²` and in `ℝ³`. -/
lemma p1kt_ex_read {Z q : S2} (hq : q ∈ (extChartAt 𝓘(ℝ, E2) Z).source) (v : E2) :
    ((p1NLoc.ex ⟨q, v⟩ : S2) : E3) =
      p1g18Phi Z (extChartAt 𝓘(ℝ, E2) Z q, tangentCoordChange 𝓘(ℝ, E2) q Z q v) := by
  have h := p1g18Phi_ex Z (extChartAt 𝓘(ℝ, E2) Z q) v
  rw [(extChartAt 𝓘(ℝ, E2) Z).left_inv hq] at h
  exact h

include hu hw in
/-- **`ex_{u₀}(ξ)` is continuous** for a continuous section `ξ`. -/
theorem p1kt_ex_cont (hc : IsContSection u₀ ξ) : Continuous w := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hx : u₀ x ∈ (extChartAt 𝓘(ℝ, E2) (u₀ x)).source := mem_extChartAt_source _
  have h1 : ContinuousAt (fun y => p1g18Phi (u₀ x) (extChartAt 𝓘(ℝ, E2) (u₀ x) (u₀ y),
      tangentCoordChange 𝓘(ℝ, E2) (u₀ y) (u₀ x) (u₀ y) (ξ y))) x :=
    ContinuousAt.comp (g := p1g18Phi (u₀ x)) (contDiff_p1g18Phi _).continuous.continuousAt
      ((ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E2) (u₀ x)) (continuousAt_extChartAt _)
        hu.continuousAt).prodMk (hc x))
  refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 (h1.congr ?_)
  filter_upwards [hu.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (u₀ x)).mem_nhds hx)] with y hy
  exact (p1kt_ex_read hy (ξ y)).symm.trans (congrArg Subtype.val (hw y))

include hK hu hw in
/-- **The local class of `ex_{u₀}(ξ)`.** -/
theorem p1kt_ex_hloc (hux : X.IsHlocNear (E := E2) K u₀ x) (h : P1ktAt K u₀ ξ x) :
    SobInvHloc K (fun y => (w y : E3)) x := by
  obtain ⟨Z, hZ, h⟩ := h
  have h1 := p1kt_sobInvHloc_pair
    (p1kt_hloc_chart hK (p1kt_hloc_of_isHlocNear hK hu hux) hZ) h
  refine p1kt_sobInvHloc_congr (p1kt_sobInvHloc_smooth_comp hK h1 isOpen_univ (mem_univ _)
    (T := p1g18Phi Z) fun _ _ => (contDiff_p1g18Phi Z).contDiffAt) ?_
  filter_upwards [hu.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) Z).mem_nhds hZ)] with y hy
  exact (p1kt_ex_read hy (ξ y)).symm.trans (congrArg Subtype.val (hw y))

/-- **The class at a nodal point from the class at the end, in one chart of `S²`.** -/
theorem p1kt_isClassNear_of_end (hK : 3 ≤ K) {w : X.S → S2} (hwc : Continuous w) {φ}
    (hφ : X.IsHolChart φ x) {Z : S2} (hZ : w x ∈ (extChartAt 𝓘(ℝ, E2) Z).source)
    (h : P1WiEnd K δ fun p =>
      extChartAt 𝓘(ℝ, E2) Z (w (X.polar φ p)) - extChartAt 𝓘(ℝ, E2) Z (w x)) :
    X.IsClassNear (E := E2) K δ w x := by
  set ψ := extChartAt 𝓘(ℝ, E2) Z with hψ
  have hO : IsOpen (ψ.target ∩ ψ.symm ⁻¹' (extChartAt 𝓘(ℝ, E2) (w x)).source) :=
    (continuousOn_extChartAt_symm Z).isOpen_inter_preimage (isOpen_extChartAt_target Z)
      (isOpen_extChartAt_source (w x))
  have hg : ContinuousAt (fun y => ψ (w y)) x :=
    ContinuousAt.comp (g := ψ) (continuousAt_extChartAt' (by simpa [hψ] using hZ)) hwc.continuousAt
  have h4 := p1kt_end_comp hK (F := fun p => ψ (w (X.polar φ p))) (F₀ := ψ (w x))
    (fun U hU => p1hi_polar_lim (g := fun y => ψ (w y)) hg hφ hU) h
    (T := fun v => extChartAt 𝓘(ℝ, E2) (w x) (ψ.symm v)) (by
      filter_upwards [hO.mem_nhds ⟨ψ.map_source hZ, by
        rw [mem_preimage, ψ.left_inv hZ]; exact mem_extChartAt_source _⟩] with v hv
      have h5 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ψ.symm v :=
        ((contMDiffOn_extChartAt_symm (n := ∞) Z) v hv.1).contMDiffAt
          ((isOpen_extChartAt_target Z).mem_nhds hv.1)
      exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := extChartAt 𝓘(ℝ, E2) (w x)) v
        (contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hv.2)) h5))
  have ht0 : (0 : ℂ) ∈ φ.target := by rw [← hφ.2.1]; exact φ.map_source hφ.1
  obtain ⟨s₁, hs₁⟩ := p1hi_polar_lim (g := fun y => (w y, w y)) (hwc.prodMk hwc).continuousAt hφ
    (prod_mem_nhds ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) Z).mem_nhds hZ)
      (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) (w x)))
  obtain ⟨s₂, hs₂⟩ := AreaR.areaR_exists_s_mem (φ.open_target.mem_nhds ht0)
  obtain ⟨s₃, -, -, h3⟩ := h4
  set s := max s₃ (max s₁ s₂)
  refine ⟨φ, hφ, s, fun p hp => ⟨hs₂ p (((le_max_right _ _).trans (le_max_right _ _)).trans hp),
    (hs₁ p (((le_max_left _ _).trans (le_max_right _ _)).trans hp)).2⟩, fun ℓ => ?_⟩
  refine ((h3 s (le_max_left _ _) ℓ).congr' fun p => ?_).memH
  by_cases hp : p.1 ≤ s
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  · have h7 : w (X.polar φ p) ∈ ψ.source := (hs₁ p (((le_max_left _ _).trans
      (le_max_right _ _)).trans (not_le.1 hp).le)).1
    beta_reduce
    rw [ψ.left_inv h7, ψ.left_inv hZ]

include hK hu hw in
/-- **The class `(k, δ)` of `ex_{u₀}(ξ)` at a nodal point `x` with `u₀(x) = e₂`.** -/
theorem p1kt_ex_class (hδ : 0 ≤ δ) (hreg : P1jcReg X K δ u₀) (hc : IsContSection u₀ ξ)
    (hx : x ∈ X.nodalPts) (h2 : u₀ x = pt 2) (h : P1ktEnd K δ u₀ ξ x) :
    X.IsClassNear (E := E2) K δ w x := by
  obtain ⟨φ, hφ, h⟩ := h
  have hwc := p1kt_ex_cont hu hw hc
  set ψ := extChartAt 𝓘(ℝ, E2) (pt 2 : S2) with hψ
  have hc2 : p1lCen ((pt 2 : S2) : E3) = ((pt 2 : S2) : E3) := p1lCen_eq_pt (by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (pt 2 : S2)]; norm_num)
  have hs2 : (pt 2 : S2) ∈ ψ.source := mem_extChartAt_source _
  have key : ∀ q v, q ∈ ψ.source → p1lCen q = ((pt 2 : S2) : E3) →
      p1NLoc.ex ⟨q, v⟩ ∈ ψ.source ∧ ψ (p1NLoc.ex ⟨q, v⟩) =
        ψ q + tangentCoordChange 𝓘(ℝ, E2) q (pt 2 : S2) q v := fun q v hq hqc => by
    rw [p1NLoc_chart hq hqc v]
    exact ⟨ψ.map_target (by rw [S2_target]; trivial), ψ.right_inv (by rw [S2_target]; trivial)⟩
  have hev : ∀ᶠ y in 𝓝 x, u₀ y ∈ ψ.source ∧ p1lCen (u₀ y) = ((pt 2 : S2) : E3) := by
    have h4 : ∀ᶠ q in 𝓝 (u₀ x), q ∈ ψ.source ∧ p1lCen q = ((pt 2 : S2) : E3) := by
      rw [h2]
      have h5 : ContinuousAt (fun q : S2 => inner ℝ (q : E3) ((pt 2 : S2) : E3)) (pt 2) :=
        (continuous_subtype_val.inner continuous_const).continuousAt
      have h6 : (1 / 2 : ℝ) < inner ℝ ((pt 2 : S2) : E3) ((pt 2 : S2) : E3) := by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (pt 2 : S2)]; norm_num
      filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2)).mem_nhds hs2,
        h5.eventually (lt_mem_nhds h6)] with q h7 h8
      exact ⟨h7, p1lCen_eq_pt h8.le⟩
    exact hu.continuousAt.eventually h4
  have hwx := key _ (ξ x) hs2 hc2
  rw [tangentCoordChange_self hs2] at hwx
  have hwx' : p1NLoc.ex ⟨pt 2, ξ x⟩ = w x := by
    have h7 := hw x
    rw [h2] at h7
    exact h7
  rw [hwx'] at hwx
  obtain ⟨s₁, hs₁⟩ := p1hi_polar_lim (g := fun y => y) continuousAt_id hφ hev
  have h1 := p1kt_end_map hK hδ hreg hx hφ (Z := pt 2) (by rw [h2]; exact hs2)
  refine p1kt_isClassNear_of_end hK hwc hφ hwx.1 ((h1.add h).congr (s₁ := s₁) fun p hp => ?_)
  obtain ⟨h5, h6⟩ := hs₁ p hp
  have h8 := (key _ (ξ (X.polar φ p)) h5 h6).2
  rw [hw] at h8
  change _ = ψ (w (X.polar φ p)) - ψ (w x)
  rw [h8, hwx.2]
  simp only [h2]
  abel

end Ex

/-! ## 6. The equivalence -/

section Iff

variable {m : ℕ} {X : NodalSurface m} {u₀ w : X.S → S2} {A : SectionAtlas (E := E2) X u₀}
  (hA : P1hiAt A) {δ : ℝ} (hδ : 0 ≤ δ) (hu : P1jcReg X K δ u₀) {ξ : Section E2 X}
  (hc : IsContSection u₀ ξ) (hw : ∀ y, p1NLoc.ex ⟨u₀ y, ξ y⟩ = w y)

include hK hA hδ hu hc hw in
/-- **`ex_{u₀}(ξ)` is of class `(k, δ)`** if the representatives of `ξ` lie in `H^{k,δ}(ℝ × S¹)`. -/
theorem p1kt_ex_reg (hb : P1ktBlk A K δ ξ) : P1jcReg X K δ w := by
  have hwc := p1kt_ex_cont hu.continuous hw hc
  refine ⟨hwc, fun p hp x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨j, rfl⟩ := A.nodal_node p hp x hx
    exact p1kt_ex_class hK hu.continuous hw hδ hu hc ⟨p, hp, hx⟩ (hA.node2 j)
      (p1kt_blk_end hu.continuous hc hb j)
  · exact p1kt_isHlocNear_of_coe hK hwc.continuousAt (p1kt_ex_hloc hK hu.continuous hw
      (hu.regular x hx) (p1kt_blk_at hA hu.continuous hc hb fun ⟨p, hp, h⟩ => hx p hp h))

include hK hA hδ hu hc hw in
/-- **The class of the map and of the section**: for `u₀` of class `(k, δ)`, `k ≥ 3`, and a
continuous section `ξ` along `u₀`, the map `ex_{u₀}(ξ)` is of class `(k, δ)` if and only if all
representatives of `ξ` in the atlas `A` lie in `H^{k,δ}(ℝ × S¹)`. -/
theorem p1kt_blk_iff : P1jcReg X K δ w ↔ P1ktBlk A K δ ξ := by
  refine ⟨fun hr => ?_, p1kt_ex_reg hK hA hδ hu hc hw⟩
  have hw' : ∀ y, w y ∈ p1NLocImg (u₀ y) := fun y => by
    rw [← hw y]; exact p1NLocEx_mem_img _ _
  have e : ξ = p1hiSec u₀ w := funext fun y => by
    rw [p1hiSec, ← hw y]; exact (p1NLocInv_ex _ _).symm
  rw [e]
  exact ⟨fun i k => ⟨hδ, p1kt_disc hK hA hu hr hw' i k hδ⟩,
    fun j k => ⟨hδ, p1kt_neck hK hA hu hr hw' hδ j k⟩⟩

end Iff

end GWMemoir
