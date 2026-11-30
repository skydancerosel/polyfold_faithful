import GWMemoir.LocAddBlkMul

/-!
# Small sections: the pointwise facts and the continuity of `τ ∘ η`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), on
`sphere3`, `Q = S²`, at `u = id`, for `ex' = φ_l^*ex`.  A section `η` is *small* (`LbSmall`) if
`‖c̃_i(place p)‖ ≤ min(lbE0 / 2, lbE1)` on `KP` for every disc `i`.

* `lbSmall_of_norm`: a section represented by `v` with `‖v‖ < lbR` is small (`s2_sup_bound`);
* for a small `η` and every `y`: `ex'(y, η y)` lies in the hemisphere of `y` (`lbSmall_hemi`),
  `φ_l(ex(y, η y))` lies in the hemisphere of `φ_l(y)` (`lbSmall_hw`), the transport at
  `τ_y(η y)` is invertible (`lbSmall_unit`), and the bump of length `lbEN` is `1` at `η y`
  (`lbSmall_bump`);
* **`lb_isCont_tau`**, **`lb_isCont_tauI`**: `τ ∘ η` and `τ⁻¹ ∘ η` are continuous where the
  hemisphere conditions hold at every point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {l : ℝ} (hl : 0 < l)

/-! ## 1. Chart readings at a disc point -/

section Disc

variable (z : S2)

lemma lbv_s2C (η : Section E2 sphere3) (x : E2) :
    lbv z (x, s2C z η x) = η (lbq z x) := s2C_tcc z η x

/-- `lbT` reads `τ ∘ η`. -/
lemma lbT_s2C (η : Section E2 sphere3) (x : E2)
    (hv : (mobL hl).ex ⟨lbq z x, lbv z (x, s2C z η x)⟩ ∈ ncM_hemi (lbq z x)) :
    lbT z l (x, s2C z η x) = s2C z (fun y => lacTau (mobL hl) y (η y)) x := by
  have e := lbT_eq hl z (x, s2C z η x) hv
  rw [lbv_s2C] at e
  rw [e]
  rfl

/-- `lbTI` reads `τ⁻¹ ∘ η`. -/
lemma lbTI_s2C (η : Section E2 sphere3) (x : E2)
    (hw : (mobAut hl).φ (ncM_ex ⟨lbq z x, lbv z (x, s2C z η x)⟩) ∈
      ncM_hemi ((mobAut hl).φ (lbq z x))) :
    lbTI z l (x, s2C z η x) = s2C z (fun y => (mobAut hl).lbTauI y (η y)) x := by
  have e := lbTI_eq hl z (x, s2C z η x) hw
  rw [lbv_s2C] at e
  rw [e]
  rfl

/-- On the good set `φ_l(ex(q, v))` lies in the hemisphere of `φ_l(q)`. -/
lemma lb_hw {xc : E2 × E2} (h : xc ∈ lbU hl z) :
    (mobAut hl).φ (ncM_ex ⟨lbq z xc.1, lbv z xc⟩) ∈ ncM_hemi ((mobAut hl).φ (lbq z xc.1)) := by
  have h5 := h.2.2.2.2
  rw [lbY2_eq hl, s2Inc_eq, ← mobAut_φ_coe hl] at h5
  exact h5

end Disc

/-! ## 2. Small sections -/

section Small

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hD : DiscsInChartsAt (mobAut hl).φ A)

/-- The smallness bound. -/
def lbEs : ℝ := min (lbE0 hl hD / 2) (lbE1 hl hD)

lemma lbEs_pos : 0 < lbEs hl hD := lt_min (by linarith [lbE0_pos hl hD]) (lbE1_pos hl hD)

/-- The radius of the ball. -/
def lbR : ℝ := lbEs hl hD / (s2SupK A + 1)

lemma lbR_pos : 0 < lbR hl hD :=
  div_pos (lbEs_pos hl hD) (by linarith [s2SupK_nonneg A])

/-- **`η` is small**: `‖c̃_i(place p)‖ ≤ min(lbE0 / 2, lbE1)` on `KP`. -/
def LbSmall (η : Section E2 sphere3) : Prop :=
  ∀ i, ∀ p ∈ KP, ‖s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ lbEs hl hD

/-- **A section represented by `v` with `‖v‖ < lbR` is small.** -/
lemma lbSmall_of_norm {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    {η : Section E2 sphere3} (hc : IsContSection ncMU η) {v : (blocks A δ h0 hmono) 0}
    (hr : IsRep η v) (hv : ‖v‖ < lbR hl hD) : LbSmall hl hD η := by
  intro i p hp
  have hK := s2SupK_nonneg A
  have h1 : ‖v‖ * (s2SupK A + 1) < lbEs hl hD := (lt_div_iff₀ (by linarith)).1 hv
  refine (s2_sup_bound hc hr i hp).trans ?_
  nlinarith [norm_nonneg v]

variable {hl hD}

lemma LbSmall.mem {η : Section E2 sphere3} (h : LbSmall hl hD η) (i : Fin A.nd) {p : ℝ × ℝ}
    (hp : p ∈ KP) :
    (sphere3.place (A.center i) (A.ε i) p,
      s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)) ∈ lbU hl (A.center i) :=
  lbE0_spec hl hD hp ((h i p hp).trans ((min_le_left _ _).trans
    (by linarith [lbE0_pos hl hD])))

lemma LbSmall.le_half {η : Section E2 sphere3} (h : LbSmall hl hD η) (i : Fin A.nd)
    {p : ℝ × ℝ} (hp : p ∈ KP) :
    ‖s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ lbE0 hl hD / 2 :=
  (h i p hp).trans (min_le_left _ _)

/-- For a small `η`, `ex'(y, η y)` lies in the hemisphere of `y`. -/
lemma lbSmall_hemi {η : Section E2 sphere3} (h : LbSmall hl hD η) (y : sphere3.S) :
    (mobL hl).ex ⟨y, η y⟩ ∈ ncM_hemi y := by
  obtain ⟨i, p, hp, rfl⟩ := lb_cover A y
  have h1 := lb_hemi hl (A.center i) (h.mem i (discD_sub_KP hp))
  rw [lbv_s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)] at h1
  exact h1

/-- For a small `η`, `φ_l(ex(y, η y))` lies in the hemisphere of `φ_l(y)`. -/
lemma lbSmall_hw {η : Section E2 sphere3} (h : LbSmall hl hD η) (y : sphere3.S) :
    (mobAut hl).φ (ncM_ex ⟨y, η y⟩) ∈ ncM_hemi ((mobAut hl).φ y) := by
  obtain ⟨i, p, hp, rfl⟩ := lb_cover A y
  have h1 := lb_hw hl (A.center i) (h.mem i (discD_sub_KP hp))
  rw [lbv_s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)] at h1
  exact h1

/-- For a small `η`, the transport at `τ_y(η y)` is invertible. -/
lemma lbSmall_unit {η : Section E2 sphere3} (h : LbSmall hl hD η) (y : sphere3.S) :
    IsUnit (ncM_localAddition.transport jStd y (lacTau (mobL hl) y (η y))) := by
  obtain ⟨i, p, hp, rfl⟩ := lb_cover A y
  have hm := h.mem i (discD_sub_KP hp)
  have hv := lb_hemi hl (A.center i) hm
  have hG := hm.2.1
  rw [lbT_s2C hl (A.center i) η (sphere3.place (A.center i) (A.ε i) p) hv] at hG
  exact isUnit_transport_of_s2Gam jStd (A.center i) (fun y => lacTau (mobL hl) y (η y))
    (x := sphere3.place (A.center i) (A.ε i) p) hG.1 hG.2

/-- For a small `η`, the bump of length `lbEN` is `1` at `η y`. -/
lemma lbSmall_bump {η : Section E2 sphere3} (h : LbSmall hl hD η) (y : sphere3.S) :
    ‖incD y (η y)‖ ≤ lbEN hl hD / 2 := by
  obtain ⟨i, p, hp, rfl⟩ := lb_cover A y
  have h1 := lbE1_spec hl hD (i := i) (discD_sub_KP hp) ((h i p (discD_sub_KP hp)).trans
    (min_le_right _ _))
  have e := fderiv_s2Inc_apply (A.center i)
    (sphere3.place (A.center i) (A.ε i) p,
      s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p))
  rw [lbv_s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)] at e
  change ‖fderiv ℝ (s2Inc (A.center i)) (sphere3.place (A.center i) (A.ε i) p)
    (s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p))‖ < _ at h1
  rw [e] at h1
  exact h1.le

end Small

/-! ## 3. Continuity -/

section Cont

/-- Points read in the chart at `x` itself. -/
lemma lb_chart_pt (η : Section E2 sphere3) (x y : S2) (hy : y ∈ (extChartAt 𝓘(ℝ, E2) x).source)
    (P : S2 → E2 → Prop) (h : P y (η y)) :
    P (lbq x (extChartAt 𝓘(ℝ, E2) x y))
      (lbv x (extChartAt 𝓘(ℝ, E2) x y, tangentCoordChange 𝓘(ℝ, E2) y x y (η y))) := by
  have hq : (extChartAt 𝓘(ℝ, E2) x).symm (extChartAt 𝓘(ℝ, E2) x y) = y :=
    (extChartAt 𝓘(ℝ, E2) x).left_inv hy
  change P ((extChartAt 𝓘(ℝ, E2) x).symm (extChartAt 𝓘(ℝ, E2) x y))
    (tangentCoordChange 𝓘(ℝ, E2) x ((extChartAt 𝓘(ℝ, E2) x).symm (extChartAt 𝓘(ℝ, E2) x y))
      ((extChartAt 𝓘(ℝ, E2) x).symm (extChartAt 𝓘(ℝ, E2) x y))
      (tangentCoordChange 𝓘(ℝ, E2) y x y (η y)))
  rw [hq, s2_tcc_inv x y hy]
  exact h

/-- A section read by chart functions continuous at the centre is continuous. -/
lemma lb_isCont_of_chart {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    (T : S2 → E2 → E2) (F : S2 → E2 × E2 → E2)
    (hF : ∀ x y, y ∈ (extChartAt 𝓘(ℝ, E2) x).source →
      F x (extChartAt 𝓘(ℝ, E2) x y, tangentCoordChange 𝓘(ℝ, E2) y x y (η y)) =
        tangentCoordChange 𝓘(ℝ, E2) y x y (T y (η y)))
    (hFc : ∀ x, ContinuousAt (F x)
      (extChartAt 𝓘(ℝ, E2) x x, tangentCoordChange 𝓘(ℝ, E2) x x x (η x))) :
    IsContSection ncMU (fun y => T y (η y)) := by
  intro x
  have h1 : ContinuousAt (fun y => (extChartAt 𝓘(ℝ, E2) x y,
      tangentCoordChange 𝓘(ℝ, E2) y x y (η y))) x :=
    (continuousAt_extChartAt x).prodMk (hc x)
  refine ((hFc x).comp_of_eq h1 rfl).congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) x] with y hy
  exact hF x y hy

/-- **`τ ∘ η` is continuous** where `ex'(y, η y)` lies in the hemisphere of `y` for all `y`. -/
theorem lb_isCont_tau {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    (hv : ∀ y, (mobL hl).ex ⟨y, η y⟩ ∈ ncM_hemi y) :
    IsContSection ncMU (fun y => lacTau (mobL hl) y (η y)) := by
  refine lb_isCont_of_chart hc (lacTau (mobL hl)) (fun z => lbT z l) (fun x y hy => ?_)
    fun x => ?_
  · rw [lbT_eq hl x (extChartAt 𝓘(ℝ, E2) x y, tangentCoordChange 𝓘(ℝ, E2) y x y (η y))
      (lb_chart_pt η x y hy (fun q v => (mobL hl).ex ⟨q, v⟩ ∈ ncM_hemi q)
      (hv y))]
    exact lb_chart_pt η x y hy (fun q v => tangentCoordChange 𝓘(ℝ, E2) q x q
      (lacTau (mobL hl) q v) = tangentCoordChange 𝓘(ℝ, E2) y x y (lacTau (mobL hl) y (η y)))
      rfl
  · refine (contDiffAt_lbT hl x (xc := (extChartAt 𝓘(ℝ, E2) x x,
      tangentCoordChange 𝓘(ℝ, E2) x x x (η x))) ?_).continuousAt
    rw [lbY_eq hl, s2Inc_eq]
    exact lb_chart_pt η x x (mem_extChartAt_source x)
      (fun q v => (mobL hl).ex ⟨q, v⟩ ∈ ncM_hemi q) (hv x)

/-- `τ⁻¹ ∘ η` is continuous where `φ_l(ex(y, η y))` lies in the hemisphere of `φ_l(y)`. -/
theorem lb_isCont_tauI {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    (hw : ∀ y, (mobAut hl).φ (ncM_ex ⟨y, η y⟩) ∈ ncM_hemi ((mobAut hl).φ y)) :
    IsContSection ncMU (fun y => (mobAut hl).lbTauI y (η y)) := by
  refine lb_isCont_of_chart hc (mobAut hl).lbTauI (fun z => lbTI z l) (fun x y hy => ?_)
    fun x => ?_
  · rw [lbTI_eq hl x (extChartAt 𝓘(ℝ, E2) x y, tangentCoordChange 𝓘(ℝ, E2) y x y (η y))
      (lb_chart_pt η x y hy
      (fun q v => (mobAut hl).φ (ncM_ex ⟨q, v⟩) ∈ ncM_hemi ((mobAut hl).φ q)) (hw y))]
    exact lb_chart_pt η x y hy (fun q v => tangentCoordChange 𝓘(ℝ, E2) q x q
      ((mobAut hl).lbTauI q v) = tangentCoordChange 𝓘(ℝ, E2) y x y ((mobAut hl).lbTauI y (η y)))
      rfl
  · refine (contDiffAt_lbTI hl x (xc := (extChartAt 𝓘(ℝ, E2) x x,
      tangentCoordChange 𝓘(ℝ, E2) x x x (η x))) ?_).continuousAt
    rw [lbY2_eq hl, s2Inc_eq, ← mobAut_φ_coe hl]
    exact lb_chart_pt η x x (mem_extChartAt_source x)
      (fun q v => (mobAut hl).φ (ncM_ex ⟨q, v⟩) ∈ ncM_hemi ((mobAut hl).φ q)) (hw x)

end Cont

end GWMemoir
