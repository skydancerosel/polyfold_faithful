import GWMemoir.NTObjCoreArea
import GWMemoir.P1NZeroPos

/-!
# The area of `M_κ ∘ exp_{c.fold}(η)` on the main components of a tree

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.1 (p. 3), for
the nodal charts on a tree of round spheres; the generalization of `GWMemoir.P1NZeroPos` from the
main sphere of `twoSpheres` to every main component of a tree which carries a nodal point.  The
centre is standard (`NTOCStd`): the identity on the main component `v`, whose nodal point is
`comp v e₂`; `M = p1Mob κ` is a Möbius map.

## The argument (as in `GWMemoir.P1NZeroPos`, on the component `v`)

* `ntocN C`, a closed disc about `e₂` in the coordinate `σ₋₁` which contains the necks
  `s ≥ s₀ + 1` at the nodal point of `v` (`ntoc_neck_mem`); a point of `v` outside it lies in a
  disc core (`ntoc_cover`);
* `U = {d₀ < dist(·, -e₂)}` on `v`, a cut-off `β = 1` near `ntocN C`, and the charts at
  `comp v (±e₂)` of the tree and at `-M(∓e₂)` of `S²` on the two closed pieces;
* the robust positivity of `p1na_col_exists_rho`, the `C¹`-closeness on the disc cores
  (**`ntoc_exists_close`**) and the `C⁰`-closeness on the necks (**`ntoc_exists_close_neck`**),
  and the interpolation `P1NAInterp.area_pos_of_holo_col`.

## Main statements

* **`ntoc_exists_area_main_at`**: for a main component `v` with a nodal point there is `r > 0`
  such that for every continuous section `η` represented by `v` with `‖v‖ < r` the area of
  `M_κ ∘ exp_{c.fold}(η)` on `v` is positive; `0 < δ₀ < 2π`;
* **`ntoc_exists_area_main`**: one radius for all such components.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open S2Q

/-! ## 1. Components and the centre on a main component -/

section Comp

variable {m : ℕ} {T : SphTree m}

/-- **The connected component of a point of the component `v` is the component `v`.** -/
theorem ntoc_connectedComponent_eq (v : Fin (T.k + 1)) (z : S2) :
    connectedComponent (NTSph.comp T.k v z) = range (NTSph.comp T.k v) :=
  (ntoc_connectedComponent_sub v z).antisymm
    ((isConnected_range (NTSph.continuous_comp T.k v)).isPreconnected.subset_connectedComponent
      ⟨z, rfl⟩)

variable {c : NTCentre T} (hstd : NTOCStd c)

include hstd in
/-- On a main component, `M ∘ c.fold` is `M`. -/
lemma ntoc_w0_comp {v : Fin (T.k + 1)} (hv : v ∈ c.main) (M : S2 → S2) :
    (fun z => M (c.fold z)) ∘ NTSph.comp T.k v = M :=
  funext fun y => by simp only [Function.comp_apply, c.fold_comp_apply, hstd v hv, id]

include hstd in
lemma ntoc_w0_mfderiv {v : Fin (T.k + 1)} (hv : v ∈ c.main) (M : S2 → S2) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z => M (c.fold z)) (NTSph.comp T.k v y) : E2 →L[ℝ] E2) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M y := by
  rw [NTSph.mfderiv_comp_eq, ntoc_w0_comp hstd hv]

include hstd in
/-- **`M_κ ∘ c.fold` is holomorphic on a main component.** -/
lemma ntoc_w0_holo {v : Fin (T.k + 1)} (hv : v ∈ c.main) (κ : p1Conf3) (y : S2) (w : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z => p1Mob κ (c.fold z)) (NTSph.comp T.k v y)
        (T.X.j.J (NTSph.comp T.k v y) w) =
      jStdMap (p1Mob κ (c.fold (NTSph.comp T.k v y)))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z => p1Mob κ (c.fold z)) (NTSph.comp T.k v y) w) := by
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z => p1Mob κ (c.fold z)) (NTSph.comp T.k v y)
      ((NTSph.ntJ T.k).J (NTSph.comp T.k v y) w) = _
  rw [ntoc_w0_mfderiv hstd hv, NTSph.ntJ_comp, c.fold_comp_apply, hstd v hv, id]
  exact (p1Mob_holo κ y w).symm

include hstd in
/-- **`M_κ ∘ c.fold` has injective differential on a main component.** -/
lemma ntoc_w0_inj {v : Fin (T.k + 1)} (hv : v ∈ c.main) (κ : p1Conf3) (y : S2) {w : E2}
    (hw : w ≠ 0) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z => p1Mob κ (c.fold z)) (NTSph.comp T.k v y) w ≠ 0 := by
  rw [ntoc_w0_mfderiv hstd hv]
  exact p1Mob_mfderiv_ne κ y hw

include hstd in
/-- The points of a main component off `e₂` are not nodal. -/
lemma ntoc_main_not_nodal {v : Fin (T.k + 1)} (hv : v ∈ c.main) {y : S2} (hy : y ≠ pt 2) :
    NTSph.comp T.k v y ∉ T.X.nodalPts := fun hn => by
  rcases T.nodal_on_comp hn with h | h
  · exact hy h
  · have hn' : T.endPt (v, false) ∈ T.X.nodalPts := by rw [SphTree.endPt, ← h]; exact hn
    exact Bool.false_ne_true (ntoc_main_sgn hstd (vb := (v, false)) hv hn')

end Comp

/-! ## 2. The neck region of a main component -/

section Neck

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- A radius which bounds `e^{-2π(s₀ + 1)}` for all necks. -/
def ntocRho : ℝ := ∑ j : Fin C.A.nn, Real.exp (-2 * Real.pi * (C.A.s0 j + 1))

/-- The closed disc of radius `ntocRho` about `e₂` in the coordinate `σ₋₁`. -/
def ntocN : Set S2 := nodeU_chart.symm '' closedBall (0 : ℂ) (ntocRho C)

lemma ntocRho_nonneg : 0 ≤ ntocRho C := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

lemma ntoc_isCompact_N : IsCompact (ntocN C) :=
  (isCompact_closedBall 0 _).image (contMDiff_holChart_symm (-1) (by norm_num)).continuous

lemma ntoc_pt2_mem : (pt 2 : S2) ∈ ntocN C :=
  ⟨0, mem_closedBall_self (ntocRho_nonneg C), nodeSa_chi_symm_zero⟩

lemma ntoc_N_ne {y : S2} (hy : y ∈ ntocN C) : y ≠ -pt 2 := by
  obtain ⟨z, -, rfl⟩ := hy
  exact (nodeSa_mem_chi_source_iff _).1 (nodeSa_chi_symm_mem z)

/-- The necks `s ≥ s₀ + 1` at a nodal point `comp v e₂` lie in `comp v (ntocN C)`. -/
lemma ntoc_neck_mem (j : Fin C.A.nn) {v : Fin (T.k + 1)} (hj : C.A.node j = T.endPt (v, true))
    {p : ℝ × ℝ} (hp : C.A.s0 j + 1 ≤ p.1) :
    ∃ y ∈ ntocN C, T.X.polar (C.A.hol j) p = NTSph.comp T.k v y := by
  refine ⟨nodeU_chart.symm (expPolar p), ⟨expPolar p, ?_, rfl⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_expPolar]
    refine le_trans (Real.exp_le_exp.2 ?_)
      (Finset.single_le_sum (f := fun j : Fin C.A.nn => Real.exp (-2 * Real.pi * (C.A.s0 j + 1)))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j))
    nlinarith [Real.pi_pos]
  · exact ntoc_polar_eq C.hA j hj p

variable (hstd : NTOCStd c)

include hstd in
/-- **A point of a main component outside the neck region lies in a disc core.** -/
lemma ntoc_cover {v : Fin (T.k + 1)} (hv : v ∈ c.main) {y : S2} (hy : y ∉ ntocN C) :
    ∃ (k : Fin C.A.nd) (p : ℝ × ℝ), p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 ∧
      NTSph.comp T.k v y = T.X.discPt (C.A.center k) (C.A.ε k) p := by
  obtain ⟨x, hx⟩ : ∃ x : T.X.S, x = NTSph.comp T.k v y := ⟨_, rfl⟩
  rw [← hx]
  rcases C.ntAtlas.cover x with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · exact ⟨i, p, hp, rfl⟩
  · exfalso
    obtain ⟨vb, hvb, -⟩ := ntoc_hol_symm C.hA j
    have hn := C.node_nodal j
    rw [hvb] at hn
    have hx' : T.endPt vb = NTSph.comp T.k v y := hvb.symm.trans hx
    obtain ⟨h1, h2⟩ := NTSph.comp_inj.1 hx'
    have hb := ntoc_main_sgn hstd (vb := vb) (h1 ▸ hv) hn
    rw [hb] at h2
    exact hy (h2 ▸ ntoc_pt2_mem C)
  · exfalso
    obtain ⟨vb, hvb, -⟩ := ntoc_hol_symm C.hA j
    have hn := C.node_nodal j
    rw [hvb] at hn
    have e := ntoc_polar_eq C.hA j hvb p
    have hx' := e.symm.trans hx
    obtain ⟨h1, h2⟩ := NTSph.comp_inj.1 hx'
    have hb := ntoc_main_sgn hstd (vb := vb) (h1 ▸ hv) hn
    obtain ⟨y', hy', e'⟩ := ntoc_neck_mem C j (v := vb.1) (by rw [hvb, ← hb]) hp
    rw [e] at e'
    have := (NTSph.comp_inj.1 e').2
    rw [h2] at this
    exact hy (this ▸ hy')

end Neck

/-! ## 3. Closeness on a tree -/

section Close

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (L : LocalAddition E2 S2)
  {M : S2 → S2} (hM : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M)

include hM in
/-- **`C¹`-closeness on the disc cores inside a closed set `K_c`** which lies in the chart `φ_i`
of the tree and which `M ∘ c.fold` maps into the chart `φ_q` of `S²`, all discs at once. -/
theorem ntoc_exists_close (i : T.X.S) (q : S2) {Kc : Set T.X.S}
    (hKc : IsClosed Kc) (hKi : Kc ⊆ (extChartAt 𝓘(ℝ, E2) i).source)
    (hKq : ∀ y ∈ Kc, M (c.fold y) ∈ (extChartAt 𝓘(ℝ, E2) q).source) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ (η : Section E2 T.X) (v : (blocks C.A C.δ C.h0 C.hmono) 0),
      IsContSection c.fold η →
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v → ‖v‖ < r →
      ∀ (k : Fin C.A.nd) (p : ℝ × ℝ), p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
        T.X.discPt (C.A.center k) (C.A.ε k) p ∈ Kc →
        M (ntExp c L η (T.X.discPt (C.A.center k) (C.A.ε k) p)) ∈
          (extChartAt 𝓘(ℝ, E2) q).source ∧
        ‖extChartAt 𝓘(ℝ, E2) q (M (ntExp c L η (T.X.discPt (C.A.center k) (C.A.ε k) p))) -
          extChartAt 𝓘(ℝ, E2) q (M (c.fold (T.X.discPt (C.A.center k) (C.A.ε k) p)))‖ < ε ∧
        DifferentiableAt ℝ ((fun y => extChartAt 𝓘(ℝ, E2) q (M (ntExp c L η y))) ∘
            T.X.areaPt i)
          (extChartAt 𝓘(ℝ, E2) i (T.X.discPt (C.A.center k) (C.A.ε k) p)) ∧
        ‖fderiv ℝ ((fun y => extChartAt 𝓘(ℝ, E2) q (M (ntExp c L η y))) ∘ T.X.areaPt i)
            (extChartAt 𝓘(ℝ, E2) i (T.X.discPt (C.A.center k) (C.A.ε k) p)) -
          fderiv ℝ ((fun y => extChartAt 𝓘(ℝ, E2) q (M (c.fold y))) ∘ T.X.areaPt i)
            (extChartAt 𝓘(ℝ, E2) i (T.X.discPt (C.A.center k) (C.A.ε k) p))‖ < ε := by
  have hk : ∀ k : Fin C.A.nd, ∃ r > 0, ∀ (η : Section E2 T.X)
      (v : (blocks C.A C.δ C.h0 C.hmono) 0), IsContSection c.fold η →
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v → ‖v‖ < r →
      ∀ p ∈ {p : ℝ × ℝ | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16} ∩
          T.X.discPt (C.A.center k) (C.A.ε k) ⁻¹' Kc,
        M (ntExp c L η (T.X.discPt (C.A.center k) (C.A.ε k) p)) ∈
          (extChartAt 𝓘(ℝ, E2) q).source ∧
        ‖extChartAt 𝓘(ℝ, E2) q (M (ntExp c L η (T.X.discPt (C.A.center k) (C.A.ε k) p))) -
          extChartAt 𝓘(ℝ, E2) q (M (c.fold (T.X.discPt (C.A.center k) (C.A.ε k) p)))‖ < ε ∧
        DifferentiableAt ℝ ((fun y => extChartAt 𝓘(ℝ, E2) q (M (ntExp c L η y))) ∘
            T.X.areaPt i)
          (extChartAt 𝓘(ℝ, E2) i (T.X.discPt (C.A.center k) (C.A.ε k) p)) ∧
        ‖fderiv ℝ ((fun y => extChartAt 𝓘(ℝ, E2) q (M (ntExp c L η y))) ∘ T.X.areaPt i)
            (extChartAt 𝓘(ℝ, E2) i (T.X.discPt (C.A.center k) (C.A.ε k) p)) -
          fderiv ℝ ((fun y => extChartAt 𝓘(ℝ, E2) q (M (c.fold y))) ∘ T.X.areaPt i)
            (extChartAt 𝓘(ℝ, E2) i (T.X.discPt (C.A.center k) (C.A.ε k) p))‖ < ε := fun k =>
    p1nz_exists_close (A := C.ntAtlas) L T.chartsOnto c.contMDiff_fold
      (nt_discsInCharts C) C.δ C.h0 C.hmono hM k i q
      (p1nz_isCompact_core.inter_right
        (hKc.preimage (continuous_discPt T.chartsOnto (C.A.center k) (C.A.ε k))))
      (fun p hp => hp.1) (fun p hp => hKi hp.2) (fun p hp => hKq _ hp.2) hε
  choose r hr h using hk
  obtain ⟨hpos, hle⟩ := p1nz_inv_sum r hr
  exact ⟨_, hpos, fun η v hc hrep hv k p hp hy =>
    h k η v hc hrep (hv.trans_le (hle k)) p ⟨hp, hy⟩⟩

include hM in
/-- **`C⁰`-closeness on the necks**, at every node, in the chart `φ_q` of `S²` for a `q` such
that `M` maps the chart of `S²` at `e₂` into the chart `φ_q`. -/
theorem ntoc_exists_close_neck (q : S2)
    (hq : ∀ y : S2, y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source →
      M y ∈ (extChartAt 𝓘(ℝ, E2) q).source) :
    ∃ r > 0, ∀ (η : Section E2 T.X) (v : (blocks C.A C.δ C.h0 C.hmono) 0),
      IsContSection c.fold η →
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v → ‖v‖ < r →
      ∀ (j : Fin C.A.nn) (y : T.X.S),
        (y = C.A.node j ∨ ∃ p : ℝ × ℝ, C.A.s0 j + 1 ≤ p.1 ∧ y = T.X.polar (C.A.hol j) p) →
        M (ntExp c L η y) ∈ (extChartAt 𝓘(ℝ, E2) q).source ∧
        ‖extChartAt 𝓘(ℝ, E2) q (M (ntExp c L η y)) -
          extChartAt 𝓘(ℝ, E2) q (M (c.fold y))‖ < 1 := by
  have hj : ∀ j : Fin C.A.nn, ∃ r > 0, ∀ (η : Section E2 T.X)
      (v : (blocks C.A C.δ C.h0 C.hmono) 0), IsContSection c.fold η →
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v → ‖v‖ < r →
      ∀ y : T.X.S,
        (y = C.A.node j ∨ ∃ p : ℝ × ℝ, C.A.s0 j + 1 ≤ p.1 ∧ y = T.X.polar (C.A.hol j) p) →
        M (ntExp c L η y) ∈ (extChartAt 𝓘(ℝ, E2) q).source ∧
        ‖extChartAt 𝓘(ℝ, E2) q (M (ntExp c L η y)) -
          extChartAt 𝓘(ℝ, E2) q (M (c.fold y))‖ < 1 := fun j =>
    p1nz_exists_close_neck (A := C.ntAtlas) L c.contMDiff_fold C.δ C.h0 C.hmono hM j q
      (hq _ (by
        have e : c.fold (C.ntAtlas.node j) = pt 2 := C.fold_node j
        rw [e]; exact mem_extChartAt_source _))
      (fun p hp => hq _ (C.fold_polar j p (le_trans (le_add_of_nonneg_right zero_le_one) hp)))
  choose r hr h using hj
  obtain ⟨hpos, hle⟩ := p1nz_inv_sum r hr
  exact ⟨_, hpos, fun η v hc hrep hv j y hy => h j η v hc hrep (hv.trans_le (hle j)) y hy⟩

end Close

/-! ## 4. The main components -/

section Main

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (L : LocalAddition E2 S2)
  (hstd : NTOCStd c)

set_option maxHeartbeats 2000000 in -- one long proof with many chart sets
include hstd in
/-- **The area on a main component with a nodal point is positive**: there is `r > 0` such that
for every continuous section `η` along `c.fold` represented by `v` with `‖v‖ < r`, the area of
`M_κ ∘ exp_{c.fold}(η)` on the component `w` is positive; standard centre, `0 < δ₀ < 2π`. -/
theorem ntoc_exists_area_main_at (κ : p1Conf3) (hδpos : 0 < C.δ 0) (hδ : C.δ 0 < 2 * Real.pi)
    {w : Fin (T.k + 1)} (hw : w ∈ c.main) (hn : T.endPt (w, true) ∈ T.X.nodalPts) :
    ∃ r > 0, ∀ (η : Section E2 T.X) (v : (blocks C.A C.δ C.h0 C.hmono) 0),
      IsContSection c.fold η →
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v → ‖v‖ < r →
      ∀ y : S2, 0 < T.X.area omS2 (fun x => p1Mob κ (ntExp c L η x)) (NTSph.comp T.k w y) := by
  obtain ⟨M, hMdef⟩ : ∃ M : S2 → S2, M = p1Mob κ := ⟨_, rfl⟩
  have hM : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M := hMdef ▸ contMDiff_p1Mob_left κ
  have hMi : Injective M := hMdef ▸ p1Mob_injective κ
  set ι : S2 → T.X.S := NTSph.comp T.k w with hι
  have hholo : ∀ (y : S2) (v : E2),
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : T.X.S => M (c.fold z)) (ι y) (T.X.j.J (ι y) v) =
        jStdMap (M (c.fold (ι y)))
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : T.X.S => M (c.fold z)) (ι y) v) := by
    rw [hMdef]; exact ntoc_w0_holo hstd hw κ
  have hinj : ∀ (y : S2) (v : E2), v ≠ 0 →
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : T.X.S => M (c.fold z)) (ι y) v ≠ 0 := by
    rw [hMdef]; exact fun y v hv => ntoc_w0_inj hstd hw κ y hv
  have hw₀1 : ∀ z : T.X.S, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1
      (fun z : T.X.S => M (c.fold z)) z := fun z =>
    ((hM.comp c.contMDiff_fold) z).of_le (by simp)
  have hfi : ∀ y : S2, c.fold (ι y) = y := fun y => by
    rw [hι, c.fold_comp_apply, hstd w hw, id]
  obtain ⟨q₁, hq₁⟩ : ∃ q₁ : S2, q₁ = -M (-(pt 2 : S2)) := ⟨_, rfl⟩
  obtain ⟨q₂, hq₂⟩ : ∃ q₂ : S2, q₂ = -M (pt 2 : S2) := ⟨_, rfl⟩
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : T.X.S, i₁ = ι (pt 2) := ⟨_, rfl⟩
  obtain ⟨i₂, hi₂⟩ : ∃ i₂ : T.X.S, i₂ = ι (-(pt 2 : S2)) := ⟨_, rfl⟩
  have hsrc₁ : ∀ y : S2, y ≠ -pt 2 → M y ∈ (extChartAt 𝓘(ℝ, E2) q₁).source := fun y hy => by
    rw [p1nza_source, hq₁, neg_neg]; exact fun h => hy (hMi h)
  have hsrc₂ : ∀ y : S2, y ≠ pt 2 → M y ∈ (extChartAt 𝓘(ℝ, E2) q₂).source := fun y hy => by
    rw [p1nza_source, hq₂, neg_neg]; exact fun h => hy (hMi h)
  have hch₁ : ∀ y : S2, y ≠ -pt 2 → ι y ∈ (extChartAt 𝓘(ℝ, E2) i₁).source := fun y hy => by
    rw [hi₁]; exact ntoc_comp_mem_source w (by rw [p1nza_source]; exact hy)
  have hch₂ : ∀ y : S2, y ≠ pt 2 → ι y ∈ (extChartAt 𝓘(ℝ, E2) i₂).source := fun y hy => by
    rw [hi₂]; exact ntoc_comp_mem_source w (by rw [p1nza_source, neg_neg]; exact hy)
  -- the distance to `-e₂`
  obtain ⟨y₁, hy₁N, hmin⟩ := (ntoc_isCompact_N C).exists_isMinOn ⟨pt 2, ntoc_pt2_mem C⟩
    (f := fun y : S2 => dist y (-(pt 2 : S2))) (continuous_id.dist continuous_const).continuousOn
  have hm : 0 < dist y₁ (-(pt 2 : S2)) := dist_pos.2 (ntoc_N_ne C hy₁N)
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : ℝ, d₀ = dist y₁ (-(pt 2 : S2)) / 2 := ⟨_, rfl⟩
  have hd₀pos : 0 < d₀ := by rw [hd₀]; positivity
  have hNd : ∀ y ∈ ntocN C, d₀ < dist y (-(pt 2 : S2)) := fun y hy => by
    have : dist y₁ (-(pt 2 : S2)) ≤ dist y (-(pt 2 : S2)) := isMinOn_iff.1 hmin y hy
    linarith
  have hfar : ∀ y : S2, d₀ ≤ dist y (-(pt 2 : S2)) → y ≠ -pt 2 := fun y hy h => by
    rw [h, dist_self] at hy; linarith
  have hnear : ∀ y : S2, dist y (-(pt 2 : S2)) ≤ d₀ → y ≠ pt 2 := fun y hy h => by
    have := hNd _ (ntoc_pt2_mem C); rw [h] at hy; linarith
  have hdc : Continuous fun y : S2 => dist y (-(pt 2 : S2)) := continuous_id.dist continuous_const
  have hιo : IsOpenMap ι := (NTSph.isOpenEmbedding_comp T.k w).isOpenMap
  have hιc : IsClosedMap ι := (NTSph.continuous_comp T.k w).isClosedMap
  set U : Set T.X.S := ι '' {y : S2 | d₀ < dist y (-(pt 2 : S2))} with hU
  set Cc : Set T.X.S := ι '' {y : S2 | d₀ ≤ dist y (-(pt 2 : S2))} with hC
  set D : Set T.X.S := ι '' {y : S2 | dist y (-(pt 2 : S2)) ≤ d₀} with hD
  set NS : Set T.X.S := ι '' ntocN C with hNS
  have hUo : IsOpen U := hιo _ (isOpen_lt continuous_const hdc)
  have hCc : IsClosed Cc := hιc _ (isClosed_le continuous_const hdc)
  have hDc : IsClosed D := hιc _ (isClosed_le hdc continuous_const)
  have hNSc : IsClosed NS := hιc _ (ntoc_isCompact_N C).isClosed
  have hNU : NS ⊆ U := by rintro _ ⟨y, hy, rfl⟩; exact ⟨y, hNd y hy, rfl⟩
  have hUC : U ⊆ Cc := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, le_of_lt (show d₀ < dist y (-(pt 2 : S2)) from hy), rfl⟩
  have hCi : Cc ⊆ (extChartAt 𝓘(ℝ, E2) i₁).source := by
    rintro _ ⟨y, hy, rfl⟩; exact hch₁ y (hfar y hy)
  have hDi : D ⊆ (extChartAt 𝓘(ℝ, E2) i₂).source := by
    rintro _ ⟨y, hy, rfl⟩; exact hch₂ y (hnear y hy)
  have hCq : ∀ z ∈ Cc, M (c.fold z) ∈ (extChartAt 𝓘(ℝ, E2) q₁).source := by
    rintro _ ⟨y, hy, rfl⟩; rw [hfi]; exact hsrc₁ y (hfar y hy)
  have hDq : ∀ z ∈ D, M (c.fold z) ∈ (extChartAt 𝓘(ℝ, E2) q₂).source := by
    rintro _ ⟨y, hy, rfl⟩; rw [hfi]; exact hsrc₂ y (hnear y hy)
  have hmain : ∀ z ∈ Cc ∪ D, ∃ y : S2, z = ι y := by
    rintro _ (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩) <;> exact ⟨y, rfl⟩
  have hcc : ∀ y₀ : S2, connectedComponent (ι y₀) = range ι := fun y₀ =>
    ntoc_connectedComponent_eq w y₀
  -- the cut-off
  obtain ⟨β, hβs, hβ1, hβU, hβI⟩ := p1na_exists_cutoff T.X hNSc hUo hNU
  -- the radii of robust positivity
  obtain ⟨ρ₁, hρ₁, hrob₁⟩ := p1na_col_exists_rho T.X i₁ q₁ hCc.isCompact hCi
    (w₀ := fun z : T.X.S => M (c.fold z)) (fun z _ => hw₀1 z) hCq
    (fun z hz v => by obtain ⟨y, rfl⟩ := hmain z (Or.inl hz); exact hholo y v)
    (fun z hz v hv => by obtain ⟨y, rfl⟩ := hmain z (Or.inl hz); exact hinj y v hv)
  obtain ⟨ρ₂, hρ₂, hrob₂⟩ := p1na_col_exists_rho T.X i₂ q₂ hDc.isCompact hDi
    (w₀ := fun z : T.X.S => M (c.fold z)) (fun z _ => hw₀1 z) hDq
    (fun z hz v => by obtain ⟨y, rfl⟩ := hmain z (Or.inr hz); exact hholo y v)
    (fun z hz v hv => by obtain ⟨y, rfl⟩ := hmain z (Or.inr hz); exact hinj y v hv)
  -- the bound of `Dβ`
  have hβc : Continuous (fderiv ℝ (β ∘ T.X.areaPt i₁)) := by
    have h := NodalSurface.contDiffOn_comp_areaPt (X := T.X) le_rfl hβs i₁
    rw [T.chartsOnto, contDiffOn_univ] at h
    exact h.continuous_fderiv (by simp)
  obtain ⟨Lβ, hLβ⟩ := (hCc.isCompact.image_of_continuousOn
    ((continuousOn_extChartAt i₁).mono hCi)).exists_bound_of_continuousOn hβc.continuousOn
  obtain ⟨L', hL'⟩ : ∃ L' : ℝ, L' = max Lβ 0 := ⟨_, rfl⟩
  have hL'0 : 0 ≤ L' := hL' ▸ le_max_right _ _
  have hLL' : Lβ ≤ L' := hL' ▸ le_max_left _ _
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (min ρ₁ ρ₂) 1 / (1 + L') := ⟨_, rfl⟩
  have hmpos : 0 < min (min ρ₁ ρ₂) 1 := lt_min (lt_min hρ₁ hρ₂) one_pos
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hεm : ε * (1 + L') = min (min ρ₁ ρ₂) 1 := by rw [hεdef]; field_simp
  have hεle : ε ≤ min (min ρ₁ ρ₂) 1 := by nlinarith
  have hε1 : ε ≤ 1 := hεle.trans (min_le_right _ _)
  have hερ₁ : ε ≤ ρ₁ := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hερ₂ : ε ≤ ρ₂ := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hs1 : ε + Lβ * ε ≤ ρ₁ := by
    have : ε * (1 + L') ≤ ρ₁ := hεm ▸ ((min_le_left _ _).trans (min_le_left _ _))
    nlinarith
  -- the bound of `V₀`
  obtain ⟨R₀, hR₀⟩ := hCc.isCompact.exists_bound_of_continuousOn
    (f := fun z : T.X.S => extChartAt 𝓘(ℝ, E2) q₁ (M (c.fold z)))
    ((continuousOn_extChartAt q₁).comp
      (hM.continuous.comp c.contMDiff_fold.continuous).continuousOn hCq)
  have hR₀' : ∀ z ∈ Cc, ‖extChartAt 𝓘(ℝ, E2) q₁ (M (c.fold z))‖ ≤ R₀ := hR₀
  -- the radii
  obtain ⟨r₁, hr₁, hcl₁⟩ := ntoc_exists_close C L hM i₁ q₁ hCc hCi hCq hε
  obtain ⟨r₂, hr₂, hcl₂⟩ := ntoc_exists_close C L hM i₂ q₂ hDc hDi hDq hε
  obtain ⟨r₃, hr₃, hneck⟩ := ntoc_exists_close_neck C L hM q₁
    fun y hy => hsrc₁ y (by rwa [p1nza_source] at hy)
  obtain ⟨r₄, hr₄, hsm⟩ := ntoc_exists_small C L
  refine ⟨min (min r₁ r₂) (min r₃ r₄), lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄),
    fun η v hc hrep hv y₀ => ?_⟩
  have hv₁ : ‖v‖ < r₁ := hv.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hv₂ : ‖v‖ < r₂ := hv.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hv₃ : ‖v‖ < r₃ := hv.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hv₄ : ‖v‖ < r₄ := hv.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hs : P1nzSmall L C.ntAtlas η := hsm η v hc hrep hv₄
  rw [← hMdef]
  have hwc := ntoc_continuous C L hM hc hs
  have hcl₁' := hcl₁ η v hc hrep hv₁
  have hcl₂' := hcl₂ η v hc hrep hv₂
  have hneck' := hneck η v hc hrep hv₃
  clear hcl₁ hcl₂ hneck hsm
  -- the values on `C`
  have hstar : ∀ y : S2, d₀ ≤ dist y (-(pt 2 : S2)) →
      M (ntExp c L η (ι y)) ∈ (extChartAt 𝓘(ℝ, E2) q₁).source ∧
      ‖extChartAt 𝓘(ℝ, E2) q₁ (M (ntExp c L η (ι y))) -
        extChartAt 𝓘(ℝ, E2) q₁ (M (c.fold (ι y)))‖ < 1 := by
    intro y hy
    obtain ⟨x, hx⟩ : ∃ x : T.X.S, x = ι y := ⟨_, rfl⟩
    rw [← hx]
    rcases C.ntAtlas.cover x with ⟨k, p, hp, rfl⟩ | ⟨j, hj⟩
    · obtain ⟨a, b, -, -⟩ := hcl₁' k p hp ⟨y, hy, hx.symm⟩
      exact ⟨a, b.trans_le hε1⟩
    · exact hneck' j x hj
  have hnn : ∀ y : S2, y ≠ pt 2 → ι y ∉ T.X.nodalPts := fun y hy =>
    ntoc_main_not_nodal hstd hw hy
  obtain ⟨j₀, hj₀⟩ : ∃ j, C.A.node j = ι (pt 2) := by
    obtain ⟨q', hq', hxq⟩ := hn
    exact C.A.nodal_node q' hq' _ hxq
  have hI : P1NAInterp T.X q₁ (0 : E2) (R₀ + 2) (ι y₀) U {ι (pt 2)} β
      (fun x => M (ntExp c L η x)) (fun z : T.X.S => M (c.fold z)) :=
    { ball_subset := by rw [S2_target]; exact subset_univ _
      isOpen := hUo
      subset_comp := by
        rintro _ ⟨y, -, rfl⟩
        rw [hcc]; exact ⟨y, rfl⟩
      smooth := hβs
      mem_Icc := hβI
      tsupport_subset := hβU
      punct := fun p hp => by
        rw [Finset.mem_singleton.1 hp]
        exact hβ1 _ ⟨pt 2, ntoc_pt2_mem C, rfl⟩
      contMDiffAt := fun y hy hyP => by
        rw [hcc] at hy
        obtain ⟨c', rfl⟩ := hy
        have hc2 : c' ≠ pt 2 := fun h => hyP (by rw [h]; exact Finset.mem_singleton_self _)
        exact ntoc_contMDiffAt C L hM hc hrep hs (hnn c' hc2)
      continuousOn := hwc.continuousOn
      decay := fun p hp => by
        obtain rfl := Finset.mem_singleton.1 hp
        have h := ntoc_decay C L hM hc hrep hs hstd hδpos hδ j₀ q₁ (by
          rw [hj₀]; exact (hstar (pt 2) (hNd _ (ntoc_pt2_mem C)).le).1)
        rw [hj₀] at h
        exact h
      mem_source := fun y hy => by
        obtain ⟨c', hc', rfl⟩ := hy
        exact (hstar c' (le_of_lt hc')).1
      mem_ball := fun y hy => by
        obtain ⟨c', hc', rfl⟩ := hy
        have h1 := (hstar c' (le_of_lt hc')).2
        have h2 := hR₀' _ ⟨c', le_of_lt (show d₀ < dist c' (-(pt 2 : S2)) from hc'), rfl⟩
        rw [mem_ball_zero_iff]
        calc ‖extChartAt 𝓘(ℝ, E2) q₁ (M (ntExp c L η (ι c')))‖
            ≤ ‖extChartAt 𝓘(ℝ, E2) q₁ (M (ntExp c L η (ι c'))) -
                extChartAt 𝓘(ℝ, E2) q₁ (M (c.fold (ι c')))‖ +
              ‖extChartAt 𝓘(ℝ, E2) q₁ (M (c.fold (ι c')))‖ := by
              have := norm_add_le (extChartAt 𝓘(ℝ, E2) q₁ (M (ntExp c L η (ι c'))) -
                extChartAt 𝓘(ℝ, E2) q₁ (M (c.fold (ι c'))))
                (extChartAt 𝓘(ℝ, E2) q₁ (M (c.fold (ι c'))))
              rwa [sub_add_cancel] at this
          _ < R₀ + 2 := by linarith
      contMDiffAt₀ := fun y _ => hw₀1 y
      mem_source₀ := fun y hy => hCq y (hUC hy)
      mem_ball₀ := fun y hy => by
        rw [mem_ball_zero_iff]
        have := hR₀' y (hUC hy)
        linarith }
  have hcoll : ∀ y ∈ U, p1naCollar T.X β y →
      ∃ (k : Fin C.A.nd) (p : ℝ × ℝ), p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 ∧
        y = T.X.discPt (C.A.center k) (C.A.ε k) p := by
    rintro _ ⟨c', -, rfl⟩ hcol
    exact ntoc_cover C hstd hw fun h => hcol.2 (hβ1 _ ⟨c', h, rfl⟩)
  refine hI.area_pos_of_holo_col i₁ (ρ := ρ₁) (ε₀ := ε) (ε₁ := ε) (L := Lβ)
    (fun y hy _ => hCi (hUC hy)) (fun y hy _ => hrob₁ y (hUC hy)) ?_ ?_
    (fun y hy _ => hLβ _ ⟨y, hUC hy, rfl⟩) hs1 hερ₁ ?_
    (fun y hy _ v => by rw [hcc] at hy; obtain ⟨c', rfl⟩ := hy; exact hholo c' v)
    ⟨ι (pt 2), by rw [hcc]; exact ⟨_, rfl⟩,
      hβ1 _ ⟨pt 2, ntoc_pt2_mem C, rfl⟩, fun v hv => hinj (pt 2) v hv⟩
  · intro y hy hcol
    obtain ⟨k, p, hp, rfl⟩ := hcoll y hy hcol
    exact (hcl₁' k p hp (hUC hy)).2.1.le
  · intro y hy hcol
    obtain ⟨k, p, hp, rfl⟩ := hcoll y hy hcol
    exact (hcl₁' k p hp (hUC hy)).2.2.2.le
  · intro y hy hβ0 v
    rw [hcc] at hy
    obtain ⟨c', rfl⟩ := hy
    have hcN : c' ∉ ntocN C := fun h => by
      have h1 := (hβ1 _ ⟨c', h, rfl⟩).self_of_nhds
      rw [hβ0.self_of_nhds] at h1
      exact zero_ne_one h1
    obtain ⟨k, p, hp, e⟩ := ntoc_cover C hstd hw hcN
    have hc2 : c' ≠ pt 2 := fun h => hcN (h ▸ ntoc_pt2_mem C)
    have hwC1 := ntoc_contMDiffAt C L hM hc hrep hs (hnn c' hc2)
    rcases le_total d₀ (dist c' (-(pt 2 : S2))) with hd | hd
    · have hyC : ι c' ∈ Cc := ⟨c', hd, rfl⟩
      obtain ⟨a1, a2, -, a4⟩ := hcl₁' k p hp (by rw [← e]; exact hyC)
      rw [← e] at a1 a2 a4
      exact p1nzp_form_nonneg T.X (hCi hyC) hwC1 a1
        (fun a => hrob₁ _ hyC _ _ (a2.le.trans hερ₁) (a4.le.trans hερ₁) a) v
    · have hyD : ι c' ∈ D := ⟨c', hd, rfl⟩
      obtain ⟨a1, a2, -, a4⟩ := hcl₂' k p hp (by rw [← e]; exact hyD)
      rw [← e] at a1 a2 a4
      exact p1nzp_form_nonneg T.X (hDi hyD) hwC1 a1
        (fun a => hrob₂ _ hyD _ _ (a2.le.trans hερ₂) (a4.le.trans hερ₂) a) v

include hstd in
/-- **The area on every main component with a nodal point is positive**, with one radius for all
of them: standard centre, `0 < δ₀ < 2π`, a Möbius map `M_κ`. -/
theorem ntoc_exists_area_main (κ : p1Conf3) (hδpos : 0 < C.δ 0) (hδ : C.δ 0 < 2 * Real.pi) :
    ∃ r > 0, ∀ (η : Section E2 T.X) (v : (blocks C.A C.δ C.h0 C.hmono) 0),
      IsContSection c.fold η →
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v → ‖v‖ < r →
      ∀ w ∈ c.main, T.endPt (w, true) ∈ T.X.nodalPts → ∀ y : S2,
        0 < T.X.area omS2 (fun x => p1Mob κ (ntExp c L η x)) (NTSph.comp T.k w y) := by
  have hw : ∀ w : Fin (T.k + 1), ∃ r > 0, ∀ (η : Section E2 T.X)
      (v : (blocks C.A C.δ C.h0 C.hmono) 0), IsContSection c.fold η →
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v → ‖v‖ < r →
      w ∈ c.main → T.endPt (w, true) ∈ T.X.nodalPts → ∀ y : S2,
        0 < T.X.area omS2 (fun x => p1Mob κ (ntExp c L η x)) (NTSph.comp T.k w y) := by
    intro w
    by_cases h : w ∈ c.main ∧ T.endPt (w, true) ∈ T.X.nodalPts
    · obtain ⟨r, hr, h'⟩ := ntoc_exists_area_main_at C L hstd κ hδpos hδ h.1 h.2
      exact ⟨r, hr, fun η v hc hrep hv _ _ => h' η v hc hrep hv⟩
    · exact ⟨1, one_pos, fun η v _ _ _ h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose r hr h using hw
  obtain ⟨hpos, hle⟩ := p1nz_inv_sum r hr
  exact ⟨_, hpos, fun η v hc hrep hv w hw hn =>
    h w η v hc hrep (hv.trans_le (hle w)) hw hn⟩

end Main

end GWMemoir
