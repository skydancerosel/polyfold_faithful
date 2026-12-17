import GWMemoir.NTObjCorePos
import GWMemoir.P1NFamAdm

/-!
# Closeness of `exp_{c.fold}(η)` to the centre on a tree: cores, necks, far discs

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (Definition 3.9,
p. 70), for the nodal charts on a tree of round spheres at a standard centre; the generalization
of `GWMemoir.P1NFamAdm` §§1–3 from `twoSpheres` to trees, for any local addition `L` of `S²`.

* **`ntoc_exists_close_disc`**: `C¹`-closeness of `M ∘ exp_{c.fold}(η)` to `M ∘ c.fold` on the
  part of the disc cores in a closed set, read in a chart `φ_i` of the tree depending on the disc;
* `ntocCl c`: `{‖φ‖ ≤ 2}` on every main component and every ghost component (`φ` the chart of
  `S²` at `e₂`), a closed set mapped into the chart `φ` by `c.fold`;
* **`ntoc_exists_close_phi`**: `C⁰`-closeness in the chart `φ` on `ntocCl c`, discs and necks of
  all nodes at once;
* **`ntoc_exists_far`**: on each main component, `C¹`-closeness in the chart `ψ` at `-e₂` on the
  closed disc `‖ψ‖ ≤ 2`, which meets no neck `s ≥ s₀ + 1` and no nodal point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open S2Q

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

local notation "ψm" => extChartAt 𝓘(ℝ, E2) (-(pt 2 : S2))

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (L : LocalAddition E2 S2)

/-! ## 1. Closeness on the disc cores, one chart per disc -/

/-- **`C¹`-closeness of `M ∘ exp_{c.fold}(η)` to `M ∘ c.fold` on the part of the disc cores in a
closed set `Cl`**, read in a chart `φ_{i_k}` of the tree for the disc `k` and a chart `φ_{q'}` of
`S²`. -/
theorem ntoc_exists_close_disc {M : S2 → S2} (hM : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M)
    (i : Fin C.A.nd → T.X.S) (q' : S2) {Cl : Set T.X.S} (hCl : IsClosed Cl)
    (hCi : ∀ k, ∀ p : ℝ × ℝ, T.X.discPt (C.A.center k) (C.A.ε k) p ∈ Cl →
      T.X.discPt (C.A.center k) (C.A.ε k) p ∈ (extChartAt 𝓘(ℝ, E2) (i k)).source)
    (hCq : ∀ z ∈ Cl, M (c.fold z) ∈ (extChartAt 𝓘(ℝ, E2) q').source) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ (η : Section E2 T.X) (v : (blocks C.A C.δ C.h0 C.hmono) 0),
      IsContSection c.fold η →
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v → ‖v‖ < r →
      ∀ k, ∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
        T.X.discPt (C.A.center k) (C.A.ε k) p ∈ Cl →
        M (ntExp c L η (T.X.discPt (C.A.center k) (C.A.ε k) p)) ∈
          (extChartAt 𝓘(ℝ, E2) q').source ∧
        ‖extChartAt 𝓘(ℝ, E2) q' (M (ntExp c L η (T.X.discPt (C.A.center k) (C.A.ε k) p))) -
          extChartAt 𝓘(ℝ, E2) q' (M (c.fold (T.X.discPt (C.A.center k) (C.A.ε k) p)))‖ < ε ∧
        DifferentiableAt ℝ
          ((fun y => extChartAt 𝓘(ℝ, E2) q' (M (ntExp c L η y))) ∘ T.X.areaPt (i k))
          (extChartAt 𝓘(ℝ, E2) (i k) (T.X.discPt (C.A.center k) (C.A.ε k) p)) ∧
        ‖fderiv ℝ
            ((fun y => extChartAt 𝓘(ℝ, E2) q' (M (ntExp c L η y))) ∘ T.X.areaPt (i k))
            (extChartAt 𝓘(ℝ, E2) (i k) (T.X.discPt (C.A.center k) (C.A.ε k) p)) -
          fderiv ℝ ((fun y => extChartAt 𝓘(ℝ, E2) q' (M (c.fold y))) ∘ T.X.areaPt (i k))
            (extChartAt 𝓘(ℝ, E2) (i k) (T.X.discPt (C.A.center k) (C.A.ε k) p))‖ < ε := by
  have hd : ∀ k : Fin C.A.nd, ∃ r > 0, ∀ (η : Section E2 T.X)
      (v : (blocks C.A C.δ C.h0 C.hmono) 0), IsContSection c.fold η →
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v → ‖v‖ < r →
      ∀ p ∈ {p : ℝ × ℝ | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16} ∩
          (T.X.discPt (C.A.center k) (C.A.ε k)) ⁻¹' Cl,
        M (ntExp c L η (T.X.discPt (C.A.center k) (C.A.ε k) p)) ∈
          (extChartAt 𝓘(ℝ, E2) q').source ∧
        ‖extChartAt 𝓘(ℝ, E2) q' (M (ntExp c L η (T.X.discPt (C.A.center k) (C.A.ε k) p))) -
          extChartAt 𝓘(ℝ, E2) q' (M (c.fold (T.X.discPt (C.A.center k) (C.A.ε k) p)))‖ < ε ∧
        DifferentiableAt ℝ
          ((fun y => extChartAt 𝓘(ℝ, E2) q' (M (ntExp c L η y))) ∘ T.X.areaPt (i k))
          (extChartAt 𝓘(ℝ, E2) (i k) (T.X.discPt (C.A.center k) (C.A.ε k) p)) ∧
        ‖fderiv ℝ
            ((fun y => extChartAt 𝓘(ℝ, E2) q' (M (ntExp c L η y))) ∘ T.X.areaPt (i k))
            (extChartAt 𝓘(ℝ, E2) (i k) (T.X.discPt (C.A.center k) (C.A.ε k) p)) -
          fderiv ℝ ((fun y => extChartAt 𝓘(ℝ, E2) q' (M (c.fold y))) ∘ T.X.areaPt (i k))
            (extChartAt 𝓘(ℝ, E2) (i k) (T.X.discPt (C.A.center k) (C.A.ε k) p))‖ < ε :=
    fun k => p1nz_exists_close (A := C.ntAtlas) L T.chartsOnto c.contMDiff_fold
      (nt_discsInCharts C) C.δ C.h0 C.hmono hM k (i k) q'
      (p1nz_isCompact_core.inter_right
        (hCl.preimage (continuous_discPt T.chartsOnto (C.A.center k) (C.A.ε k))))
      (fun p hp => hp.1) (fun p hp => hCi k p hp.2) (fun p hp => hCq _ hp.2) hε
  choose rd hrd hd' using hd
  obtain ⟨h1, h1'⟩ := p1nz_inv_sum rd hrd
  exact ⟨_, h1, fun η v hc hrep hv k p hp hpC =>
    hd' k η v hc hrep (lt_of_lt_of_le hv (h1' k)) p ⟨hp, hpC⟩⟩

/-! ## 2. Closeness in the chart at `e₂` -/

open Classical in
/-- **The set of the estimates in the chart at `e₂`**: `{‖φ‖ ≤ 2}` on the main components and
the ghost components. -/
def ntocCl (c : NTCentre T) : Set T.X.S :=
  ⋃ v, NTSph.comp T.k v ''
    (if v ∈ c.main then {y : S2 | y ≠ -pt 2 ∧ ‖φp y‖ ≤ 2} else univ)

theorem isClosed_ntocCl : IsClosed (ntocCl c) := by
  classical
  refine isClosed_iUnion_of_finite fun v => (NTSph.continuous_comp T.k v).isClosedMap _ ?_
  split_ifs
  · exact p1ng_isClosed_disc 2
  · exact isClosed_univ

theorem mem_ntocCl_main {v : Fin (T.k + 1)} (hv : v ∈ c.main) {y : S2} :
    NTSph.comp T.k v y ∈ ntocCl c ↔ y ≠ -pt 2 ∧ ‖φp y‖ ≤ 2 := by
  classical
  constructor
  · rintro ⟨_, ⟨v', rfl⟩, y', hy', e⟩
    obtain ⟨rfl, rfl⟩ := NTSph.comp_inj.1 e
    rwa [if_pos hv] at hy'
  · intro h
    exact ⟨_, ⟨v, rfl⟩, y, by rw [if_pos hv]; exact h, rfl⟩

theorem mem_ntocCl_ghost {v : Fin (T.k + 1)} (hv : v ∉ c.main) (y : S2) :
    NTSph.comp T.k v y ∈ ntocCl c := by
  classical
  exact ⟨_, ⟨v, rfl⟩, y, by rw [if_neg hv]; trivial, rfl⟩

variable {C L} (hstd : NTOCStd c)

include hstd in
/-- `c.fold` maps `ntocCl c` into the chart at `e₂`. -/
theorem ntocCl_fold {z : T.X.S} (hz : z ∈ ntocCl c) : c.fold z ∈ (φp).source := by
  obtain ⟨v, y, rfl⟩ := NTSph.exists_comp z
  rw [c.fold_comp_apply]
  by_cases hv : v ∈ c.main
  · rw [hstd v hv]
    exact p1ng_mem_source ((mem_ntocCl_main hv).1 hz).1
  · rw [c.u_ghost hv]; exact mem_extChartAt_source _

variable (C L)

include hstd in
/-- **`C⁰`-closeness in the chart `φ` at `e₂`**: there is `r > 0` such that for every continuous
section `η` represented by `v` with `‖v‖ < r`, on `ntocCl c` the map `exp_{c.fold}(η)` lies in
the chart `φ` and `‖φ ∘ exp_{c.fold}(η) - φ ∘ c.fold‖ < 1`. -/
theorem ntoc_exists_close_phi : ∃ r > 0, ∀ (η : Section E2 T.X)
    (v : (blocks C.A C.δ C.h0 C.hmono) 0), IsContSection c.fold η →
    IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v → ‖v‖ < r →
    ∀ z ∈ ntocCl c, ntExp c L η z ∈ (φp).source ∧
      ‖φp (ntExp c L η z) - φp (c.fold z)‖ < 1 := by
  obtain ⟨r₁, hr₁, h1⟩ := ntoc_exists_close_disc C L (M := fun q : S2 => q) contMDiff_id
    (fun k => C.A.center k) (pt 2) isClosed_ntocCl
    (fun k p _ => discPt_mem_source T.chartsOnto _ _ p)
    (fun z hz => ntocCl_fold hstd hz) one_pos
  obtain ⟨r₂, hr₂, h2⟩ := ntoc_exists_close_neck C L (M := fun q : S2 => q) contMDiff_id (pt 2)
    fun y hy => hy
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun η v hc hrep hv z hz => ?_⟩
  rcases C.A.cover z with ⟨k, p, hp, rfl⟩ | ⟨j, hj⟩
  · obtain ⟨a, b, -⟩ := h1 η v hc hrep (hv.trans_le (min_le_left _ _)) k p hp hz
    exact ⟨a, b⟩
  · exact h2 η v hc hrep (hv.trans_le (min_le_right _ _)) j z hj

/-! ## 3. Closeness in the chart at `-e₂` on a main component -/

include hstd in
/-- **`C¹`-closeness in the chart `ψ` at `-e₂`** on the closed disc `‖ψ‖ ≤ 2` of a main
component `w`: for `ε > 0` there is `r > 0` such that for every continuous section `η`
represented by `v` with `‖v‖ < r` and every `‖x‖ ≤ 2`, with `W = exp_{c.fold}(η)` on `w` and
`V = ψ ∘ W ∘ ψ⁻¹`: `W(ψ⁻¹(x)) ≠ e₂`, `‖V(x) - x‖ < ε`, `V` is differentiable at `x`, and
`‖DV(x) - 1‖ < ε`. -/
theorem ntoc_exists_far {w : Fin (T.k + 1)} (hw : w ∈ c.main) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ (η : Section E2 T.X) (v : (blocks C.A C.δ C.h0 C.hmono) 0),
      IsContSection c.fold η →
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v → ‖v‖ < r →
      ∀ x : E2, ‖x‖ ≤ 2 →
        ntExp c L η (NTSph.comp T.k w ((ψm).symm x)) ≠ pt 2 ∧
        ‖p1ngV (fun y : S2 => ntExp c L η (NTSph.comp T.k w y)) x - x‖ < ε ∧
        DifferentiableAt ℝ (p1ngV (fun y : S2 => ntExp c L η (NTSph.comp T.k w y))) x ∧
        ‖fderiv ℝ (p1ngV (fun y : S2 => ntExp c L η (NTSph.comp T.k w y))) x -
          ContinuousLinearMap.id ℝ E2‖ < ε := by
  set ι : S2 → T.X.S := NTSph.comp T.k w with hι
  have hfi : ∀ y : S2, c.fold (ι y) = y := fun y => by
    rw [hι, c.fold_comp_apply, hstd w hw, id]
  set Cl : Set T.X.S := ι '' {y : S2 | y ≠ pt 2 ∧ ‖ψm y‖ ≤ 2} with hCldef
  have hClc : IsClosed Cl :=
    (NTSph.continuous_comp T.k w).isClosedMap _ (p1ngA_isCompact_disc 2).isClosed
  set i₀ : T.X.S := ι (-(pt 2 : S2)) with hi₀
  obtain ⟨r, hr, h⟩ := ntoc_exists_close_disc C L (M := fun q : S2 => q) contMDiff_id
    (fun _ => i₀) (-(pt 2 : S2)) hClc
    (fun k p hp => by
      obtain ⟨y, hy, e⟩ := hp
      rw [← e]
      exact ntoc_comp_mem_source w (by rw [p1ngA_psi_source]; exact hy.1))
    (fun z hz => by
      obtain ⟨y, hy, rfl⟩ := hz
      rw [hfi, p1ngA_psi_source]; exact hy.1) hε
  refine ⟨r, hr, fun η v hc hrep hv x hx => ?_⟩
  set y : S2 := (ψm).symm x with hy
  have hy2 : y ≠ pt 2 := p1ngA_symm_ne x
  have hxy : ψm y = x := p1ngA_psi_symm x
  have hzC : ι y ∈ Cl := ⟨y, ⟨hy2, by rw [hxy]; exact hx⟩, rfl⟩
  have eV : ((fun z => ψm (ntExp c L η z)) ∘ T.X.areaPt i₀) =
      p1ngV (fun y : S2 => ntExp c L η (ι y)) := by
    rw [hi₀, ntoc_areaPt_comp]; rfl
  have eI : ((fun z => ψm (c.fold z)) ∘ T.X.areaPt i₀) = fun x' : E2 => x' := by
    rw [hi₀, ntoc_areaPt_comp]
    funext x'
    change ψm (c.fold (ι ((ψm).symm x'))) = x'
    rw [hfi, p1ngA_psi_symm]
  have eX : extChartAt 𝓘(ℝ, E2) i₀ (ι y) = x := by
    rw [hi₀, ntExtChart_apply]; exact hxy
  rcases C.ntAtlas.cover (ι y) with ⟨k, p, hp, e⟩ | ⟨j, hj | ⟨p, hp, e⟩⟩
  · replace e : T.X.discPt (C.A.center k) (C.A.ε k) p = ι y := e.symm
    obtain ⟨a, b, c', d⟩ := h η v hc hrep hv k p hp (by rw [e]; exact hzC)
    rw [e] at a b c' d
    rw [eV] at c' d
    erw [eX] at c' d
    rw [eI] at d
    rw [fderiv_fun_id] at d
    rw [hfi, hxy] at b
    refine ⟨?_, b, c', d⟩
    rw [p1ngA_psi_source] at a
    exact a
  · exfalso
    obtain ⟨vb, hvb, -⟩ := ntoc_hol_symm C.hA j
    have hn := C.node_nodal j
    rw [hvb] at hn
    have hx' : T.endPt vb = ι y := hvb.symm.trans hj.symm
    obtain ⟨h1, h2⟩ := NTSph.comp_inj.1 hx'
    have hb := ntoc_main_sgn hstd (vb := vb) (h1 ▸ hw) hn
    rw [hb] at h2
    exact hy2 h2.symm
  · exfalso
    obtain ⟨vb, hvb, -⟩ := ntoc_hol_symm C.hA j
    have hn := C.node_nodal j
    rw [hvb] at hn
    have e' := (ntoc_polar_eq C.hA j hvb p).symm.trans e.symm
    obtain ⟨h1, h2⟩ := NTSph.comp_inj.1 e'
    have hb := ntoc_main_sgn hstd (vb := vb) (h1 ▸ hw) hn
    rw [hb] at h2
    have hp' : C.A.s0 j + 1 ≤ p.1 := hp
    have hp0 : 0 < p.1 := by linarith [C.hs0 j]
    have := p1nf_neck_far (p := p) hp0 (x := x) h2.symm
    linarith

end GWMemoir
