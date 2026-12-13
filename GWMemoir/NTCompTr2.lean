import GWMemoir.NTCompTr

/-!
# The transfer of the blocks between a tree of spheres and one component

HWZ, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §3.1 (p. 66), (4.2)
(p. 102) and Proposition 4.23 (p. 118), for a domain which is a tree of round spheres
(`SphTree`), a normalized centre `c : NTCentre T`, and an atlas `A` of `T.X` along `c.fold` with
the neck charts `nodeChart` and `s₀ ≥ 1`.  `B = ntCompAtlas hA hs0 hcap v` is the atlas of the
component `v` (`GWMemoir.NTCompTr`).

## The cut-offs

* `ntEndW T v b`: `1` if `(v, b)` is an end, `0` otherwise; `ntCompMul T v = 1 − Σ_b χ₄(v, b)`
  and `ntCompMulSq T v = 1 − Σ_b χ₄(v, b)²` on the tree (sums over the ends at `v`), smooth;
  `ntCompChi T v`, the sum read on `S²`; it is `1` above the height `43/50` from a nodal point
  of `v` (`ntCompChi_of_ht`), in particular on the discs of scale `1` at the nodal points.
* `ntCompSec T v η = (1 − Σ χ₄) η`, `ntCompForm T v ξ = (1 − Σ χ₄) ξ`: a section, a form of
  the tree, cut off and read on the component `v`; `ntExtForm T v ρ ζ`: a form `ζ` of the
  component, multiplied by `ρ` and extended by `0` to the tree; `ntCutSec T v η`: `(1 − Σ χ₄) η`
  on `v`, `0` on the other components.

## The transfer

* `ntR₁B`: `(R₁ x)_{o,k} = (1 − Σ χ₄) x_{i,k}` for the disc `o` of `B` coming from the disc `i` of
  `A`, `0` on the discs at the nodal points; **`ntR₁B_rep`**: it maps the representatives of
  `η` to those of `ntCompSec T v η`; **`ntR₁B_mem`**: it maps the section space of `A` into
  that of `B`; `ntR₁`: the restriction to an sc-subspace of the section space of `A`, into
  `H^{3,δ₀}_c(S², (c.u v)*TS²)`.
* `ntS₁B`: the disc blocks of `B` back to the disc blocks of `A` (`0` on the discs of `A` off `v`
  and on the necks); `ntS₁` on `H^{3,δ₀}_c(S², (c.u v)*TS²)`; **`ntS₁R₁_rep`**: `S₁ R₁ x`
  represents `ntCutSec T v η` when `x` represents `η`.
* `ntQ₁B`: `ξ ↦ (1 − Σ χ₄) ξ` from the fibre blocks of `A` to those of `B`;
  **`ntQ₁B_rep`**, **`ntQ₁B_mem`** (the fibre of `A` into the fibre over `c.u v`), `ntQ₁`.
* `ntRFB`: `(1 − Σ χ₄²) w` from the fibre blocks of `B` to the disc blocks of `A`, `0` on the
  necks; **`ntRFB_rep`**: it maps the representatives of a form `ζ` of the component to those of
  `ntExtForm T v (ntCompMulSq T v) ζ`; `ntRF` on the fibre over `c.u v`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The cut-offs of a component -/

section Cut

variable {m : ℕ} (T : SphTree m)

/-- The weight of `(v, b)`: `1` if it is an end of a node, `0` otherwise. -/
def ntEndW (v : Fin (T.k + 1)) (b : Bool) : ℝ := if ntIsEnd T v b then 1 else 0

/-- `Σ_{ends at v} χ₄`, read on `S²`. -/
def ntCompChi (v : Fin (T.k + 1)) (z : S2) : ℝ :=
  ∑ b : Bool, ntEndW T v b * ntCutS (21 / 25) (43 / 50) b z

/-- `Σ_{ends at v} χ₄²`, read on `S²`. -/
def ntCompChiSq (v : Fin (T.k + 1)) (z : S2) : ℝ :=
  ∑ b : Bool, ntEndW T v b * ntCutS (21 / 25) (43 / 50) b z ^ 2

/-- **`1 − Σ_{ends at v} χ₄`** on the tree. -/
def ntCompMul (v : Fin (T.k + 1)) : T.X.S → ℝ := fun y =>
  1 - ∑ b : Bool, ntEndW T v b * ntChi4 T (v, b) y

/-- **`1 − Σ_{ends at v} χ₄²`** on the tree. -/
def ntCompMulSq (v : Fin (T.k + 1)) : T.X.S → ℝ := fun y =>
  1 - ∑ b : Bool, ntEndW T v b * ntChi4 T (v, b) y ^ 2

variable {T}

theorem ntCompMul_smooth (v : Fin (T.k + 1)) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (ntCompMul T v) :=
  contMDiff_const.sub (contMDiff_finsetSum fun _ _ =>
    contMDiff_const.mul (contMDiff_ntCut _ _ _))

theorem ntCompMulSq_smooth (v : Fin (T.k + 1)) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (ntCompMulSq T v) :=
  contMDiff_const.sub (contMDiff_finsetSum fun _ _ =>
    contMDiff_const.mul ((contMDiff_ntCut _ _ _).pow 2))

lemma ntChi4_comp_self (v : Fin (T.k + 1)) (b : Bool) (z : S2) :
    ntChi4 T (v, b) (NTSph.comp T.k v z) = ntCutS (21 / 25) (43 / 50) b z := by
  simp [ntChi4, ntCut_comp]

lemma ntCompMul_comp (v : Fin (T.k + 1)) (z : S2) :
    ntCompMul T v (NTSph.comp T.k v z) = 1 - ntCompChi T v z := by
  simp only [ntCompMul, ntCompChi, ntChi4_comp_self]

lemma ntCompMulSq_comp (v : Fin (T.k + 1)) (z : S2) :
    ntCompMulSq T v (NTSph.comp T.k v z) = 1 - ntCompChiSq T v z := by
  simp only [ntCompMulSq, ntCompChiSq, ntChi4_comp_self]

/-- Above the height `43/50` from `±e₂`, the cut-off at the opposite point vanishes. -/
lemma ntCutS_opp {b : Bool} {z : S2} (hz : 43 / 50 ≤ ntHt b z) :
    ntCutS (21 / 25) (43 / 50) (!b) z = 0 := by
  have h : ntHt (!b) z = -ntHt b z := by cases b <;> simp
  unfold ntCutS
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by rw [h]; linarith) (by norm_num))

/-- **`Σ χ₄ = 1` above the height `43/50` from a nodal point of `v`.** -/
theorem ntCompChi_of_ht {v : Fin (T.k + 1)} {b : Bool} (hb : ntIsEnd T v b) {z : S2}
    (hz : 43 / 50 ≤ ntHt b z) : ntCompChi T v z = 1 := by
  have h1 : ntCutS (21 / 25) (43 / 50) b z = 1 := ntCutS_one (by norm_num) hz
  have h2 := ntCutS_opp hz
  unfold ntCompChi
  rw [Fintype.sum_bool]
  cases b
  · simp only [Bool.not_false] at h2
    simp [ntEndW, hb, h1, h2]
  · simp only [Bool.not_true] at h2
    simp [ntEndW, hb, h1, h2]

theorem ntCompChiSq_of_ht {v : Fin (T.k + 1)} {b : Bool} (hb : ntIsEnd T v b) {z : S2}
    (hz : 43 / 50 ≤ ntHt b z) : ntCompChiSq T v z = 1 := by
  have h1 : ntCutS (21 / 25) (43 / 50) b z = 1 := ntCutS_one (by norm_num) hz
  have h2 := ntCutS_opp hz
  unfold ntCompChiSq
  rw [Fintype.sum_bool]
  cases b
  · simp only [Bool.not_false] at h2
    simp [ntEndW, hb, h1, h2]
  · simp only [Bool.not_true] at h2
    simp [ntEndW, hb, h1, h2]

/-- `Σ χ₄ = 1` on the disc of scale `1` at a nodal point of `v`. -/
theorem ntCompChi_disc {v : Fin (T.k + 1)} {b : Bool} (hb : ntIsEnd T v b) {p : ℝ × ℝ}
    (hp : p ∈ discD) : ntCompChi T v (sphere3.discPt (ntSignPt b) 1 p) = 1 :=
  ntCompChi_of_ht hb (ntHt_discPt_ge b hp)

/-- `(1 − Σ χ₄) η`, read on the component `v`. -/
def ntCompSec (T : SphTree m) (v : Fin (T.k + 1)) (η : Section E2 T.X) : Section E2 sphere3 :=
  fun z => (1 - ntCompChi T v z) • η (NTSph.comp T.k v z)

/-- `(1 − Σ χ₄) ξ`, read on the component `v`. -/
def ntCompForm (T : SphTree m) (v : Fin (T.k + 1)) (ξ : Form E2 T.X) : Form E2 sphere3 :=
  fun z => (1 - ntCompChi T v z) • ξ (NTSph.comp T.k v z)

/-- A form of the component `v`, multiplied by `ρ` and extended by `0` to the tree. -/
def ntExtForm (T : SphTree m) (v : Fin (T.k + 1)) (ρ : T.X.S → ℝ) (ζ : Form E2 sphere3) :
    Form E2 T.X := fun y =>
  if (NTSph.proj T.k y).1 = v then ρ y • ζ (NTSph.proj T.k y).2 else 0

/-- `(1 − Σ χ₄) η` on the component `v`, `0` on the other components. -/
def ntCutSec (T : SphTree m) (v : Fin (T.k + 1)) (η : Section E2 T.X) : Section E2 T.X :=
  fun y => (if (NTSph.proj T.k y).1 = v then ntCompMul T v y else 0) • η y

lemma ntExtForm_comp (v : Fin (T.k + 1)) (ρ : T.X.S → ℝ) (ζ : Form E2 sphere3) (z : S2) :
    ntExtForm T v ρ ζ (NTSph.comp T.k v z) = ρ (NTSph.comp T.k v z) • ζ z := by
  simp [ntExtForm, NTSph.proj_comp]

lemma ntExtForm_comp_ne {v v' : Fin (T.k + 1)} (h : v' ≠ v) (ρ : T.X.S → ℝ)
    (ζ : Form E2 sphere3) (z : S2) : ntExtForm T v ρ ζ (NTSph.comp T.k v' z) = 0 := by
  simp [ntExtForm, NTSph.proj_comp, h]

lemma ntCutSec_comp (v : Fin (T.k + 1)) (η : Section E2 T.X) (z : S2) :
    ntCutSec T v η (NTSph.comp T.k v z) =
      (1 - ntCompChi T v z) • η (NTSph.comp T.k v z) := by
  simp [ntCutSec, NTSph.proj_comp, ntCompMul_comp]

lemma ntCutSec_comp_ne {v v' : Fin (T.k + 1)} (h : v' ≠ v) (η : Section E2 T.X) (z : S2) :
    ntCutSec T v η (NTSph.comp T.k v' z) = 0 := by
  simp [ntCutSec, NTSph.proj_comp, h]

/-- At a point above the height `43/50` from a nodal point, `ntCutSec` vanishes. -/
lemma ntCutSec_of_ht (v : Fin (T.k + 1)) (η : Section E2 T.X) {vb : Fin (T.k + 1) × Bool}
    (hvb : ntIsEnd T vb.1 vb.2) {z : S2} (hz : 43 / 50 ≤ ntHt vb.2 z) :
    ntCutSec T v η (NTSph.comp T.k vb.1 z) = 0 := by
  by_cases hv : vb.1 = v
  · have hb : ntIsEnd T v vb.2 := hv ▸ hvb
    rw [show NTSph.comp T.k vb.1 z = NTSph.comp T.k v z by rw [hv], ntCutSec_comp,
      ntCompChi_of_ht hb hz, sub_self, zero_smul]
  · exact ntCutSec_comp_ne hv η z

/-- At a point above the height `43/50` from a nodal point, `ntExtForm` with the multiplier
`1 − Σ χ₄²` vanishes. -/
lemma ntExtForm_of_ht (v : Fin (T.k + 1)) (ζ : Form E2 sphere3) {vb : Fin (T.k + 1) × Bool}
    (hvb : ntIsEnd T vb.1 vb.2) {z : S2} (hz : 43 / 50 ≤ ntHt vb.2 z) :
    ntExtForm T v (ntCompMulSq T v) ζ (NTSph.comp T.k vb.1 z) = 0 := by
  by_cases hv : vb.1 = v
  · have hb : ntIsEnd T v vb.2 := hv ▸ hvb
    rw [show NTSph.comp T.k vb.1 z = NTSph.comp T.k v z by rw [hv], ntExtForm_comp,
      ntCompMulSq_comp, ntCompChiSq_of_ht hb hz, sub_self, zero_smul]
  · exact ntExtForm_comp_ne hv _ ζ z

end Cut

/-! ## 2. Pointwise identities -/

section Point

variable {m : ℕ} {T : SphTree m} (c : NTCentre T)

/-- The representative of `(1 − Σ χ₄) η` on the component, from that of `η` on the tree. -/
lemma ntSec_core (v : Fin (T.k + 1)) (η : Section E2 T.X) (z w : S2)
    (k : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) :
    chiP p * ntCompMul T v (NTSph.comp T.k v w) *
        (discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) (c.fold (NTSph.comp T.k v w))
          (c.fold (NTSph.comp T.k v z)) (c.fold (NTSph.comp T.k v w))
          (η (NTSph.comp T.k v w)))) =
      discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) (c.u v w) (c.u v z) (c.u v w)
        ((1 - ntCompChi T v w) • η (NTSph.comp T.k v w))) := by
  rw [c.fold_comp_apply, c.fold_comp_apply, ntCompMul_comp, map_smul, map_smul, smul_eq_mul]
  have h := p1ncb_discCut_chiP p
  linear_combination (1 - ntCompChi T v w) * crd k (tangentCoordChange 𝓘(ℝ, E2) (c.u v w)
    (c.u v z) (c.u v w) (η (NTSph.comp T.k v w))) * h

/-- The representative of `ntCutSec` on a disc of the component `v`. -/
lemma ntCutSec_core (v : Fin (T.k + 1)) (η : Section E2 T.X) (z w : S2)
    (k : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) :
    chiP p * ntCompMul T v (NTSph.comp T.k v w) *
        (discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) (c.fold (NTSph.comp T.k v w))
          (c.fold (NTSph.comp T.k v z)) (c.fold (NTSph.comp T.k v w))
          (η (NTSph.comp T.k v w)))) =
      discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) (c.fold (NTSph.comp T.k v w))
          (c.fold (NTSph.comp T.k v z)) (c.fold (NTSph.comp T.k v w))
          (ntCutSec T v η (NTSph.comp T.k v w))) := by
  rw [ntCutSec_comp, ← ntCompMul_comp, map_smul, map_smul, smul_eq_mul]
  have h := p1ncb_discCut_chiP p
  linear_combination ntCompMul T v (NTSph.comp T.k v w) *
    crd k (tangentCoordChange 𝓘(ℝ, E2) (c.fold (NTSph.comp T.k v w))
      (c.fold (NTSph.comp T.k v z)) (c.fold (NTSph.comp T.k v w)) (η (NTSph.comp T.k v w))) * h

/-- `(1 − Σ χ₄) ξ` read in the charts of the component. -/
lemma ntCompForm_formAt (v : Fin (T.k + 1)) (ξ : Form E2 T.X) (z w : S2) :
    formAt (c.u v) z (ntCompForm T v ξ) w =
      (1 - ntCompChi T v w) • formAt c.fold (NTSph.comp T.k v z) ξ (NTSph.comp T.k v w) := by
  change (tangentCoordChange 𝓘(ℝ, E2) (c.u v w) (c.u v z) (c.u v w)).comp
      (((1 - ntCompChi T v w) • ξ (NTSph.comp T.k v w)).comp
        (tangentCoordChange 𝓘(ℝ, E2) z w w)) =
    (1 - ntCompChi T v w) • (tangentCoordChange 𝓘(ℝ, E2) (c.fold (NTSph.comp T.k v w))
      (c.fold (NTSph.comp T.k v z)) (c.fold (NTSph.comp T.k v w))).comp
      ((ξ (NTSph.comp T.k v w)).comp (tangentCoordChange 𝓘(ℝ, E2) (NTSph.comp T.k v z)
        (NTSph.comp T.k v w) (NTSph.comp T.k v w)))
  rw [ntTcc_comp, c.fold_comp_apply, c.fold_comp_apply]
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, map_smul]

/-- A form of the component, extended to the tree, read in the charts of the tree. -/
lemma ntExtForm_formAt (v : Fin (T.k + 1)) (ρ : T.X.S → ℝ) (ζ : Form E2 sphere3) (z w : S2) :
    formAt c.fold (NTSph.comp T.k v z) (ntExtForm T v ρ ζ) (NTSph.comp T.k v w) =
      ρ (NTSph.comp T.k v w) • formAt (c.u v) z ζ w := by
  change (tangentCoordChange 𝓘(ℝ, E2) (c.fold (NTSph.comp T.k v w))
      (c.fold (NTSph.comp T.k v z)) (c.fold (NTSph.comp T.k v w))).comp
      ((ntExtForm T v ρ ζ (NTSph.comp T.k v w)).comp (tangentCoordChange 𝓘(ℝ, E2)
        (NTSph.comp T.k v z) (NTSph.comp T.k v w) (NTSph.comp T.k v w))) =
    ρ (NTSph.comp T.k v w) • (tangentCoordChange 𝓘(ℝ, E2) (c.u v w) (c.u v z) (c.u v w)).comp
      ((ζ w).comp (tangentCoordChange 𝓘(ℝ, E2) z w w))
  rw [ntTcc_comp, c.fold_comp_apply, c.fold_comp_apply, ntExtForm_comp]
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, map_smul]

lemma ntExtForm_formAt_ne {v v' : Fin (T.k + 1)} (h : v' ≠ v) (ρ : T.X.S → ℝ)
    (ζ : Form E2 sphere3) (z : T.X.S) (w : S2) :
    formAt c.fold z (ntExtForm T v ρ ζ) (NTSph.comp T.k v' w) = 0 := by
  unfold formAt
  rw [ntExtForm_comp_ne h, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

/-- The representative of `(1 − Σ χ₄) ξ` on the component, from that of `ξ` on the tree. -/
lemma ntForm_core (v : Fin (T.k + 1)) (ξ : Form E2 T.X) (z w : S2) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) :
    chiP p * ntCompMul T v (NTSph.comp T.k v w) *
        (discCut p * crd k (formAt c.fold (NTSph.comp T.k v z) ξ (NTSph.comp T.k v w)
          (EuclideanSpace.single d 1))) =
      discCut p * crd k (formAt (c.u v) z (ntCompForm T v ξ) w (EuclideanSpace.single d 1)) := by
  rw [ntCompForm_formAt, ntCompMul_comp, _root_.smul_apply, map_smul, smul_eq_mul]
  have h := p1ncb_discCut_chiP p
  linear_combination (1 - ntCompChi T v w) * crd k (formAt c.fold (NTSph.comp T.k v z) ξ
    (NTSph.comp T.k v w) (EuclideanSpace.single d 1)) * h

lemma ntCompForm_formAt_of_chi (v : Fin (T.k + 1)) (ξ : Form E2 T.X) (z : S2) {w : S2}
    (hw : ntCompChi T v w = 1) : formAt (c.u v) z (ntCompForm T v ξ) w = 0 := by
  rw [ntCompForm_formAt, hw, sub_self, zero_smul]

/-- The representative of a form of the component, extended to the tree. -/
lemma ntExt_core (v : Fin (T.k + 1)) (ζ : Form E2 sphere3) (z w : S2) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) :
    chiP p * ntCompMulSq T v (NTSph.comp T.k v w) *
        (discCut p * crd k (formAt (c.u v) z ζ w (EuclideanSpace.single d 1))) =
      discCut p * crd k (formAt c.fold (NTSph.comp T.k v z) (ntExtForm T v (ntCompMulSq T v) ζ)
        (NTSph.comp T.k v w) (EuclideanSpace.single d 1)) := by
  rw [ntExtForm_formAt, _root_.smul_apply, map_smul, smul_eq_mul]
  have h := p1ncb_discCut_chiP p
  linear_combination ntCompMulSq T v (NTSph.comp T.k v w) *
    crd k (formAt (c.u v) z ζ w (EuclideanSpace.single d 1)) * h

/-- The anti-linearity off the nodes passes to the component. -/
theorem ntCompForm_anti (v : Fin (T.k + 1)) {ξ : Form E2 T.X}
    (h : IsAntiOff jStd T.X c.fold ξ) : IsAntiOff jStd sphere3 (c.u v) (ntCompForm T v ξ) := by
  intro (z : S2) _
  by_cases hz : NTSph.comp T.k v z ∈ T.X.nodalPts
  · obtain ⟨b, hb, rfl⟩ := ntIsEnd_of_nodal v hz
    have e : ntCompForm T v ξ (ntSignPt b) = 0 := by
      change (1 - ntCompChi T v (ntSignPt b)) • ξ (NTSph.comp T.k v (ntSignPt b)) = 0
      rw [ntCompChi_of_ht hb (by rw [ntHt_signPt]; norm_num), sub_self, zero_smul]
    rw [e]
    exact Submodule.zero_mem _
  · have h1 := h (NTSph.comp T.k v z) fun q hq hzq => hz ⟨q, hq, hzq⟩
    change (jStd.J (c.u v z)).comp ((1 - ntCompChi T v z) • ξ (NTSph.comp T.k v z)) =
      -(((1 - ntCompChi T v z) • ξ (NTSph.comp T.k v z)).comp (jStd.J z))
    have h2 : (jStd.J (c.fold (NTSph.comp T.k v z))).comp (ξ (NTSph.comp T.k v z)) =
        -((ξ (NTSph.comp T.k v z)).comp ((NTSph.ntJ T.k).J (NTSph.comp T.k v z))) := h1
    rw [c.fold_comp_apply, NTSph.ntJ_comp] at h2
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, h2, smul_neg]
    rfl

/-- `(1 − Σ χ₄) η` is continuous along `c.u v` when `η` is continuous along `c.fold`. -/
theorem ntCompSec_cont (v : Fin (T.k + 1)) {η : Section E2 T.X}
    (hc : IsContSection c.fold η) : IsContSection (c.u v) (ntCompSec T v η) := fun (x : S2) => by
  have h1 : ContinuousAt (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2)
      (c.fold (NTSph.comp T.k v y)) (c.fold (NTSph.comp T.k v x))
      (c.fold (NTSph.comp T.k v y)) (η (NTSph.comp T.k v y))) x :=
    (hc (NTSph.comp T.k v x)).comp (f := NTSph.comp T.k v)
      (NTSph.continuous_comp T.k v).continuousAt
  have h2 : ContinuousAt (fun y : S2 => 1 - ntCompChi T v y) x := by
    refine (continuous_const.sub (continuous_finsetSum _ fun b _ =>
      continuous_const.mul (contMDiff_ntCutS _ _ b).continuous)).continuousAt
  refine (h2.smul h1).congr (Eventually.of_forall fun y => ?_)
  change (1 - ntCompChi T v y) • tangentCoordChange 𝓘(ℝ, E2) (c.fold (NTSph.comp T.k v y))
      (c.fold (NTSph.comp T.k v x)) (c.fold (NTSph.comp T.k v y)) (η (NTSph.comp T.k v y)) =
    tangentCoordChange 𝓘(ℝ, E2) (c.u v y) (c.u v x) (c.u v y)
      ((1 - ntCompChi T v y) • η (NTSph.comp T.k v y))
  rw [c.fold_comp_apply, c.fold_comp_apply, map_smul]

end Point

/-! ## 3. The transfer of the sections -/

section Sec

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} {A : SectionAtlas (E := E2) T.X c.fold}
  (hA : ∀ j, A.hol j = T.nodeChart (A.node j)) (hs0 : ∀ j, 1 ≤ A.s0 j) (hcap : NTNodeDiscs c)
  (v : Fin (T.k + 1)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "CA" => ntCompAtlas hA hs0 hcap v
local notation "r2" => Module.finrank ℝ E2

variable (A) in
/-- The disc of `A` behind a disc of the component `v` (none at a nodal point). -/
def ntIxR (o : Fin (Fintype.card (NTCompIx A v)) × Fin r2) : Option (Fin A.nd × Fin r2) :=
  Sum.elim (fun i => some (i.1, o.2)) (fun _ => none) ((ntCompEquiv A v).symm o.1)

variable (A) in
/-- The disc of the component `v` of a disc of `A` centred on `v`. -/
def ntIxS (o : Fin A.nd × Fin r2) : Option (Fin (Fintype.card (NTCompIx A v)) × Fin r2) :=
  if h : (NTSph.proj T.k (A.center o.1)).1 = v then
    some (ntCompEquiv A v (Sum.inl ⟨o.1, h⟩), o.2) else none

lemma ntIxR_inl {n : Fin (Fintype.card (NTCompIx A v))}
    {i : {i : Fin A.nd // (NTSph.proj T.k (A.center i)).1 = v}}
    (ho : (ntCompEquiv A v).symm n = Sum.inl i) (k : Fin r2) :
    ntIxR A v (n, k) = some (i.1, k) := by
  simp [ntIxR, ho]

lemma ntIxR_inr {n : Fin (Fintype.card (NTCompIx A v))} {b : {b : Bool // ntIsEnd T v b}}
    (ho : (ntCompEquiv A v).symm n = Sum.inr b) (k : Fin r2) : ntIxR A v (n, k) = none := by
  simp [ntIxR, ho]

/-- Multiplication by `1 − Σ χ₄` on the disc blocks of `A`. -/
def ntMS : ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono) :=
  p1ncbMulS δ h0 hmono (fun i => contDiff_p1ncbC (A := A) T.chartsOnto (ntCompMul_smooth v) i)
    (fun i => tsupport_p1ncbC (A := A) _ i)

/-- **`R₁`**: `(1 − Σ χ₄) x_{i,k}` on the discs of the component `v` coming from discs of `A`,
`0` on the discs at the nodal points, from the blocks of `A` to the blocks of the atlas of `v`. -/
def ntR₁B : ScOperator (blocks A δ h0 hmono) (blocks CA δ h0 hmono) :=
  ((p1ncbPull (Neck.scCyl δ h0 hmono) (ntIxR A v)).prodMap (ScOperator.zero _ _)).comp
    (ntMS v δ h0 hmono)

lemma ntR₁B_inl (x : (blocks A δ h0 hmono) 0) {n : Fin (CA).nd}
    {i : {i : Fin A.nd // (NTSph.proj T.k (A.center i)).1 = v}}
    (ho : (ntCompEquiv A v).symm n = Sum.inl i) (k : Fin r2) :
    (ntR₁B hA hs0 hcap v δ h0 hmono 0 x).1 (n, k) = (ntMS v δ h0 hmono 0 x).1 (i.1, k) :=
  (congrFun (p1ncb_prod_comp_fst _ _ (ntMS v δ h0 hmono) 0 x) (n, k)).trans
    (p1ncbPull_some _ (ntIxR_inl v ho k) 0 _)

lemma ntR₁B_inr (x : (blocks A δ h0 hmono) 0) {n : Fin (CA).nd}
    {b : {b : Bool // ntIsEnd T v b}} (ho : (ntCompEquiv A v).symm n = Sum.inr b)
    (k : Fin r2) : (ntR₁B hA hs0 hcap v δ h0 hmono 0 x).1 (n, k) = 0 :=
  (congrFun (p1ncb_prod_comp_fst _ _ (ntMS v δ h0 hmono) 0 x) (n, k)).trans
    (p1ncbPull_none _ (ntIxR_inr v ho k) 0 _)

/-- **`R₁` on the representatives**: it maps the representatives of `η` along `c.fold` to those
of `(1 − Σ χ₄) η` along `c.u v`. -/
theorem ntR₁B_rep {η : Section E2 T.X} {x : (blocks A δ h0 hmono) 0}
    (hr : IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) η x) :
    IsRep (A := CA) (δ := δ) (h0 := h0) (hmono := hmono) (ntCompSec T v η)
      (ntR₁B hA hs0 hcap v δ h0 hmono 0 x) := by
  refine ⟨fun n k => ?_, fun j => j.elim0⟩
  rcases ho : (ntCompEquiv A v).symm n with i | b
  · have e : discBlock (A := CA) (ntR₁B hA hs0 hcap v δ h0 hmono 0 x) n k =
        (ntMS v δ h0 hmono 0 x).1 (i.1, k) := ntR₁B_inl hA hs0 hcap v δ h0 hmono x ho k
    rw [e]
    filter_upwards [coeFn_p1ncbMulS δ h0 hmono
      (fun i => contDiff_p1ncbC (A := A) T.chartsOnto (ntCompMul_smooth v) i)
      (fun i => tsupport_p1ncbC (A := A) _ i) x i.1 k, hr.1 i.1 k] with p hp1 hp2
    refine hp1.trans ?_
    change p1ncbC A (ntCompMul T v) i.1 p * H.val (discBlock (A := A) x i.1 k) p = _
    rw [hp2]
    have e1 : p1ncbC A (ntCompMul T v) i.1 p * discRep A i.1 k η p =
        chiP p * ntCompMul T v (NTSph.comp T.k v (sphere3.discPt (ntCompCen (Sum.inl i))
          (ntCompSc (Sum.inl i)) p)) *
        (discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2)
          (c.fold (NTSph.comp T.k v (sphere3.discPt (ntCompCen (Sum.inl i))
            (ntCompSc (Sum.inl i)) p)))
          (c.fold (NTSph.comp T.k v (ntCompCen (Sum.inl i))))
          (c.fold (NTSph.comp T.k v (sphere3.discPt (ntCompCen (Sum.inl i))
            (ntCompSc (Sum.inl i)) p)))
          (η (NTSph.comp T.k v (sphere3.discPt (ntCompCen (Sum.inl i))
            (ntCompSc (Sum.inl i)) p))))) := by
      unfold p1ncbC discRep
      rw [ntDiscPt_inl i, ← ntCompCen_inl i]
    have e2 : discRep (CA) n k (ntCompSec T v η) p =
        discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2)
          (c.u v (sphere3.discPt (ntCompCen (Sum.inl i)) (ntCompSc (Sum.inl i)) p))
          (c.u v (ntCompCen (Sum.inl i)))
          (c.u v (sphere3.discPt (ntCompCen (Sum.inl i)) (ntCompSc (Sum.inl i)) p))
          (ntCompSec T v η (sphere3.discPt (ntCompCen (Sum.inl i))
            (ntCompSc (Sum.inl i)) p))) := by
      unfold discRep
      rw [ntCompAtlas_center, ntCompAtlas_ε, ho]
    rw [e1, e2]
    exact ntSec_core c v η _ _ k p
  · have e : discBlock (A := CA) (ntR₁B hA hs0 hcap v δ h0 hmono 0 x) n k = 0 :=
      ntR₁B_inr hA hs0 hcap v δ h0 hmono x ho k
    rw [e]
    refine val_zero_ae.trans (EventuallyEq.of_eq (funext fun p => ?_))
    have e2 : discRep (CA) n k (ntCompSec T v η) p =
        discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2)
          (c.u v (sphere3.discPt (ntSignPt b.1) 1 p)) (c.u v (ntSignPt b.1))
          (c.u v (sphere3.discPt (ntSignPt b.1) 1 p))
          ((1 - ntCompChi T v (sphere3.discPt (ntSignPt b.1) 1 p)) •
            η (NTSph.comp T.k v (sphere3.discPt (ntSignPt b.1) 1 p)))) := by
      unfold discRep
      rw [ntCompAtlas_center, ntCompAtlas_ε, ho]
      rfl
    rw [e2]
    by_cases hp : discCut p = 0
    · rw [hp, zero_mul]; rfl
    · rw [ntCompChi_disc b.2 (discD_of_discCut_ne hp), sub_self, zero_smul, map_zero,
        map_zero, mul_zero]
      rfl

/-- **`R₁` maps the section space of `A` into the section space of the component.** -/
theorem ntR₁B_mem {x : (blocks A δ h0 hmono) 0} (hx : x ∈ sectionSpace A δ h0 hmono) :
    ntR₁B hA hs0 hcap v δ h0 hmono 0 x ∈ sectionSpace (CA) δ h0 hmono := by
  have hmap : MapsTo (ntR₁B hA hs0 hcap v δ h0 hmono 0)
      (sectionsSub A δ h0 hmono : Set ((blocks A δ h0 hmono) 0))
      (sectionsSub (CA) δ h0 hmono : Set ((blocks (CA) δ h0 hmono) 0)) := by
    rintro y ⟨η, hc, -, hr⟩
    exact ⟨ntCompSec T v η, ntCompSec_cont c v hc, fun _ _ hxy => absurd hxy (notMem_empty _),
      ntR₁B_rep hA hs0 hcap v δ h0 hmono hr⟩
  have hx' : x ∈ closure (sectionsSub A δ h0 hmono : Set ((blocks A δ h0 hmono) 0)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hx
  have := map_mem_closure (ntR₁B hA hs0 hcap v δ h0 hmono 0).continuous hx' hmap
  rw [← Submodule.topologicalClosure_coe] at this
  exact this

variable (hD : DiscsInCharts A)

local notation "SB" => S2Q.qSecSc (c.contMDiff_u v) (ntCompAtlas_discsInCharts hA hs0 hcap v hD)
  δ h0 hmono

/-- **`R₁ : η ↦ (1 − Σ χ₄) η`** on an sc-subspace `B` of the section space of `A`, into
`H^{3,δ₀}_c(S², (c.u v)*TS²)` for the atlas of the component. -/
def ntR₁ {B : Submodule ℝ ((blocks A δ h0 hmono) 0)} (hB : (blocks A δ h0 hmono).IsScSubspace B)
    (hBA : B ≤ sectionSpace A δ h0 hmono) : ScOperator ((blocks A δ h0 hmono).ofSubspace hB) SB :=
  (ntR₁B hA hs0 hcap v δ h0 hmono).restrict hB
    (sectionsDense_of_discsInCharts rfl sphere3_chartsOnto (c.contMDiff_u v) (CA)
      (ntCompAtlas_discsInCharts hA hs0 hcap v hD) δ h0 hmono)
    fun _ hx => ntR₁B_mem hA hs0 hcap v δ h0 hmono (hBA hx)

lemma ntR₁_coe {B : Submodule ℝ ((blocks A δ h0 hmono) 0)}
    (hB : (blocks A δ h0 hmono).IsScSubspace B) (hBA : B ≤ sectionSpace A δ h0 hmono)
    (x : ((blocks A δ h0 hmono).ofSubspace hB) 0) :
    (ntR₁ hA hs0 hcap v δ h0 hmono hD hB hBA 0 x).1 = ntR₁B hA hs0 hcap v δ h0 hmono 0 x.1 :=
  rfl

/-- **`S₁`**: the disc blocks of the atlas of the component back to the disc blocks of `A`, `0`
on the discs of `A` off `v` and on the necks. -/
def ntS₁B : ScOperator (blocks CA δ h0 hmono) (blocks A δ h0 hmono) :=
  (p1ncbPull (Neck.scCyl δ h0 hmono) (ntIxS A v)).prodMap (ScOperator.zero _ _)

/-- **`S₁`** on `H^{3,δ₀}_c(S², (c.u v)*TS²)`. -/
def ntS₁ : ScOperator SB (blocks A δ h0 hmono) :=
  (ntS₁B hA hs0 hcap v δ h0 hmono).comp
    (p1ncbIncl (sectionsDense_of_discsInCharts rfl sphere3_chartsOnto (c.contMDiff_u v) (CA)
      (ntCompAtlas_discsInCharts hA hs0 hcap v hD) δ h0 hmono))

/-- **`S₁ R₁ x` represents `(1 − Σ χ₄) η` on `v`, `0` off `v`**, when `x` represents `η`. -/
theorem ntS₁R₁_rep {η : Section E2 T.X} {x : (blocks A δ h0 hmono) 0}
    (hr : IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) η x) :
    IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (ntCutSec T v η)
      (ntS₁B hA hs0 hcap v δ h0 hmono 0 (ntR₁B hA hs0 hcap v δ h0 hmono 0 x)) := by
  have hnode : ∀ j, ∃ vb, A.node j = T.endPt vb ∧ ntIsEnd T vb.1 vb.2 := fun j => by
    obtain ⟨q, hq, hj⟩ := A.node_nodal j
    obtain ⟨vb, hvb⟩ := T.exists_endPt_of_nodal ⟨q, hq, hj⟩
    exact ⟨vb, hvb, ntIsEnd_iff.2 (hvb ▸ ⟨q, hq, hj⟩)⟩
  refine ⟨fun i k => ?_, fun j k => ⟨?_, ?_⟩⟩
  · by_cases hi : (NTSph.proj T.k (A.center i)).1 = v
    · set i' : {i : Fin A.nd // (NTSph.proj T.k (A.center i)).1 = v} := ⟨i, hi⟩
      have e : discBlock (A := A) (ntS₁B hA hs0 hcap v δ h0 hmono 0
          (ntR₁B hA hs0 hcap v δ h0 hmono 0 x)) i k = (ntMS v δ h0 hmono 0 x).1 (i, k) :=
        (p1ncbPull_some _ (f := ntIxS A v) (k := (i, k)) (i := (ntCompEquiv A v (Sum.inl i'), k))
          (dif_pos hi) 0 _).trans
          (ntR₁B_inl hA hs0 hcap v δ h0 hmono x (Equiv.symm_apply_apply _ _) k)
      rw [e]
      filter_upwards [coeFn_p1ncbMulS δ h0 hmono
        (fun i => contDiff_p1ncbC (A := A) T.chartsOnto (ntCompMul_smooth v) i)
        (fun i => tsupport_p1ncbC (A := A) _ i) x i k, hr.1 i k] with p hp1 hp2
      refine hp1.trans ?_
      change p1ncbC A (ntCompMul T v) i p * H.val (discBlock (A := A) x i k) p = _
      rw [hp2]
      unfold p1ncbC discRep
      rw [show T.X.discPt (A.center i) (A.ε i) p = T.X.discPt (A.center i'.1) (A.ε i'.1) p
        from rfl, ntDiscPt_inl i', show A.center i = A.center i'.1 from rfl, ntCompCen_inl i']
      exact ntCutSec_core c v η _ _ k p
    · have e : discBlock (A := A) (ntS₁B hA hs0 hcap v δ h0 hmono 0
          (ntR₁B hA hs0 hcap v δ h0 hmono 0 x)) i k = 0 :=
        p1ncbPull_none _ (f := ntIxS A v) (k := (i, k)) (dif_neg hi) 0 _
      rw [e]
      refine val_zero_ae.trans (EventuallyEq.of_eq (funext fun p => ?_))
      have h1 := ntDiscPt_comp T (NTSph.proj T.k (A.center i)).1 (NTSph.proj T.k (A.center i)).2
        (A.ε i) p
      rw [NTSph.comp_proj] at h1
      change (0 : ℝ) = discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) _ _ _
        (ntCutSec T v η (T.X.discPt (A.center i) (A.ε i) p)))
      rw [h1, ntCutSec_comp_ne hi η
        (sphere3.discPt (NTSph.proj T.k (A.center i)).2 (A.ε i) p), map_zero, map_zero, mul_zero]
  · obtain ⟨vb, hvb, hend⟩ := hnode j
    change (0 : ℝ) = crd k (ntCutSec T v η (A.node j))
    rw [hvb, SphTree.endPt, ntCutSec_of_ht v η hend (by rw [ntHt_signPt]; norm_num), map_zero]
  · obtain ⟨vb, hvb, hend⟩ := hnode j
    have e : neckRep A j k (ntCutSec T v η) = 0 := by
      funext p
      by_cases hp : 0 ≤ p.1
      · obtain ⟨z, hz, hh⟩ := ntNeck_ht hA hs0 j hvb (p.1 + A.s0 j, p.2)
          (by change A.s0 j ≤ p.1 + A.s0 j; linarith)
        change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) _ _ _
          (ntCutSec T v η (T.X.polar (A.hol j) (p.1 + A.s0 j, p.2)))) -
          crd k (ntCutSec T v η (A.node j))) = 0
        rw [hz, ntCutSec_of_ht v η hend (le_trans (by norm_num) hh), hvb, SphTree.endPt,
          ntCutSec_of_ht v η hend (by rw [ntHt_signPt]; norm_num)]
        simp
      · have h0' : Real.smoothTransition p.1 = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith)
        simp [neckRep, h0']
    change (H.val (0 : H 3 (Neck.δ_nonneg δ h0 hmono 0)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    exact val_zero_ae.trans (EventuallyEq.of_eq e.symm)

end Sec

/-! ## 4. The transfer of the forms -/

section Form

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} {A : SectionAtlas (E := E2) T.X c.fold}
  (hA : ∀ j, A.hol j = T.nodeChart (A.node j)) (hs0 : ∀ j, 1 ≤ A.s0 j) (hcap : NTNodeDiscs c)
  (v : Fin (T.k + 1)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "CA" => ntCompAtlas hA hs0 hcap v
local notation "r2" => Module.finrank ℝ E2

variable (A) in
/-- The disc of `A` behind a disc of the component `v`, for the forms. -/
def ntIxQ (o : Fin (Fintype.card (NTCompIx A v)) × Fin 2 × Fin r2) :
    Option (Fin A.nd × Fin 2 × Fin r2) :=
  Sum.elim (fun i => some (i.1, o.2)) (fun _ => none) ((ntCompEquiv A v).symm o.1)

variable (A) in
/-- The disc of the component `v` of a disc of `A` centred on `v`, for the forms. -/
def ntIxF (o : Fin A.nd × Fin 2 × Fin r2) :
    Option (Fin (Fintype.card (NTCompIx A v)) × Fin 2 × Fin r2) :=
  if h : (NTSph.proj T.k (A.center o.1)).1 = v then
    some (ntCompEquiv A v (Sum.inl ⟨o.1, h⟩), o.2) else none

/-- Multiplication by `1 − Σ χ₄` on the disc blocks of the forms of `A`. -/
def ntMF : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono) :=
  p1ncbMulF δ h0 hmono (fun i => contDiff_p1ncbC (A := A) T.chartsOnto (ntCompMul_smooth v) i)
    (fun i => tsupport_p1ncbC (A := A) _ i)

/-- Multiplication by `1 − Σ χ₄²` on the disc blocks of the forms of `A`. -/
def ntMFSq : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono) :=
  p1ncbMulF δ h0 hmono
    (fun i => contDiff_p1ncbC (A := A) T.chartsOnto (ntCompMulSq_smooth v) i)
    (fun i => tsupport_p1ncbC (A := A) _ i)

/-- **`Q₁ : ξ ↦ (1 − Σ χ₄) ξ`** from the fibre blocks of `A` to the fibre blocks of the atlas of
the component, `0` on the discs at the nodal points. -/
def ntQ₁B : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks CA δ h0 hmono) :=
  ((p1ncbPull (Neck.scCylOff 2 δ h0 hmono) (ntIxQ A v)).prodMap (ScOperator.zero _ _)).comp
    (ntMF v δ h0 hmono)

/-- **`Q₁` on the representatives**: a representative of a form `ξ` along `c.fold` goes to a
representative of `(1 − Σ χ₄) ξ` along `c.u v`. -/
theorem ntQ₁B_rep {ξ : Form E2 T.X} {w : (fibreBlocks A δ h0 hmono) 0}
    (hr : IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) ξ w) :
    IsFormRep (A := CA) (δ := δ) (h0 := h0) (hmono := hmono) (ntCompForm T v ξ)
      (ntQ₁B hA hs0 hcap v δ h0 hmono 0 w) := by
  refine ⟨fun n d k => ?_, fun j => j.elim0⟩
  rcases ho : (ntCompEquiv A v).symm n with i | b
  · have e : fDiscBlock (A := CA) (ntQ₁B hA hs0 hcap v δ h0 hmono 0 w) n d k =
        (ntMF v δ h0 hmono 0 w).1 (i.1, d, k) :=
      p1ncbPull_some (Neck.scCylOff 2 δ h0 hmono) (f := ntIxQ A v) (k := (n, d, k))
        (i := (i.1, d, k)) (by simp [ntIxQ, ho]) 0 _
    rw [e]
    filter_upwards [coeFn_p1ncbMulF δ h0 hmono
      (fun i => contDiff_p1ncbC (A := A) T.chartsOnto (ntCompMul_smooth v) i)
      (fun i => tsupport_p1ncbC (A := A) _ i) w i.1 d k, hr.1 i.1 d k] with p hp1 hp2
    refine hp1.trans ?_
    change p1ncbC A (ntCompMul T v) i.1 p * H.val (fDiscBlock (A := A) w i.1 d k) p = _
    rw [hp2]
    have e1 : p1ncbC A (ntCompMul T v) i.1 p * formDiscRep A i.1 d k ξ p =
        chiP p * ntCompMul T v (NTSph.comp T.k v (sphere3.discPt (ntCompCen (Sum.inl i))
          (ntCompSc (Sum.inl i)) p)) *
        (discCut p * crd k (formAt c.fold (NTSph.comp T.k v (ntCompCen (Sum.inl i))) ξ
          (NTSph.comp T.k v (sphere3.discPt (ntCompCen (Sum.inl i)) (ntCompSc (Sum.inl i)) p))
          (EuclideanSpace.single d 1))) := by
      unfold p1ncbC formDiscRep
      rw [ntDiscPt_inl i, ← ntCompCen_inl i]
    have e2 : formDiscRep (CA) n d k (ntCompForm T v ξ) p =
        discCut p * crd k (formAt (c.u v) (ntCompCen (Sum.inl i)) (ntCompForm T v ξ)
          (sphere3.discPt (ntCompCen (Sum.inl i)) (ntCompSc (Sum.inl i)) p)
          (EuclideanSpace.single d 1)) := by
      unfold formDiscRep
      rw [ntCompAtlas_center, ntCompAtlas_ε, ho]
    rw [e1, e2]
    exact ntForm_core c v ξ _ _ d k p
  · have e : fDiscBlock (A := CA) (ntQ₁B hA hs0 hcap v δ h0 hmono 0 w) n d k = 0 :=
      p1ncbPull_none (Neck.scCylOff 2 δ h0 hmono) (f := ntIxQ A v) (k := (n, d, k))
        (by simp [ntIxQ, ho]) 0 _
    rw [e]
    refine val_zero_ae.trans (EventuallyEq.of_eq (funext fun p => ?_))
    have e2 : formDiscRep (CA) n d k (ntCompForm T v ξ) p =
        discCut p * crd k (formAt (c.u v) (ntSignPt b.1) (ntCompForm T v ξ)
          (sphere3.discPt (ntSignPt b.1) 1 p) (EuclideanSpace.single d 1)) := by
      unfold formDiscRep
      rw [ntCompAtlas_center, ntCompAtlas_ε, ho]
      rfl
    rw [e2]
    by_cases hp : discCut p = 0
    · rw [hp, zero_mul]; rfl
    · rw [ntCompForm_formAt_of_chi c v ξ (ntSignPt b.1) (w := sphere3.discPt (ntSignPt b.1) 1 p)
        (ntCompChi_disc b.2 (discD_of_discCut_ne hp))]
      simp

/-- **`Q₁` maps the fibre of `A` into the fibre over `c.u v`.** -/
theorem ntQ₁B_mem {w : (fibreBlocks A δ h0 hmono) 0} (hw : w ∈ fibreSpace jStd A δ h0 hmono) :
    ntQ₁B hA hs0 hcap v δ h0 hmono 0 w ∈ fibreSpace jStd (CA) δ h0 hmono := by
  have hmap : MapsTo (ntQ₁B hA hs0 hcap v δ h0 hmono 0)
      (formsSub jStd A δ h0 hmono : Set ((fibreBlocks A δ h0 hmono) 0))
      (formsSub jStd (CA) δ h0 hmono : Set ((fibreBlocks (CA) δ h0 hmono) 0)) := by
    rintro y ⟨ξ, ha, hy⟩
    exact ⟨ntCompForm T v ξ, ntCompForm_anti c v ha, ntQ₁B_rep hA hs0 hcap v δ h0 hmono hy⟩
  have hw' : w ∈ closure (formsSub jStd A δ h0 hmono : Set ((fibreBlocks A δ h0 hmono) 0)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hw
  have := map_mem_closure (ntQ₁B hA hs0 hcap v δ h0 hmono 0).continuous hw' hmap
  rw [← Submodule.topologicalClosure_coe] at this
  exact this

/-- **`R_F`**: `(1 − Σ χ₄²) w` on the discs of `A` centred on `v`, `0` on the other discs and on
the necks, from the fibre blocks of the atlas of the component to those of `A`. -/
def ntRFB : ScOperator (fibreBlocks CA δ h0 hmono) (fibreBlocks A δ h0 hmono) :=
  (ntMFSq v δ h0 hmono).comp
    ((p1ncbPull (Neck.scCylOff 2 δ h0 hmono) (ntIxF A v)).prodMap (ScOperator.zero _ _))

/-- **`R_F` on the representatives**: a representative of a form `ζ` along `c.u v` goes to a
representative of `(1 − Σ χ₄²) ζ`, extended by `0`, along `c.fold`. -/
theorem ntRFB_rep {ζ : Form E2 sphere3} {w : (fibreBlocks CA δ h0 hmono) 0}
    (hr : IsFormRep (A := CA) (δ := δ) (h0 := h0) (hmono := hmono) ζ w) :
    IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (ntExtForm T v (ntCompMulSq T v) ζ)
      (ntRFB hA hs0 hcap v δ h0 hmono 0 w) := by
  set w' : (fibreBlocks A δ h0 hmono) 0 :=
    (p1ncbPull (Neck.scCylOff 2 δ h0 hmono) (ntIxF A v) 0 w.1, 0) with hw'
  have eR : ntRFB hA hs0 hcap v δ h0 hmono 0 w = ntMFSq v δ h0 hmono 0 w' := rfl
  rw [eR]
  refine ⟨fun i d k => ?_, fun j k => ?_⟩
  · by_cases hi : (NTSph.proj T.k (A.center i)).1 = v
    · set i' : {i : Fin A.nd // (NTSph.proj T.k (A.center i)).1 = v} := ⟨i, hi⟩
      have e : w'.1 (i, d, k) = fDiscBlock (A := CA) w (ntCompEquiv A v (Sum.inl i')) d k :=
        p1ncbPull_some _ (f := ntIxF A v) (k := (i, d, k))
          (i := (ntCompEquiv A v (Sum.inl i'), d, k)) (dif_pos hi) 0 w.1
      filter_upwards [coeFn_p1ncbMulF δ h0 hmono
        (fun i => contDiff_p1ncbC (A := A) T.chartsOnto (ntCompMulSq_smooth v) i)
        (fun i => tsupport_p1ncbC (A := A) _ i) w' i d k,
        hr.1 (ntCompEquiv A v (Sum.inl i')) d k] with p hp1 hp2
      refine hp1.trans ?_
      change p1ncbC A (ntCompMulSq T v) i'.1 p * H.val (w'.1 (i, d, k)) p =
        formDiscRep A i'.1 d k (ntExtForm T v (ntCompMulSq T v) ζ) p
      rw [e, hp2]
      have e1 : p1ncbC A (ntCompMulSq T v) i'.1 p = chiP p * ntCompMulSq T v (NTSph.comp T.k v
          (sphere3.discPt (ntCompCen (Sum.inl i')) (ntCompSc (Sum.inl i')) p)) := by
        unfold p1ncbC
        rw [ntDiscPt_inl i']
      have e2 : formDiscRep (CA) (ntCompEquiv A v (Sum.inl i')) d k ζ p =
          discCut p * crd k (formAt (c.u v) (ntCompCen (Sum.inl i')) ζ
            (sphere3.discPt (ntCompCen (Sum.inl i')) (ntCompSc (Sum.inl i')) p)
            (EuclideanSpace.single d 1)) := by
        have hz : (CA).center (ntCompEquiv A v (Sum.inl i')) = ntCompCen (Sum.inl i') :=
          congrArg ntCompCen (Equiv.symm_apply_apply _ _)
        have hε : (CA).ε (ntCompEquiv A v (Sum.inl i')) = ntCompSc (Sum.inl i') :=
          congrArg ntCompSc (Equiv.symm_apply_apply _ _)
        unfold formDiscRep
        rw [hz, hε]
      have e3 : formDiscRep A i'.1 d k (ntExtForm T v (ntCompMulSq T v) ζ) p =
          discCut p * crd k (formAt c.fold (NTSph.comp T.k v (ntCompCen (Sum.inl i')))
            (ntExtForm T v (ntCompMulSq T v) ζ) (NTSph.comp T.k v
              (sphere3.discPt (ntCompCen (Sum.inl i')) (ntCompSc (Sum.inl i')) p))
            (EuclideanSpace.single d 1)) := by
        unfold formDiscRep
        rw [ntDiscPt_inl i', ← ntCompCen_inl i']
      rw [e1, e2, e3]
      exact ntExt_core c v ζ _ _ d k p
    · have e : w'.1 (i, d, k) = 0 :=
        p1ncbPull_none _ (f := ntIxF A v) (k := (i, d, k)) (dif_neg hi) 0 w.1
      filter_upwards [coeFn_p1ncbMulF δ h0 hmono
        (fun i => contDiff_p1ncbC (A := A) T.chartsOnto (ntCompMulSq_smooth v) i)
        (fun i => tsupport_p1ncbC (A := A) _ i) w' i d k,
        val_zero_ae (k := 2) (hd := Neck.δ_nonneg δ h0 hmono 0)] with p hp1 hp2
      refine hp1.trans ?_
      rw [e]
      erw [hp2]
      rw [Pi.zero_apply, mul_zero]
      have h1 := ntDiscPt_comp T (NTSph.proj T.k (A.center i)).1 (NTSph.proj T.k (A.center i)).2
        (A.ε i) p
      rw [NTSph.comp_proj] at h1
      change (0 : ℝ) = discCut p * crd k (formAt c.fold (A.center i)
        (ntExtForm T v (ntCompMulSq T v) ζ) (T.X.discPt (A.center i) (A.ε i) p)
        (EuclideanSpace.single d 1))
      rw [h1, ntExtForm_formAt_ne c hi _ ζ (A.center i)
        (sphere3.discPt (NTSph.proj T.k (A.center i)).2 (A.ε i) p)]
      simp
  · have e : fNeckBlock (A := A) (ntMFSq v δ h0 hmono 0 w') j k = 0 :=
      congrFun (p1ncbMulF_snd δ h0 hmono _ _ w') (j, k)
    rw [e]
    have hz : formNeckRep A j k (ntExtForm T v (ntCompMulSq T v) ζ) = 0 := by
      obtain ⟨q, hq, hj⟩ := A.node_nodal j
      obtain ⟨vb, hvb⟩ := T.exists_endPt_of_nodal ⟨q, hq, hj⟩
      have hend : ntIsEnd T vb.1 vb.2 := ntIsEnd_iff.2 (hvb ▸ ⟨q, hq, hj⟩)
      funext p
      by_cases hp : 0 < p.1 - A.s0 j
      · obtain ⟨z, hz, hh⟩ := ntNeck_ht hA hs0 j hvb p (by linarith)
        have e : T.X.formInPolar c.fold (ntExtForm T v (ntCompMulSq T v) ζ) (A.hol j)
            (A.node j) p = 0 := by
          unfold NodalSurface.formInPolar
          rw [hz, ntExtForm_of_ht v ζ hend (le_trans (by norm_num) hh)]
          exact map_zero _
        change Real.smoothTransition (p.1 - A.s0 j) *
          crd k (T.X.formInPolar c.fold (ntExtForm T v (ntCompMulSq T v) ζ) (A.hol j)
            (A.node j) p) = 0
        rw [e, map_zero, mul_zero]
      · have h0' : Real.smoothTransition (p.1 - A.s0 j) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith)
        change Real.smoothTransition (p.1 - A.s0 j) * _ = 0
        rw [h0', zero_mul]
    rw [hz]
    exact val_zero_ae

variable (hD : DiscsInCharts A)

local notation "FS" => S2Q.qFibSc jStd (c.contMDiff_u v)
  (ntCompAtlas_discsInCharts hA hs0 hcap v hD) δ h0 hmono

/-- **`Q₁ : ξ ↦ (1 − Σ χ₄) ξ`** from the fibre of `A` to the fibre over `c.u v`, as an
sc-operator. -/
def ntQ₁ (hF : FormsDense jStd A δ h0 hmono) : ScOperator (fibreSc jStd A δ h0 hmono hF) FS :=
  (ntQ₁B hA hs0 hcap v δ h0 hmono).restrict hF
    (formsDense_of_discsInCharts rfl sphere3_chartsOnto (c.contMDiff_u v) jStd (CA)
      (ntCompAtlas_discsInCharts hA hs0 hcap v hD) δ h0 hmono)
    fun _ hw => ntQ₁B_mem hA hs0 hcap v δ h0 hmono hw

lemma ntQ₁_coe (hF : FormsDense jStd A δ h0 hmono) (m' : ℕ)
    (w : (fibreSc jStd A δ h0 hmono hF) m') :
    (ntQ₁ hA hs0 hcap v δ h0 hmono hD hF m' w).1 = ntQ₁B hA hs0 hcap v δ h0 hmono m' w.1 :=
  rfl

/-- **`R_F : ζ ↦ (1 − Σ χ₄²) ζ`** from the fibre over `c.u v` to the fibre blocks of `A`. -/
def ntRF : ScOperator FS (fibreBlocks A δ h0 hmono) :=
  (ntRFB hA hs0 hcap v δ h0 hmono).comp (p1ncbIncl _)

lemma ntRF_apply (y : FS 0) :
    ntRF hA hs0 hcap v δ h0 hmono hD 0 y = ntRFB hA hs0 hcap v δ h0 hmono 0 y.1 := rfl

end Form

end GWMemoir
