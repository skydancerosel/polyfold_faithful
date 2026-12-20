import GWMemoir.P1GlGl8
import GWMemoir.LocAddMobIso
import GWMemoir.S2DegLinSc
import GWMemoir.LocAddBlkMap

/-!
# The change of centre on the blocks: a composition operator between two smooth centres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.12 and
Theorem 5.7 (pp. 107, 164–169: the composition with smooth functions on `H^{3+m,δ_m}`), §3.1
(p. 66: the section spaces `H^{3,δ₀}(S², u*TS²)` at smooth maps `u`) and Lemmas 3.14–3.17
(pp. 72–75), for genus `0`, three marked points and `Q = S²` with the radial local addition
`ex(q, v) = (q + v)/‖q + v‖` (`ncM_localAddition`).

For two smooth maps `u, u' : S² → S²` the change of centre is the fibrewise map

  `η ↦ η'`,   `η'(y) = ex_{u'(y)}⁻¹(ex(u(y), η(y)))`,

defined where `ex(u(y), η(y))` lies in the open hemisphere of `u'(y)`.  In `ℝ³`, with
`W = u(y) + ι η(y)` (`ι` the inclusion `incD`), this is the projective map
`η'(y) = ⟪u'(y), W⟫⁻¹ W − u'(y)` (`ex` is `W/‖W‖`, and `ex_{u'}⁻¹` is homogeneous of degree `0`).

Here this map is read on the blocks of an atlas `A` of `u` whose discs lie in the charts for
both `u` and `u'` (`exists_atlas_two`), the output in the same atlas read as an atlas of `u'`
(`reAtlasD`).  In the disc `i` with centre `c`, at the point `y = z(p)`:

* the input is the coordinate `c̃ = Γ_{u(y) → u(c)} η(y)` of the chart of `S²` at `u(c)`, and
  `ι η(y) = D(ψ_{u(c)}⁻¹)(ψ_{u(c)}(u y)) c̃` (`p1g9_incD_eq`);
* the output is `Γ_{u'(y) → u'(c)} η'(y) = p1g6T (u' c) (ψ_{u'(c)}(u' y), W)` (`p1g6T_eq`, with
  `p1g6T_smul` for the homogeneity).

## The coefficients

`p1g9G u u' c ε m k`: a function of `(p, c̃) ∈ ℝ² × ℝ²` (`Fin 2 ⊕ Fin 2 → ℝ`),

  `χ(p) · σ_m(⟪u'(y), W⟫) · e_k*(p1g6T (u' c) (ψ_{u'(c)}(u' y), W))`,

with `χ = chiP` and `σ_m = 0` below `m/2`, `1` above `m` (`p1g9Sig`).

* **`contDiff_p1g9G`**: it is `C^∞` when the discs `r² ≤ 3/16` lie in the charts for `u` and `u'`
  and `m > 0`; `p1g9G_zero`: it vanishes at `0`;
* **`p1g9G_eq`**: at the data `(p, c̃(p))` of a section `η` with `p` in the closed disc and
  `⟪u'(y), u(y) + ι η(y)⟫ ≥ m`, it is `e_k*(Γ_{u'(y) → u'(c)} η'(y))`.

## The block map

* `P1g9Coef`, `p1g9Coef`: the coefficients of all discs;
* **`p1g9SB g n`**: on level `n`, the blocks `(i, k) ↦ β · g_{i,k}(χ p, rec_i v)` (the composition
  operator `NcAny.compHVP` with the reconstruction `recOp` of `GWMemoir.S2SecRec`); `C^∞`
  (`contDiff_p1g9SB`), compatible with the inclusions of the levels (`toBase_p1g9SB`);
* **`p1g9SB_isRep`**: if `v` represents a continuous section `η` along `u` with
  `⟪u'(y), u(y) + ι η(y)⟫ ≥ m` for all `y`, then `p1g9SB 0 v` represents `η'` in the atlas
  `reAtlasD u' A`.

## Witness

`p1g9_margin_self`: at `u' = u` and `η = 0` the margin condition holds with `m = 1`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Pointwise identities -/

section Pt

/-- **The change of centre, pointwise**: `ex_{u'}⁻¹(ex(u, v))`. -/
def p1g9Chg (q q' : S2) (v : E2) : E2 := ncM_exInv q' (ncM_localAddition.ex ⟨q, v⟩)

/-- **`p1g6T` is homogeneous of degree `0` in `W`.** -/
lemma p1g6T_smul (z : S2) (x : E2) (W : E3) {t : ℝ} (ht : t ≠ 0) :
    p1g6T z (x, t • W) = p1g6T z (x, W) := by
  by_cases hW : inner ℝ (s2Inc z x) W = 0
  · simp only [p1g6T, inner_smul_right, hW, mul_zero, inv_zero, zero_smul]
  · simp only [p1g6T, inner_smul_right, mul_inv, smul_smul]
    congr 2
    rw [mul_comm t⁻¹ (inner ℝ (s2Inc z x) W)⁻¹, mul_assoc, inv_mul_cancel₀ ht, mul_one]

/-- `ι ex(q, v) = ‖q + ι v‖⁻¹ (q + ι v)`. -/
lemma p1g9_ex_coe (q : S2) (v : E2) :
    ((ncM_localAddition.ex ⟨q, v⟩ : S2) : E3) = ‖(q : E3) + incD q v‖⁻¹ • ((q : E3) + incD q v) :=
  ncM_ex_coe q v

/-- **`ι η(q)` from the chart coordinate at `z`**: `ι_q v = D(ψ_z⁻¹)(ψ_z q) (Γ_{q → z} v)`. -/
lemma p1g9_incD_eq {z q : S2} (hq : q ∈ (extChartAt 𝓘(ℝ, E2) z).source) (v : E2) :
    incD q v = fderiv ℝ (s2Inc z) (extChartAt 𝓘(ℝ, E2) z q)
      (tangentCoordChange 𝓘(ℝ, E2) q z q v) := by
  rw [fderiv_s2Inc, ContinuousLinearMap.comp_apply, p1g6_symm_chart hq]
  rw [tangentCoordChange_comp (I := 𝓘(ℝ, E2)) (w := q) (x := z) (y := q) (z := q)
    ⟨⟨mem_extChartAt_source q, hq⟩, mem_extChartAt_source q⟩,
    tangentCoordChange_self (mem_extChartAt_source q)]

/-- **The change of centre read in the chart at `z'`**: if `ex(q, v)` lies in the hemisphere of
`q'` and `q'` in the chart at `z'`, then
`Γ_{q' → z'} ex_{q'}⁻¹(ex(q, v)) = p1g6T z' (ψ_{z'}(q'), q + ι v)`. -/
lemma p1g9_chg_tcc {z' q q' : S2} (hq' : q' ∈ (extChartAt 𝓘(ℝ, E2) z').source) (v : E2)
    (hh : ncM_localAddition.ex ⟨q, v⟩ ∈ ncM_hemi q') :
    tangentCoordChange 𝓘(ℝ, E2) q' z' q' (p1g9Chg q q' v) =
      p1g6T z' (extChartAt 𝓘(ℝ, E2) z' q', (q : E3) + incD q v) := by
  rw [p1g9Chg, p1g6T_eq hq' hh, p1g9_ex_coe]
  exact p1g6T_smul z' _ _ (inv_ne_zero (norm_ne_zero_iff.2 (ncM_lift_ne_zero q v)))

/-- **The hemisphere condition from the margin**: `⟪q', q + ι v⟫ > 0` iff `ex(q, v)` lies in the
hemisphere of `q'`. -/
lemma p1g9_hemi_of_inner {q q' : S2} {v : E2} (h : 0 < inner ℝ (q' : E3) ((q : E3) + incD q v)) :
    ncM_localAddition.ex ⟨q, v⟩ ∈ ncM_hemi q' := by
  change 0 < inner ℝ (q' : E3) ((ncM_localAddition.ex ⟨q, v⟩ : S2) : E3)
  rw [p1g9_ex_coe, inner_smul_right]
  exact mul_pos (inv_pos.2 (norm_pos_iff.2 (ncM_lift_ne_zero q v))) h

/-- `ex(q', ex_{q'}⁻¹(ex(q, v))) = ex(q, v)` in the hemisphere. -/
lemma p1g9_ex_chg {q q' : S2} {v : E2} (hh : ncM_localAddition.ex ⟨q, v⟩ ∈ ncM_hemi q') :
    ncM_localAddition.ex ⟨q', p1g9Chg q q' v⟩ = ncM_localAddition.ex ⟨q, v⟩ :=
  ncM_ex_exInv hh

/-- **The change of centre back and forth is the identity** in the hemisphere. -/
lemma p1g9_chg_chg {q q' : S2} {v : E2} (hh : ncM_localAddition.ex ⟨q, v⟩ ∈ ncM_hemi q') :
    p1g9Chg q' q (p1g9Chg q q' v) = v := by
  rw [p1g9Chg, p1g9_ex_chg hh]
  exact ncM_exInv_ex q v

end Pt

/-! ## 2. The coefficients -/

section Coef

variable (u u' : sphere3.S → S2) (c : sphere3.S) (ε m : ℝ)

/-- The point `y = z(p)` of the disc at the strip coordinate of a tuple `(p, c̃)`. -/
abbrev p1g9Y (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : S2 := sphere3.discPt c ε (s2pt y)

/-- `ψ_{u(c)}(u(y))`. -/
def p1g9Xu (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : E2 :=
  extChartAt 𝓘(ℝ, E2) (u c) (u (p1g9Y c ε y))

/-- `W = u(y) + ι η(y)`, read from the chart coordinate `c̃` at `u(c)`. -/
def p1g9W (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : E3 :=
  s2Inc (u c) (p1g9Xu u c ε y) + fderiv ℝ (s2Inc (u c)) (p1g9Xu u c ε y) (s2cv y)

/-- The inner product `⟪u'(y), W⟫`. -/
def p1g9In (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  inner ℝ (s2Inc (u' c) (p1g9Xu u' c ε y)) (p1g9W u c ε y)

/-- The cut-off `σ_m`: `0` below `m/2`, `1` above `m`. -/
def p1g9Sig (t : ℝ) : ℝ := Real.smoothTransition (2 * t / m - 1)

/-- **The coefficient of the block `(i, k)`**. -/
def p1g9G (k : Fin (Module.finrank ℝ E2)) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  chiP (s2pt y) * (p1g9Sig m (p1g9In u u' c ε y) *
    crd k (p1g6T (u' c) (p1g9Xu u' c ε y, p1g9W u c ε y)))

lemma p1g9G_zero (k : Fin (Module.finrank ℝ E2)) : p1g9G u u' c ε m k 0 = 0 := by
  simp only [p1g9G, s2pt_zero, chiP_zero, zero_mul]

lemma contDiff_p1g9Sig : ContDiff ℝ ∞ (p1g9Sig m) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).div_const _ |>.sub
    contDiff_const)

lemma p1g9Sig_eq_zero {t : ℝ} (hm : 0 < m) (ht : t ≤ m / 2) : p1g9Sig m t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [sub_nonpos, div_le_one hm]
  linarith

lemma p1g9Sig_eq_one {t : ℝ} (hm : 0 < m) (ht : m ≤ t) : p1g9Sig m t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_sub_iff_add_le, le_div_iff₀ hm]
  linarith

variable {u u' c ε}

/-- The open set where the chart readings are defined. -/
def p1g9O (u u' : sphere3.S → S2) (c : sphere3.S) (ε : ℝ) :
    Set (Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) :=
  {y | u (p1g9Y c ε y) ∈ (extChartAt 𝓘(ℝ, E2) (u c)).source ∧
    u' (p1g9Y c ε y) ∈ (extChartAt 𝓘(ℝ, E2) (u' c)).source}

lemma continuous_p1g9Y : Continuous (p1g9Y c ε) :=
  (continuous_discPt sphere3_chartsOnto c ε).comp contDiff_s2pt.continuous

lemma isOpen_p1g9O (hu : Continuous u) (hu' : Continuous u') : IsOpen (p1g9O u u' c ε) :=
  ((isOpen_extChartAt_source (u c)).preimage (hu.comp continuous_p1g9Y)).inter
    ((isOpen_extChartAt_source (u' c)).preimage (hu'.comp continuous_p1g9Y))

lemma contDiffAt_p1g9Xu (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    {y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ}
    (hy : u (p1g9Y c ε y) ∈ (extChartAt 𝓘(ℝ, E2) (u c)).source) :
    ContDiffAt ℝ ∞ (p1g9Xu u c ε) y := by
  have h1 : ContMDiffAt 𝓘(ℝ, Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) 𝓘(ℝ, E2) ∞
      (p1g9Y c ε) y :=
    ((contMDiff_discPt sphere3_chartsOnto c ε).comp
      (contMDiff_iff_contDiff.2 contDiff_s2pt)) y
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) (u c)) (u (p1g9Y c ε y)) :=
    contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hy)
  have h3 := h2.comp _ (hu (p1g9Y c ε y))
  have h4 := h3.comp y h1
  exact h4.contDiffAt

lemma contDiffOn_p1g9W (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (_hu' : Continuous u') :
    ContDiffOn ℝ ∞ (p1g9W u c ε) (p1g9O u u' c ε) := fun y hy => by
  have hX := contDiffAt_p1g9Xu hu hy.1
  have hD : ContDiff ℝ ∞ (fderiv ℝ (s2Inc (u c))) :=
    (contDiff_s2Inc (u c)).fderiv_right (m := ∞) (by simp)
  exact (((contDiff_s2Inc (u c)).contDiffAt.comp y hX).add
    ((hD.contDiffAt.comp y hX).clm_apply contDiff_s2cv.contDiffAt)).contDiffWithinAt

lemma contDiffOn_p1g9In (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u') :
    ContDiffOn ℝ ∞ (p1g9In u u' c ε) (p1g9O u u' c ε) := fun y hy => by
  have hX := contDiffAt_p1g9Xu hu' hy.2
  have hW := (contDiffOn_p1g9W hu hu'.continuous).contDiffAt
    ((isOpen_p1g9O hu.continuous hu'.continuous).mem_nhds hy)
  exact (((contDiff_s2Inc (u' c)).contDiffAt.comp y hX).inner ℝ hW).contDiffWithinAt

/-- The function multiplied by `χ(p)`. -/
lemma contDiffOn_p1g9F (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u') (hm : 0 < m) (k : Fin (Module.finrank ℝ E2)) :
    ContDiffOn ℝ ∞ (fun y => p1g9Sig m (p1g9In u u' c ε y) *
      crd k (p1g6T (u' c) (p1g9Xu u' c ε y, p1g9W u c ε y))) (p1g9O u u' c ε) := by
  have hO := isOpen_p1g9O (c := c) (ε := ε) hu.continuous hu'.continuous
  refine fun y hy => ContDiffAt.contDiffWithinAt ?_
  have hIn := (contDiffOn_p1g9In hu hu').contDiffAt (hO.mem_nhds hy)
  rcases lt_or_ge (m / 4) (p1g9In u u' c ε y) with h | h
  · have hX := contDiffAt_p1g9Xu hu' hy.2
    have hW := (contDiffOn_p1g9W hu hu'.continuous).contDiffAt (hO.mem_nhds hy)
    have hT : ContDiffAt ℝ ∞ (p1g6T (u' c)) (p1g9Xu u' c ε y, p1g9W u c ε y) :=
      contDiffAt_p1g6T (u' c) (by
        change p1g9In u u' c ε y ≠ 0
        linarith)
    have hT' : ContDiffAt ℝ ∞
        (fun y => p1g6T (u' c) (p1g9Xu u' c ε y, p1g9W u c ε y)) y :=
      hT.comp (f := fun y => (p1g9Xu u' c ε y, p1g9W u c ε y)) y (hX.prodMk hW)
    exact ((contDiff_p1g9Sig m).contDiffAt.comp y hIn).mul
      ((crdL k).contDiff.contDiffAt.comp y hT')
  · have hev : (fun _ => (0 : ℝ)) =ᶠ[𝓝 y] fun y => p1g9Sig m (p1g9In u u' c ε y) *
        crd k (p1g6T (u' c) (p1g9Xu u' c ε y, p1g9W u c ε y)) := by
      have hlt : p1g9In u u' c ε y < m / 2 := by linarith
      filter_upwards [hO.mem_nhds hy, hIn.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds hlt)] with y' _ hy'
      rw [p1g9Sig_eq_zero m hm (le_of_lt hy'), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev.symm

/-- **The coefficient is `C^∞`** when the discs of `c` lie in the charts for `u` and `u'`. -/
theorem contDiff_p1g9G (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u') (hm : 0 < m)
    (hD : ∀ p ∈ KP, u (sphere3.discPt c ε p) ∈ (extChartAt 𝓘(ℝ, E2) (u c)).source)
    (hD' : ∀ p ∈ KP, u' (sphere3.discPt c ε p) ∈ (extChartAt 𝓘(ℝ, E2) (u' c)).source)
    (k : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1g9G u u' c ε m k) := by
  refine s2_contDiff_mul_of_closed (K := s2pt ⁻¹' KP) (contDiff_chiP.comp contDiff_s2pt)
    (fun y hy => chiP_eq_zero hy) (isClosed_KP.preimage contDiff_s2pt.continuous)
    (isOpen_p1g9O hu.continuous hu'.continuous) (fun y hy => ⟨hD _ hy, hD' _ hy⟩)
    (contDiffOn_p1g9F m hu hu' hm k)

end Coef

/-! ## 3. The coefficient at the data of a section -/

section Data

variable {u u' : sphere3.S → S2} {c : sphere3.S} {ε m : ℝ}

/-- **The coefficient at the data of a section**: at `(p, c̃)` with `p` in the closed disc,
`c̃ = Γ_{u(y) → u(c)} v` for `y = z(p)` and `⟪u'(y), u(y) + ι v⟫ ≥ m`, the coefficient is
`e_k*(Γ_{u'(y) → u'(c)} ex_{u'(y)}⁻¹(ex(u(y), v)))`. -/
theorem p1g9G_eq (hm : 0 < m) {p : ℝ × ℝ} (hp : p ∈ closedDisc) (v : E2)
    (hD : u (sphere3.discPt c ε p) ∈ (extChartAt 𝓘(ℝ, E2) (u c)).source)
    (hD' : u' (sphere3.discPt c ε p) ∈ (extChartAt 𝓘(ℝ, E2) (u' c)).source)
    (hin : m ≤ inner ℝ ((u' (sphere3.discPt c ε p) : S2) : E3)
      (((u (sphere3.discPt c ε p) : S2) : E3) + incD (u (sphere3.discPt c ε p)) v))
    (k : Fin (Module.finrank ℝ E2)) :
    p1g9G u u' c ε m k (Sum.elim (fun j => s2aPt j p) fun l =>
        crd l (tangentCoordChange 𝓘(ℝ, E2) (u (sphere3.discPt c ε p)) (u c)
          (u (sphere3.discPt c ε p)) v)) =
      crd k (tangentCoordChange 𝓘(ℝ, E2) (u' (sphere3.discPt c ε p)) (u' c)
        (u' (sphere3.discPt c ε p))
        (p1g9Chg (u (sphere3.discPt c ε p)) (u' (sphere3.discPt c ε p)) v)) := by
  set y := sphere3.discPt c ε p
  set Y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ := Sum.elim (fun j => s2aPt j p) fun l =>
    crd l (tangentCoordChange 𝓘(ℝ, E2) (u y) (u c) (u y) v)
  have hpt : s2pt Y = p := s2pt_aPt hp _
  have hY : p1g9Y c ε Y = y := by rw [p1g9Y, hpt]
  have hcv : s2cv Y = tangentCoordChange 𝓘(ℝ, E2) (u y) (u c) (u y) v := by
    rw [s2cv_elim]; exact ncAny_vec_crd _
  have hW : p1g9W u c ε Y = (u y : E3) + incD (u y) v := by
    rw [p1g9W, p1g9Xu, hY, hcv, p1g6_s2Inc_chart hD, ← p1g9_incD_eq hD]
  have hIn : p1g9In u u' c ε Y = inner ℝ ((u' y : S2) : E3) ((u y : E3) + incD (u y) v) := by
    rw [p1g9In, hW, p1g9Xu, hY, p1g6_s2Inc_chart hD']
  have hh : ncM_localAddition.ex ⟨u y, v⟩ ∈ ncM_hemi (u' y) :=
    p1g9_hemi_of_inner (lt_of_lt_of_le hm hin)
  rw [p1g9G, hpt, chiP_eq_one hp, one_mul, hIn, p1g9Sig_eq_one m hm hin, one_mul,
    p1g9_chg_tcc hD' v hh, hW, p1g9Xu, hY]

end Data

/-! ## 4. The block map -/

section Blk

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Coefficient families** for the discs of an atlas: smooth and vanishing at `0`. -/
structure P1g9Coef (nd : ℕ) where
  g : Fin nd → Fin (Module.finrank ℝ E2) → (Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) → ℝ
  cd : ∀ i k, ContDiff ℝ ∞ (g i k)
  g0 : ∀ i k, g i k 0 = 0

/-- The composition `g_{i,k}(χ p, rec_i v)` on level `n`. -/
def p1g9Comp (g : P1g9Coef A.nd) (n : ℕ) (v : (blocks A δ h0 hmono) n) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  NcAny.compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n) (g.cd i k) (g.g0 i k)
    (S2DegLin.s2aT δ h0 hmono n) (S2DegLin.s2recT hu hA G δ h0 hmono n v i)

lemma contDiff_p1g9Comp (g : P1g9Coef A.nd) (n : ℕ) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n => p1g9Comp hu hA G δ h0 hmono g n v i k :=
  (NcAny.contDiff_compHVP _ _ _ _ _).comp (S2DegLin.contDiff_s2recT hu hA G δ h0 hmono n i)

lemma coeFn_p1g9Comp (g : P1g9Coef A.nd) (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) :
    (H.val (p1g9Comp hu hA G δ h0 hmono g n v i k) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      g.g i k (S2DegLin.s2yPt hu hA G δ h0 hmono n v i x) := by
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (g.cd i k) (g.g0 i k) (S2DegLin.s2aT δ h0 hmono n) (S2DegLin.s2recT hu hA G δ h0 hmono n v i),
    S2DegLin.coeFn_s2aT δ h0 hmono n] with x h1 h2
  rw [p1g9Comp, h1]
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

/-- **The output blocks of `g`** on level `n`. -/
def p1g9SB (g : P1g9Coef A.nd) (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono) n :=
  ((fun ik : SIx A => lbBeta δ h0 hmono n (p1g9Comp hu hA G δ h0 hmono g n v ik.1 ik.2)), 0)

lemma contDiff_p1g9SBk (g : P1g9Coef A.nd) (n : ℕ) (ik : SIx A) :
    ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n =>
      lbBeta δ h0 hmono n (p1g9Comp hu hA G δ h0 hmono g n v ik.1 ik.2) :=
  (lbBeta δ h0 hmono n).contDiff.comp (contDiff_p1g9Comp hu hA G δ h0 hmono g n ik.1 ik.2)

lemma contDiff_p1g9SB (g : P1g9Coef A.nd) (n : ℕ) :
    ContDiff ℝ ∞ (p1g9SB hu hA G δ h0 hmono g n) :=
  (contDiff_pi.2 fun ik => contDiff_p1g9SBk hu hA G δ h0 hmono g n ik).prodMk contDiff_const

lemma coeFn_p1g9SB (g : P1g9Coef A.nd) (n : ℕ) (v : (blocks A δ h0 hmono) n) (ik : SIx A) :
    (H.val ((p1g9SB hu hA G δ h0 hmono g n v).1 ik) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      discCut x * g.g ik.1 ik.2 (S2DegLin.s2yPt hu hA G δ h0 hmono n v ik.1 x) := by
  filter_upwards [coeFn_lbBeta δ h0 hmono n (p1g9Comp hu hA G δ h0 hmono g n v ik.1 ik.2),
    coeFn_p1g9Comp hu hA G δ h0 hmono g n v ik.1 ik.2] with x h1 h2
  change (H.val (lbBeta δ h0 hmono n (p1g9Comp hu hA G δ h0 hmono g n v ik.1 ik.2)) :
    ℝ × ℝ → ℝ) x = _
  rw [h1, h2]

/-- **The levels of the output blocks agree along the inclusions.** -/
lemma toBase_p1g9SB (g : P1g9Coef A.nd) (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (p1g9SB hu hA G δ h0 hmono g n v) =
      p1g9SB hu hA G δ h0 hmono g 0 ((blocks A δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun ik => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine (val_blocks_toBase n _ ik).trans (Lp.ext ?_)
  filter_upwards [coeFn_p1g9SB hu hA G δ h0 hmono g n v ik,
    coeFn_p1g9SB hu hA G δ h0 hmono g 0 ((blocks A δ h0 hmono).toBase n v) ik] with x h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  simp only [S2DegLin.s2yPt, S2DegLin.val_recOp_toBase n v]

end Blk

/-! ## 5. The coefficients of the change of centre and the representation -/

section Rep

variable {u u' : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u')
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (hD : DiscsInChartsAt u' A)
  (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {m : ℝ} (hm : 0 < m)

/-- **The coefficients of the change of centre** from `u` to `u'` with margin `m`. -/
def p1g9Coef : P1g9Coef A.nd where
  g i k := p1g9G u u' (A.center i) (A.ε i) m k
  cd i k := contDiff_p1g9G m hu hu' hm (hA i) (hD i) k
  g0 i k := p1g9G_zero u u' (A.center i) (A.ε i) m k

/-- **The change of centre of a section**: `η'(y) = ex_{u'(y)}⁻¹(ex(u(y), η(y)))`. -/
def p1g9Sec (u u' : sphere3.S → S2) (η : Section E2 sphere3) : Section E2 sphere3 :=
  fun y => p1g9Chg (u y) (u' y) (η y)

/-- The blocks of the atlas `A` are the blocks of `A` read as an atlas of `u'`. -/
lemma p1g9_blocks_eq (n : ℕ) :
    (blocks A δ h0 hmono) n = (blocks (reAtlasD u' A hD) δ h0 hmono) n := rfl

/-- **The output blocks represent the change of centre**: if `v` represents a continuous section
`η` along `u` with `⟪u'(y), u(y) + ι η(y)⟫ ≥ m` for all `y`, then `p1g9SB 0 v` represents
`η' = ex_{u'}⁻¹ ∘ ex(u, η)` in the atlas `A` read as an atlas of `u'`. -/
theorem p1g9SB_isRep {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hin : ∀ y, m ≤ inner ℝ ((u' y : S2) : E3) (((u y : S2) : E3) + incD (u y) (η y))) :
    IsRep (A := reAtlasD u' A hD) (p1g9Sec u u' η)
      (p1g9SB hu hA G δ h0 hmono (p1g9Coef hu hu' hA hD hm) 0 v) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl A).elim j⟩
  filter_upwards [coeFn_p1g9SB hu hA G δ h0 hmono (p1g9Coef hu hu' hA hD hm) 0 v (i, k),
    ae_all_iff.2 fun l => recOp_rep sphere3_chartsOnto hu hA G δ h0 hmono hr i l,
    ae_disc_or_ext] with x h1 h2 h4
  change (H.val ((p1g9SB hu hA G δ h0 hmono (p1g9Coef hu hu' hA hD hm) 0 v).1 (i, k)) :
    ℝ × ℝ → ℝ) x = _
  rw [h1]
  rcases h4 with ⟨-, hxD | hxE⟩
  · have hxc : x ∈ closedDisc := discD_sub_closedDisc hxD
    have hy : S2DegLin.s2yPt hu hA G δ h0 hmono 0 v i x =
        Sum.elim (fun j => s2aPt j x) fun l =>
          crd l (tangentCoordChange 𝓘(ℝ, E2) (u (sphere3.discPt (A.center i) (A.ε i) x))
            (u (A.center i)) (u (sphere3.discPt (A.center i) (A.ε i) x))
            (η (sphere3.discPt (A.center i) (A.ε i) x))) := by
      simp only [S2DegLin.s2yPt, h2, chiP_eq_one hxc, one_mul]
    change discCut x * p1g9G u u' (A.center i) (A.ε i) m k _ = _
    rw [hy, p1g9G_eq hm hxc _ (hA i x (closedDisc_sub_KP hxc)) (hD i x (closedDisc_sub_KP hxc))
      (hin _) k]
    rfl
  · have hcl := not_mem_closedDisc_of_extD hxE
    change discCut x * _ = discCut x * _
    rw [discCut_eq_zero hcl, zero_mul, zero_mul]

end Rep

/-! ## Witness -/

/-- **Witness for the margin condition**: at `u' = u`, `η = 0` it holds with `m = 1`. -/
lemma p1g9_margin_self (u : sphere3.S → S2) (y : sphere3.S) :
    (1 : ℝ) ≤ inner ℝ ((u y : S2) : E3)
      (((u y : S2) : E3) + incD (u y) ((0 : Section E2 sphere3) y)) := by
  rw [ncM_inner_lift]

end GWMemoir
