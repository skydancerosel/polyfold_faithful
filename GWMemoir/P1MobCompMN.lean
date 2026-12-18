import GWMemoir.P1MobCompN
import GWMemoir.P1MobCompMRd
import GWMemoir.P1NCSPt
import GWMemoir.GwIsoScChart

/-!
# The readings of a family of maps of `S²` in a tree chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between nodal charts act on the sections by target composition with
`g = M_{c'}⁻¹ M_c`), for a chart `C : NTChart T c` on a tree of spheres and a smooth family `g_w`
of maps of `S²` with `g_0 = id` (`P1McFam`, e.g. the Möbius family `p1mcMob`).

The fibre map is `Θ_w(y, v) = ex_{c(y)}⁻¹(g_w(ex_{c(y)} v))` with `ex = p1NLoc` (`mmTh`,
`GWMemoir.P1MobCompMRd`).  Its readings, in the sense of `MobN`, are:

* on the disc `i` (`mmFD`): the reading `mmR` of `GWMemoir.P1MobCompMRd` in the chart of `S²` at
  `c(zᵢ)`, at the point `ψ(c(discPt q))`, cut off by a bump in `(w, V)` and a radial cut-off in
  `q`; the bump radius comes from a tube around `{0} × ψ(c(discPt KP)) × {0}` in the open set
  where `mmR` is smooth (`mm_exists_epsD`);
* on the caps (`mmG`): the chart reading `φ(g_w(φ⁻¹ X))` at `e₂`, cut off by bumps in `w` and in
  `X` (`‖X‖ ≤ 2`), with a tube around `{0} × closedBall 0 3` (`mm_exists_epsG`);
* the background `U = κ · φ ∘ c` (`mmU`), `κ = 1` where `⟪c, e₂⟫ ≥ 3/5`.

**`mcMobN C F`** is the resulting `MobN C d`.  For charts whose necks are mapped into the disc
`|φ| < 1` of the chart at `e₂` (`MobNeckIn C`), **`mcMobN_reads`**: its readings are those of the
family `Θ_w` for `‖w‖` and the coordinates `< mmRad C F`; **`mcMob_target`**: for such `w` and `η`
with `MobSmall C (mmRad C F) η`, `mcPhi (mcMobN C F) (w, v)` holds the blocks of
`y ↦ Θ_w(y, η(y))`.  `mobNeckIn_std`: the charts at the centres `NTCentre.std` (in particular
`ntCentre2` on `sphTree2` and `ntCentre3` on `chain3`) satisfy `MobNeckIn`.

Along the way (`mm_disc_img`, `mm_neck`): where these readings apply, `g_w(ex_{c(y)} v)` lies in
the image `S² ∖ {-c(c(y))}` of `ex_{c(y)}`, so that `ex_{c(y)}(Θ_w(y, v)) = g_w(ex_{c(y)} v)`
(`mmTh_ex`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Tubes -/

section Tube

/-- **A tube around a compact set** in an open subset of a product. -/
lemma mm_tube {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {U : Set (X × Y)}
    (hU : IsOpen U) {K : Set X} (hK : IsCompact K) {y₀ : Y} (h : ∀ x ∈ K, (x, y₀) ∈ U) :
    ∃ ε > 0, ∀ x ∈ K, ∀ y, dist y y₀ ≤ ε → (x, y) ∈ U := by
  have hKW : K ×ˢ ({y₀} : Set Y) ⊆ U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [mem_singleton_iff] at hy
    subst hy
    exact h x hx
  obtain ⟨δ, hδ, hsub⟩ := (hK.prod isCompact_singleton).exists_cthickening_subset_open hU hKW
  refine ⟨δ, hδ, fun x hx y hy => hsub ?_⟩
  refine mem_cthickening_of_dist_le (x, y) (x, y₀) δ _ ⟨hx, rfl⟩ ?_
  rw [Prod.dist_eq, dist_self]
  exact max_le hδ.le hy

/-- `1/(1 + S) ≤ a` for `0 < 1/a ≤ S`. -/
lemma mm_inv_le {a S : ℝ} (ha : 0 < a) (hS : 1 / a ≤ S) : 1 / (1 + S) ≤ a := by
  have h1 : 0 < 1 / a := by positivity
  rw [div_le_iff₀ (by linarith)]
  have : 1 = a * (1 / a) := by field_simp
  nlinarith

/-- The constant `1 + Σ ‖bₗ‖` of the basis of `ℝ²`. -/
def mmKb : ℝ := 1 + ∑ l, ‖Module.finBasis ℝ E2 l‖

lemma one_le_mmKb : 1 ≤ mmKb := by
  unfold mmKb
  linarith [Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => norm_nonneg (Module.finBasis ℝ E2 l)]

lemma mmKb_pos : 0 < mmKb := lt_of_lt_of_le one_pos one_le_mmKb

/-- **A vector with coordinates `< r` has norm `≤ mmKb · r`.** -/
lemma norm_le_of_crd {V : E2} {r : ℝ} (hr : 0 ≤ r) (h : ∀ l, |crd l V| < r) :
    ‖V‖ ≤ mmKb * r := by
  have e := crd_basis_sum V
  calc ‖V‖ = ‖∑ l, crd l V • Module.finBasis ℝ E2 l‖ := by rw [e]
    _ ≤ ∑ l, ‖crd l V • Module.finBasis ℝ E2 l‖ := norm_sum_le _ _
    _ ≤ ∑ l, r * ‖Module.finBasis ℝ E2 l‖ := Finset.sum_le_sum fun l _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (h l).le (norm_nonneg _)
    _ = r * ∑ l, ‖Module.finBasis ℝ E2 l‖ := by rw [Finset.mul_sum]
    _ ≤ r * mmKb := mul_le_mul_of_nonneg_left (by unfold mmKb; linarith) hr
    _ = mmKb * r := mul_comm _ _

end Tube

/-! ## 2. The chart at `e₂` -/

section Pt2

lemma mm_source_pt2 : (φp).source = {-(pt 2 : S2)}ᶜ := by
  rw [extChartAt_source]
  change (stereographic' 2 (-(pt 2 : S2))).source = _
  rw [stereographic'_source]

lemma mm_inner_neg_pt2 : inner ℝ (((-(pt 2 : S2) : S2)) : E3) ((pt 2 : S2) : E3) = -1 := by
  rw [coe_neg_sphere, inner_neg_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
  norm_num

/-- Points of the chart at `e₂` are not `-e₂`: `1 + ⟪e₂, Y⟫ ≠ 0`. -/
lemma mm_img_of_source {Y : S2} (h : Y ∈ (φp).source) :
    1 + inner ℝ ((pt 2 : S2) : E3) (Y : E3) ≠ 0 := by
  rw [mm_source_pt2] at h
  intro h0
  apply h
  rw [mem_singleton_iff]
  apply Subtype.ext
  have hn : ‖(Y : E3) + ((pt 2 : S2) : E3)‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, norm_eq_of_mem_sphere Y, norm_eq_of_mem_sphere (pt 2 : S2),
      real_inner_comm]
    linarith
  have h1 : (Y : E3) + ((pt 2 : S2) : E3) = 0 := by
    rwa [sq_eq_zero_iff, norm_eq_zero] at hn
  rw [coe_neg_sphere]
  exact eq_neg_of_add_eq_zero_left h1

/-- **`⟪x, e₂⟫ ≥ 3/5` on the disc `|φ| < 1`.** -/
lemma mm_inner_ge {x : S2} (hx : x ∈ (φp).source) (h : ‖φp x‖ < 1) :
    3 / 5 ≤ inner ℝ (x : E3) ((pt 2 : S2) : E3) := by
  have h1 := p1lSinv_chartV (pt 2 : S2) (φp x)
  rw [(φp).left_inv hx] at h1
  set w := chartV (pt 2 : S2) (φp x) with hw
  have hn : ‖w‖ ^ 2 = ‖φp x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hw, inner_chartV]
  have h2 : inner ℝ (x : E3) ((pt 2 : S2) : E3) = (4 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 4) := by
    rw [real_inner_comm, h1]
    exact inner_p1lSinv (norm_eq_of_mem_sphere _) (inner_chartV_centre _ _)
  rw [h2, hn, le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg (φp x)]

/-- The cut-off `κ`: `0` for `⟪x, e₂⟫ ≤ 1/5`, `1` for `⟪x, e₂⟫ ≥ 3/5`. -/
def mmKap (x : S2) : ℝ :=
  Real.smoothTransition (5 / 2 * inner ℝ (x : E3) ((pt 2 : S2) : E3) - 1 / 2)

lemma contMDiff_mmKap : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ mmKap := by
  have h : ContDiff ℝ ∞ fun y : E3 =>
      Real.smoothTransition (5 / 2 * inner ℝ y ((pt 2 : S2) : E3) - 1 / 2) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)).sub contDiff_const)
  exact h.contMDiff.comp (contMDiff_coe_sphere (n := 2))

/-- **The centre in the chart at `e₂`**, cut off: `κ · φ`. -/
def mmUS (x : S2) : E2 := mmKap x • φp x

lemma contMDiff_mmUS : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ mmUS := by
  intro x
  by_cases hx : inner ℝ (x : E3) ((pt 2 : S2) : E3) < 1 / 5
  · have hopen : IsOpen {y : S2 | inner ℝ (y : E3) ((pt 2 : S2) : E3) < 1 / 5} :=
      isOpen_lt (continuous_subtype_val.inner continuous_const) continuous_const
    refine (contMDiffAt_const (c := (0 : E2))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hx] with y hy
    have hy' : mmKap y = 0 := Real.smoothTransition.zero_of_nonpos (by
      have : inner ℝ (y : E3) ((pt 2 : S2) : E3) < 1 / 5 := hy
      linarith)
    simp [mmUS, hy']
  · have hs : x ∈ (φp).source := by
      rw [mm_source_pt2]
      intro h
      rw [mem_singleton_iff] at h
      apply hx
      rw [h, mm_inner_neg_pt2]
      norm_num
    exact (contMDiff_mmKap x).smul (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hs))

lemma mmUS_pt2 : mmUS (pt 2) = 0 := by
  rw [mmUS, gwIso_extChartAt_self, smul_zero]

lemma mmUS_eq {x : S2} (hx : x ∈ (φp).source) (h : ‖φp x‖ < 1) : mmUS x = φp x := by
  have hk : mmKap x = 1 := Real.smoothTransition.one_of_one_le (by
    have := mm_inner_ge hx h
    linarith)
  rw [mmUS, hk, one_smul]

end Pt2

/-! ## 3. The reading on the caps -/

section Cap

variable {d : ℕ} (F : P1McFam d)

lemma mm_exists_epsG : ∃ ε > 0, ∀ (w : Fin d → ℝ) (X : E2), ‖w‖ ≤ ε → ‖X‖ ≤ 3 →
    (w, X) ∈ p1mcO F := by
  have hU : IsOpen {p : E2 × (Fin d → ℝ) | (p.2, p.1) ∈ p1mcO F} :=
    (isOpen_p1mcO F).preimage continuous_swap
  obtain ⟨ε, hε, h⟩ := mm_tube hU (isCompact_closedBall (0 : E2) 3) (y₀ := (0 : Fin d → ℝ))
    fun X _ => zero_mem_p1mcO F X
  refine ⟨ε, hε, fun w X hw hX => h X ?_ w ?_⟩
  · rwa [mem_closedBall, dist_zero_right]
  · rwa [dist_zero_right]

/-- The radius of the tube on the caps. -/
def mmEpsG : ℝ := (mm_exists_epsG F).choose

lemma mmEpsG_pos : 0 < mmEpsG F := (mm_exists_epsG F).choose_spec.1

lemma mmEpsG_spec {w : Fin d → ℝ} {X : E2} (hw : ‖w‖ ≤ mmEpsG F) (hX : ‖X‖ ≤ 3) :
    (w, X) ∈ p1mcO F :=
  (mm_exists_epsG F).choose_spec.2 w X hw hX

/-- The bump in `w`. -/
def mmBetaG : ContDiffBump (0 : Fin d → ℝ) :=
  ⟨mmEpsG F / 4, mmEpsG F / 2, by linarith [mmEpsG_pos F], by linarith [mmEpsG_pos F]⟩

/-- The bump in `X`: `1` for `‖X‖ ≤ 2`, `0` for `‖X‖ ≥ 3`. -/
def mmChiG : ContDiffBump (0 : E2) := ⟨2, 3, by norm_num, by norm_num⟩

/-- **The reading on the caps**: `G(w, X) = X + β(w) χ(X) (φ(g_w(φ⁻¹ X)) − X)`. -/
def mmG (q : (Fin d → ℝ) × E2) : E2 :=
  q.2 + (mmBetaG F q.1 * mmChiG q.2) • (p1mcRd F q - q.2)

theorem contDiff_mmG : ContDiff ℝ ∞ (mmG F) := by
  refine contDiff_snd.add ?_
  refine p1mc_contDiff_smul_of_closed
    (K := {q : (Fin d → ℝ) × E2 | ‖q.1‖ ≤ mmEpsG F / 2 ∧ ‖q.2‖ ≤ 3})
    (((mmBetaG F).contDiff.comp contDiff_fst).mul (mmChiG.contDiff.comp contDiff_snd))
    (fun q hq => ?_)
    ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      (isClosed_le (continuous_norm.comp continuous_snd) continuous_const))
    (isOpen_p1mcO F) (fun q hq => mmEpsG_spec F (by linarith [hq.1, mmEpsG_pos F]) hq.2)
    ((contDiffOn_p1mcRd F).sub contDiff_snd.contDiffOn)
  simp only [mem_ofPred_eq, not_and_or, not_le] at hq
  rcases hq with h | h
  · rw [(mmBetaG F).zero_of_le_dist (by rw [dist_zero_right]; exact h.le), zero_mul]
  · rw [mmChiG.zero_of_le_dist (by rw [dist_zero_right]; exact h.le), mul_zero]

theorem mmG_zero (X : E2) : mmG F (0, X) = X := by
  simp only [mmG, p1mcRd_zero, sub_self, smul_zero, add_zero]

/-- **The cap reading where `ex` is the addition of the chart at `e₂`**: for `x` in the disc
`|φ| < 1`, `‖w‖ ≤ ε/4` and `‖Γ_{x → e₂} v‖ ≤ 1`, `g_w(ex_x v)` lies in the image of `ex_x` and
`G(w, φ x + Γ v) − φ x = Γ Θ_w(x, v)`. -/
theorem mm_neck {x : S2} (hx : x ∈ (φp).source) (hφ : ‖φp x‖ < 1) {w : Fin d → ℝ}
    (hw : ‖w‖ ≤ mmEpsG F / 4) {v : E2}
    (hv : ‖tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x v‖ ≤ 1) :
    mmG F (w, φp x + tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x v) - φp x =
        tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x (mmTh F w x v) ∧
      F.g (w, p1NLoc.ex ⟨x, v⟩) ∈ p1NLocImg x := by
  set V := tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x v
  have hX : ‖φp x + V‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  have hβ : mmBetaG F w = 1 :=
    (mmBetaG F).one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hw)
  have hχ : mmChiG (φp x + V) = 1 :=
    mmChiG.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hX)
  have hG : mmG F (w, φp x + V) = p1mcRd F (w, φp x + V) := by
    simp only [mmG, hβ, hχ, mul_one, one_smul, add_sub_cancel]
  have hO : (w, φp x + V) ∈ p1mcO F :=
    mmEpsG_spec F (by linarith [mmEpsG_pos F]) (by linarith)
  have hc := p1lCen_of_chart_lt hx hφ
  have hex : p1NLoc.ex ⟨x, v⟩ = (φp).symm (φp x + V) := p1NLoc_chart hx hc v
  have hY : F.g (w, p1NLoc.ex ⟨x, v⟩) ∈ (φp).source := by
    rw [hex]; exact hO
  have himg : F.g (w, p1NLoc.ex ⟨x, v⟩) ∈ p1NLocImg x := by
    change 1 + inner ℝ (p1lCen (x : E3)) ((F.g (w, p1NLoc.ex ⟨x, v⟩) : S2) : E3) ≠ 0
    rw [hc]
    exact mm_img_of_source hY
  refine ⟨?_, himg⟩
  have h1 := mmTh_ex F himg
  rw [p1NLoc_chart hx hc] at h1
  have h2 : φp x + tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x (mmTh F w x v) =
      φp (F.g (w, p1NLoc.ex ⟨x, v⟩)) := by
    rw [← h1]
    exact ((φp).right_inv (s2_mem_target _ _)).symm
  rw [hG, p1mcRd, ← hex, ← h2, add_sub_cancel_left]

end Cap

/-! ## 4. The readings on the discs -/

section Disc

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) {d : ℕ} (F : P1McFam d)

/-- The image `c(zᵢ)` of the centre of the disc `i`. -/
def mmZ (i : Fin C.A.nd) : S2 := c.fold (C.A.center i)

/-- `c ∘ discPtᵢ`, read in the chart at `c(zᵢ)`. -/
def mmX (i : Fin C.A.nd) (q : ℝ × ℝ) : E2 :=
  extChartAt 𝓘(ℝ, E2) (mmZ C i) (c.fold (T.X.discPt (C.A.center i) (C.A.ε i) q))

/-- Where `c(discPtᵢ q)` lies in the chart at `c(zᵢ)`. -/
def mmP (i : Fin C.A.nd) : Set (ℝ × ℝ) :=
  (fun q => c.fold (T.X.discPt (C.A.center i) (C.A.ε i) q)) ⁻¹'
    (extChartAt 𝓘(ℝ, E2) (mmZ C i)).source

lemma contMDiff_fold_discPt (i : Fin C.A.nd) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ fun q => c.fold (T.X.discPt (C.A.center i) (C.A.ε i) q) :=
  c.contMDiff_fold.comp (contMDiff_discPt T.chartsOnto _ _)

lemma isOpen_mmP (i : Fin C.A.nd) : IsOpen (mmP C i) :=
  (contMDiff_fold_discPt C i).continuous.isOpen_preimage _ (isOpen_extChartAt_source _)

lemma KP_sub_mmP (i : Fin C.A.nd) : KP ⊆ mmP C i := fun q hq => C.hdisc i q hq

lemma contDiffOn_mmX (i : Fin C.A.nd) : ContDiffOn ℝ ∞ (mmX C i) (mmP C i) := by
  have h : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (mmX C i) (mmP C i) :=
    (contMDiffOn_extChartAt (I := 𝓘(ℝ, E2)) (x := mmZ C i)).comp
      (contMDiff_fold_discPt C i).contMDiffOn fun q hq => by
        rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hq
  exact contMDiffOn_iff_contDiffOn.1 h

lemma isCompact_mmK (i : Fin C.A.nd) : IsCompact (mmX C i '' KP) :=
  isCompact_KP.image_of_continuousOn ((contDiffOn_mmX C i).continuousOn.mono (KP_sub_mmP C i))

lemma mm_exists_epsD (i : Fin C.A.nd) : ∃ ε > 0, ∀ x ∈ mmX C i '' KP, ∀ (w : Fin d → ℝ) (V : E2),
    ‖w‖ ≤ ε → ‖V‖ ≤ ε → (w, x, V) ∈ mmO F (mmZ C i) := by
  have hU : IsOpen {p : E2 × ((Fin d → ℝ) × E2) | (p.2.1, p.1, p.2.2) ∈ mmO F (mmZ C i)} :=
    (isOpen_mmO F (mmZ C i)).preimage (by fun_prop)
  obtain ⟨ε, hε, h⟩ := mm_tube hU (isCompact_mmK C i) (y₀ := ((0 : Fin d → ℝ), (0 : E2)))
    fun x _ => zero_mem_mmO F (mmZ C i) x 0
  refine ⟨ε, hε, fun x hx w V hw hV => h x hx (w, V) ?_⟩
  change dist (w, V) (0 : (Fin d → ℝ) × E2) ≤ ε
  rw [dist_zero_right, Prod.norm_def]
  exact max_le hw hV

/-- The radius of the tube on the disc `i`. -/
def mmEpsD (i : Fin C.A.nd) : ℝ := (mm_exists_epsD C F i).choose

lemma mmEpsD_pos (i : Fin C.A.nd) : 0 < mmEpsD C F i := (mm_exists_epsD C F i).choose_spec.1

lemma mmEpsD_spec (i : Fin C.A.nd) {x : E2} (hx : x ∈ mmX C i '' KP) {w : Fin d → ℝ} {V : E2}
    (hw : ‖w‖ ≤ mmEpsD C F i) (hV : ‖V‖ ≤ mmEpsD C F i) : (w, x, V) ∈ mmO F (mmZ C i) :=
  (mm_exists_epsD C F i).choose_spec.2 x hx w V hw hV

/-- The bump in `(w, V)` on the disc `i`. -/
def mmBetaD (i : Fin C.A.nd) : ContDiffBump (0 : (Fin d → ℝ) × E2) :=
  ⟨mmEpsD C F i / 4, mmEpsD C F i / 2, by linarith [mmEpsD_pos C F i],
    by linarith [mmEpsD_pos C F i]⟩

/-- **The reading on the disc `i`**:
`Fᵢ(w, q, V) = V + β(w, V) χ(q) (mmR(w, ψ(c(discPt q)), V) − V)`. -/
def mmFD (i : Fin C.A.nd) (z : (Fin d → ℝ) × (ℝ × ℝ) × E2) : E2 :=
  z.2.2 + (mmBetaD C F i (z.1, z.2.2) * mcRad (1 / 8) (3 / 16) z.2.1) •
    (mmR F (mmZ C i) (z.1, mmX C i z.2.1, z.2.2) - z.2.2)

theorem contDiff_mmFD (i : Fin C.A.nd) : ContDiff ℝ ∞ (mmFD C F i) := by
  set ε := mmEpsD C F i
  set U : Set ((Fin d → ℝ) × (ℝ × ℝ) × E2) :=
    {z | z.2.1 ∈ mmP C i} ∩ (fun z : (Fin d → ℝ) × (ℝ × ℝ) × E2 => (z.1, mmX C i z.2.1, z.2.2)) ⁻¹'
      mmO F (mmZ C i)
  have hin : ContDiffOn ℝ ∞ (fun z : (Fin d → ℝ) × (ℝ × ℝ) × E2 => (z.1, mmX C i z.2.1, z.2.2))
      {z | z.2.1 ∈ mmP C i} :=
    contDiff_fst.contDiffOn.prodMk
      (((contDiffOn_mmX C i).comp (contDiff_fst.comp contDiff_snd).contDiffOn
        fun z hz => hz).prodMk (contDiff_snd.comp contDiff_snd).contDiffOn)
  have hP : IsOpen {z : (Fin d → ℝ) × (ℝ × ℝ) × E2 | z.2.1 ∈ mmP C i} :=
    (isOpen_mmP C i).preimage (by fun_prop)
  have hU : IsOpen U := hin.continuousOn.isOpen_inter_preimage hP (isOpen_mmO F (mmZ C i))
  refine (contDiff_snd.comp contDiff_snd).add ?_
  refine p1mc_contDiff_smul_of_closed
    (K := {z : (Fin d → ℝ) × (ℝ × ℝ) × E2 | ‖(z.1, z.2.2)‖ ≤ ε / 2 ∧ mcR2 z.2.1 ≤ 3 / 16})
    (U := U)
    (((mmBetaD C F i).contDiff.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))).mul
      ((contDiff_mcRad _ _).comp (contDiff_fst.comp contDiff_snd)))
    (fun z hz => ?_)
    (show IsClosed {z : (Fin d → ℝ) × (ℝ × ℝ) × E2 | ‖(z.1, z.2.2)‖ ≤ ε / 2 ∧
        mcR2 z.2.1 ≤ 3 / 16} from
      (isClosed_le (continuous_norm.comp (continuous_fst.prodMk
        (continuous_snd.comp continuous_snd))) continuous_const).inter
      (isClosed_le (continuous_mcR2.comp (continuous_fst.comp continuous_snd)) continuous_const))
    hU (fun z hz => ?_) ?_
  · simp only [mem_ofPred_eq, not_and_or, not_le] at hz
    rcases hz with h | h
    · rw [(mmBetaD C F i).zero_of_le_dist (by rw [dist_zero_right]; exact h.le), zero_mul]
    · rw [mcRad_zero (by norm_num) h.le, mul_zero]
  · have hz1 : z.2.1 ∈ KP := hz.2
    refine ⟨KP_sub_mmP C i hz1, mmEpsD_spec C F i (mem_image_of_mem _ hz1) ?_ ?_⟩
    · have := (norm_fst_le (z.1, z.2.2)).trans hz.1
      linarith [mmEpsD_pos C F i]
    · have := (norm_snd_le (z.1, z.2.2)).trans hz.1
      linarith [mmEpsD_pos C F i]
  · exact ((contDiffOn_mmR F (mmZ C i)).comp (hin.mono inter_subset_left) fun z hz => hz.2).sub
      (contDiff_snd.comp contDiff_snd).contDiffOn

theorem mmFD_zero (i : Fin C.A.nd) (q : ℝ × ℝ) (X : E2) : mmFD C F i (0, q, X) = X := by
  simp only [mmFD, mmR_zero, sub_self, smul_zero, add_zero]

/-- **The disc reading**: for `q ∈ discD`, `‖w‖, ‖Γ v‖ ≤ εᵢ/4`, with `x = c(discPt q)`:
`Fᵢ(w, q, Γ_{x → c(zᵢ)} v) = Γ_{x → c(zᵢ)} Θ_w(x, v)`. -/
theorem mm_disc (i : Fin C.A.nd) {q : ℝ × ℝ} (hq : q ∈ discD) {w : Fin d → ℝ}
    (hw : ‖w‖ ≤ mmEpsD C F i / 4) {v : E2}
    (hv : ‖tangentCoordChange 𝓘(ℝ, E2) (c.fold (T.X.discPt (C.A.center i) (C.A.ε i) q))
      (mmZ C i) (c.fold (T.X.discPt (C.A.center i) (C.A.ε i) q)) v‖ ≤ mmEpsD C F i / 4) :
    mmFD C F i (w, q, tangentCoordChange 𝓘(ℝ, E2)
        (c.fold (T.X.discPt (C.A.center i) (C.A.ε i) q)) (mmZ C i)
        (c.fold (T.X.discPt (C.A.center i) (C.A.ε i) q)) v) =
      tangentCoordChange 𝓘(ℝ, E2) (c.fold (T.X.discPt (C.A.center i) (C.A.ε i) q)) (mmZ C i)
        (c.fold (T.X.discPt (C.A.center i) (C.A.ε i) q))
        (mmTh F w (c.fold (T.X.discPt (C.A.center i) (C.A.ε i) q)) v) := by
  set x := c.fold (T.X.discPt (C.A.center i) (C.A.ε i) q)
  set V := tangentCoordChange 𝓘(ℝ, E2) x (mmZ C i) x v
  have hβ : mmBetaD C F i (w, V) = 1 :=
    (mmBetaD C F i).one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le hw hv)
  have hχ : mcRad (1 / 8) (3 / 16) q = 1 :=
    mcRad_one (by norm_num) (show mcR2 q < 1 / 8 from hq).le
  have hx : x ∈ (extChartAt 𝓘(ℝ, E2) (mmZ C i)).source :=
    C.hdisc i q (by have : mcR2 q < 1 / 8 := hq; change mcR2 q ≤ 3 / 16; linarith)
  have h := mmR_read F (mmZ C i) hx w v
  simp only [mmFD, hβ, hχ, mul_one, one_smul, add_sub_cancel]
  exact h

/-- Where the disc reading applies (`q ∈ KP`), `g_w(ex_x v)` lies in the image of `ex_x`. -/
theorem mm_disc_img (i : Fin C.A.nd) {q : ℝ × ℝ} (hq : q ∈ KP) {w : Fin d → ℝ}
    (hw : ‖w‖ ≤ mmEpsD C F i) {v : E2}
    (hv : ‖tangentCoordChange 𝓘(ℝ, E2) (c.fold (T.X.discPt (C.A.center i) (C.A.ε i) q))
      (mmZ C i) (c.fold (T.X.discPt (C.A.center i) (C.A.ε i) q)) v‖ ≤ mmEpsD C F i) :
    F.g (w, p1NLoc.ex ⟨c.fold (T.X.discPt (C.A.center i) (C.A.ε i) q), v⟩) ∈
      p1NLocImg (c.fold (T.X.discPt (C.A.center i) (C.A.ε i) q)) := by
  set x := c.fold (T.X.discPt (C.A.center i) (C.A.ε i) q)
  have hx : x ∈ (extChartAt 𝓘(ℝ, E2) (mmZ C i)).source := C.hdisc i q hq
  have hO := mmEpsD_spec C F i (mem_image_of_mem _ hq) hw hv
  rw [mem_mmO_iff] at hO
  have h1 : lbq (mmZ C i) (mmX C i q) = x := (extChartAt 𝓘(ℝ, E2) (mmZ C i)).left_inv hx
  have h2 : lbv (mmZ C i) (mmX C i q,
      tangentCoordChange 𝓘(ℝ, E2) x (mmZ C i) x v) = v := by
    simp only [lbv]
    rw [h1]
    exact s2_tcc_inv (mmZ C i) x hx v
  dsimp only at hO
  rw [h2, h1] at hO
  exact hO

end Disc

/-! ## 5. The family in the chart -/

section Fam

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) {d : ℕ} (F : P1McFam d)

/-- The background on the caps: `U = κ · φ ∘ c`. -/
def mmU (y : T.X.S) : E2 := mmUS (c.fold y)

/-- **The readings of target composition by `g_w` in the chart `C`.** -/
def mcMobN : MobN C d where
  F := mmFD C F
  F_smooth := contDiff_mmFD C F
  F_zero := mmFD_zero C F
  G := mmG F
  G_smooth := contDiff_mmG F
  G_zero := mmG_zero F
  U := mmU (c := c)
  U_smooth := contMDiff_mmUS.comp c.contMDiff_fold
  U_node j := by
    change mmUS (c.fold (C.A.node j)) = 0
    rw [C.fold_node j]
    exact mmUS_pt2

/-- **The necks are mapped into the disc `|φ| < 1` of the chart at `e₂`.** -/
def MobNeckIn : Prop :=
  ∀ j (p : ℝ × ℝ), C.A.s0 j ≤ p.1 → ‖φp (c.fold (T.X.polar (C.A.hol j) p))‖ < 1

/-- **The radius of the readings**:
`1/(1 + Σᵢ 4 K/εᵢ + 4/ε_G + K)`, `K = mmKb`. -/
def mmRad : ℝ :=
  1 / (1 + (∑ i, 4 * mmKb / mmEpsD C F i + 4 / mmEpsG F + mmKb))

lemma mmRad_S_nonneg : 0 ≤ ∑ i, 4 * mmKb / mmEpsD C F i + 4 / mmEpsG F + mmKb := by
  have h1 : 0 ≤ ∑ i, 4 * mmKb / mmEpsD C F i :=
    Finset.sum_nonneg fun i _ => div_nonneg (by linarith [mmKb_pos]) (mmEpsD_pos C F i).le
  have h2 : 0 ≤ 4 / mmEpsG F := div_nonneg (by norm_num) (mmEpsG_pos F).le
  linarith [mmKb_pos]

theorem mmRad_pos : 0 < mmRad C F := by
  unfold mmRad
  have := mmRad_S_nonneg C F
  positivity

lemma mmRad_le_D (i : Fin C.A.nd) : mmRad C F ≤ mmEpsD C F i / (4 * mmKb) := by
  refine mm_inv_le (div_pos (mmEpsD_pos C F i) (by linarith [mmKb_pos])) ?_
  have h1 : 0 ≤ ∑ i, 4 * mmKb / mmEpsD C F i :=
    Finset.sum_nonneg fun i _ => div_nonneg (by linarith [mmKb_pos]) (mmEpsD_pos C F i).le
  have h2 : 0 ≤ 4 / mmEpsG F := div_nonneg (by norm_num) (mmEpsG_pos F).le
  have h3 : 4 * mmKb / mmEpsD C F i ≤ ∑ i, 4 * mmKb / mmEpsD C F i :=
    Finset.single_le_sum (f := fun i => 4 * mmKb / mmEpsD C F i)
      (fun i _ => div_nonneg (by linarith [mmKb_pos]) (mmEpsD_pos C F i).le) (Finset.mem_univ i)
  rw [one_div_div]
  linarith [mmKb_pos]

lemma mmRad_le_G : mmRad C F ≤ mmEpsG F / 4 := by
  refine mm_inv_le (by linarith [mmEpsG_pos F]) ?_
  have h1 : 0 ≤ ∑ i, 4 * mmKb / mmEpsD C F i :=
    Finset.sum_nonneg fun i _ => div_nonneg (by linarith [mmKb_pos]) (mmEpsD_pos C F i).le
  rw [one_div_div]
  linarith [mmKb_pos]

lemma mmRad_le_K : mmRad C F ≤ 1 / mmKb := by
  refine mm_inv_le (by have := mmKb_pos; positivity) ?_
  have h1 : 0 ≤ ∑ i, 4 * mmKb / mmEpsD C F i :=
    Finset.sum_nonneg fun i _ => div_nonneg (by linarith [mmKb_pos]) (mmEpsD_pos C F i).le
  have h2 : 0 ≤ 4 / mmEpsG F := div_nonneg (by norm_num) (mmEpsG_pos F).le
  rw [one_div_one_div]
  linarith

/-- The bounds on the disc `i` for `‖w‖` and coordinates `< mmRad`. -/
lemma mmRad_disc (i : Fin C.A.nd) {w : Fin d → ℝ} (hw : ‖w‖ < mmRad C F) {V : E2}
    (hV : ∀ l, |crd l V| < mmRad C F) :
    ‖w‖ ≤ mmEpsD C F i / 4 ∧ ‖V‖ ≤ mmEpsD C F i / 4 := by
  have hK := mmKb_pos
  have h1 := mmRad_le_D C F i
  have hr := (mmRad_pos C F).le
  have h2 := norm_le_of_crd hr hV
  have h3 : mmKb * mmRad C F ≤ mmEpsD C F i / 4 := by
    rw [le_div_iff₀ (by linarith [mmKb_pos])] at h1
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have h4 : mmRad C F ≤ mmKb * mmRad C F := le_mul_of_one_le_left hr one_le_mmKb
  exact ⟨by linarith, h2.trans h3⟩

/-- The bounds on the caps for `‖w‖` and coordinates `< mmRad`. -/
lemma mmRad_cap {w : Fin d → ℝ} (hw : ‖w‖ < mmRad C F) {V : E2}
    (hV : ∀ l, |crd l V| < mmRad C F) : ‖w‖ ≤ mmEpsG F / 4 ∧ ‖V‖ ≤ 1 := by
  have h1 := mmRad_le_K C F
  have h2 := norm_le_of_crd (mmRad_pos C F).le hV
  have h3 : mmKb * mmRad C F ≤ 1 := by
    rw [le_div_iff₀ mmKb_pos] at h1; linarith
  exact ⟨by linarith [mmRad_le_G C F], h2.trans h3⟩

/-- **The readings of `mcMobN C F` are those of `Θ_w(y, v) = ex_{c(y)}⁻¹(g_w(ex_{c(y)} v))`**
for `‖w‖` and the coordinates `< mmRad C F`, when the necks are mapped into `|φ| < 1`. -/
theorem mcMobN_reads (hN : MobNeckIn C) :
    (mcMobN C F).Reads (fun w y v => mmTh F w (c.fold y) v) (mmRad C F) := by
  refine ⟨fun i w q v hw hq hv => ?_, fun j w p v hw hp hv => ?_, fun j w v hw hv => ?_⟩
  · obtain ⟨h1, h2⟩ := mmRad_disc C F i hw hv
    exact mm_disc C F i hq h1 h2
  · obtain ⟨h1, h2⟩ := mmRad_cap C F hw hv
    have hx := C.fold_polar j p hp
    have hφ := hN j p hp
    set y := T.X.polar (C.A.hol j) p
    have e : c.fold (C.A.node j) = pt 2 := C.fold_node j
    change ‖tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (c.fold (C.A.node j)) (c.fold y) v‖ ≤ 1
      at h2
    change mmG F (w, mmUS (c.fold y) +
        tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (c.fold (C.A.node j)) (c.fold y) v) -
        mmUS (c.fold y) =
      tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (c.fold (C.A.node j)) (c.fold y)
        (mmTh F w (c.fold y) v)
    rw [e] at h2 ⊢
    rw [mmUS_eq hx hφ]
    exact (mm_neck F hx hφ h1 h2).1
  · obtain ⟨h1, h2⟩ := mmRad_cap C F hw hv
    have hs : (pt 2 : S2) ∈ (φp).source := mem_extChartAt_source _
    have h0 : ‖φp (pt 2 : S2)‖ < 1 := by rw [gwIso_extChartAt_self, norm_zero]; exact one_pos
    have hid : tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) v = v :=
      tangentCoordChange_self (mem_extChartAt_source _)
    have h := (mm_neck F hs h0 h1 (v := v) (by rw [hid]; exact h2)).1
    rw [hid, gwIso_extChartAt_self, zero_add, sub_zero,
      tangentCoordChange_self (mem_extChartAt_source (pt 2 : S2))] at h
    change mmG F (w, v) = mmTh F w (c.fold (C.A.node j)) v
    rw [C.fold_node j]
    exact h

/-- **Target composition by `g_w` on the blocks**: for `‖w‖ < mmRad C F` and `η` with
coordinates `< mmRad C F`, `mcPhi (mcMobN C F) (w, v)` holds the blocks of
`y ↦ Θ_w(y, η(y))`. -/
theorem mcMob_target (hN : MobNeckIn C) {w : Fin d → ℝ} (hw : ‖w‖ < mmRad C F)
    {η : Section E2 T.X} {x : (mcB C) 0} (hx : IsRep (A := C.ntAtlas) η x)
    (hs : MobSmall C (mmRad C F) η) :
    IsRep (A := C.ntAtlas) (fun y => mmTh F w (c.fold y) (η y)) (mcPhi (mcMobN C F) (w, x)) :=
  mcPhi_target (mcMobN C F) (mcMobN_reads C F hN) hw hx hs

end Fam

/-! ## 6. The charts at `NTCentre.std` -/

section Std

/-- **The charts at `NTCentre.std` map their necks into `|φ| < 1`**: on a main component the
neck lies above the height `9/10`, on the others `c = e₂`. -/
theorem mobNeckIn_std {m : ℕ} {T : SphTree m} {main : Finset (Fin (T.k + 1))}
    {h : ∀ v ∈ main, T.endPt (v, false) ∉ T.X.nodalPts}
    (C : NTChart T (NTCentre.std T main h)) : MobNeckIn C := by
  intro j p hp
  obtain ⟨vb, hvb⟩ := nt_node_endPt (A := C.A) j
  obtain ⟨z, hz, hh⟩ := nt_neck_ht C.hA C.hs0 j hvb p hp
  have hn : T.endPt vb ∈ T.X.nodalPts := hvb ▸ C.node_nodal j
  rw [hz, NTCentre.fold_comp_apply]
  obtain ⟨v, b⟩ := vb
  by_cases hv : v ∈ main
  · rw [NTCentre.std_u_main hv]
    cases b
    · exact absurd hn (h v hv)
    · have hz' : (9 / 10 : ℝ) ≤ (z : E3) 2 := hh
      exact (p1ncs_phi_lt (x := z) (show (3 / 4 : ℝ) < (z : E3) 2 by linarith)).2
  · rw [(NTCentre.std T main h).u_ghost hv, gwIso_extChartAt_self, norm_zero]
    exact one_pos

/-- **Witness on `sphTree2`**: a chart at `ntCentre2` with the local addition `p1NLoc` whose
necks are mapped into `|φ| < 1`; for every family `g_w` the readings of `mcMobN` are those of
`Θ_w`. -/
theorem mcMob_witness_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2, C.L = p1NLoc ∧ MobNeckIn C ∧
      ∀ {d : ℕ} (F : P1McFam d),
        (mcMobN C F).Reads (fun w y v => mmTh F w (ntCentre2.fold y) v) (mmRad C F) := by
  obtain ⟨C, -, hL, -⟩ := nt_exists_chart_sphTree2
  exact ⟨C, hL, mobNeckIn_std C, fun F => mcMobN_reads C F (mobNeckIn_std C)⟩

/-- **Witness on `chain3`**: as `mcMob_witness_sphTree2`, at `ntCentre3`. -/
theorem mcMob_witness_chain3 :
    ∃ C : NTChart chain3 ntCentre3, C.L = p1NLoc ∧ MobNeckIn C ∧
      ∀ {d : ℕ} (F : P1McFam d),
        (mcMobN C F).Reads (fun w y v => mmTh F w (ntCentre3.fold y) v) (mmRad C F) := by
  obtain ⟨C, -, hL, -⟩ := nt_exists_chart_chain3
  exact ⟨C, hL, mobNeckIn_std C, fun F => mcMobN_reads C F (mobNeckIn_std C)⟩

end Std

end GWMemoir
