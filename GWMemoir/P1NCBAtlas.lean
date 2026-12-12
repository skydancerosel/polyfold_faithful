import GWMemoir.P1NCSDisc

/-!
# The discs of a ghost-bubble chart on the main sphere, as an atlas of `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and (4.2)
(p. 102), for genus `0`, three marked points, `Q = ℙ¹ = S²`, at the centre `u₀ = p1NFold` of the
chart of a stratum `D_{ij}`.

Let `A` be an atlas of the constant map `e₂` on `twoSpheres` with the standard neck charts and
`s₀ ≥ 1`.

* `p1ncb_neck_ht`: the necks lie above the height `63/65`.
* `p1ncb_ht`: in the chart `φ` of `S²` at `e₂` the height is `(4 − ‖φ‖²)/(‖φ‖² + 4)`.
* `p1ncbAtlas hA hs0`: the atlas of the identity of `S²` (`ncMU`) with `A.nd + 1` discs: the
  disc `i` of `A` when its centre lies on the main sphere, the disc at `e₂` of scale `1` when its
  centre lies on the ghost sphere, and one more disc at `e₂` of scale `1`, which covers the
  necks.  `p1ncb_discsInCharts`.
* `p1ncbChi4_far`: `χ₄ = 1` on the disc at `e₂` of scale `1`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}

/-! ## 1. Heights -/

/-- **The necks lie above the height `63/65`**, when `s₀ ≥ 1`. -/
lemma p1ncb_neck_ht (hA : IsStdNeck A) (hs0 : ∀ j, 1 ≤ A.s0 j) (j : Fin A.nn) (p : ℝ × ℝ)
    (hp : A.s0 j ≤ p.1) : 63 / 65 ≤ p1ndHt (twoSpheres.polar (A.hol j) p) := by
  rw [NodalSurface.polar_eq, hA j]
  rcases twoSpheres_nodal_cases (p1n_node_nodal j) with h | h
  · rw [h]
    change _ ≤ p1ndHt (holChartInl.symm _)
    rw [nodeSec_holChartInl_symm]
    change _ ≤ stereoCInv (-1) (expPolar p) 2
    rw [(stereoCInv_apply (-1) (expPolar p)).2.2]
    have hn : Complex.normSq (expPolar p) = Real.exp (-4 * Real.pi * p.1) := by
      rw [Complex.normSq_eq_norm_sq, norm_expPolar_sq]
    rw [hn]
    set t := Real.exp (-4 * Real.pi * p.1) with ht
    have ht0 : 0 < t := Real.exp_pos _
    have h3 : (4 : ℝ) ≤ Real.exp 3 := by
      have := Real.add_one_le_exp (3 : ℝ)
      linarith
    have h3' : Real.exp (-3) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h3
    have htR' : t ≤ 1 / 64 := by
      have e : t = Real.exp (-2 * Real.pi * p.1) * Real.exp (-2 * Real.pi * p.1) := by
        rw [ht, ← Real.exp_add]; congr 1; ring
      have hh : Real.exp (-2 * Real.pi * p.1) ≤ 1 / 16 := by
        have h6 : Real.exp (-2 * Real.pi * p.1) ≤ Real.exp (-3 + -3) := by
          refine Real.exp_le_exp.2 ?_
          have h1 := hs0 j
          nlinarith [Real.pi_gt_three]
        rw [Real.exp_add] at h6
        have hp3 := Real.exp_pos (-3)
        nlinarith
      have hpos := Real.exp_pos (-2 * Real.pi * p.1)
      rw [e]
      nlinarith
    rw [le_div_iff₀ (by linarith)]
    linarith
  · rw [h]
    change _ ≤ p1ndHt (holChartInr.symm _)
    rw [nodeSec_holChartInr_symm]
    change (63 / 65 : ℝ) ≤ 1
    norm_num

/-- **The height in the chart at `e₂`**: `x₂ = (4 − ‖φ(x)‖²)/(‖φ(x)‖² + 4)`. -/
lemma p1ncb_ht {x : S2} (hx : x ∈ (φp).source) :
    (x : E3) 2 = (4 - ‖φp x‖ ^ 2) / (‖φp x‖ ^ 2 + 4) := by
  have h1 := p1lSinv_chartV (pt 2 : S2) (φp x)
  rw [(φp).left_inv hx] at h1
  set w := chartV (pt 2 : S2) (φp x) with hw
  have hn : ‖w‖ ^ 2 = ‖φp x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hw, inner_chartV]
  have h2 : inner ℝ (x : E3) ((pt 2 : S2) : E3) = (4 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 4) := by
    rw [real_inner_comm, h1]
    exact inner_p1lSinv (norm_eq_of_mem_sphere _) (inner_chartV_centre _ _)
  have h3 : inner ℝ (x : E3) ((pt 2 : S2) : E3) = (x : E3) 2 := by
    simp [pt, EuclideanSpace.inner_single_right]
  rw [← hn, ← h2, h3]

/-- The placement of scale `1` at `e₂`. -/
lemma p1ncb_place_norm (p : ℝ × ℝ) :
    ‖sphere3.place (pt 2 : S2) 1 p‖ ^ 2 = p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 := by
  change ‖φp (pt 2) + (1 : ℝ) • (EuclideanSpace.single (0 : Fin 2) p.1 +
    EuclideanSpace.single 1 (p.2 - 1 / 2))‖ ^ 2 = _
  rw [one_smul, gwIso_extChartAt_self, zero_add, norm_sq_single_add_single]

/-- The height of a point of the disc at `e₂` of scale `1`. -/
lemma p1ncb_disc_ht (p : ℝ × ℝ) :
    p1ndHt (Sum.inl (sphere3.discPt (pt 2 : S2) 1 p)) =
      (4 - (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2)) / (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 + 4) := by
  have h := p1ncb_ht (discPt_mem_source sphere3_chartsOnto (pt 2 : S2) 1 p)
  have e : φp (sphere3.discPt (pt 2 : S2) 1 p) = sphere3.place (pt 2 : S2) 1 p :=
    extChartAt_discPt sphere3_chartsOnto _ _ p
  rw [e, p1ncb_place_norm] at h
  exact h

/-- **A point of `S²` above the height `63/65` lies in the core of the disc at `e₂` of scale
`1`.** -/
lemma p1ncb_cover_top {y : S2} (h : 63 / 65 ≤ p1ndHt (Sum.inl y)) :
    ∃ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 ∧ y = sphere3.discPt (pt 2 : S2) 1 p := by
  have hy : y ∈ (φp).source := p1ndHt_source (x := Sum.inl y) (by linarith)
  have hpl : sphere3.place (pt 2 : S2) 1 (placeInv (X := sphere3) (pt 2 : S2) 1 (φp y)) = φp y :=
    place_placeInv (X := sphere3) (pt 2 : S2) one_ne_zero (φp y)
  refine ⟨placeInv (X := sphere3) (pt 2 : S2) 1 (φp y), ?_, ?_⟩
  · rw [← p1ncb_place_norm, hpl]
    have h1 : p1ndHt (Sum.inl y) = _ := p1ncb_ht hy
    rw [h1, le_div_iff₀ (by positivity)] at h
    linarith
  · change y = (φp).symm (sphere3.place (pt 2 : S2) 1 _)
    rw [hpl]
    exact ((φp).left_inv hy).symm

/-- **`χ₄ = 1` on the disc at `e₂` of scale `1`.** -/
lemma p1ncbChi4_far {p : ℝ × ℝ} (hp : p ∈ discD) :
    p1ncsChi4 (Sum.inl (sphere3.discPt (pt 2 : S2) 1 p)) = 1 := by
  refine p1ncsCut_one (by norm_num) ?_
  rw [p1ncb_disc_ht, le_div_iff₀ (by positivity)]
  simp only [discD, mem_ofPred_eq] at hp
  linarith

/-! ## 2. The atlas -/

/-- The scale of the disc: that of `A` on the main sphere, `1` on the ghost sphere. -/
def p1ncbEps (c : S22) (ε : ℝ) : ℝ := Sum.elim (fun _ => ε) (fun _ => 1) c

lemma p1ncbEps_pos (c : S22) {ε : ℝ} (hε : 0 < ε) : 0 < p1ncbEps c ε := by
  rcases c with z | z
  · exact hε
  · exact one_pos

variable (A) in
/-- The centres: `u₀` of the centres of `A`, and `e₂`. -/
def p1ncbCen : Fin (A.nd + 1) → S2 := Fin.lastCases (pt 2) fun i => p1NFold (A.center i)

variable (A) in
/-- The scales. -/
def p1ncbSc : Fin (A.nd + 1) → ℝ := Fin.lastCases 1 fun i => p1ncbEps (A.center i) (A.ε i)

lemma p1ncbCen_cast (i : Fin A.nd) : p1ncbCen A i.castSucc = p1NFold (A.center i) :=
  Fin.lastCases_castSucc _

lemma p1ncbCen_last : p1ncbCen A (Fin.last A.nd) = pt 2 := Fin.lastCases_last

lemma p1ncbSc_cast (i : Fin A.nd) : p1ncbSc A i.castSucc = p1ncbEps (A.center i) (A.ε i) :=
  Fin.lastCases_castSucc _

lemma p1ncbSc_last : p1ncbSc A (Fin.last A.nd) = 1 := Fin.lastCases_last

lemma p1ncbSc_pos (i : Fin (A.nd + 1)) : 0 < p1ncbSc A i := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [p1ncbSc_last]; exact one_pos
  · rw [p1ncbSc_cast]; exact p1ncbEps_pos _ (A.ε_pos i)

/-- **The atlas of the identity of `S²`**: the discs of `A` on the main sphere, and discs at
`e₂` of scale `1`. -/
def p1ncbAtlas (hA : IsStdNeck A) (hs0 : ∀ j, 1 ≤ A.s0 j) :
    SectionAtlas (E := E2) sphere3 ncMU where
  nd := A.nd + 1
  center := p1ncbCen A
  ε := p1ncbSc A
  ε_pos := p1ncbSc_pos
  disc_chart i p _ := ⟨mem_target sphere3_chartsOnto _ _,
    discPt_mem_source sphere3_chartsOnto _ _ p⟩
  disc_avoid i p _ q hq := absurd hq (notMem_empty q)
  nn := 0
  node := Fin.elim0
  hol := Fin.elim0
  s0 := Fin.elim0
  isHol j := j.elim0
  neck_chart j := j.elim0
  node_nodal j := j.elim0
  nodal_node q hq := absurd hq (notMem_empty q)
  cover y := Or.inl (by
    have htop : 63 / 65 ≤ p1ndHt (Sum.inl y) → ∃ i, ∃ p : ℝ × ℝ,
        p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 ∧
          y = sphere3.discPt (p1ncbCen A i) (p1ncbSc A i) p := fun h => by
      obtain ⟨p, hp, hy⟩ := p1ncb_cover_top h
      exact ⟨Fin.last A.nd, p, hp, by rw [p1ncbCen_last, p1ncbSc_last]; exact hy⟩
    rcases A.cover (Sum.inl y) with ⟨i, p, hp, hy⟩ | ⟨j, hj | ⟨p, hp, hy⟩⟩
    · refine ⟨i.castSucc, p, hp, ?_⟩
      rw [p1ncbCen_cast, p1ncbSc_cast]
      rcases hc : A.center i with z | z
      · rw [hc, discPt_inl_two] at hy
        exact Sum.inl_injective hy
      · rw [hc, discPt_inr_two] at hy
        exact absurd hy Sum.inl_ne_inr
    · refine htop ?_
      have h1 : p1ndHt (A.node j) = 1 := by
        rcases twoSpheres_nodal_cases (p1n_node_nodal j) with h | h
        · rw [h]; exact p1ndHt_node
        · rw [h]; rfl
      rw [← hj] at h1
      rw [h1]; norm_num
    · refine htop ?_
      have h1 := p1ncb_neck_ht hA hs0 j p (by linarith)
      rw [← hy] at h1
      exact h1)

variable (hA : IsStdNeck A) (hs0 : ∀ j, 1 ≤ A.s0 j)

/-- The discs of the atlas lie in the charts of `S²` at their centres. -/
lemma p1ncb_discsInCharts : DiscsInCharts (p1ncbAtlas hA hs0) := fun _ p _ =>
  discPt_mem_source sphere3_chartsOnto _ _ p

end GWMemoir
