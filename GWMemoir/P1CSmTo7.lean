import GWMemoir.P1CSmTo6
import GWMemoir.P1NGluArea

/-!
# The corner charts and the smooth chart: an atlas of `twoSpheres` at the first node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and Lemma 3.17
(p. 72), for the chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`.

The reading `ζ₁ = (Γ η_A, η_B)` of a section `η` of the chain `chain3 = A ∪ B ∪ C` at its first
node lives on `twoSpheres`, the first sphere carrying `A` and the second `B`.  This file builds the
atlas of `twoSpheres` in which it is represented:

* `p1cs_extChartAt_comp`, `p1cs_discPt_comp`, `p1cs_polar_comp`: the charts, disc points and neck
  coordinates of the chain are those of `S²`, put on a component;
* `p1cs_nodal_cases`: the four nodal points `A(e₂)`, `B(e₂)`, `B(-e₂)`, `C(e₂)`;
* `p1cs_chart_neg_sq`: `|φ_{-e₂}(y)|² (1 - y₂) = 4 (1 + y₂)`, so that the points of small chart
  value at `-e₂` have height close to `-1`;
* **`p1csA1`**: the atlas of `twoSpheres` with one disc of scale `1/4` at the point `-e₂` of the
  second sphere, the discs of a corner chart on `A` put on the first sphere, those on `B` on the
  second sphere, and those on `C` replaced by the disc at `-e₂`; the necks `σ₋₁` at the two
  copies of `e₂`, starting where the necks of the corner chart at `A(e₂)` and `B(e₂)` do;
* **`p1csA1_isStdNeck`**, **`p1csA1_glueCharts`**: it has the standard necks and satisfies
  `GlueCharts`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Charts of the chain -/

section Chain

/-- The extended chart at a point of a component, read on that component. -/
theorem p1cs_extChartAt_comp : ∀ (k : ℕ) (v : Fin (k + 1)) (z y : S2),
    extChartAt 𝓘(ℝ, E2) (NTSph.comp k v z) (NTSph.comp k v y) = extChartAt 𝓘(ℝ, E2) z y
  | 0, _, _, _ => rfl
  | k + 1, v, z, y => by
    induction v using Fin.cases with
    | zero => exact extChartAt_inl_apply (I := 𝓘(ℝ, E2)) (M := S2) (M' := NTSph k)
    | succ v =>
      change extChartAt 𝓘(ℝ, E2) (Sum.inr (NTSph.comp k v z) : S2 ⊕ NTSph k)
        (Sum.inr (NTSph.comp k v y)) = _
      rw [extChartAt_inr_apply (I := 𝓘(ℝ, E2)) (M := S2) (M' := NTSph k)]
      exact p1cs_extChartAt_comp k v z y

lemma p1cs_place_comp (v : Fin (chain3.k + 1)) (z : S2) (ε : ℝ) (p : ℝ × ℝ) :
    chain3.X.place (NTSph.comp chain3.k v z) ε p = p1nsPl z ε p := by
  have e := p1cs_extChartAt_comp chain3.k v z z
  simp only [NodalSurface.place, p1nsPl]
  exact congrArg (· + ε • (EuclideanSpace.single 0 p.1 + EuclideanSpace.single 1 (p.2 - 1 / 2))) e

/-- **The disc points of the chain stay on the component of the centre**, where they are those of
`S²`. -/
lemma p1cs_discPt_comp (v : Fin (chain3.k + 1)) (z : S2) (ε : ℝ) (p : ℝ × ℝ) :
    chain3.X.discPt (NTSph.comp chain3.k v z) ε p = NTSph.comp chain3.k v (p1nsDp z ε p) := by
  rw [p1cec_discPt_comp, p1cs_place_comp]
  rfl

/-- **The neck coordinates of the chain**: `σ` at `v(±e₂)` is `σ∓` on the component `v`. -/
lemma p1cs_polar_comp (v : Fin (chain3.k + 1)) (b : Bool) (p : ℝ × ℝ) :
    chain3.X.polar (chain3.nodeChart (NTSph.comp chain3.k v (ntSignPt b))) p =
      NTSph.comp chain3.k v ((ntSgnHol b).symm (expPolar p)) := by
  have e : NTSph.comp chain3.k v (ntSignPt b) = chain3.endPt (v, b) := rfl
  rw [NodalSurface.polar_eq, e, SphTree.nodeChart_endPt, NTSph.liftChart_symm]
  rfl

/-- **The four nodal points of the chain.** -/
lemma p1cs_nodal_cases {y : chain3.X.S} (hy : y ∈ chain3.X.nodalPts) :
    y = NTSph.comp chain3.k 0 (pt 2) ∨ y = NTSph.comp chain3.k 1 (pt 2) ∨
      y = NTSph.comp chain3.k 1 (-pt 2) ∨ y = NTSph.comp chain3.k 2 (pt 2) := by
  obtain ⟨q, hq, hyq⟩ := hy
  rw [chain3_nodes] at hq
  rcases hq with rfl | rfl
  · rcases Sym2.mem_iff.1 hyq with h | h
    exacts [Or.inl h, Or.inr (Or.inl h)]
  · rcases Sym2.mem_iff.1 hyq with h | h
    exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]

lemma p1cs_pt2_ne : (pt 2 : S2) ≠ -pt 2 := pt_ne_neg 2

/-- The nodal points of a component: `e₂` on `A` and `C`, `±e₂` on `B`. -/
lemma p1cs_comp_nodal {v : Fin (chain3.k + 1)} {x : S2}
    (h : NTSph.comp chain3.k v x ∈ chain3.X.nodalPts) :
    (v ≠ 1 → x = pt 2) ∧ (x = pt 2 ∨ x = -pt 2) := by
  rcases p1cs_nodal_cases h with h | h | h | h <;> obtain ⟨rfl, rfl⟩ := NTSph.comp_inj.1 h
  · exact ⟨fun _ => rfl, Or.inl rfl⟩
  · exact ⟨fun _ => rfl, Or.inl rfl⟩
  · exact ⟨fun h => absurd rfl h, Or.inr rfl⟩
  · exact ⟨fun _ => rfl, Or.inl rfl⟩

lemma p1cs_mem_nodes₁ :
    s(NTSph.comp chain3.k 0 (pt 2), NTSph.comp chain3.k 1 (pt 2)) ∈ chain3.X.nodes := by
  rw [chain3_nodes]; exact Or.inl rfl

lemma p1cs_mem_nodes₂ :
    s(NTSph.comp chain3.k 1 (-pt 2), NTSph.comp chain3.k 2 (pt 2)) ∈ chain3.X.nodes := by
  rw [chain3_nodes]; exact Or.inr rfl

end Chain

/-! ## 2. The necks of a corner chart -/

section Necks

variable (C : NTChart chain3 ntCentre3)

/-- The necks of a tree chart are at distinct nodal points (their caps are disjoint). -/
theorem p1cs_node_injective : Injective C.A.node := fun j j' h => by
  by_contra hne
  have h' : C.A.node j ∈ ntGlueCap C.A j' := h ▸ NTGlue.node_mem_ntCap j'
  exact Set.disjoint_left.1 (C.hG.capDisjoint j j' hne) (NTGlue.node_mem_ntCap j) h'

/-- The neck of `C.A` at `A(e₂)`. -/
def p1csJA : Fin C.A.nn := (C.A.nodal_node _ p1cs_mem_nodes₁ _ (Sym2.mem_mk_left _ _)).choose

/-- The neck of `C.A` at `B(e₂)`. -/
def p1csJB : Fin C.A.nn := (C.A.nodal_node _ p1cs_mem_nodes₁ _ (Sym2.mem_mk_right _ _)).choose

/-- The neck of `C.A` at `B(-e₂)`. -/
def p1csJB' : Fin C.A.nn := (C.A.nodal_node _ p1cs_mem_nodes₂ _ (Sym2.mem_mk_left _ _)).choose

/-- The neck of `C.A` at `C(e₂)`. -/
def p1csJC : Fin C.A.nn := (C.A.nodal_node _ p1cs_mem_nodes₂ _ (Sym2.mem_mk_right _ _)).choose

lemma p1csJA_node : C.A.node (p1csJA C) = NTSph.comp chain3.k 0 (pt 2) :=
  (C.A.nodal_node _ p1cs_mem_nodes₁ _ (Sym2.mem_mk_left _ _)).choose_spec

lemma p1csJB_node : C.A.node (p1csJB C) = NTSph.comp chain3.k 1 (pt 2) :=
  (C.A.nodal_node _ p1cs_mem_nodes₁ _ (Sym2.mem_mk_right _ _)).choose_spec

lemma p1csJB'_node : C.A.node (p1csJB' C) = NTSph.comp chain3.k 1 (-pt 2) :=
  (C.A.nodal_node _ p1cs_mem_nodes₂ _ (Sym2.mem_mk_left _ _)).choose_spec

lemma p1csJC_node : C.A.node (p1csJC C) = NTSph.comp chain3.k 2 (pt 2) :=
  (C.A.nodal_node _ p1cs_mem_nodes₂ _ (Sym2.mem_mk_right _ _)).choose_spec

/-- **The neck coordinates of `C.A`**: every neck is at `v(±e₂)` and its points are
`v(σ∓⁻¹(e^{-2π(s+it)}))`. -/
lemma p1cs_neck_polar (j : Fin C.A.nn) :
    ∃ v b, C.A.node j = NTSph.comp chain3.k v (ntSignPt b) ∧ ∀ p,
      chain3.X.polar (C.A.hol j) p = NTSph.comp chain3.k v ((ntSgnHol b).symm (expPolar p)) := by
  obtain ⟨vb, hvb⟩ := nt_node_endPt (A := C.A) j
  refine ⟨vb.1, vb.2, hvb, fun p => ?_⟩
  rw [C.hA j, hvb]
  exact p1cs_polar_comp vb.1 vb.2 p

end Necks

/-! ## 3. Chart values at `-e₂` -/

section NegChart

/-- **`|φ_{-e₂}(y)|² (1 - y₂) = 4 (1 + y₂)`** for `y ≠ e₂`. -/
lemma p1cs_chart_neg_sq {y : S2} (hy : y ≠ pt 2) :
    ‖extChartAt 𝓘(ℝ, E2) (-pt 2 : S2) y‖ ^ 2 * (1 - p1nsHt y) = 4 * (1 + p1nsHt y) ∧
      0 < 1 - p1nsHt y := by
  have hy' : y ≠ -(-pt 2 : S2) := by rwa [neg_neg]
  have h1 := p1ngA_norm_chart (-pt 2 : S2) hy'
  have hp := p1ngA_inner_pos hy'
  have hi : inner ℝ ((-pt 2 : S2) : E3) (y : E3) = -p1nsHt y := by
    rw [coe_neg_sphere, inner_neg_left, p1nsHt, real_inner_comm]
  rw [hi] at h1 hp
  have hle : p1nsHt y ^ 2 ≤ 1 := by
    rw [p1nsHt_eq]; nlinarith [S2_sq y, sq_nonneg ((y : E3) 0), sq_nonneg ((y : E3) 1)]
  set N := ‖extChartAt 𝓘(ℝ, E2) (-pt 2 : S2) y‖
  set t := p1nsHt y
  refine ⟨?_, by linarith⟩
  have h2 : (N * (1 + -t)) ^ 2 = 4 * (1 - (-t) ^ 2) := by
    rw [h1, mul_pow, Real.sq_sqrt (by nlinarith)]; ring
  have h3 : (1 - t) * (N ^ 2 * (1 - t) - 4 * (1 + t)) = 0 := by nlinarith
  rcases mul_eq_zero.1 h3 with h | h
  · linarith
  · linarith

/-- **Points of chart value `≤ 1/4` at `-e₂` have height `≤ -9/10`.** -/
lemma p1cs_ht_of_chart_neg {y : S2} (hy : y ≠ pt 2)
    (h : ‖extChartAt 𝓘(ℝ, E2) (-pt 2 : S2) y‖ ≤ 1 / 4) : p1nsHt y ≤ -9 / 10 := by
  obtain ⟨h1, h2⟩ := p1cs_chart_neg_sq hy
  have hN : ‖extChartAt 𝓘(ℝ, E2) (-pt 2 : S2) y‖ ^ 2 ≤ 1 / 16 := by
    nlinarith [norm_nonneg (extChartAt 𝓘(ℝ, E2) (-pt 2 : S2) y)]
  nlinarith

/-- The chart `σ₁` centred at `-e₂`. -/
abbrev p1csS1 : OpenPartialHomeomorph S2 ℂ := holChart 1 (by norm_num)

lemma p1csS1_symm_ne (w : ℂ) : p1csS1.symm w ≠ pt 2 := by
  intro h
  have e := congrArg (fun y : S2 => (y : E3) 2) h
  change stereoCInv 1 w 2 = (pt 2 : E3) 2 at e
  have h2 : ((pt 2 : S2) : E3) 2 = 1 := by simp [pt]
  rw [(stereoCInv_apply _ _).2.2, h2, one_mul] at e
  have hd : 0 < Complex.normSq w + 1 := by linarith [Complex.normSq_nonneg w]
  rw [div_eq_one_iff_eq hd.ne'] at e
  linarith

/-- **`|φ_{-e₂}(σ₁⁻¹(w))| = 2|w|`.** -/
lemma p1cs_chart_neg_symm (w : ℂ) :
    ‖extChartAt 𝓘(ℝ, E2) (-pt 2 : S2) (p1csS1.symm w)‖ = 2 * ‖w‖ := by
  obtain ⟨h1, h2⟩ := p1cs_chart_neg_sq (p1csS1_symm_ne w)
  have ht : p1nsHt (p1csS1.symm w) = (‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1) := by
    rw [p1nsHt_eq]
    change stereoCInv 1 w 2 = _
    rw [(stereoCInv_apply _ _).2.2, Complex.normSq_eq_norm_sq, one_mul]
  rw [ht] at h1
  have hd : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have e1 : 1 - (‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1) = 2 / (‖w‖ ^ 2 + 1) := by
    field_simp; ring
  have e2 : 1 + (‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1) = 2 * ‖w‖ ^ 2 / (‖w‖ ^ 2 + 1) := by
    field_simp; ring
  rw [e1, e2] at h1
  have h3 : ‖extChartAt 𝓘(ℝ, E2) (-pt 2 : S2) (p1csS1.symm w)‖ ^ 2 = (2 * ‖w‖) ^ 2 := by
    field_simp at h1; nlinarith
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3

lemma p1cs_exp_four : Real.exp (-2 * Real.pi) ^ 2 < 1 / 49 := by
  have h := p1ns_exp_lt
  have h0 := Real.exp_pos (-2 * Real.pi)
  nlinarith

end NegChart

/-! ## 4. The disc at `-e₂` -/

section Extra

/-- The disc points of the disc of scale `1/4` at `-e₂` are not `e₂`. -/
lemma p1cs_dp_neg_ne (ε : ℝ) (p : ℝ × ℝ) : p1nsDp (-pt 2) ε p ≠ pt 2 := by
  have hs := p1nsDp_mem_source (-pt 2) ε p
  rw [extChartAt_source] at hs
  change p1nsDp (-pt 2) ε p ∈ (stereographic' 2 (-(-pt 2 : S2))).source at hs
  rw [stereographic'_source, neg_neg] at hs
  exact hs

lemma p1cs_chart_dp_neg (ε : ℝ) (p : ℝ × ℝ) :
    extChartAt 𝓘(ℝ, E2) (-pt 2 : S2) (p1nsDp (-pt 2) ε p) =
      ε • (EuclideanSpace.single 0 p.1 + EuclideanSpace.single 1 (p.2 - 1 / 2)) := by
  rw [p1nsDp_eq, (extChartAt 𝓘(ℝ, E2) (-pt 2 : S2)).right_inv (by rw [S2_target]; trivial)]
  change extChartAt 𝓘(ℝ, E2) (-pt 2 : S2) (-pt 2 : S2) + _ = _
  rw [gwIso_extChartAt_self, zero_add]

/-- **The disc of scale `1/4` at `-e₂` lies at height `≤ -9/10`.** -/
lemma p1cs_dp_neg_ht {p : ℝ × ℝ} (hp : p ∈ closedDisc) :
    p1nsHt (p1nsDp (-pt 2) (1 / 4) p) ≤ -9 / 10 := by
  refine p1cs_ht_of_chart_neg (p1cs_dp_neg_ne _ p) ?_
  rw [p1cs_chart_dp_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have h1 := norm_sq_single_add_single p.1 (p.2 - 1 / 2)
  simp only [closedDisc, mem_ofPred_eq] at hp
  have h2 :
      ‖EuclideanSpace.single (0 : Fin 2) p.1 + EuclideanSpace.single 1 (p.2 - 1 / 2)‖ ≤ 1 := by
    nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) p.1 +
      EuclideanSpace.single 1 (p.2 - 1 / 2))]
  nlinarith

/-- **The points of chart value `≤ 1/16` at `-e₂` lie in the core of the disc of scale `1/4`.** -/
lemma p1cs_extra_cover {y : S2} (hy : y ≠ pt 2)
    (h : ‖extChartAt 𝓘(ℝ, E2) (-pt 2 : S2) y‖ ≤ 1 / 16) :
    ∃ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 ∧ y = p1nsDp (-pt 2) (1 / 4) p := by
  set w := extChartAt 𝓘(ℝ, E2) (-pt 2 : S2) y with hw
  have hys : y ∈ (extChartAt 𝓘(ℝ, E2) (-pt 2 : S2)).source :=
    p1ns_mem_source (by rwa [neg_neg])
  refine ⟨placeInv (X := sphere3) (-pt 2 : S2) (1 / 4) w, ?_, ?_⟩
  · have e0 : extChartAt 𝓘(ℝ, E2) (-pt 2 : S2) (-pt 2 : S2) = 0 := gwIso_extChartAt_self _
    simp only [placeInv]
    change ((1 / 4 : ℝ)⁻¹ • (w - extChartAt 𝓘(ℝ, E2) (-pt 2 : S2) (-pt 2 : S2))) 0 ^ 2 +
      (((1 / 4 : ℝ)⁻¹ • (w - extChartAt 𝓘(ℝ, E2) (-pt 2 : S2) (-pt 2 : S2))) 1 + 1 / 2 - 1 / 2) ^ 2
        ≤ 1 / 16
    rw [e0, sub_zero, add_sub_cancel_right]
    have hn : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, smul_eq_mul]
    nlinarith [norm_nonneg w]
  · have e := place_placeInv (X := sphere3) (-pt 2 : S2) (by norm_num : (1 / 4 : ℝ) ≠ 0) w
    rw [p1nsDp_eq, p1nsPl]
    erw [e]
    exact ((extChartAt 𝓘(ℝ, E2) (-pt 2 : S2)).left_inv hys).symm

end Extra

/-! ## 5. The atlas at the first node -/

section A1

variable (C : NTChart chain3 ntCentre3)

/-- The centre on `twoSpheres` of a disc of the chain centred at `v(z)`: `z` on the first sphere
for `v = A`, on the second for `v = B`, and `-e₂` on the second for `v = C`. -/
def p1csC1 (v : Fin (chain3.k + 1)) (z : S2) : S22 :=
  if v = 0 then Sum.inl z else if v = 1 then Sum.inr z else Sum.inr (-pt 2)

/-- The scale on `twoSpheres` of a disc of the chain on the component `v`. -/
def p1csE1 (v : Fin (chain3.k + 1)) (ε : ℝ) : ℝ := if v = 0 ∨ v = 1 then ε else 1 / 4

lemma p1csC1_zero (z : S2) : p1csC1 0 z = Sum.inl z := if_pos rfl
lemma p1csC1_one (z : S2) : p1csC1 1 z = Sum.inr z := by
  rw [p1csC1, if_neg (by decide), if_pos rfl]
lemma p1csC1_two (z : S2) : p1csC1 2 z = Sum.inr (-pt 2) := by
  rw [p1csC1, if_neg (by decide), if_neg (by decide)]
lemma p1csE1_zero (ε : ℝ) : p1csE1 0 ε = ε := if_pos (Or.inl rfl)
lemma p1csE1_one (ε : ℝ) : p1csE1 1 ε = ε := if_pos (Or.inr rfl)
lemma p1csE1_two (ε : ℝ) : p1csE1 2 ε = 1 / 4 := if_neg (by decide)

/-- The centres of `p1csA1`: `-e₂` on the second sphere, then those of the discs of `C.A`. -/
def p1csA1Ctr (i : Fin (C.A.nd + 1)) : S22 :=
  Fin.cases (Sum.inr (-pt 2)) (fun i => p1csC1 (NTSph.proj chain3.k (C.A.center i)).1
    (NTSph.proj chain3.k (C.A.center i)).2) i

/-- The scales of `p1csA1`. -/
def p1csA1Eps (i : Fin (C.A.nd + 1)) : ℝ :=
  Fin.cases (1 / 4) (fun i => p1csE1 (NTSph.proj chain3.k (C.A.center i)).1 (C.A.ε i)) i

lemma p1csA1Ctr_succ {i : Fin C.A.nd} {v : Fin (chain3.k + 1)} {z : S2}
    (hc : NTSph.comp chain3.k v z = C.A.center i) : p1csA1Ctr C i.succ = p1csC1 v z := by
  simp only [p1csA1Ctr, Fin.cases_succ, ← hc, NTSph.proj_comp]

lemma p1csA1Eps_succ {i : Fin C.A.nd} {v : Fin (chain3.k + 1)} {z : S2}
    (hc : NTSph.comp chain3.k v z = C.A.center i) : p1csA1Eps C i.succ = p1csE1 v (C.A.ε i) := by
  simp only [p1csA1Eps, Fin.cases_succ, ← hc, NTSph.proj_comp]

/-- The disc points of the disc at `-e₂`. -/
lemma p1cs_discPt_extra (p : ℝ × ℝ) :
    twoSpheres.discPt (Sum.inr (-pt 2) : S22) (1 / 4) p = Sum.inr (p1nsDp (-pt 2) (1 / 4) p) :=
  p1ns_discPt_inr _ _ _

/-- **The discs of `p1csA1` avoid the two copies of `e₂`.** -/
lemma p1csA1_ne (i : Fin (C.A.nd + 1)) {p : ℝ × ℝ} (hp : p ∈ closedDisc) :
    twoSpheres.discPt (p1csA1Ctr C i) (p1csA1Eps C i) p ≠ Sum.inl (pt 2) ∧
      twoSpheres.discPt (p1csA1Ctr C i) (p1csA1Eps C i) p ≠ Sum.inr (pt 2) := by
  have hex : twoSpheres.discPt (Sum.inr (-pt 2) : S22) (1 / 4) p ≠ Sum.inl (pt 2) ∧
      twoSpheres.discPt (Sum.inr (-pt 2) : S22) (1 / 4) p ≠ Sum.inr (pt 2) := by
    rw [p1cs_discPt_extra]
    exact ⟨Sum.inr_ne_inl, fun h => p1cs_dp_neg_ne _ p (Sum.inr_injective h)⟩
  induction i using Fin.cases with
  | zero => exact hex
  | succ i =>
    obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
    rw [p1csA1Ctr_succ C hc, p1csA1Eps_succ C hc]
    rcases p1cec_fin3 v with rfl | rfl | rfl
    · rw [p1csC1_zero, p1csE1_zero, p1ns_discPt_inl]
      have h := C.hG.avoid i p hp (p1csJA C)
      rw [← hc, p1cs_discPt_comp, p1csJA_node] at h
      exact ⟨fun h' => h (congrArg _ (Sum.inl_injective h')), Sum.inl_ne_inr⟩
    · rw [p1csC1_one, p1csE1_one, p1ns_discPt_inr]
      have h := C.hG.avoid i p hp (p1csJB C)
      rw [← hc, p1cs_discPt_comp, p1csJB_node] at h
      exact ⟨Sum.inr_ne_inl, fun h' => h (congrArg _ (Sum.inr_injective h'))⟩
    · rw [p1csC1_two, p1csE1_two]
      exact hex

/-- The nodes of `p1csA1`: the two copies of `e₂`. -/
abbrev p1csNd : Fin 2 → S22 := ![Sum.inl (pt 2), Sum.inr (pt 2)]

lemma p1csNd_nodal (j : Fin 2) : p1csNd j ∈ twoSpheres.nodalPts := by
  refine ⟨_, mem_singleton _, ?_⟩
  fin_cases j
  exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]

lemma p1cs_exp_le {s : ℝ} (hs : 2 ≤ s) : 2 * Real.exp (-2 * Real.pi * s) ≤ 1 / 16 := by
  have h1 : Real.exp (-2 * Real.pi * s) ≤ Real.exp (-2 * Real.pi) ^ 2 := by
    rw [sq, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  nlinarith [p1cs_exp_four]

/-- **The atlas of `twoSpheres` at the first node of a corner chart**: the disc of scale `1/4`
at `-e₂` on the second sphere and the discs of `C.A` (those on `A` on the first sphere, those on
`B` on the second, those on `C` replaced by the disc at `-e₂`); the necks `σ₋₁` at the two copies
of `e₂`, starting where the necks of `C.A` at `A(e₂)` and `B(e₂)` do. -/
def p1csA1 : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2)) where
  nd := C.A.nd + 1
  center := p1csA1Ctr C
  ε := p1csA1Eps C
  ε_pos i := by
    induction i using Fin.cases with
    | zero => norm_num [p1csA1Eps]
    | succ i =>
      obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
      rw [p1csA1Eps_succ C hc]
      rcases p1cec_fin3 v with rfl | rfl | rfl
      · rw [p1csE1_zero]; exact C.A.ε_pos i
      · rw [p1csE1_one]; exact C.A.ε_pos i
      · rw [p1csE1_two]; norm_num
  disc_chart i p _ := ⟨Set.eq_univ_iff_forall.1 (twoSpheres_target _) _, mem_extChartAt_source _⟩
  disc_avoid i p hp q hq hmem := by
    obtain rfl : q = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hq
    have h := p1csA1_ne C i (p := p) (by simp only [closedDisc, mem_ofPred_eq]; linarith)
    rcases Sym2.mem_iff.1 hmem with h' | h'
    exacts [h.1 h', h.2 h']
  nn := 2
  node := p1csNd
  hol j := nodeChart (p1csNd j)
  s0 := ![C.A.s0 (p1csJA C), C.A.s0 (p1csJB C)]
  isHol j := isHolChart_nodeChart _ (p1csNd_nodal j)
  neck_chart j p _ := ⟨Set.eq_univ_iff_forall.1 (nodeChart_target _) _, mem_extChartAt_source _⟩
  node_nodal j := (p1csNd_nodal j)
  nodal_node q hq x hx := by
    rcases twoSpheres_nodal_cases ⟨q, hq, hx⟩ with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  cover y := by
    rcases y with x | x
    · rcases C.A.cover (NTSph.comp chain3.k 0 x) with ⟨i, p, hp, hx⟩ | ⟨j, hj | ⟨p, hp, hx⟩⟩
      · obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
        rw [← hc, p1cs_discPt_comp] at hx
        obtain ⟨rfl, rfl⟩ := NTSph.comp_inj.1 hx
        refine Or.inl ⟨i.succ, p, hp, ?_⟩
        rw [p1csA1Ctr_succ C hc, p1csA1Eps_succ C hc, p1csC1_zero, p1csE1_zero,
          p1ns_discPt_inl]
      · have hx2 := (p1cs_comp_nodal (hj ▸ C.node_nodal j)).1 (by decide)
        exact Or.inr ⟨0, Or.inl (by rw [hx2]; rfl)⟩
      · obtain ⟨v, b, hn, hpol⟩ := p1cs_neck_polar C j
        rw [hpol] at hx
        obtain ⟨rfl, rfl⟩ := NTSph.comp_inj.1 hx
        have hb := (p1cs_comp_nodal (hn ▸ C.node_nodal j)).1 (by decide)
        cases b
        · exact absurd hb.symm p1cs_pt2_ne
        have hj : j = p1csJA C := p1cs_node_injective C (hn.trans (p1csJA_node C).symm)
        subst hj
        refine Or.inr ⟨0, Or.inr ⟨p, hp, ?_⟩⟩
        change _ = holChartInl.symm (expPolar p)
        rw [nodeSec_holChartInl_symm]
        rfl
    · rcases C.A.cover (NTSph.comp chain3.k 1 x) with ⟨i, p, hp, hx⟩ | ⟨j, hj | ⟨p, hp, hx⟩⟩
      · obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
        rw [← hc, p1cs_discPt_comp] at hx
        obtain ⟨rfl, rfl⟩ := NTSph.comp_inj.1 hx
        refine Or.inl ⟨i.succ, p, hp, ?_⟩
        rw [p1csA1Ctr_succ C hc, p1csA1Eps_succ C hc, p1csC1_one, p1csE1_one,
          p1ns_discPt_inr]
      · rcases (p1cs_comp_nodal (hj ▸ C.node_nodal j)).2 with rfl | rfl
        · exact Or.inr ⟨1, Or.inl rfl⟩
        · obtain ⟨p, hp, hy⟩ := p1cs_extra_cover p1cs_pt2_ne.symm (by
            rw [gwIso_extChartAt_self, norm_zero]; norm_num)
          refine Or.inl ⟨0, p, hp, ?_⟩
          change _ = twoSpheres.discPt (Sum.inr (-pt 2) : S22) (1 / 4) p
          rw [p1cs_discPt_extra, ← hy]
      · obtain ⟨v, b, hn, hpol⟩ := p1cs_neck_polar C j
        rw [hpol] at hx
        obtain ⟨rfl, rfl⟩ := NTSph.comp_inj.1 hx
        cases b
        · have hs : 2 ≤ p.1 := by linarith [C.hs0 j]
          obtain ⟨q, hq, hy⟩ := p1cs_extra_cover (p1csS1_symm_ne _) (by
            rw [p1cs_chart_neg_symm, norm_expPolar]
            exact p1cs_exp_le hs)
          refine Or.inl ⟨0, q, hq, ?_⟩
          change _ = twoSpheres.discPt (Sum.inr (-pt 2) : S22) (1 / 4) q
          rw [p1cs_discPt_extra, ← hy]
          rfl
        · have hj : j = p1csJB C := p1cs_node_injective C (hn.trans (p1csJB_node C).symm)
          subst hj
          refine Or.inr ⟨1, Or.inr ⟨p, hp, ?_⟩⟩
          change _ = holChartInr.symm (expPolar p)
          rw [nodeSec_holChartInr_symm]
          rfl

/-- **`p1csA1` has the standard necks.** -/
theorem p1csA1_isStdNeck : IsStdNeck (p1csA1 C) := fun _ => rfl

lemma p1csNd_injective : Injective p1csNd := by
  intro j j' h
  fin_cases j <;> fin_cases j' <;> simp_all

/-- **`p1csA1` satisfies `GlueCharts`.** -/
theorem p1csA1_glueCharts : GlueCharts (p1csA1 C) :=
  glueCharts_of_isStdNeck (p1csA1_isStdNeck C) p1csNd_injective fun i p hp j => by
    fin_cases j
    exacts [(p1csA1_ne C i hp).1, (p1csA1_ne C i hp).2]

end A1

end GWMemoir
