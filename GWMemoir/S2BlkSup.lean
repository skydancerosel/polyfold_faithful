import GWMemoir.S2BlkRep
import GWMemoir.NcAnyLocEmbed

/-!
# A sup bound for the disc coordinates of the sections at `u = id`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66): on `sphere3`,
`Q = S²`, at the centre `u = id`, the norm of `H^{3,δ₀}_c(S², u*TQ)` controls the coordinates
`c̃_i(place p) = Γ_{y → z_i} η(y)` of a section in the charts of `S²` at the disc centres, on the
whole domain `KP` of the coefficients (`r² ≤ 3/16`), not only on the cores of the discs.

A point `y = discPt_i(p)`, `p ∈ KP`, lies in the core of some disc `j` (`SectionAtlas.cover`;
there are no necks), where the coordinate `c̃_j` is bounded by `3 ‖v‖` (the Sobolev embedding
`abs_le_of_ae_eq_three`), and `c̃_i = Γ_{z_j → z_i}(y) c̃_j`.  The coordinate changes are bounded
on the compact overlaps `discPt_i(KP) ∩ discPt_j(closedDisc)`.

* **`s2_sup_bound`**: `‖c̃_i(place p)‖ ≤ K ‖v‖` for `p ∈ KP`, `K = s2SupK A`;
* **`s2_small_of_norm_lt`**: if `‖v‖ < s2Rad J A`, then `‖c̃_i(place p)‖ ≤ ε₀/2` on `KP`, so the
  block map represents the section (`GWMemoir.S2BlkRep`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable (A : SectionAtlas (E := E2) sphere3 ncMU)

/-- The overlap of the disc `i` (on `KP`) with the closed disc `j`. -/
def s2Ov (i j : Fin A.nd) : Set sphere3.S :=
  sphere3.discPt (A.center i) (A.ε i) '' KP ∩ sphere3.discPt (A.center j) (A.ε j) '' closedDisc

lemma isCompact_s2Ov (i j : Fin A.nd) : IsCompact (s2Ov A i j) :=
  (isCompact_KP.image (continuous_discPt sphere3_chartsOnto _ _)).inter
    (isCompact_closedDisc.image (continuous_discPt sphere3_chartsOnto _ _))

lemma s2_exists_tccBound (i j : Fin A.nd) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ s2Ov A i j,
    ‖tangentCoordChange 𝓘(ℝ, E2) (ncMU (A.center j)) (ncMU (A.center i)) (ncMU y)‖ ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_s2Ov A i j).exists_bound_of_continuousOn
    (f := fun y => tangentCoordChange 𝓘(ℝ, E2) (ncMU (A.center j)) (ncMU (A.center i)) (ncMU y))
    (fun y hy => by
      obtain ⟨⟨p, -, hp⟩, ⟨q, -, hq⟩⟩ := hy
      have hyi : ncMU y ∈ (extChartAt 𝓘(ℝ, E2) (ncMU (A.center i))).source := by
        rw [← hp]; exact discPt_mem_source sphere3_chartsOnto _ _ _
      have hyj : ncMU y ∈ (extChartAt 𝓘(ℝ, E2) (ncMU (A.center j))).source := by
        rw [← hq]; exact discPt_mem_source sphere3_chartsOnto _ _ _
      exact (continuousAt_tcc hyj hyi).continuousWithinAt)
  exact ⟨max C 0, le_max_right _ _, fun y hy => (hC y hy).trans (le_max_left _ _)⟩

/-- The constant of the sup bound. -/
def s2SupK : ℝ :=
  (∑ i, ∑ j, (s2_exists_tccBound A i j).choose) * ncLocK E2

lemma s2SupK_nonneg : 0 ≤ s2SupK A :=
  mul_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    (s2_exists_tccBound A i j).choose_spec.1) ncLocK_nonneg

variable {A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The sup bound on `KP`**: if `v` represents a continuous section `η` at `u = id`, then
`‖c̃_i(place p)‖ ≤ K ‖v‖` for every disc `i` and `p ∈ KP`. -/
theorem s2_sup_bound {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ KP) :
    ‖s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ s2SupK A * ‖v‖ := by
  rcases A.cover (sphere3.discPt (A.center i) (A.ε i) p) with ⟨j, q, hq, hyq⟩ | ⟨j, -⟩
  swap
  · exact (isEmpty_neck_of_nodes_empty rfl A).elim j
  have hqD : q ∈ discD := mem_discD_of_core hq
  have hk : ∀ k, |crd k (s2C (A.center j) η (sphere3.place (A.center j) (A.ε j) q))| ≤
      3 * ‖v‖ := by
    intro k
    have h1 := abs_le_of_ae_eq_three (discBlock v j k) isOpen_discD discD_sub
      (continuousOn_discRep A contMDiff_ncMU.continuous hc j k) (hr.1 j k) q hqD
    have e : discRep A j k η q =
        crd k (s2C (A.center j) η (sphere3.place (A.center j) (A.ε j) q)) := by
      show discCut q * cU A j k η q = _
      rw [discCut_eq_one hq, one_mul]; rfl
    rw [e] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact (norm_le_pi_norm (v.1) (j, k)).trans (norm_fst_le v)
  have hj : ‖s2C (A.center j) η (sphere3.place (A.center j) (A.ε j) q)‖ ≤
      ncLocK E2 * ‖v‖ := by
    refine (ncLoc_norm_le_crd _).trans ?_
    rw [ncLocK, mul_comm 3, mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_comm (‖Module.finBasis ℝ E2 k‖)]
    exact mul_le_mul_of_nonneg_right ((hk k).trans (le_of_eq (by ring))) (norm_nonneg _)
  -- the change of chart
  set y := sphere3.discPt (A.center i) (A.ε i) p with hy
  have hyi : ncMU y ∈ (extChartAt 𝓘(ℝ, E2) (ncMU (A.center i))).source :=
    discPt_mem_source sphere3_chartsOnto _ _ _
  have hyj : ncMU y ∈ (extChartAt 𝓘(ℝ, E2) (ncMU (A.center j))).source := by
    rw [hyq]; exact discPt_mem_source sphere3_chartsOnto _ _ _
  have hsi : s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p) =
      tangentCoordChange 𝓘(ℝ, E2) (ncMU y) (ncMU (A.center i)) (ncMU y) (η y) := rfl
  have hsj : s2C (A.center j) η (sphere3.place (A.center j) (A.ε j) q) =
      tangentCoordChange 𝓘(ℝ, E2) (ncMU y) (ncMU (A.center j)) (ncMU y) (η y) := by
    rw [hyq]; rfl
  have hcomp := tangentCoordChange_comp (I := 𝓘(ℝ, E2)) (w := ncMU y)
    (x := ncMU (A.center j)) (y := ncMU (A.center i)) (z := ncMU y) (v := η y)
    ⟨⟨mem_extChartAt_source _, hyj⟩, hyi⟩
  have he : s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p) =
      tangentCoordChange 𝓘(ℝ, E2) (ncMU (A.center j)) (ncMU (A.center i)) (ncMU y)
        (s2C (A.center j) η (sphere3.place (A.center j) (A.ε j) q)) := by
    rw [hsi, hsj, hcomp]
  have hov : y ∈ s2Ov A i j :=
    ⟨⟨p, hp, rfl⟩, ⟨q, by simp only [closedDisc, mem_ofPred_eq]; linarith, hyq.symm⟩⟩
  obtain ⟨hM0, hM⟩ := (s2_exists_tccBound A i j).choose_spec
  have hMle : (s2_exists_tccBound A i j).choose ≤
      ∑ i, ∑ j, (s2_exists_tccBound A i j).choose := by
    refine (Finset.single_le_sum (f := fun j => (s2_exists_tccBound A i j).choose)
      (fun j _ => (s2_exists_tccBound A i j).choose_spec.1) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ j, (s2_exists_tccBound A i j).choose)
      (fun i _ => Finset.sum_nonneg fun j _ => (s2_exists_tccBound A i j).choose_spec.1)
      (Finset.mem_univ i)
  rw [he]
  refine ((tangentCoordChange 𝓘(ℝ, E2) (ncMU (A.center j)) (ncMU (A.center i))
    (ncMU y)).le_opNorm _).trans ?_
  have hK := ncLocK_nonneg (E := E2)
  calc _ ≤ (s2_exists_tccBound A i j).choose * (ncLocK E2 * ‖v‖) :=
        mul_le_mul (hM y hov) hj (norm_nonneg _) hM0
    _ ≤ (∑ i, ∑ j, (s2_exists_tccBound A i j).choose) * (ncLocK E2 * ‖v‖) :=
        mul_le_mul_of_nonneg_right hMle (mul_nonneg hK (norm_nonneg _))
    _ = s2SupK A * ‖v‖ := by rw [s2SupK, mul_assoc]

/-- The radius of the ball on which the block map represents the section. -/
def s2Rad (J : AlmostComplexStructure E2 S2) (A : SectionAtlas (E := E2) sphere3 ncMU) : ℝ :=
  (s2BlkEps J A / 2) / (s2SupK A + 1)

lemma s2Rad_pos (J : AlmostComplexStructure E2 S2) (A : SectionAtlas (E := E2) sphere3 ncMU) :
    0 < s2Rad J A :=
  div_pos (half_pos (s2BlkEps_pos J A)) (by linarith [s2SupK_nonneg A])

/-- **Sections in the ball are small in the disc charts**: if `‖v‖ < s2Rad J A` and `v`
represents a continuous `η`, then `‖c̃_i(place p)‖ ≤ ε₀/2` on `KP`. -/
theorem s2_small_of_norm_lt (J : AlmostComplexStructure E2 S2) {η : Section E2 sphere3}
    (hc : IsContSection ncMU η) {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hv : ‖v‖ < s2Rad J A) :
    ∀ i, ∀ p ∈ KP,
      ‖s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ s2BlkEps J A / 2 := by
  intro i p hp
  have hK := s2SupK_nonneg A
  have hK1 : 0 < s2SupK A + 1 := by linarith
  have h1 := s2_sup_bound hc hr i hp
  rw [s2Rad, lt_div_iff₀ hK1] at hv
  refine h1.trans ?_
  nlinarith [norm_nonneg v]

end GWMemoir
