import GWMemoir.P1CptEta

/-!
# The blocks of the ghost reading on the one-node chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68: the
section spaces along `u₀ = (id, e₂)` of `twoSpheres` and `E_{u₀}`), for Theorem 1.12, toward
Gromov compactness for `Z̄_{0,3}(ℙ¹, [ℙ¹])` (step 12.2 of the plan).

The ghost section `τ(c, q)` of `GWMemoir.P1CptEta` has explicit blocks in the atlas of
semi-norms at `u₀` (`p1NAtlas`):

* on a disc of the ghost sphere the cut-off is `1` (`EtaGRad`: the disc lies in
  `|σ| ≤ e^{2π(m₁ - 1)}`), and the block is the smooth function
  `p ↦ β(p) e_k*(Φ(q, c σ(y_p)) - Φ(q, 0))` (`etaDF`); on a disc of the main sphere it is `0`
  (the same formula with `σ(-e₂) = 0`);
* at the nodal point of the ghost sphere the constant is `0` and the remainder is the neck tail
  `ntTail β (m(c) - s₀) (c e^{2πs₀}) (e_k* ∘ Φ(q, ·))` of `GWMemoir.P1CptNeck`; at the nodal point
  of the main sphere both are `0`.

## Main results

* `EtaGRad`, **`exists_etaGRad`**: the depth `m₁` of the cut-off, and its existence for an atlas
  with gluing charts;
* `etaBlk`: the tuple of blocks; **`isRep_etaBlk`**: it represents `τ(c, q)` for `|c| ≤ 1`;
  **`etaBlk_mem`**: it lies in `E_{u₀}`;
* **`continuous_etaBlk`**: `(c, q) ↦ etaBlk c q` is continuous into the block space
  `H^{3,δ₀}`, `c = 0` included, for `δ₀ < 2π`; **`etaBlk_c_zero`**: its value at `c = 0` is `0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open SobAlg Neck

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}

/-! ## 1. The depth of the cut-off -/

/-- **The depth `m₁` of the cut-off**: `m₁ ≥ 2`, and the closed discs of the ghost sphere lie in
`|σ| ≤ e^{2π(m₁ - 1)}`. -/
structure EtaGRad (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (m₁ : ℝ) :
    Prop where
  two_le : 2 ≤ m₁
  disc : ∀ i, ∀ p ∈ closedDisc, ∀ y : S2,
    twoSpheres.discPt (A.center i) (A.ε i) p = Sum.inr y →
      ‖sig y‖ ≤ Real.exp (2 * Real.pi * (m₁ - 1))

lemma p1ce_discPt_inl (z : S2) (ε : ℝ) (p : ℝ × ℝ) :
    twoSpheres.discPt (Sum.inl z) ε p = Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm
      (twoSpheres.place (Sum.inl z) ε p)) :=
  congrFun (extChartAt_inl_symm (I := 𝓘(ℝ, E2)) (M := S2) (M' := S2) z) _

lemma p1ce_discPt_inr (z : S2) (ε : ℝ) (p : ℝ × ℝ) :
    twoSpheres.discPt (Sum.inr z) ε p = Sum.inr ((extChartAt 𝓘(ℝ, E2) z).symm
      (twoSpheres.place (Sum.inr z) ε p)) :=
  congrFun (extChartAt_inr_symm (I := 𝓘(ℝ, E2)) (M := S2) (M' := S2) z) _

/-- The disc points of a disc of the main sphere lie on the main sphere, those of a disc of the
ghost sphere on the ghost sphere. -/
lemma p1ce_discPt_cases (i : Fin A.nd) (p : ℝ × ℝ) :
    (∃ z w, A.center i = Sum.inl z ∧ twoSpheres.discPt (A.center i) (A.ε i) p = Sum.inl w) ∨
      ∃ z w, A.center i = Sum.inr z ∧ twoSpheres.discPt (A.center i) (A.ε i) p = Sum.inr w := by
  rcases h : A.center i with z | z
  · exact Or.inl ⟨z, _, rfl, p1ce_discPt_inl z _ p⟩
  · exact Or.inr ⟨z, _, rfl, p1ce_discPt_inr z _ p⟩

lemma p1ce_exists_node_inr : ∃ j, A.node j = Sum.inr (pt 2) :=
  A.nodal_node _ rfl _ (Sym2.mem_mk_right _ _)

/-- On the closed discs of an atlas with gluing charts the disc points avoid the nodal point
`e₂` of the ghost sphere. -/
lemma p1ce_discPt_ne (hG : GlueCharts A) (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ closedDisc)
    {y : S2} (hy : twoSpheres.discPt (A.center i) (A.ε i) p = Sum.inr y) : y ≠ pt 2 := by
  rintro rfl
  obtain ⟨j, hj⟩ := p1ce_exists_node_inr (A := A)
  exact hG.avoid i p hp j (hy.trans hj.symm)

/-- **Witness**: an atlas with gluing charts has a depth `m₁` of the cut-off. -/
theorem exists_etaGRad (hG : GlueCharts A) : ∃ m₁, EtaGRad A m₁ := by
  have hb : ∀ i, ∃ C : ℝ, ∀ p ∈ closedDisc, ∀ y : S2,
      twoSpheres.discPt (A.center i) (A.ε i) p = Sum.inr y → ‖sig y‖ ≤ C := by
    intro i
    rcases hci : A.center i with z | z
    · refine ⟨0, fun p _ y hy => ?_⟩
      rw [p1ce_discPt_inl] at hy
      exact absurd hy Sum.inl_ne_inr
    · set g : ℝ × ℝ → S2 := fun p => (extChartAt 𝓘(ℝ, E2) z).symm
        (twoSpheres.place (Sum.inr z) (A.ε i) p) with hgdef
      have hgc : Continuous g :=
        (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) z).comp_continuous
          (contDiff_place (X := twoSpheres) _ _).continuous fun p => by
            rw [S2_target]; exact mem_univ _
      have hne : ∀ p ∈ closedDisc, g p ≠ pt 2 := fun p hp =>
        p1ce_discPt_ne hG i hp (by rw [hci, p1ce_discPt_inr])
      have hcont : ContinuousOn (fun p => sig (g p)) closedDisc :=
        sig.continuousOn.comp hgc.continuousOn fun p hp => (mem_sig_source_iff _).2 (hne p hp)
      obtain ⟨C, hC⟩ := isCompact_closedDisc.exists_bound_of_continuousOn hcont
      refine ⟨C, fun p hp y hy => ?_⟩
      rw [p1ce_discPt_inr] at hy
      rw [← Sum.inr_injective hy]
      exact hC p hp
  choose C hC using hb
  set S : ℝ := ∑ i, |C i| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨max 2 (1 + Real.log (S + 1) / (2 * Real.pi)), le_max_left _ _, fun i p hp y hy => ?_⟩
  have hπ := Real.pi_pos
  have h1 : C i ≤ S + 1 := by
    have : |C i| ≤ S := Finset.single_le_sum (f := fun i => |C i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [le_abs_self (C i)]
  have h2 : S + 1 ≤
      Real.exp (2 * Real.pi * (max 2 (1 + Real.log (S + 1) / (2 * Real.pi)) - 1)) := by
    calc S + 1 = Real.exp (Real.log (S + 1)) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have h3 : 1 + Real.log (S + 1) / (2 * Real.pi) ≤
            max 2 (1 + Real.log (S + 1) / (2 * Real.pi)) := le_max_right _ _
        have h4 : Real.log (S + 1) = 2 * Real.pi * (Real.log (S + 1) / (2 * Real.pi)) := by
          field_simp
        nlinarith
  exact (hC i p hp y hy).trans (h1.trans h2)

lemma ntM_ge {m₁ : ℝ} {c : ℂ} (hc : ‖c‖ ≤ 1) : m₁ ≤ ntM m₁ c := by
  rw [ntM]
  have h := Real.log_nonpos (norm_nonneg c) hc
  have : 0 ≤ -Real.log ‖c‖ / (4 * Real.pi) := div_nonneg (by linarith) (by positivity)
  linarith

/-- **On the closed discs of the ghost sphere the cut-off is `1`.** -/
lemma etaCw_disc {β : ℝ → ℝ} (hβ : IsCutoff β) {m₁ : ℝ} (hR : EtaGRad A m₁) {c : ℂ}
    (hc : ‖c‖ ≤ 1) (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ closedDisc) {y : S2}
    (hy : twoSpheres.discPt (A.center i) (A.ε i) p = Sum.inr y) :
    etaCw β (ntM m₁ c) (sig y) = 1 := by
  have hm := ntM_ge (m₁ := m₁) hc
  have h2 := hR.two_le
  by_cases h0 : sig y = 0
  · rw [etaCw, if_pos h0]
  apply etaCw_eq_one hβ
  have hπ := Real.pi_pos
  have hl : Real.log ‖sig y‖ ≤ 2 * Real.pi * (m₁ - 1) := by
    rw [← Real.log_exp (2 * Real.pi * (m₁ - 1))]
    exact Real.log_le_log (norm_pos_iff.2 h0) (hR.disc i p hp y hy)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ## 2. The disc blocks -/

section DiscBlocks

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {β : ℝ → ℝ}

variable (A) in
/-- The point of `S²` read by the disc `i` on the ghost sphere: the disc point itself on the
ghost sphere, `-e₂` (where `σ = 0`) on the main sphere. -/
def etaHat (i : Fin A.nd) (p : ℝ × ℝ) : S2 :=
  Sum.elim (fun _ => -pt 2) id (twoSpheres.discPt (A.center i) (A.ε i) p)

lemma contMDiff_etaHat (i : Fin A.nd) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (etaHat A i) :=
  (ContMDiff.sumElim contMDiff_const contMDiff_id).comp
    (contMDiff_discPt twoSpheres_target _ _)

lemma etaHat_ne (hG : GlueCharts A) (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ closedDisc) :
    etaHat A i p ≠ pt 2 := by
  rcases p1ce_discPt_cases i p with ⟨z, w, -, hw⟩ | ⟨z, w, -, hw⟩
  · rw [etaHat, hw]; exact p1ce_pt2_ne.symm
  · rw [etaHat, hw]; exact p1ce_discPt_ne hG i hp hw

variable (A) in
/-- **The disc block function** `p ↦ β(p) e_k*(Φ(q, c σ(ŷ_p)) - Φ(q, 0))` of `τ(c, q)` on the disc
`i`, `z = (c, q)`. -/
def etaDF (Φ : P × ℂ → E2) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) (z : ℂ × P)
    (p : ℝ × ℝ) : ℝ :=
  discCut p * crd (E := E2) k (Φ (z.2, z.1 * sig (etaHat A i p)) - Φ (z.2, 0))

/-- **The disc block function is jointly smooth** in `(c, q, p)`. -/
theorem contDiff_etaDF_joint (hG : GlueCharts A) {Φ : P × ℂ → E2} (hΦ : ContDiff ℝ ∞ Φ)
    (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ fun w : (ℂ × P) × (ℝ × ℝ) => etaDF A Φ i k w.1 w.2 := by
  set U : Set (ℝ × ℝ) := {p | etaHat A i p ≠ pt 2} with hU
  have hUo : IsOpen U := isOpen_ne_fun (contMDiff_etaHat i).continuous continuous_const
  have hKU : closedDisc ⊆ U := fun p hp => etaHat_ne hG i hp
  have hsig : ∀ p ∈ U, ContDiffAt ℝ ∞ (fun p => sig (etaHat A i p)) p := fun p hp =>
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_holChart 1 (by norm_num)
      ((mem_sig_source_iff _).2 hp)).comp p
      (contMDiff_etaHat i).contMDiffAt)
  have hcrd : ContDiff ℝ ∞ fun v : E2 => crd (E := E2) k v :=
    (LinearMap.toContinuousLinearMap (crd (E := E2) k)).contDiff
  have hf : ContDiffOn ℝ ∞ (fun w : (ℂ × P) × (ℝ × ℝ) =>
      crd (E := E2) k (Φ (w.1.2, w.1.1 * sig (etaHat A i w.2)) - Φ (w.1.2, 0))) (univ ×ˢ U) := by
    intro w hw
    refine ContDiffAt.contDiffWithinAt ?_
    have h1 : ContDiffAt ℝ ∞ (fun w : (ℂ × P) × (ℝ × ℝ) => w.1.1 * sig (etaHat A i w.2)) w :=
      (contDiff_fst.comp contDiff_fst).contDiffAt.mul ((hsig w.2 hw.2).comp w contDiffAt_snd)
    have h2 : ContDiffAt ℝ ∞ (fun w : (ℂ × P) × (ℝ × ℝ) =>
        Φ (w.1.2, w.1.1 * sig (etaHat A i w.2)) - Φ (w.1.2, 0)) w :=
      (hΦ.contDiffAt.comp w ((contDiff_snd.comp contDiff_fst).contDiffAt.prodMk h1)).sub
        (hΦ.contDiffAt.comp w
          ((contDiff_snd.comp contDiff_fst).contDiffAt.prodMk contDiffAt_const))
    exact hcrd.contDiffAt.comp w h2
  have key := p1ce_contDiff_mul_of_closed (c := fun w : (ℂ × P) × (ℝ × ℝ) => discCut w.2)
    (K := univ ×ˢ closedDisc) (U := univ ×ˢ U) (contDiff_discCut.comp contDiff_snd)
    (fun w hw => discCut_eq_zero fun h => hw ⟨mem_univ _, h⟩)
    (isClosed_univ.prod isCompact_closedDisc.isClosed) (isOpen_univ.prod hUo)
    (prod_mono subset_rfl hKU) hf
  exact key

theorem contDiff_etaDF (hG : GlueCharts A) {Φ : P × ℂ → E2} (hΦ : ContDiff ℝ ∞ Φ)
    (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) (z : ℂ × P) :
    ContDiff ℝ ∞ (etaDF A Φ i k z) := by
  have h : ContDiff ℝ ∞ ((fun w : (ℂ × P) × (ℝ × ℝ) => etaDF A Φ i k w.1 w.2) ∘
      fun p : ℝ × ℝ => (z, p)) :=
    (contDiff_etaDF_joint hG hΦ i k).comp ((contDiff_const (c := z)).prodMk contDiff_id)
  exact h

lemma tsupport_etaDF (Φ : P × ℂ → E2) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2))
    (z : ℂ × P) : tsupport (etaDF A Φ i k z) ⊆ closedDisc :=
  (tsupport_mul_subset_left (f := discCut)).trans tsupport_discCut

lemma etaDF_c_zero (Φ : P × ℂ → E2) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) (q : P) :
    etaDF A Φ i k (0, q) = 0 := by
  funext p; simp [etaDF]

variable (hA : IsStdNeck A)

/-- **The disc representatives of `τ(c, q)`** in the atlas at `u₀` are the disc block functions,
for `|c| ≤ 1`. -/
theorem discRep_etaG (hβ : IsCutoff β) {Φ : P × ℂ → E2} {m₁ : ℝ} (hR : EtaGRad A m₁)
    (hG : GlueCharts A) {c : ℂ} (hc : ‖c‖ ≤ 1) (q : P) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) :
    discRep (p1NAtlas A hA) i k (etaG β Φ m₁ c q) = etaDF A Φ i k (c, q) := by
  funext p
  change discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2)
      (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p)) (p1NFold (A.center i))
      (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p))
      (etaG β Φ m₁ c q (twoSpheres.discPt (A.center i) (A.ε i) p))) =
    discCut p * crd (E := E2) k (Φ (q, c * sig (etaHat A i p)) - Φ (q, 0))
  by_cases hp0 : discCut p = 0
  · rw [hp0, zero_mul, zero_mul]
  have hp : p ∈ closedDisc := tsupport_discCut (subset_tsupport _ hp0)
  rcases p1ce_discPt_cases i p with ⟨z, w, hz, hw⟩ | ⟨z, w, hz, hw⟩
  · have e : etaHat A i p = -pt 2 := by rw [etaHat, hw]; rfl
    rw [e, nodeSa_sig_neg_pt2, mul_zero, sub_self, hw, etaG_inl, map_zero, map_zero]
  · have e : etaHat A i p = w := by rw [etaHat, hw]; rfl
    rw [e, hw, hz, etaG_inr]
    change discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2)
      (etaGv β Φ m₁ c q w)) = _
    rw [tangentCoordChange_self (mem_extChartAt_source _),
      etaGv_of_ne (p1ce_discPt_ne hG i hp hw), etaCw_disc hβ hR hc i hp hw, one_smul]

end DiscBlocks

/-! ## 3. The neck blocks -/

section NeckBlocks

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {β : ℝ → ℝ}
  (hA : IsStdNeck A)

lemma p1ce_sig_chi_symm {w : ℂ} (hw : w ≠ 0) : sig (nodeU_chart.symm w) = w⁻¹ := by
  have h2 : nodeU_chart.symm w ≠ pt 2 := fun h => hw (by
    rw [← nodeSa_chi_chi_symm w, h, p1ce_chi_pt2])
  rw [nodeSa_sig_eq_inv (nodeSa_chi_symm_ne w) h2, nodeSa_chi_chi_symm]

lemma p1ce_chi_symm_ne {w : ℂ} (hw : w ≠ 0) : nodeU_chart.symm w ≠ pt 2 := fun h => hw (by
  rw [← nodeSa_chi_chi_symm w, h, p1ce_chi_pt2])

lemma p1ce_expPolar_inv (s₀ : ℝ) (x : ℝ × ℝ) :
    (expPolar (x.1 + s₀, x.2))⁻¹ = (Real.exp (2 * Real.pi * s₀) : ℂ) *
      Complex.exp (2 * Real.pi * ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I)) := by
  rw [expPolar, ← Complex.exp_neg, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The neck representative of `τ(c, q)` at the nodal point of the ghost sphere** is the neck
tail `ntTail β (m(c) - s₀) (c e^{2πs₀}) (e_k* ∘ Φ(q, ·))`. -/
theorem neckRep_etaG_inr {Φ : P × ℂ → E2} {m₁ : ℝ} (c : ℂ) (q : P) {j : Fin A.nn}
    (hj : A.node j = Sum.inr (pt 2)) (k : Fin (Module.finrank ℝ E2)) :
    neckRep (p1NAtlas A hA) j k (etaG β Φ m₁ c q) =
      ntTail β (ntM m₁ c - A.s0 j) (c * (Real.exp (2 * Real.pi * A.s0 j) : ℂ))
        (fun w => crd (E := E2) k (Φ (q, w))) := by
  funext x
  set w := expPolar (x.1 + A.s0 j, x.2) with hwdef
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hy : twoSpheres.polar (A.hol j) (x.1 + A.s0 j, x.2) = Sum.inr (nodeU_chart.symm w) := by
    rw [NodalSurface.polar_eq, hA j, hj]
    exact nodeSec_holChartInr_symm _
  change Real.smoothTransition x.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2)
      (p1NFold (twoSpheres.polar (A.hol j) (x.1 + A.s0 j, x.2))) (p1NFold (A.node j))
      (p1NFold (twoSpheres.polar (A.hol j) (x.1 + A.s0 j, x.2)))
      (etaG β Φ m₁ c q (twoSpheres.polar (A.hol j) (x.1 + A.s0 j, x.2)))) -
      crd k (etaG β Φ m₁ c q (A.node j))) = _
  rw [hy, hj, etaG_inr, etaG_inr, etaGv_pt2, map_zero, sub_zero]
  change Real.smoothTransition x.1 * crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2)
    (pt 2 : S2) (etaGv β Φ m₁ c q (nodeU_chart.symm w))) = _
  rw [tangentCoordChange_self (mem_extChartAt_source _), etaGv_of_ne (p1ce_chi_symm_ne hw),
    p1ce_sig_chi_symm hw, etaCw_of_ne (inv_ne_zero hw), norm_inv, Real.log_inv, hwdef,
    norm_expPolar, Real.log_exp, p1ce_expPolar_inv]
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hb : -(-2 * Real.pi * (x.1 + A.s0 j)) / (2 * Real.pi) - ntM m₁ c =
      x.1 - (ntM m₁ c - A.s0 j) := by
    field_simp; ring
  rw [hb, ntTail, ntTailCut, ntE, map_smul, map_sub, smul_eq_mul, ← mul_assoc]
  simp only [mul_assoc]
  ring

/-- At the nodal point of the main sphere the neck representative of `τ(c, q)` is `0`. -/
theorem neckRep_etaG_inl {Φ : P × ℂ → E2} {m₁ : ℝ} (c : ℂ) (q : P) {j : Fin A.nn}
    (hj : A.node j = Sum.inl (pt 2)) (k : Fin (Module.finrank ℝ E2)) :
    neckRep (p1NAtlas A hA) j k (etaG β Φ m₁ c q) = 0 := by
  funext x
  have hy : twoSpheres.polar (A.hol j) (x.1 + A.s0 j, x.2) =
      Sum.inl (nodeU_chart.symm (expPolar (x.1 + A.s0 j, x.2))) := by
    rw [NodalSurface.polar_eq, hA j, hj]
    exact nodeSec_holChartInl_symm _
  change Real.smoothTransition x.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2)
      (p1NFold (twoSpheres.polar (A.hol j) (x.1 + A.s0 j, x.2))) (p1NFold (A.node j))
      (p1NFold (twoSpheres.polar (A.hol j) (x.1 + A.s0 j, x.2)))
      (etaG β Φ m₁ c q (twoSpheres.polar (A.hol j) (x.1 + A.s0 j, x.2)))) -
      crd k (etaG β Φ m₁ c q (A.node j))) = 0
  rw [hy, hj, etaG_inl, etaG_inl, map_zero, map_zero, sub_zero, mul_zero]

end NeckBlocks

/-! ## 4. The tuple of blocks -/

section Tuple

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {β : ℝ → ℝ}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

lemma contDiff_crdΦ {Φ : P × ℂ → E2} (hΦ : ContDiff ℝ ∞ Φ) (k : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ fun z : P × ℂ => crd (E := E2) k (Φ z) :=
  (LinearMap.toContinuousLinearMap (crd (E := E2) k)).contDiff.comp hΦ

open Classical in
/-- **The tuple of blocks of `τ(c, q)`**: the disc blocks `etaDF`, and at the nodal point of the
ghost sphere the constant `0` with the neck tail. -/
def etaBlk (hG : GlueCharts A) (hβ : IsCutoff β) {Φ : P × ℂ → E2} (hΦ : ContDiff ℝ ∞ Φ)
    (m₁ : ℝ) (c : ℂ) (q : P) : (blocks A δ h0 hmono) 0 :=
  (fun ik => toHdisc (contDiff_etaDF hG hΦ ik.1 ik.2 (c, q)) (tsupport_etaDF Φ ik.1 ik.2 (c, q))
      (3 + 0) (Neck.δ_nonneg δ h0 hmono 0),
    fun jk => (0, if A.node jk.1 = Sum.inr (pt 2) then
      ntTailH (Neck.δ_nonneg δ h0 hmono 0) hβ (contDiff_slice (contDiff_crdΦ hΦ jk.2) q)
        (ntM m₁ c - A.s0 jk.1) (c * (Real.exp (2 * Real.pi * A.s0 jk.1) : ℂ)) else 0))

variable {δ h0 hmono}

lemma etaBlk_neck_fst (hG : GlueCharts A) (hβ : IsCutoff β) {Φ : P × ℂ → E2}
    (hΦ : ContDiff ℝ ∞ Φ) (m₁ : ℝ) (c : ℂ) (q : P) (j : Fin A.nn)
    (k : Fin (Module.finrank ℝ E2)) : ((etaBlk δ h0 hmono hG hβ hΦ m₁ c q).2 (j, k)).1 = 0 := rfl

lemma etaBlk_neck_inl (hG : GlueCharts A) (hβ : IsCutoff β) {Φ : P × ℂ → E2}
    (hΦ : ContDiff ℝ ∞ Φ) (m₁ : ℝ) (c : ℂ) (q : P) {j : Fin A.nn}
    (hj : A.node j = Sum.inl (pt 2)) (k : Fin (Module.finrank ℝ E2)) :
    ((etaBlk δ h0 hmono hG hβ hΦ m₁ c q).2 (j, k)).2 = 0 :=
  if_neg (by rw [hj]; exact Sum.inl_ne_inr)

lemma etaBlk_neck_inr (hG : GlueCharts A) (hβ : IsCutoff β) {Φ : P × ℂ → E2}
    (hΦ : ContDiff ℝ ∞ Φ) (m₁ : ℝ) (c : ℂ) (q : P) {j : Fin A.nn}
    (hj : A.node j = Sum.inr (pt 2)) (k : Fin (Module.finrank ℝ E2)) :
    ((etaBlk δ h0 hmono hG hβ hΦ m₁ c q).2 (j, k)).2 =
      ntTailH (Neck.δ_nonneg δ h0 hmono 0) hβ (contDiff_slice (contDiff_crdΦ hΦ k) q)
        (ntM m₁ c - A.s0 j) (c * (Real.exp (2 * Real.pi * A.s0 j) : ℂ)) :=
  if_pos hj

/-- **`etaBlk c q` represents `τ(c, q)`** in the atlas at `u₀`, for `|c| ≤ 1`. -/
theorem isRep_etaBlk (hG : GlueCharts A) (hβ : IsCutoff β) {Φ : P × ℂ → E2}
    (hΦ : ContDiff ℝ ∞ Φ) {m₁ : ℝ} (hR : EtaGRad A m₁) {c : ℂ} (hc : ‖c‖ ≤ 1) (q : P) :
    IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) (etaG β Φ m₁ c q)
      (etaBlk δ h0 hmono hG hβ hΦ m₁ c q) := by
  refine ⟨fun i k => ?_, fun j k => ⟨?_, ?_⟩⟩
  · rw [discRep_etaG hA hβ hR hG hc q i k]
    exact val_toHdisc (contDiff_etaDF hG hΦ i k (c, q)) (tsupport_etaDF Φ i k (c, q)) (3 + 0)
      (Neck.δ_nonneg δ h0 hmono 0)
  · change (0 : ℝ) = crd k (etaG β Φ m₁ c q (A.node j))
    rw [etaG_nodal (p1n_node_nodal j), map_zero]
  · rcases A.node_cases j with hj | hj
    · rw [neckRep_etaG_inl hA c q hj k]
      have e : (neckBlock (A := p1NAtlas A hA) (etaBlk δ h0 hmono hG hβ hΦ m₁ c q) j k).2 = 0 :=
        etaBlk_neck_inl hG hβ hΦ m₁ c q hj k
      rw [e]
      exact val_zero_ae
    · rw [neckRep_etaG_inr hA c q hj k]
      have e : (neckBlock (A := p1NAtlas A hA) (etaBlk δ h0 hmono hG hβ hΦ m₁ c q) j k).2 =
          ntTailH (Neck.δ_nonneg δ h0 hmono 0) hβ (contDiff_slice (contDiff_crdΦ hΦ k) q)
            (ntM m₁ c - A.s0 j) (c * (Real.exp (2 * Real.pi * A.s0 j) : ℂ)) :=
        etaBlk_neck_inr hG hβ hΦ m₁ c q hj k
      rw [e]
      exact val_toH_ae _ _

/-- **`etaBlk c q` lies in `E_{u₀}`**, for `|c| ≤ 1`. -/
theorem etaBlk_mem (hG : GlueCharts A) (hβ : IsCutoff β) {Φ : P × ℂ → E2}
    (hΦ : ContDiff ℝ ∞ Φ) {m₁ : ℝ} (hR : EtaGRad A m₁) {c : ℂ} (hc : ‖c‖ ≤ 1) (q : P) :
    etaBlk δ h0 hmono hG hβ hΦ m₁ c q ∈ p1NEu hA δ h0 hmono :=
  (mem_p1NEu_iff hA δ h0 hmono).2 ⟨etaG β Φ m₁ c q, isContSection_etaG hβ hΦ.continuous,
    isMatchingSection_etaG, isRep_etaBlk hA hG hβ hΦ hR hc q, etaG_sigma⟩

lemma toHdisc_eq_zero {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hFK : tsupport F ⊆ closedDisc)
    (k : ℕ) {d : ℝ} (hd : 0 ≤ d) (h : F = 0) : toHdisc hF hFK k hd = 0 := by
  subst h
  apply valCLM_injective
  rw [map_zero]
  refine Lp.ext ?_
  filter_upwards [val_toHdisc hF hFK k hd, Lp.coeFn_zero ℝ 2 cyl] with x h1 h2
  rw [h2]
  change H.val (toHdisc hF hFK k hd) x = _
  rw [h1]

/-- **At `c = 0` the tuple is `0`.** -/
theorem etaBlk_c_zero (hG : GlueCharts A) (hβ : IsCutoff β) {Φ : P × ℂ → E2}
    (hΦ : ContDiff ℝ ∞ Φ) (m₁ : ℝ) (q : P) : etaBlk δ h0 hmono hG hβ hΦ m₁ 0 q = 0 := by
  refine Prod.ext (funext fun ik => ?_) (funext fun jk => ?_)
  · exact toHdisc_eq_zero (contDiff_etaDF hG hΦ ik.1 ik.2 (0, q))
      (tsupport_etaDF Φ ik.1 ik.2 (0, q)) _ _ (etaDF_c_zero Φ ik.1 ik.2 q)
  · refine Prod.ext rfl ?_
    rcases A.node_cases jk.1 with hj | hj
    · exact etaBlk_neck_inl hG hβ hΦ m₁ 0 q (j := jk.1) hj jk.2
    · refine (etaBlk_neck_inr hG hβ hΦ m₁ 0 q (j := jk.1) hj jk.2).trans ?_
      rw [zero_mul]
      exact ntTailH_zero _ hβ _ _

lemma ntM_shift {m₁ s₀ : ℝ} {c : ℂ} (hc : c ≠ 0) :
    ntM m₁ c - s₀ = ntM (m₁ - s₀ / 2) (c * (Real.exp (2 * Real.pi * s₀) : ℂ)) := by
  rw [ntM, ntM, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Real.log_mul (norm_ne_zero_iff.2 hc) (Real.exp_pos _).ne',
    Real.log_exp]
  have hπ := Real.pi_pos
  field_simp
  ring

/-- **The tuple of blocks is continuous** in `(c, q)`, `c = 0` included, for `δ₀ < 2π`. -/
theorem continuous_etaBlk [FiniteDimensional ℝ P] (hG : GlueCharts A) (hβ : IsCutoff β)
    {Φ : P × ℂ → E2} (hΦ : ContDiff ℝ ∞ Φ) (m₁ : ℝ) (hδ : δ 0 < 2 * Real.pi) :
    Continuous fun z : ℂ × P => etaBlk δ h0 hmono hG hβ hΦ m₁ z.1 z.2 := by
  refine continuous_blocks_iff.2 ⟨fun i k => ?_, fun j k => ?_⟩
  · refine continuous_iff_continuousAt.2 fun z₀ => ?_
    exact continuousAt_toHdisc_param (Neck.δ_nonneg δ h0 hmono 0)
      (F := fun z => etaDF A Φ i k z) (fun z => contDiff_etaDF hG hΦ i k z)
      (fun z => tsupport_etaDF Φ i k z) (U := univ) univ_mem
      fun a b _ => (continuous_pD_slice (contDiff_etaDF_joint hG hΦ i k) a b).continuousOn
  · have e0 : (fun z : ℂ × P => neckBlock (etaBlk δ h0 hmono hG hβ hΦ m₁ z.1 z.2) j k) =
        fun z => ((0 : ℝ), ((etaBlk δ h0 hmono hG hβ hΦ m₁ z.1 z.2).2 (j, k)).2) := rfl
    rw [e0]
    refine continuous_const.prodMk ?_
    rcases A.node_cases j with hj | hj
    · have e1 : (fun z : ℂ × P => ((etaBlk δ h0 hmono hG hβ hΦ m₁ z.1 z.2).2 (j, k)).2) =
          fun _ => 0 := funext fun z => etaBlk_neck_inl hG hβ hΦ m₁ z.1 z.2 hj k
      rw [e1]
      exact continuous_const
    · set e : ℂ := (Real.exp (2 * Real.pi * A.s0 j) : ℂ)
      have hN := nt_cutoff_reading_continuous hβ (Neck.δ_nonneg δ h0 hmono 0) hδ
        (contDiff_crdΦ hΦ k) (m₁ - A.s0 j / 2)
      have hc : Continuous fun z : ℂ × P => (z.1 * e, z.2) :=
        (continuous_fst.mul continuous_const).prodMk continuous_snd
      refine (hN.comp hc).congr fun z => ?_
      rw [etaBlk_neck_inr hG hβ hΦ m₁ z.1 z.2 hj k]
      change ntTailH _ hβ (contDiff_slice (contDiff_crdΦ hΦ k) z.2)
          (ntM (m₁ - A.s0 j / 2) (z.1 * e)) (z.1 * e) =
        ntTailH _ hβ (contDiff_slice (contDiff_crdΦ hΦ k) z.2) (ntM m₁ z.1 - A.s0 j) (z.1 * e)
      by_cases hz : z.1 = 0
      · rw [hz, zero_mul, ntTailH_zero, ntTailH_zero]
      · rw [ntM_shift hz]

end Tuple

end GWMemoir
