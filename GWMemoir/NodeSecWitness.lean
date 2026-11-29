import GWMemoir.NodeSecUnif

/-!
# A witness for the slice of non-constant sections

A concrete `NodeSecData` on `E = ℝ²` (`ω₀ = dx ∧ dy`): the standard cut-off, the centre `q = 0`,
one function `g` (`N = 1`), a bump on the first sphere in the coordinate `z = χ` of the node,
`g = ψ(|z|²)` with `ψ(r) = χ_∞(4r - 1) χ_∞(3 - r)` (`χ_∞` the smooth transition), and
`v = e₀`.  `g` vanishes on `|z| ≤ e^{-2π}` (the disc `D_x`) and near `-e₂`, and `g = 1` at
`z = 1`.

* `nodeSecWitness`: the data; `nodeSec_witness_g_one`: `g(χ⁻¹(1)) = 1`.
* **`memoir_polyfold_structure_nodeSec_E2`**: for this data, the section `η_{(0, e₀)}` is not
  constant and lies in `K` for every `a ∈ B_{1/2}`; the glued maps over `a = 0` (on
  `twoSpheres`) and over `a = 1/4` (on `S_{1/4}`) are not constant; and the polyfold structure
  of `memoir_polyfold_structure_nodeSec` holds on the category, for every `k` and `δ₀ < 2π`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck

/-! ## 1. The bump on the first sphere -/

/-- The profile `ψ(r) = χ_∞(4r - 1) χ_∞(3 - r)`: zero for `r ≤ 1/4` and for `r ≥ 3`. -/
def nodeSecPsi (r : ℝ) : ℝ := Real.smoothTransition (4 * r - 1) * Real.smoothTransition (3 - r)

lemma nodeSec_contDiff_psi : ContDiff ℝ ∞ nodeSecPsi :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma nodeSecPsi_zero_of_le {r : ℝ} (h : r ≤ 1 / 4) : nodeSecPsi r = 0 := by
  rw [nodeSecPsi, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

lemma nodeSecPsi_zero_of_ge {r : ℝ} (h : 3 ≤ r) : nodeSecPsi r = 0 := by
  rw [nodeSecPsi, Real.smoothTransition.zero_of_nonpos (by linarith : 3 - r ≤ 0), mul_zero]

lemma nodeSecPsi_one : nodeSecPsi 1 = 1 := by
  rw [nodeSecPsi, Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num), one_mul]

open scoped Classical in
/-- The bump on the first sphere: `ψ(|χ(y)|²)`, and `0` at `-e₂`. -/
def nodeSecBump1 (y : S2) : ℝ := if y = -pt 2 then 0 else nodeSecPsi (‖nodeU_chart y‖ ^ 2)

lemma nodeSecBump1_chi (w : ℂ) : nodeSecBump1 (nodeU_chart.symm w) = nodeSecPsi (‖w‖ ^ 2) := by
  rw [nodeSecBump1, if_neg (nodeSa_chi_symm_ne w), nodeSa_chi_chi_symm]

lemma nodeSec_contMDiff_bump1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ nodeSecBump1 := by
  refine nodeSec_contMDiff_of_charts ?_ ?_
  · have : nodeSecBump1 ∘ nodeU_chart.symm = fun w : ℂ => nodeSecPsi (‖w‖ ^ 2) :=
      funext nodeSecBump1_chi
    rw [this]
    exact nodeSec_contDiff_psi.comp (contDiff_norm_sq ℝ)
  · rw [contDiff_iff_contDiffAt]
    intro ζ
    by_cases hζ : ζ = 0
    · subst hζ
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with ζ hζ
      rw [mem_ball_zero_iff] at hζ
      simp only [Function.comp_apply]
      by_cases h0 : ζ = 0
      · subst h0; simp [nodeSecBump1, nodeSa_sig_symm_zero]
      · rw [← nodeSa_chi_symm_inv h0, nodeSecBump1_chi]
        refine nodeSecPsi_zero_of_ge ?_
        have hp : 0 < ‖ζ‖ := norm_pos_iff.2 h0
        rw [norm_inv, inv_pow]
        rw [le_inv_comm₀ (by norm_num) (by positivity)]
        nlinarith
    · have hs : ContDiffAt ℝ ∞ (fun ζ : ℂ => nodeSecPsi (‖ζ⁻¹‖ ^ 2)) ζ :=
        nodeSec_contDiff_psi.contDiffAt.comp ζ
          ((contDiff_norm_sq ℝ).contDiffAt.comp ζ (contDiffAt_inv ℝ hζ))
      refine hs.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hζ] with ζ' hζ'
      simp only [Function.comp_apply, ← nodeSa_chi_symm_inv hζ', nodeSecBump1_chi]

/-- The bump on `S = S² ⊔ S²`: on the first sphere, zero on the second. -/
def nodeSecBump : twoSpheres.S → ℝ := Sum.elim nodeSecBump1 fun _ => 0

lemma nodeSecBump_smooth : NodeSecSmooth (E := ℝ) nodeSecBump :=
  ⟨nodeSec_contMDiff_bump1, contMDiff_const⟩

lemma nodeSecBump_core (z : twoSpheres.S) (hz : z ∉ nodeGoodCore) : nodeSecBump z = 0 := by
  rcases z with y | y
  · have hD : (Sum.inl y : S22) ∈ nodeU_stdDisks.Dx := by
      by_contra h
      exact hz ⟨h, nodeSa_inl_not_mem_Dy y⟩
    obtain ⟨hy, hle⟩ := (nodeSa_mem_Dx y).1 hD
    change nodeSecBump1 y = 0
    rw [nodeSecBump1, if_neg hy]
    refine nodeSecPsi_zero_of_le ?_
    have h1 : Real.exp (-2 * Real.pi) < 1 / 2 := by
      have := Real.add_one_le_exp (-2 * Real.pi)
      have h3 := Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos] : -2 * Real.pi < 0)
      have h4 : Real.exp (-2 * Real.pi) ≤ Real.exp (-2) :=
        Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
      have h5 : Real.exp (-2) < 1 / 2 := by
        have := Real.exp_one_gt_d9
        rw [show (-2 : ℝ) = -(1 + 1) by norm_num, Real.exp_neg, Real.exp_add]
        rw [inv_lt_comm₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have h0 := norm_nonneg (nodeU_chart y)
    nlinarith
  · rfl

lemma nodeSecBump_ne_zero : nodeSecBump ≠ 0 := by
  intro h
  have := congrFun h (Sum.inl (nodeU_chart.symm 1))
  change nodeSecBump1 (nodeU_chart.symm 1) = 0 at this
  rw [nodeSecBump1_chi, norm_one, one_pow, nodeSecPsi_one] at this
  exact one_ne_zero this

/-! ## 2. The data -/

/-- `e₀ ∈ ℝ²`. -/
abbrev nodeSecE0 : E2 := EuclideanSpace.single 0 1

lemma nodeSecE0_ne : nodeSecE0 ≠ 0 := by
  intro h
  have := congrFun (congrArg (⇑) h) 0
  simp at this

/-- **The witness data**: standard cut-off, `q = 0`, `N = 1`, `g₁ = nodeSecBump`, `v = e₀`. -/
def nodeSecWitness : NodeSecData E2 where
  β := stdCutoff
  hβ := isCutoff_stdCutoff
  q := 0
  N := 1
  g _ := nodeSecBump
  smooth _ := nodeSecBump_smooth
  core _ := nodeSecBump_core
  indep := linearIndependent_unique_iff.2 nodeSecBump_ne_zero
  v := nodeSecE0
  hv := nodeSecE0_ne

/-- `θ = e₀ ∈ ℝ¹`. -/
abbrev nodeSecTheta : EuclideanSpace ℝ (Fin nodeSecWitness.N) :=
  (EuclideanSpace.single (0 : Fin 1) 1 : EuclideanSpace ℝ (Fin 1))

lemma nodeSecTheta_ne : nodeSecTheta ≠ 0 := by
  intro h
  have : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) (0 : Fin 1) =
      (0 : EuclideanSpace ℝ (Fin 1)) (0 : Fin 1) := congrFun (congrArg (⇑) h) (0 : Fin 1)
  simp at this

lemma nodeSec_mem_core_one : (Sum.inl (nodeU_chart.symm 1) : S22) ∈ nodeGoodCore := by
  refine ⟨fun h => ?_, nodeSa_inl_not_mem_Dy _⟩
  obtain ⟨-, hle⟩ := (nodeSa_mem_Dx _).1 h
  rw [nodeSa_chi_chi_symm, norm_one] at hle
  exact absurd hle (not_le.2 (Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])))

lemma nodeSec_witness_eta_one :
    nodeSecWitness.eta (0, nodeSecTheta) (Sum.inl (nodeU_chart.symm 1)) = nodeSecE0 := by
  change (0 : E2) + (∑ i : Fin 1, (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :
    EuclideanSpace ℝ (Fin 1)) i * nodeSecBump1 (nodeU_chart.symm 1)) • nodeSecE0 = _
  rw [nodeSecBump1_chi, norm_one, one_pow, nodeSecPsi_one]
  simp

lemma nodeSec_witness_eta_neg :
    nodeSecWitness.eta (0, nodeSecTheta) (Sum.inl (-pt 2)) = 0 := by
  change (0 : E2) + (∑ i, nodeSecTheta i * nodeSecBump1 (-pt 2)) • nodeSecE0 = _
  simp [nodeSecBump1]

/-! ## 3. The witness -/

/-- **Witness on `Q = ℝ²`** with `ω₀ = dx ∧ dy`, for every `k` and `δ₀ < 2π`: the section
`η = η_{(0, e₀)}` of `nodeSecWitness` is not constant and `(a, η) ∈ K` for every `a ∈ B_{1/2}`;
the glued map over `a = 0` (on `twoSpheres`) and the glued map over `a = 1/4` (on `S_{1/4}`,
through `Ψ_{1/4}` on the core) are not constant; and `memoir_polyfold_structure_nodeSec`
holds on the category of the glued maps of the slice. -/
theorem memoir_polyfold_structure_nodeSec_E2 (k : ℕ) {δ : ℝ} (hδ : δ < 2 * Real.pi) :
    (∃ z z', nodeSecWitness.eta (0, nodeSecTheta) z ≠ nodeSecWitness.eta (0, nodeSecTheta) z') ∧
    (∀ a : nodeGoodBall,
      ((a : ℂ), nodeSecWitness.eta (0, nodeSecTheta)) ∈ nodeU_K nodeU_stdDisks stdCutoff) ∧
    (nodeSecObj omE2 k hδ nodeSecWitness nodeGoodBall0 (0, nodeSecTheta)).dom = twoSpheres ∧
    (∃ z z', nodeU_glued0 (Equiv.refl E2) 0 (nodeSecWitness.eta (0, nodeSecTheta)) z ≠
      nodeU_glued0 (Equiv.refl E2) 0 (nodeSecWitness.eta (0, nodeSecTheta)) z') ∧
    (∃ (_ : (1 / 4 : ℂ) ≠ 0) (_ : ‖(1 / 4 : ℂ)‖ < 1 / 2) (z z' : nodeU_Core nodeU_stdDisks),
      nodeSec_u stdCutoff (1 / 4) 0 (nodeSecWitness.eta (0, nodeSecTheta))
          (nodeSa_Psi (1 / 4) (Sum.inl z)) ≠
        nodeSec_u stdCutoff (1 / 4) 0 (nodeSecWitness.eta (0, nodeSecTheta))
          (nodeSa_Psi (1 / 4) (Sum.inl z'))) ∧
    ∃ (hm : @TopologicalSpace.MetrizableSpace (nodeSecCat omE2 k hδ nodeSecWitness).OrbitSpace
        ((basicOf (nodeSecU omE2 k hδ nodeSecWitness) (nodeSecT omE2 k hδ nodeSecWitness)).natTop
          (nodeSecU_hasClassUniformizers omE2 k hδ nodeSecWitness))),
      (basicOf (nodeSecU omE2 k hδ nodeSecWitness) (nodeSecT omE2 k hδ nodeSecWitness)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
        Nonempty (PolyfoldClass ((basicOf (nodeSecU omE2 k hδ nodeSecWitness)
          (nodeSecT omE2 k hδ nodeSecWitness)).toGCTOfMetrizable
            (nodeSecU_hasClassUniformizers omE2 k hδ nodeSecWitness)
              hm).toGroupoidStr.OrbitSpace) := by
  have hne : nodeSecWitness.eta (0, nodeSecTheta) (Sum.inl (nodeU_chart.symm 1)) ≠
      nodeSecWitness.eta (0, nodeSecTheta) (Sum.inl (-pt 2)) := by
    rw [nodeSec_witness_eta_one, nodeSec_witness_eta_neg]; exact nodeSecE0_ne
  have ha : ‖(1 / 4 : ℂ)‖ < 1 / 2 := by
    rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num
  have ha0 : (1 / 4 : ℂ) ≠ 0 := by norm_num
  refine ⟨⟨_, _, hne⟩, fun a => NodeSecData.eta_mem_K (nodeGood_norm_lt a) _,
    nodeSecObj_dom _ _ |>.trans (nodeGoodDom_zero rfl),
    ⟨Sum.inl (nodeU_chart.symm 1), Sum.inl (-pt 2), ?_⟩,
    ⟨ha0, ha, ⟨_, nodeSec_mem_core_one⟩, ⟨_, nodeGood_mem_core⟩, ?_⟩,
    memoir_polyfold_structure_nodeSec omE2 k hδ nodeSecWitness⟩
  · rw [nodeSec_glued0_eq]
    simpa using hne
  · rw [nodeSec_u_Psi isCutoff_stdCutoff ha0 ha, nodeSec_u_Psi isCutoff_stdCutoff ha0 ha]
    change (0 : E2) + _ ≠ (0 : E2) + _
    simpa using hne

end GWMemoir
