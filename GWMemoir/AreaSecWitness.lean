import GWMemoir.AreaSecUnif
import GWMemoir.NodeSecWitness

/-!
# A witness for the slice of vector-valued sections, with images not on a line

A concrete `AreaSecData` on `E = ℝ²` with `ω₀ = dx ∧ dy` (`omE2`, constant coefficients): the
standard cut-off, the centre `q = 0` and two sections (`N = 2`) on the first sphere, in the node
coordinate `z = χ`,
`g₁ = ψ(|z|²) e₀` (`nodeSecBump`) and `g₂ = ψ(|z|²/4) e₁` (`areaBumpB`),
with `ψ(r) = χ_∞(4r - 1) χ_∞(3 - r)`.  Both vanish on the disc `D_x` and near `-e₂`.  At
`z = 1`, `z = 2` and at `-e₂` the section `η = g₁ + g₂` takes the values `e₀`, `e₁` and `0`, so
the glued maps are **not contained in any line** of `ℝ²`; their area vanishes
(`area_eq_zero_of_isConstant`).

* **`memoir_polyfold_structure_areaSec_E2`**: for this data, `(a, η) ∈ K` for every
  `a ∈ B_{1/2}`; the glued maps over `a = 0` (on `twoSpheres`) and over `a = 1/4` (on `S_{1/4}`,
  through `Ψ_{1/4}` on the core) are not contained in a line and have zero area on every
  component; and the polyfold structure of `memoir_polyfold_structure_areaSec` holds on the
  category, for every `k` and `δ₀ < 2π`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck

/-! ## 1. The second bump on the first sphere -/

/-- The profile `ψ(r/4)`: zero for `r ≤ 1` and for `r ≥ 12`. -/
def areaPsi4 (r : ℝ) : ℝ := nodeSecPsi (r / 4)

open scoped Classical in
/-- The second bump on the first sphere: `ψ(|χ(y)|²/4)`, and `0` at `-e₂`. -/
def areaBump2 (y : S2) : ℝ := if y = -pt 2 then 0 else areaPsi4 (‖nodeU_chart y‖ ^ 2)

lemma areaBump2_chi (w : ℂ) : areaBump2 (nodeU_chart.symm w) = areaPsi4 (‖w‖ ^ 2) := by
  rw [areaBump2, if_neg (nodeSa_chi_symm_ne w), nodeSa_chi_chi_symm]

lemma contMDiff_areaBump2 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ areaBump2 := by
  have hψ : ContDiff ℝ ∞ areaPsi4 := nodeSec_contDiff_psi.comp (by fun_prop)
  refine nodeSec_contMDiff_of_charts ?_ ?_
  · have : areaBump2 ∘ nodeU_chart.symm = fun w : ℂ => areaPsi4 (‖w‖ ^ 2) :=
      funext areaBump2_chi
    rw [this]
    exact hψ.comp (contDiff_norm_sq ℝ)
  · rw [contDiff_iff_contDiffAt]
    intro ζ
    by_cases hζ : ζ = 0
    · subst hζ
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with ζ hζ
      rw [mem_ball_zero_iff] at hζ
      simp only [Function.comp_apply]
      by_cases h0 : ζ = 0
      · subst h0; simp [areaBump2, nodeSa_sig_symm_zero]
      · rw [← nodeSa_chi_symm_inv h0, areaBump2_chi, areaPsi4]
        refine nodeSecPsi_zero_of_ge ?_
        have hp : 0 < ‖ζ‖ := norm_pos_iff.2 h0
        rw [norm_inv, inv_pow, le_div_iff₀ (by norm_num)]
        rw [le_inv_comm₀ (by norm_num) (by positivity)]
        nlinarith
    · have hs : ContDiffAt ℝ ∞ (fun ζ : ℂ => areaPsi4 (‖ζ⁻¹‖ ^ 2)) ζ :=
        hψ.contDiffAt.comp ζ ((contDiff_norm_sq ℝ).contDiffAt.comp ζ (contDiffAt_inv ℝ hζ))
      refine hs.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hζ] with ζ' hζ'
      simp only [Function.comp_apply, ← nodeSa_chi_symm_inv hζ', areaBump2_chi]

/-- The second bump on `S = S² ⊔ S²`: on the first sphere, zero on the second. -/
def areaBumpB : twoSpheres.S → ℝ := Sum.elim areaBump2 fun _ => 0

lemma areaBumpB_smooth : NodeSecSmooth (E := ℝ) areaBumpB :=
  ⟨contMDiff_areaBump2, contMDiff_const⟩

lemma areaBumpB_core (z : twoSpheres.S) (hz : z ∉ nodeGoodCore) : areaBumpB z = 0 := by
  rcases z with y | y
  · have hD : (Sum.inl y : S22) ∈ nodeU_stdDisks.Dx := by
      by_contra h
      exact hz ⟨h, nodeSa_inl_not_mem_Dy y⟩
    obtain ⟨hy, hle⟩ := (nodeSa_mem_Dx y).1 hD
    change areaBump2 y = 0
    rw [areaBump2, if_neg hy, areaPsi4]
    refine nodeSecPsi_zero_of_le ?_
    have h1 : Real.exp (-2 * Real.pi) < 1 :=
      Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])
    have h0 := norm_nonneg (nodeU_chart y)
    have : ‖nodeU_chart y‖ ≤ 1 := by linarith
    nlinarith
  · rfl

/-! ## 2. The data -/

/-- The two sections `g₁ = ψ(|z|²) e₀`, `g₂ = ψ(|z|²/4) e₁`. -/
def areaG : Fin 2 → twoSpheres.S → E2 :=
  ![fun z => nodeSecBump z • areaE 0, fun z => areaBumpB z • areaE 1]

lemma areaG_smooth (i : Fin 2) : NodeSecSmooth (areaG i) := by
  fin_cases i
  · exact ⟨nodeSecBump_smooth.1.smul contMDiff_const, nodeSecBump_smooth.2.smul contMDiff_const⟩
  · exact ⟨areaBumpB_smooth.1.smul contMDiff_const, areaBumpB_smooth.2.smul contMDiff_const⟩

lemma areaG_core (i : Fin 2) (z : twoSpheres.S) (hz : z ∉ nodeGoodCore) : areaG i z = 0 := by
  fin_cases i
  · simp [areaG, nodeSecBump_core z hz]
  · simp [areaG, areaBumpB_core z hz]

/-- The point `χ⁻¹(1)` of the first sphere: `g₁ = e₀`, `g₂ = 0`. -/
abbrev areaZ1 : twoSpheres.S := Sum.inl (nodeU_chart.symm 1)
/-- The point `χ⁻¹(2)` of the first sphere: `g₁ = 0`, `g₂ = e₁`. -/
abbrev areaZ2 : twoSpheres.S := Sum.inl (nodeU_chart.symm 2)
/-- The point `-e₂` of the first sphere: `g₁ = g₂ = 0`. -/
abbrev areaZ3 : twoSpheres.S := Sum.inl (-pt 2)

lemma nodeSecBump_Z1 : nodeSecBump areaZ1 = 1 := by
  change nodeSecBump1 (nodeU_chart.symm 1) = 1
  rw [nodeSecBump1_chi, norm_one, one_pow, nodeSecPsi_one]

lemma areaBumpB_Z1 : areaBumpB areaZ1 = 0 := by
  change areaBump2 (nodeU_chart.symm 1) = 0
  rw [areaBump2_chi, norm_one, one_pow, areaPsi4]
  exact nodeSecPsi_zero_of_le (by norm_num)

lemma nodeSecBump_Z2 : nodeSecBump areaZ2 = 0 := by
  change nodeSecBump1 (nodeU_chart.symm 2) = 0
  rw [nodeSecBump1_chi, Complex.norm_ofNat]
  exact nodeSecPsi_zero_of_ge (by norm_num)

lemma areaBumpB_Z2 : areaBumpB areaZ2 = 1 := by
  change areaBump2 (nodeU_chart.symm 2) = 1
  rw [areaBump2_chi, Complex.norm_ofNat, areaPsi4, show ((2 : ℝ) ^ 2 / 4) = 1 by norm_num,
    nodeSecPsi_one]

lemma nodeSecBump_Z3 : nodeSecBump areaZ3 = 0 := by
  change nodeSecBump1 (-pt 2) = 0
  simp [nodeSecBump1]

lemma areaBumpB_Z3 : areaBumpB areaZ3 = 0 := by
  change areaBump2 (-pt 2) = 0
  simp [areaBump2]

lemma areaE_ne (i : Fin 2) : areaE i ≠ 0 := by
  intro h
  have := congrFun (congrArg (⇑) h) i
  simp at this

lemma areaG_indep : LinearIndependent ℝ areaG := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have h1 := congrFun hst areaZ1
  have h2 := congrFun hst areaZ2
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, nodeSecBump_Z1, areaBumpB_Z1,
    nodeSecBump_Z2, areaBumpB_Z2, one_smul, zero_smul, smul_zero, add_zero, zero_add] at h1 h2
  exact ⟨(smul_eq_zero.1 h1).resolve_right (areaE_ne 0),
    (smul_eq_zero.1 h2).resolve_right (areaE_ne 1)⟩

/-- **The witness data**: standard cut-off, `q = 0`, `N = 2`, `g = (g₁, g₂)`. -/
def areaWitness : AreaSecData E2 where
  β := stdCutoff
  hβ := isCutoff_stdCutoff
  q := 0
  N := 2
  g := areaG
  smooth := areaG_smooth
  core := areaG_core
  indep := areaG_indep

/-- `θ = (1, 1) ∈ ℝ²`. -/
abbrev areaTheta : EuclideanSpace ℝ (Fin areaWitness.N) :=
  (EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) 1 :
    EuclideanSpace ℝ (Fin 2))

/-- The form `ω₀ = dx ∧ dy` as a form with constant coefficients. -/
abbrev areaOmE2 : ConstSymp E2 := ⟨omE2, omE2_isConstant⟩

lemma areaWitness_eta (z : twoSpheres.S) :
    areaWitness.eta (0, areaTheta) z = nodeSecBump z • areaE 0 + areaBumpB z • areaE 1 := by
  change (0 : E2) + ∑ i : Fin 2, (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) i • areaG i z = _
  simp [Fin.sum_univ_two, areaG]

lemma areaWitness_eta_Z1 : areaWitness.eta (0, areaTheta) areaZ1 = areaE 0 := by
  rw [areaWitness_eta, nodeSecBump_Z1, areaBumpB_Z1]; simp

lemma areaWitness_eta_Z2 : areaWitness.eta (0, areaTheta) areaZ2 = areaE 1 := by
  rw [areaWitness_eta, nodeSecBump_Z2, areaBumpB_Z2]; simp

lemma areaWitness_eta_Z3 : areaWitness.eta (0, areaTheta) areaZ3 = 0 := by
  rw [areaWitness_eta, nodeSecBump_Z3, areaBumpB_Z3]; simp

/-- A map taking the values `c + e₀`, `c + e₁` and `c` is not contained in any line of `ℝ²`. -/
lemma area_not_on_line {X : Type*} {f : X → E2} {c : E2} {z₁ z₂ z₃ : X}
    (h1 : f z₁ = c + areaE 0) (h2 : f z₂ = c + areaE 1) (h3 : f z₃ = c) :
    ∀ p w : E2, ∃ z, ∀ t : ℝ, f z ≠ p + t • w := by
  intro p w
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, e₁⟩ := hcon z₁
  obtain ⟨t₂, e₂⟩ := hcon z₂
  obtain ⟨t₃, e₃⟩ := hcon z₃
  rw [h1] at e₁; rw [h2] at e₂; rw [h3] at e₃
  have a0 := congrArg (fun v : E2 => v 0) e₁
  have a1 := congrArg (fun v : E2 => v 1) e₁
  have b1 := congrArg (fun v : E2 => v 1) e₂
  have c0 := congrArg (fun v : E2 => v 0) e₃
  have c1 := congrArg (fun v : E2 => v 1) e₃
  simp only [Fin.isValue, areaE, PiLp.add_apply, PiLp.single_eq_same, PiLp.smul_apply,
    smul_eq_mul, ne_eq, one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne, add_zero]
    at a0 a1 b1 c0 c1
  have hw : (t₁ - t₃) * w 0 = 1 := by linarith
  have hw1 : (t₁ - t₃) * w 1 = 0 := by linarith
  have ht : t₁ - t₃ ≠ 0 := fun h => by rw [h, zero_mul] at hw; exact zero_ne_one hw
  have hw1' : w 1 = 0 := (mul_eq_zero.1 hw1).resolve_left ht
  have : (t₂ - t₃) * w 1 = 1 := by linarith
  rw [hw1', mul_zero] at this
  exact zero_ne_one this

/-! ## 3. The witness -/

/-- **Witness on `Q = ℝ²`** with `ω₀ = dx ∧ dy`, for every `k` and `δ₀ < 2π`: the section
`η = g₁ + g₂` of `areaWitness` lies in `K` for every `a ∈ B_{1/2}`; the glued map over `a = 0`
(on `twoSpheres`) and the glued map over `a = 1/4` (on `S_{1/4}`, through `Ψ_{1/4}` on the core)
are not contained in any line of `ℝ²`, and their area vanishes on every component; and
`memoir_polyfold_structure_areaSec` holds on the category of the glued maps of the slice. -/
theorem memoir_polyfold_structure_areaSec_E2 (k : ℕ) {δ : ℝ} (hδ : δ < 2 * Real.pi) :
    (∀ a : nodeGoodBall,
      ((a : ℂ), areaWitness.eta (0, areaTheta)) ∈ nodeU_K nodeU_stdDisks stdCutoff) ∧
    (areaSecObj areaOmE2 k hδ areaWitness nodeGoodBall0 (0, areaTheta)).dom = twoSpheres ∧
    (∀ p w : E2, ∃ z, ∀ t : ℝ,
      nodeU_glued0 (Equiv.refl E2) 0 (areaWitness.eta (0, areaTheta)) z ≠ p + t • w) ∧
    (∀ z, twoSpheres.area omE2
      (nodeU_glued0 (Equiv.refl E2) 0 (areaWitness.eta (0, areaTheta))) z = 0) ∧
    (∃ (ha0 : (1 / 4 : ℂ) ≠ 0) (ha : ‖(1 / 4 : ℂ)‖ < 1 / 2),
      (∀ p w : E2, ∃ z : nodeU_Core nodeU_stdDisks, ∀ t : ℝ,
        nodeSec_u stdCutoff (1 / 4) 0 (areaWitness.eta (0, areaTheta))
          (nodeSa_Psi (1 / 4) (Sum.inl z)) ≠ p + t • w) ∧
      ∀ z, (nodeSa_surf (1 / 4) ha0 ha).area omE2
        (nodeSec_u stdCutoff (1 / 4) 0 (areaWitness.eta (0, areaTheta))) z = 0) ∧
    ∃ (hm : @TopologicalSpace.MetrizableSpace (areaSecCat areaOmE2 k hδ areaWitness).OrbitSpace
        ((basicOf (areaSecU areaOmE2 k hδ areaWitness)
          (areaSecT areaOmE2 k hδ areaWitness)).natTop
          (areaSecU_hasClassUniformizers areaOmE2 k hδ areaWitness))),
      (basicOf (areaSecU areaOmE2 k hδ areaWitness) (areaSecT areaOmE2 k hδ areaWitness)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
        Nonempty (PolyfoldClass ((basicOf (areaSecU areaOmE2 k hδ areaWitness)
          (areaSecT areaOmE2 k hδ areaWitness)).toGCTOfMetrizable
            (areaSecU_hasClassUniformizers areaOmE2 k hδ areaWitness)
              hm).toGroupoidStr.OrbitSpace) := by
  have ha : ‖(1 / 4 : ℂ)‖ < 1 / 2 := by
    rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num
  have ha0 : (1 / 4 : ℂ) ≠ 0 := by norm_num
  have hsm := AreaSecData.eta_smooth (d := areaWitness) (0, areaTheta)
  have hZ2 : areaZ2 ∈ nodeGoodCore := by
    refine ⟨fun h => ?_, nodeSa_inl_not_mem_Dy _⟩
    obtain ⟨-, hle⟩ := (nodeSa_mem_Dx _).1 h
    rw [nodeSa_chi_chi_symm, Complex.norm_ofNat] at hle
    have : Real.exp (-2 * Real.pi) < 1 := Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])
    linarith
  refine ⟨fun a => AreaSecData.eta_mem_K (nodeGood_norm_lt a) _,
    areaSecObj_dom _ _ |>.trans (nodeGoodDom_zero rfl), ?_, ?_,
    ⟨ha0, ha, ?_, ?_⟩, memoir_polyfold_structure_areaSec areaOmE2 k hδ areaWitness⟩
  · refine area_not_on_line (z₁ := areaZ1) (z₂ := areaZ2) (z₃ := areaZ3) (c := 0) ?_ ?_ ?_ <;>
      rw [nodeSec_glued0_eq] <;> simp [areaWitness_eta_Z1, areaWitness_eta_Z2, areaWitness_eta_Z3]
  · exact twoSpheres.area_eq_zero_of_isConstant omE2_isConstant
      ((nodeSec_contMDiff_zero hsm 0).of_le area_two_le_top)
  · refine area_not_on_line (z₁ := ⟨_, nodeSec_mem_core_one⟩) (z₂ := ⟨_, hZ2⟩)
      (z₃ := ⟨_, nodeGood_mem_core⟩) (c := 0) ?_ ?_ ?_ <;>
    · rw [nodeSec_u_Psi isCutoff_stdCutoff ha0 ha]
      change (0 : E2) + _ = _
      simp [areaWitness_eta_Z1, areaWitness_eta_Z2, areaWitness_eta_Z3]
  · exact (nodeSa_surf (1 / 4) ha0 ha).area_eq_zero_of_isConstant omE2_isConstant
      ((nodeSec_contMDiff_u isCutoff_stdCutoff ha0 ha 0 hsm).of_le area_two_le_top)

end GWMemoir
