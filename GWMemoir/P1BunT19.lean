import GWMemoir.P1BunT18
import GWMemoir.P1NSmTo8
import GWMemoir.NTLinCap

/-!
# The transports of the fibre map along a glued map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §3.6 (the transport `Γ`, pp. 93–96) and §4 (pp. 101–121), for the chart at
`u₀ = (id, e₂)` on `S² ∪ S²`.

Let `η` be a section along `u₀`, `0 < |a| < 1/2`, and `G` the glued map
`p1NGl β a (exp_{u₀} η)` on the first sphere.  With

* `Γ(z) : T_z S² → T_{e₂} S²` the change of charts,
* `M(z) = Γ_N(ex(z, η z), z)` the transport of the local addition `p1NLoc`,
* `K(z) : T_{e₂} S² → T_{G(z)} S²` the change of charts,
* `χ`, `χ₃` the cut-offs of the height, `cut(21/25, 43/50)` and `cut(19/25, 39/50)`,

the conditions `P1Bu1Tr` of `GWMemoir.P1BunT18` hold as soon as `M(z)` is invertible for every
`z` (**`p1bu1TrN`**): where `χ ≠ 1`, `G(z) = ex(z, η z)` and `b_a = 1`; where `χ ≠ 0`,
`G(z)` lies in the chart at `e₂` and `p1NLoc` is the addition of that chart, so `M = K Γ`.  All
transports commute with the complex structures (`p1bu1TrN_J`).

The fibre map with values along another map is obtained by an invertible family
`L(y) : T_{G(Θ_a y)} S² → T` (`p1bu1GA`, `p1bu1GB`): **`p1bu1_GAB`**, **`p1bu1_GBA`**,
**`p1bu1GA_J`**.  `p1bu1TrN_witness`: the hypotheses hold for `η = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff stdCutoff isCutoff_stdCutoff glLength)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The cut-offs -/

/-- `χ = cut(21/25, 43/50)` of the height. -/
abbrev p1bu1Chi (y : S2) : ℝ := p1nsCut (21 / 25) (43 / 50) y

/-- `χ₃ = cut(19/25, 39/50)` of the height. -/
abbrev p1bu1Chi3 (y : S2) : ℝ := p1nsCut (19 / 25) (39 / 50) y

lemma p1bu1Chi_ht {y : S2} (h : p1bu1Chi y ≠ 0) : 21 / 25 < p1nsHt y := by
  by_contra hc
  exact h (p1nsCut_eq_zero (by norm_num) (not_lt.1 hc))

lemma p1bu1Chi_ht' {y : S2} (h : p1bu1Chi y ≠ 1) : p1nsHt y < 43 / 50 := by
  by_contra hc
  exact h (p1nsCut_eq_one (by norm_num) (not_lt.1 hc))

lemma p1bu1Chi3_eq {y : S2} (h : p1bu1Chi y ≠ 0) : p1bu1Chi3 y = 1 :=
  p1nsCut_eq_one (by norm_num) (by linarith [p1bu1Chi_ht h])

/-- At height `≤ 43/50`, `|χ(y)| ≥ 1/4`. -/
lemma p1bu1_chi_ge {y : S2} (hy : y ≠ -pt 2) (h : p1nsHt y ≤ 43 / 50) :
    1 / 4 ≤ ‖nodeU_chart y‖ := by
  have hs : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
  have e := p1nsHt_symm (nodeU_chart y)
  rw [nodeU_chart.left_inv hs] at e
  rw [e, div_le_iff₀ (by positivity)] at h
  nlinarith [norm_nonneg (nodeU_chart y)]

/-- **The glued map is the first component at height `≤ 43/50`.** -/
lemma p1bu1_gl_far {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha : a ∈ t4kΛ)
    (W : twoSpheres.S → S2) {y : S2} (hy : p1nsHt y ≤ 43 / 50) :
    p1NGl β a W y = W (Sum.inl y) := by
  refine p1NGl_of_far hβ a W ?_
  by_cases h2 : y = -pt 2
  · exact Or.inl h2
  refine Or.inr ?_
  rw [p1ng_norm_phi h2]
  have hR := Neck.four_lt_glLength ha.1 ha.2
  have he : Real.exp (-Real.pi * glLength a) ≤ Real.exp (-2 * Real.pi) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have := p1bu1_chi_ge h2 hy
  linarith [p1ns_exp_lt]

/-- **`b_a = 1` at height `≤ 43/50`.** -/
lemma p1bu1_b_far {a : ℂ} (ha : a ∈ t4kΛ) {y : S2} (hy : p1nsHt y ≤ 43 / 50) :
    zyB a y = 1 := by
  by_cases h2 : y = -pt 2
  · rw [h2]; exact t4kG_neg _
  rw [zyB, t4kG_of h2]
  have hR := Neck.four_lt_glLength ha.1 ha.2
  have he : Real.exp (-Real.pi * glLength a) ≤ Real.exp (-2 * Real.pi) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have := p1bu1_chi_ge h2 hy
  exact nodeSec_b_eq_one isCutoff_stdCutoff (norm_pos_iff.1 (by linarith))
    (by linarith [p1ns_exp_lt])

/-! ## 2. The transports -/

section Transports

/-- The glued map of `exp_{u₀}(η)`. -/
abbrev p1bu1G (a : ℂ) (η : Section E2 twoSpheres) : S2 → S2 :=
  p1NGl stdCutoff a (p1NPre p1NLoc η)

/-- `M(z) = Γ_N(ex(z, η z), z)`. -/
abbrev p1bu1M (η : Section E2 twoSpheres) (z : S2) : E2 →L[ℝ] E2 :=
  p1NLoc.transport jStd z (η (Sum.inl z))

variable {a : ℂ} (ha : a ∈ t4kΛ) (η : Section E2 twoSpheres)

/-- At height `≥ 1/2` the glued map takes values in the chart at `e₂`. -/
lemma p1bu1G_source {z : S2} (hz : 1 / 2 ≤ p1nsHt z) : p1bu1G a η z ∈ (φp).source := by
  have h := p1ns_gl_neck stdCutoff a η
    (ζ := Sum.elim (fun y => tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (Sum.inl y)))
      fun w => η (Sum.inr w)) (fun _ _ => rfl) (fun _ => rfl) hz
  rw [p1bu1G, h]
  exact s2_symm_mem_source _ _

lemma p1bu1_source {z : S2} (hz : 1 / 2 ≤ p1nsHt z) : z ∈ (φp).source :=
  p1ng_mem_source (p1ns_ne_neg_of_ht (by linarith))

include ha in
/-- **`M = K Γ` where `0 < χ < 1`.** -/
lemma p1bu1M_eq {z : S2} (h0 : p1bu1Chi z ≠ 0) (h1 : p1bu1Chi z ≠ 1) : p1bu1M η z =
    (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1bu1G a η z) (p1bu1G a η z)).comp
      (tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) z) := by
  have hz : 1 / 2 ≤ p1nsHt z := by linarith [p1bu1Chi_ht h0]
  have hG : p1bu1G a η z = p1NLoc.ex ⟨z, η (Sum.inl z)⟩ :=
    p1bu1_gl_far isCutoff_stdCutoff ha _ (p1bu1Chi_ht' h1).le
  rw [hG]
  exact nt_transport_chart (L := p1NLoc) (Eventually.of_forall fun v =>
    ⟨p1bu1_source hz, p1NLoc_chart (p1bu1_source hz) (p1ns_cen_eq hz) v⟩)

/-- **The transports and cut-offs along the glued map** satisfy `P1Bu1Tr`. -/
def p1bu1TrN (hU : ∀ z : S2, IsUnit (p1bu1M η z)) : P1Bu1Tr E2 a where
  χ := p1bu1Chi
  χ₃ := p1bu1Chi3
  Γ z := tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) z
  Γi z := tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z z
  M := p1bu1M η
  Mi z := Ring.inverse (p1bu1M η z)
  K z := tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1bu1G a η z) (p1bu1G a η z)
  Ki z := tangentCoordChange 𝓘(ℝ, E2) (p1bu1G a η z) (pt 2 : S2) (p1bu1G a η z)
  hχ z h := by
    by_contra hc
    exact h (p1bu1_b_far ha (p1bu1Chi_ht' hc).le)
  hχ₃ _ h := p1bu1Chi3_eq h
  hΓ z h := ContinuousLinearMap.ext fun w =>
    s2_tcc_inv' _ _ (p1bu1_source (by linarith [p1bu1Chi_ht h])) w
  hΓ' z h := ContinuousLinearMap.ext fun w =>
    s2_tcc_inv _ _ (p1bu1_source (by linarith [p1bu1Chi_ht h])) w
  hM z _ := Ring.mul_inverse_cancel _ (hU z)
  hM' z _ := Ring.inverse_mul_cancel _ (hU z)
  hK z h := ContinuousLinearMap.ext fun w =>
    s2_tcc_inv _ _ (p1bu1G_source η (by linarith [p1bu1Chi_ht h])) w
  hK' z h := ContinuousLinearMap.ext fun w =>
    s2_tcc_inv' _ _ (p1bu1G_source η (by linarith [p1bu1Chi_ht h])) w
  hMK _ h0 h1 := p1bu1M_eq ha η h0 h1

/-- Changes of charts from `e₂` commute with the complex structures. -/
lemma p1bu1_tcc_J {q : S2} (hq : q ∈ (φp).source) :
    (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) q q).comp p1ncJ0 =
      (jStd.J q).comp (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) q q) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h := p1nc_tcc_j hq (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) q q v)
  rw [s2_tcc_inv' (pt 2 : S2) q hq] at h
  have h' := congrArg (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) q q) h
  rw [s2_tcc_inv (pt 2 : S2) q hq] at h'
  exact h'.symm

/-- **`H` along the glued map commutes with the complex structures**: `jStd` on the first sphere
and along `G`, `J₀ = jStd(e₂)` on the second. -/
theorem p1bu1TrN_J (hU : ∀ z : S2, IsUnit (p1bu1M η z)) (F : Form E2 twoSpheres) :
    (p1bu1TrN ha η hU).H (P1Bu1Tr.jN jStd.J p1ncJ0 F) =
      p1bu1Mz (fun z => jStd.J (p1bu1G a η z)) ((p1bu1TrN ha η hU).H F) := by
  refine P1Bu1Tr.H_J _ _ _ _ (fun z h => ?_) (fun z h => ?_) (fun z h => ?_) F
  · exact ContinuousLinearMap.ext fun v =>
      p1nc_tcc_j (p1bu1_source (by linarith [p1bu1Chi_ht h])) v
  · have hG : p1bu1G a η z = p1NLoc.ex ⟨z, η (Sum.inl z)⟩ :=
      p1bu1_gl_far isCutoff_stdCutoff ha _ (p1bu1Chi_ht' h).le
    change _ = (jStd.J (p1bu1G a η z)).comp _
    rw [hG]
    exact p1NLoc.transport_comp_J jStd z (η (Sum.inl z))
  · exact p1bu1_tcc_J (p1bu1G_source η (by linarith [p1bu1Chi_ht h]))

/-- **The hypotheses hold for `η = 0`**: the transports are the identity. -/
theorem p1bu1TrN_witness (z : S2) : IsUnit (p1bu1M (0 : Section E2 twoSpheres) z) := by
  have e : p1bu1M (0 : Section E2 twoSpheres) z = 1 := p1NLoc.transport_zero jStd z
  rw [e]
  exact isUnit_one

end Transports

/-! ## 3. Values along another map -/

section Along

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a : ℂ} (T : P1Bu1Tr E a) (s : Fin 3) (L Li : S2 → E →L[ℝ] E)

/-- **The fibre map with values transported by `L`**: `L · Θ_a^*(H F)`. -/
def p1bu1GA (F : Form E twoSpheres) : Form E sphere3 := p1bu1Mz L (p1bu1FA T s F)

/-- **The inverse fibre map**: `H'((Θ_a⁻¹)^*(L⁻¹ ϖ))`. -/
def p1bu1GB (ϖ : Form E sphere3) : Form E twoSpheres := p1bu1FB T s (p1bu1Mz Li ϖ)

/-- **`GA (GB ϖ) = ϖ`.** -/
theorem p1bu1_GAB (ha : a ∈ t4kΛ) (hL : ∀ y, (L y).comp (Li y) = ContinuousLinearMap.id ℝ E)
    (ϖ : Form E sphere3) : p1bu1GA T s L (p1bu1GB T s Li ϖ) = ϖ := by
  rw [p1bu1GA, p1bu1GB, p1bu1_FAB T s ha]
  refine funext fun y : S2 => ?_
  change (L y).comp ((Li y).comp (ϖ y)) = _
  rw [← ContinuousLinearMap.comp_assoc, hL, ContinuousLinearMap.id_comp]

/-- **`GB (GA F) = F - U Θ_a (Q F)`.** -/
theorem p1bu1_GBA (ha : a ∈ t4kΛ) (hL : ∀ y, (Li y).comp (L y) = ContinuousLinearMap.id ℝ E)
    (F : Form E twoSpheres) :
    p1bu1GB T s Li (p1bu1GA T s L F) = F - T.U (zyTheta a (T.Q F)) := by
  have e : p1bu1Mz Li (p1bu1GA T s L F) = p1bu1FA T s F := by
    refine funext fun y : S2 => ?_
    change (Li y).comp ((L y).comp (p1bu1FA T s F y)) = _
    rw [← ContinuousLinearMap.comp_assoc, hL, ContinuousLinearMap.id_comp]
  rw [p1bu1GB, e, p1bu1_FBA T s ha]

/-- **`GA` commutes with the complex structures** when `H` does and `L` intertwines them. -/
theorem p1bu1GA_J {jN' : Form E twoSpheres → Form E twoSpheres} {jT jS : S2 → E →L[ℝ] E}
    (hH : ∀ F, T.H (jN' F) = p1bu1Mz jT (T.H F))
    (hL : ∀ y, (L y).comp (jT (p1nsTh s a y)) = (jS y).comp (L y)) (F : Form E twoSpheres) :
    p1bu1GA T s L (jN' F) = p1bu1Mz jS (p1bu1GA T s L F) := by
  refine funext fun y : S2 => ?_
  have e : p1bu1FA T s (jN' F) y = (jT (p1nsTh s a y)).comp (p1bu1FA T s F y) := by
    rw [p1bu1FA, hH]
    rfl
  change (L y).comp (p1bu1FA T s (jN' F) y) = (jS y).comp ((L y).comp (p1bu1FA T s F y))
  rw [e, ← ContinuousLinearMap.comp_assoc, hL, ContinuousLinearMap.comp_assoc]

end Along

end GWMemoir
