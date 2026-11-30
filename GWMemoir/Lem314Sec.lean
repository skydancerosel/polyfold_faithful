import GWMemoir.Lem314Iso

/-!
# Lemma 3.17 at the nodal constant map, for a change of the small disk structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, proof of
Theorem 3.13, Lemmas 3.15–3.17 (pp. 71–73).

For the two good families at the nodal constant map `u ≡ q` built from the small disk structures
`D` and `D' = D.shrink h` (`GWMemoir.Lem314Iso`), with the exponential map read in a chart
`ψ : Q ≃ V` (`nodeU_exp`):

* **Lemmas 3.15 and 3.16.**  `Σ' = ∅` (`memoir_stabilization_node`), so `Θ_q = ∅` and the germ
  `q = (a, η) ↦ a'(q)` of Lemma 3.16 is `α_h(a)`, which does not depend on `η` (its
  sc-smoothness on the level of the sc-spaces of the neck is in `GWMemoir.Lem314Smooth`).
* **Lemma 3.17**, the existence and uniqueness of `η'(q)`: for `0 < |a| < ρ_h` and every section
  `η` of `D` there is exactly one `η'` with `(a', η') ∈ K'` (the splicing core of `D'`) and
  `⊕'_{a'} exp_u(η') = ⊕_a exp_u(η) ∘ φ_a⁻¹` (`memoir_lemma_3_17_node_shrink`); over `a = 0`,
  `η' = η` (`memoir_lemma_3_17_node_shrink_zero`).
* Observation 2 of the proof: outside the discs of `D`, `η' = η ∘ φ_a⁻¹ = η`
  (`lem314_eq_core`).

The sections are the continuous sections `nodeU_Sec` of `GWMemoir.NodeUnif`; the sc-smoothness
of `q ↦ η'(q)` near the node is stated in the sc-spaces of Theorem 2.57 in
`GWMemoir.Lem314Smooth`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck Trans257

variable {h : ℝ} (hh : 0 ≤ h)

/-! ## 1. The gluing lengths -/

section Len

variable {a : ℂ} (ha0 : a ≠ 0) (hρ : ‖a‖ < h257_ρ h)

include hh ha0 hρ in
lemma lem314_len : glLength a = glLength (h257_α h a) + 2 * h :=
  ((memoir_lemma_3_14_node_shrink hh nodeU_stdDisks).2.2.1 a ha0 hρ).2.1

include hh hρ in
lemma lem314_norm_α : ‖h257_α h a‖ < 1 / 2 := by
  have h1 := h257_norm_α_lt hh (h257_ρ_pos hh) le_rfl hρ
  have h2 := h257_εs_le hh (h257_ρ_pos hh) le_rfl (h := h)
  linarith

include hh ha0 hρ in
lemma lem314_len_nonneg : 0 ≤ glLength (h257_α h a) := by
  have := two_le_glLength (h257_α_ne (h257_ok_of_le hh hρ.le) ha0) (lem314_norm_α hh hρ)
  linarith

end Len

/-! ## 2. Lemma 3.17 -/

section Main

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : Type*} (ψ : Q ≃ V) (q : Q)
  (D : nodeU_Disks) {β : ℝ → ℝ}

/-- `[s', t] ↦ [s' + h, t]`, `Z_{R'} → Z_R`, is continuous. -/
lemma lem314_continuous_sh {R R' : ℝ} (hR : R = R' + 2 * h) :
    Continuous fun y : Zcyl R' =>
      ((⟨y.1.1 + h, by linarith [y.1.2.1], by linarith [y.1.2.2]⟩ : Icc (0 : ℝ) R), y.2) :=
  (((continuous_subtype_val.comp continuous_fst).add continuous_const).subtype_mk _).prodMk
    continuous_snd

variable {a : ℂ} (ha0 : a ≠ 0) (hρ : ‖a‖ < h257_ρ h)

/-- **Lemma 3.17 at the nodal constant map** (HWZ, *Applications of Polyfold Theory I*,
p. 72), existence and uniqueness, for the good families of the disk structures `D` and
`D' = D.shrink h` and `q = (a, η)` with `0 < |a| < ρ_h`, `a' = α_h(a)`: for every section `η` of
`D` there is exactly one `η'` with `(a', η') ∈ K'` and
`⊕'_{a'} exp_u(η') = ⊕_a exp_u(η) ∘ φ_a⁻¹`. -/
theorem memoir_lemma_3_17_node_shrink (hβ : IsCutoff β) {η : twoSpheres.S → V}
    (hη : η ∈ nodeU_Sec D) :
    ∃! η' : twoSpheres.S → V, (h257_α h a, η') ∈ nodeU_K (D.shrink hh) β ∧
      nodeU_glued ψ q (D.shrink hh) β (h257_α h a) η' =
        nodeU_glued ψ q D β a η ∘ lem314_θ hh D (lem314_len hh ha0 hρ)
          (lem314_len_nonneg hh ha0 hρ) (glTwist a) := by
  have hR := lem314_len hh ha0 hρ
  refine nodeU_core_identification ψ q (D.shrink hh) hβ
    (h257_α_ne (h257_ok_of_le hh hρ.le) ha0) (lem314_norm_α hh hρ) _ ?_
  have e : (fun z : Zcyl (glLength (h257_α h a)) =>
      ψ ((nodeU_glued ψ q D β a η ∘ lem314_θ hh D hR (lem314_len_nonneg hh ha0 hρ) (glTwist a))
        (Sum.inr z))) = fun z => ψ q + glue β (glLength a) (glTwist a) (nodeU_pair D η)
          ((⟨z.1.1 + h, by linarith [z.1.2.1], by linarith [z.1.2.2]⟩ : Icc (0 : ℝ) _), z.2) := by
    funext z
    simp only [Function.comp, lem314_θ_cyl, memoir_glued_neck_node, nodeU_psi_exp]
  rw [e]
  exact continuous_const.add ((continuous_glue hβ hη.1 hη.2.1).comp (lem314_continuous_sh hh hR))

/-- **Lemma 3.17 over `a = 0`**: `a' = 0`, `S_0 = S'_0 = twoSpheres`, `φ_0 = id`, and `η' = η`
is the only section of `D'` with `exp_u(η') = exp_u(η)`. -/
theorem memoir_lemma_3_17_node_shrink_zero {η : twoSpheres.S → V} (hη : η ∈ nodeU_Sec D) :
    h257_α h 0 = 0 ∧ ∃! η' : twoSpheres.S → V, ((0 : ℂ), η') ∈ nodeU_K (D.shrink hh) β ∧
      nodeU_glued0 ψ q η' = nodeU_glued0 ψ q η := by
  refine ⟨h257_α_zero, η, ⟨(nodeU_K_zero_iff _ η).2 (lem314_sec_mono hh D hη), rfl⟩,
    fun η' h' => ?_⟩
  obtain ⟨_, -, hu⟩ := nodeU_core_identification_zero ψ q (nodeU_glued0 ψ q η)
  exact (hu η' h'.2).trans (hu η rfl).symm

/-- **Observation 2 of the proof of Lemma 3.17**: outside the discs of `D`,
`η' = exp_u⁻¹ ∘ ⊕_a exp_u(η) ∘ φ_a⁻¹ = η`. -/
theorem lem314_eq_core {a a' : ℂ} (hR : glLength a = glLength a' + 2 * h)
    (hR' : 0 ≤ glLength a') (ϑ : ℝ) {η η' : twoSpheres.S → V}
    (he : nodeU_glued ψ q (D.shrink hh) β a' η' =
      nodeU_glued ψ q D β a η ∘ lem314_θ hh D hR hR' ϑ)
    (z : twoSpheres.S) (hz : z ∉ D.Dx ∧ z ∉ D.Dy) : η' z = η z := by
  have := congrFun he (Sum.inl ⟨z, lem314_core_mono hh D hz⟩)
  simp only [Function.comp] at this
  rw [lem314_θ_core hh D hR hR' ϑ ⟨z, hz⟩] at this
  exact nodeU_exp_injective ψ q this

end Main

end GWMemoir
