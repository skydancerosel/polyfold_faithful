import GWMemoir.GwIsoMixAJoint

/-!
# The locally uniform bound for `w(a, v)` and preimages of the glued maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the splicing
isomorphism `⊕_a`, pp. 45–47) and Theorem 3.13 (pp. 69–70), for the mixed pair `(Ψ, Ψ')` at the
self-node of `sphereNode` (`GWMemoir.GwIsoMixCont`, `GWMemoir.GwIsoMixAJoint`).

For `a ∈ W` the second component `w(a, v)` of the transition map is the vector of the core fibre
`K_{a₀}` with `⊕_{a₀} η_{w(a, v)} = ⊕_a η_v ∘ φ_a⁻¹`.  Call `u ∈ H^{3,δ₀}_c` a **preimage** for
`(a, v)` when `⊕_{a₀} η_u ∘ φ_a = ⊕_a η_v`, with no condition that `u` lie in `K_{a₀}`.  The
bounded operator `v ↦ (⊕_{a₀})⁻¹ (⊕_{a₀} η_v)` (`gwIsoMix_invCLM`, closed graph theorem at the
single parameter `a₀`) carries every preimage to `w(a, v)`.  So the estimates that the joint
continuity of `w` needs may be proved for any convenient preimage, for instance for the vector
of the section spliced from `⊕_a η_v ∘ φ_a⁻¹` (`gwIsoIC_vec`, the explicit right inverse of
`⊕_{a₀}` built from `gwIsoIS_eta`), and they need not be proved for the core vector itself.

* `gwIsoMixU_Pre`: the preimage relation.
* **`gwIsoMixU_w_eq_inv`**: `w(a, v) = (⊕_{a₀})⁻¹ (⊕_{a₀} η_u)` for every preimage `u`.
* **`gwIsoMixU_w_eq_vec`**: `w(a, v)` is the vector of the section spliced from
  `⊕_a η_v ∘ φ_a⁻¹`.
* `GwIsoMixU_PreBound`: preimages with `‖u‖ ≤ C ‖v‖`, `C` uniform for `b` near each point of `W`.
  `GwIsoMixU_PreCont v`: a choice of preimages for `(b, v)` that is continuous in `b ∈ W`.
* **`gwIsoMixU_bound_iff_pre`**: `GwIsoMixU_PreBound` holds iff `‖w(b, v)‖ ≤ C ‖v‖` holds
  uniformly for `b` near each point of `W`.
* **`gwIsoMixU_continuousOn_partial`**: `GwIsoMixU_PreBound`, and `GwIsoMixU_PreCont v` for the
  `v` of a dense set, give the joint continuity of `w` on `W × H^{3,δ₀}_c` (level `0`).
* **`gwIsoMixU_continuousOn_iff_pre`**: the converse; the two conditions are equivalent to the
  joint continuity, and so is `GwIsoMixU_PreCont v` for every `v`.
* `gwIsoMixU_witness`: the data of `gwIsoMix_witness` satisfy all hypotheses.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

section W

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "WW" => gwIsoPa_W a₀
local notation "ww" => gwIsoPb_w S j hD hF hβ ha0 ha1
local notation "INV" => gwIsoMix_invCLM S j hD hS hF hδ0 hβ ha0 ha1

/-! ## 1. Preimages of the pulled-back glued map -/

/-- **`u` is a preimage for `(a, v)`**: `⊕_{a₀} η_u ∘ φ_a = ⊕_a η_v` on `S_a`, i.e.
`⊕_{a₀} η_u = ⊕_a η_v ∘ φ_a⁻¹` on `S_{a₀}`.  No condition `π_{a₀} u = u` is imposed. -/
def gwIsoMixU_Pre {a : ℂ} (hW : a ∈ WW) (v u : SE 0) : Prop :=
  ∀ x, gwIsoG_u β a₀ (gwIsoU_eta hD u)
      ((gwIsoPa_isoShape ha0 (ha) (gwIsoPa_W_ne hW) hW.2.1).φ x) =
    gwIsoG_u β a (gwIsoU_eta hD v) x

include hS hδ0 in
/-- **Every preimage gives `w(a, v)`**: `w(a, v) = (⊕_{a₀})⁻¹ (⊕_{a₀} η_u)`. -/
theorem gwIsoMixU_w_eq_inv {a : ℂ} (hW : a ∈ WW) {v u : SE 0}
    (hu : gwIsoMixU_Pre (β := β) hD hF ha0 ha1 hW v u) : ww (a, v) = INV u := by
  have h := (gwIsoMix_invLin_eq_iff S j hD hS hF hδ0 hβ ha0 ha1 u
    (gwIsoMix_invCLM S j hD hS hF hδ0 hβ ha0 ha1 u)).1 rfl
  refine (gwIsoMix_rel_iff S j hD hS hF hδ0 hβ ha0 ha1 hW v _).2 ⟨h.1, fun x => ?_⟩
  exact (h.2 _).trans (hu x)

include hS hδ0 in
/-- **`w(a, v)` is a preimage for `(a, v)`.** -/
theorem gwIsoMixU_pre_w {a : ℂ} (hW : a ∈ WW) (v : SE 0) :
    gwIsoMixU_Pre (β := β) hD hF ha0 ha1 hW v (ww (a, v)) :=
  ((gwIsoMix_rel_iff S j hD hS hF hδ0 hβ ha0 ha1 hW v _).1 rfl).2

include hβ hS in
/-- **The vector spliced from `⊕_a η_v ∘ φ_a⁻¹` is a preimage for `(a, v)`.** -/
theorem gwIsoMixU_pre_vec {a : ℂ} (hW : a ∈ WW) (v : SE 0) :
    gwIsoMixU_Pre (β := β) hD hF ha0 ha1 hW v
      (gwIsoIC_vec hD hS hF hβ ha0 ha1
        (gwIsoMix_pull_sobInvHloc ha0 (ha) hβ (gwIsoPa_W_ne hW) hW.2.1
          (gwIsoG_sec_eta hD hS v))) := by
  intro x
  refine (gwIsoIC_glued hD hS hF hβ ha0 ha1 _ _).trans ?_
  exact congrArg (gwIsoG_u β a (gwIsoU_eta hD v)) (Equiv.symm_apply_apply _ x)

include hS hδ0 in
/-- **`w(a, v)` is the vector of the section spliced from `⊕_a η_v ∘ φ_a⁻¹`**
(`gwIsoIC_vec`, built from `gwIsoIS_eta`). -/
theorem gwIsoMixU_w_eq_vec {a : ℂ} (hW : a ∈ WW) (v : SE 0) :
    ww (a, v) = gwIsoIC_vec hD hS hF hβ ha0 ha1
      (gwIsoMix_pull_sobInvHloc ha0 (ha) hβ (gwIsoPa_W_ne hW) hW.2.1
        (gwIsoG_sec_eta hD hS v)) := by
  set hw := gwIsoMix_pull_sobInvHloc ha0 (ha) hβ (gwIsoPa_W_ne hW) hW.2.1
    (gwIsoG_sec_eta hD hS v)
  have hcore := gwIsoIC_core S j hD hS hF hβ ha0 ha1 hw hδ0
  have hp : gwIsoLS_proj S j hβ hF hD a₀ (gwIsoIC_vec hD hS hF hβ ha0 ha1 hw) =
      gwIsoIC_vec hD hS hF hβ ha0 ha1 hw :=
    (gwIsoIC_mem_fib S j hD hF hβ _).1 ((gwIsoIC_fib_core S j hD hF hδ0 hβ ha1 _).2 hcore)
  exact (gwIsoMix_rel_iff S j hD hS hF hδ0 hβ ha0 ha1 hW v _).2
    ⟨hp, gwIsoMixU_pre_vec hD hS hF hβ ha0 ha1 hW v⟩

/-! ## 2. The estimates stated for preimages -/

/-- **The locally uniform preimage bound**: near each `a ∈ W` there is `C` such that for `b` near
`a` in `W` and every `v`, some preimage `u` for `(b, v)` has `‖u‖ ≤ C ‖v‖`. -/
def GwIsoMixU_PreBound : Prop :=
  ∀ a ∈ WW, ∃ C : ℝ, ∀ᶠ b in 𝓝 a, ∀ (hb : b ∈ WW) (v : SE 0),
    ∃ u : SE 0, gwIsoMixU_Pre (β := β) hD hF ha0 ha1 hb v u ∧ ‖u‖ ≤ C * ‖v‖

/-- **A continuous choice of preimages for `v`**: `U : ℂ → H^{3,δ₀}_c`, continuous on `W`, with
`U b` a preimage for `(b, v)` for every `b ∈ W`. -/
def GwIsoMixU_PreCont (v : SE 0) : Prop :=
  ∃ U : ℂ → SE 0, (∀ (b : ℂ) (hb : b ∈ WW), gwIsoMixU_Pre (β := β) hD hF ha0 ha1 hb v (U b)) ∧
    ContinuousOn U WW

include hS hδ0 in
/-- **The preimage bound gives the locally uniform bound for `w`.** -/
theorem gwIsoMixU_bound_of_pre (h : GwIsoMixU_PreBound (β := β) hD hF ha0 ha1) :
    ∀ a ∈ WW, ∃ C : ℝ, ∀ᶠ b in 𝓝 a, ∀ v : SE 0, ‖ww (b, v)‖ ≤ C * ‖v‖ := by
  intro a hW
  obtain ⟨C, hC⟩ := h a hW
  refine ⟨‖INV‖ * C, ?_⟩
  filter_upwards [hC, (gwIsoPa_isOpen_W a₀).mem_nhds hW] with b hb hbW v
  obtain ⟨u, hu, hle⟩ := hb hbW v
  rw [gwIsoMixU_w_eq_inv S j hD hS hF hδ0 hβ ha0 ha1 hbW hu, mul_assoc]
  exact (ContinuousLinearMap.le_opNorm INV u).trans (mul_le_mul_of_nonneg_left hle (norm_nonneg _))

include hS hδ0 in
/-- **The locally uniform bound for `w` gives the preimage bound** (take `u = w(b, v)`). -/
theorem gwIsoMixU_pre_of_bound
    (h : ∀ a ∈ WW, ∃ C : ℝ, ∀ᶠ b in 𝓝 a, ∀ v : SE 0, ‖ww (b, v)‖ ≤ C * ‖v‖) :
    GwIsoMixU_PreBound (β := β) hD hF ha0 ha1 := by
  intro a hW
  obtain ⟨C, hC⟩ := h a hW
  refine ⟨C, ?_⟩
  filter_upwards [hC] with b hb hbW v
  exact ⟨ww (b, v), gwIsoMixU_pre_w S j hD hS hF hδ0 hβ ha0 ha1 hbW v, hb v⟩

include hS hδ0 in
/-- **The preimage bound is the locally uniform bound for `w`.** -/
theorem gwIsoMixU_bound_iff_pre :
    GwIsoMixU_PreBound (β := β) hD hF ha0 ha1 ↔
      ∀ a ∈ WW, ∃ C : ℝ, ∀ᶠ b in 𝓝 a, ∀ v : SE 0, ‖ww (b, v)‖ ≤ C * ‖v‖ :=
  ⟨gwIsoMixU_bound_of_pre S j hD hS hF hδ0 hβ ha0 ha1,
    gwIsoMixU_pre_of_bound S j hD hS hF hδ0 hβ ha0 ha1⟩

include hS hδ0 in
/-- **A continuous choice of preimages for `v` gives the continuity of `a ↦ w(a, v)` on `W`.** -/
theorem gwIsoMixU_cont_of_pre {v : SE 0} (h : GwIsoMixU_PreCont (β := β) hD hF ha0 ha1 v) :
    ContinuousOn (fun a => ww (a, v)) WW := by
  obtain ⟨U, hU, hc⟩ := h
  refine ((ContinuousLinearMap.continuous INV).comp_continuousOn hc).congr fun b hb => ?_
  exact gwIsoMixU_w_eq_inv S j hD hS hF hδ0 hβ ha0 ha1 hb (hU b hb)

include hS hδ0 in
/-- **The continuity of `a ↦ w(a, v)` on `W` gives a continuous choice of preimages.** -/
theorem gwIsoMixU_pre_of_cont {v : SE 0} (h : ContinuousOn (fun a => ww (a, v)) WW) :
    GwIsoMixU_PreCont (β := β) hD hF ha0 ha1 v :=
  ⟨fun b => ww (b, v), fun _ hb => gwIsoMixU_pre_w S j hD hS hF hδ0 hβ ha0 ha1 hb v, h⟩

include hS hδ0 in
/-- **Joint continuity of `w` on level `0`, conditional on the preimage estimates**: if
`GwIsoMixU_PreBound` holds and `GwIsoMixU_PreCont v` holds for the `v` of a dense set, then
`(a, v) ↦ w(a, v)` is continuous on `W × H^{3,δ₀}_c`. -/
theorem gwIsoMixU_continuousOn_partial (hB : GwIsoMixU_PreBound (β := β) hD hF ha0 ha1)
    {D : Set (SE 0)} (hDd : Dense D) (hC : ∀ v ∈ D, GwIsoMixU_PreCont (β := β) hD hF ha0 ha1 v) :
    ContinuousOn ww (WW ×ˢ univ) :=
  (gwIsoMixA_w_continuousOn_iff_dense S j hD hS hF hδ0 hβ ha0 ha1).2
    ⟨gwIsoMixU_bound_of_pre S j hD hS hF hδ0 hβ ha0 ha1 hB, D, hDd,
      fun v hv => gwIsoMixU_cont_of_pre S j hD hS hF hδ0 hβ ha0 ha1 (hC v hv)⟩

include hS hδ0 in
/-- **The preimage estimates are equivalent to the joint continuity of `w` on level `0`**: each
of the following is equivalent to the continuity of `(a, v) ↦ w(a, v)` on `W × H^{3,δ₀}_c`:
`GwIsoMixU_PreBound` together with `GwIsoMixU_PreCont v` for the `v` of a dense set, and
`GwIsoMixU_PreCont v` for every `v`. -/
theorem gwIsoMixU_continuousOn_iff_pre :
    (ContinuousOn ww (WW ×ˢ univ) ↔
      GwIsoMixU_PreBound (β := β) hD hF ha0 ha1 ∧
        ∃ D : Set (SE 0), Dense D ∧ ∀ v ∈ D, GwIsoMixU_PreCont (β := β) hD hF ha0 ha1 v) ∧
    (ContinuousOn ww (WW ×ˢ univ) ↔ ∀ v : SE 0, GwIsoMixU_PreCont (β := β) hD hF ha0 ha1 v) := by
  have e := gwIsoMixA_w_continuousOn_iff S j hD hS hF hδ0 hβ ha0 ha1
  have e' := gwIsoMixA_w_continuousOn_iff_dense S j hD hS hF hδ0 hβ ha0 ha1
  refine ⟨⟨fun h => ?_, fun ⟨hB, D, hDd, hC⟩ =>
    gwIsoMixU_continuousOn_partial S j hD hS hF hδ0 hβ ha0 ha1 hB hDd hC⟩, ?_⟩
  · exact ⟨gwIsoMixU_pre_of_bound S j hD hS hF hδ0 hβ ha0 ha1 (e'.1 h).1, univ, dense_univ,
      fun v _ => gwIsoMixU_pre_of_cont S j hD hS hF hδ0 hβ ha0 ha1 (e.1 h v)⟩
  · refine e.trans ⟨fun h v => gwIsoMixU_pre_of_cont S j hD hS hF hδ0 hβ ha0 ha1 (h v),
      fun h v => gwIsoMixU_cont_of_pre S j hD hS hF hδ0 hβ ha0 ha1 (h v)⟩

include hS hδ0 in
/-- **The partial result**: for every `a ∈ W` and `v`, `w(a, v)` is the image under the bounded
operator `(⊕_{a₀})⁻¹ ∘ ⊕_{a₀}` of every preimage and is the spliced vector of
`⊕_a η_v ∘ φ_a⁻¹`; the joint continuity of `w` on `W × H^{3,δ₀}_c` is equivalent to the
preimage estimates. -/
theorem gwIsoMixU_partial :
    (∀ {a : ℂ} (hW : a ∈ WW) (v u : SE 0), gwIsoMixU_Pre (β := β) hD hF ha0 ha1 hW v u →
      ww (a, v) = INV u) ∧
    (∀ {a : ℂ} (hW : a ∈ WW) (v : SE 0),
      ww (a, v) = gwIsoIC_vec hD hS hF hβ ha0 ha1
        (gwIsoMix_pull_sobInvHloc ha0 (ha) hβ (gwIsoPa_W_ne hW) hW.2.1
          (gwIsoG_sec_eta hD hS v))) ∧
    (GwIsoMixU_PreBound (β := β) hD hF ha0 ha1 ↔
      ∀ a ∈ WW, ∃ C : ℝ, ∀ᶠ b in 𝓝 a, ∀ v : SE 0, ‖ww (b, v)‖ ≤ C * ‖v‖) ∧
    (ContinuousOn ww (WW ×ˢ univ) ↔
      GwIsoMixU_PreBound (β := β) hD hF ha0 ha1 ∧
        ∃ D : Set (SE 0), Dense D ∧ ∀ v ∈ D, GwIsoMixU_PreCont (β := β) hD hF ha0 ha1 v) :=
  ⟨fun hW _ _ hu => gwIsoMixU_w_eq_inv S j hD hS hF hδ0 hβ ha0 ha1 hW hu,
    fun hW v => gwIsoMixU_w_eq_vec S j hD hS hF hδ0 hβ ha0 ha1 hW v,
    gwIsoMixU_bound_iff_pre S j hD hS hF hδ0 hβ ha0 ha1,
    (gwIsoMixU_continuousOn_iff_pre S j hD hS hF hδ0 hβ ha0 ha1).1⟩

end W

/-! ## 3. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **All hypotheses are satisfiable**: for the atlas, involution, neck, weights `nodeWeights`,
cut-off `stdCutoff` and `a₀` of `gwIsoMix_witness`, the conclusions of `gwIsoMixU_partial`
hold; in particular every `(a, v)` with `a ∈ W` has a preimage, and `v = 0` has a continuous
choice of preimages. -/
theorem gwIsoMixU_witness :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (_hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ)
      (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
      (∀ {a : ℂ} (hW : a ∈ gwIsoPa_W a₀)
          (v : sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD 0),
        ∃ u, gwIsoMixU_Pre (β := stdCutoff) hD hF ha0 ha1 hW v u) ∧
      GwIsoMixU_PreCont (β := stdCutoff) hD hF ha0 ha1 0 ∧
      (ContinuousOn (gwIsoPb_w S j hD hF isCutoff_stdCutoff ha0 ha1) (gwIsoPa_W a₀ ×ˢ univ) ↔
        GwIsoMixU_PreBound (β := stdCutoff) hD hF ha0 ha1 ∧
          ∃ D, Dense D ∧ ∀ v ∈ D, GwIsoMixU_PreCont (β := stdCutoff) hD hF ha0 ha1 v) := by
  obtain ⟨A, S, j, hD, hS, hF, a₀, ha0, ha1, -⟩ := gwIsoMix_witness (E := E)
  have hδ0 := nodeWeights_spec.1
  have hβ := isCutoff_stdCutoff
  refine ⟨A, S, j, hD, hS, hF, a₀, ha0, ha1, fun hW v => ⟨_,
    gwIsoMixU_pre_w S j hD hS hF hδ0 hβ ha0 ha1 hW v⟩, ?_,
    (gwIsoMixU_continuousOn_iff_pre S j hD hS hF hδ0 hβ ha0 ha1).1⟩
  refine ⟨fun _ => 0, fun b hb x => ?_, continuousOn_const⟩
  have e1 := gwIsoMixU_pre_w S j hD hS hF hδ0 hβ ha0 ha1 hb 0 x
  have e0 : gwIsoPb_w S j hD hF hβ ha0 ha1 (b, 0) = 0 :=
    (gwIsoMix_wCLM S j hD hS hF hδ0 hβ ha0 ha1 hb).map_zero
  rw [e0] at e1
  exact e1

end Witness

end GWMemoir
