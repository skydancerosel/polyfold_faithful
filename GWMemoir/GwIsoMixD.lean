import GWMemoir.GwIsoPairLTrans

/-!
# The domain of the transition map from `Ψ` to `Ψ'` is all of `W × H^{3,δ₀}_c`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the splicing
isomorphism, pp. 45–47) and Theorem 3.13 (pp. 69–70), for `Ψ = gwIsoLF_unif` and
`Ψ' = gwIsoO_unif` at the self-node of `sphereNode` (`GWMemoir.GwIsoPairLTrans`).

The set `D` of `GWMemoir.GwIsoPairLTrans` consists of the `(a, v)`, `a ∈ W`, for which the map
`⊕_a η_v ∘ φ_a⁻¹ : S_{a₀} → E` is a glued map `⊕_{a₀} η_w` with `w` in the core fibre `K_{a₀}`.
By the splicing isomorphism `gwIsoIC_exists` every locally `H³` map on `S_{a₀}` is such a glued
map, and `⊕_a η_v ∘ φ_a⁻¹` is locally `H³`: on the lifts to `ℂ` it is the lift of `⊕_a η_v`
composed with the real-linear map `gwIsoO_C` (`φ_a` is the identity of `ℂ` on the lifts of
`S_a` and of `(S_{a₀}, j(τ̃(a) - τ₀))`, and these two lifts of `S_{a₀}` differ by `gwIsoO_C`).

* `gwIsoMix_sobInvHloc_of_lift`: a map on `S_a` whose lift to `ℂ` is locally `H³` everywhere is
  locally `H³` at every point of `S_a`.
* `gwIsoMix_lift_pull`: the lift of `⊕_a η ∘ φ_a⁻¹` to `ℂ` is the lift of `⊕_a η` composed
  with `gwIsoO_C`.
* **`gwIsoMix_pull_sobInvHloc`**: `⊕_a η ∘ φ_a⁻¹` is locally `H³` at every point of `S_{a₀}`.
* **`gwIsoMix_D_eq`**: `D = W × H^{3,δ₀}_c`; in particular `D` is open and contains
  `(a₀, v₀)` for every `v₀` (`gwIsoMix_D_isOpen`, `gwIsoMix_D_mem_nhds`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Local `H³` on the torus from the lift -/

section Lift

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

/-- **A map on `S_a` whose lift to `ℂ` is locally `H³` everywhere is locally `H³` at every
point of `S_a`.** -/
theorem gwIsoMix_sobInvHloc_of_lift {f : (gwIsoT_surf ha0 ha).S → E}
    (hf : ∀ ζ, SobInvAt sobInv_Lℂ 3
      (fun ζ => f ((gwIsoT_e ha0 ha).symm (gwIsoT_pi (gwIsoT_P a) ζ))) ζ)
    (x : (gwIsoT_surf ha0 ha).S) : SobInvHloc 3 f x := by
  have hc := (hf (gwIsoT_E.symm (extChartAt 𝓘(ℝ, E2) x x))).comp (L₁ := sobInv_LE2)
    (ψ := fun w => gwIsoT_E.symm w) (φ := fun ζ => gwIsoT_E ζ) rfl
    (Eventually.of_forall fun w =>
      ⟨gwIsoT_E.symm.toContinuousLinearEquiv.contDiff.contDiffAt, by simp,
        (gwIsoT_E.toContinuousLinearEquiv : ℂ →L[ℝ] E2).differentiableAt⟩)
  exact hc

end Lift

/-! ## 2. The pull-back of a glued map by `φ_a⁻¹` -/

section Pull

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2) {β : ℝ → ℝ}

/-- **`⊕_a η ∘ φ_a⁻¹`**, a map `S_{a₀} → E`. -/
def gwIsoMix_pull {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (η : S2 → E)
    (y : (gwIsoT_surf ha0 ha).S) : E :=
  gwIsoG_u β a η ((gwIsoPa_isoShape ha0 ha ha0' ha').φ.symm y)

/-- **On the lifts, `φ_a⁻¹` is `gwIsoO_C`**: the point of `S_{a₀}` over `ζ` is `φ_a` of the
point of `S_a` over `C ζ`. -/
lemma gwIsoMix_isoShape_lift {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (ζ : ℂ) :
    (gwIsoT_e ha0 ha).symm (gwIsoT_pi (gwIsoT_P a₀) ζ) =
      (gwIsoPa_isoShape ha0 ha ha0' ha').φ ((gwIsoT_e ha0' ha').symm
        (gwIsoT_pi (gwIsoT_P a)
          (gwIsoO_C (gwIsoT_P a₀) (gwIsoO_P a₀ (gwIsoPa_shape a₀ a)) ζ))) := by
  set Q := gwIsoO_P a₀ (gwIsoPa_shape a₀ a)
  set x := (gwIsoT_e ha0' ha').symm (gwIsoT_pi (gwIsoT_P a) (gwIsoO_C (gwIsoT_P a₀) Q ζ))
  have hx : gwIsoT_e ha0' ha' x = gwIsoT_pi (gwIsoT_P a) (gwIsoO_C (gwIsoT_P a₀) Q ζ) :=
    Equiv.apply_symm_apply _ _
  have h := gwIsoPa_isoShape_pi ha0 ha ha0' ha' x hx
  rw [gwIsoO_pi_C] at h
  exact (Equiv.symm_apply_eq _).2 h.symm

/-- **The lift of `⊕_a η ∘ φ_a⁻¹` is the lift of `⊕_a η` composed with `gwIsoO_C`.** -/
lemma gwIsoMix_lift_pull {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (η : S2 → E) (ζ : ℂ) :
    gwIsoMix_pull (β := β) ha0 ha ha0' ha' η
        ((gwIsoT_e ha0 ha).symm (gwIsoT_pi (gwIsoT_P a₀) ζ)) =
      gwIsoG_lift β ha0' ha' η
        (gwIsoO_C (gwIsoT_P a₀) (gwIsoO_P a₀ (gwIsoPa_shape a₀ a)) ζ) := by
  unfold gwIsoMix_pull
  rw [gwIsoMix_isoShape_lift ha0 ha ha0' ha' ζ]
  exact congrArg (gwIsoG_u β a η) ((gwIsoPa_isoShape ha0 ha ha0' ha').φ.symm_apply_apply _)

/-- **`⊕_a η ∘ φ_a⁻¹` is locally `H³` at every point of `S_{a₀}`.** -/
theorem gwIsoMix_pull_sobInvHloc (hβ : IsCutoff β) {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2)
    {η : S2 → E} (hη : GwIsoGSec η) (y : (gwIsoT_surf ha0 ha).S) :
    SobInvHloc 3 (gwIsoMix_pull (β := β) ha0 ha ha0' ha' η) y := by
  set P := gwIsoT_P a₀
  set Q := gwIsoO_P a₀ (gwIsoPa_shape a₀ a)
  refine gwIsoMix_sobInvHloc_of_lift ha0 ha (fun ζ => ?_) y
  have hC := gwIsoO_contDiff_C P Q
  have hC' := gwIsoO_contDiff_C Q P
  have hc := (gwIsoG_sobInvAt_lift ha0' ha' hβ hη (gwIsoO_C P Q ζ)).comp (L₁ := sobInv_Lℂ)
    (ψ := gwIsoO_C P Q) (φ := gwIsoO_C Q P) rfl
    (Eventually.of_forall fun ξ =>
      ⟨hC.contDiffAt, gwIsoO_C_C P Q ξ, hC'.differentiable (by simp) _⟩)
  refine hc.congr (Eventually.of_forall fun ξ => ?_)
  exact (gwIsoMix_lift_pull ha0 ha ha0' ha' η ξ).symm

end Pull

/-! ## 3. `D = W × H^{3,δ₀}_c` -/

section D

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ha" => gwIsoKP_a1_half hF ha1

include hS hδ0 in
/-- **Every `(a, v)` with `a ∈ W` lies in `D`**: `⊕_a η_v ∘ φ_a⁻¹ = ⊕_{a₀} η_w` for some `w` in
the core fibre `K_{a₀}` (the splicing isomorphism `gwIsoIC_exists` at `a₀`). -/
theorem gwIsoMix_mem_D {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (v : SE 0) :
    (a, v) ∈ gwIsoPb_D S j hD hF hβ ha0 ha1 := by
  have hη := gwIsoG_sec_eta hD hS v
  obtain ⟨w, hwK, hw⟩ := gwIsoIC_exists S j hD hS hF hδ0 hβ ha0 ha1
    (gwIsoMix_pull (β := β) ha0 (ha) (gwIsoPa_W_ne hW) hW.2.1 (gwIsoU_eta hD v))
    (gwIsoMix_pull_sobInvHloc ha0 (ha) hβ (gwIsoPa_W_ne hW) hW.2.1 hη)
  refine ⟨hW, w, hwK.2, fun x => ?_⟩
  refine (hw _).trans ?_
  unfold gwIsoMix_pull
  exact congrArg (gwIsoG_u β a (gwIsoU_eta hD v))
    ((gwIsoPa_isoShape ha0 (ha) (gwIsoPa_W_ne hW) hW.2.1).φ.symm_apply_apply x)

include hS hδ0 in
/-- **`D = W × H^{3,δ₀}_c`.** -/
theorem gwIsoMix_D_eq :
    gwIsoPb_D S j hD hF hβ ha0 ha1 = {p : ℂ × SE 0 | p.1 ∈ gwIsoPa_W a₀} := by
  ext p
  refine ⟨fun h => h.1, fun h => ?_⟩
  exact gwIsoMix_mem_D S j hD hS hF hδ0 hβ ha0 ha1 h p.2

include hS hδ0 in
/-- **`D` is open.** -/
theorem gwIsoMix_D_isOpen : IsOpen (gwIsoPb_D S j hD hF hβ ha0 ha1) := by
  rw [gwIsoMix_D_eq S j hD hS hF hδ0 hβ ha0 ha1]
  exact (gwIsoPa_isOpen_W a₀).preimage continuous_fst

include hS hδ0 in
/-- **`D` is a neighbourhood of `(a₀, v₀)` for every `v₀`.** -/
theorem gwIsoMix_D_mem_nhds (v₀ : SE 0) :
    gwIsoPb_D S j hD hF hβ ha0 ha1 ∈ 𝓝 (a₀, v₀) := by
  refine (gwIsoMix_D_isOpen S j hD hS hF hδ0 hβ ha0 ha1).mem_nhds ?_
  rw [gwIsoMix_D_eq S j hD hS hF hδ0 hβ ha0 ha1]
  exact gwIsoPa_mem_W ha0 (ha)

end D

end GWMemoir
