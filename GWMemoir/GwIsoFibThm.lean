import GWMemoir.GwIsoFibBun

/-!
# Memoir Theorem 1.10 for the self-node family with the bundle of the node pair of the forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.10 (p. 9) and
§3.6 (pp. 91–98), for the self-node family at `sphereNode` with isotropy `ℤ/2` over the core at
the length `φ(|a|) + 2` (`GWMemoir.GwIsoBunThm`).

The bundle data `D` of `GWMemoir.GwIsoBunGen` is built from the hat gluing of Theorem 2.50 at
the self-node (`GWMemoir.GwIsoFibBun`):

* `F = ULift F₀`, `F₀ = ∏_{k < dim E} (H^{2,δ₀}(ℝ⁺ × S¹) ⊕ H^{2,δ₀}(ℝ⁻ × S¹))`, the node pair of
  an `E`-valued `(0,1)`-form read on `∂_s`;
* `L(q) = π̂_{ρ(a)}(F₀) = ker ⊖̂_{ρ(a)}` for `q = (a, v)`: the forms on the glued cylinder `Z_a`
  under `⊕̂_{ρ(a)}`, all of `F₀` for `a = 0` (`gwIsoFib_rep_L_zero`);
* `K → O` the pull-back along `q ↦ a` of the strong bundle `R(D ◁ F₀)`,
  `R(a, ξ) = (a, π̂_{ρ(a)} ξ)`, a strong bundle retraction by Theorem 2.50(2);
* `ℤ/2` acting on `F` by the pull-back along `R(z) = 1/z`,
  `T(ξ⁺, ξ⁻) = (-ξ⁻(-s, -t), -ξ⁺(-s', -t'))`, which commutes with every `π̂_a`.

**`memoir_theorem_1_10_gwIsoLen_partial_fib`**: the conclusion of Theorem 1.10 for this bundle.

## Scope

The memoir's fibre over `Ψ(a, v)` is the whole space of `H^{2,δ₀}` `(0,1)`-forms along the map,
on the nodal sphere for `a = 0` and on `S_a` for `a ≠ 0`.  The bundle here carries the part of
the fibre that the hat gluing changes, the node pair on the two half-cylinders at the node.  The
part of the forms away from the node, where `π̂` is the identity and `ℤ/2` acts by the chart
change of the discs, is not included.  So this is Theorem 1.10 for the bundle of the node pair
of the forms, kept under the name `_partial`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT

noncomputable section

namespace GWMemoir

open Neck BasicConstruction StrongBundle

section Len

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "FP" => gwIsoFib_FP (Module.finrank ℝ E) δ h0 hmono
local notation "SW" => gwIsoFib_swG (Module.finrank ℝ E) δ h0 hmono
local notation "UC" => gwIsoLF_UC om S j hD hS hF hδ0 hδ hβ
local notation "HB" => gwIsoLF_UC_hasClassUniformizers om S j hD hS hF hδ0 hδ hβ
local notation "H313" => gwIsoLTC_theorem_3_13 om S j hD hS hF hδ0 hδ hβ
local notation "HCS" => gwIsoLRed_csClosed om S j hD hS hF hδ0 hδ hβ
local notation "HPF" => gwIsoLRed_pointFinite om S j hD hS hF hδ0 hδ hβ
local notation "TT" => gwIsoLRed_T om S j hD hS hF hδ0 hδ hβ
local notation "H322" => gwIsoLRed_theorem_3_22 om S j hD hS hF hδ0 hδ hβ (TT)
local notation "H16" => gwIsoLRed_theorem_1_6_sc om S j hD hS hF hδ0 hδ hβ (TT)
local notation "SZ" => gwPolyfoldConstruction (HB) (H313) (HCS) (HPF) (H322) (H16)

variable (E δ h0 hmono) in
/-- The Banach space `F = ULift F₀` of the node pairs of the forms. -/
abbrev gwIsoFib_F : Type 1 := ULift.{1} ((FP) 0)

/-- **The fibres and the action**: `L(q) = π̂_{ρ(a)}(F₀)` for `q = (a, v)`, and `ℤ/2` acting on
`F` by the pull-back along `R`. -/
def gwIsoFib_rep : GwIsoBunRep (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).toUniformizer
    (gwIsoFib_F E δ h0 hmono) where
  L q := gwIsoFib_LU (Module.finrank ℝ E) δ h0 hmono hβ q.down.1.1
  isClosed_L _ := (gwIsoFib_isClosed_L (Module.finrank ℝ E) δ h0 hmono hβ _).preimage
    ContinuousLinearEquiv.ulift.continuous
  act g := ((ContinuousLinearEquiv.ulift.symm : (FP) 0 ≃L[ℝ] gwIsoFib_F E δ h0 hmono) :
      (FP) 0 →L[ℝ] gwIsoFib_F E δ h0 hmono).comp ((SW g.down 0).comp
    ((ContinuousLinearEquiv.ulift : gwIsoFib_F E δ h0 hmono ≃L[ℝ] (FP) 0) :
      gwIsoFib_F E δ h0 hmono →L[ℝ] (FP) 0))
  act_one v := congrArg ULift.up (gwIsoFib_swG_one (Module.finrank ℝ E) δ h0 hmono 0 v.down)
  act_mul g h v := congrArg ULift.up
    (gwIsoFib_swG_mul (Module.finrank ℝ E) δ h0 hmono g.down h.down 0 v.down)
  act_mem g _ _ hv := gwIsoFib_swG_mem_L (Module.finrank ℝ E) δ h0 hmono hβ g.down hv

/-- **The bundle data of `GWMemoir.GwIsoBunGen` built from the hat gluing**: the strong bundle
`K → O` with fibre `π̂_{ρ(a)}(F₀)` over `q = (a, v)`, `ℤ/2` acting by the pull-back along `R`. -/
def gwIsoFib_data : GwIsoBunData (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).toUniformizer
    (gwIsoFib_F E δ h0 hmono) where
  rep := gwIsoFib_rep om S j hD hS hF hδ0 hδ hβ
  K := gwIsoFib_K S j hD hF hδ0 hβ
  p := pullbackProj (gwIsoFib_pD (Module.finrank ℝ E) δ h0 hmono hβ)
    (gwIsoFib_par S j hD hF hδ0 hβ)
  addK := pullbackFiber_addCommGroup (gwIsoFib_pD (Module.finrank ℝ E) δ h0 hmono hβ)
    (gwIsoFib_par S j hD hF hδ0 hβ)
  modK := pullbackFiber_module (gwIsoFib_pD (Module.finrank ℝ E) δ h0 hmono hβ)
    (gwIsoFib_par S j hD hF hδ0 hβ)
  B := gwIsoFib_B S j hD hF hδ0 hβ
  actK := gwIsoFib_mulAction S j hD hF hδ0 hβ
  p_smul _ _ := rfl
  isStrongBundleMap_smul := gwIsoFib_isStrongBundleMap_smul S j hD hF hδ0 hβ
  fiber := gwIsoFib_fiber S j hD hF hδ0 hβ
  fiber_smul _ _ := rfl

/-- Over the nodal parameter `a = 0` the fibre `L(q)` is all of `F`. -/
theorem gwIsoFib_rep_L_zero {q : (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).O} (hq : q.down.1.1 = 0) :
    (gwIsoFib_rep om S j hD hS hF hδ0 hδ hβ).L q = ⊤ := by
  change gwIsoFib_LU (Module.finrank ℝ E) δ h0 hmono hβ q.down.1.1 = ⊤
  rw [hq]
  exact eq_top_iff.2 fun v _ => (gwIsoFib_mem_LU (Module.finrank ℝ E) δ h0 hmono hβ).2
    ((gwIsoFib_L_zero (Module.finrank ℝ E) δ h0 hmono hβ).symm ▸ Submodule.mem_top)

/-- The nodal point `q₀ = (0, 0)` of the core lies over `a = 0`. -/
theorem gwIsoFib_rep_L_o0 :
    (gwIsoFib_rep om S j hD hS hF hδ0 hδ hβ).L (ULift.up (gwIsoLF_o0 S j hD hF hδ0 hβ)) = ⊤ :=
  gwIsoFib_rep_L_zero om S j hD hS hF hδ0 hδ hβ rfl

/-- The generator of `ℤ/2` acts on `F` by the pull-back along `R` in every coordinate. -/
theorem gwIsoFib_rep_act_gen (v : gwIsoFib_F E δ h0 hmono) :
    (gwIsoFib_rep om S j hD hS hF hδ0 hδ hβ).act (ULift.up (Multiplicative.ofAdd 1)) v =
      ULift.up (gwIsoFib_swapFP (Module.finrank ℝ E) δ h0 hmono 0 v.down) := by
  change ULift.up (SW (Multiplicative.ofAdd 1) 0 v.down) = _
  rcases gwIsoFib_swG_cases (Module.finrank ℝ E) δ h0 hmono (Multiplicative.ofAdd 1) 0 with
    ⟨h, -⟩ | ⟨-, e⟩
  · exact absurd h gwIso_one_ne_zero
  · rw [e]

include hS hδ in
/-- **Memoir Theorem 1.10 for the self-node family (core at the length of `Ψ`) with the bundle of
the node pair of the forms**, for `E ≠ 0`: the bundle `|P| : |W| → Z` of
`GWMemoir.GwIsoBunGen` for `gwIsoFib_data` (fibre `π̂_{ρ(a)}(F₀)` over `Ψ(a, v)`, `ℤ/2` acting by
the pull-back along `R`) carries a strong polyfold bundle structure over the polyfold structure
of `Z`, independent of the covering family. -/
theorem memoir_theorem_1_10_gwIsoLen_partial_fib [Nontrivial E] :
    ∃ (hZ : (SZ).IsZhou)
      (W : StrongPolyfoldBundle (gwIsoBun_V (gwIsoBunL_surj om S j hD hS hF hδ0 hδ hβ)
        (gwIsoFib_data om S j hD hS hF hδ0 hδ hβ)).proj.orbitMap),
      W.polyfold = (SZ).polyfoldClass hZ ∧
      ∀ c : (ofProposition_3_39 (gwIsoBun_Fb (gwIsoBunL_surj om S j hD hS hF hδ0 hδ hβ)
          (gwIsoFib_data om S j hD hS hF hδ0 hδ hβ) (SZ) (gwIsoBunL_mem om S j hD hS hF hδ0 hδ hβ))
          (gwIsoBunL_proposition_3_39 om S j hD hS hF hδ0 hδ hβ
            (gwIsoFib_data om S j hD hS hF hδ0 hδ hβ))).BundleCoveringFamily,
        W = bundleOf hZ (isEffective_toPolyfoldConstruction _
          (gwIsoLRed_locallyFaithful om S j hD hS hF hδ0 hδ hβ)) _ c :=
  memoir_theorem_1_10_gwIsoLen_partial om S j hD hS hF hδ0 hδ hβ
    (gwIsoFib_data om S j hD hS hF hδ0 hδ hβ)

end Len

end GWMemoir
