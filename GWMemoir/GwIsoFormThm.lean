import GWMemoir.GwIsoFormIns
import GWMemoir.GwIsoFormBun
import GWMemoir.ComplexTransport

/-!
# Memoir Theorem 1.10 for the self-node family with the bundle of the forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.10 (p. 9), §3.1
(the fibre `H^{2,δ₀}(S, Λ^{0,1} ⊗ u*TQ)` of p. 66, the action of `R(z) = 1/z`, Definition 3.11)
and §3.6 (pp. 91–98), for the self-node family at `sphereNode` with isotropy `ℤ/2` over the core
at the length `φ(|a|) + 2` (`GWMemoir.GwIsoBunThm`).

The bundle data of `GWMemoir.GwIsoBunGen` is built from the forms of class `(2, δ₀)` along the
constant map (`fibreSc`, `GWMemoir.GwIsoFormDense`), all of them: the disc blocks and the neck
blocks.

* `X = fibreSc J A δ h0 hmono`, the `E`-valued `(0,1)`-forms of class `(2, δ₀)` on the nodal
  sphere, anti-linear for `J` at the constant map;
* `L(q) = Π_a(X₀)` for `q = (a, v)` (`gwIsoFI_proj`): on the node pair the image of the hat
  projection `π̂_{ρ(a)}` of Theorem 2.50, the forms on the glued cylinder `Z_a`; away from the
  node the forms are kept; all of `X₀` for `a = 0` (`gwIsoFT_rep_L_zero`);
* `K → O` the pull-back along `q ↦ a` of the strong bundle `R(D ◁ X)`, `R(a, ξ) = (a, Π_a ξ)`;
* `ℤ/2` acting on `X` by the pull-back along `R` (`gwIsoFA_actG`): the chart change of the
  discs on the disc blocks and the exchange of the necks `j`, `πj` on the neck blocks.  This
  block operator is not an involution of the blocks; it is one on the fibre, and `ℤ/2` acts
  there (`GWMemoir.GwIsoFormAct`).

**`memoir_theorem_1_10_gwIsoLen`**: the conclusion of Theorem 1.10 for this bundle, for `E ≠ 0`;
the fibre is not zero and the generator of `ℤ/2` moves a vector of it (`gwIsoFT_exists_ne`).

## Scope

The forms are read in the chart at the constant map `0`: anti-linear for `J(0)` and `E`-valued,
which the bundle charts of §3.6 identify with the forms along the nearby maps.  Over `a ≠ 0` the
fibre is the model of the forms on `S_a` given by the projection `Π_a`, as in the memoir's
charts of the bundle.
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
variable (om : SymplecticForm E E) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "HFD" => gwIsoFD_formsDense J hF hS δ h0 hmono
local notation "UC" => gwIsoLF_UC om S j hD hS hF hδ0 hδ hβ
local notation "HB" => gwIsoLF_UC_hasClassUniformizers om S j hD hS hF hδ0 hδ hβ
local notation "H313" => gwIsoLTC_theorem_3_13 om S j hD hS hF hδ0 hδ hβ
local notation "HCS" => gwIsoLRed_csClosed om S j hD hS hF hδ0 hδ hβ
local notation "HPF" => gwIsoLRed_pointFinite om S j hD hS hF hδ0 hδ hβ
local notation "TT" => gwIsoLRed_T om S j hD hS hF hδ0 hδ hβ
local notation "H322" => gwIsoLRed_theorem_3_22 om S j hD hS hF hδ0 hδ hβ (TT)
local notation "H16" => gwIsoLRed_theorem_1_6_sc om S j hD hS hF hδ0 hδ hβ (TT)
local notation "SZ" => gwPolyfoldConstruction (HB) (H313) (HCS) (HPF) (H322) (H16)

variable (δ h0 hmono) in
/-- **The family of the forms**: `X = fibreSc`, `r = a₁`, `P_a = Π_a` (`gwIsoFI_proj`), `ℤ/2`
acting by the pull-back along `R` (`gwIsoFA_actG`). -/
def gwIsoFT_fam : GwIsoFormFam where
  X := fibreSc J A δ h0 hmono (HFD)
  r := gwIsoKP_a1 A hF
  r_pos := gwIsoKP_a1_pos hF
  P := gwIsoFI_proj J S j hβ hF hS (HFD)
  smooth := gwIsoFI_proj_isScSmooth J S j hβ hF hS (HFD)
  idem _ h x := gwIsoFI_proj_idem J S j hβ hF hS (HFD) h x
  zero x := gwIsoFI_proj_zero J S j hβ hF hS (HFD) 0 x
  act := gwIsoFA_actG J A S δ h0 hmono (HFD)
  act_one x := gwIsoFA_actG_one J A S δ h0 hmono (HFD) 0 x
  act_mul g h x := gwIsoFA_actG_mul J A S δ h0 hmono (HFD) g h 0 x
  comm g a x := gwIsoFI_proj_actG J S j hβ hF hS (HFD) g a 0 x

local notation "FAM" => gwIsoFT_fam J S j δ h0 hmono hS hF hβ

/-- **The bundle data of `GWMemoir.GwIsoBunGen` built from the forms**: the strong bundle
`K → O` with fibre `Π_a(X₀)` over `q = (a, v)`, `ℤ/2` acting by the pull-back along `R`. -/
def gwIsoFT_data : GwIsoBunData (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).toUniformizer
    (gwIsoFB_F (FAM)) :=
  gwIsoFB_data om S j hD hS hF hδ0 hδ hβ (FAM) le_rfl

/-- Over the nodal parameter `a = 0` the fibre `L(q)` is all of `F`. -/
theorem gwIsoFT_rep_L_zero {q : (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).O}
    (hq : q.down.1.1 = 0) : (gwIsoFT_data om J S j hD hS hF hδ0 hδ hβ).rep.L q = ⊤ :=
  gwIsoFB_rep_L_zero om S j hD hS hF hδ0 hδ hβ (FAM) hq

/-- **The fibre is not zero, and the generator of `ℤ/2` moves a vector of it**, for `E ≠ 0`. -/
theorem gwIsoFT_exists_ne [Nontrivial E] :
    ∃ v : gwIsoFB_F (FAM), v ≠ 0 ∧
      (gwIsoFT_data om J S j hD hS hF hδ0 hδ hβ).rep.act (ULift.up (Multiplicative.ofAdd 1)) v ≠
        v := by
  obtain ⟨x, hx, hg⟩ := gwIsoFI_exists_ne J S j hF hS (HFD)
  exact ⟨ULift.up x, fun h => hx (congrArg ULift.down h), fun h => hg (congrArg ULift.down h)⟩

include hS hδ in
/-- **Memoir Theorem 1.10 for the self-node family (core at the length of `Ψ`) with the bundle of
the forms**, for `E ≠ 0`: the bundle `|P| : |W| → Z` of `GWMemoir.GwIsoBunGen` for
`gwIsoFT_data` (fibre `Π_a(X₀)` over `Ψ(a, v)`, `X` the `(0,1)`-forms of class `(2, δ₀)`, `ℤ/2`
acting by the pull-back along `R`) carries a strong polyfold bundle structure over the polyfold
structure of `Z`, independent of the covering family. -/
theorem memoir_theorem_1_10_gwIsoLen [Nontrivial E] :
    ∃ (hZ : (SZ).IsZhou)
      (W : StrongPolyfoldBundle (gwIsoBun_V (gwIsoBunL_surj om S j hD hS hF hδ0 hδ hβ)
        (gwIsoFT_data om J S j hD hS hF hδ0 hδ hβ)).proj.orbitMap),
      W.polyfold = (SZ).polyfoldClass hZ ∧
      ∀ c : (ofProposition_3_39 (gwIsoBun_Fb (gwIsoBunL_surj om S j hD hS hF hδ0 hδ hβ)
          (gwIsoFT_data om J S j hD hS hF hδ0 hδ hβ) (SZ)
          (gwIsoBunL_mem om S j hD hS hF hδ0 hδ hβ))
          (gwIsoBunL_proposition_3_39 om S j hD hS hF hδ0 hδ hβ
            (gwIsoFT_data om J S j hD hS hF hδ0 hδ hβ))).BundleCoveringFamily,
        W = bundleOf hZ (isEffective_toPolyfoldConstruction _
          (gwIsoLRed_locallyFaithful om S j hD hS hF hδ0 hδ hβ)) _ c :=
  memoir_theorem_1_10_gwIsoLen_partial om S j hD hS hF hδ0 hδ hβ
    (gwIsoFT_data om J S j hD hS hF hδ0 hδ hβ)

end Len

/-- The hypothesis `J` of `memoir_theorem_1_10_gwIsoLen` can be met, on `E = ℝ⁴` (`jR4`); the
atlas, `S`, `hS`, `hF` and `hD` are met on every `E` (`gwIsoKW_exists_atlas`,
`gwIsoKD_sectionsDense`). -/
theorem gwIsoFT_J_nonempty : Nonempty (AlmostComplexStructure Euc4 Euc4) := ⟨jR4⟩

end GWMemoir
