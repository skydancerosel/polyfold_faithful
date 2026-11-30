import GWMemoir.GwIsoLenRho
import GWMemoir.GwIsoFullCore

/-!
# The sc-smooth splicing at the length of the uniformizer, at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.2 (splicings, p. 31),
§2.4 (Theorem 2.49, p. 50) and §3.1 (the splicing core `K = {(a, η) | π_a(η) = η}` of p. 68, the
action of Definition 3.11), at the nodal pair `{e₂, -e₂}` of `sphereNode`.

The core `gwIsoFC_K` (`GWMemoir.GwIsoFullCore`) is the anti-gluing at the length
`L = φ(|a|) + 2` of `Ψ` on the atlas node pairs.  The splicing projection at that length is the
projection of Theorem 2.49 at the parameter `ρ(a)` of `GWMemoir.GwIsoLenRho`, which has the twist
of `a` and `φ(|ρ(a)|) = φ(|a|) + 2`.  Since `ρ` is `C^∞` and `|ρ(a)| ≤ |a|`, the sc-smoothness
and the projection property come from those at length `φ(|a|)` by the chain rule, with the same
density hypothesis `SectionsDense` (`gwIsoKD_sectionsDense` provides it).

* `gwIsoLS_piSc_rho`: on a node pair, `π_{ρ(a)}` at length `φ(|ρ(a)|)` is `π_a` at length `L`.
* `gwIsoLS_proj a = gwIsoKS_proj (ρ(a))` on `SE₀ = H^{3,δ₀}_c`; **`gwIsoLS_proj_isScSmooth`**.
* **`gwIsoLS_splicing`**: the sc-smooth splicing `(π, SE, {|a| < a₁})` at the length `L`.
* **`gwIsoLS_core_iff`**: its points over `a` are those of `gwIsoFC_K`;
  `gwIsoLS_isScRetract_core`: the core is an sc-smooth retract.
* **`gwIsoLS_actG_proj`**, `gwIsoLS_core_actG`: `π_a` commutes with `ℤ/2`, so the core is
  invariant.
* `gwIsoLS_witness`: for every `u` and `e ≠ 0` there is an atlas on which, for every weight
  sequence with `0 < δ₀ < 2π` and given the density, the core contains over every `|a| < a₁` a
  vector `v ≠ 0` with `R v = -v ≠ v`, together with `R v`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist piSc piLvl two_le_glLength)

/-! ## 1. On a node pair -/

section Pair

variable {δ : ℕ → ℝ} (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

lemma gwIsoLS_piLvl_congr {R R' : ℝ} (h : R = R') (hR : 2 ≤ R) (hR' : 2 ≤ R') (ϑ : ℝ) (m : ℕ) :
    piLvl δ h0 hmono hβ hR ϑ m = piLvl δ h0 hmono hβ hR' ϑ m := by
  subst h; rfl

variable (δ) in
/-- **On a node pair, `π_{ρ(a)}` at length `φ(|ρ(a)|)` is `π_a` at the length `φ(|a|) + 2`.** -/
theorem gwIsoLS_piSc_rho {a : ℂ} (ha : ‖a‖ < 1 / 2) (x : (Neck.scPair δ h0 hmono) 0) :
    piSc δ h0 hmono hβ (gwIsoLen_rho a, x) = gwIsoFC_piSc δ h0 hmono hβ (a, x) := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [gwIsoLen_rho_zero, Neck.piSc_zero]
    simp [gwIsoFC_piSc]
  · have h := gwIsoLen_rho_small ⟨ha0, ha⟩
    simp only [piSc, gwIsoFC_piSc, dif_pos h, dif_pos (show a ≠ 0 ∧ ‖a‖ < 1 / 2 from ⟨ha0, ha⟩)]
    rw [gwIsoLS_piLvl_congr h0 hmono hβ (gwIsoLen_glLength ha0) _ (gwIsoFC_two_le ⟨ha0, ha⟩),
      gwIsoLen_glTwist]

end Pair

/-! ## 2. The splicing -/

section Splice

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {u : S2 → E} {A : SectionAtlas (E := E) sphereNode u} (S : gwIso_Sym A) (j : Fin A.nn)
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
  (hF : gwIsoKI_Far A) (hD : SectionsDense A δ h0 hmono)

local notation "SE" => sectionSc A δ h0 hmono hD

/-- **The splicing projection at the length `φ(|a|) + 2`** on `SE₀`: `gwIsoKS_proj` at `ρ(a)`. -/
def gwIsoLS_proj (a : ℂ) : SE 0 →L[ℝ] SE 0 := gwIsoKS_proj S j hβ hF hD (gwIsoLen_rho a)

lemma gwIsoLS_proj_val (a : ℂ) (v : SE 0) :
    (gwIsoLS_proj S j hβ hF hD a v).1 = gwIsoKP_proj S j hβ hF (gwIsoLen_rho a) v.1 :=
  gwIsoKS_proj_val S j hβ hF hD _ v

theorem gwIsoLS_proj_zero (v : SE 0) : gwIsoLS_proj S j hβ hF hD 0 v = v := by
  rw [gwIsoLS_proj, gwIsoLen_rho_zero, gwIsoKS_proj_zero]

lemma gwIsoLS_rho_lt {a : ℂ} (h : ‖a‖ < gwIsoKP_a1 A hF) :
    ‖gwIsoLen_rho a‖ < gwIsoKP_a1 A hF :=
  (gwIsoLen_norm_rho_le a).trans_lt h

/-- `π_a ∘ π_a = π_a` on `SE₀` for `|a| < a₁`. -/
theorem gwIsoLS_proj_idem {a : ℂ} (h : ‖a‖ < gwIsoKP_a1 A hF) :
    (gwIsoLS_proj S j hβ hF hD a).comp (gwIsoLS_proj S j hβ hF hD a) =
      gwIsoLS_proj S j hβ hF hD a :=
  gwIsoKS_proj_idem S j hβ hF hD (gwIsoLS_rho_lt hF h)

/-- `(a, v) ↦ (ρ(a), v)` is sc-smooth on `{|a| < a₁} ⊂ ℂ ⊕ SE`. -/
lemma gwIsoLS_rhoMap_isScSmooth :
    IsScSmooth (E := linFamDom SE) (F := linFamDom SE) (linFamU SE (gwIsoKP_a1 A hF))
      fun p : (linFamDom SE) 0 => ((gwIsoLen_rho p.1, p.2) : (linFamDom SE) 0) := by
  have hU : IsScDomain (linFamDom SE) (linFamU SE (gwIsoKP_a1 A hF)) := isScDomain_linFamU
  have hr : IsScSmooth (E := linFamDom SE) (F := ScBanach.const ℂ)
      (linFamU SE (gwIsoKP_a1 A hF)) fun p : (linFamDom SE) 0 => gwIsoLen_rho p.1 :=
    IsScSmooth.of_contDiffOn_finiteDimensional hU
      (gwIsoLen_rho_contDiff.comp contDiff_fst).contDiffOn
  exact IsScSmooth.scPair hU hr (((ScBanach.const ℂ).prodSndOp SE).isScSmooth hU)

/-- **`(a, v) ↦ π_a v` at the length `φ(|a|) + 2` is sc-smooth** on `{|a| < a₁} ⊂ ℂ ⊕ SE`, for
`δ₀ > 0`: the chain rule with `gwIsoKS_proj_isScSmooth` and the `C^∞` map `ρ`. -/
theorem gwIsoLS_proj_isScSmooth (hδ0 : 0 < δ 0) :
    IsScSmooth (linFamU SE (gwIsoKP_a1 A hF)) fun p : (linFamDom SE) 0 =>
      gwIsoLS_proj S j hβ hF hD p.1 p.2 := by
  have hU : IsScDomain (linFamDom SE) (linFamU SE (gwIsoKP_a1 A hF)) := isScDomain_linFamU
  have hM : MapsTo (fun p : (linFamDom SE) 0 => ((gwIsoLen_rho p.1, p.2) : (linFamDom SE) 0))
      (linFamU SE (gwIsoKP_a1 A hF)) (linFamU SE (gwIsoKP_a1 A hF)) := fun p hp =>
    show ‖gwIsoLen_rho p.1‖ < gwIsoKP_a1 A hF from gwIsoLS_rho_lt hF hp
  have h := (gwIsoKS_proj_isScSmooth S j hβ hF hD hδ0).comp hU hU
    (gwIsoLS_rhoMap_isScSmooth hF hD) hM
  exact h

/-- **The sc-smooth splicing at the self-node at the length `φ(|a|) + 2` of `Ψ`**:
`(π, H^{3,δ₀}_c, {|a| < a₁})`. -/
def gwIsoLS_splicing (hδ0 : 0 < δ 0) : ScSplicing (ScBanach.const ℂ) SE univ where
  V := gwIsoKS_ball hF
  proj := gwIsoLS_proj S j hβ hF hD
  relOpen := gwIsoKS_ball_relOpen hF
  idem a ha := gwIsoLS_proj_idem S j hβ hF hD ha
  isScSmooth := by
    rw [gwIsoKS_ball_prod]
    exact gwIsoLS_proj_isScSmooth S j hβ hF hD hδ0

/-- `(ρ(a), v) ∈ gwIsoK_K` exactly when `(a, v) ∈ gwIsoFC_K`, for `|a| < 1/2`. -/
theorem gwIsoLS_K_rho {a : ℂ} (ha : ‖a‖ < 1 / 2) (v : (blocks A δ h0 hmono) 0) :
    (gwIsoLen_rho a, v) ∈ gwIsoK_K S j δ h0 hmono hβ ↔ (a, v) ∈ gwIsoFC_K S j δ h0 hmono hβ := by
  have hr : ‖gwIsoLen_rho a‖ < 1 / 2 := (gwIsoLen_norm_rho_le a).trans_lt ha
  simp only [gwIsoK_K, gwIsoFC_K, mem_ofPred_eq, hr, ha, true_and,
    gwIsoLS_piSc_rho δ h0 hmono hβ ha]

/-- **The core of the splicing is the core `gwIsoFC_K` at the length `φ(|a|) + 2`**, over
`|a| < a₁`. -/
theorem gwIsoLS_core_iff (hδ0 : 0 < δ 0) (a : ℂ) (v : SE 0) :
    (a, v) ∈ (gwIsoLS_splicing S j hβ hF hD hδ0).core ↔
      ‖a‖ < gwIsoKP_a1 A hF ∧ (a, v.1) ∈ gwIsoFC_K S j δ h0 hmono hβ := by
  have e : (a, v) ∈ (gwIsoLS_splicing S j hβ hF hD hδ0).core ↔
      ‖a‖ < gwIsoKP_a1 A hF ∧ (gwIsoLen_rho a, v) ∈ (gwIsoKS_splicing S j hβ hF hD hδ0).core :=
    ⟨fun h => ⟨h.1, gwIsoLS_rho_lt hF h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [e]
  refine and_congr_right fun h => ?_
  rw [gwIsoKS_core_iff, gwIsoLS_K_rho S j hβ (gwIsoKP_a1_half hF h)]
  exact and_iff_right (gwIsoLS_rho_lt hF h)

lemma gwIsoLS_core_lt (hδ0 : 0 < δ 0) {p : ℂ × SE 0}
    (hp : p ∈ (gwIsoLS_splicing S j hβ hF hD hδ0).core) : ‖p.1‖ < 1 / 2 :=
  gwIsoKP_a1_half hF hp.1

/-- **The core of the splicing at the length `φ(|a|) + 2` is an sc-smooth retract** of
`ℂ ⊕ H^{3,δ₀}_c`. -/
theorem gwIsoLS_isScRetract_core (hδ0 : 0 < δ 0) :
    IsScRetract ((ScBanach.const ℂ).prod SE) (univ ×ˢ univ)
      (gwIsoLS_splicing S j hβ hF hD hδ0).core :=
  (gwIsoLS_splicing S j hβ hF hD hδ0).isScRetract_core

/-- **`π_a` commutes with the action of `ℤ/2 = Aut(u)`** on `SE₀`, every `a`. -/
theorem gwIsoLS_actG_proj (g : Multiplicative (ZMod 2)) (a : ℂ) (x : SE 0) :
    gwIsoLS_proj S j hβ hF hD a (gwIso_actG A S δ h0 hmono g 0 x) =
      gwIso_actG A S δ h0 hmono g 0 (gwIsoLS_proj S j hβ hF hD a x) :=
  gwIsoKS_actG_proj S j hβ hF hD g _ x

/-- **The action of `ℤ/2` preserves the core of the splicing.** -/
theorem gwIsoLS_core_actG (hδ0 : 0 < δ 0) (g : Multiplicative (ZMod 2)) {a : ℂ} {x : SE 0}
    (hx : (a, x) ∈ (gwIsoLS_splicing S j hβ hF hD hδ0).core) :
    (a, gwIso_actG A S δ h0 hmono g 0 x) ∈ (gwIsoLS_splicing S j hβ hF hD hδ0).core := by
  obtain ⟨ha, he⟩ := hx
  refine ⟨ha, ?_⟩
  change gwIsoLS_proj S j hβ hF hD a (gwIso_actG A S δ h0 hmono g 0 x) =
    gwIso_actG A S δ h0 hmono g 0 x
  rw [gwIsoLS_actG_proj]
  exact congrArg _ he

/-- The point `(0, 0)` lies in the core. -/
lemma gwIsoLS_zero_mem (hδ0 : 0 < δ 0) :
    ((0 : ℂ), (0 : SE 0)) ∈ (gwIsoLS_splicing S j hβ hF hD hδ0).core :=
  ⟨by change ‖(0 : ℂ)‖ < gwIsoKP_a1 A hF; rw [norm_zero]; exact gwIsoKP_a1_pos hF, map_zero _⟩

/-- A vector fixed by `π_b` for every `|b| < a₁` lies in every fibre of the core. -/
lemma gwIsoLS_mem_of_fixed (hδ0 : 0 < δ 0) {w : SE 0}
    (hw : ∀ b : ℂ, ‖b‖ < gwIsoKP_a1 A hF → gwIsoKS_proj S j hβ hF hD b w = w) {a : ℂ}
    (ha : ‖a‖ < gwIsoKP_a1 A hF) : (a, w) ∈ (gwIsoLS_splicing S j hβ hF hD hδ0).core :=
  ⟨ha, hw _ (gwIsoLS_rho_lt hF ha)⟩

end Splice

/-! ## 3. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Witness for the splicing at the length `φ(|a|) + 2`**: for every `u` and every `e ≠ 0` there
are an `R`-symmetric atlas with `gwIsoKI_Far` and a neck `j` such that, for every weight sequence
with `0 < δ₀ < 2π`, every cut-off and given the density of the smooth sections, the core of
`gwIsoLS_splicing` contains over every `|a| < a₁` a vector `v ≠ 0` with `R v = -v ≠ v`, together
with `R v`. -/
theorem gwIsoLS_witness (u : S2 → E) (e : E) (he : e ≠ 0) :
    ∃ A : SectionAtlas (E := E) sphereNode u, ∃ S : gwIso_Sym A, ∃ j : Fin A.nn,
      ∃ hF : gwIsoKI_Far A,
      ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ0 : 0 < δ 0),
      δ 0 < 2 * Real.pi → ∀ {β : ℝ → ℝ} (hβ : IsCutoff β) (hD : SectionsDense A δ h0 hmono),
      ∃ v : (sectionSc A δ h0 hmono hD) 0, v ≠ 0 ∧
        gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 v = -v ∧
        gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 v ≠ v ∧
        ∀ a : ℂ, ‖a‖ < gwIsoKP_a1 A hF →
          (a, v) ∈ (gwIsoLS_splicing S j hβ hF hD hδ0).core ∧
          (a, gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 v) ∈
            (gwIsoLS_splicing S j hβ hF hD hδ0).core := by
  obtain ⟨A, S, j, hF, hw⟩ := gwIsoKS_witness u e he
  refine ⟨A, S, j, hF, fun δ h0 hmono hδ0 hδ β hβ hD => ?_⟩
  obtain ⟨v, hv0, hT, hTne, hP⟩ := hw δ h0 hmono hδ0 hδ hβ hD
  refine ⟨v, hv0, hT, hTne, fun a ha => ⟨?_, ?_⟩⟩
  · exact ⟨ha, (hP _ (gwIsoLS_rho_lt hF ha)).1.2⟩
  · exact ⟨ha, (hP _ (gwIsoLS_rho_lt hF ha)).2.2⟩

end Witness

end GWMemoir
