import GWMemoir.P1NSmInv13
import GWMemoir.P1NSmTo16

/-!
# The inverse chart map `Ψ_sm → N_s`: the far part and the core

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and
Lemma 3.17 (pp. 72–74), for the inverse of the chart map `τ : N_s → Ψ_sm` of
`GWMemoir.P1NSmTo2`.

* `p1nseFar`: the sc-operator from the blocks of an atlas of `sphere3` at `u = id` to the blocks
  of `p1NAtlas`, the reading in `ℝ³` (`p1nseMi`), the constant transfer to the first sphere with
  the cut-off `φ = 1 - cut(9/10, 19/20)` (`t4kk_transIn_side`), and the reading of `ℝ³` in the
  charts of the first sphere (`p1nseMp`); **`p1nse_far_isRep`**: it maps the representatives of a
  tangent field `F` vanishing at height `≥ 9/10` to those of `F` on the first sphere and `0` on
  the second; its neck blocks are `0` (`p1nseFar_snd`).
* **`p1nse_proj_of_saK`**: a point of `E_{u₀}` satisfying the core condition `SaK` over
  `0 < |a| < a₁` is fixed by the splicing projection `p1NProj a`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The far part -/

section Far

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (As : SectionAtlas (E := E2) sphere3 ncMU) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

/-- The constant transfer of `ℝ³`-valued sections to the first sphere, with the cut-off
`φ = 1 - cut(9/10, 19/20)` (`t4kk_transIn_side`). -/
def p1nseTr : ScOperator (blocks (p1nsCst E3 As) δs h0s hmonos) (blocks (p1nsCst E3 A) δ h0 hmono) :=
  (t4kk_transIn_side (p1nsCst E3 As) δs h0s hmonos (p1nsCst E3 A) δ h0 hmono
    (p1nsCst_isStdNeck hA) true p1nsPhi p1nsPhi_near).choose

lemma p1nseTr_spec (ξ : S2 → E3) (x : (blocks (p1nsCst E3 As) δs h0s hmonos) 0)
    (hx : IsRep (A := p1nsCst E3 As) ξ x) :
    IsRep (A := p1nsCst E3 A) (t4kkExt true (fun y => p1nsPhi y • ξ y))
      (p1nseTr hA δ h0 hmono As δs h0s hmonos 0 x) :=
  (t4kk_transIn_side (p1nsCst E3 As) δs h0s hmonos (p1nsCst E3 A) δ h0 hmono
    (p1nsCst_isStdNeck hA) true p1nsPhi p1nsPhi_near).choose_spec ξ x hx

/-- **The far part**: `p1nseMp ∘ p1nseTr ∘ p1nseMi`. -/
def p1nseFar : ScOperator (blocks As δs h0s hmonos) (blocks (p1NAtlas A hA) δ h0 hmono) :=
  (p1nseMp hA δ h0 hmono).comp
    ((p1nseTr hA δ h0 hmono As δs h0s hmonos).comp (p1nseMi As δs h0s hmonos))

/-- The neck blocks of the far part are `0`. -/
lemma p1nseFar_snd (v : (blocks As δs h0s hmonos) 0) :
    (p1nseFar hA δ h0 hmono As δs h0s hmonos 0 v).2 = 0 :=
  p1nsMul_neck (A := p1nsCst E3 A) (A' := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
    (p1nseMpa A hA) (contDiff_p1nseMpa hA) (tsupport_p1nseMpa hA) _

/-- **The far part maps the representatives of `F` to those of `F ⊔ 0`**, for a tangent field
`F` of `S²` vanishing at height `≥ 9/10` (with `s₀ = 1`). -/
theorem p1nse_far_isRep (hs : ∀ j, A.s0 j = 1) {F : S2 → E2}
    (hF : ∀ y, 9 / 10 ≤ p1nsHt y → F y = 0) {v : (blocks As δs h0s hmonos) 0}
    (hv : IsRep (A := As) F v) :
    IsRep (A := p1NAtlas A hA) (p1nseF0 F) (p1nseFar hA δ h0 hmono As δs h0s hmonos 0 v) := by
  have h1 := p1nseMi_isRep As δs h0s hmonos hv
  have h2 := p1nseTr_spec hA δ h0 hmono As δs h0s hmonos _ _ h1
  have e : t4kkExt true (fun y => p1nsPhi y • incD y (F y)) = p1nseIF F := by
    funext x
    rcases x with y | y
    · change p1nsPhi y • incD y (F y) = incD y (F y)
      by_cases hy : p1nsHt y ≤ 9 / 10
      · rw [p1nsPhi_eq_one hy, one_smul]
      · rw [hF y (le_of_lt (not_le.1 hy)), map_zero, smul_zero]
    · rfl
  rw [e] at h2
  exact p1nseMp_isRep hA δ h0 hmono hs (fun w hw => hF _ (p1ns_ht_neck hw)) h2

end Far

/-! ## 2. The core -/

section Core

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **A point of `E_{u₀}` satisfying `SaK` over `0 < |a| < a₁` is fixed by `π_a`.** -/
theorem p1nse_proj_of_saK {a : ℂ} (ha0 : a ≠ 0) (h : ‖a‖ < saA1 hG)
    (v : (p1NEuSc hA δ h0 hmono hD) 0) (hK : SaK A δ h0 hmono hβ a v.1) :
    p1NProj hA δ h0 hmono hD hG hσ hβ a v = v := by
  refine p1NProj_of_anti hA δ h0 hmono hD hG hσ hβ ha0 (saA1_half hG h) v fun k => ?_
  have hk := hK k
  rw [piSc_of_mem hβ ⟨ha0, saA1_half hG h⟩] at hk
  exact (Neck.piLvl_eq_self_iff δ h0 hmono hβ _ _ 0 _).1 hk

end Core

end GWMemoir
