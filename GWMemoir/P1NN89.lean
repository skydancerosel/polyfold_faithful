import GWMemoir.P1NN86
import GWMemoir.P1NN23

/-!
# Two ghost-bubble charts of one stratum: the main-sphere part in the blocks of the nodal atlas,
# for a smooth family of Möbius maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type), for the ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

`GWMemoir.P1NN23` §3 for the output of `GWMemoir.p1nf4_out_moved`: the Möbius maps `M_{p(κ)}` of a
family of triples `p : Pa → Conf₃`, `C^∞` on an open `Λ`, along a parameter map `κ_f` continuous
and sc-smooth on an open set `U`.  The main-sphere operator `GWMemoir.p1nnMain` (the far part and
the reading in the chart at `e₂`, cut off near the node by `χ`) carries the output into the
blocks of the nodal atlas `p1NAtlas`:

* **`p1nf4_main_moved`**: an sc-smooth `W` on `V = {x ∈ U, κ_f x ∈ B}` into the blocks of
  `p1NAtlas` representing `χ ex⁻¹(g(N K)) ⊔ 0` where `ρ = 1` at the parameter and the margin
  holds;
* **`p1nf4_main_eq_new`**, **`p1nf4_main_rep_new`**: where `χ ≠ 0` only at points `y` with the
  height of `M_{p(κ)} y` at most `h₁` and the domain map equal to `M_{p(κ)}` there, this is
  `χ η'(inl ·) ⊔ 0` for the new section `η'` of the transition;
* `p1nf4_chiW_witness`: the cut-off `p1nnChiW` satisfies the hypotheses on `χ`, and the height
  hypothesis for `p(κ) = (e₀, e₁, e₂)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsScFam isScFam_const famDom famMap isScDomain_famDom)

noncomputable section

namespace GWMemoir

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]

/-! ## 1. The new section on the main sphere in the blocks of `p1NAtlas` -/

section Moved

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  {Λ : Set Pa} (hΛ : IsOpen Λ) {cf : Pa → p1Conf3}
  (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

include hG h1 δs h0s hmonos hΛ hcf in
/-- **The new section on the main sphere as an sc-smooth map into the blocks of `p1NAtlas`**:
under the hypotheses of `GWMemoir.p1nf4_out_moved` and for a cut-off `χ` equal to `1` at height
`< 19/20` and vanishing near `e₂`, an sc-smooth `W` on the open set `V = {x ∈ U, κ_f x ∈ B}` such
that, where `ρ = 1` at the parameter and the margin holds, `W(x)` represents
`χ ex⁻¹(g(N K)) ⊔ 0`. -/
theorem p1nf4_main_moved (GB : GlueData (p1nsCst E3 As)) {gf : S2 → S2}
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf) {ρ : (Fin (Module.finrank ℝ Pa) → ℝ) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1nf4LamU Λ) {m : ℝ} (hm : 0 < m)
    {U : Set (EU 0)} (hUo : IsOpen U) {κf : EU 0 → Pa} (hκc : ContinuousOn κf U)
    (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) {x₀ : EU 0} (hx₀ : κf x₀ ∈ Λ)
    (χ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hχ : ∀ᶠ y in 𝓝 (pt 2), χ y = 0)
    (hχ1 : ∀ y, p1nsHt y < 19 / 20 → χ y = 1) :
    ∃ B : Set Pa, IsOpen B ∧ κf x₀ ∈ B ∧ B ⊆ Λ ∧
      ∃ W : EU 0 → (blocks (p1NAtlas A hA) δ h0 hmono) 0,
        IsOpen {x : EU 0 | x ∈ U ∧ κf x ∈ B} ∧
        IsScSmooth {x : EU 0 | x ∈ U ∧ κf x ∈ B} W ∧
        ∀ x : EU 0, x ∈ U → κf x ∈ B → ρ (p1nf4Enc (κf x)) = 1 →
          (∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
            ((gf (retr (p1nf4Kq hA δ h0 hmono hD cf (κf x, x) y)) : S2) : E3)) →
          IsRep (A := p1NAtlas A hA) (p1nseF0 (fun y => χ y • p1NLocInv y
            (gf (retr (p1nf4Kq hA δ h0 hmono hD cf (κf x, x) y))))) (W x) := by
  obtain ⟨B, hBo, hB₀, hBΛ, Y, hVo, hVs, hY⟩ := p1nf4_out_moved hA δ h0 hmono hD hG h1
    (δs := δs) (h0s := h0s) (hmonos := hmonos) hΛ hcf GB hg hρ hρs hm hUo hκc hκs hx₀
  exact ⟨B, hBo, hB₀, hBΛ, fun x => p1nnMain hA δ h0 hmono As δs h0s hmonos χ hχ 0 (Y x), hVo,
    isScSmooth_p1nnMain hA δ h0 hmono As δs h0s hmonos χ hχ hVo hVs,
    fun x hx hxB hρ1 hmar => p1nnMain_isRep hA δ h0 hmono As δs h0s hmonos χ hχ h1 hχ1
      (hY x hx hxB hρ1 hmar)⟩

/-- **The cut-off section is the cut-off new section of the transition**: for `η'` given by the
formula of the transition with a domain map `D` equal to `M_{p(κ)}` at `inl y` and the height of
`M_{p(κ)} y` at most `h₁` wherever `χ(y) ≠ 0`, `χ ex⁻¹(g(N K)) ⊔ 0 = χ η'(inl ·) ⊔ 0`. -/
theorem p1nf4_main_eq_new {gf : S2 → S2} (q : ((ScBanach.const Pa).prod EU) 0)
    {η' : Section E2 twoSpheres} {Dm : S22 → S22}
    (hT : ∀ y, η' y = p1NLocInv (p1NFold y)
      (gf (p1NLoc.ex ⟨p1NFold (Dm y), p1NEta hA δ h0 hmono hD q.2 (Dm y)⟩)))
    (χ : S2 → ℝ) (hχμ : ∀ y, χ y ≠ 0 → Dm (Sum.inl y) = Sum.inl (p1nf4Mu cf q.1 y) ∧
      p1nsHt (p1nf4Mu cf q.1 y) ≤ p1nnH1) :
    p1nseF0 (fun y => χ y • p1NLocInv y (gf (retr (p1nf4Kq hA δ h0 hmono hD cf q y)))) =
      p1nseF0 (fun y => χ y • η' (Sum.inl y)) := by
  refine congrArg p1nseF0 (funext fun y => ?_)
  by_cases h : χ y = 0
  · rw [h, zero_smul, zero_smul]
  · rw [p1nf4_out_eq_new hA δ h0 hmono hD q hT (hχμ y h).1 (hχμ y h).2]

include hG h1 δs h0s hmonos hΛ hcf in
/-- **The new section of the transition on the main sphere, cut off near the node, as an
sc-smooth map into the blocks of `p1NAtlas`**: `p1nf4_main_moved` with `p1nf4_main_eq_new`; at
every `x ∈ V` with `ρ = 1` at the parameter and the margin, `W(x)` represents `χ η'_x(inl ·) ⊔ 0`
for every `η'_x` given by the formula of the transition with a domain map equal to `M_{p(κ_f x)}`
on the support of `χ`, where the height of `M_{p(κ_f x)} y` is at most `h₁`. -/
theorem p1nf4_main_rep_new (GB : GlueData (p1nsCst E3 As)) {gf : S2 → S2}
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf) {ρ : (Fin (Module.finrank ℝ Pa) → ℝ) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1nf4LamU Λ) {m : ℝ} (hm : 0 < m)
    {U : Set (EU 0)} (hUo : IsOpen U) {κf : EU 0 → Pa} (hκc : ContinuousOn κf U)
    (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) {x₀ : EU 0} (hx₀ : κf x₀ ∈ Λ)
    (χ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hχ : ∀ᶠ y in 𝓝 (pt 2), χ y = 0)
    (hχ1 : ∀ y, p1nsHt y < 19 / 20 → χ y = 1) :
    ∃ B : Set Pa, IsOpen B ∧ κf x₀ ∈ B ∧ B ⊆ Λ ∧
      ∃ W : EU 0 → (blocks (p1NAtlas A hA) δ h0 hmono) 0,
        IsOpen {x : EU 0 | x ∈ U ∧ κf x ∈ B} ∧
        IsScSmooth {x : EU 0 | x ∈ U ∧ κf x ∈ B} W ∧
        ∀ x : EU 0, x ∈ U → κf x ∈ B → ρ (p1nf4Enc (κf x)) = 1 →
          (∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
            ((gf (retr (p1nf4Kq hA δ h0 hmono hD cf (κf x, x) y)) : S2) : E3)) →
          ∀ (η' : Section E2 twoSpheres) (Dm : S22 → S22),
            (∀ y, η' y = p1NLocInv (p1NFold y) (gf (p1NLoc.ex ⟨p1NFold (Dm y),
              p1NEta hA δ h0 hmono hD x (Dm y)⟩))) →
            (∀ y, χ y ≠ 0 → Dm (Sum.inl y) = Sum.inl (p1nf4Mu cf (κf x) y) ∧
              p1nsHt (p1nf4Mu cf (κf x) y) ≤ p1nnH1) →
            IsRep (A := p1NAtlas A hA) (p1nseF0 (fun y => χ y • η' (Sum.inl y))) (W x) := by
  obtain ⟨B, hBo, hB₀, hBΛ, W, hVo, hVs, hW⟩ := p1nf4_main_moved hA δ h0 hmono hD hG h1 δs h0s
    hmonos hΛ hcf GB hg hρ hρs hm hUo hκc hκs hx₀ χ hχ hχ1
  refine ⟨B, hBo, hB₀, hBΛ, W, hVo, hVs, fun x hx hxB hρ1 hmar η' Dm hT hχμ => ?_⟩
  have e := p1nf4_main_eq_new hA δ h0 hmono hD (cf := cf) (gf := gf)
    ((κf x, x) : ((ScBanach.const Pa).prod EU) 0) hT χ hχμ
  rw [← e]
  exact hW x hx hxB hρ1 hmar

end Moved

/-! ## 2. Witness -/

/-- **Witness**: `p1nnChiW` satisfies the hypotheses on `χ` of `p1nf4_main_moved`, and for `κ`
with `p(κ) = (e₀, e₁, e₂)` (`M_{p(κ)} = id`) and `D = id` the height hypothesis of
`p1nf4_main_eq_new`. -/
theorem p1nf4_chiW_witness {cf : Pa → p1Conf3} {κ : Pa} (hc : cf κ = p1Std) :
    (∀ᶠ y in 𝓝 (pt 2), p1nnChiW y = 0) ∧ (∀ y, p1nsHt y < 19 / 20 → p1nnChiW y = 1) ∧
      ∀ y, p1nnChiW y ≠ 0 → (id : S22 → S22) (Sum.inl y) = Sum.inl (p1nf4Mu cf κ y) ∧
        p1nsHt (p1nf4Mu cf κ y) ≤ p1nnH1 := by
  have hμ : ∀ y, p1nf4Mu cf κ y = y := fun y => by
    rw [p1nf4Mu_apply, hc]
    exact p1Mob_std y
  refine ⟨p1nnChiW_near, p1nnChiW_one, fun y hy => ?_⟩
  rw [hμ]
  exact ⟨rfl, p1nnChiW_ht hy⟩

end GWMemoir
