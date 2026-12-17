import GWMemoir.P1CornerGlueMap

/-!
# The glued maps of the corner charts in the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.49 (p. 50) and
§3.1 (Definition 3.9, p. 70), for the glued maps of the corner charts of `M̄₀,₃(ℙ¹, 1)`
(`GWMemoir.P1CornerGlueMap`) with `u = exp_{c.fold}(η)` on the chain `chain3`.

Let `φ` be the chart of `S²` at `e₂`, `χ = σ₋₁`, `Γ_y` the change of the charts of `S²` from `y`
to `e₂`, `M_{c₁} = p1cgSc a₁` and `r` the half-turn.  The readings of `η` at the two nodes are

* `p1cgZeta1 η = (Γ η_A, η_B)` at the main–ghost node `A ∼ B`,
* `p1cgZeta2 η = (η_B ∘ r, η_C)` at the ghost–ghost node `B ∼ C`.

`P1cgRead L ρ η`: on the disc `‖φ‖ < ρ` of `A`, `φ ∘ exp(η) = φ + Γ η`, and on `B`, `C`,
`φ ∘ exp(η) = η`, with values off `-e₂`.  It holds for the local addition `p1NLoc` of the
chain charts and every `η` (**`p1cgRead_loc`**), and for an affine local addition
(`P1NAffine L ρ`) and `η` of sup norm `< ρ` near the nodes (`p1cgRead_of_affine`).

## The neck formulas

* **`p1cg10_neck`** (type `10`, main–ghost node): with `y' = M_{c₁} y` in the disc `‖φ‖ < ρ`,
  `p1cgGl10 (inl y) = φ⁻¹(b(χ y') φ(y') + nodeSec_G ζ₁(y'))`; `p1cg10_far`: at `y' = -e₂` and on
  `e^{-πR₁} ≤ ‖χ(y')‖` it is `u_A(y')`;
* **`p1cg01_neck`** (type `01`, ghost–ghost node): on the whole second sphere,
  `p1cgGl01 (inr y) = φ⁻¹(nodeSec_G ζ₂(R y))`: both sides are constant-centred, the smooth term
  `b φ` of the main–ghost node is absent;
* **`p1cg11_neck1`**, **`p1cg11_neck2`** (type `11`): away from the second neck the formula of
  type `10`, and on `‖χ‖ ≤ 1` the formula `φ⁻¹(nodeSec_G ζ₂(y))` of type `01`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "φe" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The readings of the section at the nodes -/

/-- The reading `Γ_{y → e₂} η_A(y)` of the main component in the chart at `e₂`. -/
def p1cgZetaA (η : Section E2 chain3.X) (y : S2) : E2 :=
  tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (NTSph.comp chain3.k 0 y))

/-- **The reading at the main–ghost node**: `(Γ η_A, η_B)`. -/
def p1cgZeta1 (η : Section E2 chain3.X) : twoSpheres.S → E2 :=
  Sum.elim (p1cgZetaA η) (fun z => η (NTSph.comp chain3.k 1 z))

/-- **The reading at the ghost–ghost node**: `(η_B ∘ r, η_C)`. -/
def p1cgZeta2 (η : Section E2 chain3.X) : twoSpheres.S → E2 :=
  Sum.elim (fun z => η (NTSph.comp chain3.k 1 (rotS ntFlip z)))
    (fun z => η (NTSph.comp chain3.k 2 z))

variable (L : LocalAddition E2 S2)

/-- **`exp_{c.fold}(η)` read in the chart at `e₂`**: `φ + Γ η` on the disc `‖φ‖ < ρ` of the main
sphere, `η` on the two ghosts, with values off `-e₂`. -/
structure P1cgRead (ρ : ℝ) (η : Section E2 chain3.X) : Prop where
  main : ∀ y : S2, y ≠ -pt 2 → ‖φe y‖ < ρ →
    p1cgCmp (ntExp ntCentre3 L η) 0 y ≠ -pt 2 ∧
      φe (p1cgCmp (ntExp ntCentre3 L η) 0 y) = φe y + p1cgZetaA η y
  ghost : ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ z : S2,
    p1cgCmp (ntExp ntCentre3 L η) v z ≠ -pt 2 ∧
      φe (p1cgCmp (ntExp ntCentre3 L η) v z) = η (NTSph.comp chain3.k v z)

lemma p1cg_ne_of_mem_source {x : S2} (h : x ∈ (φe).source) : x ≠ -pt 2 := by
  rw [p1ng_source] at h; exact h

/-- **`P1cgRead` for the local addition `p1NLoc`**, for every `η` and `ρ = 1`. -/
theorem p1cgRead_loc (η : Section E2 chain3.X) : P1cgRead p1NLoc 1 η where
  main y hy hρ := by
    rw [p1cg_cmp_main, p1NLoc_chart (p1ng_mem_source hy)
      (p1lCen_of_chart_lt (p1ng_mem_source hy) hρ)]
    exact ⟨p1ng_symm_ne _, p1ng_phi_symm _⟩
  ghost v hv z := by
    have h2 : (pt 2 : S2) ∈ (φe).source := mem_extChartAt_source _
    rw [p1cg_cmp_ghost p1NLoc η hv, p1NLoc_chart h2 (p1lCen_of_chart_lt h2 (by
      rw [p1ng_phi_pt2, norm_zero]; norm_num)), p1ng_phi_pt2, zero_add,
      tangentCoordChange_self h2]
    exact ⟨p1ng_symm_ne _, p1ng_phi_symm _⟩

/-- **`P1cgRead` for an affine local addition** and a section of norm `< ρ` near the nodes. -/
theorem p1cgRead_of_affine {ρ : ℝ} (hL : P1NAffine L ρ) {η : Section E2 chain3.X}
    (hm : ∀ y : S2, y ≠ -pt 2 → ‖φe y‖ < ρ → ‖p1cgZetaA η y‖ < ρ)
    (hg : ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ z, ‖η (NTSph.comp chain3.k v z)‖ < ρ) :
    P1cgRead L ρ η where
  main y hy hρ := by
    obtain ⟨-, h1, h2⟩ := hL.2 y _ (p1ng_mem_source hy) hρ (hm y hy hρ)
    rw [p1cg_cmp_main]
    exact ⟨p1cg_ne_of_mem_source h1, h2⟩
  ghost v hv z := by
    have h2 : (pt 2 : S2) ∈ (φe).source := mem_extChartAt_source _
    have hv' : tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2)
        (η (NTSph.comp chain3.k v z)) = η (NTSph.comp chain3.k v z) := tangentCoordChange_self h2
    obtain ⟨-, h1, h3⟩ := hL.2 (pt 2) (η (NTSph.comp chain3.k v z)) h2
      (by rw [p1ng_phi_pt2, norm_zero]; exact hL.1) (by rw [hv']; exact hg v hv z)
    rw [hv', p1ng_phi_pt2, zero_add] at h3
    rw [p1cg_cmp_ghost L η hv]
    exact ⟨p1cg_ne_of_mem_source h1, h3⟩

/-! ## 2. The neck formulas -/

section Neck

variable {L} {ρ : ℝ} {η : Section E2 chain3.X} (hR : P1cgRead L ρ η) (β : ℝ → ℝ)

/-- **Type `10` away from the first neck**: `u_A(M_{c₁} y)`. -/
theorem p1cg10_far (u : chain3.X.S → S2) {β : ℝ → ℝ} (hβ : IsCutoff β) (a₁ : ℂ) {y : S2}
    (h : p1cgSc a₁ y = -pt 2 ∨
      Real.exp (-Real.pi * glLength a₁) ≤ ‖nodeU_chart (p1cgSc a₁ y)‖) :
    p1cgGl10 u β a₁ (Sum.inl y) = p1cgCmp u 0 (p1cgSc a₁ y) :=
  p1cg_gl_far hβ a₁ _ h

include hR

/-- **The neck formula of type `10`** (main–ghost node): for `y' = M_{c₁} y` in the disc
`‖φ‖ < ρ`, `p1cgGl10 (inl y) = φ⁻¹(b(χ y') φ(y') + nodeSec_G ζ₁(y'))`. -/
theorem p1cg10_neck (a₁ : ℂ) {y : S2} (hy : p1cgSc a₁ y ≠ -pt 2)
    (hρ : ‖φe (p1cgSc a₁ y)‖ < ρ) :
    p1cgGl10 (ntExp ntCentre3 L η) β a₁ (Sum.inl y) =
      (φe).symm (nodeSec_b β (glLength a₁) (nodeU_chart (p1cgSc a₁ y)) • φe (p1cgSc a₁ y) +
        nodeSec_G β a₁ (p1cgZeta1 η) (p1cgSc a₁ y)) := by
  rw [p1cgGl10_inl]
  exact p1cg_gl_eq_read (F := fun y => φe y) a₁ hy (hR.main _ hy hρ)
    (hR.ghost 1 (by decide) _).2

/-- The pair at the ghost–ghost node read in the chart at `e₂` is `ζ₂`. -/
lemma p1cg_W2_read (x : twoSpheres.S) :
    p1cgW2 (ntExp ntCentre3 L η) x ≠ -pt 2 ∧
      φe (p1cgW2 (ntExp ntCentre3 L η) x) = p1cgZeta2 η x := by
  rcases x with z | z
  · exact hR.ghost 1 (by decide) _
  · exact hR.ghost 2 (by decide) _

/-- **The neck formula of type `01`** (ghost–ghost node): on the whole second sphere,
`p1cgGl01 (inr y) = φ⁻¹(nodeSec_G ζ₂(R y))`. -/
theorem p1cg01_neck (a₂ : ℂ) (y : S2) :
    p1cgGl01 (ntExp ntCentre3 L η) β a₂ (Sum.inr y) =
      (φe).symm (nodeSec_G β a₂ (p1cgZeta2 η) (gwIso_R y)) := by
  rw [p1cgGl01_inr]
  exact p1cg_gl_eq_ghost a₂ (p1cg_W2_read hR) _

/-- **The first neck formula of type `11`**: away from the second neck it is the formula of
type `10`. -/
theorem p1cg11_neck1 {β : ℝ → ℝ} (hβ : IsCutoff β) (a₁ a₂ : ℂ) {y : S2}
    (h2 : Real.exp (-Real.pi * glLength a₂) ≤ ‖nodeU_chart y‖) (hy : p1cgSc a₁ y ≠ -pt 2)
    (hρ : ‖φe (p1cgSc a₁ y)‖ < ρ) :
    p1cgGl11 (ntExp ntCentre3 L η) β a₁ a₂ y =
      (φe).symm (nodeSec_b β (glLength a₁) (nodeU_chart (p1cgSc a₁ y)) • φe (p1cgSc a₁ y) +
        nodeSec_G β a₁ (p1cgZeta1 η) (p1cgSc a₁ y)) := by
  rw [p1cg11_eq_10 _ hβ (Or.inr h2)]
  exact p1cg10_neck hR β a₁ hy hρ

/-- **The second neck formula of type `11`**: on the disc `‖χ‖ ≤ 1` it is
`φ⁻¹(nodeSec_G ζ₂(y))`, the formula of the ghost–ghost node. -/
theorem p1cg11_neck2 {β : ℝ → ℝ} (hβ : IsCutoff β) {a₁ : ℂ} (ha0₁ : a₁ ≠ 0)
    (ha₁ : ‖a₁‖ < 1 / 2) (a₂ : ℂ) {y : S2} (hy : y ≠ -pt 2) (h1 : ‖nodeU_chart y‖ ≤ 1) :
    p1cgGl11 (ntExp ntCentre3 L η) β a₁ a₂ y =
      (φe).symm (nodeSec_G β a₂ (p1cgZeta2 η) y) := by
  rw [p1cg11_eq_01 _ hβ ha0₁ ha₁ hy h1 (hR.ghost 1 (by decide) _).1, p1cg01_neck hR β a₂,
    gwIso_R_R]

end Neck

end GWMemoir
