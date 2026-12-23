import GWMemoir.P1Kj12

/-!
# The memoir's charts at the smooth centres with two nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.6 and 3.9, for
the chain `A – B – C` of three spheres, with the nodes `A ∼ B` (parameter `a₁`) and `B ∼ C`
(parameter `a₂`).

* `P1kjCenC`: a centre `u`, smooth on the three spheres, with charts `ψ₁`, `ψ₂` at the two nodal
  values and a frame `Θ`;
* `p1kjGl10`, `p1kjGl01`, `p1kjGl11`: the gluing of a map of the chain in the charts `ψ₁`, `ψ₂`;
* `P1kjChartC`: the memoir's chart `(a₁, a₂, η) ↦ ⊕_a exp_u(Θη)` as a uniformizer;
* **`p1kjC_sub`**: such a chart is compatible with the family of the space of all stable maps;
* `P1kjCAll`: the statement that these charts exist at all smooth centres with two nodes, as for one
  node in `p1kjN_all`, `p1kjT_all`.  It is a definition and is not proved here.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff stdCutoff isCutoff_stdCutoff)

local notation "𝐈" => 𝓘(ℝ, E2)

/-! ## 1. The centres and the glued maps -/

/-- The component `Θ_i` of a frame on the chain. -/
def p1kjFr (Θ : chain3.X.S → E2 →L[ℝ] E2) (i : Fin (chain3.k + 1)) (y : S2) : E2 →L[ℝ] E2 :=
  Θ (NTSph.comp chain3.k i y)

/-- **A smooth centre with two nodes**: `u` is smooth on the three spheres and matches at the nodes
`e₂ ∼ e₂` of `A ∼ B` and `-e₂ ∼ e₂` of `B ∼ C`; `L` is affine in the charts `ψ₁`, `ψ₂` at the nodal
values; the frame `Θ` of `u^*TS²` is smooth and constant in these charts near the nodes. -/
structure P1kjCenC (L : LocalAddition E2 S2) (u : chain3.X.S → S2)
    (Θ : chain3.X.S → E2 →L[ℝ] E2) (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2) : Prop where
  smooth : ∀ i, ContMDiff 𝐈 𝐈 ∞ (p1cgCmp u i)
  node₁ : p1cgCmp u 0 (pt 2) = p1cgCmp u 1 (pt 2)
  node₂ : p1cgCmp u 1 (-pt 2) = p1cgCmp u 2 (pt 2)
  frame_main : ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun y =>
    p1wiHat y (p1cgCmp u 0 y) (p1kjFr Θ 0 y)
  frame_ghost : ∀ i, i ≠ 0 → ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun y =>
    p1wiHat (pt 2) (p1cgCmp u i y) (p1kjFr Θ i y)
  frame_inj : ∀ z, Injective (Θ z)
  atlas₁ : ψ₁ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2
  atlas₂ : ψ₂ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2
  chart₁ : p1cgCmp u 0 (pt 2) ∈ ψ₁.source ∧ ψ₁ (p1cgCmp u 0 (pt 2)) = 0
  chart₂ : p1cgCmp u 2 (pt 2) ∈ ψ₂.source ∧ ψ₂ (p1cgCmp u 2 (pt 2)) = 0
  affine₁ : P1kjAff L ψ₁
  affine₂ : P1kjAff L ψ₂
  near_main : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ v : E2,
    (mfderiv 𝐈 𝐈 ψ₁ (p1cgCmp u 0 y) (p1kjFr Θ 0 y v) : E2) =
      tangentCoordChange 𝐈 y (pt 2 : S2) y v
  near_mid₁ : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ v : E2,
    (mfderiv 𝐈 𝐈 ψ₁ (p1cgCmp u 1 y) (p1kjFr Θ 1 y v) : E2) =
      tangentCoordChange 𝐈 (pt 2 : S2) (pt 2 : S2) (pt 2) v
  near_mid₂ : ∀ᶠ y in 𝓝 (-pt 2 : S2), ∀ v : E2,
    (mfderiv 𝐈 𝐈 ψ₂ (p1cgCmp u 1 y) (p1kjFr Θ 1 y v) : E2) =
      tangentCoordChange 𝐈 (pt 2 : S2) (pt 2 : S2) (pt 2) v
  near_end : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ v : E2,
    (mfderiv 𝐈 𝐈 ψ₂ (p1cgCmp u 2 y) (p1kjFr Θ 2 y v) : E2) =
      tangentCoordChange 𝐈 (pt 2 : S2) (pt 2 : S2) (pt 2) v

/-- The map `exp_u(Θη)` on the chain. -/
def p1kjMC (L : LocalAddition E2 S2) (u : chain3.X.S → S2) (Θ : chain3.X.S → E2 →L[ℝ] E2)
    (η : Section E2 chain3.X) (z : chain3.X.S) : S2 := L.ex ⟨u z, Θ z (η z)⟩

/-- The gluing at the first node, in the chart `ψ₁`. -/
def p1kjGl10 (ψ₁ : OpenPartialHomeomorph S2 E2) (w : chain3.X.S → S2) (a₁ : ℂ) :
    twoSpheres.S → S2 :=
  Sum.elim (fun y => p1kjGl ψ₁ stdCutoff a₁ (p1cgW1 w) (p1cgSc a₁ y)) (p1cgCmp w 2)

/-- The gluing at the second node, in the chart `ψ₂`. -/
def p1kjGl01 (ψ₂ : OpenPartialHomeomorph S2 E2) (w : chain3.X.S → S2) (a₂ : ℂ) :
    twoSpheres.S → S2 :=
  Sum.elim (p1cgCmp w 0) (fun y => p1kjGl ψ₂ stdCutoff a₂ (p1cgW2 w) (gwIso_R y))

/-- The gluing at both nodes. -/
def p1kjGl11 (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2) (w : chain3.X.S → S2) (a₁ a₂ : ℂ) : S2 → S2 :=
  p1kjGl ψ₂ stdCutoff a₂ (p1kjGl10 ψ₁ w a₁)

/-! ## 2. The charts -/

section Fam

variable {B : P1hiBase} {Q : P1hiExt B}

/-- The data of a chart of the type `C` with smaller radii. -/
def P1hhDat.cut (D : P1hhDat) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : P1hhDat :=
  { D with r := r, pos := hr, s := s, spos := hs }

/-- The points `((a₁, a₂), η)` of the chart of the type `C`. -/
abbrev p1kjOC (B : P1hiBase) (D : P1hhDat) : Type 1 := p1hhOU B.CC isCutoff_stdCutoff D

/-- The section `η` of a point. -/
abbrev p1kjEC (B : P1hiBase) {D : P1hhDat} (q : p1kjOC B D) : Section E2 chain3.X :=
  ntocEta B.CC q.down.1.2

/-- **The stable map `⊕_a exp_u(Θη)`** of the memoir's chart with two nodes, for the four types of
the domain. -/
def P1kjObjC {d : ℝ} (L : LocalAddition E2 S2) (u : chain3.X.S → S2)
    (Θ : chain3.X.S → E2 →L[ℝ] E2) (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2)
    (lab : Equiv.Perm (Fin 3)) (a₁ a₂ : ℂ) (η : Section E2 chain3.X)
    (α : StableMap omS2 3 3 d) : Prop :=
  (a₁ = 0 → a₂ = 0 → α.dom = chain3Dom lab ∧ HEq α.u (p1kjMC L u Θ η)) ∧
  (∀ h₁ : a₁ ≠ 0, a₂ = 0 → ∃ h : ‖a₁‖ < 1 / 2, α.dom = p1CDom10F lab a₁ h₁ h ∧
    HEq α.u (p1kjGl10 ψ₁ (p1kjMC L u Θ η) a₁)) ∧
  (∀ h₂ : a₂ ≠ 0, a₁ = 0 → ∃ h : ‖a₂‖ < 1 / 2, α.dom = p1CDom01F lab a₂ h₂ h ∧
    HEq α.u (p1kjGl01 ψ₂ (p1kjMC L u Θ η) a₂)) ∧
  ∀ (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0), ∃ (h : ‖a₁‖ < 1 / 2) (h' : ‖a₂‖ < 1 / 2),
    α.dom = p1CDom11F lab a₁ a₂ h₁ h h₂ h' ∧
    HEq α.u (p1kjGl11 ψ₁ ψ₂ (p1kjMC L u Θ η) a₁ a₂)

variable (Q) in
/-- **The memoir's chart with two nodes** at the centre `u` with the radii `r`, `s`, as a
uniformizer with trivial group. -/
def P1kjChartC (L : LocalAddition E2 S2) (u : chain3.X.S → S2) (Θ : chain3.X.S → E2 →L[ℝ] E2)
    (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2) (lab : Equiv.Perm (Fin 3)) (r s : ℝ)
    (Ψ : p1hmZCat.Uniformizer) : Prop :=
  ∃ (D : P1hhDat) (h : P1hhOK B.CC D) (hl : ∃ m, D.lab = p1cdTau m) (hc : P1hiCc B D.r)
    (hq : Q.QC D) (hr : 0 < r) (hs : 0 < s)
    (τ : p1kjOC B (D.cut hr hs) → (p1hiFam (Q := Q) (.C D h hl hc hq)).O) (hτ : Injective τ),
    Ψ = p1kjPull (p1hiFam (Q := Q) (.C D h hl hc hq))
      (p1hhPoly B.CC isCutoff_stdCutoff (D.cut hr hs)) τ hτ ∧
    (∃ g, (p1hhPoly B.CC isCutoff_stdCutoff (D.cut hr hs)).IsScDiffeoOn
      (p1hiFam (Q := Q) (.C D h hl hc hq)).P τ g univ (τ '' univ)) ∧
    ∀ q : p1kjOC B (D.cut hr hs), P1kjObjC L u Θ ψ₁ ψ₂ lab q.down.1.1.1 q.down.1.1.2 (p1kjEC B q)
      ((p1hiFam (Q := Q) (.C D h hl hc hq)).obj (τ q)).1

/-- **The memoir's chart with two nodes is compatible with the family.** -/
theorem p1kjC_sub {L : LocalAddition E2 S2} {u : chain3.X.S → S2} {Θ : chain3.X.S → E2 →L[ℝ] E2}
    {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2} {lab : Equiv.Perm (Fin 3)} {r s : ℝ}
    {Ψ : p1hmZCat.Uniformizer} (h : P1kjChartC Q L u Θ ψ₁ ψ₂ lab r s Ψ) :
    P1kjSub (p1hiFam (B := B) (Q := Q)) Ψ := by
  obtain ⟨D, h, hl, hc, hq, hr, hs, τ, hτ, rfl, ⟨g, hd⟩, -⟩ := h
  exact p1kjPull_isSub hd

variable (B Q) in
/-- **The statement on all smooth centres with two nodes**, in the form of `p1kjN_all` and
`p1kjT_all`: after an automorphism of the domain the memoir's charts exist for all small radii. -/
def P1kjCAll : Prop :=
  ∀ (m : Fin 3) (u : chain3.X.S → S2), P1jcReg (chain3Dom (p1cdTau m)) 3 (B.CC.δ 0) u →
    (∀ x y, s(x, y) ∈ chain3.X.nodes → u x = u y) →
    (chain3Dom (p1cdTau m)).area omS2 u (NTSph.comp chain3.k 0 (pt 0)) = p1soA →
    (chain3Dom (p1cdTau m)).area omS2 u (NTSph.comp chain3.k 1 (pt 0)) = 0 →
    (chain3Dom (p1cdTau m)).area omS2 u (NTSph.comp chain3.k 2 (pt 0)) = 0 →
    (∀ i, ContMDiff 𝐈 𝐈 ∞ (p1cgCmp u i)) →
    ∃ (u' : chain3.X.S → S2) (f : (chain3Dom (p1cdTau m)).Iso (chain3Dom (p1cdTau m))),
      (∀ z : chain3.X.S, u' z = u (f.φ z)) ∧
      ∀ (L : LocalAddition E2 S2) (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2),
        ψ₁ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2 → ψ₂ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2 →
        p1cgCmp u' 0 (pt 2) ∈ ψ₁.source ∧ ψ₁ (p1cgCmp u' 0 (pt 2)) = 0 →
        p1cgCmp u' 2 (pt 2) ∈ ψ₂.source ∧ ψ₂ (p1cgCmp u' 2 (pt 2)) = 0 →
        P1kjAff L ψ₁ → P1kjAff L ψ₂ →
        ∃ (Θ : chain3.X.S → E2 →L[ℝ] E2) (R₁ R₂ : E2 ≃L[ℝ] E2),
          P1kjCenC L u' Θ (p1kjLin ψ₁ R₁) (p1kjLin ψ₂ R₂) ∧
          ∃ ε > 0, ∀ r s, 0 < r → 0 < s → r ≤ ε → s ≤ ε →
            ∃ Ψ, P1kjChartC Q L u' Θ (p1kjLin ψ₁ R₁) (p1kjLin ψ₂ R₂) (p1cdTau m) r s Ψ

end Fam

end GWMemoir
