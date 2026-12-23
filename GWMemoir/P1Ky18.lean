import GWMemoir.P1Ky17
import GWMemoir.P1Kw19

/-!
# The memoir's bundle charts at a centre with two nodes: the family, and a compatible `J`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, formula (3.9)
and §4.4, for genus `0`, three marked points, `Q = S²` and the class `[ℙ¹]`, over the stable maps
with two nodes (type `C`).

* `P1kyCIdx`, `p1kyεC`: the data of a memoir's bundle chart of type `C` and a bound of its radii;
  **`p1kyCIdx_exists`**: every normalized smooth centre has such data;
* `P1kyCRad`, `p1kyFamC`: the charts with radii up to the bound; **`p1kyFamC_over`**: every one is
  strongly compatible with the bundle family of `W`; `p1kyFamC_good`, `p1kyFamC_loc`: the conditions
  on the forms and the comparison of any two such charts;
* **`p1kyC_push`**: for the target `(S², J)` the images of the bundle charts for the pulled back
  data are the memoir's bundle charts for `J`;
* **`p1kyC_J`**: for all data in terms of `J` the family contains these charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

variable {B : P1hiBase} {Q : P1hiExt B}

/-! ## 1. The family of the charts of type `C` -/

/-- **The data of a memoir's bundle chart at a smooth map with two nodes.**  The condition
`P1kyCNd` says that `u` lies in the chart `D` over `W`, whose radius is at most `p1kyR0 B X`; every
normalized smooth centre is in one of these charts (`GWMemoir.p1kyCIdx_exists`). -/
structure P1kyCIdx (B : P1hiBase) (Q : P1hiExt B) : Type where
  D : P1hhDat
  h : P1hhOK B.CC D
  hl : ∃ m, D.lab = p1cdTau m
  hc : P1hiCc B D.r
  hq : Q.QC D
  X : P1kwG
  L : LocalAddition E2 S2
  u : chain3.X.S → S2
  Θ : chain3.X.S → E2 →L[ℝ] E2
  ψ₁ : OpenPartialHomeomorph S2 E2
  ψ₂ : OpenPartialHomeomorph S2 E2
  hC : P1kjCenC L u Θ ψ₁ ψ₂
  y₀ : (ntEuSc B.CC) 0
  S₁ : ℝ
  S₂ : ℝ
  hN : P1kyCNd B X u ψ₁ ψ₂ y₀ S₁ S₂ D

/-- **A bound of the radii** of the memoir's bundle charts at a smooth map with two nodes. -/
def p1kyεC (j : P1kyCIdx B Q) : ℝ := min (p1kyC_loc j.h j.hc j.hl j.hq j.hC j.hN).choose (1 / 2)

/-- The bound of the radii is positive. -/
theorem p1kyεC_pos (j : P1kyCIdx B Q) : 0 < p1kyεC j :=
  lt_min (p1kyC_loc j.h j.hc j.hl j.hq j.hC j.hN).choose_spec.1 one_half_pos

/-- The radii `r`, `s` of a chart, up to the bound `p1kyεC`. -/
structure P1kyCRad (j : P1kyCIdx B Q) (r s : ℝ) : Prop where
  hr : 0 < r
  hs : 0 < s
  hr' : r ≤ p1kyεC j
  hs' : s ≤ p1kyεC j

/-- **The charts exist.** -/
theorem p1kyC_ex (j : P1kyCIdx B Q) {r s : ℝ} (hρ : P1kyCRad j r s) :
    ∃ Y, P1kyChartC Q j.h j.hc j.X j.L j.u j.Θ j.ψ₁ j.ψ₂ j.y₀ j.S₁ j.S₂ r s Y :=
  ((p1kyC_loc j.h j.hc j.hl j.hq j.hC j.hN).choose_spec.2 r s (hρ.hr'.trans (min_le_left _ _))
    (hρ.hs'.trans (min_le_left _ _))).1 hρ.hr hρ.hs

/-- The memoir's bundle charts of type `C`: for all data and radii a chart with the property
`P1kyChartC`. -/
def p1kyFamC (j : P1kyCIdx B Q) {r s : ℝ} (hρ : P1kyCRad j r s) :
    Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ := (p1kyC_ex j hρ).choose

theorem p1kyFamC_spec (j : P1kyCIdx B Q) {r s : ℝ} (hρ : P1kyCRad j r s) :
    P1kyChartC Q j.h j.hc j.X j.L j.u j.Θ j.ψ₁ j.ψ₂ j.y₀ j.S₁ j.S₂ r s (p1kyFamC j hρ) :=
  (p1kyC_ex j hρ).choose_spec

/-- **Every bundle chart of type `C` with radii up to the bound is strongly compatible with
`W`.** -/
theorem p1kyC_over (j : P1kyCIdx B Q) {r s : ℝ} (hr : r ≤ p1kyεC j) (hs : s ≤ p1kyεC j)
    {Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ}
    (k : P1kyChartC Q j.h j.hc j.X j.L j.u j.Θ j.ψ₁ j.ψ₂ j.y₀ j.S₁ j.S₂ r s Y) : P1kwOver B Q Y :=
  ⟨k.sub, ((p1kyC_loc j.h j.hc j.hl j.hq j.hC j.hN).choose_spec.2 r s
    (hr.trans (min_le_left _ _)) (hs.trans (min_le_left _ _))).2 _ k⟩

/-- **Every chart of the family is strongly compatible with `W`.** -/
theorem p1kyFamC_over (j : P1kyCIdx B Q) {r s : ℝ} (hρ : P1kyCRad j r s) :
    P1kwOver B Q (p1kyFamC j hρ) := p1kyC_over j hρ.hr' hρ.hs' (p1kyFamC_spec j hρ)

/-- Every vector represents a form, which determines it. -/
theorem p1kyFamC_good (j : P1kyCIdx B Q) {r s : ℝ} (hρ : P1kyCRad j r s) :
    (p1kyFamC j hρ).2.toB.Good := (p1kyFamC_over j hρ).good

/-- **Two charts of the family are comparable, with forms**, for any two centres. -/
theorem p1kyFamC_loc (hQ : P1kdEx Q) (j j' : P1kyCIdx B Q) {r s r' s' : ℝ}
    (hρ : P1kyCRad j r s) (hρ' : P1kyCRad j' r' s') :
    P1zbLoc (p1kyFamC j hρ).2.toB (p1kyFamC j' hρ').2.toB :=
  (p1kyFamC_over j hρ).loc hQ (p1kyFamC_over j' hρ')

/-- **Every normalized smooth map with two nodes is the centre of charts of the family**, for every
labelling of the marked points, every local addition, charts at the two nodal values and frame with
`P1kjCenC`, and every `Γ`. -/
theorem p1kyCIdx_exists (X : P1kwG) {L : LocalAddition E2 S2} {u : chain3.X.S → S2}
    {Θ : chain3.X.S → E2 →L[ℝ] E2} {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2}
    (hC : P1kjCenC L u Θ ψ₁ ψ₂) (hcu : Continuous u) (m : Fin 3) {w₀ w₁ : S2}
    (hu : (⟨u, hcu⟩ : C(chain3.X.S, S2)) ∈ p1hiGoodC (B.CC.δ 0) w₀ w₁) :
    ∃ j : P1kyCIdx B Q, j.D.lab = p1cdTau m ∧ j.X = X ∧ j.L = L ∧ j.u = u ∧ j.Θ = Θ ∧
      j.ψ₁ = ψ₁ ∧ j.ψ₂ = ψ₂ := by
  obtain ⟨D, h, hc, hq, y₀, S₁, S₂, hl, N⟩ := p1kyCNd_exists B X Q hC hcu m hu
  exact ⟨⟨D, h, ⟨m, hl⟩, hc, hq, X, L, u, Θ, ψ₁, ψ₂, hC, y₀, S₁, S₂, N⟩, hl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

/-! ## 2. The bundle charts for a compatible `J` -/

variable {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) (hJ : P1jcTame J)

/-- **The memoir's bundle chart for `J` at the smooth map `ψ ∘ u` with two nodes**: the image of the
chart for the pulled back data has the forms `Γ(⊕_a ψu, ⊕_a ψV) ⊕̂_a (dψ ∘ ξ)` along the maps
`⊕_a ψV`, `V = exp_u(Θη)`, glued in the charts `χ₁`, `χ₂`. -/
theorem p1kyC_push {D : P1hhDat} (h : P1hhOK B.CC D) (hl : ∃ m, D.lab = p1cdTau m)
    (hc : P1hiCc B D.r) (hq : Q.QC D) (X : P1kwGJ J) (L : LocalAddition E2 S2)
    (u : chain3.X.S → S2) (Θ : chain3.X.S → E2 →L[ℝ] E2) (χ₁ χ₂ : OpenPartialHomeomorph S2 E2)
    (y₀ : (ntEuSc B.CC) 0) (S₁ S₂ : ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hle : r ≤ D.r)
    (τ : p1kjOC B (D.cut hr hs) → (p1hiFam (Q := Q) (.C D h hl hc hq)).O) (hτ : Injective τ)
    (k : (p1kyBd h hl hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ₁) (U.pc χ₂) y₀ S₁ S₂ hr hs hle τ
      hτ).toB.K)
    (ζ : Form E2 (((p1kyBd h hl hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ₁) (U.pc χ₂) y₀ S₁ S₂ hr hs
      hle τ hτ).toB.push U hJ).ob ((p1kyBd h hl hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ₁)
        (U.pc χ₂) y₀ S₁ S₂ hr hs hle τ hτ).toB.p k)).dom) :
    ((p1kyBd h hl hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ₁) (U.pc χ₂) y₀ S₁ S₂ hr hs hle τ
      hτ).toB.push U hJ).Rep k ζ ↔
    P1kyRpJ U B.CC B.C_hσ B.C_h1 X D.A D.lab χ₁ χ₂ y₀ S₁ S₂
      (p1bgP (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam B.CC)) k).down.1.1
      (fun z => L.ex ⟨U.ψ (u z), p1jcD U.ψ (u z) (Θ z
        (p1kjEC B (p1bgP (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam B.CC)) k) z))⟩) (p1bz8Vec k).1.down
      (((p1kyBd h hl hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ₁) (U.pc χ₂) y₀ S₁ S₂ hr hs hle τ
        hτ).toB.push U hJ).ob ((p1kyBd h hl hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ₁) (U.pc χ₂) y₀
          S₁ S₂ hr hs hle τ hτ).toB.p k)) ζ := by
  obtain ⟨ξ, rfl⟩ := (p1ksPost U hJ ((p1kyBd h hl hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ₁)
    (U.pc χ₂) y₀ S₁ S₂ hr hs hle τ hτ).toB.ob ((p1kyBd h hl hc hq (X.pull U) (U.pullL L) u Θ
      (U.pc χ₁) (U.pc χ₂) y₀ S₁ S₂ hr hs hle τ hτ).toB.p k))).surjective ζ
  have e : (fun z => L.ex ⟨U.ψ (u z), p1jcD U.ψ (u z) (Θ z
      (p1kjEC B (p1bgP (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam B.CC)) k) z))⟩) =
      fun z => U.ψ (p1kjMC (U.pullL L) u Θ
        (p1kjEC B (p1bgP (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam B.CC)) k)) z) :=
    funext fun z => (U.pullL_ex L _ _).symm
  rw [e]
  exact (P1zbB.push_rep U hJ _ k ξ).trans
    (p1kyRpJ_iff U hJ B.CC B.C_hσ B.C_h1 X D.A D.lab χ₁ χ₂ y₀ S₁ S₂
      (p1hh_half₁ (p1bgP (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam B.CC)) k).down)
      (p1hh_half₂ (p1bgP (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam B.CC)) k).down) _ _ _ ξ).symm

/-- **The bundle charts at the smooth maps with two nodes for data in terms of `J`**: the local
addition, the frame, the charts `χ₁`, `χ₂` at the nodal values, the trivialisation `Γ`, complex
linear for `J`, and the centre `ψ ∘ u`, where `u` is normalized. -/
theorem p1kyC_J (X : P1kwGJ J) {L : LocalAddition E2 S2} {u : chain3.X.S → S2}
    {Θ : chain3.X.S → E2 →L[ℝ] E2} {χ₁ χ₂ : OpenPartialHomeomorph S2 E2}
    (hC : P1kjCenC L (fun z => U.ψ (u z)) (fun z => (p1jcD U.ψ (u z)).comp (Θ z)) χ₁ χ₂)
    (hcu : Continuous u) (m : Fin 3) {w₀ w₁ : S2}
    (hu : (⟨u, hcu⟩ : C(chain3.X.S, S2)) ∈ p1hiGoodC (B.CC.δ 0) w₀ w₁) :
    ∃ (D : P1hhDat) (h : P1hhOK B.CC D) (hc : P1hiCc B D.r) (y₀ : (ntEuSc B.CC) 0) (S₁ S₂ : ℝ),
      D.lab = p1cdTau m ∧ ∃ ε > 0, ∀ r s, 0 < r → 0 < s → r ≤ ε → s ≤ ε →
        ∃ (j : P1kyCIdx B Q) (hρ : P1kyCRad j r s),
          P1kyChartC Q h hc (X.pull U) (U.pullL L) u Θ (U.pc χ₁) (U.pc χ₂) y₀ S₁ S₂ r s
            (p1kyFamC j hρ) := by
  obtain ⟨D, h, hc, hq, y₀, S₁, S₂, hl, N⟩ := p1kyCNd_exists B (X.pull U) Q (U.cenC hC) hcu m hu
  let j : P1kyCIdx B Q := ⟨D, h, ⟨m, hl⟩, hc, hq, _, _, _, _, _, _, U.cenC hC, y₀, S₁, S₂, N⟩
  exact ⟨D, h, hc, y₀, S₁, S₂, hl, p1kyεC j, p1kyεC_pos j, fun r s hr hs hr' hs' =>
    ⟨j, ⟨hr, hs, hr', hs'⟩, p1kyFamC_spec j _⟩⟩

end GWMemoir
