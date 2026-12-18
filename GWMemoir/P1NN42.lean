import GWMemoir.P1NN41

/-!
# Two ghost-bubble charts of one stratum: transitions through an intermediate chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17, Proposition 3.12
and Theorem 3.13 (the transitions between charts of the same type), for the ghost-bubble charts
`N_s(c)` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The transition between `N_s(c)` and `N_s(c')` over `a = 0` moves the stabilization point to a
point `q` which, for centres with the same outer values, can be any point `≠ e₀, e₂` of the main
sphere (`GWMemoir.p1nn_centre_iso`).  The construction of `GWMemoir.P1NN15`–`P1NN39` treats `q`
near `e₁`.  A transition with `q` far from `e₁` is a composition of transitions with `q` near `e₁`
through intermediate charts `N_s(c'')`, which need not belong to the family of charts.  This
file gives the two facts that make this possible.

* **The local form at a point composes** (`p1nst_scLocAt_comp`): for three charts with trivial
  groups on one family, if `q` lies in the overlap of `Ψ₁`, `Ψ₂`, `τ₁₂(q)` in the overlap of `Ψ₂`,
  `Ψ₃`, and both transitions are sc-diffeomorphisms near these points, then `q` lies in the overlap
  of `Ψ₁`, `Ψ₃` (`p1nst_V_trans`, `τ₁₃ = τ₂₃ ∘ τ₁₂` there) and `τ₁₃` is an sc-diffeomorphism near
  `q`.
* **The local form of two ghost-bubble charts does not depend on the family**
  (`p1nn_near_iff_family`): `P1NNScLocNear` only reads the objects of the two charts, which are the
  same on every family containing them.  So an intermediate chart can be taken on the family of the
  three charts (`p1nn3Ob`, `p1nn3_haut`), and **`p1nn_near_of_chain`** gives `P1NNScLocNear` for
  the pair on any family from the local forms of the two steps.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. Composition of the local forms -/

section Gen

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}
  {ι : Type} {Ob : ι → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

variable (Φ Φ₀ : (t4gCat Ob haut).Uniformizer)

/-- **The local form of the transition at a point**: near `q`, `τ` is an sc-diffeomorphism of a
neighbourhood contained in the overlap onto its image. -/
def P1nstScLocAt [Nonempty Φ₀.O] (q : Φ.O) : Prop :=
  ∃ (W : Set Φ.O) (g : Φ₀.O → Φ.O), q ∈ W ∧ W ⊆ p1nstV Φ Φ₀ ∧
    Φ.P.IsScDiffeoOn Φ₀.P (p1nstTau Φ Φ₀) g W (p1nstTau Φ Φ₀ '' W)

variable {Φ Φ₀}

/-- `P1nstScLoc` is the local form at every point of the overlap. -/
lemma p1nstScLoc_iff_at [Nonempty Φ₀.O] :
    P1nstScLoc Φ Φ₀ ↔ ∀ q ∈ p1nstV Φ Φ₀, P1nstScLocAt Φ Φ₀ q := Iff.rfl

variable {Φ₁ Φ₂ Φ₃ : (t4gCat Ob haut).Uniformizer} [Nonempty Φ₂.O] [Nonempty Φ₃.O]
  [Subsingleton Φ₃.G]

/-- **The overlaps compose**: if `q` lies in the overlap of `Ψ₁`, `Ψ₂` and `τ₁₂(q)` in that of
`Ψ₂`, `Ψ₃`, then `q` lies in the overlap of `Ψ₁`, `Ψ₃` and `τ₁₃(q) = τ₂₃(τ₁₂(q))`. -/
theorem p1nst_V_trans {q : Φ₁.O} (hq : q ∈ p1nstV Φ₁ Φ₂)
    (hq' : p1nstTau Φ₁ Φ₂ q ∈ p1nstV Φ₂ Φ₃) :
    q ∈ p1nstV Φ₁ Φ₃ ∧ p1nstTau Φ₁ Φ₃ q = p1nstTau Φ₂ Φ₃ (p1nstTau Φ₁ Φ₂ q) := by
  obtain ⟨f⟩ := p1nstTau_iso hq
  obtain ⟨f'⟩ := p1nstTau_iso hq'
  exact ⟨⟨_, ⟨f.trans f'⟩⟩, (p1nstTau_eq_of_iso (f.trans f')).symm⟩

omit [Subsingleton Φ₃.G] in
/-- Only the values of `f` on `U` matter for an sc-diffeomorphism `f : U → V`. -/
lemma p1nst_diffeo_congr {f f' : Φ₁.O → Φ₃.O} {g : Φ₃.O → Φ₁.O} {U : Set Φ₁.O}
    {V : Set Φ₃.O} (h : Φ₁.P.IsScDiffeoOn Φ₃.P f g U V) (hff' : EqOn f f' U) :
    Φ₁.P.IsScDiffeoOn Φ₃.P f' g U V where
  isScSmoothOn := h.isScSmoothOn.congr hff'
  isScSmoothOn_inv := h.isScSmoothOn_inv
  mapsTo x hx := by rw [← hff' hx]; exact h.mapsTo hx
  mapsTo_inv := h.mapsTo_inv
  left_inv x hx := by rw [← hff' hx]; exact h.left_inv x hx
  right_inv y hy := by rw [← hff' (h.mapsTo_inv hy)]; exact h.right_inv y hy

/-- **The local forms compose**: the local form of `τ₁₂` at `q` and that of `τ₂₃` at `τ₁₂(q)`
give the local form of `τ₁₃` at `q`. -/
theorem p1nst_scLocAt_comp {q : Φ₁.O} (h₁₂ : P1nstScLocAt Φ₁ Φ₂ q)
    (h₂₃ : P1nstScLocAt Φ₂ Φ₃ (p1nstTau Φ₁ Φ₂ q)) : P1nstScLocAt Φ₁ Φ₃ q := by
  obtain ⟨W₁, g₁, hqW₁, hW₁V, hd₁⟩ := h₁₂
  obtain ⟨W₂, g₂, hqW₂, hW₂V, hd₂⟩ := h₂₃
  set τ₁₂ := p1nstTau Φ₁ Φ₂
  set τ₂₃ := p1nstTau Φ₂ Φ₃
  set W : Set Φ₁.O := W₁ ∩ τ₁₂ ⁻¹' W₂ with hW
  have hWo : IsOpen W := hd₁.isScSmoothOn.continuousOn.isOpen_inter_preimage
    hd₁.isOpen_source hd₂.isOpen_source
  have hd₁' := hd₁.restrict hWo inter_subset_left
  set V' : Set Φ₂.O := τ₁₂ '' W₁ ∩ g₁ ⁻¹' W with hV'
  have hV'o : IsOpen V' := hd₁'.isOpen_target
  have hV'W₂ : V' ⊆ W₂ := fun y hy => by
    have e := hd₁.right_inv y hy.1
    rw [← e]
    exact hy.2.2
  have hd₂' := hd₂.restrict hV'o hV'W₂
  have hc := hd₂'.comp hd₁'
  have hmem : ∀ x ∈ W, x ∈ p1nstV Φ₁ Φ₃ ∧ p1nstTau Φ₁ Φ₃ x = τ₂₃ (τ₁₂ x) := fun x hx =>
    p1nst_V_trans (hW₁V hx.1) (hW₂V hx.2)
  have hc' := p1nst_diffeo_congr hc fun x hx => ((hmem x hx).2).symm
  have e := hc'.image_eq
  rw [← e] at hc'
  exact ⟨W, g₁ ∘ g₂, ⟨hqW₁, hqW₂⟩, fun x hx => (hmem x hx).1, hc'⟩

end Gen

/-! ## 2. Ghost-bubble charts: independence of the family, and chains -/

section Pair

variable {c c' c'' : p1Conf3} {r r' r'' : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h' : P1NFRad hA δ h0 hmono hD c' r') (hS' : P1NPSig hA δ h0 hmono hD r')
  (h'' : P1NFRad hA δ h0 hmono hD c'' r'') (hS'' : P1NPSig hA δ h0 hmono hD r'')
  (h1 : ∀ j, A.s0 j = 1)

/-- **`P1NNScLocNear` does not depend on the family**: for two families containing the objects of
`N_s(c)` and `N_s(c')`, the two statements are the same. -/
theorem p1nn_near_iff_family {ι ι' : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
    {Ob' : ι' → Set (StableMap omS2 3 3 (δ 0))}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    {haut' : ∀ α ∈ ⋃ i, Ob' i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
    (hN' : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h' ⊆ ⋃ i, Ob i)
    (hM : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob' i)
    (hM' : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h' ⊆ ⋃ i, Ob' i)
    (V₁ : Set (ULift.{1} (p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r))) :
    P1NNScLocNear s h hS h' hS' h1 hN hN' (haut := haut) V₁ ↔
      P1NNScLocNear s h hS h' hS' h1 hM hM' (haut := haut') V₁ :=
  Iff.rfl

/-- **The family of three ghost-bubble charts** `N_s(c)`, `N_s(c'')`, `N_s(c')`. -/
def p1nn3Ob : Fin 3 → Set (StableMap omS2 3 3 (δ 0))
  | 0 => p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h
  | 1 => p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h''
  | 2 => p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h'

include hS hS' hS'' in
/-- **The hypothesis `haut` holds for the family of three charts.** -/
theorem p1nn3_haut :
    ∀ α ∈ ⋃ i, p1nn3Ob (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h' h'' i,
      ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := by
  intro α hα g
  obtain ⟨i, hi⟩ := mem_iUnion.1 hα
  fin_cases i
  · exact p1nst_haut s h hS α hi g
  · exact p1nst_haut s h'' hS'' α hi g
  · exact p1nst_haut s h' hS' α hi g

lemma p1nn3_sub0 : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆
    ⋃ i, p1nn3Ob (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h' h'' i :=
  subset_iUnion (p1nn3Ob (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h' h'') 0

lemma p1nn3_sub1 : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h'' ⊆
    ⋃ i, p1nn3Ob (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h' h'' i :=
  subset_iUnion (p1nn3Ob (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h' h'') 1

lemma p1nn3_sub2 : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h' ⊆
    ⋃ i, p1nn3Ob (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h' h'' i :=
  subset_iUnion (p1nn3Ob (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h' h'') 2

local notation "H3" => p1nn3_haut (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h hS h' hS'
  h'' hS''
local notation "Ψ₁" => p1nstN s h hS h1 (p1nn3_sub0 (hG := hG) (hσ := hσ) (hδ0 := hδ0)
  (hβ := hβ) s h h' h'') (haut := H3)
local notation "Ψ₂" => p1nstN s h'' hS'' h1 (p1nn3_sub1 (hG := hG) (hσ := hσ) (hδ0 := hδ0)
  (hβ := hβ) s h h' h'') (haut := H3)
local notation "Ψ₃" => p1nstN s h' hS' h1 (p1nn3_sub2 (hG := hG) (hσ := hσ) (hδ0 := hδ0)
  (hβ := hβ) s h h' h'') (haut := H3)

/-- **`P1NNScLocNear` through an intermediate chart**: if every point `q` of the overlap of
`N_s(c)` and `N_s(c')` outside `V₁` lies in the overlap with an intermediate chart `N_s(c'')`,
`τ(q)` lies in the overlap of `N_s(c'')` and `N_s(c')`, and both transitions have the local form
at these points (on the family of the three charts), then `P1NNScLocNear` holds for the pair, on
every family containing it. -/
theorem p1nn_near_of_chain {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
    (hN' : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h' ⊆ ⋃ i, Ob i)
    (V₁ : Set (ULift.{1} (p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)))
    (H : ∀ q ∈ p1nstV Ψ₁ Ψ₃, q ∉ V₁ →
      q ∈ p1nstV Ψ₁ Ψ₂ ∧ p1nstTau Ψ₁ Ψ₂ q ∈ p1nstV Ψ₂ Ψ₃ ∧
        P1nstScLocAt Ψ₁ Ψ₂ q ∧ P1nstScLocAt Ψ₂ Ψ₃ (p1nstTau Ψ₁ Ψ₂ q)) :
    P1NNScLocNear s h hS h' hS' h1 hN hN' (haut := haut) V₁ := by
  have key : P1NNScLocNear s h hS h' hS' h1
      (p1nn3_sub0 (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h' h'')
      (p1nn3_sub2 (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h' h'') (haut := H3) V₁ := by
    intro q hq hq₁
    obtain ⟨-, -, h₁₂, h₂₃⟩ := H q hq hq₁
    exact p1nst_scLocAt_comp h₁₂ h₂₃
  exact key

/-- **Witness for the hypothesis of `p1nn_near_of_chain`**: for `c'' = c' = c` (same radius) every
point lies in all overlaps and the local forms hold with `τ = id` (`GWMemoir.p1nst_scLoc_self`),
so `p1nn_near_of_chain` applies. -/
theorem p1nn_near_of_chain_self (V₁ : Set (ULift.{1} (p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r))) :
    P1NNScLocNear s h hS h hS h1
      (p1nn3_sub0 (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h h)
      (p1nn3_sub0 (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h h)
      (haut := p1nn3_haut (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h hS h hS h hS) V₁ := by
  refine p1nn_near_of_chain s h hS h hS h hS h1 _ _ V₁ fun q hq _ => ?_
  have hall : ∀ z, z ∈ p1nstV (p1nstN s h hS h1 (p1nn3_sub0 (hG := hG) (hσ := hσ) (hδ0 := hδ0)
      (hβ := hβ) s h h h) (haut := p1nn3_haut (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h
        hS h hS h hS))
      (p1nstN s h hS h1 (p1nn3_sub0 (hG := hG) (hσ := hσ) (hδ0 := hδ0)
      (hβ := hβ) s h h h) (haut := p1nn3_haut (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h
        hS h hS h hS)) := fun z => ⟨z, ⟨StableMap.Iso.refl _⟩⟩
  exact ⟨hq, hall _, p1nst_scLoc_self q hq, p1nst_scLoc_self _ (hall _)⟩

end Pair

end GWMemoir
