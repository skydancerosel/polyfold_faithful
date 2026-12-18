import GWMemoir.P1GlobGen

/-!
# Transitions through an auxiliary model: local charts of two uniformizers into one model

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75): the transition between two charts at a point is
read through a third parametrization of the objects near that point.  In the memoir, for two
gluing charts at a glued point (`a ≠ 0`), this third parametrization is the smooth one: the glued
map on `S_a` is read on `S²` through the isomorphism of the domains determined by the marked points.

Here the third parametrization is an **auxiliary model**: an M-polyfold `X₀` (structure `P₀`)
and a relation `Rep α z` ("the stable map `α` is represented at `z`").  It need not be a
uniformizer of the category of the family: its points need not carry stable maps at all.  Two
conditions are asked of `Rep`:

* `P1ggRepUniq Rep`: isomorphic stable maps are represented at the same point;
* `P1ggRepIso Rep`: two stable maps represented at the same point are isomorphic.

A **local chart** of a uniformizer `Ψ` into the model at `q` (`P1ggLocChart`) is an
sc-diffeomorphism `τ₀ : W → τ₀(W)` of an open neighbourhood `W` of `q` with `Ψ(q')` represented
at `τ₀(q')` for `q' ∈ W`.

* **`p1gg_locAt_of_charts`**: if `Ψ₂` has a trivial group, `q` is in the overlap of `Ψ₁` with
  `Ψ₂`, `Ψ₁` has a local chart at `q` and `Ψ₂` a local chart at `τ q` (`τ = p1nstTau Ψ₁ Ψ₂`),
  both into the same model, then `τ` is an sc-diffeomorphism of a neighbourhood of `q` (inside the
  overlap) onto its image: `τ = g₂ ∘ τ₁` there.
* **`p1gg_scLocOff_of_charts`**: `P1gScLocOff Ψ₁ Ψ₂ V₁` from the local form at the overlap points
  of a set `N` (off `V₁`) and local charts into one model at the other overlap points off `V₁`
  and at their partners.
* The model may vary with the point: **`p1gg_scLocOff_of_charts_fam`** allows a family of models
  `X₀ R`, `R ∈ ι₀`, one for each point.

## Witnesses

The second chart is a model for itself (`p1ggSelfRep`): `Rep α z` is `α ≅ Ψ₂(z)`; both
conditions hold (`p1gg_selfRep_uniq`, `p1gg_selfRep_iso`), `Ψ₂` has the identity as local chart
at every point (`p1gg_locChart_self`), and a local chart of `Ψ₁` into this model at `q` is the
same as the local form of `τ` at `q` (**`p1gg_locChart_selfRep_iff`**).  So the reduction does
not lose anything: the local form of `τ` holds at `q` iff `Ψ₁` and `Ψ₂` have local charts into
some common model at `q` and `τ q` (**`p1gg_locAt_iff_exists_model`**).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

section Gen

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}
  {ι : Type} {Ob : ι → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-! ## 1. The model and the local charts -/

section Model

variable {X₀ : Type*} [TopologicalSpace X₀] [T2Space X₀] [ParacompactSpace X₀]

/-- **Isomorphic stable maps are represented at the same point.** -/
def P1ggRepUniq (Rep : StableMap om m k d → X₀ → Prop) : Prop :=
  ∀ α β z z', Nonempty (StableMap.Iso α β) → Rep α z → Rep β z' → z = z'

/-- **Two stable maps represented at the same point are isomorphic.** -/
def P1ggRepIso (Rep : StableMap om m k d → X₀ → Prop) : Prop :=
  ∀ α β z, Rep α z → Rep β z → Nonempty (StableMap.Iso α β)

/-- **A local chart of `Ψ` into the model `(X₀, P₀, Rep)` at `q`**: an sc-diffeomorphism
`τ₀ : W → τ₀(W)` of an open neighbourhood `W` of `q` with `Ψ(q')` represented at `τ₀(q')` on
`W`. -/
def P1ggLocChart (Φ : (t4gCat Ob haut).Uniformizer) (P₀ : MPolyfold X₀)
    (Rep : StableMap om m k d → X₀ → Prop) (q : Φ.O) : Prop :=
  ∃ (W : Set Φ.O) (τ₀ : Φ.O → X₀) (g₀ : X₀ → Φ.O), q ∈ W ∧
    Φ.P.IsScDiffeoOn P₀ τ₀ g₀ W (τ₀ '' W) ∧ ∀ q' ∈ W, Rep (Φ.obj q').1 (τ₀ q')

variable {P₀ : MPolyfold X₀} {Rep : StableMap om m k d → X₀ → Prop}
  {Φ₁ Φ₂ : (t4gCat Ob haut).Uniformizer}

/-- **The local form of `τ = p1nstTau Ψ₁ Ψ₂` at `q` from local charts of `Ψ₁` at `q` and of
`Ψ₂` at `τ q` into one model**: on `W = W₁ ∩ τ₁⁻¹(τ₂(W₂))`, `τ = g₂ ∘ τ₁`. -/
theorem p1gg_locAt_of_charts [Nonempty Φ₂.O] [Subsingleton Φ₂.G] (hU : P1ggRepUniq Rep)
    (hI : P1ggRepIso Rep) {q : Φ₁.O} (hq : q ∈ p1nstV Φ₁ Φ₂) (H₁ : P1ggLocChart Φ₁ P₀ Rep q)
    (H₂ : P1ggLocChart Φ₂ P₀ Rep (p1nstTau Φ₁ Φ₂ q)) :
    ∃ (W : Set Φ₁.O) (g : Φ₂.O → Φ₁.O), q ∈ W ∧ W ⊆ p1nstV Φ₁ Φ₂ ∧
      Φ₁.P.IsScDiffeoOn Φ₂.P (p1nstTau Φ₁ Φ₂) g W (p1nstTau Φ₁ Φ₂ '' W) := by
  obtain ⟨W₁, τ₁, g₁, hq₁, hd₁, hr₁⟩ := H₁
  obtain ⟨W₂, τ₂, g₂, hq₂, hd₂, hr₂⟩ := H₂
  obtain ⟨f⟩ := p1nstTau_iso hq
  -- `τ₁ q = τ₂ (τ q)`
  have e₀ : τ₁ q = τ₂ (p1nstTau Φ₁ Φ₂ q) := hU _ _ _ _ ⟨f⟩ (hr₁ q hq₁) (hr₂ _ hq₂)
  set W := W₁ ∩ τ₁ ⁻¹' (τ₂ '' W₂) with hW
  have hWo : IsOpen W := hd₁.isScSmoothOn.continuousOn.isOpen_inter_preimage
    hd₁.isOpen_source hd₂.isOpen_target
  have hqW : q ∈ W := ⟨hq₁, _, hq₂, e₀.symm⟩
  -- on `W`, `Ψ₁(q') ≅ Ψ₂(g₂ (τ₁ q'))`
  have hiso : ∀ q' ∈ W, Nonempty (StableMap.Iso (Φ₁.obj q').1 (Φ₂.obj (g₂ (τ₁ q'))).1) := by
    rintro q' ⟨hq', w, hw, hwe⟩
    have h2 := hr₂ w hw
    rw [hwe, ← hd₂.left_inv w hw, hwe] at h2
    exact hI _ _ _ (hr₁ q' hq') h2
  have hWV : W ⊆ p1nstV Φ₁ Φ₂ := fun q' hq' => ⟨_, hiso q' hq'⟩
  have hτ : EqOn (g₂ ∘ τ₁) (p1nstTau Φ₁ Φ₂) W := fun q' hq' => by
    obtain ⟨f'⟩ := hiso q' hq'
    exact p1nstTau_eq_of_iso f'
  -- the composite `g₂ ∘ τ₁` on `W`
  set Y := τ₁ '' W₁ ∩ g₁ ⁻¹' W with hY
  have hd₁' := hd₁.restrict hWo inter_subset_left
  have hYsub : Y ⊆ τ₂ '' W₂ := fun y hy => by
    have h1 := hy.2.2
    rw [mem_preimage] at h1
    obtain ⟨p, hp, hpy⟩ := hy.1
    rw [← hpy, hd₁.left_inv p hp] at h1
    rw [← hpy]
    exact h1
  have hYo : IsOpen Y :=
    hd₁.isScSmoothOn_inv.continuousOn.isOpen_inter_preimage hd₁.isOpen_target hWo
  have hd₂' := hd₂.symm.restrict hYo hYsub
  have hd := (hd₂'.comp hd₁').congr hτ
  refine ⟨W, g₁ ∘ τ₂, hqW, hWV, ?_⟩
  rw [hd.image_eq]
  exact hd

/-- **`P1gScLocOff Ψ₁ Ψ₂ V₁` through one model**: the local form at the overlap points of a set
`N`, and local charts of `Ψ₁` at the other overlap points off `V₁` and of `Ψ₂` at their partners. -/
theorem p1gg_scLocOff_of_charts [Nonempty Φ₂.O] [Subsingleton Φ₂.G] (hU : P1ggRepUniq Rep)
    (hI : P1ggRepIso Rep) {V₁ N : Set Φ₁.O}
    (hN : ∀ q ∈ p1nstV Φ₁ Φ₂, q ∉ V₁ → q ∈ N → ∃ (W : Set Φ₁.O) (g : Φ₂.O → Φ₁.O), q ∈ W ∧
      W ⊆ p1nstV Φ₁ Φ₂ ∧ Φ₁.P.IsScDiffeoOn Φ₂.P (p1nstTau Φ₁ Φ₂) g W (p1nstTau Φ₁ Φ₂ '' W))
    (H₁ : ∀ q ∈ p1nstV Φ₁ Φ₂, q ∉ V₁ → q ∉ N → P1ggLocChart Φ₁ P₀ Rep q)
    (H₂ : ∀ q ∈ p1nstV Φ₁ Φ₂, q ∉ V₁ → q ∉ N → P1ggLocChart Φ₂ P₀ Rep (p1nstTau Φ₁ Φ₂ q)) :
    P1gScLocOff Φ₁ Φ₂ V₁ := fun q hq hV => by
  by_cases hqN : q ∈ N
  · exact hN q hq hV hqN
  · exact p1gg_locAt_of_charts hU hI hq (H₁ q hq hV hqN) (H₂ q hq hV hqN)

end Model

/-! ## 2. A family of models -/

section Fam

variable {ι₀ : Type*} {X₀ : ι₀ → Type*} [∀ R, TopologicalSpace (X₀ R)] [∀ R, T2Space (X₀ R)]
  [∀ R, ParacompactSpace (X₀ R)] {P₀ : ∀ R, MPolyfold (X₀ R)}
  {Rep : ∀ R, StableMap om m k d → X₀ R → Prop} {Φ₁ Φ₂ : (t4gCat Ob haut).Uniformizer}

/-- **`P1gScLocOff Ψ₁ Ψ₂ V₁` through a family of models**, one model for each point. -/
theorem p1gg_scLocOff_of_charts_fam [Nonempty Φ₂.O] [Subsingleton Φ₂.G]
    (hU : ∀ R, P1ggRepUniq (Rep R)) (hI : ∀ R, P1ggRepIso (Rep R)) {V₁ N : Set Φ₁.O}
    (hN : ∀ q ∈ p1nstV Φ₁ Φ₂, q ∉ V₁ → q ∈ N → ∃ (W : Set Φ₁.O) (g : Φ₂.O → Φ₁.O), q ∈ W ∧
      W ⊆ p1nstV Φ₁ Φ₂ ∧ Φ₁.P.IsScDiffeoOn Φ₂.P (p1nstTau Φ₁ Φ₂) g W (p1nstTau Φ₁ Φ₂ '' W))
    (H : ∀ q ∈ p1nstV Φ₁ Φ₂, q ∉ V₁ → q ∉ N → ∃ R, P1ggLocChart Φ₁ (P₀ R) (Rep R) q ∧
      P1ggLocChart Φ₂ (P₀ R) (Rep R) (p1nstTau Φ₁ Φ₂ q)) :
    P1gScLocOff Φ₁ Φ₂ V₁ := fun q hq hV => by
  by_cases hqN : q ∈ N
  · exact hN q hq hV hqN
  · obtain ⟨R, h₁, h₂⟩ := H q hq hV hqN
    exact p1gg_locAt_of_charts (hU R) (hI R) hq h₁ h₂

end Fam

/-! ## 3. Witness: the second chart as a model for itself -/

section Self

variable {Φ₁ Φ₂ : (t4gCat Ob haut).Uniformizer}

variable (Φ₂) in
/-- **The second chart as a model**: `α` is represented at `z` iff `α ≅ Ψ₂(z)`. -/
def p1ggSelfRep (α : StableMap om m k d) (z : Φ₂.O) : Prop :=
  Nonempty (StableMap.Iso α (Φ₂.obj z).1)

theorem p1gg_selfRep_uniq [Subsingleton Φ₂.G] : P1ggRepUniq (p1ggSelfRep Φ₂) := by
  rintro α β z z' ⟨f⟩ ⟨g⟩ ⟨g'⟩
  exact t4g_eq_of_iso ((g.symm.trans f).trans g')

theorem p1gg_selfRep_iso : P1ggRepIso (p1ggSelfRep Φ₂) := by
  rintro α β z ⟨g⟩ ⟨g'⟩
  exact ⟨g.trans g'.symm⟩

/-- **`Ψ₂` has the identity as local chart into itself at every point.** -/
theorem p1gg_locChart_self (z : Φ₂.O) : P1ggLocChart Φ₂ Φ₂.P (p1ggSelfRep Φ₂) z :=
  ⟨univ, id, id, mem_univ z, by rw [image_id]; exact MPolyfold.isScDiffeoOn_id isOpen_univ,
    fun _ _ => ⟨StableMap.Iso.refl _⟩⟩

/-- **A local chart of `Ψ₁` into the model `Ψ₂` at `q` is the local form of `τ` at `q`.** -/
theorem p1gg_locChart_selfRep_iff [Nonempty Φ₂.O] [Subsingleton Φ₂.G] {q : Φ₁.O} :
    P1ggLocChart Φ₁ Φ₂.P (p1ggSelfRep Φ₂) q ↔
      ∃ (W : Set Φ₁.O) (g : Φ₂.O → Φ₁.O), q ∈ W ∧ W ⊆ p1nstV Φ₁ Φ₂ ∧
        Φ₁.P.IsScDiffeoOn Φ₂.P (p1nstTau Φ₁ Φ₂) g W (p1nstTau Φ₁ Φ₂ '' W) := by
  constructor
  · rintro ⟨W, τ₀, g₀, hqW, hd, hr⟩
    have hWV : W ⊆ p1nstV Φ₁ Φ₂ := fun q' hq' => ⟨_, hr q' hq'⟩
    have he : EqOn τ₀ (p1nstTau Φ₁ Φ₂) W := fun q' hq' => by
      obtain ⟨f⟩ := hr q' hq'
      exact p1nstTau_eq_of_iso f
    have hd' := hd.congr he
    refine ⟨W, g₀, hqW, hWV, ?_⟩
    rw [hd'.image_eq]
    exact hd'
  · rintro ⟨W, g, hqW, hWV, hd⟩
    exact ⟨W, p1nstTau Φ₁ Φ₂, g, hqW, hd, fun q' hq' => p1nstTau_iso (hWV hq')⟩

/-- **The local form of `τ` at `q` holds iff `Ψ₁` at `q` and `Ψ₂` at `τ q` have local charts
into a common model** (with the two conditions on the representation). -/
theorem p1gg_locAt_iff_exists_model [Nonempty Φ₂.O] [Subsingleton Φ₂.G] {q : Φ₁.O}
    (hq : q ∈ p1nstV Φ₁ Φ₂) :
    (∃ (W : Set Φ₁.O) (g : Φ₂.O → Φ₁.O), q ∈ W ∧ W ⊆ p1nstV Φ₁ Φ₂ ∧
        Φ₁.P.IsScDiffeoOn Φ₂.P (p1nstTau Φ₁ Φ₂) g W (p1nstTau Φ₁ Φ₂ '' W)) ↔
      ∃ (P₀ : MPolyfold Φ₂.O) (Rep : StableMap om m k d → Φ₂.O → Prop), P1ggRepUniq Rep ∧
        P1ggRepIso Rep ∧ P1ggLocChart Φ₁ P₀ Rep q ∧ P1ggLocChart Φ₂ P₀ Rep (p1nstTau Φ₁ Φ₂ q) :=
  ⟨fun h => ⟨Φ₂.P, p1ggSelfRep Φ₂, p1gg_selfRep_uniq, p1gg_selfRep_iso,
      p1gg_locChart_selfRep_iff.2 h, p1gg_locChart_self _⟩,
    fun ⟨_, _, hU, hI, h₁, h₂⟩ => p1gg_locAt_of_charts hU hI hq h₁ h₂⟩

end Self

end Gen

end GWMemoir
