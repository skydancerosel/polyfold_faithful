import GWMemoir.P1NSmTo2

/-!
# Two charts that meet the smooth chart: the transition from chart maps and a local form off it

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 and Theorem 3.13
(pp. 70–75), for the global model of `Z̄_{0,3}(ℙ¹, [ℙ¹])`: two charts `Ψ₁`, `Ψ₂` with trivial
groups on a family `t4gCat Ob haut`, each with a chart map into a third chart `Ψ₀` (in the
application the smooth chart) on the points whose objects are isomorphic to objects of `Ψ₀`.

Over the overlap with `Ψ₀` the transition of `(Ψ₁, Ψ₂)` is the composition of the two chart maps
(`T4gChartTo.localTransOn_comp`).  What is left is the local form of the transition at the points
of the overlap of `Ψ₁` and `Ψ₂` whose objects are not isomorphic to objects of `Ψ₀` (for the nodal
charts: the points near the nodal strata).  One local form, for the order `(Ψ₁, Ψ₂)`, gives the
local transition property in both orders.

* `P1gScLocOff Ψ₁ Ψ₂ V₁`: near every point of the overlap `p1nstV Ψ₁ Ψ₂` outside `V₁`, the map
  `p1nstTau Ψ₁ Ψ₂` is an sc-diffeomorphism of a neighbourhood onto its image (for two ghost-bubble
  charts of one stratum this is `P1NNScLocNear`);
* **`p1g_localTrans_of_off`**, **`p1g_localTrans_inv_of_off`**: with chart maps `Ψ₁ → Ψ₀` on
  `V₁` and `Ψ₂ → Ψ₀` on `V₂`, `P1gScLocOff Ψ₁ Ψ₂ V₁` gives `T4gLocalTrans Ψ₁ Ψ₂` and
  `T4gLocalTrans Ψ₂ Ψ₁`;
* `p1g_scLocOff_of_scLoc`: the full local form `P1nstScLoc` gives `P1gScLocOff` for every `V₁`;
* witness: `p1g_scLocOff_self` (a chart with itself, `τ = id`).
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

variable (Φ₁ Φ₂ : (t4gCat Ob haut).Uniformizer) in
/-- **The local form of the transition `Ψ₁ → Ψ₂` off a set `V₁`**: near every point of the
overlap `p1nstV Ψ₁ Ψ₂` outside `V₁`, `τ = p1nstTau Ψ₁ Ψ₂` is an sc-diffeomorphism of a
neighbourhood onto its image. -/
def P1gScLocOff [Nonempty Φ₂.O] (V₁ : Set Φ₁.O) : Prop :=
  ∀ q ∈ p1nstV Φ₁ Φ₂, q ∉ V₁ → ∃ (W : Set Φ₁.O) (g : Φ₂.O → Φ₁.O), q ∈ W ∧
    W ⊆ p1nstV Φ₁ Φ₂ ∧ Φ₁.P.IsScDiffeoOn Φ₂.P (p1nstTau Φ₁ Φ₂) g W (p1nstTau Φ₁ Φ₂ '' W)

variable {Φ₁ Φ₂ Φ₀ : (t4gCat Ob haut).Uniformizer}

/-- `P1nstScLoc` gives `P1gScLocOff` for every `V₁`. -/
theorem p1g_scLocOff_of_scLoc [Nonempty Φ₂.O] (H : P1nstScLoc Φ₁ Φ₂) (V₁ : Set Φ₁.O) :
    P1gScLocOff Φ₁ Φ₂ V₁ := fun q hq _ => H q hq

/-- **Witness for `P1gScLocOff`**: a chart with a trivial group and itself (`τ = id`), for every
`V₁`. -/
theorem p1g_scLocOff_self [Nonempty Φ₁.O] [Subsingleton Φ₁.G] (V₁ : Set Φ₁.O) :
    P1gScLocOff Φ₁ Φ₁ V₁ :=
  p1g_scLocOff_of_scLoc p1nst_scLoc_self V₁

variable [Subsingleton Φ₀.G] [Nonempty Φ₂.O] [Subsingleton Φ₂.G]
  {V₁ : Set Φ₁.O} {τ₁ : Φ₁.O → Φ₀.O} {g₁ : Φ₀.O → Φ₁.O}
  {V₂ : Set Φ₂.O} {τ₂ : Φ₂.O → Φ₀.O} {g₂ : Φ₀.O → Φ₂.O}

/-- **The local transition property of `(Ψ₁, Ψ₂)`** from the chart maps `Ψ₁ → Ψ₀` on `V₁`,
`Ψ₂ → Ψ₀` on `V₂` (on the elements with source in `V₁`) and the local form off `V₁`. -/
theorem p1g_localTrans_of_off (H₁ : T4gChartTo Φ₁ Φ₀ V₁ τ₁ g₁)
    (H₂ : T4gChartTo Φ₂ Φ₀ V₂ τ₂ g₂) (H : P1gScLocOff Φ₁ Φ₂ V₁) :
    T4gLocalTrans Ob haut Φ₁ Φ₂ := by
  refine t4g_localTrans_of_on (S := V₁) (H₁.localTransOn_comp H₂) fun t ht => ?_
  obtain ⟨f⟩ := t4g_iso_of_trans t
  have hV : t.src ∈ p1nstV Φ₁ Φ₂ := ⟨t.tgt, ⟨f⟩⟩
  obtain ⟨W, g, hW, hWV, hd⟩ := H t.src hV ht
  exact ⟨W, p1nstTau Φ₁ Φ₂, g, hd.isOpen_source, hW, (p1nstTau_eq_of_iso f).symm,
    fun q hq => p1nstTau_iso (hWV hq), hd⟩

/-- **The local transition property of `(Ψ₂, Ψ₁)`** from the same data: on the elements with
source in `V₂` by composition through `Ψ₀`; an element `t` with source outside `V₂` has its target
in the overlap of `Ψ₁` with `Ψ₂` and outside `V₁`, and the inverse of the local form there is
the transition. -/
theorem p1g_localTrans_inv_of_off (H₁ : T4gChartTo Φ₁ Φ₀ V₁ τ₁ g₁)
    (H₂ : T4gChartTo Φ₂ Φ₀ V₂ τ₂ g₂) (H : P1gScLocOff Φ₁ Φ₂ V₁) :
    T4gLocalTrans Ob haut Φ₂ Φ₁ := by
  refine t4g_localTrans_of_on (S := V₂) (H₂.localTransOn_comp H₁) fun t ht => ?_
  obtain ⟨f⟩ := t4g_iso_of_trans t
  have hqV : t.tgt ∈ p1nstV Φ₁ Φ₂ := ⟨t.src, ⟨f.symm⟩⟩
  have hq1 : t.tgt ∉ V₁ := fun hq => by
    obtain ⟨f₁⟩ := H₁.iso t.tgt hq
    exact ht (H₂.dom t.src (τ₁ t.tgt) ⟨f.trans f₁⟩)
  obtain ⟨W, g, hW, hWV, hd⟩ := H t.tgt hqV hq1
  have hτq : p1nstTau Φ₁ Φ₂ t.tgt = t.src := (p1nstTau_eq_of_iso f.symm).symm
  refine ⟨p1nstTau Φ₁ Φ₂ '' W, g, p1nstTau Φ₁ Φ₂, hd.isOpen_target, ⟨t.tgt, hW, hτq⟩, ?_,
    ?_, ?_⟩
  · rw [← hτq]
    exact hd.left_inv _ hW
  · rintro z ⟨q', hq', rfl⟩
    rw [hd.left_inv q' hq']
    obtain ⟨f'⟩ := p1nstTau_iso (hWV hq')
    exact ⟨f'.symm⟩
  · rw [hd.symm.image_eq]
    exact hd.symm.image_eq.symm ▸ hd.symm

/-- **Both orders from chart maps into a third chart and one local form off `V₁`.** -/
theorem p1g_localTrans_pair_of_off (H₁ : T4gChartTo Φ₁ Φ₀ V₁ τ₁ g₁)
    (H₂ : T4gChartTo Φ₂ Φ₀ V₂ τ₂ g₂) (H : P1gScLocOff Φ₁ Φ₂ V₁) :
    T4gLocalTrans Ob haut Φ₁ Φ₂ ∧ T4gLocalTrans Ob haut Φ₂ Φ₁ :=
  ⟨p1g_localTrans_of_off H₁ H₂ H, p1g_localTrans_inv_of_off H₁ H₂ H⟩

end Gen

end GWMemoir
