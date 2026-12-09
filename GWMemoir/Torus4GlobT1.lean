import GWMemoir.Torus4GlobUnion

/-!
# Chart maps between uniformizers with trivial isotropy, and the local transition property

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.3 (Theorem 3.13,
Lemmas 3.14–3.17, pp. 70–73), read against the 2021 book, Definition 19.1.3 and Theorem 19.2.2,
for the families of `GWMemoir.Torus4GlobUnion`.

Let `Ψ`, `Ψ₀` be uniformizers on `t4gCat` and let `Ψ₀` have a trivial group.  A **chart map**
`Ψ → Ψ₀` on an open `V ⊆ O` is an sc-diffeomorphism `τ : V → τ(V)` with `Ψ(q) ≅ Ψ₀(τ q)` on
`V`, such that every object of `Ψ` isomorphic to an object of `Ψ₀` is at a point of `V`
(`T4gChartTo`).  This is the shape of the transition between a nodal chart and the smooth chart
over the region `a ≠ 0` (the memoir's Lemma 3.17 on the core and the necks, with Theorem 2.55 and
its corollary).

* **`t4g_eq_of_iso`**: two isomorphic objects of `Ψ₀` are at the same point.
* **`T4gChartTo.localTrans`**, **`T4gChartTo.localTrans_inv`**: the local transition property
  (`T4gLocalTrans`) of `(Ψ, Ψ₀)` and of `(Ψ₀, Ψ)`.
* `T4gLocalTransOn`: the local transition property at the elements whose source lies in a set;
  `t4g_localTrans_of_on`.
* **`T4gChartTo.localTransOn_comp`**: two chart maps `Ψ₁ → Ψ₀`, `Ψ₂ → Ψ₀` give the local transition
  property of `(Ψ₁, Ψ₂)` at every element whose source lies in `V₁`, through
  `g₂ ∘ τ₁` on `V₁ ∩ τ₁⁻¹(τ₂(V₂))`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}

variable {ι : Type} {Ob : ι → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-! ## 1. Isomorphic objects of a uniformizer with a trivial group -/

section Iso

/-- **Two isomorphic objects of a uniformizer with a trivial group are at the same point.** -/
theorem t4g_eq_of_iso {Φ : (t4gCat Ob haut).Uniformizer} [Subsingleton Φ.G] {z z' : Φ.O}
    (f : StableMap.Iso (Φ.obj z).1 (Φ.obj z').1) : z = z' := by
  have e := t4g_trans_eq_of_src (Φ := Φ) (Φ' := Φ) (a := t4gTr z z' f) (b := Φ.hat (1, z)) rfl
  have e' := congrArg GroupoidStr.TransitionSet.tgt e
  change z' = (1 : Φ.G) • z at e'
  rw [one_smul] at e'
  exact e'.symm

/-- The source and target of an element of `M(Ψ, Ψ')` carry isomorphic objects. -/
lemma t4g_iso_of_trans {Φ Φ' : (t4gCat Ob haut).Uniformizer} (h : Φ.Trans Φ') :
    Nonempty (StableMap.Iso (Φ.obj h.src).1 (Φ'.obj h.tgt).1) :=
  (t4g_trans_exists_iff h.src h.tgt).1 ⟨h, rfl, rfl⟩

end Iso

/-! ## 2. Chart maps -/

section Chart

/-- **A chart map `Ψ → Ψ₀` on `V`**: an sc-diffeomorphism `τ : V → τ(V)` (inverse `g`) with
`Ψ(q) ≅ Ψ₀(τ q)` on `V`, such that every point of `O` whose object is isomorphic to an object of
`Ψ₀` lies in `V`. -/
structure T4gChartTo (Φ Φ₀ : (t4gCat Ob haut).Uniformizer) (V : Set Φ.O) (τ : Φ.O → Φ₀.O)
    (g : Φ₀.O → Φ.O) : Prop where
  diffeo : Φ.P.IsScDiffeoOn Φ₀.P τ g V (τ '' V)
  iso : ∀ q ∈ V, Nonempty (StableMap.Iso (Φ.obj q).1 (Φ₀.obj (τ q)).1)
  dom : ∀ q z, Nonempty (StableMap.Iso (Φ.obj q).1 (Φ₀.obj z).1) → q ∈ V

variable {Φ Φ₀ : (t4gCat Ob haut).Uniformizer} {V : Set Φ.O} {τ : Φ.O → Φ₀.O}
  {g : Φ₀.O → Φ.O}

lemma T4gChartTo.isOpen (H : T4gChartTo Φ Φ₀ V τ g) : IsOpen V := H.diffeo.isOpen_source

lemma T4gChartTo.isOpen_image (H : T4gChartTo Φ Φ₀ V τ g) : IsOpen (τ '' V) :=
  H.diffeo.isOpen_target

lemma T4gChartTo.continuousOn (H : T4gChartTo Φ Φ₀ V τ g) : ContinuousOn τ V :=
  H.diffeo.isScSmoothOn.continuousOn

lemma T4gChartTo.continuousOn_inv (H : T4gChartTo Φ Φ₀ V τ g) : ContinuousOn g (τ '' V) :=
  H.diffeo.isScSmoothOn_inv.continuousOn

/-- **An object of `Ψ` isomorphic to `Ψ₀(z)` is at a point `q ∈ V` with `z = τ(q)`.** -/
theorem T4gChartTo.eq_tau [Subsingleton Φ₀.G] (H : T4gChartTo Φ Φ₀ V τ g) {q : Φ.O} {z : Φ₀.O}
    (f : StableMap.Iso (Φ.obj q).1 (Φ₀.obj z).1) : q ∈ V ∧ z = τ q := by
  have hq := H.dom q z ⟨f⟩
  obtain ⟨f'⟩ := H.iso q hq
  exact ⟨hq, t4g_eq_of_iso (f.symm.trans f')⟩

/-- `Ψ(g z) ≅ Ψ₀(z)` on `τ(V)`. -/
lemma T4gChartTo.iso_inv (H : T4gChartTo Φ Φ₀ V τ g) {z : Φ₀.O} (hz : z ∈ τ '' V) :
    Nonempty (StableMap.Iso (Φ.obj (g z)).1 (Φ₀.obj z).1) := by
  obtain ⟨p, hp, rfl⟩ := hz
  rw [H.diffeo.left_inv p hp]
  exact H.iso p hp

/-- **The local transition property of `(Ψ, Ψ₀)` from a chart map.** -/
theorem T4gChartTo.localTrans [Subsingleton Φ₀.G] (H : T4gChartTo Φ Φ₀ V τ g) :
    T4gLocalTrans Ob haut Φ Φ₀ := by
  intro h
  obtain ⟨f⟩ := t4g_iso_of_trans h
  obtain ⟨hV, hz⟩ := H.eq_tau f
  exact ⟨V, τ, g, H.isOpen, hV, hz.symm, H.iso, H.diffeo⟩

/-- **The local transition property of `(Ψ₀, Ψ)` from a chart map**: `g` on `τ(V)`. -/
theorem T4gChartTo.localTrans_inv [Subsingleton Φ₀.G] (H : T4gChartTo Φ Φ₀ V τ g) :
    T4gLocalTrans Ob haut Φ₀ Φ := by
  intro h
  obtain ⟨f⟩ := t4g_iso_of_trans h
  obtain ⟨hV, hz⟩ := H.eq_tau f.symm
  refine ⟨τ '' V, g, τ, H.isOpen_image, ⟨h.tgt, hV, hz.symm⟩, ?_, fun z hz' => ?_, ?_⟩
  · rw [hz]
    exact H.diffeo.left_inv _ hV
  · obtain ⟨f'⟩ := H.iso_inv hz'
    exact ⟨f'.symm⟩
  · rw [H.diffeo.symm.image_eq]
    exact H.diffeo.symm.image_eq.symm ▸ H.diffeo.symm

end Chart

/-! ## 3. The local transition property at the elements with source in a set -/

section On

variable (Ob haut) in
/-- **The local transition property of `(Ψ, Ψ')` at the elements of `M(Ψ, Ψ')` whose source lies
in `S`.** -/
def T4gLocalTransOn (Φ Φ' : (t4gCat Ob haut).Uniformizer) (S : Set Φ.O) : Prop :=
  ∀ h : Φ.Trans Φ', h.src ∈ S → ∃ (V : Set Φ.O) (τ : Φ.O → Φ'.O) (g : Φ'.O → Φ.O),
    IsOpen V ∧ h.src ∈ V ∧ τ h.src = h.tgt ∧
    (∀ q ∈ V, Nonempty (StableMap.Iso (Φ.obj q).1 (Φ'.obj (τ q)).1)) ∧
    Φ.P.IsScDiffeoOn Φ'.P τ g V (τ '' V)

variable {Φ Φ' : (t4gCat Ob haut).Uniformizer}

/-- The local transition property from the property on `S` and on its complement. -/
theorem t4g_localTrans_of_on {S : Set Φ.O} (h₁ : T4gLocalTransOn Ob haut Φ Φ' S)
    (h₂ : T4gLocalTransOn Ob haut Φ Φ' Sᶜ) : T4gLocalTrans Ob haut Φ Φ' := fun h => by
  by_cases hs : h.src ∈ S
  · exact h₁ h hs
  · exact h₂ h hs

/-- The property holds on every set containing no source of an element of `M(Ψ, Ψ')`. -/
theorem t4g_localTransOn_of_empty {S : Set Φ.O} (hS : ∀ h : Φ.Trans Φ', h.src ∉ S) :
    T4gLocalTransOn Ob haut Φ Φ' S := fun h hs => absurd hs (hS h)

/-- **Composition through a third chart**: chart maps `Ψ₁ → Ψ₀` on `V₁` and `Ψ₂ → Ψ₀` on `V₂`
give the local transition property of `(Ψ₁, Ψ₂)` at every element whose source lies in `V₁`, with
the transition `g₂ ∘ τ₁` on `V₁ ∩ τ₁⁻¹(τ₂(V₂))`. -/
theorem T4gChartTo.localTransOn_comp {Φ₁ Φ₂ Φ₀ : (t4gCat Ob haut).Uniformizer}
    [Subsingleton Φ₀.G] {V₁ : Set Φ₁.O} {τ₁ : Φ₁.O → Φ₀.O} {g₁ : Φ₀.O → Φ₁.O}
    {V₂ : Set Φ₂.O} {τ₂ : Φ₂.O → Φ₀.O} {g₂ : Φ₀.O → Φ₂.O}
    (H₁ : T4gChartTo Φ₁ Φ₀ V₁ τ₁ g₁) (H₂ : T4gChartTo Φ₂ Φ₀ V₂ τ₂ g₂) :
    T4gLocalTransOn Ob haut Φ₁ Φ₂ V₁ := by
  intro h hs
  obtain ⟨f⟩ := t4g_iso_of_trans h
  obtain ⟨f₁⟩ := H₁.iso h.src hs
  obtain ⟨ht, hz⟩ := H₂.eq_tau (f.symm.trans f₁)
  set W := V₁ ∩ τ₁ ⁻¹' (τ₂ '' V₂) with hW
  have hWo : IsOpen W := H₁.continuousOn.isOpen_inter_preimage H₁.isOpen H₂.isOpen_image
  have hsW : h.src ∈ W := ⟨hs, h.tgt, ht, hz.symm⟩
  set Y := τ₁ '' V₁ ∩ g₁ ⁻¹' W with hY
  have hd₁ := H₁.diffeo.restrict hWo inter_subset_left
  have hYsub : Y ⊆ τ₂ '' V₂ := fun y hy => by
    have h1 := hy.2.2
    rw [mem_preimage] at h1
    obtain ⟨p, hp, hpy⟩ := hy.1
    rw [← hpy, H₁.diffeo.left_inv p hp] at h1
    rw [← hpy]
    exact h1
  have hYo : IsOpen Y :=
    H₁.continuousOn_inv.isOpen_inter_preimage H₁.isOpen_image hWo
  have hd₂ := H₂.diffeo.symm.restrict hYo hYsub
  have hd := hd₂.comp hd₁
  refine ⟨W, g₂ ∘ τ₁, g₁ ∘ τ₂, hWo, hsW, ?_, fun q hq => ?_, ?_⟩
  · change g₂ (τ₁ h.src) = h.tgt
    rw [hz]
    exact H₂.diffeo.left_inv _ ht
  · obtain ⟨f₁'⟩ := H₁.iso q hq.1
    obtain ⟨f₂'⟩ := H₂.iso_inv hq.2
    exact ⟨f₁'.trans f₂'.symm⟩
  · rw [hd.image_eq]
    exact hd

end On

end GWMemoir
