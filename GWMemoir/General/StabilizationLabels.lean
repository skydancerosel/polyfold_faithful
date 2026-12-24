import GWMemoir.General.StabilizationGerms
import GWMemoir.General.StabilizationMapExists
import GWMemoir.General.StableCurvesOrbifold

/-!
# Families of surfaces with other labels

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 2.1, Lemma 2.17 and Proposition 2.18.

In a good uniformizing family of stable maps the marked points `M ∪ Σ` of the domains are not ordered.  For the map
`(S, j, M, D, u) ↦` the stabilization of `(S, j, M, D)` the points of `M` are ordered, and the points of `Σ` are forgotten.  The
deformations and the small disk structures do not depend on the labels, as long as the marked points are the same.

* `MarkedSurface.relabel`: the same surface with another labelling of the marked points; `GoodDeformation.relabel`,
  **`GluingData.relabel`**.
* `IsTransition.coreContinuousAt_inv`, `StabContinuousAt.comp_right`, `StabContinuousAt.comp_left`: the inverses of a
  transition germ, and families of inclusions composed with families of isomorphisms.
* `StabilizesTo.relabel`: stabilizations do not depend on the labels.
* **`StabilizationInFamilies`**: Lemma 2.17 and Proposition 2.18 in the form used here: a universal family without some of the
  marked points has a stabilization in the sense of `HasStabilizationGerm`.
* **`exists_stabilizationChart`**: for gluing data with marked points `M ∪ Σ` the stabilizations of the surfaces with the ordered
  points `M` are near the centre the members of a universal family, with parameters depending smoothly on `(a, v)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure LocalFamily MarkedSurface

variable {L L' : Type}

/-! ## 1. Other labels -/

/-- **The surface with other labels** for the marked points. -/
def MarkedSurface.relabel (α : MarkedSurface L) (P : L' → Set α.X.S) : MarkedSurface L' := ⟨α.X, P⟩

section Relabel

variable {α : MarkedSurface L} {P : L' → Set α.X.S}

/-- An automorphism for the second labelling as one for the first. -/
def relabelAut (hA : (α.relabel P).Aut ≤ α.Aut) : (α.relabel P).Aut →* α.Aut := Subgroup.inclusion hA

variable (hA : (α.relabel P).Aut ≤ α.Aut) (hP : (α.relabel P).marks = α.marks)

include hP in
lemma Z_relabel : (α.relabel P).Z = α.Z := congrArg (· ∪ nodalPts α.X) hP

/-- **A good deformation of the surface with other labels.** -/
def GoodDeformation.relabel (𝔡 : GoodDeformation α) : GoodDeformation (α.relabel P) where
  E := 𝔡.E
  ρ := 𝔡.ρ.comp (relabelAut hA)
  natural := by
    obtain ⟨e, he⟩ := 𝔡.natural
    let q : α.H1 ≃ₗ[ℂ] (α.relabel P).H1 := Submodule.quotEquivOfEq _ _ (congrArg (imDbar α.X.j) (Z_relabel hP).symm)
    refine ⟨e.trans q, fun g v => ?_⟩
    have h1 := he (relabelAut hA g) v
    refine (congrArg q h1).trans ?_
    change _ = (α.relabel P).act g (q (e v))
    generalize e v = w
    obtain ⟨A, rfl⟩ := Submodule.mkQ_surjective _ w
    rfl
  V := 𝔡.V
  isOpen_V := 𝔡.isOpen_V
  zero_mem := 𝔡.zero_mem
  invariant g := 𝔡.invariant (relabelAut hA g)
  j := 𝔡.j
  j_zero := 𝔡.j_zero
  smooth := 𝔡.smooth
  symmetric g := 𝔡.symmetric (relabelAut hA g)
  constant := by
    obtain ⟨U, h1, h2, h3⟩ := 𝔡.constant
    exact ⟨U, h1, (Z_relabel hP).subset.trans h2, h3⟩
  effective v hv := by
    let q := Submodule.quotEquivOfEq (imDbar (𝔡.j v) α.Z) (imDbar (𝔡.j v) (α.relabel P).Z)
      (congrArg (imDbar (𝔡.j v)) (Z_relabel hP).symm)
    exact q.bijective.comp (𝔡.effective v hv)

/-- **Gluing data of the surface with other labels.** -/
def GluingData.relabel (G : GluingData α) : GluingData (α.relabel P) where
  𝔡 := G.𝔡.relabel hA hP
  𝒟 := G.𝒟
  mapsDisks g := G.mapsDisks (relabelAut hA g)
  off_marks := G.off_marks.mono_right hP.subset
  agrees := G.agrees

end Relabel

/-- **A local family with other labels.** -/
def LocalFamily.relabel {α : MarkedSurface L} {P : L' → Set α.X.S} (F : LocalFamily α) (hA : (α.relabel P).Aut ≤ α.Aut)
    (hP : (α.relabel P).marks = α.marks) : LocalFamily (α.relabel P) where
  toGluingData := F.toGluingData.relabel hA hP
  O := F.O
  isOpen_O := F.isOpen_O
  zero_mem := F.zero_mem
  subset := F.subset
  invariant g := F.invariant (relabelAut hA g)

/-! ## 2. Compositions with families of isomorphisms -/

section Comp

variable {κ : GluingProfile} {α β : MarkedSurface L}

/-- **The inverses of a germ of isomorphisms are core-continuous.** -/
theorem IsTransition.coreContinuousAt_inv {F : LocalFamily α} {F' : LocalFamily β} {μ : F.O → F'.O}
    {f : ∀ o, F.𝒟.Glued (F.c κ o) → F'.𝒟.Glued (F'.c κ (μ o))} {o₀ : F.O} (h : IsTransition κ F F' μ f o₀)
    {g : ∀ o, F'.𝒟.Glued (F'.c κ (μ o)) → F.𝒟.Glued (F.c κ o)} (hg : ∀ᶠ o in 𝓝 o₀, ∀ ζ, g o (f o ζ) = ζ) :
    CoreContinuousAt F'.𝒟 F.𝒟 (fun o => F'.c κ (μ o)) (F.c κ) g o₀ := by
  obtain ⟨φ, hφ⟩ := h.iso
  obtain ⟨m, hm, he⟩ := h.smooth
  have hc : SmoothPar (Subtype.val : F.O → F.Param) (fun o => F'.c κ (μ o)) o₀ := by
    obtain ⟨C, hC, hCe⟩ := F'.smoothPar κ (μ o₀)
    refine ⟨C ∘ m, ContDiffAt.comp _ (by rw [← he.self_of_nhds]; exact hC) hm, ?_⟩
    filter_upwards [h.continuousAt.eventually hCe, he] with o a1 a2
    rw [a1, a2]; rfl
  have : CompleteSpace F.Param := FiniteDimensional.complete ℝ F.Param
  refine (h.coreSmooth.inv continuousAt_subtype_val (F.continuous_c κ).continuousAt hc φ.φ (fun ζ => (hφ ζ).symm)
    (fun p hp hn => ?_) hg).coreContinuousAt continuousAt_subtype_val
  have h4 : F.𝒟.proj (F.c κ o₀) p ∈ nodalPts (F.surf κ o₀).X :=
    (mem_nodalPts_glueC (F.agreesOn o₀)).2 ⟨⟨p, hn⟩, (nodal_mem_dom_iff ⟨p, hn⟩).1 hp, rfl⟩
  have h5 := (nodalMap φ.1 ⟨_, h4⟩).2
  obtain ⟨y, h0, hy⟩ := (mem_nodalPts_glueC (F'.agreesOn (μ o₀))).1 h5
  exact ⟨y.1, (nodal_mem_dom_iff y).2 h0, y.2, hy.trans (hφ _)⟩

/-- The inverses of a family of isomorphisms map nodal points to nodal points. -/
lemma IsTransition.isNode_inv {F : LocalFamily α} {F' : LocalFamily β} {μ : F.O → F'.O}
    {f : ∀ o, F.𝒟.Glued (F.c κ o) → F'.𝒟.Glued (F'.c κ (μ o))} {o₀ : F.O} (h : IsTransition κ F F' μ f o₀)
    {g : ∀ o, F'.𝒟.Glued (F'.c κ (μ o)) → F.𝒟.Glued (F.c κ o)} (hg : ∀ ζ, g o₀ (f o₀ ζ) = ζ)
    {ζ : F'.𝒟.Glued (F'.c κ (μ o₀))} (hζ : IsNode F'.𝒟 (F'.c κ (μ o₀)) ζ) : IsNode F.𝒟 (F.c κ o₀) (g o₀ ζ) := by
  obtain ⟨φ, hφ⟩ := h.iso
  have h4 : ζ ∈ nodalPts (F'.surf κ (μ o₀)).X := (mem_nodalPts_glueC (F'.agreesOn (μ o₀))).2 hζ
  have h5 := (nodalMap φ.symm.1 ⟨_, h4⟩).2
  have h6 : g o₀ ζ = φ.symm.φ ζ := by
    have h7 : f o₀ (φ.symm.φ ζ) = ζ := (hφ _).symm.trans (φ.apply_symm_apply ζ)
    exact (congrArg (g o₀) h7.symm).trans (hg _)
  rw [h6]
  exact (mem_nodalPts_glueC (F.agreesOn o₀)).1 h5

variable {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {T : Type*} [TopologicalSpace T] {c : T → PlumbingPar X}
  {F' : LocalFamily α} {μ : T → F'.O} {E : ∀ t, F'.𝒟.Glued (F'.c κ (μ t)) → 𝒟.Glued (c t)} {t₀ : T}

/-- The families of inclusions composed with families of isomorphisms of the stable surfaces. -/
theorem StabContinuousAt.comp_right (h : StabContinuousAt 𝒟 c F' μ E t₀) {β : MarkedSurface L'} {F'' : LocalFamily β} {ν : T → F''.O}
    {B : ∀ t, F''.𝒟.Glued (F''.c κ (ν t)) → F'.𝒟.Glued (F'.c κ (μ t))}
    (hB : CoreContinuousAt F''.𝒟 F'.𝒟 (fun t => F''.c κ (ν t)) (fun t => F'.c κ (μ t)) B t₀) :
    StabContinuousAt 𝒟 c F'' ν (fun t ζ => E t (B t ζ)) t₀ := by
  intro q hq hqn hn
  obtain ⟨b, b1, b2, b3⟩ := hB q hq hqn
  obtain ⟨e, e1, e2, e3⟩ := h _ b3.self_of_nhds.1 b2 (by rw [b3.self_of_nhds.2]; exact hn)
  have h1 : ContinuousAt (fun z : T × β.X.S => (z.1, b z)) (t₀, q) := continuousAt_fst.prodMk b1
  refine ⟨fun z => e (z.1, b z), ContinuousAt.comp (g := e) e1 h1, e2, ?_⟩
  filter_upwards [b3, h1.eventually e3] with z a1 a2
  exact ⟨a2.1, a2.2.trans (congrArg (E z.1) a1.2)⟩

/-- The families of inclusions composed with families of isomorphisms of the surfaces. -/
theorem StabContinuousAt.comp_left (h : StabContinuousAt 𝒟 c F' μ E t₀) {m' : ℕ} {X' : NodalSurface m'}
    {𝒟' : SmallDiskStructure X'} {c' : T → PlumbingPar X'} {A : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)}
    (hA : CoreContinuousAt 𝒟 𝒟' c c' A t₀) (hn : ∀ ζ, IsNode 𝒟 (c t₀) ζ → IsNode 𝒟' (c' t₀) (A t₀ ζ)) :
    StabContinuousAt 𝒟' c' F' μ (fun t ζ => A t (E t ζ)) t₀ := by
  intro q hq hqn hq'
  obtain ⟨e, e1, e2, e3⟩ := h q hq hqn fun h' => hq' (hn _ h')
  obtain ⟨b, b1, b2, b3⟩ := hA _ e3.self_of_nhds.1 e2
  have h1 : ContinuousAt (fun z : T × α.X.S => (z.1, e z)) (t₀, q) := continuousAt_fst.prodMk e1
  refine ⟨fun z => b (z.1, e z), ContinuousAt.comp (g := b) b1 h1, b2, ?_⟩
  filter_upwards [e3, h1.eventually b3] with z a1 a2
  exact ⟨a2.1, a2.2.trans (congrArg (A z.1) a1.2)⟩

/-- Reparametrization of a family of inclusions. -/
theorem StabContinuousAt.pullback {T' : Type*} [TopologicalSpace T'] {lam : T' → T} {t₀ : T'}
    (h : StabContinuousAt 𝒟 c F' μ E (lam t₀)) (hl : ContinuousAt lam t₀) :
    StabContinuousAt 𝒟 (fun t => c (lam t)) F' (fun t => μ (lam t)) (fun t => E (lam t)) t₀ := by
  intro q hq hqn hn
  obtain ⟨e, h1, h2, h3⟩ := h q hq hqn hn
  have h4 : ContinuousAt (fun z : T' × α.X.S => (lam z.1, z.2)) (t₀, q) :=
    (hl.comp (f := Prod.fst) (x := (t₀, q)) continuousAt_fst).prodMk continuousAt_snd
  exact ⟨fun z => e (lam z.1, z.2), ContinuousAt.comp (g := e) h1 h4, h2, h4.eventually h3⟩

end Comp

/-! ## 3. Stabilizations and labels -/

section Stab

/-- **Contractions do not depend on the labels**, if the points without a new label have no old label. -/
theorem IsContraction.relabel {α β : MarkedSurface L} {C : Set α.X.S} {E : β.X.S → α.X.S} (h : IsContraction α β C E)
    (hα : α.marks.Finite) (ι : L' → L) :
    IsContraction (α.relabel fun l => α.P (ι l)) (β.relabel fun l => β.P (ι l)) C E where
  comp := h.comp
  unstable := h.unstable.anti (iUnion_subset fun l => subset_iUnion α.P (ι l)) hα
  smooth := h.smooth
  injective := h.injective
  range_eq := h.range_eq
  holo := h.holo
  nodes := h.nodes
  marks l := h.marks (ι l)

/-- **Stabilizations do not depend on the labels.** -/
theorem MarkedSurface.StabilizesTo.relabel {α γ : MarkedSurface L} {E : γ.X.S → α.X.S} (h : StabilizesTo α γ E)
    (hα : α.marks.Finite) (ι : L' → L) :
    StabilizesTo (α.relabel fun l => α.P (ι l)) (γ.relabel fun l => γ.P (ι l)) E := by
  induction h with
  | @iso α γ g => exact .iso (α := α.relabel fun l => α.P (ι l)) (γ := γ.relabel fun l => γ.P (ι l)) ⟨g.1, fun l => g.2 (ι l)⟩
  | @step α β γ C E₁ E₂ h _ ih =>
    exact .step (α := α.relabel fun l => α.P (ι l)) (β := β.relabel fun l => β.P (ι l))
      (γ := γ.relabel fun l => γ.P (ι l)) (h.relabel hα ι) (ih (h.finite_marks hα))

/-- The same surface with the same marked points. -/
theorem MarkedSurface.StabilizesTo.congr_marks {X : NodalSurface 0} {Q Q' : L → Set X.S} {γ : MarkedSurface L} {E : γ.X.S → X.S}
    (h : StabilizesTo ⟨X, Q⟩ γ E) (hQ : ∀ l, Q l = Q' l) : StabilizesTo ⟨X, Q'⟩ γ E := by
  obtain rfl : Q = Q' := funext hQ
  exact h

end Stab

/-! ## 4. The stabilization in families -/

variable (L) in
/-- **Stabilization in families** (Lemma 2.17, Proposition 2.18), for the logarithmic gluing profile: if the marked points
with labels in `S`, one for each label, are forgotten in the surfaces of a universal family, and `2g + m ≥ 3` for the
number `m` of the other marked points, then the stabilizations are near the centre the members of a universal family, with
smooth parameters. -/
def StabilizationInFamilies : Prop :=
  ∀ (α : MarkedSurface L) (S : Set L), α.Admissible → α.IsStable → (∀ l ∈ S, ∃ x, α.P l = {x}) →
    3 ≤ 2 * α.X.arithGenus + (α.eraseSet S).marks.ncard →
    ∀ F : LocalFamily α, IsUniversalFamily .logarithmic F → ∃ (γ : MarkedSurface L) (F' : LocalFamily γ),
      IsUniversalFamily .logarithmic F' ∧ HasStabilizationGerm .logarithmic F F' S

section Chart

variable {m : ℕ} {α : MarkedSurface L} (G : GluingData α) (P : Fin m → α.X.S)

/-- The surface with the ordered marked points `P_1, …, P_m`. -/
def orderedCentre : MarkedSurface (Fin m) := α.relabel fun i => {P i}

/-- The surfaces `(S_a, j(a, v), M_a, D_a)` with the ordered marked points `M = (P_1, …, P_m)`. -/
def orderedSurf (κ : GluingProfile) (o : G.family.O) : MarkedSurface (Fin m) :=
  (orderedCentre P).glue G.𝒟 (G.family.c κ o) (G.𝔡.j o.1.2) (G.family.agreesOn o)

/-- **A chart for the stabilization**: a universal family `F'` of surfaces with `m` ordered marked points, and, for the
parameters `o = (a, v)` of the gluing data near `0`, a smooth map `μ` and maps `E_o : γ_{μ(o)} → S_a` such that `γ_{μ(o)}` is
the stabilization of the surface with the parameter `o` and the ordered marked points. -/
structure StabilizationChart where
  γ : MarkedSurface (Fin m)
  F' : LocalFamily γ
  universal : IsUniversalFamily .logarithmic F'
  μ : G.family.O → F'.O
  E : ∀ o, F'.𝒟.Glued (F'.c .logarithmic (μ o)) → G.𝒟.Glued (G.family.c .logarithmic o)
  smooth : ∀ᶠ o in 𝓝 (0 : G.family.O), ContinuousAt μ o ∧
    ∃ f : G.Param → F'.Param, ContDiffAt ℝ ∞ f o.1 ∧ ∀ᶠ o' in 𝓝 o, (μ o').1 = f o'.1
  stab : ∀ᶠ o in 𝓝 (0 : G.family.O), StabilizesTo (orderedSurf G P .logarithmic o) (F'.surf .logarithmic (μ o)) (E o)
  cont : ∀ᶠ o in 𝓝 (0 : G.family.O), StabContinuousAt G.𝒟 (G.family.c .logarithmic) F' μ E o

variable {G P}

private lemma marks_sum {α : MarkedSurface L} (A : Set α.X.S) (P : Fin m → α.X.S) :
    (α.relabel (Sum.elim (fun i => {P i}) fun z : A => {z.1})).marks = range P ∪ A := by
  refine subset_antisymm (iUnion_subset ?_) ?_
  · rintro (i | z)
    · exact singleton_subset_iff.2 (Or.inl ⟨i, rfl⟩)
    · exact singleton_subset_iff.2 (Or.inr z.2)
  · rintro x (⟨i, rfl⟩ | h)
    · exact mem_iUnion.2 ⟨Sum.inl i, mem_singleton (P i)⟩
    · exact mem_iUnion.2 ⟨Sum.inr ⟨x, h⟩, mem_singleton x⟩

private lemma aut_le_of_labels {α : MarkedSurface L} {A : Set α.X.S} (P : Fin m → α.X.S)
    (hα : ∀ g : α.X.Iso α.X, g ∈ α.Aut ↔ g.φ '' α.marks = α.marks) (hm : range P ∪ A = α.marks) :
    (α.relabel (Sum.elim (fun i => {P i}) fun z : A => {z.1})).Aut ≤ α.Aut := fun g hg => by
  have e : (α.relabel (Sum.elim (fun i => {P i}) fun z : A => {z.1})).marks = α.marks := (marks_sum A P).trans hm
  refine (hα g).2 ?_
  have := (autIso (⟨g, hg⟩ : (α.relabel (Sum.elim (fun i => {P i}) fun z : A => {z.1})).Aut)).image_marks
  rw [e] at this
  exact this

/-- **Existence of the charts.**  The marked points of the gluing data, all with the same label, are `M ∪ Σ`, where
`M = (P_1, …, P_m)` is ordered; and `2g + m ≥ 3`. -/
theorem exists_stabilizationChart (hα : α.Admissible) (hst : α.IsStable) {A : Set α.X.S} (hP : Injective P)
    (hPA : Disjoint (range P) A) (hm : range P ∪ A = α.marks)
    (hAut : ∀ g : α.X.Iso α.X, g ∈ α.Aut ↔ g.φ '' α.marks = α.marks)
    (h3 : 3 ≤ 2 * α.X.arithGenus + m)
    (hU : ∀ L : Type, HasUniversalFamilies L .logarithmic)
    (hC : ∀ L : Type, StabilizationInFamilies L) : Nonempty (StabilizationChart G P) := by
  let P₁ : Fin m ⊕ A → Set α.X.S := Sum.elim (fun i => {P i}) fun z => {z.1}
  let α₁ : MarkedSurface (Fin m ⊕ A) := α.relabel P₁
  have e₁ : α₁.marks = α.marks := (marks_sum A P).trans hm
  have hA₁ : α₁.Aut ≤ α.Aut := aut_le_of_labels P hAut hm
  have hα₁ : α₁.Admissible := by
    refine ⟨e₁ ▸ hα.finite, ?_, e₁ ▸ hα.off_nodes⟩
    rintro (i | z) (i' | z') h
    · exact disjoint_singleton.2 fun h' => h (congrArg _ (hP h'))
    · exact disjoint_singleton.2 fun h' => disjoint_left.1 hPA ⟨i, rfl⟩ (h' ▸ z'.2)
    · exact disjoint_singleton.2 fun h' => disjoint_left.1 hPA ⟨i', rfl⟩ (h' ▸ z.2)
    · exact disjoint_singleton.2 fun h' => h (congrArg _ (Subtype.ext h'))
  have hst₁ : α₁.IsStable := by
    have : Finite α.Aut := hst
    exact (Finite.of_injective (relabelAut hA₁) (Subgroup.inclusion_injective hA₁) : Finite α₁.Aut)
  -- the family with ordered marked points
  let F₀ : LocalFamily α₁ := G.family.relabel hA₁ e₁
  obtain ⟨F, hF⟩ := hU _ α₁ hα₁ hst₁
  have hsh : ∀ {L : Type} {β : MarkedSurface L} (F : LocalFamily β), IsShort twoScale (F.c .logarithmic 0) := fun F x => by
    have h1 : F.c .logarithmic 0 = 0 := GluingProfile.par_zero _
    rw [h1]
    change _ * ‖(0 : ℂ)‖ < 1
    simp
  obtain ⟨μ₀, f₀, r1, -, r2⟩ := exists_familyTransition (F := F₀) hα₁ hF.universal (hsh F₀)
    ((F₀.isoZero .logarithmic).symm.trans (F.isoZero .logarithmic))
  have he : ∀ i : Fin m, (Sum.inl i : Fin m ⊕ A) ∉ range (Sum.inr : A → Fin m ⊕ A) := by simp
  have hcard : (α₁.eraseSet (range Sum.inr)).marks.ncard = m := by
    have : (α₁.eraseSet (range Sum.inr)).marks = range P := by
      ext x
      constructor
      · intro hx
        obtain ⟨l, hl⟩ := mem_iUnion.1 hx
        obtain ⟨h1, h2⟩ := mem_eraseSet.1 hl
        obtain i | z := l
        · exact ⟨i, (mem_singleton_iff.1 h2).symm⟩
        · exact absurd ⟨z, rfl⟩ h1
      · rintro ⟨i, rfl⟩
        exact mem_iUnion.2 ⟨Sum.inl i, mem_eraseSet.2 ⟨he i, mem_singleton _⟩⟩
    have h1 : (range P).ncard = m := by
      rw [← image_univ, ncard_image_of_injective _ hP, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact (congrArg Set.ncard this).trans h1
  obtain ⟨γ₁, F₁, hF₁, μ, E, hμ0, hμ⟩ := hC _ α₁ (range Sum.inr) hα₁ hst₁
    (by rintro _ ⟨z, rfl⟩; exact ⟨z.1, rfl⟩) (by rw [hcard]; exact h3) F hF
  -- the points of `Σ` are forgotten
  have hγe : ∀ z : A, γ₁.P (Sum.inr z) = ∅ := by
    intro z
    obtain ⟨-, -, h1, -⟩ := hμ.self_of_nhds
    have h2 := h1.ncard_eq ((F.admissible hα₁ _ 0).eraseSet _) (Sum.inr z)
    rw [eraseSet_P_of_mem (mem_range_self z), ncard_empty] at h2
    have h3 : ((F₁.surf .logarithmic (μ 0)).P (Sum.inr z)).Finite :=
      (F₁.admissible hF₁.adm _ _).finite.subset (subset_iUnion _ _)
    exact image_eq_empty.1 ((ncard_eq_zero h3).1 h2)
  let γ : MarkedSurface (Fin m) := γ₁.relabel fun i => γ₁.P (Sum.inl i)
  have e₂ : γ.marks = γ₁.marks := by
    refine subset_antisymm (iUnion_subset fun i => subset_iUnion γ₁.P (Sum.inl i)) (iUnion_subset ?_)
    rintro (i | z)
    · exact subset_iUnion γ.P i
    · rw [hγe]; exact empty_subset _
  have hA₂ : γ.Aut ≤ γ₁.Aut := by
    rintro g hg (i | z)
    · exact hg i
    · rw [hγe]; exact image_empty _
  have hγ : γ.Admissible := ⟨e₂ ▸ hF₁.adm.finite, fun l l' h => hF₁.adm.disjoint _ _ (fun h' => h (Sum.inl.inj h')),
    e₂ ▸ hF₁.adm.off_nodes⟩
  have hγs : γ.IsStable := by
    have : Finite γ₁.Aut := hF₁.toIsUniformizing.stable_center
    exact (Finite.of_injective (relabelAut hA₂) (Subgroup.inclusion_injective hA₂) : Finite γ.Aut)
  let F₂ : LocalFamily γ := F₁.relabel hA₂ e₂
  obtain ⟨F', hF'⟩ := hU _ γ hγ hγs
  obtain ⟨μ₂, f₂, -, s2⟩ : ∃ (μ₂ : F₂.O → F'.O) (f₂ : ∀ o, F₂.𝒟.Glued (F₂.c .logarithmic o) → F'.𝒟.Glued (F'.c .logarithmic (μ₂ o))),
      True ∧ ∀ᶠ o in 𝓝 0, IsTransition .logarithmic F₂ F' μ₂ f₂ o := by
    obtain ⟨μ₂, f₂, -, -, s2⟩ := exists_familyTransition (F := F₂) hγ hF'.universal (hsh F₂)
      ((F₂.isoZero .logarithmic).symm.trans (F'.isoZero .logarithmic))
    exact ⟨μ₂, f₂, trivial, s2⟩
  -- the inverse isomorphisms
  have hne₀ : ∀ o, Nonempty (F₀.𝒟.Glued (F₀.c .logarithmic o)) := fun o =>
    ⟨F₀.𝒟.proj _ (F₀.𝒟.plumb (F₀.c .logarithmic o)).nonempty_dom.some⟩
  have hne₂ : ∀ o, Nonempty (F₂.𝒟.Glued (F₂.c .logarithmic o)) := fun o =>
    ⟨F₂.𝒟.proj _ (F₂.𝒟.plumb (F₂.c .logarithmic o)).nonempty_dom.some⟩
  let g₀ : ∀ o, F.𝒟.Glued (F.c .logarithmic (μ₀ o)) → F₀.𝒟.Glued (F₀.c .logarithmic o) := fun o => invFun (f₀ o)
  let g₂ : ∀ o, F'.𝒟.Glued (F'.c .logarithmic (μ₂ o)) → F₂.𝒟.Glued (F₂.c .logarithmic o) := fun o => invFun (f₂ o)
  have hg₀ : ∀ o, IsTransition .logarithmic F₀ F μ₀ f₀ o → ∀ ζ, g₀ o (f₀ o ζ) = ζ := fun o h => by
    obtain ⟨φ, hφ⟩ := h.iso
    exact leftInverse_invFun fun ζ ζ' e => φ.φ.injective ((hφ ζ).trans (e.trans (hφ ζ').symm))
  have hg₂ : ∀ o, IsTransition .logarithmic F₂ F' μ₂ f₂ o → ∀ ζ, g₂ o (f₂ o ζ) = ζ := fun o h => by
    obtain ⟨φ, hφ⟩ := h.iso
    exact leftInverse_invFun fun ζ ζ' e => φ.φ.injective ((hφ ζ).trans (e.trans (hφ ζ').symm))
  have c0 : ContinuousAt μ₀ 0 := r2.self_of_nhds.continuousAt
  have c1 : ContinuousAt μ (μ₀ 0) := by rw [r1]; exact hμ.self_of_nhds.1
  have c01 : Tendsto (fun o => μ (μ₀ o)) (𝓝 0) (𝓝 0) := by
    have h1 := (c1.tendsto.comp c0.tendsto)
    have h2 : μ (μ₀ 0) = 0 := by rw [r1, hμ0]
    rwa [h2] at h1
  have c0' : Tendsto μ₀ (𝓝 0) (𝓝 0) := by rw [ContinuousAt, r1] at c0; exact c0
  have key : ∀ᶠ o in 𝓝 (0 : G.family.O), IsTransition .logarithmic F₀ F μ₀ f₀ o ∧
      (ContinuousAt μ (μ₀ o) ∧ (∃ m : F.Param → F₁.Param, ContDiffAt ℝ ∞ m (μ₀ o).1 ∧ ∀ᶠ o' in 𝓝 (μ₀ o), (μ o').1 = m o'.1) ∧
        StabilizesTo ((F.surf .logarithmic (μ₀ o)).eraseSet (range Sum.inr)) (F₁.surf .logarithmic (μ (μ₀ o))) (E (μ₀ o)) ∧
          StabContinuousAt F.𝒟 (F.c .logarithmic) F₁ μ E (μ₀ o)) ∧
      IsTransition .logarithmic F₂ F' μ₂ f₂ (μ (μ₀ o)) ∧ (∀ᶠ o' in 𝓝 o, IsTransition .logarithmic F₀ F μ₀ f₀ o') ∧
      ∀ᶠ o' in 𝓝 (μ (μ₀ o)), IsTransition .logarithmic F₂ F' μ₂ f₂ o' :=
    Eventually.and (f := 𝓝 (0 : G.family.O)) r2 ((c0'.eventually hμ).and ((c01.eventually s2).and
      ((_root_.eventually_eventually_nhds.2 r2).and (c01.eventually (_root_.eventually_eventually_nhds.2 s2)))))
  refine ⟨⟨γ, F', hF', fun o => μ₂ (μ (μ₀ o)), fun o ζ => g₀ o (E (μ₀ o) (g₂ (μ (μ₀ o)) ζ)), ?_, ?_, ?_⟩⟩
  · filter_upwards [key] with o ho
    obtain ⟨a0, a1, a2, _, _⟩ := ho
    have h1 : ContinuousAt (fun o => μ (μ₀ o)) o := ContinuousAt.comp (g := μ) a1.1 a0.continuousAt
    refine ⟨ContinuousAt.comp (g := μ₂) (f := fun o => μ (μ₀ o)) a2.continuousAt h1, ?_⟩
    obtain ⟨m₀, x0, y0⟩ := a0.smooth
    obtain ⟨m₁, x1, y1⟩ := a1.2.1
    obtain ⟨m₂, x2, y2⟩ := a2.smooth
    have z0 : (μ₀ o).1 = m₀ o.1 := y0.self_of_nhds
    have z1 : (μ (μ₀ o)).1 = m₁ (m₀ o.1) := y1.self_of_nhds.trans (congrArg m₁ z0)
    refine ⟨fun x => m₂ (m₁ (m₀ x)), ?_, ?_⟩
    · have w1 : ContDiffAt ℝ ∞ (fun x => m₁ (m₀ x)) o.1 := ContDiffAt.comp o.1 (g := m₁) (by rw [← z0]; exact x1) x0
      exact ContDiffAt.comp o.1 (g := m₂) (f := fun x => m₁ (m₀ x)) (by rw [← z1]; exact x2) w1
    · filter_upwards [y0, a0.continuousAt.eventually y1, h1.eventually y2] with o' u0 u1 u2
      exact u2.trans (congrArg m₂ (u1.trans (congrArg m₁ u0)))
  · filter_upwards [key] with o ho
    obtain ⟨a0, a1, a2, _, _⟩ := ho
    obtain ⟨φ, hφ⟩ := a0.iso
    obtain ⟨χ, hχ⟩ := a2.iso
    have h1 := a1.2.2.1.relabel ((F.admissible hα₁ _ _).eraseSet _).finite (Sum.inl : Fin m → Fin m ⊕ A)
    have h2 : StabilizesTo (⟨(F.surf .logarithmic (μ₀ o)).X, fun i => (F.surf .logarithmic (μ₀ o)).P (Sum.inl i)⟩ : MarkedSurface (Fin m))
        (F₂.surf .logarithmic (μ (μ₀ o))) (E (μ₀ o)) := h1.congr_marks fun l => eraseSet_P_of_notMem (he l)
    let ψ : MarkedSurface.Iso (⟨(F.surf .logarithmic (μ₀ o)).X, fun i => (F.surf .logarithmic (μ₀ o)).P (Sum.inl i)⟩ :
        MarkedSurface (Fin m)) (orderedSurf G P .logarithmic o) := ⟨φ.symm.1, fun i => φ.symm.2 (Sum.inl i)⟩
    have h3 := (h2.iso_left ψ).iso_right χ.symm
    have e1 : (ψ.φ ∘ E (μ₀ o)) ∘ χ.symm.φ = fun ζ => g₀ o (E (μ₀ o) (g₂ (μ (μ₀ o)) ζ)) := by
      funext ζ
      have b2 : g₂ (μ (μ₀ o)) ζ = χ.symm.φ ζ := by
        have h7 : f₂ (μ (μ₀ o)) (χ.symm.φ ζ) = ζ := (hχ _).symm.trans (χ.apply_symm_apply ζ)
        exact (congrArg (g₂ _) h7.symm).trans (hg₂ _ a2 _)
      have b0 : ∀ ξ, g₀ o ξ = φ.symm.φ ξ := fun ξ => by
        have h7 : f₀ o (φ.symm.φ ξ) = ξ := (hφ _).symm.trans (φ.apply_symm_apply ξ)
        exact (congrArg (g₀ _) h7.symm).trans (hg₀ _ a0 _)
      rw [b2, b0]; rfl
    exact e1 ▸ h3
  · filter_upwards [key] with o ho
    obtain ⟨a0, a1, a2, a3, a4⟩ := ho
    have h1 : ContinuousAt (fun o => μ (μ₀ o)) o := ContinuousAt.comp (g := μ) a1.1 a0.continuousAt
    have b1 := a1.2.2.2.pullback (lam := μ₀) a0.continuousAt
    have b2 : CoreContinuousAt F'.𝒟 F₁.𝒟 (fun o => F'.c .logarithmic (μ₂ (μ (μ₀ o)))) (fun o => F₁.c .logarithmic (μ (μ₀ o)))
        (fun o : F₀.O => g₂ (μ (μ₀ o))) o :=
      (a2.coreContinuousAt_inv (g := g₂) (a4.mono hg₂)).pullback (s := fun o => μ (μ₀ o)) h1
    have b3 : StabContinuousAt F.𝒟 (fun o : F₀.O => F.c .logarithmic (μ₀ o)) F' (fun o => μ₂ (μ (μ₀ o)))
        (fun o ζ => E (μ₀ o) (g₂ (μ (μ₀ o)) ζ)) o := StabContinuousAt.comp_right b1 b2
    exact b3.comp_left (a0.coreContinuousAt_inv (g := g₀) (a3.mono hg₀)) fun ζ hζ => a0.isNode_inv (hg₀ _ a0) hζ

end Chart

end GWMemoir.General
