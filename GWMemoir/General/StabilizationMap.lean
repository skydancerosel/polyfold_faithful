import GWMemoir.General.StabilizationSphere
import GWMemoir.General.StabilizationMapStates
import GWMemoir.General.ForgetfulMap

/-!
# Stabilization: uniqueness and functoriality

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, the discussion of the map
`forget` before Lemma 2.17.  If marked points are forgotten, a noded Riemann surface may become unstable, and the
unstable components are removed one after the other.  The result is unique: an isomorphism of the surfaces
one starts with induces one, and only one, isomorphism of the stable surfaces which is compatible with the
inclusions of the remaining components.

## Main definitions

* `MarkedSurface.eraseSet α S`: the marked points with labels in `S` are forgotten.
* **`MarkedSurface.StabilizesTo α γ E`**: `γ` arises from `α` by finitely many contractions, and `E` is the
  inclusion of the surface of `γ` in the surface of `α`.

## Main results

* `StabilizesTo.eraseSet`: compatibility with forgetting marked points.
* `not_isStable_of_sphere`: a spherical component with at most two special points has infinitely many
  automorphisms.
* **`StabilizesTo.existsUnique_iso`**: an isomorphism `α ≅ α'` induces exactly one isomorphism `γ ≅ γ'` of
  the stable surfaces; in particular the result does not depend on the order of the contractions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir.General

variable {L : Type}

/-! ## 1. Definitions -/

open Classical in
/-- The surface without the marked points whose labels lie in `S`. -/
def MarkedSurface.eraseSet (α : MarkedSurface L) (S : Set L) : MarkedSurface L :=
  ⟨α.X, fun l => if l ∈ S then ∅ else α.P l⟩

/-- **Stabilization**: `γ` arises from `α` by finitely many contractions of unstable components, and `E` is
the inclusion of the remaining components. -/
inductive MarkedSurface.StabilizesTo : (α γ : MarkedSurface L) → (γ.X.S → α.X.S) → Prop
  | iso {α γ : MarkedSurface L} (g : MarkedSurface.Iso γ α) : MarkedSurface.StabilizesTo α γ g.φ
  | step {α β γ : MarkedSurface L} {C : Set α.X.S} {E₁ : β.X.S → α.X.S} {E₂ : γ.X.S → β.X.S}
      (h : IsContraction α β C E₁) (h' : MarkedSurface.StabilizesTo β γ E₂) :
      MarkedSurface.StabilizesTo α γ (E₁ ∘ E₂)

namespace MarkedSurface

variable {α β γ α' γ' : MarkedSurface L} {S : Set L}

lemma eraseSet_P_of_mem {l : L} (h : l ∈ S) : (α.eraseSet S).P l = ∅ := if_pos h

lemma eraseSet_P_of_notMem {l : L} (h : l ∉ S) : (α.eraseSet S).P l = α.P l := if_neg h

lemma mem_eraseSet {l : L} {x : α.X.S} : x ∈ (α.eraseSet S).P l ↔ l ∉ S ∧ x ∈ α.P l := by
  by_cases h : l ∈ S
  · have : x ∈ (α.eraseSet S).P l ↔ x ∈ (∅ : Set α.X.S) := by rw [eraseSet_P_of_mem h]; rfl
    rw [this]; simp [h]
  · have : x ∈ (α.eraseSet S).P l ↔ x ∈ α.P l := by rw [eraseSet_P_of_notMem h]; rfl
    rw [this]; simp [h]

lemma marks_eraseSet_subset : (α.eraseSet S).marks ⊆ α.marks := fun x hx => by
  obtain ⟨l, hl⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨l, (mem_eraseSet.1 hl).2⟩

lemma Admissible.eraseSet (h : α.Admissible) (S : Set L) : (α.eraseSet S).Admissible where
  finite := h.finite.subset marks_eraseSet_subset
  disjoint l l' hl := (h.disjoint l l' hl).mono (fun _ hx => (mem_eraseSet.1 hx).2) fun _ hx => (mem_eraseSet.1 hx).2
  off_nodes := h.off_nodes.mono_left marks_eraseSet_subset

/-- An isomorphism preserves the marked points which are left. -/
def Iso.eraseSet (g : Iso α β) (S : Set L) : Iso (α.eraseSet S) (β.eraseSet S) :=
  ⟨g.1, fun l => by
    by_cases h : l ∈ S
    · rw [eraseSet_P_of_mem h, eraseSet_P_of_mem h]; exact image_empty _
    · rw [eraseSet_P_of_notMem h, eraseSet_P_of_notMem h]; exact g.2 l⟩

lemma erase_eq_eraseSet (α : MarkedSurface L) (ℓ : L) : α.erase ℓ = α.eraseSet {ℓ} := by
  have : ∀ l, (α.erase ℓ).P l = (α.eraseSet {ℓ}).P l := fun l => by
    by_cases h : l = ℓ
    · exact (if_pos h).trans (eraseSet_P_of_mem (α := α) (S := {ℓ}) h).symm
    · exact (if_neg h).trans (eraseSet_P_of_notMem (α := α) (S := {ℓ}) h).symm
  exact congrArg (fun P => (⟨α.X, P⟩ : MarkedSurface L)) (funext this)

lemma eraseSet_eraseSet (α : MarkedSurface L) (S T : Set L) :
    (α.eraseSet S).eraseSet T = α.eraseSet (S ∪ T) := by
  have : ∀ l, ((α.eraseSet S).eraseSet T).P l = (α.eraseSet (S ∪ T)).P l := fun l => by
    ext x
    refine (mem_eraseSet (α := α.eraseSet S)).trans ((and_congr_right fun _ => mem_eraseSet (α := α)).trans
      (Iff.trans ?_ (mem_eraseSet (α := α)).symm))
    rw [mem_union]; tauto
  exact congrArg (fun P => (⟨α.X, P⟩ : MarkedSurface L)) (funext this)

lemma eraseSet_empty (α : MarkedSurface L) : α.eraseSet ∅ = α := by
  have : ∀ l, (α.eraseSet ∅).P l = α.P l := fun l => eraseSet_P_of_notMem (notMem_empty l)
  exact congrArg (fun P => (⟨α.X, P⟩ : MarkedSurface L)) (funext this)

end MarkedSurface

open MarkedSurface

/-- A contraction remains one if marked points are forgotten. -/
theorem IsContraction.eraseSet {α β : MarkedSurface L} {C : Set α.X.S} {E : β.X.S → α.X.S}
    (h : IsContraction α β C E) (hα : α.marks.Finite) (S : Set L) :
    IsContraction (α.eraseSet S) (β.eraseSet S) C E where
  comp := h.comp
  unstable := h.unstable.anti marks_eraseSet_subset hα
  smooth := h.smooth
  injective := h.injective
  range_eq := h.range_eq
  holo := h.holo
  nodes := h.nodes
  marks l := by
    by_cases hl : l ∈ S
    · rw [eraseSet_P_of_mem hl, eraseSet_P_of_mem hl]
      refine (image_empty E).trans (Eq.symm ?_)
      refine (congrArg₂ (· ∪ ·) (empty_sdiff C) (eq_empty_of_forall_notMem ?_)).trans (union_empty _)
      rintro y ⟨-, -, z, hz, -⟩
      exact hz
    · rw [eraseSet_P_of_notMem hl, eraseSet_P_of_notMem hl]; exact h.marks l

lemma IsContraction.finite_marks {α β : MarkedSurface L} {C : Set α.X.S} {E : β.X.S → α.X.S}
    (h : IsContraction α β C E) (hα : α.marks.Finite) : β.marks.Finite := by
  have h1 : E '' β.marks ⊆ α.marks ∪ nodalPts α.X := by
    rw [MarkedSurface.marks, image_iUnion]
    refine iUnion_subset fun l => ?_
    rw [h.marks l]
    rintro y (hy | ⟨-, ⟨x, -, hx⟩, -⟩)
    · exact Or.inl (mem_iUnion.2 ⟨l, hy.1⟩)
    · exact Or.inr ⟨_, hx, Sym2.mem_mk_right _ _⟩
  exact ((hα.union (finite_nodalPts α.X)).subset h1).of_finite_image h.injective.injOn

/-- **Stabilizations and forgotten marked points.** -/
theorem MarkedSurface.StabilizesTo.eraseSet {α γ : MarkedSurface L} {E : γ.X.S → α.X.S} (h : StabilizesTo α γ E)
    (hα : α.marks.Finite) (S : Set L) : StabilizesTo (α.eraseSet S) (γ.eraseSet S) E := by
  induction h with
  | iso g => exact .iso (g.eraseSet S)
  | @step α β γ C E₁ E₂ h _ ih =>
    exact .step (α := α.eraseSet S) (β := β.eraseSet S) (γ := γ.eraseSet S) (h.eraseSet hα S) (ih (h.finite_marks hα))

/-! ## 2. Injective holomorphic maps onto open and closed parts -/

section Good

variable {X Y Z : NodalSurface 0}

/-- An injective holomorphic map with open image. -/
structure IsHolEmb (X Y : NodalSurface 0) (E : X.S → Y.S) : Prop where
  inj : Injective E
  hol : ∀ x, HolMapAt X Y E x
  open_range : IsOpen (range E)

namespace IsHolEmb

variable {E : X.S → Y.S} {E' : Y.S → Z.S}

lemma continuous (h : IsHolEmb X Y E) : Continuous E :=
  continuous_iff_continuousAt.2 fun x => (h.hol x).continuousAt

lemma closedEmbedding (h : IsHolEmb X Y E) : IsClosedEmbedding E := h.continuous.isClosedEmbedding h.inj

lemma openEmbedding (h : IsHolEmb X Y E) : IsOpenEmbedding E := ⟨h.closedEmbedding.isEmbedding, h.open_range⟩

lemma holInto (h : IsHolEmb X Y E) {f : ℂ → X.S} {z : ℂ} (hf : HolInto X f z) : HolInto Y (fun w => E (f w)) z := by
  obtain ⟨φ, hφ, hx, hh⟩ := h.hol (f z)
  refine (hh.comp_analytic (hf.read hφ hx)).congr ?_
  filter_upwards [hf.1.eventually (φ.open_source.mem_nhds hx)] with w hw
  rw [φ.left_inv hw]

lemma comp (h' : IsHolEmb Y Z E') (h : IsHolEmb X Y E) : IsHolEmb X Z (E' ∘ E) where
  inj := h'.inj.comp h.inj
  hol x := by
    obtain ⟨φ, hφ, hx, hh⟩ := h.hol x
    exact ⟨φ, hφ, hx, h'.holInto hh⟩
  open_range := (h'.openEmbedding.comp h.openEmbedding).isOpen_range

/-- The image of a component is a component. -/
lemma image_component (h : IsHolEmb X Y E) (x : X.S) : E '' connectedComponent x = connectedComponent (E x) := by
  refine Subset.antisymm (h.continuous.image_connectedComponent_subset x) fun y hy => ?_
  have h1 : connectedComponent (E x) ⊆ range E :=
    IsClopen.connectedComponent_subset ⟨h.closedEmbedding.isClosed_range, h.open_range⟩ ⟨x, rfl⟩
  have h2 : IsPreconnected (E ⁻¹' connectedComponent (E x)) :=
    isPreconnected_connectedComponent.preimage_of_isOpenMap h.inj h.openEmbedding.isOpenMap h1
  obtain ⟨x', rfl⟩ := h1 hy
  exact ⟨x', h2.subset_connectedComponent mem_connectedComponent hy, rfl⟩

lemma simplyConnected_iff (h : IsHolEmb X Y E) (x : X.S) :
    SimplyConnectedSpace (connectedComponent (E x)) ↔ SimplyConnectedSpace (connectedComponent x) := by
  rw [← h.image_component x]
  exact (h.openEmbedding.isEmbedding.homeomorphImage (connectedComponent x)).toHomotopyEquiv.simplyConnectedSpace_iff.symm

/-- **Two embeddings with the same image differ by a holomorphic diffeomorphism.** -/
theorem exists_homeo {X' : NodalSurface 0} {E₂ : X'.S → Y.S} (h : IsHolEmb X Y E) (h₂ : IsHolEmb X' Y E₂)
    (hr : range E = range E₂) : ∃ F : X.S ≃ₜ X'.S, (∀ x, E₂ (F x) = E x) ∧ ∀ x, HolMapAt X X' F x := by
  have h1 : ∀ x, ∃ x', E₂ x' = E x := fun x => by
    have : E x ∈ range E₂ := hr ▸ mem_range_self x
    exact this
  choose f hf using h1
  have hbij : Bijective f := by
    refine ⟨fun a b hab => h.inj (by rw [← hf a, hab, hf b]), fun x' => ?_⟩
    obtain ⟨x, hx⟩ : E₂ x' ∈ range E := hr ▸ mem_range_self x'
    exact ⟨x, h₂.inj ((hf x).trans hx)⟩
  have hc : Continuous f := by
    rw [h₂.openEmbedding.isEmbedding.continuous_iff]
    exact h.continuous.congr fun x => (hf x).symm
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hc, hf, fun x => ?_⟩
  change HolMapAt X X' f x
  obtain ⟨φ, hφ, hx, -⟩ := p1so_exists_holChart X x
  obtain ⟨κ, hκ, hs, -⟩ := p1so_exists_holChart X' (f x)
  obtain ⟨χ, hχ, c1, c2, c3, c4⟩ := exists_holChart_of_injOn (X := Y) (g := fun z => E₂ (κ.symm z)) κ.open_target
    (fun z hz => h₂.holInto (HolInto.of_chart hκ analyticAt_id hz))
    (fun z hz w hw hzw => κ.symm.injOn hz hw (h₂.inj hzw))
  have hκχ : ∀ q ∈ κ.source, χ (E₂ q) = κ q := fun q hq => by
    have := c4 (κ q) (κ.map_source hq)
    simpa only [κ.left_inv hq] using this
  have hcs : ContinuousAt φ.symm (φ x) := φ.continuousAt_symm (φ.map_source hx)
  have hfx : f (φ.symm (φ x)) = f x := by rw [φ.left_inv hx]
  have hcf : ContinuousAt (fun z => f (φ.symm z)) (φ x) := hc.continuousAt.comp hcs
  refine ⟨φ, hφ, hx, hcf, κ, hκ, by change f (φ.symm (φ x)) ∈ _; rwa [hfx], ?_⟩
  have h3 : HolInto Y (fun z => E (φ.symm z)) (φ x) :=
    h.holInto (HolInto.of_chart hφ analyticAt_id (φ.map_source hx))
  have h4 : E (φ.symm (φ x)) ∈ χ.source := by
    rw [φ.left_inv hx, c2, ← hf x]
    exact ⟨κ (f x), κ.map_source hs, congrArg E₂ (κ.left_inv hs)⟩
  refine (h3.read hχ h4).congr ?_
  have h5 : κ.source ∈ 𝓝 (f (φ.symm (φ x))) := by rw [hfx]; exact κ.open_source.mem_nhds hs
  filter_upwards [hcf.eventually h5] with z hz
  rw [← hf, hκχ _ hz]

end IsHolEmb

/-- The map of an isomorphism. -/
lemma isHolEmb_iso (g : X.Iso Y) : IsHolEmb X Y g.φ where
  inj := g.φ.injective
  hol x := holMapAt_of_hasMFDerivAt g.φ.continuous.continuousAt (Eventually.of_forall fun y =>
    ⟨_, ((g.φ.contMDiff y).mdifferentiableAt (by simp)).hasMFDerivAt, fun v =>
      congrArg (fun T : E2 →L[ℝ] E2 => T v) (g.holo y)⟩)
  open_range := by
    have : range g.φ = univ := range_eq_univ.2 g.φ.surjective
    rw [this]; exact isOpen_univ

lemma IsContraction.isHolEmb {α β : MarkedSurface L} {C : Set α.X.S} {E : β.X.S → α.X.S}
    (h : IsContraction α β C E) : IsHolEmb β.X α.X E where
  inj := h.injective
  hol x := holMapAt_of_hasMFDerivAt h.smooth.continuous.continuousAt (Eventually.of_forall fun y =>
    ⟨_, ((h.smooth y).mdifferentiableAt (by simp)).hasMFDerivAt, fun v =>
      congrArg (fun T : E2 →L[ℝ] E2 => T v) (h.holo y)⟩)
  open_range := by
    obtain ⟨x, hx⟩ := h.comp
    rw [h.range_eq, hx]; exact isClosed_connectedComponent.isOpen_compl

lemma MarkedSurface.StabilizesTo.isHolEmb {α γ : MarkedSurface L} {E : γ.X.S → α.X.S} (h : StabilizesTo α γ E) :
    IsHolEmb γ.X α.X E := by
  induction h with
  | iso g => exact isHolEmb_iso g.1
  | step h _ ih => exact h.isHolEmb.comp ih

end Good

/-! ## 3. States -/

namespace NodalState

variable {S T : Type}

/-- The image of a state. -/
def map (f : S → T) (s : NodalState S L) : NodalState T L :=
  ⟨f '' s.U, Sym2.map f '' s.N, fun l => f '' s.P l⟩

lemma map_map {R : Type} (f : S → T) (g : T → R) (s : NodalState S L) : (s.map f).map g = s.map (g ∘ f) := by
  ext1
  · exact image_image _ _ _
  · change Sym2.map g '' (Sym2.map f '' s.N) = _
    rw [image_image]; exact image_congr fun e _ => Sym2.map_map ..
  · funext l; exact image_image _ _ _

lemma sp_map (f : S → T) (s : NodalState S L) : (s.map f).sp = f '' s.sp := by
  ext y
  constructor
  · rintro (h | ⟨_, ⟨p, hp, rfl⟩, h⟩)
    · obtain ⟨l, x, hx, rfl⟩ := mem_iUnion.1 h
      exact ⟨x, mem_sp_of_marked hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 h
      exact ⟨x, Or.inr ⟨p, hp, hx⟩, rfl⟩
  · rintro ⟨x, h | ⟨p, hp, h⟩, rfl⟩
    · obtain ⟨l, hl⟩ := mem_iUnion.1 h
      exact Or.inl (mem_iUnion.2 ⟨l, x, hl, rfl⟩)
    · exact Or.inr ⟨_, ⟨p, hp, rfl⟩, Sym2.mem_map.2 ⟨x, h, rfl⟩⟩

lemma mem_map_N {f : S → T} (hf : Injective f) {s : NodalState S L} {a b : S} :
    s(f a, f b) ∈ (s.map f).N ↔ s(a, b) ∈ s.N := by
  change s(f a, f b) ∈ Sym2.map f '' s.N ↔ _
  rw [← Sym2.map_mk]
  exact (Sym2.map.injective hf).mem_set_image

lemma exists_of_mem_map_N {f : S → T} {s : NodalState S L} {a b : T} (h : s(a, b) ∈ (s.map f).N) :
    ∃ a' b', f a' = a ∧ f b' = b ∧ s(a', b') ∈ s.N := by
  obtain ⟨p, hp, h⟩ := h
  induction p with
  | h a' b' =>
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨a', b', h1, h2, hp⟩
    · exact ⟨b', a', h2, h1, by rwa [Sym2.eq_swap]⟩

/-- Contractions and injective maps. -/
lemma map_contract {f : S → T} (hf : Injective f) (s : NodalState S L) (C : Set S) :
    (s.contract C).map f = (s.map f).contract (f '' C) := by
  have hC : ∀ {a}, f a ∈ f '' C ↔ a ∈ C := hf.mem_set_image
  ext x
  · change x ∈ f '' (s.U \ C) ↔ x ∈ f '' s.U \ f '' C
    rw [image_sdiff hf]
  · induction x with
    | h a b =>
      constructor
      · intro h
        obtain ⟨a', b', rfl, rfl, h₁⟩ := exists_of_mem_map_N h
        obtain ⟨ha, hb, h₂⟩ := mem_contract_N.1 h₁
        refine mem_contract_N.2 ⟨fun h => ha (hC.1 h), fun h => hb (hC.1 h), ?_⟩
        rcases h₂ with h₂ | ⟨x, hx, y, hy, hne, h1, h2⟩
        · exact Or.inl ((mem_map_N hf).2 h₂)
        · exact Or.inr ⟨f x, hC.2 hx, f y, hC.2 hy, fun e => hne (hf e), (mem_map_N hf).2 h1, (mem_map_N hf).2 h2⟩
      · intro h
        obtain ⟨ha, hb, h₂ | ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne, h1, h2⟩⟩ := mem_contract_N.1 h
        · obtain ⟨a', b', rfl, rfl, h₃⟩ := exists_of_mem_map_N h₂
          exact (mem_map_N hf).2 (mem_contract_N.2 ⟨fun h => ha (hC.2 h), fun h => hb (hC.2 h), Or.inl h₃⟩)
        · obtain ⟨x', a', e, rfl, h3⟩ := exists_of_mem_map_N h1
          obtain ⟨y', b', e', rfl, h4⟩ := exists_of_mem_map_N h2
          obtain rfl := hf e
          obtain rfl := hf e'
          exact (mem_map_N hf).2 (mem_contract_N.2 ⟨fun h => ha (hC.2 h), fun h => hb (hC.2 h),
            Or.inr ⟨x', hx, y', hy, fun e => hne (congrArg f e), h3, h4⟩⟩)
  · rename_i y
    constructor
    · rintro ⟨a, h, rfl⟩
      obtain ⟨ha, h₂ | ⟨x, hx, h1, r, hr, h2⟩⟩ := mem_contract_P.1 h
      · exact mem_contract_P.2 ⟨fun h => ha (hC.1 h), Or.inl ⟨a, h₂, rfl⟩⟩
      · exact mem_contract_P.2 ⟨fun h => ha (hC.1 h),
          Or.inr ⟨f x, hC.2 hx, (mem_map_N hf).2 h1, f r, hC.2 hr, r, h2, rfl⟩⟩
    · intro h
      obtain ⟨ha, ⟨a, h₂, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, h1, _, ⟨r, hr, rfl⟩, h2⟩⟩ := mem_contract_P.1 h
      · exact ⟨a, mem_contract_P.2 ⟨fun h => ha (hC.2 h), Or.inl h₂⟩, rfl⟩
      · obtain ⟨x', a, e, rfl, h3⟩ := exists_of_mem_map_N h1
        obtain rfl := hf e
        obtain ⟨r', h4, e'⟩ := h2
        obtain rfl := hf e'
        exact ⟨a, mem_contract_P.2 ⟨fun h => ha (hC.2 h), Or.inr ⟨x', hx, h3, r', hr, h4⟩⟩, rfl⟩

end NodalState

/-- The state of a marked surface. -/
def MarkedSurface.state (α : MarkedSurface L) : NodalState α.X.S L := ⟨univ, α.X.nodes, α.P⟩

lemma MarkedSurface.sp_state (α : MarkedSurface L) : α.state.sp = α.marks ∪ nodalPts α.X := rfl

lemma MarkedSurface.Admissible.adm {α : MarkedSurface L} (h : α.Admissible) : α.state.Adm where
  finite := h.finite.union (finite_nodalPts α.X)
  not_diag _ ha := α.X.not_diag _ ha rfl
  unique _ _ _ hb hc := Sym2.congr_right.1 (α.X.disjoint _ hb _ hc _ (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))
  off l _ _ ha hab := disjoint_left.1 h.off_nodes (mem_iUnion.2 ⟨l, ha⟩) ⟨_, hab, Sym2.mem_mk_left _ _⟩

lemma NodalState.Adm.map {S T : Type} {s : NodalState S L} (h : s.Adm) {f : S → T} (hf : Injective f) :
    (s.map f).Adm where
  finite := by rw [NodalState.sp_map]; exact h.finite.image f
  not_diag a ha := by
    obtain ⟨a, b, rfl, e, h1⟩ := NodalState.exists_of_mem_map_N ha
    obtain rfl := hf e
    exact h.not_diag _ h1
  unique a b c hb hc := by
    obtain ⟨a, b, rfl, rfl, h1⟩ := NodalState.exists_of_mem_map_N hb
    obtain ⟨a', c, e, rfl, h2⟩ := NodalState.exists_of_mem_map_N hc
    obtain rfl := hf e
    rw [h.unique _ _ _ h1 h2]
  off l a b ha hab := by
    obtain ⟨a, b, rfl, rfl, h1⟩ := NodalState.exists_of_mem_map_N hab
    obtain ⟨a', ha, e⟩ := ha
    obtain rfl := hf e
    exact h.off l _ _ ha h1

/-- The state after a contraction. -/
lemma IsContraction.state_eq {α β : MarkedSurface L} {C : Set α.X.S} {E : β.X.S → α.X.S}
    (h : IsContraction α β C E) : β.state.map E = α.state.contract C := by
  ext1
  · change E '' univ = univ \ C
    rw [image_univ, h.range_eq, compl_eq_univ_sdiff]
  · exact h.nodes
  · exact funext h.marks

/-- The components which are spheres. -/
def sphereComponents (Y : NodalSurface 0) : Set (Set Y.S) :=
  {C | ∃ x, C = connectedComponent x ∧ SimplyConnectedSpace C}

lemma pairwiseDisjoint_sphereComponents (Y : NodalSurface 0) : (sphereComponents Y).PairwiseDisjoint id := by
  rintro _ ⟨x, rfl, -⟩ _ ⟨y, rfl, -⟩ hne
  exact connectedComponent_disjoint hne

/-- An unstable component which is not the whole surface is a sphere. -/
lemma IsContraction.simplyConnected {α β : MarkedSurface L} {C : Set α.X.S} {E : β.X.S → α.X.S}
    (h : IsContraction α β C E) : SimplyConnectedSpace C ∧ ((α.marks ∪ nodalPts α.X) ∩ C).ncard ≤ 2 := by
  rcases h.unstable with h1 | ⟨-, h2⟩
  · exact h1
  exfalso
  obtain ⟨x, hx⟩ := h.comp
  have h3 : C = univ := by
    refine eq_univ_of_isClopen_saturated (X := α.X) ⟨hx ▸ isClosed_connectedComponent, hx ▸ p1ut_isOpen_comp α.X x⟩
      ⟨x, hx ▸ mem_connectedComponent⟩ fun a b hab ha => ?_
    have : a ∈ (α.marks ∪ nodalPts α.X) ∩ C := ⟨Or.inr ⟨_, hab, Sym2.mem_mk_left _ _⟩, ha⟩
    rw [show (α.marks ∪ nodalPts α.X) ∩ C = ∅ from h2] at this
    exact this.elim
  obtain ⟨y⟩ := β.X.connected.toNonempty
  have h4 : E (Quot.out y) ∈ range E := mem_range_self _
  rw [h.range_eq, h3] at h4
  exact h4 trivial

/-- **A stabilization as a sequence of steps** on a surface which contains `α`. -/
theorem MarkedSurface.StabilizesTo.steps {α γ : MarkedSurface L} {E : γ.X.S → α.X.S} (h : StabilizesTo α γ E)
    {Y : NodalSurface 0} {F : α.X.S → Y.S} (hF : IsHolEmb α.X Y F) (hα : α.state.Adm) :
    Relation.ReflTransGen (NodalState.Step (sphereComponents Y)) (α.state.map F) (γ.state.map (F ∘ E)) ∧
      γ.state.Adm := by
  induction h with
  | @iso α γ g =>
    have h1 : γ.state.map g.φ = α.state := by
      ext1
      · change g.φ '' univ = univ
        rw [image_univ]; exact range_eq_univ.2 g.φ.surjective
      · exact g.1.nodes
      · exact funext g.2
    refine ⟨?_, ?_⟩
    · rw [← NodalState.map_map, h1]
    · have h2 : α.state.map g.symm.φ = γ.state := by
        rw [← h1, NodalState.map_map]
        have : g.symm.φ ∘ g.φ = id := funext g.symm_apply_apply
        rw [this]
        ext1
        · exact image_id _
        · change Sym2.map id '' _ = _
          rw [Sym2.map_id, image_id]
        · exact funext fun l => image_id _
      rw [← h2]
      exact hα.map g.symm.φ.injective
  | @step α β γ C E₁ E₂ h _ ih =>
    obtain ⟨hs, hn⟩ := h.simplyConnected
    obtain ⟨x, hx⟩ := h.comp
    have hf : α.state.Few C := NodalState.few_of_ncard hα.finite hn
    have hβ : β.state.Adm := by
      have h1 := hα.contract hf
      rw [← h.state_eq] at h1
      -- pull back along the injection
      refine ⟨?_, fun a ha => ?_, fun a b c hb hc => ?_, fun l a b ha hb => ?_⟩
      · have := h1.finite
        rw [NodalState.sp_map] at this
        exact this.of_finite_image h.injective.injOn
      · exact h1.not_diag (E₁ a) ((NodalState.mem_map_N h.injective).2 ha)
      · exact h.injective (h1.unique _ _ _ ((NodalState.mem_map_N h.injective).2 hb)
          ((NodalState.mem_map_N h.injective).2 hc))
      · exact h1.off l (E₁ a) (E₁ b) ⟨a, ha, rfl⟩ ((NodalState.mem_map_N h.injective).2 hb)
    obtain ⟨h2, h3⟩ := ih (hF.comp h.isHolEmb) hβ
    refine ⟨Relation.ReflTransGen.head ⟨hα.map hF.inj, F '' C, ⟨F x, ?_, ?_⟩, ?_, ?_, ?_⟩ h2, h3⟩
    · rw [hx]; exact hF.image_component x
    · subst hx
      rw [hF.image_component x]
      exact (hF.simplyConnected_iff x).2 hs
    · exact image_mono (subset_univ _)
    · rw [NodalState.sp_map, ← image_inter hF.inj, ncard_image_of_injective _ hF.inj]; exact hn
    · rw [← NodalState.map_contract hF.inj, ← h.state_eq, NodalState.map_map]

/-! ## 4. The automorphisms of a sphere with two special points -/

open Classical in
/-- **A spherical component with at most two special points has infinitely many automorphisms.** -/
theorem not_isStable_of_sphere {β : MarkedSurface L} (hβ : (β.marks ∪ nodalPts β.X).Finite) {x : β.X.S}
    (hZ : SimplyConnectedSpace (connectedComponent x))
    (hn : ((β.marks ∪ nodalPts β.X) ∩ connectedComponent x).ncard ≤ 2) : ¬ β.IsStable := by
  intro hst
  obtain ⟨g₀, hg₀⟩ := exists_spherePar hZ
  set K := connectedComponent x with hK
  set T₀ := (β.marks ∪ nodalPts β.X) ∩ K with hT₀
  have hKc : IsClopen K := ⟨isClosed_connectedComponent, p1ut_isOpen_comp β.X x⟩
  have hKi : K.Infinite := by
    rw [hK, ← hg₀.range_eq]
    have : Infinite S2 := Infinite.of_injective zetaS.symm fun z w h => by
      rw [← zetaS_symm_apply z, h, zetaS_symm_apply]
    exact infinite_range_of_injective hg₀.inj
  -- two points which contain all special points
  obtain ⟨a, b, hab, ha, hb, hsub⟩ : ∃ a b, a ≠ b ∧ a ∈ K ∧ b ∈ K ∧ T₀ ⊆ {a, b} := by
    have hfin : T₀.Finite := hβ.subset inter_subset_left
    obtain ⟨T, hT1, hT2, hT3⟩ := hKi.exists_superset_ncard_eq (inter_subset_right : T₀ ⊆ K) hfin hn
    obtain ⟨a, b, hab, rfl⟩ := ncard_eq_two.1 hT3
    exact ⟨a, b, hab, hT2 (Or.inl rfl), hT2 (Or.inr rfl), hT1⟩
  obtain ⟨g, hg, hga, hgb⟩ := exists_spherePar_two hg₀ hab ha hb
  have hgK : ∀ q, g q ∈ K := fun q => by
    have h := mem_range_self (f := g) q; rwa [hg.range_eq] at h
  have hgs : ∀ q ∈ K, ∃ s, g s = q := fun q hq => by
    have h : q ∈ connectedComponent x := hq
    rwa [← hg.range_eq] at h
  -- the automorphism which moves `1` to `n + 1`
  have hpts : ∀ n : ℕ, Injective (![inftyS, zeroS, zetaS.symm (n + 1)] : Fin 3 → S2) := fun n => by
    have h1 : inftyS ≠ zetaS.symm (n + 1) := fun h =>
      mem_zetaS_source.1 (zetaS.map_target (mem_univ _)) h.symm
    have h2 : zeroS ≠ zetaS.symm (n + 1) := fun h => by
      have := congrArg zetaS h
      rw [zetaS_zeroS, zetaS_symm_apply] at this
      exact Nat.cast_add_one_ne_zero n this.symm
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; first
      | exact zeroS_ne_inftyS h | exact zeroS_ne_inftyS h.symm | exact h1 h | exact h1 h.symm
      | exact h2 h | exact h2 h.symm)
  choose Φ hΦ using fun n => exists_holAut_three spherePts_injective (hpts n)
  have hΦ0 : ∀ n, (Φ n).φ inftyS = inftyS := fun n => hΦ n 0
  have hΦ1 : ∀ n, (Φ n).φ zeroS = zeroS := fun n => hΦ n 1
  have hΦ2 : ∀ n, (Φ n).φ (zetaS.symm 1) = zetaS.symm (n + 1) := fun n => hΦ n 2
  have key : ∀ n, ∃ f : β.Aut, ∀ s, f.1.φ (g s) = g ((Φ n).φ s) := fun n => by
    set Ψ := Φ n
    set F : β.X.S → β.X.S := fun q => if h : q ∈ K then g (Ψ.φ (hgs q h).choose) else q with hF
    have hFg : ∀ s, F (g s) = g (Ψ.φ s) := fun s => by
      simp only [hF, dif_pos (hgK s)]
      rw [hg.inj (hgs (g s) (hgK s)).choose_spec]
    have hFo : ∀ q ∉ K, F q = q := fun q hq => by simp only [hF, dif_neg hq]
    have hbij : Bijective F := by
      constructor
      · intro p q h
        by_cases hp : p ∈ K <;> by_cases hq : q ∈ K
        · obtain ⟨s, rfl⟩ := hgs p hp
          obtain ⟨t, rfl⟩ := hgs q hq
          rw [hFg, hFg] at h
          rw [← Ψ.left s, hg.inj h, Ψ.left]
        · obtain ⟨s, rfl⟩ := hgs p hp
          rw [hFg, hFo q hq] at h
          exact absurd (h ▸ hgK _) hq
        · obtain ⟨t, rfl⟩ := hgs q hq
          rw [hFg, hFo p hp] at h
          exact absurd (h ▸ hgK _) hp
        · rwa [hFo p hp, hFo q hq] at h
      · intro q
        by_cases hq : q ∈ K
        · obtain ⟨t, rfl⟩ := hgs q hq
          exact ⟨g (Ψ.ψ t), by rw [hFg, Ψ.right]⟩
        · exact ⟨q, hFo q hq⟩
    have hhol : ∀ q, HolMapAt β.X β.X F q := fun q => by
      by_cases hq : q ∈ K
      · obtain ⟨s, rfl⟩ := hgs q hq
        have hch : ∃ ψ : OpenPartialHomeomorph S2 ℂ, HolChart jStd ψ ∧ s ∈ ψ.source := by
          by_cases h : s = inftyS
          · exact ⟨etaS, holChart_etaS, h ▸ inftyS_mem_etaS⟩
          · exact ⟨zetaS, holChart_zetaS, mem_zetaS_source.2 h⟩
        obtain ⟨ψ, hψ, hs⟩ := hch
        obtain ⟨φ, hφ, c2, c3, c4, c5⟩ := exists_sphereChart hg hψ
        refine ⟨φ, hφ, c3 ▸ ⟨s, hs, rfl⟩, ?_⟩
        rw [c5 s hs]
        refine (spherePar_holInto (spherePar_comp_aut hg Ψ) hψ (ψ.map_source hs)).congr
          (Eventually.of_forall fun z => ?_)
        change g (Ψ.φ (ψ.symm z)) = F (φ.symm z)
        rw [c4, hFg]
      · obtain ⟨φ, hφ, hx', -⟩ := p1so_exists_holChart β.X q
        refine ⟨φ, hφ, hx', (HolInto.of_chart hφ analyticAt_id (φ.map_source hx')).congr ?_⟩
        have h1 : ContinuousAt φ.symm (φ q) := φ.continuousAt_symm (φ.map_source hx')
        have h2 : Kᶜ ∈ 𝓝 (φ.symm (φ q)) := by rw [φ.left_inv hx']; exact hKc.compl.2.mem_nhds hq
        filter_upwards [h1.eventually h2] with z hz using (hFo _ hz).symm
    have hfix : ∀ q ∈ β.marks ∪ nodalPts β.X, F q = q := fun q hq => by
      by_cases hqK : q ∈ K
      · rcases hsub ⟨hq, hqK⟩ with rfl | h
        · rw [← hga, hFg, hΦ0]
        · rw [mem_singleton_iff] at h
          rw [h, ← hgb, hFg, hΦ1]
      · exact hFo q hqK
    let H : β.X.S ≃ₜ β.X.S := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hbij)
      (continuous_iff_continuousAt.2 fun w => (hhol w).continuousAt)
    have hnodes : Sym2.map H '' β.X.nodes = β.X.nodes := by
      refine (image_congr fun e he => ?_).trans (image_id' _)
      refine (Sym2.map_congr fun q hq => ?_).trans (congrFun Sym2.map_id e)
      exact hfix q (Or.inr ⟨e, he, hq⟩)
    refine ⟨⟨isoOfHol H hhol (holMapAt_symm_homeomorph H hhol) (fun i => i.elim0) hnodes, fun l => ?_⟩, hFg⟩
    refine (image_congr fun q hq => ?_).trans (image_id' _)
    exact hfix q (Or.inl (mem_iUnion.2 ⟨l, hq⟩))
  choose f hf using key
  have hinj : Injective f := fun n n' h => by
    have h1 := hf n (zetaS.symm 1)
    rw [h, hf n', hΦ2, hΦ2] at h1
    have h2 := congrArg zetaS (hg.inj h1)
    rw [zetaS_symm_apply, zetaS_symm_apply] at h2
    exact_mod_cast (add_right_cancel h2).symm
  have : Finite β.Aut := hst
  exact not_injective_infinite_finite f hinj

/-! ## 5. Uniqueness -/

/-- No step is possible for a stable surface. -/
lemma MarkedSurface.IsStable.no_step {γ : MarkedSurface L} (hγ : γ.IsStable) (ha : γ.state.Adm)
    {Y : NodalSurface 0} {F : γ.X.S → Y.S} (hF : IsHolEmb γ.X Y F) (t : NodalState Y.S L) :
    ¬ NodalState.Step (sphereComponents Y) (γ.state.map F) t := by
  rintro ⟨-, C, ⟨y, hy, hs⟩, hU, hn, -⟩
  obtain ⟨x, -, hx⟩ := hU (hy ▸ mem_connectedComponent : y ∈ C)
  subst hx
  rw [← hF.image_component x] at hy
  subst hy
  rw [NodalState.sp_map, ← image_inter hF.inj, ncard_image_of_injective _ hF.inj] at hn
  have h1 : SimplyConnectedSpace (connectedComponent x) := by
    refine (hF.simplyConnected_iff x).1 ?_
    rw [← hF.image_component x]; exact hs
  exact not_isStable_of_sphere ha.finite h1 hn hγ

/-- **Two marked surfaces with the same state on a common surface are isomorphic.** -/
theorem exists_iso_of_state_eq {γ γ' : MarkedSurface L} {Y : NodalSurface 0} {F : γ.X.S → Y.S}
    {F' : γ'.X.S → Y.S} (hF : IsHolEmb γ.X Y F) (hF' : IsHolEmb γ'.X Y F')
    (h : γ.state.map F = γ'.state.map F') : ∃ ψ : MarkedSurface.Iso γ γ', ∀ y, F' (ψ.φ y) = F y := by
  have hr : range F = range F' := by
    have := congrArg NodalState.U h
    change F '' univ = F' '' univ at this
    rwa [image_univ, image_univ] at this
  obtain ⟨H, hH, hhol⟩ := hF.exists_homeo hF' hr
  have hc : F' ∘ H = F := funext hH
  have hn : Sym2.map H '' γ.X.nodes = γ'.X.nodes := by
    have h1 : Sym2.map F '' γ.X.nodes = Sym2.map F' '' γ'.X.nodes := congrArg NodalState.N h
    refine (Sym2.map.injective hF'.inj).image_injective ?_
    rw [← h1, ← hc, image_image]
    exact image_congr fun e _ => Sym2.map_map ..
  have hm : ∀ l, H '' γ.P l = γ'.P l := fun l => by
    have h1 : F '' γ.P l = F' '' γ'.P l := congrFun (congrArg NodalState.P h) l
    refine hF'.inj.image_injective ?_
    rw [← h1, ← hc, image_image]; rfl
  exact ⟨⟨isoOfHol H hhol (holMapAt_symm_homeomorph H hhol) (fun i => i.elim0) hn, hm⟩, hH⟩

/-- **Uniqueness and functoriality of the stabilization.**  Let `γ` and `γ'` be stable surfaces which arise from
`α` and `α'` by contractions, with the inclusions `E` and `E'`.  For every isomorphism `φ : α → α'` there is
exactly one isomorphism `ψ : γ → γ'` with `E' ∘ ψ = φ ∘ E`. -/
theorem MarkedSurface.StabilizesTo.existsUnique_iso {α α' γ γ' : MarkedSurface L} {E : γ.X.S → α.X.S}
    {E' : γ'.X.S → α'.X.S} (h : StabilizesTo α γ E) (h' : StabilizesTo α' γ' E') (hα : α.Admissible)
    (hγ : γ.IsStable) (hγ' : γ'.IsStable) (φ : MarkedSurface.Iso α α') :
    ∃! ψ : MarkedSurface.Iso γ γ', ∀ y, E' (ψ.φ y) = φ.φ (E y) := by
  have hφ : IsHolEmb α.X α'.X φ.φ := isHolEmb_iso φ.1
  have h1 : α.state.map φ.φ = α'.state := by
    ext1
    · change φ.φ '' univ = univ
      rw [image_univ]; exact range_eq_univ.2 φ.φ.surjective
    · exact φ.1.nodes
    · exact funext φ.2
  have h2 : α'.state.map id = α'.state := by
    ext1
    · exact image_id _
    · change Sym2.map id '' _ = _
      rw [Sym2.map_id, image_id]
    · exact funext fun l => image_id _
  have hid : IsHolEmb α'.X α'.X id := isHolEmb_iso (NodalSurface.Iso.refl _)
  have hα' : α'.state.Adm := h1 ▸ hα.adm.map hφ.inj
  obtain ⟨s1, a1⟩ := h.steps hφ hα.adm
  obtain ⟨s2, a2⟩ := h'.steps hid hα'
  rw [h1] at s1
  rw [h2] at s2
  have e := NodalState.unique_of_steps (pairwiseDisjoint_sphereComponents α'.X) s1 s2
    (hγ.no_step a1 (hφ.comp h.isHolEmb)) (hγ'.no_step a2 (hid.comp h'.isHolEmb))
  obtain ⟨ψ, hψ⟩ := exists_iso_of_state_eq (hφ.comp h.isHolEmb) (hid.comp h'.isHolEmb) e
  refine ⟨ψ, hψ, fun ψ' hψ' => MarkedSurface.Iso.ext fun y => h'.isHolEmb.inj ?_⟩
  rw [hψ' y]; exact (hψ y).symm

end GWMemoir.General
