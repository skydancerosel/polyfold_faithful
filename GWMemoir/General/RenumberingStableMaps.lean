import GWMemoir.General.LiftedCocycle
import GWMemoir.General.GoodFamilyClass

/-!
# Renumbering of the marked points: surfaces, stable maps, coordinate discs

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.4, Theorem 1.12
(super-symmetry); §2.1, §3.1, Definition 3.6.

The construction of the good uniformizing families uses the marked points of a stable map `α = (S, j, M, D, u)` only through the
set `M`; the numbering `M = {z_1, …, z_m}` enters only the isomorphisms and the evaluation maps.  For a permutation `σ` of
`{1, …, m}` let `α^σ` be the stable map with the marked points `z_{σ(1)}, …, z_{σ(m)}`.  The functor `α ↦ α^σ` is the identity on
the maps underlying the isomorphisms, and the discs, families of surfaces and atlases chosen for `α` serve for `α^σ`.

## Main definitions and results

* `renumberedSurface`, `renumberedMap`, **`permutedMap`**: the surface and the stable map with another numbering.
* **`permutedIso`**, `unpermutedIso`: the functor `α ↦ α^σ` on isomorphisms and its inverse.
* `GoodDeformation.congrMarks`, `LocalFamily.congrMarks`: the families of surfaces.
* **`isStabilization_permuted`**, `permutedCharts`, **`permutedDiscs`**: stabilizations, slices, coordinate discs.
* `renumberedAtlas`, `isCentre_renumbered`, `sections_renumbered`, `sec_renumbered`: atlases and spaces of sections.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

section Surfaces
variable {m : ℕ}

/-- **The surface `(S, j, M', D)`** with another numbering `M'` of the same set of marked points. -/
def renumberedSurface (X : NodalSurface m) (e : Fin m ↪ X.S) (h : range e = range X.marked) : NodalSurface m :=
  { X with
    marked := e
    marked_not_nodal := fun i p hp hi => by
      obtain ⟨k, hk⟩ := h.le (mem_range_self i)
      exact X.marked_not_nodal k p hp (hk ▸ hi) }

variable {X : NodalSurface m} {e : Fin m ↪ X.S} (h : range e = range X.marked)

/-- The special points are the same. -/
lemma special_renumberedSurface : (renumberedSurface X e h).special = X.special := congrArg (· ∪ _) h

/-- The components which are not stable are the same. -/
lemma isUnstableComponent_renumberedSurface (x : X.S) :
    (renumberedSurface X e h).IsUnstableComponent x ↔ X.IsUnstableComponent x := by
  have h1 := special_renumberedSurface h
  unfold NodalSurface.IsUnstableComponent
  rw [h1]; rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {k : ℕ} {δ₀ : ℝ}

/-- **The stable map `(S, j, M', D, u)`** with another numbering of the same set of marked points. -/
def renumberedMap (α : StableMap om m k δ₀) (e : Fin m ↪ α.dom.S) (h : range e = range α.dom.marked) :
    StableMap om m k δ₀ where
  dom := renumberedSurface α.dom e h
  u := α.u
  continuous := α.continuous
  nodal := α.nodal
  regular := α.regular
  matching := α.matching
  area_nonneg := α.area_nonneg
  stable := fun x hx => α.stable x ((isUnstableComponent_renumberedSurface h x).1 hx)


end Surfaces

section Fam
variable {L : Type} {X : NodalSurface 0} {P P' : L → Set X.S}

/-- An automorphism of the surface with the marked sets `P'` is one for `P = P'`. -/
lemma mem_aut_congr (h : P = P') {g : X.Iso X} (hg : g ∈ (MarkedSurface.mk X P').Aut) : g ∈ (MarkedSurface.mk X P).Aut := by
  subst h; exact hg

variable (X) in

/-- The automorphisms do not depend on the numbering. -/
def autCongr (h : P = P') : (MarkedSurface.mk X P').Aut →* (MarkedSurface.mk X P).Aut where
  toFun g := ⟨g.1, mem_aut_congr h g.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The action on the parameters of the deformation, for equal marked sets. -/
lemma natural_congr (h : P = P') (𝔡 : GoodDeformation (MarkedSurface.mk X P)) :
    ∃ e : 𝔡.E ≃ₗ[ℂ] (MarkedSurface.mk X P').H1, ∀ g v, e ((𝔡.ρ.comp (autCongr X h)) g v) =
      (MarkedSurface.mk X P').act g (e v) := by
  subst h; exact 𝔡.natural

/-- The deformation near the marked points, for equal marked sets. -/
lemma constant_congr (h : P = P') (𝔡 : GoodDeformation (MarkedSurface.mk X P)) :
    ∃ U, IsOpen U ∧ (MarkedSurface.mk X P').Z ⊆ U ∧ ∀ v ∈ 𝔡.V, ∀ x ∈ U, (𝔡.j v).J x = X.j.J x := by
  subst h; exact 𝔡.constant

/-- The Kodaira–Spencer map, for equal marked sets. -/
lemma effective_congr (h : P = P') (𝔡 : GoodDeformation (MarkedSurface.mk X P)) :
    ∀ v (hv : v ∈ 𝔡.V), Bijective (ks 𝔡.j (MarkedSurface.mk X P').Z (𝔡.smooth v hv)) := by
  subst h; exact 𝔡.effective

namespace GoodDeformation

/-- **A good deformation for equal marked sets**, with the same structures `j(v)`. -/
def congrMarks (h : P = P') (𝔡 : GoodDeformation (MarkedSurface.mk X P)) :
    GoodDeformation (MarkedSurface.mk X P') where
  E := 𝔡.E
  ρ := 𝔡.ρ.comp (autCongr X h)
  natural := natural_congr h 𝔡
  V := 𝔡.V
  isOpen_V := 𝔡.isOpen_V
  zero_mem := 𝔡.zero_mem
  invariant := fun g => 𝔡.invariant (autCongr X h g)
  j := 𝔡.j
  j_zero := 𝔡.j_zero
  smooth := 𝔡.smooth
  symmetric := fun g => 𝔡.symmetric (autCongr X h g)
  constant := constant_congr h 𝔡
  effective := effective_congr h 𝔡
end GoodDeformation

/-- Discs off the marked points. -/
lemma off_marks_congr (h : P = P') {D : Set X.S} (hD : Disjoint D (MarkedSurface.mk X P).marks) :
    Disjoint D (MarkedSurface.mk X P').marks := by subst h; exact hD

/-- **The local family for equal marked sets**, with the same parameter set. -/
def LocalFamily.congrMarks (h : P = P') (F : LocalFamily (MarkedSurface.mk X P)) :
    LocalFamily (MarkedSurface.mk X P') where
  𝔡 := GoodDeformation.congrMarks h F.𝔡
  𝒟 := F.𝒟
  mapsDisks := fun g => F.mapsDisks ⟨g.1, mem_aut_congr h g.2⟩
  off_marks := off_marks_congr h F.off_marks
  agrees := F.agrees
  O := F.O
  isOpen_O := F.isOpen_O
  zero_mem := F.zero_mem
  subset := F.subset
  invariant := fun g => F.invariant ⟨g.1, mem_aut_congr h g.2⟩

/-- It is again a uniformizing family. -/
lemma isUniformizing_congrMarks (h : P = P') {κ : GluingProfile} {F : LocalFamily (MarkedSurface.mk X P)}
    (hF : IsUniformizing κ F) : IsUniformizing κ (LocalFamily.congrMarks h F) := by
  subst h; exact hF
end Fam


section Map
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ₀ : ℝ}

section Iso
variable {α β : StableMap om m k δ₀}

/-- An isomorphism preserves another numbering, if the numberings correspond. -/
def renumberedIso {e : Fin m ↪ α.dom.S} {h : range e = range α.dom.marked} {e' : Fin m ↪ β.dom.S}
    {h' : range e' = range β.dom.marked} (f : StableMap.Iso α β) (he : ∀ i, f.φ.φ (e i) = e' i) :
    StableMap.Iso (renumberedMap α e h) (renumberedMap β e' h') where
  φ := ⟨f.φ.φ, f.φ.holo, he, f.φ.nodes⟩
  comm := f.comm
end Iso

variable (σ : Equiv.Perm (Fin m))

/-- The numbering `i ↦ z_{σ(i)}`. -/
def permutedMarked (X : NodalSurface m) : Fin m ↪ X.S := σ.toEmbedding.trans X.marked

lemma range_permutedMarked (X : NodalSurface m) : range (permutedMarked σ X) = range X.marked := by
  rw [permutedMarked, Function.Embedding.coe_trans, Equiv.coe_toEmbedding]
  exact σ.surjective.range_comp _

/-- **The stable map `α^σ = (S, j, (z_{σ(i)}), D, u)`.** -/
def permutedMap (α : StableMap om m k δ₀) : StableMap om m k δ₀ := renumberedMap α (permutedMarked σ α.dom) (range_permutedMarked σ α.dom)

/-- **The functor `α ↦ α^σ` on morphisms**: `f^σ = f`. -/
def permutedIso {α β : StableMap om m k δ₀} (f : StableMap.Iso α β) : StableMap.Iso (permutedMap σ α) (permutedMap σ β) :=
  renumberedIso f fun i => f.φ.marked (σ i)

/-- The inverse on morphisms. -/
def unpermutedIso {α β : StableMap om m k δ₀} (f : StableMap.Iso (permutedMap σ α) (permutedMap σ β)) : StableMap.Iso α β where
  φ := ⟨f.φ.φ, f.φ.holo, fun i => by
    have := f.φ.marked (σ.symm i)
    change f.φ.φ (α.dom.marked (σ (σ.symm i))) = β.dom.marked (σ (σ.symm i)) at this
    rwa [σ.apply_symm_apply] at this, f.φ.nodes⟩
  comm := f.comm

variable {α : StableMap om m k δ₀} {A : Set α.dom.S}

/-- The symmetry of `Σ` does not depend on the numbering. -/
theorem isPartialStabilization_permuted (h : IsPartialStabilization α A) : IsPartialStabilization (permutedMap σ α) A where
  finite := h.finite
  disjoint_special := by
    have := special_renumberedSurface (range_permutedMarked σ α.dom)
    exact (congrArg (Disjoint A) this).mpr h.disjoint_special
  invariant g := h.invariant (unpermutedIso σ g)
  one_orbit z hz z' hz' e := by
    obtain ⟨g, hg⟩ := h.one_orbit z hz z' hz' e
    exact ⟨permutedIso σ g, hg⟩
  disjoint_image := by
    have := special_renumberedSurface (range_permutedMarked σ α.dom)
    exact (congrArg (fun B => Disjoint (α.u '' A) (α.u '' B)) this).mpr h.disjoint_image
  symplectic := h.symplectic

/-- **A stabilization of `α` is one of `α^σ`.** -/
theorem isStabilization_permuted (h : IsStabilization α A) : IsStabilization (permutedMap σ α) A where
  toIsPartialStabilization := isPartialStabilization_permuted σ h.toIsPartialStabilization
  stable := (congrArg (fun B => HasStableComponents α.dom (B ∪ A)) (range_permutedMarked σ α.dom)).mpr h.stable

/-- The set of all marked points of `(S, j, M ∪ Σ, D)` for `α` and for `α^σ`. -/
lemma marks_permuted (α : StableMap om m k δ₀) (A : Set α.dom.S) :
    (fun _ : Unit => range α.dom.marked ∪ A) = fun _ : Unit => range (permutedMarked σ α.dom) ∪ A := by
  rw [range_permutedMarked]

/-- The charts of `Q` at the points of `u(Σ)`. -/
def permutedCharts (T : TargetCharts α A) : TargetCharts (permutedMap σ α) A where
  chart := T.chart
  smooth := T.smooth
  mem_source := T.mem_source
  center := T.center
  target_univ := T.target_univ
  disjoint := T.disjoint
  subspace := T.subspace
  isCompl := T.isCompl
end Map

section Discs
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ₀ : ℝ} (σ : Equiv.Perm (Fin m)) {α : StableMap om m 3 δ₀}

/-- Holomorphic charts do not depend on the numbering. -/
theorem holChart_permuted {φ : OpenPartialHomeomorph α.dom.S ℂ} (h : P1soHolChart α.dom φ) : P1soHolChart (permutedMap σ α).dom φ :=
  ⟨h.smooth, h.smooth_symm, h.holo⟩

/-- The transversality of `u` to the slices at `Σ`. -/
lemma isSliceDisc_permuted {A : Set α.dom.S} {T : TargetCharts α A} {κ : OpenPartialHomeomorph α.dom.S ℂ} {z : α.dom.S}
    {v : α.dom.S → Q} {r : ℝ} (h : IsSliceDisc T κ z v r) : IsSliceDisc (permutedCharts σ T) κ z v r :=
  ⟨h.mapsTo, h.isEmbedding, h.immersion, h.transversal⟩

/-- **The coordinate discs and the family of surfaces for `α^σ`** are those for `α`. -/
def permutedDiscs (G : GoodDiscs α) : GoodDiscs (permutedMap σ α) where
  stabSet := G.stabSet
  stab := isStabilization_permuted σ G.stab
  family := LocalFamily.congrMarks (marks_permuted σ α G.stabSet) G.family
  uniformizing := isUniformizing_congrMarks (marks_permuted σ α G.stabSet) G.uniformizing
  orient := G.orient
  T := permutedCharts σ G.T
  g := G.g
  flat := G.flat
  L := G.L
  ex_eq := G.ex_eq
  affine := G.affine
  κ := G.κ
  κ_hol z hz := holChart_permuted σ (G.κ_hol z hz)
  κ_mem := G.κ_mem
  κ_zero := G.κ_zero
  κ_target := G.κ_target
  κ_special z hz := (congrArg (Disjoint (G.κ z).source) (special_renumberedSurface (range_permutedMarked σ α.dom))).mpr (G.κ_special z hz)
  κ_image := G.κ_image
  r := G.r
  r' := G.r'
  r'_pos := G.r'_pos
  r'_lt := G.r'_lt
  r_le := G.r_le
  disc_disjoint := G.disc_disjoint
  disc_off := G.disc_off
  disc_invariant g := G.disc_invariant (autCongr _ (marks_permuted σ α G.stabSet) g)
  nodal_image := G.nodal_image
  nodal_sep := G.nodal_sep
  disc_image := G.disc_image
  slice z hz := ⟨isSliceDisc_permuted σ (G.slice z hz).1, (G.slice z hz).2⟩
  slice_near := by
    obtain ⟨ε, hε, h⟩ := G.slice_near
    exact ⟨ε, hε, fun z hz v hv => ⟨isSliceDisc_permuted σ (h z hz v hv).1, (h z hz v hv).2⟩⟩

/-- **The atlas of `S` and `u`** for another numbering. -/
def renumberedAtlas {X : NodalSurface m} {u : X.S → Q} (A : HolAtlas (E := E) X u) (e : Fin m ↪ X.S) (h : range e = range X.marked) :
    HolAtlas (E := E) (renumberedSurface X e h) u where
  ι := A.ι
  disc := A.disc
  disc_hol i := ⟨(A.disc_hol i).smooth, (A.disc_hol i).smooth_symm, (A.disc_hol i).holo⟩
  disc_target := A.disc_target
  disc_avoid := A.disc_avoid
  discQ := A.discQ
  discQ_mem := A.discQ_mem
  disc_image := A.disc_image
  neck := A.neck
  neck_hol i := ⟨(A.neck_hol i).smooth, (A.neck_hol i).smooth_symm, (A.neck_hol i).holo⟩
  neck_mem := A.neck_mem
  neck_zero := A.neck_zero
  neck_target := A.neck_target
  neckQ := A.neckQ
  neckQ_mem := A.neckQ_mem
  neck_image := A.neck_image
  neckQ_pair := A.neckQ_pair
  cover := A.cover

variable {δ : ℕ → ℝ} {X : NodalSurface m} {u : X.S → Q} {A : HolAtlas (E := E) X u} (e : Fin m ↪ X.S) (h : range e = range X.marked)

/-- The regularity of `u` in the atlas. -/
theorem isCentre_renumbered (hc : IsCentre A δ) : IsCentre (renumberedAtlas A e h) δ where
  smooth := hc.smooth
  matching := hc.matching
  sep := hc.sep
  pos := hc.pos
  mono := hc.mono
  lt := hc.lt

/-- The depth of the necks. -/
theorem deepNecks_renumbered {τ : ℝ} {T : Set X.S} (hd : A.DeepNecks τ T) : (renumberedAtlas A e h).DeepNecks τ T :=
  ⟨hd.nonneg, hd.disc, hd.neck, hd.pts⟩

/-- The spaces of sections are the same. -/
theorem sections_renumbered (hc : IsCentre A δ) : (isCentre_renumbered e h hc).sections = hc.sections := rfl

/-- The section given by a point of the space of sections is the same. -/
theorem sec_renumbered (hc : IsCentre A δ) (v : hc.sections 0) : (isCentre_renumbered e h hc).sec v = hc.sec v := rfl

end Discs

end GWMemoir.General
