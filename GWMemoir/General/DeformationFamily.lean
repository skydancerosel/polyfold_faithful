import GWMemoir.General.DbarCohomology
import GWMemoir.General.FiniteAutStableMap

/-!
# Marked noded surfaces, the Kodaira differential and good deformations

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, pp. 11–16 (Definition 2.6).

## Main definitions

* `MarkedSurface L`: a noded Riemann surface `α = (S, j, M, D)` with marked points labelled by `L`:
  a set `P l ⊂ S` for every `l ∈ L`.  `L = Unit` gives unordered marked points (`ofUnordered`), `L = Fin m`
  and `P i = {z_i}` ordered ones (`ofOrdered`), other choices partially ordered ones (Remark 2.15).
* `MarkedSurface.Admissible`: `M` is finite, points with different labels are different, and
  `M ∩ |D| = ∅`.
* `MarkedSurface.Iso`, `MarkedSurface.Aut` (the group `G`), `MarkedSurface.IsStable`: `G` is finite;
  `isStable_of_components`: this holds if every component is stable.
* `MarkedSurface.H1`: `H¹(α) = Ω^{0,1}(α)/∂̄Γ₀(α)`; `MarkedSurface.act`: the natural representation
  of `G`.
* **`ks`**: the Kodaira differential `δv ↦ [Dj(v)δv]`, `E → H¹(α_v)`, of a smooth family `v ↦ j(v)`.
* **`GoodDeformation α`** (Definition 2.6): a natural representation `E` of `G`, an invariant open
  `V ∋ 0` and a smooth family `j(v)`, `v ∈ V`, `j(0) = j`, effective and symmetric, with `j(v) = j` near
  `M ∪ |D|`; `GoodDeformation.IsComplex`.

## Main results

* `KSfield` is an element of `Ω^{0,1}(j(v))`: the derivative of a family of complex structures is
  antilinear.
* **`GoodDeformation.ks_act`**: `[Dj(g ∗ v)(g ∗ δv)] = [Tg (Dj(v)δv) Tg⁻¹]` (p. 16).
* `GoodDeformation.restrict`: restriction to a smaller invariant neighbourhood.
* `goodDeformation_of_subsingleton`: if `H¹(α) = 0`, the constant family over `E = 0` is a good
  complex deformation.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Complex

noncomputable section

namespace GWMemoir.General

/-! ## 1. Marked noded surfaces -/

/-- **A noded Riemann surface with labelled marked points**; `P l` is the set of the marked points
with the label `l`. -/
structure MarkedSurface (L : Type) where
  X : NodalSurface 0
  P : L → Set X.S

namespace MarkedSurface

variable {L : Type} (α : MarkedSurface L)

/-- The marked points `M`. -/
def marks : Set α.X.S := ⋃ l, α.P l

/-- The special points `M ∪ |D|`. -/
def Z : Set α.X.S := α.marks ∪ nodalPts α.X

/-- The conditions of p. 12 on the marked points: `M` is finite, points with different labels are
different, and `M ∩ |D| = ∅`. -/
structure Admissible : Prop where
  finite : α.marks.Finite
  disjoint : ∀ l l', l ≠ l' → Disjoint (α.P l) (α.P l')
  off_nodes : Disjoint α.marks (nodalPts α.X)

/-- Unordered marked points. -/
def ofUnordered {m : ℕ} (X : NodalSurface m) (P : Set X.S) : MarkedSurface Unit :=
  ⟨X.unmarked, fun _ => P⟩

/-- Ordered marked points. -/
def ofOrdered {m : ℕ} (X : NodalSurface m) : MarkedSurface (Fin m) :=
  ⟨X.unmarked, fun i => {X.marked i}⟩

lemma admissible_ofUnordered {m : ℕ} (X : NodalSurface m) {P : Set X.S} (hP : P.Finite)
    (h : Disjoint P (nodalPts X)) : (ofUnordered X P).Admissible where
  finite := (finite_iUnion fun _ => hP : (⋃ _ : Unit, P).Finite)
  disjoint l l' h' := (h' (Subsingleton.elim l l')).elim
  off_nodes := by
    have e : (ofUnordered X P).marks = P := iUnion_const P
    rw [e]; exact h

lemma admissible_ofOrdered {m : ℕ} (X : NodalSurface m) : (ofOrdered X).Admissible where
  finite := (finite_iUnion fun i => finite_singleton (X.marked i) :
    (⋃ i, ({X.marked i} : Set X.S)).Finite)
  disjoint l l' h := (disjoint_singleton.2 fun h' => h (X.marked.injective h') :
    Disjoint ({X.marked l} : Set X.S) {X.marked l'})
  off_nodes := by
    refine disjoint_left.2 fun x hx hn => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨p, hp, hxp⟩ := hn
    exact X.marked_not_nodal i p hp ((mem_singleton_iff.1 hi : x = X.marked i) ▸ hxp)

variable {α} {β γ : MarkedSurface L}

/-- **Isomorphisms** `α → β`: the isomorphisms of the noded surfaces which preserve the labelled
sets of marked points. -/
def Iso (α β : MarkedSurface L) : Type := {g : α.X.Iso β.X // ∀ l, g.φ '' α.P l = β.P l}

namespace Iso

/-- The underlying diffeomorphism. -/
def φ (g : Iso α β) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) α.X.S β.X.S ∞ := g.1.φ

lemma holo (g : Iso α β) : IsHolDiffeo g.φ α.X.j β.X.j := g.1.holo

/-- The identity. -/
def refl (α : MarkedSurface L) : Iso α α :=
  ⟨NodalSurface.Iso.refl _, fun l => image_id' (α.P l)⟩

/-- The composition. -/
def trans (g : Iso α β) (h : Iso β γ) : Iso α γ :=
  ⟨g.1.trans h.1, fun l => by
    change (fun x => h.1.φ (g.1.φ x)) '' α.P l = γ.P l
    rw [← image_image h.1.φ g.1.φ, g.2, h.2]⟩

/-- The inverse. -/
def symm (g : Iso α β) : Iso β α :=
  ⟨g.1.symm, fun l => by
    rw [← g.2 l, image_image]
    simp only [NodalSurface.Iso.symm_apply_apply, image_id']⟩

@[ext] lemma ext {g h : Iso α β} (H : ∀ x, g.φ x = h.φ x) : g = h :=
  Subtype.ext (NodalSurface.Iso.ext H)

lemma trans_apply (g : Iso α β) (h : Iso β γ) (x : α.X.S) : (g.trans h).φ x = h.φ (g.φ x) := rfl

lemma refl_apply (x : α.X.S) : (refl α).φ x = x := rfl

lemma symm_apply_apply (g : Iso α β) (x : α.X.S) : g.symm.φ (g.φ x) = x := g.1.symm_apply_apply x

lemma apply_symm_apply (g : Iso α β) (x : β.X.S) : g.φ (g.symm.φ x) = x := g.1.apply_symm_apply x

lemma image_marks (g : Iso α β) : g.φ '' α.marks = β.marks := by
  rw [marks, image_iUnion]; exact iUnion_congr g.2

lemma mapsTo_Z (g : Iso α β) : MapsTo g.φ α.Z β.Z := by
  rintro x (hx | hx)
  · exact Or.inl (g.image_marks ▸ mem_image_of_mem _ hx)
  · exact Or.inr (nodalMap g.1 ⟨x, hx⟩).2

end Iso

variable (α)

/-- **The automorphism group `G`.** -/
def Aut : Subgroup (α.X.Iso α.X) where
  carrier := {g | ∀ l, g.φ '' α.P l = α.P l}
  one_mem' := (Iso.refl α).2
  mul_mem' {f g} hf hg := (Iso.trans (⟨g, hg⟩ : Iso α α) ⟨f, hf⟩).2
  inv_mem' {f} hf := (Iso.symm (⟨f, hf⟩ : Iso α α)).2

variable {α}

/-- An automorphism as an isomorphism `α → α`. -/
def autIso (g : α.Aut) : Iso α α := ⟨g.1, g.2⟩

/-- An isomorphism `α → α` as an element of the group `G`. -/
def Iso.aut (g : Iso α α) : α.Aut := ⟨g.1, g.2⟩

variable (α) in
/-- **Stability** (Definition 1.3): the automorphism group is finite. -/
def IsStable : Prop := Finite α.Aut

/-- For unordered marked points `G` is the group `markedAut`. -/
lemma aut_ofUnordered {m : ℕ} (X : NodalSurface m) (P : Set X.S) :
    (ofUnordered X P).Aut = markedAut X P :=
  Subgroup.ext fun _ => ⟨fun h => h (), fun h _ => h⟩

/-- Stability is invariant under isomorphisms. -/
lemma IsStable.of_iso (h : α.IsStable) (g : Iso α β) : β.IsStable := by
  have : Finite α.Aut := h
  refine Finite.of_injective (fun f : β.Aut => ((g.trans (autIso f)).trans g.symm).aut) fun f f' hf => ?_
  refine Subtype.ext (NodalSurface.Iso.ext fun x => ?_)
  have h1 := congrArg (fun u : α.Aut => g.φ ((autIso u).φ (g.symm.φ x))) hf
  change g.φ (g.symm.φ ((autIso f).φ (g.φ (g.symm.φ x)))) =
    g.φ (g.symm.φ ((autIso f').φ (g.φ (g.symm.φ x)))) at h1
  rwa [g.apply_symm_apply, g.apply_symm_apply, g.apply_symm_apply] at h1

/-- **If every component is stable, `G` is finite** (p. 12). -/
theorem isStable_of_components (h : α.Admissible) (hst : HasStableComponents α.X α.marks) :
    α.IsStable := by
  have h1 : Finite (markedAut α.X α.marks) :=
    finite_markedAut_of_stable α.X h.finite h.off_nodes hst
  refine Finite.of_injective (β := markedAut α.X α.marks) (fun f => ⟨⟨f.1.φ, f.1.holo,
    fun i => i.elim0, f.1.nodes⟩, (autIso f).image_marks⟩) fun f f' hf => ?_
  refine Subtype.ext (NodalSurface.Iso.ext fun x => ?_)
  exact congrArg (fun u : markedAut α.X α.marks => autMap u.1 x) hf

/-! ## 2. `H¹(α)` and the natural representation -/

variable (α) in
/-- **`H¹(α)`** (p. 15). -/
abbrev H1 : Type := General.H1 α.X.j α.Z

/-- The surface `(S, k, M, D)`. -/
def withJ (α : MarkedSurface L) (k : AlmostComplexStructure E2 α.X.S) : MarkedSurface L :=
  ⟨General.withJ α.X k, α.P⟩

/-- **The natural representation** `g ∗ [r] = [Tg r Tg⁻¹]` of `G` on `H¹(α)` (p. 16). -/
def act (α : MarkedSurface L) : Representation ℂ α.Aut α.H1 where
  toFun g := H1.map (autIso g).holo ((autIso g).symm.mapsTo_Z)
  map_one' := LinearMap.ext fun a => H1.map_refl _ _ a
  map_mul' f g := LinearMap.ext fun a => H1.map_trans (autIso g).holo (autIso f).holo (autIso g).symm.mapsTo_Z
    (autIso f).symm.mapsTo_Z (autIso (f * g)).holo (autIso (f * g)).symm.mapsTo_Z a

end MarkedSurface

/-! ## 3. The Kodaira differential -/

section Kodaira

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `v ↦ j(v)` is a smooth family of almost complex structures near `v`. -/
def SmoothJ (j : E → AlmostComplexStructure E2 M) (v : E) : Prop :=
  SmoothFamilyAt (fun v => (j v).J) v

/-- **`Dj(v)δv`**, a smooth field which anticommutes with `j(v)`. -/
def KSfield (j : E → AlmostComplexStructure E2 M) {v : E} (h : SmoothJ j v) (δ : E) :
    Omega01 (j v) :=
  Omega01.mk (fun x => fderiv ℝ (fun v => (j v).J x) v δ) (h.deriv δ) fun x w => by
    have h1 : HasFDerivAt (fun v => (j v).J x) (fderiv ℝ (fun v => (j v).J x) v) v :=
      ((SmoothFamilyAt.contDiffAt h x).differentiableAt (by simp)).hasFDerivAt
    have h2 := h1.clm_comp h1
    have e : (fun v => ((j v).J x).comp ((j v).J x)) = fun _ => -ContinuousLinearMap.id ℝ E2 :=
      funext fun v => (j v).sq x
    rw [e] at h2
    have h3 := congrArg (fun L : E →L[ℝ] (E2 →L[ℝ] E2) => L δ w) (h2.unique (hasFDerivAt_const _ _))
    change (j v).J x (fderiv ℝ (fun v => (j v).J x) v δ w) +
      fderiv ℝ (fun v => (j v).J x) v δ ((j v).J x w) = 0 at h3
    exact eq_neg_of_add_eq_zero_right h3

lemma KSfield_apply (j : E → AlmostComplexStructure E2 M) {v : E} (h : SmoothJ j v) (δ : E)
    (x : M) : (KSfield j h δ).val x = fderiv ℝ (fun v => (j v).J x) v δ := rfl

/-- **The Kodaira differential** `δv ↦ [Dj(v)δv]`, `E → H¹(S, j(v), Z)` (p. 16). -/
def ks (j : E → AlmostComplexStructure E2 M) (Z : Set M) {v : E} (h : SmoothJ j v) :
    E →ₗ[ℝ] H1 (j v) Z where
  toFun δ := H1.mk (j v) Z (KSfield j h δ)
  map_add' δ δ' := by
    have : KSfield j h (δ + δ') = KSfield j h δ + KSfield j h δ' := Omega01.ext fun x w => by
      rw [Omega01.add_apply, KSfield_apply, KSfield_apply, KSfield_apply, map_add]; rfl
    rw [this]; exact map_add (imDbar (j v) Z).mkQ _ _
  map_smul' r δ := by
    have : KSfield j h (r • δ) = (r : ℂ) • KSfield j h δ := Omega01.ext fun x w => by
      rw [Omega01.smul_apply, KSfield_apply, KSfield_apply, map_smul]; simp
    rw [this]
    refine (map_smul (imDbar (j v) Z).mkQ (r : ℂ) _).trans ?_
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) r _).symm

/-- **Kodaira differentials and symmetry**: if `g : (S, j(v)) → (S', j'(τ v))` is holomorphic for all
`v` near `v₀`, with `τ` linear, then `Dj'(τ v₀)(τ δv) = Tg (Dj(v₀)δv) Tg⁻¹`. -/
theorem KSfield_push {M' : Type} [TopologicalSpace M'] [ChartedSpace E2 M']
    [IsManifold 𝓘(ℝ, E2) ∞ M'] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {j : E → AlmostComplexStructure E2 M} {j' : E' → AlmostComplexStructure E2 M'} {v₀ : E}
    (τ : E →L[ℝ] E') (h : SmoothJ j v₀) (h' : SmoothJ j' (τ v₀))
    (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M' ∞) (hg : ∀ᶠ v in 𝓝 v₀, IsHolDiffeo g (j v) (j' (τ v)))
    (δ : E) : KSfield j' h' (τ δ) = Omega01.push hg.self_of_nhds (KSfield j h δ) := by
  refine Omega01.ext fun y w => ?_
  rw [Omega01.push_apply, KSfield_apply, KSfield_apply]
  have h1 : HasFDerivAt (fun v => (j v).J (g.symm y)) _ v₀ :=
    ((SmoothFamilyAt.contDiffAt h (g.symm y)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun v => (j' v).J y) _ (τ v₀) :=
    ((SmoothFamilyAt.contDiffAt h' y).differentiableAt (by simp)).hasFDerivAt
  have h3 := (h2.comp v₀ τ.hasFDerivAt).clm_apply (hasFDerivAt_const w v₀)
  have h4 := ((dg g (g.symm y)).hasFDerivAt (x := (j v₀).J (g.symm y) (dg g.symm y w))).comp v₀
    (h1.clm_apply (hasFDerivAt_const (dg g.symm y w) v₀))
  have e : (fun v => ((fun v => (j' v).J y) ∘ τ) v w) =ᶠ[𝓝 v₀]
      (dg g (g.symm y)) ∘ fun v => (j v).J (g.symm y) (dg g.symm y w) := by
    filter_upwards [hg] with v hv
    have := hv.apply (g.symm y) (dg g.symm y w)
    rw [dg_dg_symm, g.apply_symm_apply] at this
    exact this.symm
  have h5 := (h4.congr_of_eventuallyEq e).unique h3
  have h6 := congrArg (fun L : E →L[ℝ] E2 => L δ) h5
  simpa using h6.symm

end Kodaira

/-! ## 4. Good deformations -/

/-- **Memoir Definition 2.6: a good deformation** of `α = (S, j, M, D)`. -/
structure GoodDeformation {L : Type} (α : MarkedSurface L) where
  /-- the complex vector space `E` -/
  E : Type
  [nacg : NormedAddCommGroup E]
  [ns : NormedSpace ℂ E]
  [fd : FiniteDimensional ℂ E]
  /-- the representation of `G` on `E` -/
  ρ : α.Aut →* (E →L[ℂ] E)
  /-- the representation is natural -/
  natural : ∃ e : E ≃ₗ[ℂ] α.H1, ∀ g v, e (ρ g v) = α.act g (e v)
  /-- the parameters -/
  V : Set E
  isOpen_V : IsOpen V
  zero_mem : (0 : E) ∈ V
  invariant : ∀ g, ∀ v ∈ V, ρ g v ∈ V
  /-- the family of complex structures; its values outside `V` play no role -/
  j : E → AlmostComplexStructure E2 α.X.S
  j_zero : j 0 = α.X.j
  smooth : ∀ v ∈ V, SmoothJ j v
  /-- the family is symmetric -/
  symmetric : ∀ g : α.Aut, ∀ v ∈ V, IsHolDiffeo (MarkedSurface.autIso g).φ (j v) (j (ρ g v))
  /-- the family is constant near `M ∪ |D|` -/
  constant : ∃ U, IsOpen U ∧ α.Z ⊆ U ∧ ∀ v ∈ V, ∀ x ∈ U, (j v).J x = α.X.j.J x
  /-- the family is effective -/
  effective : ∀ v (hv : v ∈ V), Bijective (ks j α.Z (smooth v hv))

attribute [instance] GoodDeformation.nacg GoodDeformation.ns GoodDeformation.fd

namespace GoodDeformation

variable {L : Type} {α : MarkedSurface L} (𝔡 : GoodDeformation α)

/-- **A good complex deformation**: the Kodaira differentials are complex linear. -/
def IsComplex : Prop := ∀ v (hv : v ∈ 𝔡.V) (δ : 𝔡.E),
  ks 𝔡.j α.Z (𝔡.smooth v hv) (I • δ) = I • ks 𝔡.j α.Z (𝔡.smooth v hv) δ

/-- The stronger property of Proposition 2.7: `Dj(v)(i δv) = j(v) ∘ Dj(v)δv`. -/
def IsStronglyComplex : Prop := ∀ v (hv : v ∈ 𝔡.V) (δ : 𝔡.E),
  KSfield 𝔡.j (𝔡.smooth v hv) (I • δ) = I • KSfield 𝔡.j (𝔡.smooth v hv) δ

lemma IsStronglyComplex.isComplex {𝔡 : GoodDeformation α} (h : 𝔡.IsStronglyComplex) :
    𝔡.IsComplex := fun v hv δ => by
  refine (congrArg (H1.mk _ _) (h v hv δ)).trans ?_
  exact map_smul (imDbar (𝔡.j v) α.Z).mkQ I _

/-- **`[Dj(g ∗ v)(g ∗ δv)] = [Tg (Dj(v)δv) Tg⁻¹]`** (p. 16), already on the level of fields. -/
theorem ks_act (g : α.Aut) {v : 𝔡.E} (hv : v ∈ 𝔡.V) (δ : 𝔡.E) :
    ks 𝔡.j α.Z (𝔡.smooth _ (𝔡.invariant g v hv)) (𝔡.ρ g δ) =
      H1.map (𝔡.symmetric g v hv) (MarkedSurface.autIso g).symm.mapsTo_Z (ks 𝔡.j α.Z (𝔡.smooth v hv) δ) :=
  congrArg (H1.mk _ _) (KSfield_push ((𝔡.ρ g).restrictScalars ℝ) (𝔡.smooth v hv)
    (𝔡.smooth _ (𝔡.invariant g v hv)) (MarkedSurface.autIso g).φ
    (eventually_of_mem (𝔡.isOpen_V.mem_nhds hv) fun w hw => 𝔡.symmetric g w hw) δ)

/-- The family over a smaller invariant neighbourhood of `0`. -/
def restrict (V' : Set 𝔡.E) (ho : IsOpen V') (h0 : (0 : 𝔡.E) ∈ V') (hV : V' ⊆ 𝔡.V)
    (hi : ∀ g, ∀ v ∈ V', 𝔡.ρ g v ∈ V') : GoodDeformation α where
  E := 𝔡.E
  ρ := 𝔡.ρ
  natural := 𝔡.natural
  V := V'
  isOpen_V := ho
  zero_mem := h0
  invariant := hi
  j := 𝔡.j
  j_zero := 𝔡.j_zero
  smooth v hv := 𝔡.smooth v (hV hv)
  symmetric g v hv := 𝔡.symmetric g v (hV hv)
  constant := by
    obtain ⟨U, h1, h2, h3⟩ := 𝔡.constant
    exact ⟨U, h1, h2, fun v hv => h3 v (hV hv)⟩
  effective v hv := 𝔡.effective v (hV hv)

include 𝔡 in
/-- `H¹(α)`, isomorphic to `E`, is finite-dimensional. -/
lemma finite_H1 : FiniteDimensional ℂ α.H1 := by
  obtain ⟨e, -⟩ := 𝔡.natural
  exact e.finiteDimensional

end GoodDeformation

/-- **If `H¹(α) = 0`, the constant family over `E = 0` is a good complex deformation.** -/
theorem goodDeformation_of_subsingleton {L : Type} (α : MarkedSurface L)
    (h : Subsingleton α.H1) : ∃ 𝔡 : GoodDeformation α, 𝔡.IsStronglyComplex := by
  have hs : ∀ v : PUnit.{1}, SmoothJ (fun _ : PUnit.{1} => α.X.j) v := fun v =>
    smoothFamilyAt_const (smoothField_J α.X.j) v
  refine ⟨{
    E := PUnit
    ρ := 1
    natural := ⟨{ toFun := fun _ => 0, map_add' := fun _ _ => (add_zero _).symm,
                  map_smul' := fun _ _ => (smul_zero _).symm, invFun := fun _ => 0,
                  left_inv := fun _ => rfl, right_inv := fun _ => Subsingleton.elim _ _ },
      fun _ _ => Subsingleton.elim _ _⟩
    V := univ
    isOpen_V := isOpen_univ
    zero_mem := mem_univ _
    invariant := fun _ _ _ => mem_univ _
    j := fun _ => α.X.j
    j_zero := rfl
    smooth := fun v _ => hs v
    symmetric := fun g _ _ => (MarkedSurface.autIso g).holo
    constant := ⟨univ, isOpen_univ, subset_univ _, fun _ _ _ _ => rfl⟩
    effective := fun v _ => ⟨fun _ _ _ => rfl, fun y => ⟨0, Subsingleton.elim (α := α.H1) _ _⟩⟩ },
    fun v hv δ => Omega01.ext fun x w => ?_⟩
  rw [Omega01.smul_apply]
  have e : fderiv ℝ (fun _ : PUnit.{1} => α.X.j.J x) v = 0 := fderiv_const_apply _
  change fderiv ℝ (fun _ : PUnit.{1} => α.X.j.J x) v (I • δ) w =
    I.re • fderiv ℝ (fun _ : PUnit.{1} => α.X.j.J x) v δ w +
      I.im • α.X.j.J x (fderiv ℝ (fun _ : PUnit.{1} => α.X.j.J x) v δ w)
  rw [e]
  simp

end GWMemoir.General
