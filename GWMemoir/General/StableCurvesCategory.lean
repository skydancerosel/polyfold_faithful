import GWMemoir.General.DomainFamilyOpen
import GWMemoir.General.UniversalFamilies
import GWMemoir.General.DeligneMumford
import GWMemoir.SaCoreShrink
import GWMemoir.Evaluation

/-!
# Uniformizing families of stable noded Riemann surfaces as uniformizers

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Definition 2.12, Theorems 2.13–2.16;
J. Fish, H. Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Definitions 17.1.1, 17.1.3, 19.1.3.

The marked points carry labels in a set `L`; for `L = Fin m` with one point for every label they are ordered.  The
gluing profile `κ` is arbitrary; for the space `M̄_{g,m}` in Theorem 1.8 it is the logarithmic one.

* **`stableCurves L`**: the category of stable noded Riemann surfaces and their isomorphisms.  Its objects are taken
  with names, as for the stable maps, so that a uniformizer can be injective on objects.
* `stableCurves_π_eq_iff`, **`stableCurvesOrbitEquiv`**: its orbit space is the set `Moduli L` of isomorphism classes.
* **`IsUniversalFamily κ F`**: a uniformizing family with the universal property (Theorems 2.13 and 2.19);
  `HasUniversalFamilies`: their existence.
* `LocalFamily.curvePolyfold`: the parameter set `O ⊆ N × E`, an open subset of a finite-dimensional space, as an
  M-polyfold; **`IsUniformizing.uniformizer`**: the family `(a, v) ↦ α_{(a, v)}` with the action of the automorphism
  group as a uniformizer.
* `IsUniformizing.curveTrans`: an isomorphism `α_o → α'_{o'}` as a transition; `exists_curveTrans`: every transition is of
  this form.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure NodalSurface

variable {L : Type}

/-! ## 1. The category -/

variable (L) in
/-- **The names of the objects**: `none`, or a parameter of a family. -/
abbrev StableCurveName : Type 1 := Option (Σ (α : MarkedSurface L) (F : LocalFamily α), F.Param)

variable (L) in
/-- The objects: stable noded surfaces with names. -/
abbrev StableCurveObj : Type 1 := StableSurface L × StableCurveName L

variable (L) in
/-- The morphisms: isomorphisms between stable noded surfaces with names. -/
abbrev StableCurveMor : Type 1 :=
  Σ a b : StableCurveObj L, MarkedSurface.Iso a.1.surf b.1.surf

/-- The composition of two morphisms (with the value `φ` if they are not composable). -/
def stableCurveComp (φ ψ : StableCurveMor L) : StableCurveMor L := by
  classical
  exact if h : φ.1 = ψ.2.1 then ⟨ψ.1, φ.2.1, ψ.2.2.trans (h ▸ φ.2.2)⟩ else φ

/-- The composition of isomorphisms. -/
lemma stableCurveComp_mk {a b c : StableCurveObj L} (g : MarkedSurface.Iso b.1.surf c.1.surf)
    (f : MarkedSurface.Iso a.1.surf b.1.surf) :
    stableCurveComp (⟨b, c, g⟩ : StableCurveMor L) ⟨a, b, f⟩ = ⟨a, c, f.trans g⟩ := by
  unfold stableCurveComp
  rw [dif_pos rfl]

variable (L) in
/-- The groupoid of stable noded surfaces with names. -/
def stableCurvesGroupoid : GroupoidStr (StableCurveObj L) (StableCurveMor L) where
  src φ := φ.1
  tgt φ := φ.2.1
  comp := stableCurveComp
  unit x := ⟨x, x, MarkedSurface.Iso.refl _⟩
  inv φ := ⟨φ.2.1, φ.1, φ.2.2.symm⟩
  src_comp := by
    rintro ⟨a, b, f⟩ ⟨a', b', f'⟩ (h : a = b')
    subst h; rw [stableCurveComp_mk]
  tgt_comp := by
    rintro ⟨a, b, f⟩ ⟨a', b', f'⟩ (h : a = b')
    subst h; rw [stableCurveComp_mk]
  comp_assoc := by
    rintro ⟨a, b, f⟩ ⟨a', b', f'⟩ ⟨a'', b'', f''⟩ (h : a = b') (h' : a' = b'')
    subst h; subst h'
    rw [stableCurveComp_mk, stableCurveComp_mk, stableCurveComp_mk, stableCurveComp_mk]
    rfl
  src_unit _ := rfl
  tgt_unit _ := rfl
  comp_unit := by
    rintro ⟨a, b, f⟩
    exact stableCurveComp_mk _ _
  unit_comp := by
    rintro ⟨a, b, f⟩
    exact stableCurveComp_mk _ _
  src_inv _ := rfl
  tgt_inv _ := rfl
  comp_inv := by
    rintro ⟨a, b, f⟩
    exact (stableCurveComp_mk _ _).trans (congrArg (fun g => (⟨b, b, g⟩ : StableCurveMor L))
      (MarkedSurface.Iso.ext fun x => f.apply_symm_apply x))
  inv_comp := by
    rintro ⟨a, b, f⟩
    exact (stableCurveComp_mk _ _).trans (congrArg (fun g => (⟨a, a, g⟩ : StableCurveMor L))
      (MarkedSurface.Iso.ext fun x => f.symm_apply_apply x))

/-- There are finitely many isomorphisms between stable surfaces. -/
theorem finite_iso_of_stable {α β : MarkedSurface L} (h : α.IsStable) : Finite (MarkedSurface.Iso α β) := by
  have : Finite α.Aut := h
  rcases isEmpty_or_nonempty (MarkedSurface.Iso α β) with h0 | ⟨⟨f⟩⟩
  · infer_instance
  · refine Finite.of_injective (fun g : MarkedSurface.Iso α β => (g.trans f.symm).aut) fun g g' hg => ?_
    refine MarkedSurface.Iso.ext fun x => ?_
    have h1 := congrArg (fun u : α.Aut => f.φ (u.1.φ x)) hg
    change f.φ (f.symm.φ (g.φ x)) = f.φ (f.symm.φ (g'.φ x)) at h1
    rwa [f.apply_symm_apply, f.apply_symm_apply] at h1

variable (L) in
/-- **The category of stable noded Riemann surfaces** with marked points labelled by `L`. -/
def stableCurves : GroupoidalCategory.{1} where
  Obj := StableCurveObj L
  Mor := StableCurveMor L
  toGroupoidStr := stableCurvesGroupoid L
  finite_mor a b := by
    have := finite_iso_of_stable (β := b.1.surf) a.1.stable
    refine (finite_range fun f : MarkedSurface.Iso a.1.surf b.1.surf => (⟨a, b, f⟩ : StableCurveMor L)).subset ?_
    rintro ⟨a', b', f⟩ ⟨h1, h2⟩
    obtain rfl : a' = a := h1
    obtain rfl : b' = b := h2
    exact ⟨f, rfl⟩

/-- The morphism of an isomorphism. -/
def stableCurveMor {a b : StableCurveObj L} (f : MarkedSurface.Iso a.1.surf b.1.surf) : (stableCurves L).Mor :=
  (⟨a, b, f⟩ : StableCurveMor L)

lemma stableCurveMor_eq {a b b' : StableCurveObj L} {f : MarkedSurface.Iso a.1.surf b.1.surf}
    {f' : MarkedSurface.Iso a.1.surf b'.1.surf} (h : b = b')
    (hf : ∀ x, HEq (f.φ x) (f'.φ x)) : stableCurveMor f = stableCurveMor f' := by
  subst h
  exact congrArg _ (MarkedSurface.Iso.ext fun x => eq_of_heq (hf x))

theorem stableCurves_isomorphic_iff (a b : (stableCurves L).Obj) :
    (stableCurves L).toGroupoidStr.Isomorphic a b ↔ Nonempty (MarkedSurface.Iso a.1.surf b.1.surf) := by
  constructor
  · rintro ⟨φ, rfl, rfl⟩
    exact ⟨φ.2.2⟩
  · rintro ⟨f⟩
    exact ⟨stableCurveMor f, rfl, rfl⟩

theorem stableCurves_π_eq_iff (a b : (stableCurves L).Obj) :
    (stableCurves L).π a = (stableCurves L).π b ↔ Nonempty (MarkedSurface.Iso a.1.surf b.1.surf) :=
  ((stableCurves L).π_eq_π_iff).trans (stableCurves_isomorphic_iff a b)

variable (L) in
/-- **The orbit space is the set of isomorphism classes** of stable noded Riemann surfaces. -/
def stableCurvesOrbitEquiv : (stableCurves L).OrbitSpace ≃ Moduli L where
  toFun := Quotient.lift (fun a : StableCurveObj L => (Quotient.mk _ a.1 : Moduli L)) fun a b h =>
    Quotient.sound ((stableCurves_isomorphic_iff a b).1 h)
  invFun := Quotient.lift (fun α : StableSurface L => (stableCurves L).π (α, none)) fun _ _ h =>
    (stableCurves_π_eq_iff _ _).2 h
  left_inv z := Quotient.inductionOn z fun _ => (stableCurves_π_eq_iff _ _).2 ⟨MarkedSurface.Iso.refl _⟩
  right_inv z := Quotient.inductionOn z fun _ => rfl

lemma stableCurvesOrbitEquiv_π (a : (stableCurves L).Obj) :
    stableCurvesOrbitEquiv L ((stableCurves L).π a) = Moduli.mk a.1.surf a.1.adm a.1.stable := rfl

/-! ## 2. The parameter set of a family -/

namespace LocalFamily

variable {α : MarkedSurface L} (F : LocalFamily α)

/-- The parameter set `O ⊆ N × E` is an sc-smooth retract: it is open in a finite-dimensional space. -/
theorem isScRetract_O : IsScRetract (ScBanach.const F.Param) univ F.O :=
  IsRelOpenInQuadrant.isScRetract ⟨isPartialQuadrant_univ _, F.O, F.isOpen_O, (inter_univ _).symm⟩

/-- **The parameter set `O` as an M-polyfold**, a manifold with one chart. -/
abbrev curvePolyfold : MPolyfold (ULift.{1} F.O) := saUPolyR F.isScRetract_O 0

/-- The automorphism group in the universe of the category. -/
def CurveGrp (_ : LocalFamily α) : Type 1 := ULift.{1} α.Aut

instance : Group F.CurveGrp := inferInstanceAs (Group (ULift.{1} α.Aut))
instance : TopologicalSpace F.CurveGrp := ⊥
instance : DiscreteTopology F.CurveGrp := ⟨rfl⟩

/-- The action `g ∗ (a, v)`. -/
instance : MulAction F.CurveGrp (ULift.{1} F.O) where
  smul g x := ULift.up (g.down • x.down)
  one_smul x := ULift.ext _ _ (one_smul α.Aut x.down)
  mul_smul f g x := ULift.ext _ _ (mul_smul f.down g.down x.down)

lemma curve_smul_down (g : F.CurveGrp) (x : ULift.{1} F.O) : (g • x).down = g.down • x.down := rfl

/-- A map between parameter sets which is given by a `C^∞` map near every point is sc-smooth. -/
theorem isScSmoothOn_curvePolyfold {β : MarkedSurface L} {F' : LocalFamily β} {μ : F.O → F'.O} {V : Set F.O}
    (hV : IsOpen V) {m : F.Param → F'.Param} (hm : ContDiffOn ℝ ∞ m ((Subtype.val : F.O → F.Param) '' V))
    (h : ∀ o ∈ V, (μ o).1 = m o.1) :
    F.curvePolyfold.IsScSmoothOn F'.curvePolyfold (fun x => ULift.up (μ x.down)) (ULift.down ⁻¹' V) := by
  have hO : IsOpen ((Subtype.val : F.O → F.Param) '' V) := F.isOpen_O.isOpenMap_subtype_val _ hV
  have hD : IsScDomain (ScBanach.const F.Param) ((Subtype.val : F.O → F.Param) '' V) :=
    (show IsRelOpenInQuadrant (ScBanach.const F.Param) univ _ from
      ⟨isPartialQuadrant_univ _, _, hO, (inter_univ _).symm⟩).isScDomain
  exact saC_isScSmoothOn_retract F.isScRetract_O 0 F'.isScRetract_O 0 (hV.preimage continuous_uliftDown) hD
    (IsScSmooth.of_contDiffOn_finiteDimensional (V := F'.Param) hD hm) (fun x hx => ⟨x.down, hx, rfl⟩)
    fun x hx => h _ hx

/-- **The automorphism group acts by smooth maps.** -/
theorem curve_smooth_smul (g : F.CurveGrp) :
    F.curvePolyfold.IsScSmoothMap F.curvePolyfold fun x => g • x := by
  have h := F.isScSmoothOn_curvePolyfold (F' := F) (μ := fun o => g.down • o) isOpen_univ
    (m := F.act g.down) (F.contDiff_act g.down).contDiffOn fun _ _ => rfl
  exact h

end LocalFamily

/-! ## 3. The uniformizer -/

/-- **A uniformizing family with the universal property** (Definition 2.12, Theorems 2.13 and 2.19), with plumbing constants
smaller than `1/4`. -/
structure IsUniversalFamily (κ : GluingProfile) {α : MarkedSurface L} (F : LocalFamily α) : Prop
    extends IsUniformizing κ F where
  short : F.Short κ
  universal : ShortUniversalProperty κ F

variable (L) in
/-- **Every stable surface is the centre of a uniformizing family with the universal property** (Theorems 2.13 and 2.19). -/
def HasUniversalFamilies (κ : GluingProfile) : Prop :=
  ∀ α : MarkedSurface L, α.Admissible → α.IsStable → ∃ F : LocalFamily α, IsUniversalFamily κ F

/-- Theorem 2.19 for short uniformizing families. -/
theorem IsUniformizing.isUniversalFamily {κ : GluingProfile} {α : MarkedSurface L} {F : LocalFamily α} (h : IsUniformizing κ F)
    (hs : F.Short κ) : IsUniversalFamily κ F := ⟨h, hs, shortUniversalProperty_of_isUniformizing h hs⟩

/-- **The existence of the families** from Theorem 2.13 for the strongly complex deformations of Proposition 2.7. -/
theorem hasUniversalFamilies_of_strongly {κ : GluingProfile} (h27 : Prop_2_7 L)
    (h213 : ∀ α : MarkedSurface L, α.Admissible → α.IsStable → ∀ G : GluingData α, G.𝔡.IsStronglyComplex →
      ∃ F : LocalFamily α, F.toGluingData = G ∧ F.Short κ ∧ IsUniformizing κ F) : HasUniversalFamilies L κ := by
  intro α hα hst
  obtain ⟨𝔡, h𝔡⟩ := h27 α hα hst
  obtain ⟨G, hG, -⟩ := exists_gluingData hα hst 𝔡 isOpen_univ (subset_univ _)
  obtain ⟨F, -, hs, hF⟩ := h213 α hα hst G (by rw [hG]; exact h𝔡)
  exact ⟨F, hF.isUniversalFamily hs⟩

namespace IsUniformizing

variable {κ : GluingProfile} {α β : MarkedSurface L} {F : LocalFamily α} (h : IsUniformizing κ F)

/-- The member `α_{(a, v)}` as an object of the category, with its name. -/
def curveObj (o : F.O) : (stableCurves L).Obj :=
  (⟨F.surf κ o, F.admissible h.adm κ o, h.stable o⟩, some ⟨α, F, o.1⟩)

lemma curveObj_injective : Injective h.curveObj := fun o o' e => by
  have h1 := Option.some.inj (congrArg Prod.snd e)
  rw [Sigma.mk.injEq] at h1
  have h2 := eq_of_heq h1.2
  rw [Sigma.mk.injEq] at h2
  exact Subtype.ext (eq_of_heq h2.2)

/-- The morphism of an isomorphism `α_o → α'_{o'}`. -/
def curveMor {F' : LocalFamily β} (h' : IsUniformizing κ F') {o : F.O} {o' : F'.O}
    (φ : MarkedSurface.Iso (F.surf κ o) (F'.surf κ o')) : (stableCurves L).Mor :=
  stableCurveMor (a := h.curveObj o) (b := h'.curveObj o') φ

/-- Isomorphisms onto the same member, given by the same map of `S`. -/
lemma curveMor_congr {F' : LocalFamily β} (h' : IsUniformizing κ F') {o : F.O} {o₁ o₂ : F'.O}
    {φ₁ : MarkedSurface.Iso (F.surf κ o) (F'.surf κ o₁)} {φ₂ : MarkedSurface.Iso (F.surf κ o) (F'.surf κ o₂)}
    (e : o₁ = o₂) (G : α.X.S → β.X.S)
    (h₁ : ∀ p ∈ F.𝒟.dom (F.c κ o), φ₁.φ (F.𝒟.proj (F.c κ o) p) = F'.𝒟.proj (F'.c κ o₁) (G p))
    (h₂ : ∀ p ∈ F.𝒟.dom (F.c κ o), φ₂.φ (F.𝒟.proj (F.c κ o) p) = F'.𝒟.proj (F'.c κ o₂) (G p)) :
    h.curveMor h' φ₁ = h.curveMor h' φ₂ := by
  subst e
  have e : φ₁ = φ₂ := MarkedSurface.Iso.ext fun ζ => by
    obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := F.𝒟.plumb (F.c κ o)) ζ
    exact (h₁ p hp).trans (h₂ p hp).symm
  rw [e]

/-- The maps of equal morphisms. -/
lemma eq_of_curveMor_eq {F' : LocalFamily β} (h' : IsUniformizing κ F') {o : F.O} {o' : F'.O}
    {φ₁ φ₂ : MarkedSurface.Iso (F.surf κ o) (F'.surf κ o')} (e : h.curveMor h' φ₁ = h.curveMor h' φ₂) :
    φ₁ = φ₂ := by
  have h1 := (Sigma.mk.inj_iff (β := fun a : StableCurveObj L => Σ b : StableCurveObj L,
    MarkedSurface.Iso a.1.surf b.1.surf)).1 e
  exact eq_of_heq ((Sigma.mk.inj_iff (β := fun b : StableCurveObj L =>
    MarkedSurface.Iso (h.curveObj o).1.surf b.1.surf)).1 (eq_of_heq h1.2)).2

/-- Elements `g`, `g'` of the group with `g ∗ o = g' ∗ o` and `g_a = g'_a` are equal. -/
lemma eq_of_canon_eq {g g' : α.Aut} {o : F.O} (e : g • o = g' • o)
    (he : h.curveMor h (F.canon κ g o) = h.curveMor h (F.canon κ g' o)) : g = g' := by
  have hdom : ∀ c : PlumbingPar α.X, ∀ q, q ∉ F.𝒟.union → q ∈ F.𝒟.dom c := fun c q hq =>
    mem_dom_of_not_mem fun x hx => hq (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
  have hoff : ∀ (g : α.Aut) (p : α.X.S), p ∉ F.𝒟.union → g.1.φ p ∉ F.𝒟.union := fun g p hp h' => hp (by
    rw [← F.mapsDisks g] at h'
    exact (g.1.φ.injective.mem_set_image).1 h')
  -- `g p = g' p` off the discs
  have key : ∀ p, p ∉ F.𝒟.union → g.1.φ p = g'.1.φ p := fun p hp => by
    have h0 : ∀ (o₁ o₂ : F.O) (e : o₁ = o₂) (φ₁ : MarkedSurface.Iso (F.surf κ o) (F.surf κ o₁))
        (φ₂ : MarkedSurface.Iso (F.surf κ o) (F.surf κ o₂)), h.curveMor h φ₁ = h.curveMor h φ₂ →
        ∀ ζ, ∀ q ∈ F.𝒟.dom (F.c κ o₁), φ₁.φ ζ = F.𝒟.proj (F.c κ o₁) q →
          φ₂.φ ζ = F.𝒟.proj (F.c κ o₂) q := by
      rintro o₁ _ rfl φ₁ φ₂ he ζ q - hq
      rw [← h.eq_of_curveMor_eq h he]; exact hq
    have h1 := h0 _ _ e _ _ he (F.𝒟.proj (F.c κ o) p) (g.1.φ p) (hdom _ _ (hoff g p hp))
      (F.canon_proj κ g o (hdom _ _ hp))
    have h2 := h1.symm.trans (F.canon_proj κ g' o (hdom _ _ hp))
    rcases (proj_eq_iff (hdom _ _ (hoff g p hp)) (hdom _ _ (hoff g' p hp))).1 h2 with h3 | ⟨x, h3⟩
    · exact h3
    · exact absurd (mem_union.2 ⟨x, disk_subset_cdisk _ _ h3.2.1⟩) (hoff g p hp)
  have h1 : g'⁻¹ * g = 1 := Subtype.ext (NodalSurface.Iso.ext
    (aut_eq_one F.𝒟 (g'⁻¹ * g).1 (F.mapsDisks (g'⁻¹ * g)) fun p hp => by
      change g'.1.symm.φ (g.1.φ p) = p
      rw [key p hp]; exact g'.1.symm_apply_apply p))
  exact (inv_mul_eq_one.1 h1).symm

lemma curveMor_comp {γ : MarkedSurface L} {F' : LocalFamily β} {F'' : LocalFamily γ} (h' : IsUniformizing κ F')
    (h'' : IsUniformizing κ F'') {o : F.O} {o' : F'.O} {o'' : F''.O}
    (φ : MarkedSurface.Iso (F.surf κ o) (F'.surf κ o')) (φ' : MarkedSurface.Iso (F'.surf κ o') (F''.surf κ o'')) :
    (stableCurves L).toGroupoidStr.comp (h'.curveMor h'' φ') (h.curveMor h' φ) = h.curveMor h'' (φ.trans φ') :=
  stableCurveComp_mk _ _

/-- **The functor `G ⋉ O → C`**, `o ↦ α_o`, `(g, o) ↦ g_a`. -/
def curveFunctor : GroupoidFunctor (GroupoidStr.translation F.CurveGrp (ULift.{1} F.O))
    (stableCurves L).toGroupoidStr where
  obj x := h.curveObj x.down
  mor p := h.curveMor h (F.canon κ p.1.down p.2.down)
  src_mor _ := rfl
  tgt_mor _ := rfl
  mor_comp := by
    rintro ⟨g, x⟩ ⟨k, y⟩ (e : x = k • y)
    subst e
    refine Eq.trans ?_ (h.curveMor_comp h h (F.canon κ k.down y.down) (F.canon κ g.down (k.down • y.down))).symm
    refine h.curveMor_congr h (mul_smul g.down k.down y.down) (fun p => (g.down * k.down).1.φ p)
      (fun p hp => F.canon_proj κ (g.down * k.down) y.down hp) fun p hp => ?_
    exact (congrArg (F.canon κ g.down (k.down • y.down)).φ (F.canon_proj κ k.down y.down hp)).trans
      (F.canon_proj κ g.down (k.down • y.down) (((F.transports κ k.down y.down).mem_dom_iff (F.mapsDisks k.down) p).2 hp))
  mor_unit x := h.curveMor_congr h (φ₂ := MarkedSurface.Iso.refl _) (one_smul _ x.down) (fun p => p)
    (fun p hp => F.canon_proj κ 1 x.down hp) fun _ _ => rfl

/-- **The family `(a, v) ↦ α_{(a, v)}` as a uniformizer** (Definition 2.12, Theorem 2.13). -/
def uniformizer : (stableCurves L).Uniformizer :=
  have : Finite F.CurveGrp := by
    have : Finite α.Aut := h.stable_center
    exact inferInstanceAs (Finite (ULift.{1} α.Aut))
  { O := ULift.{1} F.O
    P := F.curvePolyfold
    G := F.CurveGrp
    smooth_smul := F.curve_smooth_smul
    functor := h.curveFunctor
    injective_obj := fun x x' e => ULift.ext _ _ (h.curveObj_injective e)
    full := by
      refine (GroupoidFunctor.full_iff _).2 fun x x' φ hs ht => ?_
      obtain ⟨a, b, f⟩ := φ
      obtain rfl : a = h.curveObj x.down := hs
      obtain rfl : b = h.curveObj x'.down := ht
      obtain ⟨g, e, hg⟩ := h.iso x.down x'.down f
      exact ⟨(ULift.up g, x), rfl, ULift.ext _ _ e.symm, h.curveMor_congr h e.symm (fun p => g.1.φ p)
        (fun p hp => F.canon_proj κ g x.down hp) hg⟩
    faithful := by
      refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs ht he => ?_
      obtain ⟨g, x⟩ := p
      obtain ⟨g', x'⟩ := p'
      obtain rfl : x = x' := hs
      refine Prod.ext (ULift.ext _ _ ?_) rfl
      exact h.eq_of_canon_eq (congrArg ULift.down ht) he }

lemma uniformizer_obj (x : ULift.{1} F.O) : h.uniformizer.obj x = h.curveObj x.down := rfl

/-- It is a uniformizer at each of its objects. -/
lemma uniformizer_isAt (x : ULift.{1} F.O) : h.uniformizer.IsAt (h.curveObj x.down) := ⟨x, rfl⟩

lemma orbitEquiv_uniformizer (x : ULift.{1} F.O) :
    stableCurvesOrbitEquiv L ((stableCurves L).π (h.uniformizer.obj x)) = F.cls κ h.adm h.stable x.down := rfl

/-! ## 4. Transitions -/

/-- **An isomorphism `φ : α_o → α'_{o'}` as a transition** `(o, φ, o')` between the uniformizers. -/
def curveTrans {F' : LocalFamily β} (h' : IsUniformizing κ F') {o : F.O} {o' : F'.O}
    (φ : MarkedSurface.Iso (F.surf κ o) (F'.surf κ o')) : h.uniformizer.Trans h'.uniformizer :=
  ⟨(ULift.up o : ULift.{1} F.O), h.curveMor h' φ, (ULift.up o' : ULift.{1} F'.O), rfl, rfl⟩

/-- **Every transition is given by an isomorphism.** -/
theorem exists_curveTrans {F' : LocalFamily β} (h' : IsUniformizing κ F')
    (a : h.uniformizer.Trans h'.uniformizer) : ∃ (o : F.O) (o' : F'.O)
      (φ : MarkedSurface.Iso (F.surf κ o) (F'.surf κ o')), a = h.curveTrans h' φ := by
  obtain ⟨x, ⟨a, b, f⟩, x', hs, ht⟩ := a
  obtain rfl : a = h.curveObj (ULift.down (show ULift.{1} F.O from x)) := hs
  obtain rfl : b = h'.curveObj (ULift.down (show ULift.{1} F'.O from x')) := ht
  exact ⟨_, _, f, rfl⟩

lemma curveTrans_congr {F' : LocalFamily β} (h' : IsUniformizing κ F') {o : F.O} {o₁ o₂ : F'.O}
    {φ₁ : MarkedSurface.Iso (F.surf κ o) (F'.surf κ o₁)} {φ₂ : MarkedSurface.Iso (F.surf κ o) (F'.surf κ o₂)}
    (e : o₁ = o₂) (hφ : h.curveMor h' φ₁ = h.curveMor h' φ₂) : h.curveTrans h' φ₁ = h.curveTrans h' φ₂ :=
  GroupoidStr.TransitionSet.ext rfl hφ (congrArg ULift.up e)

/-- Transitions with the same targets, whose maps are the same on the images of the points of `S'`. -/
lemma curveMor_eq_of_proj {F' : LocalFamily β} (h' : IsUniformizing κ F') {o : F.O} {o₁ o₂ : F'.O}
    {φ₁ : MarkedSurface.Iso (F.surf κ o) (F'.surf κ o₁)} {φ₂ : MarkedSurface.Iso (F.surf κ o) (F'.surf κ o₂)}
    (e : o₁ = o₂) (hφ : ∀ ζ, ∀ q ∈ F'.𝒟.dom (F'.c κ o₁), φ₁.φ ζ = F'.𝒟.proj (F'.c κ o₁) q →
      φ₂.φ ζ = F'.𝒟.proj (F'.c κ o₂) q) : h.curveMor h' φ₁ = h.curveMor h' φ₂ := by
  subst e
  have e : φ₁ = φ₂ := MarkedSurface.Iso.ext fun ζ => by
    obtain ⟨q, hq, e⟩ := GluingRel.exists_rep (G := F'.𝒟.plumb (F'.c κ o₁)) (φ₁.φ ζ)
    exact e.symm.trans (hφ ζ q hq e.symm).symm
  rw [e]

lemma proj_of_curveMor_eq {F' : LocalFamily β} (h' : IsUniformizing κ F') {o : F.O} {o₁ o₂ : F'.O}
    {φ₁ : MarkedSurface.Iso (F.surf κ o) (F'.surf κ o₁)} {φ₂ : MarkedSurface.Iso (F.surf κ o) (F'.surf κ o₂)}
    (e : o₁ = o₂) (hφ : h.curveMor h' φ₁ = h.curveMor h' φ₂) {ζ} {q : β.X.S}
    (hq : φ₁.φ ζ = F'.𝒟.proj (F'.c κ o₁) q) : φ₂.φ ζ = F'.𝒟.proj (F'.c κ o₂) q := by
  subst e
  rw [← h.eq_of_curveMor_eq h' hφ]; exact hq

end IsUniformizing

end GWMemoir.General
