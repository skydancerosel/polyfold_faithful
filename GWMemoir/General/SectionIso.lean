import GWMemoir.General.SectionSpaceDense
import GWMemoir.General.FiniteAutHolomorphic

/-!
# The section space does not depend on the atlas; the action of the automorphisms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 66: "any such construction
will lead to an equivalent norm", and Definition 3.11: the automorphisms `g` of a stable map act on
the sections by `η' ∘ g = η`.

Both statements are cases of one: an isomorphism `g : S → S'` of nodal surfaces with `u' ∘ g = u`
induces an sc-isomorphism `H^{3,δ₀}_c(S, u^*TQ) → H^{3,δ₀}_c(S', u'^*TQ)`, `η ↦ η ∘ g⁻¹`, whatever
the atlases used to define the two spaces.

* `PtClass.comp_iso`, `MapClass.comp_iso`, `SecClass.comp_iso`: the classes `(k, δ)` are preserved
  by isomorphisms of nodal surfaces.
* `scIsoOfInverse`: two sc-operators which are inverse to each other on level `0` are inverse on
  every level.
* **`HolAtlas.isoOp`**: the sc-isomorphism `η ↦ η ∘ g⁻¹`; `HolAtlas.isRep_isoOp`,
  `HolAtlas.isoOp_unique`; `HolAtlas.isoOp_trans`, `HolAtlas.isoOp_refl`: it is an action.
* **`HolAtlas.atlasIso`**: the spaces of two atlases along the same `u` are sc-isomorphic, the
  isomorphism maps the representatives of `η` to the representatives of `η`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open Complex (I)

noncomputable section

namespace GWMemoir.General

/-! ## 1. Isomorphisms of nodal surfaces -/

section IsoClass

variable {m : ℕ} {X X' : NodalSurface m}

/-- The nodal points are preserved. -/
lemma isoMap_mem_nodalPts_iff (g : X.Iso X') {y : X.S} : g.φ y ∈ nodalPts X' ↔ y ∈ nodalPts X := by
  constructor
  · rintro ⟨p, hp, hy⟩
    rw [← g.nodes] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨z, hz, hzy⟩ := Sym2.mem_map.1 hy
    exact ⟨q, hq, g.φ.injective hzy ▸ hz⟩
  · rintro ⟨p, hp, hy⟩
    exact ⟨Sym2.map g.φ p, g.nodes ▸ mem_image_of_mem _ hp, Sym2.mem_map.2 ⟨y, hy, rfl⟩⟩

/-- Nodal pairs are mapped to nodal pairs. -/
lemma isoMap_mem_nodes (g : X.Iso X') {x y : X.S} (h : s(x, y) ∈ X.nodes) :
    s(g.φ x, g.φ y) ∈ X'.nodes := by
  rw [← g.nodes]; exact ⟨_, h, rfl⟩

/-- **A holomorphic chart composed with an isomorphism is a holomorphic chart.** -/
theorem holChart_comp_iso (f : X.Iso X') {ψ : OpenPartialHomeomorph X'.S ℂ}
    (hψ : P1soHolChart X' ψ) :
    P1soHolChart X (f.φ.toHomeomorph.toOpenPartialHomeomorph.trans ψ) := by
  have hsrc : ∀ y, y ∈ (f.φ.toHomeomorph.toOpenPartialHomeomorph.trans ψ).source ↔
      f.φ y ∈ ψ.source := fun y => by
    rw [OpenPartialHomeomorph.trans_source]
    simp
  have htgt : ∀ z, z ∈ (f.φ.toHomeomorph.toOpenPartialHomeomorph.trans ψ).target ↔
      z ∈ ψ.target := fun z => by
    rw [OpenPartialHomeomorph.trans_target]
    simp
  refine ⟨fun y hy => ?_, fun z hz => ?_, fun y hy v => ?_⟩
  · exact (hψ.smooth _ ((hsrc y).1 hy)).comp y (f.φ.contMDiff y)
  · exact (f.φ.symm.contMDiff _).comp z (hψ.smooth_symm z ((htgt z).1 hz))
  · have hy' := (hsrc y).1 hy
    have hc : ∀ w : E2, X.areaMD (f.φ.toHomeomorph.toOpenPartialHomeomorph.trans ψ) y w =
        X'.areaMD ψ (f.φ y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ y : E2 →L[ℝ] E2) w) := fun w => by
      have h1 := mfderiv_comp y (hψ.mdiff hy') (f.φ.contMDiff.mdifferentiable (by simp) y)
      exact congrArg (fun T : E2 →L[ℝ] ℂ => T w) h1
    have hj : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ y : E2 →L[ℝ] E2) (X.j.J y v) =
        X'.j.J (f.φ y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ y : E2 →L[ℝ] E2) v) :=
      congrArg (fun T : E2 →L[ℝ] E2 => T v) (f.holo y)
    rw [hc, hc, hj]
    exact hψ.holo _ hy' _

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {δ : ℝ}

/-- **The class `(k, δ)` at a point is preserved by isomorphisms.** -/
theorem PtClass.comp_iso (g : X.Iso X') {f : X'.S → F} {y : X.S} (h : PtClass k δ f (g.φ y)) :
    PtClass k δ (fun z => f (g.φ z)) y := by
  have hrd : ∀ (ψ : OpenPartialHomeomorph X'.S ℂ) (z : ℂ),
      f (g.φ ((g.φ.toHomeomorph.toOpenPartialHomeomorph.trans ψ).symm z)) = f (ψ.symm z) :=
    fun ψ z => congrArg f (g.φ.apply_symm_apply _)
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · have h1 := h.off (fun hn => hy ((isoMap_mem_nodalPts_iff g).1 hn))
    obtain ⟨ψ, hψ, hs, -⟩ := p1so_exists_holChart X' (g.φ y)
    have h2 := (LocClass.iff_hol hψ hs f).1 h1
    refine (LocClass.iff_hol (holChart_comp_iso g hψ) (by
      rw [OpenPartialHomeomorph.trans_source]; simpa using hs) _).2 ?_
    exact h2.congr (Eventually.of_forall fun z => (hrd ψ z).symm)
  · obtain ⟨ψ, hψ, hs, h0, hc⟩ := h.2 ((isoMap_mem_nodalPts_iff g).2 hy)
    refine ⟨_, holChart_comp_iso g hψ, by
      rw [OpenPartialHomeomorph.trans_source]; simpa using hs, h0, ?_⟩
    simp only [hrd]
    exact hc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

theorem MapClass.comp_iso (g : X.Iso X') {u : X'.S → Q} (h : MapClass (E := E) k δ u) :
    MapClass (E := E) k δ (fun z => u (g.φ z)) :=
  ⟨h.continuous.comp g.φ.continuous, fun y => by
    obtain ⟨ψ, h1, h2, h3⟩ := h.cls (g.φ y)
    exact ⟨ψ, h1, h2, h3.comp_iso g⟩⟩

/-- The section `η ∘ g`. -/
def pullSec (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : X.S → X'.S) :
    Section E X' →ₗ[ℝ] Section E X where
  toFun η := fun z => (η (g z) : E)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The class `(k, δ)` of a section is preserved by isomorphisms.** -/
theorem SecClass.comp_iso (g : X.Iso X') {u : X'.S → Q} {η : Section E X'}
    (h : SecClass k δ u η) : SecClass k δ (fun z => u (g.φ z)) (pullSec E g.φ η) := fun y => by
  obtain ⟨ψ, h1, h2, h3⟩ := h (g.φ y)
  exact ⟨ψ, h1, h2, h3.comp_iso g⟩

lemma IsSmoothSection.comp_iso (g : X.Iso X') {u : X'.S → Q} {η : Section E X'}
    (h : IsSmoothSection u η) : IsSmoothSection (fun z => u (g.φ z)) (pullSec E g.φ η) :=
  fun y => by
    obtain ⟨ψ, h1, h2, h3⟩ := h (g.φ y)
    exact ⟨ψ, h1, h2, h3.comp y g.φ.contMDiff.contMDiffAt⟩

lemma IsMatchingSection.comp_iso (g : X.Iso X') {η : Section E X'}
    (h : IsMatchingSection X' η) : IsMatchingSection X (pullSec E g.φ η) := fun x y hxy =>
  h (g.φ x) (g.φ y) (isoMap_mem_nodes g hxy)

end IsoClass

/-! ## 2. Inverse sc-operators -/

/-- **Two sc-operators which are inverse to each other on level `0` form an sc-isomorphism.** -/
def scIsoOfInverse {E F : ScBanach} (T : ScOperator E F) (S : ScOperator F E)
    (hST : ∀ x, S 0 (T 0 x) = x) (hTS : ∀ y, T 0 (S 0 y) = y) : ScIso E F where
  lvl m := ContinuousLinearEquiv.equivOfInverse (T m) (S m)
    (fun x => E.toBase_injective m (by rw [S.toBase_comm, T.toBase_comm]; exact hST _))
    (fun y => F.toBase_injective m (by rw [T.toBase_comm, S.toBase_comm]; exact hTS _))
  incl_comm m x := T.incl_comm m x

@[simp] lemma scIsoOfInverse_apply {E F : ScBanach} (T : ScOperator E F) (S : ScOperator F E)
    (hST : ∀ x, S 0 (T 0 x) = x) (hTS : ∀ y, T 0 (S 0 y) = y) (m : ℕ) (x : E m) :
    scIsoOfInverse T S hST hTS m x = T m x := rfl

/-! ## 3. The action of an isomorphism -/

namespace HolAtlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X X' X'' : NodalSurface m} {u : X.S → Q} {u' : X'.S → Q} {u'' : X''.S → Q}
  {A : HolAtlas (E := E) X u} {A' : HolAtlas (E := E) X' u'} {A'' : HolAtlas (E := E) X'' u''}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The section represented by an element of the section space. -/
lemma exists_section (hd : A.SectionsDense δ h0 hmono) (hu : Continuous u)
    (v : (A.sectionSc δ h0 hmono hd) 0) :
    ∃ η : Section E X, IsContSection u η ∧ IsMatchingSection X η ∧ IsRep η v.1 :=
  (mem_sectionSpace hu).1 v.2

/-- The section `η ∘ g⁻¹` along `u'` is continuous. -/
lemma isContSection_pull (hu : IsRegularMap (E := E) δ u) (g : X.Iso X')
    (hg : ∀ z, u' (g.φ z) = u z) {η : Section E X} {v : (A.blocks δ h0 hmono) 0}
    (hc : IsContSection u η) (hr : IsRep η v) : IsContSection u' (pullSec E g.symm.φ η) := by
  have h2 : SecClass (3 + 0) (δ 0) u η := secClass_of_rep (n := 0) hu.continuous hc hr
  have h3 := (h2.comp_iso g.symm).isContSection (Nat.le_add_right 3 0)
    (hu.continuous.comp g.symm.φ.continuous)
  have hg' : u ∘ g.symm.φ = u' := funext fun z => by
    rw [comp_apply, ← hg]; exact congrArg u' (g.φ.apply_symm_apply z)
  rwa [hg'] at h3

omit [FiniteDimensional ℝ E] in
lemma pullSec_trans (g : X.Iso X') (h : X'.Iso X'') (η : Section E X) :
    pullSec E (g.trans h).symm.φ η = pullSec E h.symm.φ (pullSec E g.symm.φ η) := rfl

/-- The operator `η ↦ η ∘ g⁻¹`. -/
theorem exists_isoOperator (hA' : A'.IsSeparated) (hu : IsRegularMap (E := E) δ u)
    (hd : A.SectionsDense δ h0 hmono)
    (hd' : A'.SectionsDense δ h0 hmono) (g : X.Iso X') (hg : ∀ z, u' (g.φ z) = u z) :
    ∃ T : ScOperator (A.sectionSc δ h0 hmono hd) (A'.sectionSc δ h0 hmono hd'),
      ∀ (η : Section E X) (v : (A.sectionSc δ h0 hmono hd) 0), IsContSection u η →
        IsRep η v.1 → IsRep (pullSec E g.symm.φ η) (T 0 v).1 := by
  have h1 : u' = fun z => u (g.symm.φ z) := funext fun z => by
    rw [← hg]; exact congrArg u' (g.φ.apply_symm_apply z).symm
  refine exists_scOperator hA' hu.continuous (fun n => ?_) hd hd' (pullSec E g.symm.φ)
    (fun y => continuous_apply _) (fun η h => IsMatchingSection.comp_iso g.symm h) fun n η _ h => ?_
  · rw [h1]; exact (hu.cls n).comp_iso g.symm
  · rw [h1]; exact h.comp_iso g.symm

variable (hA : A.IsSeparated) (hA' : A'.IsSeparated)
  (hu : IsRegularMap (E := E) δ u) (hu' : IsRegularMap (E := E) δ u')
  (hd : A.SectionsDense δ h0 hmono) (hd' : A'.SectionsDense δ h0 hmono)

include hA hA' hu hu' in
theorem exists_isoOp (g : X.Iso X') (hg : ∀ z, u' (g.φ z) = u z) :
    ∃ T : ScIso (A.sectionSc δ h0 hmono hd) (A'.sectionSc δ h0 hmono hd'),
      ∀ (η : Section E X) (v : (A.sectionSc δ h0 hmono hd) 0), IsContSection u η →
        IsRep η v.1 → IsRep (pullSec E g.symm.φ η) (T 0 v).1 := by
  have hg' : ∀ z, u (g.symm.φ z) = u' z := fun z => by
    rw [← hg]; exact congrArg u' (g.φ.apply_symm_apply z)
  obtain ⟨T, hT⟩ := exists_isoOperator hA' hu hd hd' g hg
  obtain ⟨S, hS⟩ := exists_isoOperator hA hu' hd' hd g.symm hg'
  refine ⟨scIsoOfInverse T S (fun v => ?_) (fun v => ?_), hT⟩
  · obtain ⟨η, h1, -, h3⟩ := exists_section hd hu.continuous v
    have h4 := hS _ _ (isContSection_pull hu g hg h1 h3) (hT η v h1 h3)
    have h5 : pullSec E g.symm.symm.φ (pullSec E g.symm.φ η) = η :=
      funext fun z => congrArg (fun x => (η x : E)) (g.φ.symm_apply_apply z)
    rw [h5] at h4
    exact Subtype.ext (h4.unique h3)
  · obtain ⟨η, h1, -, h3⟩ := exists_section hd' hu'.continuous v
    have h4 := hT _ _ (isContSection_pull hu' g.symm hg' h1 h3) (hS η v h1 h3)
    have h5 : pullSec E g.symm.φ (pullSec E g.symm.symm.φ η) = η :=
      funext fun z => congrArg (fun x => (η x : E)) (g.φ.apply_symm_apply z)
    rw [h5] at h4
    exact Subtype.ext (h4.unique h3)

/-- **The sc-isomorphism `η ↦ η ∘ g⁻¹`** of an isomorphism `g` with `u' ∘ g = u`
(Definition 3.11). -/
def isoOp (g : X.Iso X') (hg : ∀ z, u' (g.φ z) = u z) :
    ScIso (A.sectionSc δ h0 hmono hd) (A'.sectionSc δ h0 hmono hd') :=
  (exists_isoOp hA hA' hu hu' hd hd' g hg).choose

theorem isRep_isoOp (g : X.Iso X') (hg : ∀ z, u' (g.φ z) = u z) {η : Section E X}
    {v : (A.sectionSc δ h0 hmono hd) 0} (hc : IsContSection u η) (hr : IsRep η v.1) :
    IsRep (pullSec E g.symm.φ η) (isoOp hA hA' hu hu' hd hd' g hg 0 v).1 :=
  (exists_isoOp hA hA' hu hu' hd hd' g hg).choose_spec η v hc hr

/-- The operator is determined by its values on the representatives. -/
theorem isoOp_unique (g : X.Iso X') (hg : ∀ z, u' (g.φ z) = u z)
    {v : (A.sectionSc δ h0 hmono hd) 0} {w : (A'.sectionSc δ h0 hmono hd') 0} {η : Section E X}
    (hc : IsContSection u η) (hr : IsRep η v.1) (hw : IsRep (pullSec E g.symm.φ η) w.1) :
    isoOp hA hA' hu hu' hd hd' g hg 0 v = w :=
  Subtype.ext ((isRep_isoOp hA hA' hu hu' hd hd' g hg hc hr).unique hw)

/-- **The sc-isomorphism between the spaces of two atlases** along the same map: every choice of
the discs and of the coordinates leads to an equivalent norm on every level. -/
def atlasIso {B : HolAtlas (E := E) X u} (hB : B.IsSeparated)
    (hdB : B.SectionsDense δ h0 hmono) :
    ScIso (A.sectionSc δ h0 hmono hd) (B.sectionSc δ h0 hmono hdB) :=
  isoOp hA hB hu hu hd hdB (NodalSurface.Iso.refl X) fun _ => rfl

/-- The isomorphism maps the representatives of `η` to the representatives of `η`. -/
theorem isRep_atlasIso {B : HolAtlas (E := E) X u} (hB : B.IsSeparated)
    (hdB : B.SectionsDense δ h0 hmono) {η : Section E X}
    {v : (A.sectionSc δ h0 hmono hd) 0} (hc : IsContSection u η) (hr : IsRep η v.1) :
    IsRep η (atlasIso hA hu hd hB hdB 0 v).1 :=
  isRep_isoOp hA hB hu hu hd hdB (NodalSurface.Iso.refl X) (fun _ => rfl) hc hr

/-- The identity acts as the identity. -/
theorem isoOp_refl (v : (A.sectionSc δ h0 hmono hd) 0) :
    isoOp hA hA hu hu hd hd (NodalSurface.Iso.refl X) (fun _ => rfl) 0 v = v := by
  obtain ⟨η, h1, -, h3⟩ := exists_section hd hu.continuous v
  exact isoOp_unique hA hA hu hu hd hd _ _ h1 h3 h3

/-- **The composition acts as the composition.** -/
theorem isoOp_trans (hA'' : A''.IsSeparated) (hu'' : IsRegularMap (E := E) δ u'')
    (hd'' : A''.SectionsDense δ h0 hmono) (g : X.Iso X') (hg : ∀ z, u' (g.φ z) = u z)
    (h : X'.Iso X'') (hh : ∀ z, u'' (h.φ z) = u' z) (v : (A.sectionSc δ h0 hmono hd) 0) :
    isoOp hA hA'' hu hu'' hd hd'' (g.trans h) (fun z => (hh _).trans (hg z)) 0 v =
      isoOp hA' hA'' hu' hu'' hd' hd'' h hh 0 (isoOp hA hA' hu hu' hd hd' g hg 0 v) := by
  obtain ⟨η, h1, -, h3⟩ := exists_section hd hu.continuous v
  have h4 := isRep_isoOp hA hA' hu hu' hd hd' g hg h1 h3
  have h2 := isContSection_pull hu g hg h1 h3
  have h5 := isRep_isoOp hA' hA'' hu' hu'' hd' hd'' h hh h2 h4
  rw [← pullSec_trans] at h5
  exact isoOp_unique hA hA'' hu hu'' hd hd'' (g.trans h) _ h1 h3 h5

end HolAtlas

end GWMemoir.General
