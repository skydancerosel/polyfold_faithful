import GWMemoir.General.FormSplicing
import GWMemoir.General.TotalGluing
import GWMemoir.General.SectionConstraints
import GWMemoir.P1Ho2

/-!
# The strong bundle of the hat splicing over the splicing core

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.5 (strong bundle
splicings) and §3.6, pp. 92–94: over the open subset `O` of the splicing core
`{(a, v, η) | π_a η = η}` the set
`K̂ = {(a, v, η, ξ) | (a, v, η) ∈ O, ρ_a ξ = ξ} → O` is a strong bundle; its strong bundle
retraction is `(a, v, η, ξ) ↦ (a, v, π_a η, ρ_a ξ)`.

## Main results

The first part concerns any two sc-smooth splicings `S` (sections) and `Ŝ` (forms) with parameters
in the same finite-dimensional space `G`, and a further parameter `v` in an sc-space `V`.

* `ScSplicing.withFactor`: the splicing `(a, (v, η)) ↦ (v, π_a η)`; `mem_withFactor_core`.
* `coreBase`: the retraction `(a, w) ↦ (a, π_a w)` onto an open subset `O` of a splicing core, on
  the open set `{(a, w) | a ∈ V_S, (a, π_a w) ∈ U}`.
* **`hatStrongBundle`**: the strong bundle `K̂ → O`; `mem_hatStrongBundle_iff`.
* **`hatStrongBundle_isScSmoothSection`**, **`hatStrongBundle_isScPlusSection`**: for an sc-smooth
  (sc⁺) map `f` from a neighbourhood of `O` into the forms, `x ↦ (x, ρ_a f(x))` is an sc-smooth
  section (an sc⁺-section) of `K̂ → O`.

The second part is the case of the memoir, for an arbitrary nodal surface and all its nodes.

* `HolAtlas.coreSet`: `O = {(a, v, η) ∈ U | |a| < r, η ∈ E_u, π_a η = η}`;
  `HolAtlas.mem_coreSet_iff`, `HolAtlas.mem_coreSet_iff_splicingCore`.
* **`HolAtlas.formStrongBundle`**: the strong bundle `K̂ → O`, with fibre `{ξ ∈ F | ρ_a ξ = ξ}`.
* **`HolAtlas.exists_atlas_formStrongBundle`**: for a smooth `u` and `δ_n < 2π` there are an atlas
  and a `σ` with all the properties used in `formStrongBundle`, the densities included.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

/-! ## 1. Two splicings with the same gluing parameters -/

section Abstract

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W X : ScBanach}

/-- **The splicing `(a, (v, w)) ↦ (v, π_a w)`** with a factor `V` on which `π` acts as the
identity. -/
def _root_.GWMemoir.ScSplicing.withFactor (S : ScSplicing (ScBanach.const G) W univ)
    (V : ScBanach) : ScSplicing (ScBanach.const G) (V.prod W) univ where
  V := S.V
  proj a := (ContinuousLinearMap.fst ℝ (V 0) (W 0)).prod
    ((S.proj a).comp (ContinuousLinearMap.snd ℝ (V 0) (W 0)))
  relOpen := S.relOpen
  idem a ha := ContinuousLinearMap.ext fun x => Prod.ext rfl (S.proj_proj ha x.2)
  isScSmooth := by
    have hU : IsScDomain ((ScBanach.const G).prod (V.prod W)) (S.V ×ˢ univ) :=
      (S.relOpen.prod_univ (V.prod W)).isScDomain
    have h1 := ((ScBanach.const G).prodFstOp (V.prod W)).isScSmooth hU
    have h2 := ((V.prodFstOp W).comp ((ScBanach.const G).prodSndOp (V.prod W))).isScSmooth hU
    have h3 := ((V.prodSndOp W).comp ((ScBanach.const G).prodSndOp (V.prod W))).isScSmooth hU
    exact h2.scPair hU (S.isScSmooth.comp hU S.relOpen_prod.isScDomain (h1.scPair hU h3)
      fun p hp => ⟨hp.1, mem_univ _⟩)

lemma mem_withFactor_core (S : ScSplicing (ScBanach.const G) W univ) (V : ScBanach)
    {p : (parDom G (V.prod W)) 0} :
    p ∈ (S.withFactor V).core ↔ p.1 ∈ S.V ∧ S.proj p.1 p.2.2 = p.2.2 :=
  ⟨fun h => ⟨h.1, congrArg Prod.snd h.2⟩, fun h => ⟨h.1, Prod.ext rfl h.2⟩⟩

lemma isScRetract_core_inter_prod (S : ScSplicing (ScBanach.const G) W univ)
    {U : Set ((parDom G W) 0)} (hU : IsOpen U) :
    IsScRetract (parDom G W) (univ ×ˢ univ) (S.core ∩ U) :=
  proposition_2_3_1_one S.isScRetract_core hU

/-- The domain `{(a, w) | a ∈ V_S, (a, π_a w) ∈ U}`. -/
def coreDom (S : ScSplicing (ScBanach.const G) W univ) (U : Set ((parDom G W) 0)) :
    Set ((parDom G W) 0) := {x | x.1 ∈ S.V ∧ S.retr x ∈ U}

lemma isOpen_coreDom (S : ScSplicing (ScBanach.const G) W univ) {U : Set ((parDom G W) 0)}
    (hU : IsOpen U) : IsOpen (coreDom S U) := by
  obtain ⟨_, O', hO', hV⟩ := S.relOpen
  rw [inter_univ] at hV
  have h1 : IsOpen (S.V ×ˢ (univ : Set (W 0))) := by rw [hV]; exact hO'.prod isOpen_univ
  have h := (S.isScSmooth_retr.isSc1.isSc0.continuousOn_base).isOpen_inter_preimage h1 hU
  have e : coreDom S U = S.V ×ˢ (univ : Set (W 0)) ∩ S.retr ⁻¹' U := by
    ext x
    exact ⟨fun hx => ⟨⟨hx.1, mem_univ _⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
  rw [e]; exact h

/-- **The retraction `(a, w) ↦ (a, π_a w)`** onto the open subset `core ∩ U` of the splicing core,
for a family `Φ` of projections defined for the parameters of `S`. -/
def coreBase (S : ScSplicing (ScBanach.const G) W univ) {U : Set ((parDom G W) 0)}
    (hU : IsOpen U) (Φ : P1FibFam G) (hr : ∀ a ∈ S.V, ‖a‖ < Φ.r) :
    P1BgBase (S.core ∩ U) Φ where
  r :=
    { U := coreDom S U
      toFun := S.retr
      relOpen := by rw [univ_prod_univ]; exact relOpen_of_isOpen (isOpen_coreDom S hU)
      mapsTo := fun x hx => by
        have e : S.retr (S.retr x) = S.retr x := Prod.ext rfl (S.proj_proj hx.1 x.2)
        exact ⟨hx.1, by rw [e]; exact hx.2⟩
      isScSmooth := S.isScSmooth_retr.of_subset (relOpen_of_isOpen (isOpen_coreDom S hU)).isScDomain
        fun x (hx : x ∈ coreDom S U) => (⟨hx.1, mem_univ _⟩ : x ∈ S.V ×ˢ (univ : Set (W 0)))
      idem := fun x hx => Prod.ext rfl (S.proj_proj hx.1 x.2) }
  retract_eq := by
    ext x
    rw [ScRetraction.mem_retract_iff]
    constructor
    · rintro ⟨hx, hfix⟩
      have hfix' : S.retr x = x := hfix
      exact ⟨⟨hx.1, congrArg Prod.snd hfix'⟩, by have := hx.2; rwa [hfix'] at this⟩
    · rintro ⟨⟨hV, hp⟩, hx⟩
      have hfix : S.retr x = x := Prod.ext rfl hp
      exact ⟨⟨hV, by rw [hfix]; exact hx⟩, hfix⟩
  isOpen := isOpen_coreDom S hU
  fst _ _ := rfl
  rad x hx := hr _ hx.1

variable (S : ScSplicing (ScBanach.const G) W univ) {U : Set ((parDom G W) 0)} (hU : IsOpen U)
  (T : ScSplicing (ScBanach.const G) X univ) {r : ℝ} (hSV : ∀ a, a ∈ S.V ↔ ‖a‖ < r)
  (hTV : ∀ a, a ∈ T.V ↔ ‖a‖ < r) (hr : 0 < r) (hT0 : ∀ ξ, T.proj 0 ξ = ξ)

/-- **The strong bundle `K̂ → O`** over an open subset `O = core(π) ∩ U` of the splicing core of the
sections, with the fibre `ρ_a(X)` over `(a, w)`. -/
def hatStrongBundle (o₀ : ↥(S.core ∩ U)) :
    StrongBundle (saUPolyR (isScRetract_core_inter_prod S hU) o₀)
      (p1bgP (O := S.core ∩ U) (p1btFam T hTV hr hT0)) :=
  p1bgBundle (isScRetract_core_inter_prod S hU) o₀
    (coreBase S hU (p1btFam T hTV hr hT0) fun a ha => (hSV a).1 ha)

include hSV in
/-- **The total space**: `K̂ = {(a, w, ξ) | (a, w) ∈ O, ρ_a ξ = ξ}`. -/
theorem mem_hatStrongBundle_iff (p : (parDom G W) 0 × X 0) :
    p ∈ p1bgK (O := S.core ∩ U) (Φ := p1btFam T hTV hr hT0) ↔
      p.1 ∈ S.core ∩ U ∧ T.proj p.1.1 p.2 = p.2 := by
  refine and_congr_right fun h => ?_
  rw [p1btFam_apply T hTV hr hT0 ((hTV _).2 ((hSV _).1 h.1.1))]
  exact Iff.rfl

variable {f : (parDom G W) 0 → X 0}

/-- The value `ρ_a f(x)` of the section defined by `f`. -/
def hatValue (f : (parDom G W) 0 → X 0) (x : (parDom G W) 0) : X 0 :=
  (p1btFam T hTV hr hT0).P x.1 0 (f x)

include hSV in
lemma hatValue_eq (f : (parDom G W) 0 → X 0) {x : (parDom G W) 0} (hx : x.1 ∈ S.V) :
    hatValue T hTV hr hT0 f x = T.proj x.1 (f x) :=
  p1btFam_apply T hTV hr hT0 ((hTV _).2 ((hSV _).1 hx)) _

include hSV in
lemma hatValue_fixed (f : (parDom G W) 0 → X 0) : ∀ x ∈ S.core ∩ U,
    (p1btFam T hTV hr hT0).P x.1 0 (hatValue T hTV hr hT0 f x) = hatValue T hTV hr hT0 f x :=
  fun _ hx => (p1btFam T hTV hr hT0).idem _ ((hSV _).1 hx.1.1) _

/-- **The section `x ↦ (x, ρ_a f(x))` is sc-smooth** for an sc-smooth `f`. -/
theorem hatStrongBundle_isScSmoothSection (o₀ : ↥(S.core ∩ U))
    (hf : IsScSmooth (coreDom S U) f) :
    (hatStrongBundle S hU T hSV hTV hr hT0 o₀).IsScSmoothSection
      (p1bgSec (hatValue_fixed S T hSV hTV hr hT0 f)) := by
  refine p1bgSec_isScSmoothSection _ o₀ _ _ ?_
  have hD : IsScDomain (parDom G W) (coreDom S U) :=
    (relOpen_of_isOpen (isOpen_coreDom S hU)).isScDomain
  have hW : IsScDomain (parDom G X) (parU G X r) := isScDomain_parU
  exact IsScSmooth.comp hD hW (p1btFam T hTV hr hT0).smooth
    ((((ScBanach.const G).prodFstOp W).isScSmooth hD).scPair hD hf)
    fun x hx => (hSV _).1 hx.1

/-- **The section `x ↦ (x, ρ_a f(x))` is an sc⁺-section** when `f` is an sc-smooth map into the
forms with the levels raised by one. -/
theorem hatStrongBundle_isScPlusSection (o₀ : ↥(S.core ∩ U)) {f₁ : (parDom G W) 0 → X.shift 0}
    (h₁ : IsScSmooth (F := X.shift) (coreDom S U) f₁)
    (hf₁ : ∀ x ∈ coreDom S U, X.toBase 1 (f₁ x) = f x) :
    (hatStrongBundle S hU T hSV hTV hr hT0 o₀).IsScPlusSection
      (p1bgSec (hatValue_fixed S T hSV hTV hr hT0 f)) := by
  have hD : IsScDomain (parDom G W) (coreDom S U) :=
    (relOpen_of_isOpen (isOpen_coreDom S hU)).isScDomain
  have hW : IsScDomain (parDom G X.shift) (parU G X.shift r) := isScDomain_parU
  refine p1ho_isScPlusSection _ o₀
    (coreBase S hU (p1btFam T hTV hr hT0) fun a ha => (hSV a).1 ha) _
    (s₁ := fun x => (p1btFam T hTV hr hT0).P x.1 1 (f₁ x)) ?_ fun x hx => ?_
  · exact IsScSmooth.comp hD hW (p1f_smooth_one (p1btFam T hTV hr hT0))
      ((((ScBanach.const G).prodFstOp W).isScSmooth hD).scPair hD h₁)
      fun x hx => (hSV _).1 hx.1
  · have h := ((p1btFam T hTV hr hT0).P x.1).toBase_comm 1 (f₁ x)
    refine h.trans ?_
    change (p1btFam T hTV hr hT0).P x.1 0 (X.toBase 1 (f₁ x)) = _
    rw [hf₁ x hx]; rfl

end Abstract

/-! ## 2. The forms and the sections of a nodal surface -/

namespace HolAtlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : HolAtlas (E := E) X u}
  {JJ : ComplexAlong (E := E) u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {o : NodeOrder X} {β : ℝ → ℝ} {hβ : Neck.IsCutoff β} {hδ : 0 < δ 0} {σ : ℝ} {T : Set X.S}
  (hu : Continuous u) (hun : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) {C : LinearConstraints X E}
  (hd : A.ConstraintsDense δ h0 hmono C) (hD : A.DeepNecks σ T) (hC : ∀ l, C.pt l ∈ T)
  (V : ScBanach)

variable (o hβ hδ) in
/-- **The splicing core of `E_u` with a parameter `v ∈ V`** as a subset of
`ℂ^{#D} ⊕ (V ⊕ E_u)`. -/
def coreSplicing : ScSplicing (ScBanach.const (X.nodes → ℂ))
    (V.prod (A.constraintSc δ h0 hmono C hd)) univ :=
  (constraintSplicing δ h0 hmono o hβ hδ hu hun C hd hD hC).withFactor V

variable (o hβ hδ) in
/-- **The set `O = {(a, v, η) ∈ U | |a| < r, η ∈ E_u, π_a η = η}`**, (3.1). -/
abbrev coreSet (U : Set ((parDom (X.nodes → ℂ) (V.prod (A.constraintSc δ h0 hmono C hd))) 0)) :
    Set ((parDom (X.nodes → ℂ) (V.prod (A.constraintSc δ h0 hmono C hd))) 0) :=
  (coreSplicing o hβ hδ hu hun hd hD hC V).core ∩ U

variable {V} {U : Set ((parDom (X.nodes → ℂ) (V.prod (A.constraintSc δ h0 hmono C hd))) 0)}

theorem mem_coreSet_iff {p : (parDom (X.nodes → ℂ) (V.prod (A.constraintSc δ h0 hmono C hd))) 0} :
    p ∈ coreSet o hβ hδ hu hun hd hD hC V U ↔
      (‖(p.1 : X.nodes → ℂ)‖ < neckRadius σ ∧
        A.splicingProj δ h0 hmono o hβ hδ p.1 p.2.2.1 = p.2.2.1) ∧ p ∈ U := by
  refine and_congr_left fun _ => (mem_withFactor_core _ V).trans ?_
  exact (A.sectionInsertion δ h0 hmono o hβ hδ).mem_restrict_core hd (neckRadius_le σ)
    (constraintSpace_invariant hu hun hD hC) (p := (p.1, p.2.2))

/-- The set `O` is the splicing core of `GWMemoir.General.Splicing`, with the parameters in the
order `(a, (v, η))` in place of `((a, v), η)`. -/
theorem mem_coreSet_iff_splicingCore
    {p : (parDom (X.nodes → ℂ) (V.prod (A.constraintSc δ h0 hmono C hd))) 0} :
    p ∈ coreSet o hβ hδ hu hun hd hD hC V U ↔
      (((p.1, p.2.1), p.2.2) : (((ScBanach.const (X.nodes → ℂ)).prod V).prod
          ((A.blocks δ h0 hmono).ofSubspace hd)) 0) ∈
        splicingCore (o := o) (hβ := hβ) (hδ := hδ) hd (neckRadius_le σ)
          (constraintSpace_invariant hu hun hD hC) V ∧ p ∈ U := by
  have h1 := mem_coreSet_iff (o := o) (hβ := hβ) (hδ := hδ) hu hun hd hD hC (U := U) (p := p)
  have h2 := mem_splicingCore (o := o) (hβ := hβ) (hδ := hδ) hd (neckRadius_le σ)
    (constraintSpace_invariant hu hun hD hC) V (p := ((p.1, p.2.1), p.2.2))
  exact ⟨fun h => ⟨h2.2 (h1.1 h).1, (h1.1 h).2⟩, fun h => h1.2 ⟨h2.1 h.1, h.2⟩⟩

variable (hsm : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hF : FormsDense JJ δ h0 hmono hsm A)
  (hA : A.IsSeparated)

lemma mem_formSplicing_V (a : X.nodes → ℂ) :
    a ∈ (formSplicing JJ o hβ hsm hF hA hD le_rfl).V ↔ ‖a‖ < neckRadius σ := by
  change a ∈ Insertion.paramBall X.nodes (neckRadius σ) ↔ _
  exact Iff.rfl

lemma mem_coreSplicing_V (a : X.nodes → ℂ) :
    a ∈ (coreSplicing o hβ hδ hu hun hd hD hC V).V ↔ ‖a‖ < neckRadius σ := by
  change a ∈ Insertion.paramBall X.nodes (neckRadius σ) ↔ _
  exact Iff.rfl

lemma formSplicing_proj_zero (ξ : ((A.formBlockSpace δ h0 hmono).ofSubspace hF) 0) :
    (formSplicing JJ o hβ hsm hF hA hD le_rfl).proj 0 ξ = ξ :=
  Subtype.ext ((formSplicing_proj_val hsm hF hA hD le_rfl
    (by rw [norm_zero]; exact neckRadius_pos σ)
    ξ).trans (hatProj_zero δ h0 hmono o hβ _))

/-- **The strong bundle `K̂ → O` of the memoir** (§3.6): over
`O = {(a, v, η) ∈ U | |a| < r, η ∈ E_u, π_a η = η}`, with the fibre `{ξ ∈ F | ρ_a ξ = ξ}` over
`(a, v, η)`, for all the nodes of an arbitrary nodal surface. -/
def formStrongBundle (hU : IsOpen U) (o₀ : ↥(coreSet o hβ hδ hu hun hd hD hC V U)) :=
  hatStrongBundle (coreSplicing o hβ hδ hu hun hd hD hC V) hU
    (formSplicing JJ o hβ hsm hF hA hD le_rfl)
    (mem_coreSplicing_V hu hun hd hD hC) (mem_formSplicing_V hD hsm hF hA) (neckRadius_pos σ)
    (formSplicing_proj_zero hD hsm hF hA) o₀

/-- **The points of `K̂`**: `(a, v, η) ∈ O` and `ρ_a ξ = ξ`. -/
theorem mem_formStrongBundle_iff
    (p : (parDom (X.nodes → ℂ) (V.prod (A.constraintSc δ h0 hmono C hd))) 0 ×
      ((A.formBlockSpace δ h0 hmono).ofSubspace hF) 0) :
    p ∈ p1bgK (O := coreSet o hβ hδ hu hun hd hD hC V U)
        (Φ := p1btFam (formSplicing JJ o hβ hsm hF hA hD le_rfl) (mem_formSplicing_V hD hsm hF hA)
          (neckRadius_pos σ) (formSplicing_proj_zero hD hsm hF hA)) ↔
      p.1 ∈ coreSet o hβ hδ hu hun hd hD hC V U ∧
        hatProj δ h0 hmono o hβ p.1.1 p.2.1 = p.2.1 := by
  refine (mem_hatStrongBundle_iff (coreSplicing o hβ hδ hu hun hd hD hC V)
    (formSplicing JJ o hβ hsm hF hA hD le_rfl) (mem_coreSplicing_V hu hun hd hD hC)
    (hTV := mem_formSplicing_V hD hsm hF hA) (hr := neckRadius_pos σ)
    (hT0 := formSplicing_proj_zero hD hsm hF hA) p).trans ?_
  refine and_congr_right fun h => ?_
  have e := formSplicing_proj_val (JJ := JJ) (o := o) (hβ := hβ) hsm hF hA hD le_rfl
    ((mem_coreSplicing_V hu hun hd hD hC (V := V) _).1 h.1.1) p.2
  exact ⟨fun h' => e.symm.trans (congrArg Subtype.val h'), fun h' => Subtype.ext (e.trans h')⟩

/-- **The hypotheses of `formStrongBundle` hold**: for a smooth map `u` with equal values at the
nodal pairs, weights `0 ≤ δ_0 < δ_1 < ⋯ < 2π` and constraints at points off the nodes, there are a
separated atlas with disjoint necks and a `σ` for which the necks are deep and the smooth points of
`E_u` and of `F` are dense in every level. -/
theorem exists_atlas_formStrongBundle (JJ : ComplexAlong (E := E) u)
    (hsm : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (hun : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    (hδ' : ∀ n, δ n < 2 * Real.pi) (C : LinearConstraints X E) {T : Set X.S} (hT : IsClosed T)
    (hTn : Disjoint T (nodalPts X)) :
    ∃ (A : HolAtlas (E := E) X u) (σ : ℝ), A.IsSeparated ∧ A.DisjointNecks ∧ A.DeepNecks σ T ∧
      A.ConstraintsDense δ h0 hmono C ∧ FormsDense JJ δ h0 hmono hsm A := by
  obtain ⟨A, hA, hA'⟩ := exists_disjointNecks (E := E) hsm.continuous hun
  obtain ⟨σ, hσ⟩ := exists_deepNecks_of_isSeparated hA hT hTn
  have h : ∀ n, 0 ≤ δ n := fun n => h0.trans (hmono.monotone (Nat.zero_le n))
  exact ⟨A, σ, hA, hA', hσ, constraintsDense C
    (sectionsDense hA (IsRegularMap.of_contMDiff hsm hun h hδ') hδ' h0 hmono) hsm.continuous,
    formsDense_of_isSeparated hsm hA⟩

end HolAtlas

end GWMemoir.General
