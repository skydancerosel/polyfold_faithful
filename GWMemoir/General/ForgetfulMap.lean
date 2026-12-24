import GWMemoir.General.DeligneMumfordTopology
import GWMemoir.General.DomainFamilyTheoremLogarithmic

/-!
# Forgetting marked points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Lemma 2.17 and
Proposition 2.18 (pp. 24–25).

## Main definitions

* `MarkedSurface.erase α ℓ`: the marked points with the label `ℓ` are forgotten.
* **`IsContraction α γ C E`**: `γ` arises from `α` by removing the unstable component `C`: if `C`
  carries two nodal points their partners become a nodal pair, if `C` carries a nodal point and a
  marked point the partner of the nodal point becomes the marked point.
* `Forgets ℓ q q'`: `q' = forget_ℓ(q)`, as a relation between classes; `ForgetsAll`: its iteration.

## The statements

* **`Prop_2_18`**: `forget_ℓ` is defined, with one value, and it is represented by holomorphic maps
  between good complex uniformizing families for the logarithmic gluing profile.

## Main results

* `toLogPar`, `domSurf_toLogPar`: a parameter `(b, k, σ)` for the exponential profile as a parameter
  for the logarithmic profile, with the same surface; `SmoothInto.toLogPar`: this is smooth.
* **`lemma_2_17`**: for a smooth family `β_{(b, k, σ)(w)}` constructed with the exponential gluing
  profile, the class obtained by forgetting marked points is a smooth function of `w` for the
  structure defined by the logarithmic gluing profile.

The good complex uniformizing families for the logarithmic profile are taken short, `F.Short .logarithmic`: the gluing
parameters are smaller than `1/4`.  Their existence at every stable surface is
`exists_isUniformizing_logarithmic`, from the continuity of the maps `p` (`ContinuousClasses`), and their universal
property is `shortUniversalProperty_of_isUniformizing`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure LocalFamily

variable {L : Type}

/-! ## 1. Forgetting a marked point -/

open Classical in
/-- The surface without the marked points of label `ℓ`. -/
def MarkedSurface.erase (α : MarkedSurface L) (ℓ : L) : MarkedSurface L :=
  ⟨α.X, fun l => if l = ℓ then ∅ else α.P l⟩

/-- **Removal of an unstable component** `C` of `α`: `E` maps the surface of `γ` biholomorphically
onto the complement of `C`.  The nodal pairs of `γ` are those off `C`, and the pair `{y₁, y₂}` if
`{x₁, y₁}`, `{x₂, y₂}` are nodal pairs with `x₁ ≠ x₂` on `C`; the marked points are those off `C`,
and
the point `y`, if `{x, y}` is a nodal pair with `x` on `C`, in the place of a marked point on `C`.
-/
structure IsContraction (α γ : MarkedSurface L) (C : Set α.X.S) (E : γ.X.S → α.X.S) : Prop where
  comp : ∃ x, C = connectedComponent x
  unstable : IsUnstableOn α.X α.marks C
  smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ E
  injective : Injective E
  range_eq : range E = Cᶜ
  holo : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) E x).comp (γ.X.j.J x) =
    (α.X.j.J (E x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) E x)
  nodes : Sym2.map E '' γ.X.nodes = {p ∈ α.X.nodes | ∀ y ∈ p, y ∉ C} ∪
    {p | ∃ x₁ ∈ C, ∃ x₂ ∈ C, x₁ ≠ x₂ ∧ ∃ y₁ ∉ C, ∃ y₂ ∉ C,
      s(x₁, y₁) ∈ α.X.nodes ∧ s(x₂, y₂) ∈ α.X.nodes ∧ p = s(y₁, y₂)}
  marks : ∀ l, E '' γ.P l = (α.P l \ C) ∪
    {y | y ∉ C ∧ (∃ x ∈ C, s(x, y) ∈ α.X.nodes) ∧ (α.P l ∩ C).Nonempty}

/-- **`q' = forget_ℓ(q)`** (p. 25): the marked point with the label `ℓ` is forgotten and an unstable
component, if there is one, is removed. -/
def Forgets (ℓ : L) (q q' : Moduli L) : Prop :=
  ∃ (β γ : MarkedSurface L) (h : β.Admissible) (h' : β.IsStable) (k : γ.Admissible)
    (k' : γ.IsStable), q = Moduli.mk β h h' ∧ q' = Moduli.mk γ k k' ∧ (∃ z, β.P ℓ = {z}) ∧
      (Nonempty (MarkedSurface.Iso (β.erase ℓ) γ) ∨ ∃ C E, IsContraction (β.erase ℓ) γ C E)

/-- The iteration `forget_{ℓ_r} ∘ … ∘ forget_{ℓ_1}`. -/
def ForgetsAll : List L → Moduli L → Moduli L → Prop
  | [], q, q' => q = q'
  | ℓ :: ls, q, q' => ∃ q'', Forgets ℓ q q'' ∧ ForgetsAll ls q'' q'

variable (L) in
/-- **Memoir Proposition 2.18**: the map `forget_ℓ` is defined on the classes with one marked point
of the label `ℓ` for which `2g + m ≥ 3` holds without this point, it has one value, and it is
holomorphic: between short good complex uniformizing families for the logarithmic gluing profile it
is represented by germs of holomorphic maps.  It is proved in `StabilizationProposition218`. -/
structure Prop_2_18 : Prop where
  exists_forgets : ∀ (ℓ : L) (α : MarkedSurface L) (h : α.Admissible) (h' : α.IsStable),
    (∃ z, α.P ℓ = {z}) → 4 ≤ 2 * α.X.arithGenus + α.marks.ncard →
      ∃ q', Forgets ℓ (Moduli.mk α h h') q'
  unique : ∀ (ℓ : L) (q q' q'' : Moduli L), Forgets ℓ q q' → Forgets ℓ q q'' → q' = q''
  holomorphic : ∀ (ℓ : L) (α β : MarkedSurface L) (F : LocalFamily α) (F' : LocalFamily β)
    (h : IsUniformizing .logarithmic F) (h' : IsUniformizing .logarithmic F'),
    F.Short .logarithmic → F'.Short .logarithmic →
    F.𝔡.IsComplex → F'.𝔡.IsComplex → ∀ (o₀ : F.O) (o₀' : F'.O),
    Forgets ℓ (F.cls _ h.adm h.stable o₀) (F'.cls _ h'.adm h'.stable o₀') →
      ∃ (μ : F.O → F'.O) (m : F.Param → F'.Param), μ o₀ = o₀' ∧ ContDiffAt ℂ ∞ m o₀.1 ∧
        ∀ᶠ o in 𝓝 o₀, (μ o).1 = m o.1 ∧
          Forgets ℓ (F.cls _ h.adm h.stable o) (F'.cls _ h'.adm h'.stable (μ o))

/-! ## 2. From the exponential to the logarithmic gluing profile -/

section Profile

variable {X' : NodalSurface 0} {𝒟' : SmallDiskStructure X'} {I : Type}

lemma norm_gluingConst_lt_half {a : ℂ} (ha : ‖a‖ < 1 / 2) : ‖gluingConst a‖ < 1 / 2 := by
  refine lt_trans ?_ norm_gluingConst_half_lt
  rw [norm_gluingConst_lt_iff (by norm_num), Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by norm_num)]
  exact ha

/-- The gluing parameter for the logarithmic profile which gives the same surface. -/
def toLogGluing {m : ℕ} {X : NodalSurface m} (a : GluingPar X) : GluingPar X :=
  ⟨fun p => gluingConst (a.1 p), fun p => norm_gluingConst_lt_half (a.2 p)⟩

lemma par_toLogGluing {m : ℕ} {X : NodalSurface m} (a : GluingPar X) :
    GluingProfile.logarithmic.par (toLogGluing a) = GluingProfile.exponential.par a := rfl

/-- The parameter `(b, k, σ)` for the logarithmic profile. -/
def toLogPar (t : DomainPar 𝒟' I) : DomainPar 𝒟' I := (toLogGluing t.1, t.2)

lemma domSurf_toLogPar (ℓ : I → L) (t : DomainPar 𝒟' I) :
    domSurf .logarithmic ℓ (toLogPar t) = domSurf .exponential ℓ t := rfl

lemma GoodPoints.toLogPar {t : DomainPar 𝒟' I} (h : GoodPoints .exponential t) :
    GoodPoints .logarithmic (toLogPar t) := ⟨h.mem_dom, h.not_nodal, h.injective⟩

/-- **The passage from the exponential to the logarithmic profile is smooth**, since the function
`a ↦ e^{-2π(φ(|a|) + iϑ)}` is smooth. -/
lemma SmoothInto.toLogPar {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {τ : W → DomainPar 𝒟' I} {w₀ : W} (h : SmoothInto τ w₀) :
    SmoothInto (fun w => General.toLogPar (τ w)) w₀ where
  par := contDiffAt_pi.2 fun p => ContDiffAt.comp w₀ (g := gluingConst)
    (contDiff_gluingConst.contDiffAt) (contDiffAt_pi.1 h.par p)
  cpx := h.cpx
  points := h.points

end Profile

/-! ## 3. Lemma 2.17 -/

/-- The conditions on marked points are invariant under isomorphisms. -/
lemma MarkedSurface.Admissible.of_iso {α β : MarkedSurface L} (h : α.Admissible)
    (g : MarkedSurface.Iso α β) : β.Admissible where
  finite := by rw [← g.image_marks]; exact h.finite.image _
  disjoint l l' hl := by
    rw [← g.2 l, ← g.2 l']
    exact (disjoint_image_iff g.φ.injective).2 (h.disjoint l l' hl)
  off_nodes := by
    refine disjoint_left.2 fun x hx hn => ?_
    rw [← g.image_marks] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    have h1 := (nodalMap g.symm.1 ⟨_, hn⟩).2
    rw [nodalMap_coe] at h1
    have h2 : g.symm.φ (g.φ p) = p := g.φ.symm_apply_apply p
    exact disjoint_left.1 h.off_nodes hp (h2 ▸ h1)

section Lemma217

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- An isomorphism between members of two families, with the universal property at short parameters for the second one,
extends to a smooth germ `o ↦ μ(o)` with `α_o ≅ α'_{μ(o)}`. -/
theorem exists_smooth_classifying {κ : GluingProfile} {α β : MarkedSurface L} {F : LocalFamily α}
    {F' : LocalFamily β} (hα : α.Admissible) (hs : F.Short κ) (hu : ShortUniversalProperty κ F') {o₀ : F.O}
    {o₀' : F'.O} (ψ : MarkedSurface.Iso (F.surf κ o₀) (F'.surf κ o₀')) :
    ∃ μ : F.O → F'.O, μ o₀ = o₀' ∧
      (∃ m : F.Param → F'.Param, ContDiffAt ℝ ∞ m o₀.1 ∧ ∀ᶠ o in 𝓝 o₀, (μ o).1 = m o.1) ∧
      ∀ᶠ o in 𝓝 o₀, Nonempty (MarkedSurface.Iso (F.surf κ o) (F'.surf κ (μ o))) := by
  have : Finite α.marks := hα.finite
  obtain ⟨μ, f, h1, -, h3⟩ := hu α.X F.𝒟 α.marks (markLabel α) (F.toDomainPar o₀)
    (F.goodPoints hα o₀) (hs o₀) o₀' ((F.toDomIso hα o₀).trans ψ)
  have hsc : ContinuousAt F.toDomainPar o₀ := (F.smoothVia o₀).continuousAt continuousAt_subtype_val
  refine ⟨fun o => μ (F.toDomainPar o), h1,
    (h3.self_of_nhds.coreSmoothAt (F.smoothVia o₀) continuousAt_subtype_val).1, ?_⟩
  filter_upwards [hsc.eventually h3] with o ho
  exact ⟨(F.toDomIso hα o).symm.trans ho.iso.choose⟩

/-- A smooth germ with values in a uniformizing family, followed by the forgetful map. -/
theorem exists_smooth_forgetsAll (hc : ContinuousClasses L .logarithmic) (h218 : Prop_2_18 L) (ls : List L) :
    ∀ {α β : MarkedSurface L} {F : LocalFamily α} {F' : LocalFamily β}
      (h : IsUniformizing .logarithmic F) (h' : IsUniformizing .logarithmic F'),
      F.Short .logarithmic → F'.Short .logarithmic → F.𝔡.IsComplex → F'.𝔡.IsComplex → ∀ {ν : W → F.O} {w₀ : W},
      ContDiffAt ℝ ∞ (fun w => (ν w).1) w₀ → ∀ {o₀' : F'.O},
      ForgetsAll ls (F.cls _ h.adm h.stable (ν w₀)) (F'.cls _ h'.adm h'.stable o₀') →
        ∃ μ : W → F'.O, μ w₀ = o₀' ∧ ContDiffAt ℝ ∞ (fun w => (μ w).1) w₀ ∧
          ∀ᶠ w in 𝓝 w₀, ForgetsAll ls (F.cls _ h.adm h.stable (ν w))
            (F'.cls _ h'.adm h'.stable (μ w)) := by
  induction ls with
  | nil =>
    intro α β F F' h h' hs hs' _ _ ν w₀ hν o₀' h0
    have hνc : ContinuousAt ν w₀ :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.2 hν.continuousAt
    obtain ⟨ψ⟩ := Moduli.mk_eq_iff.1 (show F.cls _ h.adm h.stable (ν w₀) = _ from h0)
    obtain ⟨μ, h1, ⟨m, hm, hm'⟩, h3⟩ := exists_smooth_classifying h.adm hs
      (shortUniversalProperty_of_isUniformizing h' hs') ψ
    refine ⟨fun w => μ (ν w), h1, ?_, ?_⟩
    · exact (ContDiffAt.comp w₀ (g := m) hm hν).congr_of_eventuallyEq (hνc.eventually hm')
    · filter_upwards [hνc.eventually h3] with w ⟨φ⟩
      exact Moduli.mk_eq_iff.2 ⟨φ⟩
  | cons ℓ ls ih =>
    intro α β F F' h h' hs hs' hF hF' ν w₀ hν o₀' h0
    have hνc : ContinuousAt ν w₀ :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.2 hν.continuousAt
    obtain ⟨q, h1, h2⟩ := h0
    obtain ⟨γ, hγ, hγ', rfl⟩ := q.exists_rep
    obtain ⟨𝔡, h𝔡⟩ := prop_2_7 L γ hγ hγ'
    obtain ⟨G, hG, -⟩ := exists_gluingData hγ hγ' 𝔡 isOpen_univ (subset_univ _)
    obtain ⟨F₁, hF₁, hs₁, k⟩ := exists_isUniformizing_logarithmic hc hγ hγ' G (by rw [hG]; exact h𝔡)
    have hF₁c : F₁.𝔡.IsComplex := by
      have e : F₁.𝔡 = 𝔡 := (congrArg GluingData.𝔡 hF₁).trans hG
      rw [e]; exact h𝔡.isComplex
    rw [← k.cls_zero] at h1 h2
    obtain ⟨μ, m, a1, a2, a3⟩ := h218.holomorphic ℓ α γ F F₁ h k hs hs₁ hF hF₁c (ν w₀) 0 h1
    have a4 : ContDiffAt ℝ ∞ (fun w => (μ (ν w)).1) w₀ :=
      (ContDiffAt.comp w₀ (g := m) (a2.restrict_scalars ℝ) hν).congr_of_eventuallyEq
        ((hνc.eventually a3).mono fun w hw => hw.1)
    obtain ⟨μ', b1, b2, b3⟩ := ih k h' hs₁ hs' hF₁c hF' (ν := fun w => μ (ν w)) a4 (o₀' := o₀')
      (by rw [a1]; exact h2)
    refine ⟨μ', b1, b2, ?_⟩
    filter_upwards [hνc.eventually a3, b3] with w c1 c2
    exact ⟨_, c1.2, c2⟩

/-- **Memoir Lemma 2.17.**  Let `w ↦ (b, k, σ)(w)` be a smooth family of parameters for the
exponential gluing profile, such that the surface at `w₀` is stable with all its marked points
`M ∪ M*`.  Forgetting the marked points `M*`, with the labels in the list `ls`, defines a map into
the Deligne–Mumford space which is smooth for the structure of the logarithmic gluing profile: in a
short good complex uniformizing family `F'` for this profile it is represented by a smooth germ `μ`. -/
theorem lemma_2_17 [FiniteDimensional ℝ W] (hc : ContinuousClasses L .logarithmic)
    (h218 : Prop_2_18 L) {X' : NodalSurface 0} {𝒟' : SmallDiskStructure X'} {I : Type} [Finite I]
    (ℓ : I → L) {τ : W → DomainPar 𝒟' I} {w₀ : W} (hτ : SmoothInto τ w₀)
    (hg : GoodPoints .exponential (τ w₀)) (ha : (domSurf .exponential ℓ (τ w₀)).Admissible)
    (hs : (domSurf .exponential ℓ (τ w₀)).IsStable) (ls : List L) {β : MarkedSurface L}
    {F' : LocalFamily β} (h' : IsUniformizing .logarithmic F') (hs' : F'.Short .logarithmic)
    (hF' : F'.𝔡.IsComplex) {o₀' : F'.O}
    (h0 : ForgetsAll ls (Moduli.mk _ ha hs) (F'.cls _ h'.adm h'.stable o₀')) :
    ∃ μ : W → F'.O, μ w₀ = o₀' ∧ ContDiffAt ℝ ∞ (fun w => (μ w).1) w₀ ∧
      ∀ᶠ w in 𝓝 w₀, ∃ k k', ForgetsAll ls (Moduli.mk (domSurf .exponential ℓ (τ w)) k k')
        (F'.cls _ h'.adm h'.stable (μ w)) := by
  obtain ⟨𝔡, h𝔡⟩ := prop_2_7 L _ ha hs
  obtain ⟨G, hG, -⟩ := exists_gluingData ha hs 𝔡 isOpen_univ (subset_univ _)
  obtain ⟨F, hF, hsF, h⟩ := exists_isUniformizing_logarithmic hc ha hs G (by rw [hG]; exact h𝔡)
  have hFc : F.𝔡.IsComplex := by
    have e : F.𝔡 = 𝔡 := (congrArg GluingData.𝔡 hF).trans hG
    rw [e]; exact h𝔡.isComplex
  obtain ⟨μ, f, h1, -, h3⟩ := shortUniversalProperty_of_isUniformizing h hsF X' 𝒟' I ℓ
    (toLogPar (τ w₀)) hg.toLogPar (isShort_exponential (τ w₀).1) 0 (F.isoZero .logarithmic)
  have hτ' := hτ.toLogPar
  obtain ⟨h4, -⟩ := h3.self_of_nhds.smooth W _ w₀ rfl hτ'
  obtain ⟨μ', b1, b2, b3⟩ := exists_smooth_forgetsAll hc h218 ls h h' hsF hs' hFc hF'
    (ν := fun w => μ (toLogPar (τ w))) h4 (o₀' := o₀') (by rw [h1, h.cls_zero]; exact h0)
  refine ⟨μ', b1, b2, ?_⟩
  filter_upwards [b3, hτ'.continuousAt.eventually h3] with w c1 c2
  obtain ⟨φ, -⟩ := c2.iso
  have d1 := (h.stable (μ (toLogPar (τ w)))).of_iso φ.symm
  have d2 := (F.admissible h.adm .logarithmic (μ (toLogPar (τ w)))).of_iso φ.symm
  refine ⟨d2, d1, ?_⟩
  have e : Moduli.mk (domSurf .exponential ℓ (τ w)) d2 d1 =
    F.cls _ h.adm h.stable (μ (toLogPar (τ w))) := Moduli.mk_eq_iff.2 ⟨φ⟩
  rw [e]; exact c1

end Lemma217

end GWMemoir.General
