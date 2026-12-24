import GWMemoir.General.StabilizationMap
import GWMemoir.General.StableCurvesTransitions
import GWMemoir.General.GluedConvergence

/-!
# Families of stabilizations

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 2.17 and Proposition 2.18.

If marked points are forgotten, the surfaces of a uniformizing family may become unstable.  The stable surfaces obtained by
the contraction of the unstable components are, near the centre, the members of a uniformizing family with parameters which
depend smoothly on the parameters of the first family, and the inclusions of the remaining components depend
continuously on the parameters, at the points which are not mapped to nodal points.

* `IsNode`: the nodal points of a glued surface.
* **`StabContinuousAt`**: the continuity of a family of inclusions.
* **`HasStabilizationGerm`**: the smooth germ of parameters, together with the inclusions.
* **`stabilization_germ_unique`**: a germ of isomorphisms between the stable surfaces which is, at one point, compatible with
  a core-continuous family of isomorphisms of the surfaces before the contraction, is compatible with it near this point.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure LocalFamily MarkedSurface

variable {L : Type}

/-! ## 1. Definitions -/

section Def

variable {m : ℕ} {X : NodalSurface m} (𝒟 : SmallDiskStructure X)

/-- `ζ` is a nodal point of the glued surface. -/
def IsNode (c : PlumbingPar X) (ζ : 𝒟.Glued c) : Prop := ∃ x : nodalPts X, c.at' x = 0 ∧ 𝒟.proj c x.1 = ζ

variable {T : Type*} [TopologicalSpace T] (c : T → PlumbingPar X) {κ : GluingProfile} {γ : MarkedSurface L}
  (F' : LocalFamily γ) (μ : T → F'.O) (E : ∀ t, F'.𝒟.Glued (F'.c κ (μ t)) → 𝒟.Glued (c t))

/-- **Continuity of a family of inclusions** `E_t : γ_{μ(t)} → S_{c(t)}` at `t₀`: near every point which is not nodal and is
not mapped to a nodal point, read through lifts, it is a continuous family of maps. -/
def StabContinuousAt (t₀ : T) : Prop :=
  ∀ q ∈ F'.𝒟.dom (F'.c κ (μ t₀)), q ∉ nodalPts γ.X → ¬ IsNode 𝒟 (c t₀) (E t₀ (F'.𝒟.proj (F'.c κ (μ t₀)) q)) →
    ∃ e : T × γ.X.S → X.S, ContinuousAt e (t₀, q) ∧ e (t₀, q) ∉ nodalPts X ∧ ∀ᶠ z in 𝓝 (t₀, q),
      e z ∈ 𝒟.dom (c z.1) ∧ 𝒟.proj (c z.1) (e z) = E z.1 (F'.𝒟.proj (F'.c κ (μ z.1)) z.2)

end Def

/-- **The germ of the stabilization**: near the centre of `F` the surfaces of `F` without the marked points with labels in `S`
have the stabilizations `γ_{μ(o)}` with a smooth map `μ`, and the inclusions depend continuously on `o`. -/
def HasStabilizationGerm {α γ : MarkedSurface L} (κ : GluingProfile) (F : LocalFamily α) (F' : LocalFamily γ) (S : Set L) :
    Prop :=
  ∃ (μ : F.O → F'.O) (E : ∀ o, F'.𝒟.Glued (F'.c κ (μ o)) → F.𝒟.Glued (F.c κ o)), μ 0 = 0 ∧ ∀ᶠ o in 𝓝 (0 : F.O),
    ContinuousAt μ o ∧ (∃ m : F.Param → F'.Param, ContDiffAt ℝ ∞ m o.1 ∧ ∀ᶠ o' in 𝓝 o, (μ o').1 = m o'.1) ∧
      StabilizesTo ((F.surf κ o).eraseSet S) (F'.surf κ (μ o)) (E o) ∧ StabContinuousAt F.𝒟 (F.c κ) F' μ E o

/-! ## 2. Uniqueness -/

private lemma mem_closure_sdiff_finite {X : NodalSurface 0} {O B : Set X.S} (hO : IsOpen O) (hB : B.Finite) {p : X.S}
    (hp : p ∈ O) : p ∈ closure (O \ B) := by
  let φ := chartAt E2 p
  have h1 : NeBot (𝓝[≠] p) := by
    have h2 : Tendsto φ.symm (𝓝[≠] (φ p)) (𝓝[≠] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (φ.continuousAt_symm (φ.map_source (mem_chart_source E2 p))).tendsto
        rw [φ.left_inv (mem_chart_source E2 p)] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (φ.open_target.mem_nhds (φ.map_source (mem_chart_source E2 p)))] with z hz hz' h
        exact hz (by rw [← φ.right_inv hz', h]; rfl)
    exact h2.neBot
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  have h3 : U ∩ (O ∩ (B \ {p})ᶜ) ∈ 𝓝 p := inter_mem hU (inter_mem (hO.mem_nhds hp)
    ((hB.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
  obtain ⟨q, hq, hqp⟩ := h1.nonempty_of_mem (inter_mem (nhdsWithin_le_nhds h3) self_mem_nhdsWithin)
  exact ⟨q, hq.1, hq.2.1, fun h => hq.2.2 ⟨h, hqp⟩⟩

private lemma finite_isNode {m : ℕ} {X : NodalSurface m} (𝒟 : SmallDiskStructure X) (c : PlumbingPar X) :
    {ζ | IsNode 𝒟 c ζ}.Finite :=
  (finite_range fun x : nodalPts X => 𝒟.proj c x.1).subset fun _ ⟨x, _, h⟩ => ⟨x, h⟩

section Unique

variable {κ : GluingProfile} {T : Type} [TopologicalSpace T] {T₂ : Type*} [TopologicalSpace T₂]
  {m₁ m₂ : ℕ} {X₁ : NodalSurface m₁} {X₂ : NodalSurface m₂}
  {𝒟₁ : SmallDiskStructure X₁} {𝒟₂ : SmallDiskStructure X₂} {c₁ : T → PlumbingPar X₁} {c₂ : T₂ → PlumbingPar X₂}
  {γ₁ γ₂ : MarkedSurface L} {F₁ : LocalFamily γ₁} {F₂ : LocalFamily γ₂} {μ₁ : T → F₁.O} {μ₂ : T₂ → F₂.O}
  {E₁ : ∀ t, F₁.𝒟.Glued (F₁.c κ (μ₁ t)) → 𝒟₁.Glued (c₁ t)}
  {E₂ : ∀ t, F₂.𝒟.Glued (F₂.c κ (μ₂ t)) → 𝒟₂.Glued (c₂ t)}
  {ν : T → T₂} {φ : ∀ t, 𝒟₁.Glued (c₁ t) → 𝒟₂.Glued (c₂ (ν t))}
  {ρ : F₁.O → F₂.O} {χ : ∀ o, F₁.𝒟.Glued (F₁.c κ o) → F₂.𝒟.Glued (F₂.c κ (ρ o))} {t₀ : T}

/-- **Uniqueness.**  Let `E_t`, `E'_s` be the inclusions of the stable surfaces `γ_{μ(t)}`, `γ'_{μ'(s)}`, let `φ_t` be a
core-continuous family of maps between the surfaces `S_{c(t)}`, `S'_{c'(ν(t))}` which induces isomorphisms of the stable
surfaces, and let `χ_o : γ_o → γ'_{ρ(o)}` be a core-continuous family of isomorphisms.  If `φ_t ∘ E_t = E'_{ν(t)} ∘ χ_{μ(t)}`
for `t = t₀`, then this is so for all `t` near `t₀`. -/
theorem stabilization_germ_unique (h₂ : IsUniformizing κ F₂) (hμ₁ : ContinuousAt μ₁ t₀) (hν : ContinuousAt ν t₀)
    (hμ₂ : ContinuousAt μ₂ (ν t₀)) (hc₂ : ContinuousAt c₂ (ν t₀)) (hρ : ContinuousAt ρ (μ₁ t₀))
    (hE₁ : StabContinuousAt 𝒟₁ c₁ F₁ μ₁ E₁ t₀) (hE₂ : StabContinuousAt 𝒟₂ c₂ F₂ μ₂ E₂ (ν t₀))
    (hi₁ : Injective (E₁ t₀)) (hi₂ : Injective (E₂ (ν t₀)))
    (hφ : CoreContinuousAt 𝒟₁ 𝒟₂ c₁ (fun t => c₂ (ν t)) φ t₀)
    (hχ : CoreContinuousAt F₁.𝒟 F₂.𝒟 (F₁.c κ) (fun o => F₂.c κ (ρ o)) χ (μ₁ t₀))
    (hχi : ∀ᶠ o in 𝓝 (μ₁ t₀), ∃ g : MarkedSurface.Iso (F₁.surf κ o) (F₂.surf κ (ρ o)), ∀ ζ, g.φ ζ = χ o ζ)
    (hψ : ∀ᶠ t in 𝓝 t₀, ∃ g : MarkedSurface.Iso (F₁.surf κ (μ₁ t)) (F₂.surf κ (μ₂ (ν t))),
      ∀ ζ, E₂ (ν t) (g.φ ζ) = φ t (E₁ t ζ))
    (h0 : ρ (μ₁ t₀) = μ₂ (ν t₀) ∧ ∀ ζ, ∀ q ∈ F₂.𝒟.dom (F₂.c κ (ρ (μ₁ t₀))),
      χ (μ₁ t₀) ζ = F₂.𝒟.proj (F₂.c κ (ρ (μ₁ t₀))) q →
        φ t₀ (E₁ t₀ ζ) = E₂ (ν t₀) (F₂.𝒟.proj (F₂.c κ (μ₂ (ν t₀))) q)) :
    ∀ᶠ t in 𝓝 t₀, ρ (μ₁ t) = μ₂ (ν t) ∧ ∀ ζ, ∀ q ∈ F₂.𝒟.dom (F₂.c κ (ρ (μ₁ t))),
      χ (μ₁ t) ζ = F₂.𝒟.proj (F₂.c κ (ρ (μ₁ t))) q →
        φ t (E₁ t ζ) = E₂ (ν t) (F₂.𝒟.proj (F₂.c κ (μ₂ (ν t))) q) := by
  have hfin : Finite γ₂.Aut := h₂.stable_center
  -- the two isomorphisms of the stable surfaces differ by the canonical isomorphism of some `g`
  let R : γ₂.Aut → T → Prop := fun g t => μ₂ (ν t) = g • ρ (μ₁ t) ∧ ∀ ζ, ∀ q ∈ F₂.𝒟.dom (F₂.c κ (ρ (μ₁ t))),
    χ (μ₁ t) ζ = F₂.𝒟.proj (F₂.c κ (ρ (μ₁ t))) q →
      φ t (E₁ t ζ) = E₂ (ν t) (F₂.𝒟.proj (F₂.c κ (μ₂ (ν t))) (g.1.φ q))
  have hR : ∀ᶠ t in 𝓝 t₀, ∃ g, R g t := by
    filter_upwards [hψ, hμ₁.eventually hχi] with t ⟨ψ, h1⟩ ⟨g', h2⟩
    obtain ⟨g, h3, h4⟩ := h₂.iso _ _ (g'.symm.trans ψ)
    refine ⟨g, h3, fun ζ q hq e => ?_⟩
    have h5 : g'.symm.φ (F₂.𝒟.proj (F₂.c κ (ρ (μ₁ t))) q) = ζ :=
      (congrArg g'.symm.φ ((h2 ζ).trans e)).symm.trans (g'.symm_apply_apply ζ)
    have h6 : ψ.φ ζ = F₂.𝒟.proj (F₂.c κ (μ₂ (ν t))) (g.1.φ q) := by
      rw [← h4 q hq, ← h5]; rfl
    exact (h1 ζ).symm.trans (congrArg (E₂ (ν t)) h6)
  suffices hone : ∀ g, (∃ᶠ t in 𝓝 t₀, R g t) → g = 1 by
    have h4 : ∀ᶠ t in 𝓝 t₀, ∀ g, R g t → g = 1 := by
      refine eventually_all.2 fun g => ?_
      by_cases hg : g = 1
      · exact Eventually.of_forall fun _ _ => hg
      · have := mt (hone g) hg
        rw [not_frequently] at this
        exact this.mono fun t ht h' => absurd h' ht
    filter_upwards [hR, h4] with t ⟨g, hg⟩ h5
    obtain rfl := h5 g hg
    exact ⟨((one_smul _ _).symm.trans hg.1.symm), hg.2⟩
  intro g hfr
  have hdom : ∀ c : PlumbingPar γ₂.X, ∀ q, q ∉ F₂.𝒟.union → q ∈ F₂.𝒟.dom c := fun c q hq =>
    mem_dom_of_not_mem fun x hx => hq (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
  have hnod : ∀ p, p ∉ F₂.𝒟.union → p ∉ nodalPts γ₂.X := fun p hp hn =>
    hp (mem_union.2 ⟨⟨p, hn⟩, self_mem_cdisk ⟨p, hn⟩ zero_le_one⟩)
  have hinj : ∀ c : PlumbingPar γ₂.X, ∀ p q, p ∉ F₂.𝒟.union → q ∉ F₂.𝒟.union → F₂.𝒟.proj c p = F₂.𝒟.proj c q → p = q :=
    fun c p q hp hq h => by
      rcases (proj_eq_iff (hdom c p hp) (hdom c q hq)).1 h with h | ⟨x, h⟩
      · exact h
      · exact absurd (mem_union.2 ⟨x, disk_subset_cdisk _ _ h.2.1⟩) hp
  have hgu : ∀ p, p ∉ F₂.𝒟.union → g.1.φ p ∉ F₂.𝒟.union := fun p hp h' => hp (by
    rw [← F₂.mapsDisks g] at h'
    exact (g.1.φ.injective.mem_set_image).1 h')
  obtain ⟨χ₀, hχ₀⟩ := hχi.self_of_nhds
  -- the exceptional points
  let B : Set γ₂.X.S := {p | p ∉ F₂.𝒟.union ∧
    (IsNode 𝒟₁ (c₁ t₀) (E₁ t₀ (χ₀.symm.φ (F₂.𝒟.proj (F₂.c κ (ρ (μ₁ t₀))) p))) ∨
      IsNode 𝒟₂ (c₂ (ν t₀)) (E₂ (ν t₀) (F₂.𝒟.proj (F₂.c κ (μ₂ (ν t₀))) (g.1.φ p))))}
  have hB : B.Finite := by
    have h1 : {p | p ∉ F₂.𝒟.union ∧
        IsNode 𝒟₁ (c₁ t₀) (E₁ t₀ (χ₀.symm.φ (F₂.𝒟.proj (F₂.c κ (ρ (μ₁ t₀))) p)))}.Finite := by
      refine Finite.of_injOn (f := fun p => E₁ t₀ (χ₀.symm.φ (F₂.𝒟.proj (F₂.c κ (ρ (μ₁ t₀))) p)))
        (fun p hp => hp.2) (fun p hp q hq h => ?_) (finite_isNode 𝒟₁ (c₁ t₀))
      exact hinj _ p q hp.1 hq.1 (χ₀.symm.φ.injective (hi₁ h))
    have h2 : {p | p ∉ F₂.𝒟.union ∧
        IsNode 𝒟₂ (c₂ (ν t₀)) (E₂ (ν t₀) (F₂.𝒟.proj (F₂.c κ (μ₂ (ν t₀))) (g.1.φ p)))}.Finite := by
      refine Finite.of_injOn (f := fun p => E₂ (ν t₀) (F₂.𝒟.proj (F₂.c κ (μ₂ (ν t₀))) (g.1.φ p)))
        (fun p hp => hp.2) (fun p hp q hq h => ?_) (finite_isNode 𝒟₂ (c₂ (ν t₀)))
      exact g.1.φ.injective (hinj _ _ _ (hgu p hp.1) (hgu q hq.1) (hi₂ h))
    refine (h1.union h2).subset ?_
    rintro p ⟨hp, h | h⟩
    exacts [Or.inl ⟨hp, h⟩, Or.inr ⟨hp, h⟩]
  -- it suffices to consider the other points
  suffices key : ∀ p, p ∈ F₂.𝒟.unionᶜ \ B → g.1.φ p = p by
    refine Subtype.ext (NodalSurface.Iso.ext (aut_eq_one F₂.𝒟 g.1 (F₂.mapsDisks g) fun p hp => ?_))
    exact closure_minimal key (isClosed_eq g.1.φ.continuous continuous_id)
      (mem_closure_sdiff_finite isClosed_union.isOpen_compl hB hp)
  rintro p ⟨hp, hpB⟩
  have hp1 : ¬ IsNode 𝒟₁ (c₁ t₀) (E₁ t₀ (χ₀.symm.φ (F₂.𝒟.proj (F₂.c κ (ρ (μ₁ t₀))) p))) := fun h => hpB ⟨hp, Or.inl h⟩
  have hp2 : ¬ IsNode 𝒟₂ (c₂ (ν t₀)) (E₂ (ν t₀) (F₂.𝒟.proj (F₂.c κ (μ₂ (ν t₀))) (g.1.φ p))) := fun h =>
    hpB ⟨hp, Or.inr h⟩
  obtain ⟨p', hp', hn', e'⟩ := exists_lift_of_iso χ₀.1 (hnod p hp) (hdom (F₂.c κ (ρ (μ₁ t₀))) p hp)
  have e1 : χ₀.φ (F₁.𝒟.proj (F₁.c κ (μ₁ t₀)) p') = F₂.𝒟.proj (F₂.c κ (ρ (μ₁ t₀))) p := e'
  have e2 : χ₀.symm.φ (F₂.𝒟.proj (F₂.c κ (ρ (μ₁ t₀))) p) = F₁.𝒟.proj (F₁.c κ (μ₁ t₀)) p' := by
    rw [← e1]; exact χ₀.symm_apply_apply _
  rw [e2] at hp1
  have e3 : χ (μ₁ t₀) (F₁.𝒟.proj (F₁.c κ (μ₁ t₀)) p') = F₂.𝒟.proj (F₂.c κ (ρ (μ₁ t₀))) p := (hχ₀ _).symm.trans e1
  -- the lifts
  obtain ⟨f, f1, f2, f3⟩ := hχ.exists_lift ((F₂.continuous_c κ).continuousAt.comp hρ) hp' hn' (hdom _ p hp) e3.symm
  obtain ⟨e, a1, a2, a3⟩ := hE₁ p' hp' hn' hp1
  obtain ⟨b, b1, b2, b3⟩ := hE₂ (g.1.φ p) (hdom _ _ (hgu p hp)) (hnod _ (hgu p hp)) hp2
  obtain ⟨d, d1, d2, d3⟩ := hφ _ a3.self_of_nhds.1 a2
  -- an ultrafilter
  let l : Filter T := 𝓝 t₀ ⊓ 𝓟 {t | R g t}
  have hl : NeBot l := frequently_mem_iff_neBot.1 hfr
  let 𝒰 := Ultrafilter.of l
  have h𝒰 : (𝒰 : Filter T) ≤ 𝓝 t₀ := (Ultrafilter.of_le l).trans inf_le_left
  have hRg : ∀ᶠ t in (𝒰 : Filter T), R g t := (Ultrafilter.of_le l).trans inf_le_right (mem_principal_self _)
  have hcc : Tendsto (fun t => c₂ (ν t)) 𝒰 (𝓝 (c₂ (ν t₀))) := (hc₂.tendsto.comp hν.tendsto).mono_left h𝒰
  -- the points `y_t`, `x_t`
  have t1 : Tendsto (fun t => (μ₁ t, p')) (𝓝 t₀) (𝓝 (μ₁ t₀, p')) := hμ₁.tendsto.prodMk_nhds tendsto_const_nhds
  have t2 : Tendsto (fun t => f (μ₁ t, p')) (𝓝 t₀) (𝓝 p) := by
    have := f1.tendsto.comp t1
    rwa [f2] at this
  have t3 : Tendsto (fun t => (ν t, g.1.φ (f (μ₁ t, p')))) (𝓝 t₀) (𝓝 (ν t₀, g.1.φ p)) :=
    hν.tendsto.prodMk_nhds ((g.1.φ.continuous.tendsto p).comp t2)
  have t4 : Tendsto (fun t => (t, p')) (𝓝 t₀) (𝓝 (t₀, p')) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have t5 : Tendsto (fun t => (t, e (t, p'))) (𝓝 t₀) (𝓝 (t₀, e (t₀, p'))) := tendsto_id.prodMk_nhds (a1.tendsto.comp t4)
  have A : GluedLim 𝒟₂ 𝒰 (c₂ (ν t₀)) (fun t => c₂ (ν t)) (fun t => φ t (E₁ t (F₁.𝒟.proj (F₁.c κ (μ₁ t)) p')))
      (φ t₀ (E₁ t₀ (F₁.𝒟.proj (F₁.c κ (μ₁ t₀)) p'))) := by
    refine ⟨d (t₀, e (t₀, p')), d3.self_of_nhds.1, d2, ?_, fun t => d (t, e (t, p')),
      (d1.tendsto.comp t5).mono_left h𝒰, ?_⟩
    · rw [d3.self_of_nhds.2, a3.self_of_nhds.2]
    · filter_upwards [h𝒰 (t5.eventually d3), h𝒰 (t4.eventually a3)] with t h1 h2
      rw [h1.2, h2.2]
  have A' : GluedLim 𝒟₂ 𝒰 (c₂ (ν t₀)) (fun t => c₂ (ν t)) (fun t => φ t (E₁ t (F₁.𝒟.proj (F₁.c κ (μ₁ t)) p')))
      (E₂ (ν t₀) (F₂.𝒟.proj (F₂.c κ (μ₂ (ν t₀))) (g.1.φ p))) := by
    refine ⟨b (ν t₀, g.1.φ p), b3.self_of_nhds.1, b2, b3.self_of_nhds.2, fun t => b (ν t, g.1.φ (f (μ₁ t, p'))),
      (b1.tendsto.comp t3).mono_left h𝒰, ?_⟩
    filter_upwards [h𝒰 (t3.eventually b3), h𝒰 (t1.eventually f3), hRg] with t h1 h2 h3
    rw [h1.2]
    exact h3.2 _ _ h2.1 h2.2.symm
  have h1 := gluedLim_unique hcc A A'
  rw [h0.2 _ p (hdom _ p hp) e3] at h1
  exact (hinj _ _ _ hp (hgu p hp) (hi₂ h1)).symm

end Unique

end GWMemoir.General
