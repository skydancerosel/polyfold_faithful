import Polyfold.Chapter15.RestrictedClassGerm

/-!
# The solutions of `f(x) = t e`, `Λ(e) > 0`, together with the parameter `t`

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 13.2.1 and §15.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 12.3.

For a multisection `Λ` over an open set `U` and a continuous section `f`, `scaledPairs f Θ U Λ` is the set of the pairs `(x, t)`, `x ∈ U`, `t ∈ Θ`, with `f(x) = t e` and `Λ(e) > 0` for some `e` over `x`. Its first projection is `scaledSol f Θ Λ ∩ U`.

* **`closure_scaledPairs_inter_subset`**, **`exists_isClosed_scaledPairs`**: for closed `Θ` it is relatively closed in `U × ℝ`.
* **`isCompact_image_scaledPairs`**: if `|scaledSol f Θ Λ ∩ U|` is compact and `Θ` is compact, the set of the pairs in the orbit space times `ℝ` is compact.
* `isCompact_image_scaledPairs_witness`: the hypotheses hold for `Λ = 1_{0}`, `Θ = [0, 1]`, if the zeros of `f` are compact in the orbit space.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Polyfold Polyfold.SBLocalization

noncomputable section

namespace SFT.Perturbation

universe u

variable {A : SEP.{u}}

/-- The pairs `(x, t)`, `x ∈ U`, `t ∈ Θ`, with `f(x) = t e` for some `e` over `x` with `Λ(e) > 0`. -/
def scaledPairs (f : A.Obj → A.W) (Θ : Set ℝ) (U : Set A.Obj) (Λ : A.W → ℚ≥0) : Set (A.Obj × ℝ) :=
  {q | q.1 ∈ U ∧ q.2 ∈ Θ ∧ ∃ e : A.P ⁻¹' {q.1}, 0 < Λ e ∧ f q.1 = ((q.2 • e : A.P ⁻¹' {q.1}) : A.W)}

variable {f : A.Obj → A.W} {Θ : Set ℝ} {U : Set A.Obj} {Λ : A.W → ℚ≥0}

/-- The first projection is `scaledSol f Θ Λ ∩ U`. -/
theorem fst_image_scaledPairs : Prod.fst '' scaledPairs f Θ U Λ = scaledSol f Θ Λ ∩ U := by
  ext x
  constructor
  · rintro ⟨⟨x, t⟩, ⟨h1, h2, e, h3⟩, rfl⟩
    exact ⟨⟨t, h2, e, h3⟩, h1⟩
  · rintro ⟨⟨t, h2, e, h3⟩, h1⟩
    exact ⟨(x, t), ⟨h1, h2, e, h3⟩, rfl⟩

/-- The pairs with `t = 1` are the solutions `Λ(f(x)) > 0`. -/
theorem mk_one_mem_scaledPairs (hf : IsSection A.P f) (h1 : (1 : ℝ) ∈ Θ) {x : A.Obj} : (x, (1 : ℝ)) ∈ scaledPairs f Θ U Λ ↔ x ∈ U ∧ 0 < Λ (f x) := by
  constructor
  · rintro ⟨h, -, e, he, h2⟩
    refine ⟨h, ?_⟩
    dsimp only at h2
    rw [h2, one_smul]; exact he
  · rintro ⟨h, he⟩
    exact ⟨h, h1, ⟨f x, hf x⟩, he, by dsimp only; rw [one_smul]⟩

/-- **`{(y, t) | f(y) = t s(y)}` is closed near `x`** for sections `f`, `s` which are continuous near `x`. -/
theorem eq_smul_of_frequently {s : A.Obj → A.W} (hf : IsSection A.P f) (hs : IsSection A.P s) {x : A.Obj} {t : ℝ} (hfc : ContinuousAt f x) (hsc : ContinuousAt s x)
    (h : ∃ᶠ q : A.Obj × ℝ in 𝓝 (x, t), f q.1 = ((q.2 • ⟨s q.1, hs q.1⟩ : A.P ⁻¹' {q.1}) : A.W)) : f x = ((t • ⟨s x, hs x⟩ : A.P ⁻¹' {x}) : A.W) := by
  obtain ⟨c, -, hxc⟩ := StrongBundle.exists_chart_mem A.B x
  have hsrc : ∀ w : A.W, A.P w ∈ c.φ.source → w ∈ c.toPartialEquiv.source := fun w hw => by rw [c.source_eq]; exact hw
  have ho : IsOpen c.toPartialEquiv.source := by rw [c.source_eq]; exact c.φ.isOpen_source.preimage A.B.continuous
  have hc : ∀ g : A.Obj → A.W, IsSection A.P g → ContinuousAt g x → ContinuousAt (fun y => (c (g y)).2) x := fun g hg hgc =>
    continuous_snd.continuousAt.comp (ContinuousAt.comp (f := g) (c.continuousOn_toFun.continuousAt (ho.mem_nhds (hsrc _ (by rw [hg x]; exact hxc)))) hgc)
  have h1 : Tendsto (fun q : A.Obj × ℝ => (c (f q.1)).2 - q.2 • (c (s q.1)).2) (𝓝 (x, t)) (𝓝 ((c (f x)).2 - t • (c (s x)).2)) :=
    ((hc f hf hfc).tendsto.comp (continuous_fst.tendsto (x, t))).sub ((continuous_snd.tendsto (x, t)).smul ((hc s hs hsc).tendsto.comp (continuous_fst.tendsto (x, t))))
  have h2 : (c (f x)).2 - t • (c (s x)).2 = 0 := by
    by_contra hne
    have h3 : ∀ᶠ q : A.Obj × ℝ in 𝓝 (x, t), q.1 ∈ c.φ.source := (continuous_fst.tendsto (x, t)).eventually (c.φ.isOpen_source.mem_nhds hxc)
    obtain ⟨q, hq, hq', hqs⟩ := (h.and_eventually ((h1.eventually (isOpen_ne.mem_nhds hne)).and h3)).exists
    refine hq' ?_
    rw [hq, sub_eq_zero]
    exact (c.fiber_linear _ hqs).map_smul q.2 ⟨s q.1, hs q.1⟩
  have hm : ((t • ⟨s x, hs x⟩ : A.P ⁻¹' {x}) : A.W) ∈ c.toPartialEquiv.source := hsrc _ (by rw [show A.P _ = x from (t • (⟨s x, hs x⟩ : A.P ⁻¹' {x})).2]; exact hxc)
  refine c.toPartialEquiv.injOn (hsrc _ (by rw [hf x]; exact hxc)) hm (Prod.ext ?_ ?_)
  · rw [c.covers _ (hsrc _ (by rw [hf x]; exact hxc)), c.covers _ hm, hf x, show A.P _ = x from (t • (⟨s x, hs x⟩ : A.P ⁻¹' {x})).2]
  · exact (sub_eq_zero.1 h2).trans ((c.fiber_linear x hxc).map_smul t ⟨s x, hs x⟩).symm

/-- **The pairs are relatively closed.** Let `Λ` have local section structures near the points of `U`, let the section `f` be continuous on the open set `U`, and let `Θ` be closed. A limit `(x, t)` of pairs with `x ∈ U` is a pair. -/
theorem closure_scaledPairs_inter_subset (hU : IsOpen U) (hf : IsSection A.P f) (hfc : ContinuousOn f U) (hΘ : IsClosed Θ) (hΛ : ∀ x ∈ U, HasRepNear Λ x) : closure (scaledPairs f Θ U Λ) ∩ U ×ˢ univ ⊆ scaledPairs f Θ U Λ := by
  rintro ⟨x, t⟩ ⟨hcl, hxU, -⟩
  replace hxU : x ∈ U := hxU
  have hfr : ∃ᶠ q in 𝓝 (x, t), q ∈ scaledPairs f Θ U Λ := mem_closure_iff_frequently.1 hcl
  obtain ⟨O, k, s', σ, hO, hxO, hr'⟩ := hΛ x hxU
  have hr := hr'.extendZero
  have hs : ∀ i, IsSection A.P (extendZero O (s' i)) := fun i => isSection_extendZero O _
  have ht : t ∈ Θ := (hΘ.preimage continuous_snd).closure_subset_iff.2 (fun q hq => hq.2.1) hcl
  have h1 : ∃ᶠ q : A.Obj × ℝ in 𝓝 (x, t), ∃ i, f q.1 = ((q.2 • ⟨extendZero O (s' i) q.1, hs i q.1⟩ : A.P ⁻¹' {q.1}) : A.W) := by
    refine (hfr.and_eventually ((continuous_fst.tendsto (x, t)).eventually (hO.mem_nhds hxO))).mono ?_
    rintro q ⟨⟨-, -, e, he, hfe⟩, hqO⟩
    have hm : (e : A.W) ∈ suppAt Λ q.1 := ⟨e.2, he⟩
    rw [hr.suppAt_eq hqO] at hm
    obtain ⟨i, hi⟩ := hm
    exact ⟨i, by rw [hfe, show e = ⟨_, hs i q.1⟩ from Subtype.ext hi.symm]⟩
  obtain ⟨i, -, hi⟩ := (frequently_exists_finite (Set.finite_univ (α := Fin k))).1 (h1.mono fun q ⟨i, hi⟩ => ⟨i, mem_univ i, hi⟩)
  refine ⟨hxU, ht, ⟨_, hs i x⟩, ?_, eq_smul_of_frequently hf (hs i) (hfc.continuousAt (hU.mem_nhds hxU)) ((hr.2.1 i).continuousOn.continuousAt (hO.mem_nhds hxO)) hi⟩
  have hm : extendZero O (s' i) x ∈ suppAt Λ x := by rw [hr.suppAt_eq hxO]; exact ⟨i, rfl⟩
  exact hm.2

/-- The pairs are the intersection of a closed set with `U × ℝ`. -/
theorem exists_isClosed_scaledPairs (hU : IsOpen U) (hf : IsSection A.P f) (hfc : ContinuousOn f U) (hΘ : IsClosed Θ) (hΛ : ∀ x ∈ U, HasRepNear Λ x) : ∃ C : Set (A.Obj × ℝ), IsClosed C ∧ scaledPairs f Θ U Λ = C ∩ U ×ˢ univ :=
  ⟨_, isClosed_closure, Subset.antisymm (fun _ hq => ⟨subset_closure hq, hq.1, mem_univ _⟩) (closure_scaledPairs_inter_subset hU hf hfc hΘ hΛ)⟩

/-- **The pairs are invariant under morphisms**, over a saturated set on which `Λ` is a functor. -/
theorem tgt_mem_scaledPairs (hf : ∀ (φ : A.Mor) (h : A.P (f (A.X.src φ)) = A.X.src φ), f (A.X.tgt φ) = A.E.μ ⟨(φ, f (A.X.src φ)), h⟩) (hfs : IsSection A.P f) (hUs : A.X.IsSaturated U) (hΛ : IsWFunctorOn A U Λ) {φ : A.Mor} {t : ℝ} (h : (A.X.src φ, t) ∈ scaledPairs f Θ U Λ) :
    (A.X.tgt φ, t) ∈ scaledPairs f Θ U Λ := by
  obtain ⟨h1, h2, e, he, hfe⟩ := h
  refine ⟨A.X.isSaturated_iff.1 hUs φ h1, h2, A.E.fiberMor φ e, ?_, ?_⟩
  · rw [A.E.fiberMor_apply, hΛ.apply_μ hUs h1 e]; exact he
  · dsimp only at hfe ⊢
    rw [← map_smul, A.E.fiberMor_apply, hf φ (hfs _)]
    exact A.E.μ_congr (Prod.ext rfl hfe)

/-- **The set of the pairs in the orbit space is compact** if `|scaledSol f Θ Λ ∩ U|` is compact: `U` open and saturated, `Λ` a functor over `U` with local section structures, `f` a section functor which is continuous on `U`, `Θ` compact. -/
theorem isCompact_image_scaledPairs (hU : IsOpen U) (hUs : A.X.IsSaturated U) (hfs : IsSection A.P f) (hf : ∀ (φ : A.Mor) (h : A.P (f (A.X.src φ)) = A.X.src φ), f (A.X.tgt φ) = A.E.μ ⟨(φ, f (A.X.src φ)), h⟩) (hfc : ContinuousOn f U) (hΘ : IsCompact Θ) (hΛ : IsWFunctorOn A U Λ)
    (hrep : ∀ x ∈ U, HasRepNear Λ x) (hK : IsCompact (A.X.π '' (scaledSol f Θ Λ ∩ U))) : IsCompact (Prod.map A.X.π id '' scaledPairs f Θ U Λ) := by
  set P := scaledPairs f Θ U Λ
  set P' := Prod.map A.X.π (id : ℝ → ℝ) '' P
  have hopen : IsOpenMap (Prod.map A.X.π (id : ℝ → ℝ)) := IsOpenMap.prodMap (fun V hV => A.X.proposition_7_1_8 V hV) IsOpenMap.id
  -- the pairs over the points of `U` which do not belong to the set
  let N : Set (A.X.OrbitSpace × ℝ) := Prod.map A.X.π id '' ((closure P)ᶜ ∩ U ×ˢ univ)
  have hN : IsOpen N := hopen _ (isClosed_closure.isOpen_compl.inter (hU.prod isOpen_univ))
  have e : P' = ((A.X.π '' (scaledSol f Θ Λ ∩ U)) ×ˢ Θ) ∩ Nᶜ := by
    ext ⟨z, t⟩
    constructor
    · rintro ⟨⟨x, t'⟩, hq, hz⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
      refine ⟨⟨⟨x, ⟨⟨t', hq.2.1, hq.2.2⟩, hq.1⟩, rfl⟩, hq.2.1⟩, ?_⟩
      rintro ⟨⟨y, t''⟩, ⟨h1, -⟩, h2⟩
      obtain ⟨h3, h4⟩ := Prod.mk.inj h2
      obtain ⟨φ, rfl, rfl⟩ := A.X.π_eq_π_iff.1 h3.symm
      replace h4 : t'' = t' := h4
      subst h4
      exact h1 (subset_closure (tgt_mem_scaledPairs hf hfs hUs hΛ hq))
    · rintro ⟨⟨⟨x, ⟨-, hxU⟩, rfl⟩, -⟩, h⟩
      refine ⟨(x, t), closure_scaledPairs_inter_subset hU hfs hfc hΘ.isClosed hrep ⟨?_, hxU, mem_univ _⟩, rfl⟩
      by_contra hc
      exact h ⟨(x, t), ⟨hc, hxU, mem_univ _⟩, rfl⟩
  rw [e]
  exact (hK.prod hΘ).inter_right hN.isClosed_compl

/-- For an sc-Fredholm section functor. -/
theorem isCompact_image_scaledPairs' (hU : IsOpen U) (hUs : A.X.IsSaturated U) (hf : A.E.IsScFredholmSectionFunctor f) (hΘ : IsCompact Θ) (hΛ : IsWFunctorOn A U Λ) (hrep : ∀ x ∈ U, HasRepNear Λ x) (hK : IsCompact (A.X.π '' (scaledSol f Θ Λ ∩ U))) :
    IsCompact (Prod.map A.X.π id '' scaledPairs f Θ U Λ) :=
  isCompact_image_scaledPairs hU hUs hf.1.1.1 (fun φ _ => hf.1.2 φ) (continuousOn_univ.1 hf.1.1.2.continuousOn).continuousOn hΘ hΛ hrep hK

/-- The hypotheses hold for the trivial multisection over the whole space, if the zeros of `f` are compact in the orbit space. -/
theorem isCompact_image_scaledPairs_witness (hf : A.E.IsScFredholmSectionFunctor f) (hK : IsCompact (A.X.π '' {x | IsZeroAt A.P f x})) : IsCompact (Prod.map A.X.π id '' scaledPairs f (Icc 0 1) univ (zeroMultisection A)) := by
  have h1 : ∀ x ∈ (univ : Set A.Obj), HasRepNear (zeroMultisection A) x := fun x _ => (isScPlusMultisection_zeroMultisection A).hasRepNear x
  refine isCompact_image_scaledPairs' isOpen_univ A.X.isSaturated_univ hf isCompact_Icc ((isWFunctor_zeroMultisection A).isWFunctorOn _) h1 ?_
  convert hK using 2
  ext x
  exact ⟨fun h => isZeroAt_of_mem_scaledSol_zero h.1, fun h => ⟨mem_scaledSol_of_isZeroAt h (h1 x (mem_univ x)), mem_univ x⟩⟩

end SFT.Perturbation
