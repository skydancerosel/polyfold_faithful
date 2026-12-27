import Polyfold.Chapter15.RestrictedClassGerm

/-!
# Gluing of germs along a compact set in the orbit space

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 12.3 (multisections near the boundary); Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definition 13.2.1 and Theorem 7.3.1.

Let `K` be a set of objects of an ep-groupoid with `|K|` compact. Near each point `p` of `K` a functor `g_p` is given, for instance an sc⁺-multisection, a function, or a choice of coordinates, on an open saturated set `V_p`. If the germs of `g_p` and `g_q` at `q` are equal for all `q ∈ V_p ∩ K`,
then there is one functor over an open saturated neighbourhood of `K` with the germ of `g_p` at every `p ∈ K`.

* **`exists_glue_germs`**: this for functors with values in arbitrary fibres `F(x)`, on which the morphisms act. Only the regularity of the orbit space (Lemma 7.3.5) is used; `K` need not be saturated.
* **`MultisectionGermClass.exists_glue`**: this for the multisections of a class given by germs.
* `exists_glue_fun`: this for functions.
* `exists_glue_witness`: the hypotheses hold for one global multisection and any `K` with `|K|` compact.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Polyfold

noncomputable section

namespace SFT.Perturbation

universe u v

section Groupoid

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] (X : EpGroupoid Obj Mor)

/-- **The set of points at which two functors have the same germ is invariant under morphisms.** -/
theorem eventuallyEq_tgt {F : Obj → Type v} (act : ∀ φ : Mor, F (X.src φ) → F (X.tgt φ)) {V V' : Set Obj} (hV : IsOpen V) (hV' : IsOpen V') {g g' : ∀ x, F x} (hg : ∀ φ, X.src φ ∈ V → g (X.tgt φ) = act φ (g (X.src φ))) (hg' : ∀ φ, X.src φ ∈ V' → g' (X.tgt φ) = act φ (g' (X.src φ)))
    {φ : Mor} (h1 : X.src φ ∈ V) (h2 : X.src φ ∈ V') (h : ∀ᶠ y in 𝓝 (X.src φ), g y = g' y) : ∀ᶠ y in 𝓝 (X.tgt φ), g y = g' y := by
  have e : 𝓝 (X.tgt φ) = map X.tgt (𝓝 φ) := (X.isLocalScDiffeo_tgt.isLocalHomeomorph.map_nhds_eq φ).symm
  rw [e, eventually_map]
  filter_upwards [X.continuous_src.continuousAt.eventually (h.and ((hV.eventually_mem h1).and (hV'.eventually_mem h2)))] with ψ hψ
  rw [hg ψ hψ.2.1, hg' ψ hψ.2.2, hψ.1]

/-- **Gluing of germs.** Let `|K|` be compact, and for `p ∈ K` let `g_p` be a functor over the open saturated set `V_p ∋ p`. If `g_p` and `g_q` have the same germ at `q` for all `q ∈ V_p ∩ K`, there are an open saturated `V₀ ⊇ K` and a functor `G` over `V₀` which near every point of `V₀` is one of the `g_p`,
and which has the germ of `g_p` at every `p ∈ K`. -/
theorem exists_glue_germs {F : Obj → Type v} [∀ x, Nonempty (F x)] (act : ∀ φ : Mor, F (X.src φ) → F (X.tgt φ)) {K : Set Obj} (hK : IsCompact (X.π '' K)) (V : K → Set Obj) (hV : ∀ p, IsOpen (V p)) (hVs : ∀ p, X.IsSaturated (V p)) (hpV : ∀ p, (p : Obj) ∈ V p) (g : K → ∀ x, F x)
    (hg : ∀ p φ, X.src φ ∈ V p → g p (X.tgt φ) = act φ (g p (X.src φ))) (heq : ∀ p q : K, (q : Obj) ∈ V p → ∀ᶠ y in 𝓝 (q : Obj), g p y = g q y) :
    ∃ V₀ : Set Obj, IsOpen V₀ ∧ X.IsSaturated V₀ ∧ K ⊆ V₀ ∧ ∃ G : ∀ x, F x, (∀ φ, X.src φ ∈ V₀ → G (X.tgt φ) = act φ (G (X.src φ))) ∧ (∀ x ∈ V₀, ∃ p, x ∈ V p ∧ ∀ᶠ y in 𝓝 x, G y = g p y) ∧ ∀ p : K, ∀ᶠ y in 𝓝 (p : Obj), G y = g p y := by
  classical
  -- closed neighbourhoods in the orbit space
  have h1 : ∀ p : K, ∃ T : Set X.OrbitSpace, IsClosed T ∧ X.π p ∈ interior T ∧ X.π ⁻¹' T ⊆ V p := fun p => by
    obtain ⟨T, hT, hTc, hTV⟩ := exists_mem_nhds_isClosed_subset ((X.proposition_7_1_8 _ (hV p)).mem_nhds ⟨_, hpV p, rfl⟩)
    exact ⟨T, hTc, mem_interior_iff_mem_nhds.2 hT, (preimage_mono hTV).trans (hVs p).subset⟩
  choose T hTc hpT hTV using h1
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun p : K => interior (T p)) (fun _ => isOpen_interior) (by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_iUnion.2 ⟨⟨z, hz⟩, hpT ⟨z, hz⟩⟩)
  let B : K → Set Obj := fun p => X.π ⁻¹' interior (T p)
  let D : K → Set Obj := fun p => X.π ⁻¹' T p
  have hB : ∀ p, IsOpen (B p) := fun p => isOpen_interior.preimage X.continuous_π
  have hD : ∀ p, IsClosed (D p) := fun p => (hTc p).preimage X.continuous_π
  have hBD : ∀ p, B p ⊆ D p := fun p => preimage_mono interior_subset
  have hπ : ∀ φ : Mor, X.π (X.tgt φ) = X.π (X.src φ) := fun φ => (X.π_eq_π_iff.2 ⟨φ, rfl, rfl⟩).symm
  let S : K → K → Set Obj := fun p q => (D p ∩ D q) ∩ {x | ∀ᶠ y in 𝓝 x, g p y = g q y}ᶜ
  have hS : ∀ p q, IsClosed (S p q) := fun p q => ((hD p).inter (hD q)).inter (isOpen_setOfPred_eventually_nhds).isClosed_compl
  let V₀ : Set Obj := (⋃ p ∈ s, B p) ∩ ⋂ p ∈ s, ⋂ q ∈ s, (S p q)ᶜ
  have hV₀ : IsOpen V₀ := (isOpen_biUnion fun p _ => hB p).inter (isOpen_biInter_finset fun p _ => isOpen_biInter_finset fun q _ => (hS p q).isOpen_compl)
  have hsame : ∀ x ∈ V₀, ∀ p ∈ s, ∀ q ∈ s, x ∈ B p → x ∈ B q → ∀ᶠ y in 𝓝 x, g p y = g q y := fun x hx p hp q hq h1 h2 => by
    by_contra h3
    exact mem_iInter₂.1 (mem_iInter₂.1 hx.2 p hp) q hq ⟨⟨hBD p h1, hBD q h2⟩, h3⟩
  have hsat : ∀ φ, X.src φ ∈ V₀ → X.tgt φ ∈ V₀ := fun φ hφ => by
    refine ⟨?_, mem_iInter₂.2 fun p hp => mem_iInter₂.2 fun q hq hS' => ?_⟩
    · obtain ⟨p, hp, h⟩ := mem_iUnion₂.1 hφ.1
      exact mem_iUnion₂.2 ⟨p, hp, by change X.π (X.tgt φ) ∈ interior (T p); rw [hπ]; exact h⟩
    · have d1 : X.src φ ∈ D p := by change X.π (X.src φ) ∈ T p; rw [← hπ]; exact hS'.1.1
      have d2 : X.src φ ∈ D q := by change X.π (X.src φ) ∈ T q; rw [← hπ]; exact hS'.1.2
      refine mem_iInter₂.1 (mem_iInter₂.1 hφ.2 p hp) q hq ⟨⟨d1, d2⟩, fun h => hS'.2 ?_⟩
      exact eventuallyEq_tgt X act (hV p) (hV q) (hg p) (hg q) (hTV p d1) (hTV q d2) h
  let G : ∀ x, F x := fun x => if hx : ∃ p ∈ s, x ∈ B p then g hx.choose x else Classical.arbitrary _
  have hG : ∀ x ∈ V₀, ∀ p ∈ s, x ∈ B p → ∀ᶠ y in 𝓝 x, G y = g p y := fun x hx p hp hxp => by
    filter_upwards [hV₀.mem_nhds hx, (hB p).mem_nhds hxp] with y hy hyp
    have h : ∃ p ∈ s, y ∈ B p := ⟨p, hp, hyp⟩
    change (if hx : ∃ p ∈ s, y ∈ B p then g hx.choose y else _) = _
    rw [dif_pos h]
    exact (hsame y hy _ h.choose_spec.1 p hp h.choose_spec.2 hyp).self_of_nhds
  have hKV : K ⊆ V₀ := fun z hz => by
    obtain ⟨p, hp, h⟩ := mem_iUnion₂.1 (hs ⟨z, hz, rfl⟩)
    refine ⟨mem_iUnion₂.2 ⟨p, hp, h⟩, mem_iInter₂.2 fun p _ => mem_iInter₂.2 fun q _ hS' => hS'.2 ?_⟩
    filter_upwards [heq p ⟨z, hz⟩ (hTV p hS'.1.1), heq q ⟨z, hz⟩ (hTV q hS'.1.2)] with y a1 a2
    exact a1.trans a2.symm
  refine ⟨V₀, hV₀, X.isSaturated_iff.2 hsat, hKV, G, fun φ hφ => ?_, fun x hx => ?_, fun z => ?_⟩
  · obtain ⟨p, hp, h⟩ := mem_iUnion₂.1 hφ.1
    have h' : X.tgt φ ∈ B p := by change X.π (X.tgt φ) ∈ interior (T p); rw [hπ]; exact h
    rw [(hG _ (hsat φ hφ) p hp h').self_of_nhds, (hG _ hφ p hp h).self_of_nhds, hg p φ (hTV p (hBD p h))]
  · obtain ⟨p, hp, h⟩ := mem_iUnion₂.1 hx.1
    exact ⟨p, hTV p (hBD p h), hG x hx p hp h⟩
  · obtain ⟨p, hp, h⟩ := mem_iUnion₂.1 (hKV z.2).1
    filter_upwards [hG _ (hKV z.2) p hp h, heq p z (hTV p (hBD p h))] with y a1 a2
    exact a1.trans a2

/-- **Gluing of germs of functions** with a property `P` of the germ. -/
theorem exists_glue_fun {R : Type v} [Nonempty R] {P : (Obj → R) → Obj → Prop} (hP : ∀ ⦃g g' : Obj → R⦄ ⦃x⦄, P g x → g' =ᶠ[𝓝 x] g → P g' x) {K : Set Obj} (hK : IsCompact (X.π '' K)) (V : K → Set Obj) (hV : ∀ p, IsOpen (V p)) (hVs : ∀ p, X.IsSaturated (V p)) (hpV : ∀ p, (p : Obj) ∈ V p)
    (g : K → Obj → R) (hg : ∀ p φ, X.src φ ∈ V p → g p (X.tgt φ) = g p (X.src φ)) (hgP : ∀ p, ∀ x ∈ V p, P (g p) x) (heq : ∀ p q : K, (q : Obj) ∈ V p → g p =ᶠ[𝓝 (q : Obj)] g q) :
    ∃ V₀ : Set Obj, IsOpen V₀ ∧ X.IsSaturated V₀ ∧ K ⊆ V₀ ∧ ∃ G : Obj → R, (∀ φ, X.src φ ∈ V₀ → G (X.tgt φ) = G (X.src φ)) ∧ (∀ x ∈ V₀, P G x) ∧ ∀ p : K, G =ᶠ[𝓝 (p : Obj)] g p := by
  obtain ⟨V₀, h1, h2, h3, G, h4, h5, h6⟩ := exists_glue_germs X (F := fun _ => R) (fun _ r => r) hK V hV hVs hpV g hg heq
  refine ⟨V₀, h1, h2, h3, G, h4, fun x hx => ?_, h6⟩
  obtain ⟨p, hp, h⟩ := h5 x hx
  exact hP (hgP p x hp) h

end Groupoid

open SBLocalization

variable {A : SEP.{u}}

theorem eqNear_iff {Λ Λ' : A.W → ℚ≥0} {x : A.Obj} : EqNear Λ Λ' x ↔ ∀ᶠ y in 𝓝 x, (fun u : A.P ⁻¹' {y} => Λ u) = fun u : A.P ⁻¹' {y} => Λ' u := by
  constructor
  · rintro ⟨O, hO, hx, h⟩
    filter_upwards [hO.mem_nhds hx] with y hy
    funext u
    exact h u (by rw [show A.P (u : A.W) = y from u.2]; exact hy)
  · intro h
    obtain ⟨O, hO, hO', hx⟩ := _root_.mem_nhds_iff.1 h
    exact ⟨O, hO', hx, fun w hw => congrFun (hO hw) ⟨w, rfl⟩⟩

/-- **Gluing of multisections along a compact set of the orbit space.** Let `𝒞` be a class of multisections given by germs, `|K|` compact, and for every `p ∈ K` let `Λ^p` be a multisection of the class over the open saturated set `V_p ∋ p`. If `Λ^p` and `Λ^q` agree near `q` for all `p ∈ K`, `q ∈ V_p ∩ K`,
there are an open saturated `V₀ ⊇ K` and a multisection `Λ` of the class over `V₀` which agrees with `Λ^p` near every `p ∈ K`. -/
theorem _root_.Polyfold.SBLocalization.MultisectionGermClass.exists_glue (𝒞 : MultisectionGermClass A) {K : Set A.Obj} (hK : IsCompact (A.X.π '' K)) (V : K → Set A.Obj) (hV : ∀ p, IsOpen (V p)) (hVs : ∀ p, A.X.IsSaturated (V p)) (hpV : ∀ p, (p : A.Obj) ∈ V p) (Λ : K → A.W → ℚ≥0)
    (hΛ : ∀ p, 𝒞.IsOver (V p) (Λ p)) (heq : ∀ p q : K, (q : A.Obj) ∈ V p → EqNear (Λ p) (Λ q) q) :
    ∃ V₀ : Set A.Obj, IsOpen V₀ ∧ A.X.IsSaturated V₀ ∧ K ⊆ V₀ ∧ ∃ Λ₀ : A.W → ℚ≥0, 𝒞.IsOver V₀ Λ₀ ∧ ∀ p : K, EqNear Λ₀ (Λ p) p := by
  obtain ⟨V₀, h1, h2, h3, G, h4, h5, h6⟩ := exists_glue_germs A.X (F := fun x => A.P ⁻¹' {x} → ℚ≥0) (fun φ l u => l ((A.E.fiberMorEquiv φ).symm u)) hK V hV hVs hpV (fun p _ u => Λ p u)
    (fun p φ hφ => funext fun u => by
      obtain ⟨v, rfl⟩ := (A.E.fiberMorEquiv φ).surjective u
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact (hΛ p).1.apply_μ (hVs p) hφ v)
    (fun p q hq => eqNear_iff.1 (heq p q hq))
  let Λ₀ : A.W → ℚ≥0 := fun w => G (A.P w) ⟨w, rfl⟩
  have hΛ₀ : ∀ x (u : A.P ⁻¹' {x}), Λ₀ u = G x u := by
    rintro x ⟨w, rfl⟩
    rfl
  have hE : ∀ p x, (∀ᶠ y in 𝓝 x, G y = fun u : A.P ⁻¹' {y} => Λ p u) → EqNear Λ₀ (Λ p) x := fun p x h => eqNear_iff.2 (h.mono fun y hy => funext fun u => (hΛ₀ y u).trans (congrFun hy u))
  refine ⟨V₀, h1, h2, h3, Λ₀, ⟨?_, fun x hx => ?_⟩, fun p => hE p p (h6 p)⟩
  · rintro ⟨⟨φ, w⟩, hq⟩ hw -
    have hq' : A.P w = A.X.src φ := hq
    have hφ : A.X.src φ ∈ V₀ := by rw [← hq']; exact hw
    let u : A.P ⁻¹' {A.X.src φ} := ⟨w, hq'⟩
    have e1 : Λ₀ (A.E.fiberMorEquiv φ u : A.W) = Λ₀ (u : A.W) := by
      rw [hΛ₀, hΛ₀, h4 φ hφ]
      exact congrArg _ (ContinuousLinearEquiv.symm_apply_apply _ u)
    exact e1
  · obtain ⟨p, hp, h⟩ := h5 x hx
    exact 𝒞.congr ((hΛ p).2 x hp) (hE p x h)

/-- The hypotheses of `MultisectionGermClass.exists_glue` hold: take the trivial multisection near every point of a set `K` with `|K|` compact. -/
theorem exists_glue_witness (𝒞 : MultisectionGermClass A) (K : Set A.Obj) :
    ∃ (V : K → Set A.Obj) (Λ : K → A.W → ℚ≥0), (∀ p, IsOpen (V p)) ∧ (∀ p, A.X.IsSaturated (V p)) ∧ (∀ p, (p : A.Obj) ∈ V p) ∧ (∀ p, 𝒞.IsOver (V p) (Λ p)) ∧ ∀ p q : K, (q : A.Obj) ∈ V p → EqNear (Λ p) (Λ q) q :=
  ⟨fun _ => univ, fun _ => zeroMultisection A, fun _ => isOpen_univ, fun _ => A.X.isSaturated_univ, fun _ => mem_univ _, fun _ => ⟨(isWFunctor_zeroMultisection A).isWFunctorOn _, fun x _ => 𝒞.zero x⟩, fun _ _ _ => ⟨univ, isOpen_univ, mem_univ _, fun _ _ => rfl⟩⟩

end SFT.Perturbation
