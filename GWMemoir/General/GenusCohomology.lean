import GWMemoir.General.GenusDuality

/-!
# The first cohomology of a closed surface as a space with an alternating form

The pairing `∫_S α ∧ β` of closed `1`-forms descends to the first cohomology `H` of a closed surface,
given by arbitrary local primitives, where it is non-degenerate.  Moreover the locally constant
functions on `S` have as dimension the number of the components, and two finite dimensional spaces
which are related by a linear relation have related dimensions.  These statements are used to compare
the cohomology of a noded surface with that of a glued surface (Memoir, Section 2.1).

## Main results

* `exists_cohomologyPairing`: the non-degenerate alternating form on `H`.
* `finrank_locallyConstant`: the dimension of the space of the locally constant functions.
* `finrank_of_relation`: dimensions and linear relations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-- The class of a closed form. -/
abbrev cohomologyClass (X : NodalSurface m) : cocycles X.S →ₗ[ℝ] FirstCohomology X := (exactIn X).mkQ

lemma cohomologyClass_eq_zero {F : cocycles X.S} :
    cohomologyClass X F = 0 ↔ ∃ G : X.S → ℝ, P1utLift F.1 id G := by
  rw [← mem_exactIn]; exact Submodule.Quotient.mk_eq_zero _

/-- The first cohomology has finite dimension. -/
lemma finite_firstCohomology (X : NodalSurface m) : FiniteDimensional ℝ (FirstCohomology X) :=
  inferInstance

/-- Every class has a smooth representative. -/
lemma exists_smooth_class (h : FirstCohomology X) :
    ∃ F : smoothCocycles X, cohomologyClass X F.1 = h := by
  obtain ⟨F, rfl⟩ := Submodule.mkQ_surjective _ h
  obtain ⟨F', hF', u, hu⟩ := exists_smooth_representative F.2
  refine ⟨⟨⟨F', hF'.1⟩, hF'⟩, ?_⟩
  rw [← sub_eq_zero, ← map_sub]
  refine cohomologyClass_eq_zero.2 ⟨fun z => -u z, fun p => Eventually.of_forall fun q => ?_⟩
  change -u q - (F' p q - F.1 p q) = -u p - (F' p p - F.1 p p)
  rw [hu, hu]; ring

lemma pairForms_smooth_eq_zero {F : X.S → X.S → ℝ} (hF : SmoothCocycle F) {u : X.S → ℝ}
    (hu : P1utLift F id u) {G : X.S → X.S → ℝ} (hG : SmoothCocycle G) :
    pairForms (formOf F) (formOf G) = 0 := by
  have hk : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ u := fun p => (smooth_of_lift hF (hu p)).1
  have hkd : formOf F = differential u := funext fun p => (smooth_of_lift hF (hu p)).2.symm
  rw [hkd, pairForms_differential hk (θ := 0) (isPrimitive_iff.2 fun z => hG.primAt z)]
  have h3 : mulForm u hk (0 : closedTwoForms E2 X.S) = 0 :=
    Subtype.ext (funext fun z => smul_zero _)
  rw [h3, map_zero, neg_zero]

variable (X) in
/-- **The intersection form on the first cohomology of a closed surface** is alternating and
non-degenerate. -/
theorem exists_cohomologyPairing : ∃ β : LinearMap.BilinForm ℝ (FirstCohomology X),
    β.Nondegenerate ∧ β.IsRefl ∧ ∀ F G : smoothCocycles X,
      β (cohomologyClass X F.1) (cohomologyClass X G.1) = pairForms (formOf F.1.1) (formOf G.1.1) := by
  let π : smoothCocycles X →ₗ[ℝ] FirstCohomology X :=
    (cohomologyClass X).comp (smoothCocycles X).subtype
  have hπ : LinearMap.range π = ⊤ := LinearMap.range_eq_top.2 fun h => exists_smooth_class h
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective hπ
  have hs' : ∀ h, π (s h) = h := fun h => LinearMap.congr_fun hs h
  let B := cutPairing (X := X) isClopen_univ
  have hB : ∀ F G, B F G = pairForms (formOf F.1.1) (formOf G.1.1) := fun F G => by
    rw [cutPairing_apply]
    simp only [indicator_univ, one_smul]
  have hskew : ∀ F G, B F G = -B G F := fun F G => by
    rw [hB, hB, ← pairForms_swap G.2.oneSmoothAt F.2.oneSmoothAt]
  have hker : ∀ F, π F = 0 → ∀ G, B F G = 0 := fun F hF G => by
    obtain ⟨u, hu⟩ := cohomologyClass_eq_zero.1 hF
    rw [hB]; exact pairForms_smooth_eq_zero F.2 hu G.2
  have key : ∀ F G, B (s (π F)) (s (π G)) = B F G := fun F G => by
    have h1 : B (s (π F) - F) (s (π G)) = 0 := hker _ (by rw [map_sub, hs', sub_self]) _
    have h2 : B F (s (π G) - G) = 0 := by
      rw [hskew, hker _ (by rw [map_sub, hs', sub_self]), neg_zero]
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
    rw [map_sub, sub_eq_zero] at h2
    rw [h1, h2]
  let β : LinearMap.BilinForm ℝ (FirstCohomology X) := B.compl₁₂ s s
  have hβ : ∀ h h', β h h' = B (s h) (s h') := fun _ _ => rfl
  have hrefl : β.IsRefl := fun h h' h0 => by
    rw [hβ] at h0 ⊢; rw [hskew, h0, neg_zero]
  have hleft : ∀ h, (∀ h', β h h' = 0) → h = 0 := fun h h0 => by
    rw [← hs' h]
    refine cohomologyClass_eq_zero.2 (exact_of_pairing_eq_zero (s h).2 fun lam hl => ?_)
    obtain ⟨G, hG, rfl⟩ := exists_smoothCocycle hl
    have h1 := h0 (π ⟨⟨G, hG.1⟩, hG⟩)
    rw [hβ] at h1
    have h2 := key (s h) ⟨⟨G, hG.1⟩, hG⟩
    rw [hs', h1, hB] at h2
    exact h2.symm
  refine ⟨β, ⟨hleft, fun h h0 => hleft h fun h' => hrefl _ _ (h0 h')⟩, hrefl, fun F G => ?_⟩
  exact (key F G).trans (hB F G)

/-! ## Locally constant functions -/

/-- The locally constant functions on `S`. -/
def locallyConstantFunctions (C : Type*) [TopologicalSpace C] : Submodule ℝ (C → ℝ) where
  carrier := {e | IsLocallyConstant e}
  zero_mem' := IsLocallyConstant.const 0
  add_mem' := fun h h' => h.add h'
  smul_mem' := fun c _ h => h.comp fun t => c * t

lemma mem_locallyConstantFunctions {C : Type*} [TopologicalSpace C] {e : C → ℝ} :
    e ∈ locallyConstantFunctions C ↔ IsLocallyConstant e := Iff.rfl

lemma isLocallyConstant_comp_mk (v : ConnectedComponents X.S → ℝ) :
    IsLocallyConstant fun p : X.S => v (ConnectedComponents.mk p) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun p => by
    filter_upwards [(isClopen_component (X := X) p).isOpen.mem_nhds mem_connectedComponent] with q hq
    rw [ConnectedComponents.coe_eq_coe'.2 hq]

variable (X) in
/-- A function on the set of the components, as a function on `S`. -/
def functionOfComponents :
    (ConnectedComponents X.S → ℝ) →ₗ[ℝ] locallyConstantFunctions X.S where
  toFun v := ⟨fun p => v (ConnectedComponents.mk p), isLocallyConstant_comp_mk v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (X) in
/-- The functions on the set of the components are the locally constant functions. -/
def locallyConstantEquiv :
    (ConnectedComponents X.S → ℝ) ≃ₗ[ℝ] locallyConstantFunctions X.S :=
  LinearEquiv.ofBijective (functionOfComponents X) (by
    constructor
    · intro v w h
      funext C
      obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe C
      exact congrFun (congrArg Subtype.val h) p
    · rintro ⟨e, he⟩
      refine ⟨fun C => e C.out, Subtype.ext (funext fun p => ?_)⟩
      have hp : p ∈ connectedComponent (ConnectedComponents.mk p).out :=
        ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq (ConnectedComponents.mk p)).symm
      exact he.apply_eq_of_isPreconnected isPreconnected_connectedComponent mem_connectedComponent hp)

instance : Module.Finite ℝ (locallyConstantFunctions X.S) :=
  Module.Finite.equiv (locallyConstantEquiv X)

/-- **The dimension of the space of the locally constant functions** is the number of components. -/
theorem finrank_locallyConstant :
    finrank ℝ (locallyConstantFunctions X.S) = Nat.card (ConnectedComponents X.S) := by
  classical
  have : Fintype (ConnectedComponents X.S) := Fintype.ofFinite _
  rw [← (locallyConstantEquiv X).finrank_eq, finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-! ## Dimensions and relations -/

/-- **Dimensions of spaces in relation**: if `R ⊆ A × B` is a linear relation, onto `B`, for which `a`
is determined by `b` up to `I`, and `b` by `a`, then `dim (dom R) = dim B + dim I`. -/
theorem finrank_of_relation {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] (R : Submodule ℝ (A × B)) (P I : Submodule ℝ A)
    (h1 : ∀ b, ((0 : A), b) ∈ R → b = 0) (h2 : ∀ a, a ∈ P ↔ ∃ b, (a, b) ∈ R)
    (h3 : ∀ b, ∃ a, (a, b) ∈ R) (h4 : ∀ a, a ∈ I ↔ (a, (0 : B)) ∈ R) :
    finrank ℝ P = finrank ℝ B + finrank ℝ I := by
  let f : R →ₗ[ℝ] A := (LinearMap.fst ℝ A B).comp R.subtype
  let g : R →ₗ[ℝ] B := (LinearMap.snd ℝ A B).comp R.subtype
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot'.2 fun ⟨⟨a, b⟩, hr⟩ h => by
    have ha : a = 0 := h
    subst ha
    exact Subtype.ext (Prod.ext rfl (h1 b hr))
  have hfP : LinearMap.range f = P := by
    ext a
    rw [h2]
    constructor
    · rintro ⟨⟨⟨a, b⟩, hr⟩, rfl⟩; exact ⟨b, hr⟩
    · rintro ⟨b, hr⟩; exact ⟨⟨(a, b), hr⟩, rfl⟩
  have hg : LinearMap.range g = ⊤ := LinearMap.range_eq_top.2 fun b => by
    obtain ⟨a, ha⟩ := h3 b
    exact ⟨⟨(a, b), ha⟩, rfl⟩
  have e1 := f.finrank_range_add_finrank_ker
  have e2 := g.finrank_range_add_finrank_ker
  rw [hf, hfP, finrank_bot, add_zero] at e1
  rw [hg, finrank_top] at e2
  have hgI : (LinearMap.ker g).map f = I := by
    ext a
    rw [h4]
    constructor
    · rintro ⟨⟨⟨a, b⟩, hr⟩, hb, rfl⟩
      have hb' : b = 0 := hb
      subst hb'; exact hr
    · intro hr; exact ⟨⟨(a, 0), hr⟩, rfl, rfl⟩
  have e3 : finrank ℝ I = finrank ℝ (LinearMap.ker g) := by
    rw [← hgI]
    exact (Submodule.equivMapOfInjective f (LinearMap.ker_eq_bot.1 hf) _).finrank_eq.symm
  omega

end GWMemoir.General
