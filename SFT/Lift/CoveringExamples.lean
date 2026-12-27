import SFT.Lift.TotalPolyfold

/-!
# Examples of the category of elements

The constructions of `LocalSystem`, `CoveringPolyfold` and `TotalPolyfold` for the translation groupoid `G ⋉ O` of a finite group and a finite `G`-set `F`: the functor `D(x) = F`, `D(g, x) d = g d`.

* `translationFiber F`, **`translationSystem hP F`**: the functor and its local triviality along the tautological uniformizer `G ⋉ O → G ⋉ O`; `Sh Ψ = F` with the given action of `G`.
* **`z3Covering`**: `ℤ/3` acts trivially on `ℝ` and by translation on `F = ℤ/3`. Every point is fixed, so this is a proper polyfold covering functor (Definition 17.8.13). `z3Covering_nondegenerate`: the group acts non-trivially
  on the fibre, every fibre on objects has three elements, and `|∫D| → |C|` is injective.
* **`reflectionTotal`**: `ℤ/2` acts on `ℝ` by `x ↦ -x` and by multiplication on `F = {1, -1}`: the polyfold structure of `∫D`, where the group acts non-trivially both on the base and on the fibre.
  `reflectionTotal_nondegenerate`: it is tame, every object has a uniformizer, and the uniformizers have trivial groups, although `0` has a non-trivial automorphism in `C`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Topology TopologicalSpace
open Polyfold Polyfold.EpGroupoid.Examples Polyfold.GCT Polyfold.GCT.PolyfoldConstruction

noncomputable section

universe u

namespace SFT

namespace LocalSystem

section Translation

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G] {O : Type u} [TopologicalSpace O] [T2Space O] [ParacompactSpace O] [MulAction G O]
  {P : MPolyfold O} (hP : ∀ g : G, P.IsScSmoothMap P fun y => g • y) (F : Type u) [MulAction G F] [Finite F]

omit [Finite F] in
theorem sigmaAct_const (φ : G × O) (e : Σ _ : O, F) (h : e.1 = φ.2) :
    GroupoidalCategory.sigmaAct (V := fun _ : O => F) (GroupoidStr.translation G O).src (GroupoidStr.translation G O).tgt (fun φ => (MulAction.toPerm φ.1 : F ≃ F)) φ e h = ⟨φ.1 • φ.2, φ.1 • e.2⟩ := rfl

/-- **The functor `D(x) = F`, `D(g, x) d = g d`** on `G ⋉ O`, for a `G`-set `F`. -/
def translationFiber : FiberFunctor (GCT.translation G O hP).toGroupoidalCategory where
  V _ := F
  map φ := MulAction.toPerm φ.1
  act_unit e h := by
    refine (sigmaAct_const F _ e h).trans ?_
    obtain ⟨x, d⟩ := e
    change (⟨(1 : G) • x, (1 : G) • d⟩ : Σ _ : O, F) = _
    rw [one_smul, one_smul]
  act_comp φ ψ hφψ e h := by
    have h1 : φ.2 = ψ.1 • ψ.2 := hφψ
    refine (sigmaAct_const F _ e _).trans ?_
    change (⟨(φ.1 * ψ.1) • ψ.2, (φ.1 * ψ.1) • e.2⟩ : Σ _ : O, F) = ⟨φ.1 • φ.2, φ.1 • ψ.1 • e.2⟩
    rw [mul_smul, mul_smul, h1]

/-- The tautological polyfold structure of `G ⋉ O`. -/
abbrev tautStructure : (GCT.translation G O hP).PolyfoldConstruction := twistConstruction hP (TranslationTwist.refl G O)

/-- The action of the group of a uniformizer on `F`. -/
@[instance_reducible]
def actOf : ∀ Φ : (GCT.translation G O hP).LocalUniformizer, Φ = LocalUniformizer.tautological P hP → MulAction Φ.G F
  | _, rfl => (inferInstance : MulAction G F)

theorem equivariantOf : ∀ (Φ : (GCT.translation G O hP).LocalUniformizer) (h : Φ = LocalUniformizer.tautological P hP) (g : Φ.G) (x : Φ.O) (d : F), letI := actOf hP F Φ h
    (translationFiber hP F).act (Φ.functor.mor (g, x)) ((translationFiber hP F).objMk (Φ.obj x) d) (Φ.functor.src_mor (g, x)).symm = (translationFiber hP F).objMk (Φ.obj (g • x)) (g • d)
  | _, rfl, _, _, _ => rfl

theorem locallyConstantOf : ∀ (Φ Φ' : (GCT.translation G O hP).LocalUniformizer) (h : Φ = LocalUniformizer.tautological P hP) (h' : Φ' = LocalUniformizer.tautological P hP),
    letI := twistTopOf hP (TranslationTwist.refl G O) Φ Φ' h h'
    ∀ (a₀ : Φ.Trans Φ') (d d' : F),
      (translationFiber hP F).act a₀.mor ((translationFiber hP F).objMk (Φ.obj a₀.src) d) a₀.src_mor.symm = (translationFiber hP F).objMk (Φ'.obj a₀.tgt) d' →
        ∀ᶠ a : Φ.Trans Φ' in 𝓝 a₀, (translationFiber hP F).act a.mor ((translationFiber hP F).objMk (Φ.obj a.src) d) a.src_mor.symm = (translationFiber hP F).objMk (Φ'.obj a.tgt) d'
  | _, _, rfl, rfl => by
    intro a₀ d d' h
    have hg : Continuous fun a : TwistTrans hP (TranslationTwist.refl G O) => a.mor.1 := continuous_fst.comp (twistHomeomorph hP (TranslationTwist.refl G O)).symm.continuous
    have h1 : a₀.mor.1 • d = d' := congrArg (fun e : Σ _ : O, F => e.2) h
    have h2 : ∀ᶠ a : TwistTrans hP (TranslationTwist.refl G O) in 𝓝 a₀, a.mor.1 = a₀.mor.1 := (hg.tendsto a₀).eventually (Filter.eventually_of_mem ((isOpen_discrete {a₀.mor.1}).mem_nhds rfl) fun _ h => h)
    refine h2.mono fun a ha => ?_
    refine Sigma.ext a.tgt_mor (heq_of_eq ?_)
    change a.mor.1 • d = d'
    rw [ha, h1]

/-- **The local triviality of `D(x) = F`** along the tautological uniformizer of `G ⋉ O`: `Sh Ψ = F` with the given action of `G`. -/
def translationSystem : LocalSystem (tautStructure hP) (translationFiber hP F) where
  Sh _ := F
  act Ψ := actOf hP F Ψ.1 (tautF_eq hP Ψ)
  T _ _ := Equiv.refl F
  equivariant Ψ g x d := equivariantOf hP F Ψ.1 (tautF_eq hP Ψ) g x d
  locallyConstant Ψ Ψ' a₀ d d' h := locallyConstantOf hP F Ψ.1 Ψ'.1 (tautF_eq hP Ψ) (tautF_eq hP Ψ') a₀ d d' h

theorem tautStructure_isCentredAt (hfix : ∀ (g : G) (x : O), g • x = x) (β : O) : ∀ Ψ ∈ (tautStructure hP).F β, Ψ.toUniformizer.IsCentredAt β := by
  intro Ψ hΨ
  obtain rfl : Ψ = _ := hΨ
  exact ⟨β, rfl, fun g => hfix g β⟩

/-- **The proper polyfold covering functor `∫D → G ⋉ O`** for a group `G` which acts trivially on `O` and in any way on the finite nonempty set `F`. -/
def translationCovering [Nonempty F] (hfix : ∀ (g : G) (x : O), g • x = x) :
    ProperPolyfoldCoveringFunctor ((translationSystem hP F).total ((tautStructure hP).hasCoveringUniformizers_of_hasUniformizers (twistConstruction_hasUniformizers hP _))) (GCT.translation G O hP) :=
  haveI : ∀ α, Nonempty ((translationFiber hP F).V α) := fun _ => ‹Nonempty F›
  (translationSystem hP F).coveringFunctor (twistConstruction_hasUniformizers hP _) (tautStructure_isCentredAt hP hfix)

end Translation

/-! ## Two examples -/

/-- **The covering of `ℤ/3 ⋉ ℝ` (trivial action on `ℝ`) with fibre `ℤ/3`**, on which the group acts by translation. -/
def z3Covering := translationCovering isScSmoothMap_z3_smul (Multiplicative (ZMod 3)) fun _ _ => rfl

/-- The group `ℤ/3` acts non-trivially on the fibre, the fibres on objects have three elements, and `|∫D| → |C|` is injective. -/
theorem z3Covering_nondegenerate : (∃ g d : Multiplicative (ZMod 3), g • d ≠ d) ∧ (∀ x : Fin 1 → ℝ, (z3Covering.P.obj ⁻¹' {x}).ncard = 3) ∧ Injective z3Covering.P.orbitMap := by
  refine ⟨⟨Multiplicative.ofAdd 1, 1, by decide⟩, fun x => ?_, fun z z' h => ?_⟩
  · have h1 : z3Covering.P.obj ⁻¹' {x} = range fun d : Multiplicative (ZMod 3) => (⟨x, d⟩ : Σ _ : Fin 1 → ℝ, Multiplicative (ZMod 3)) := by
      ext e
      constructor
      · intro he
        obtain ⟨y, d⟩ := e
        have hy : y = x := he
        subst hy
        exact ⟨d, rfl⟩
      · rintro ⟨d, rfl⟩
        exact (rfl : x = x)
    have h2 : (range fun d : Multiplicative (ZMod 3) => (⟨x, d⟩ : Σ _ : Fin 1 → ℝ, Multiplicative (ZMod 3))).ncard = 3 := by
      have hi : Injective fun d : Multiplicative (ZMod 3) => (⟨x, d⟩ : Σ _ : Fin 1 → ℝ, Multiplicative (ZMod 3)) := fun d d' h => eq_of_heq (Sigma.mk.inj h).2
      rw [← image_univ, ncard_image_of_injective _ hi, ncard_univ, Nat.card_eq_fintype_card]
      rfl
    exact (congrArg ncard h1).trans h2
  · have key : ∀ (x : Fin 1 → ℝ) (d d' : Multiplicative (ZMod 3)), (translationFiber isScSmoothMap_z3_smul (Multiplicative (ZMod 3))).groupoid.Isomorphic ⟨x, d⟩ ⟨x, d'⟩ := fun x d d' =>
      FiberFunctor.isomorphic_iff.2 ⟨(d' * d⁻¹, x), rfl, Sigma.ext rfl (heq_of_eq (inv_mul_cancel_right d' d))⟩
    induction z using Quotient.inductionOn with | h e => ?_
    induction z' using Quotient.inductionOn with | h e' => ?_
    obtain ⟨φ, h1, h2⟩ := (GroupoidStr.π_eq_π_iff _).1 h
    obtain ⟨x, d⟩ := e
    obtain ⟨x', d'⟩ := e'
    have h3 : φ.2 = x := h1
    have h4 : φ.2 = x' := h2
    have h5 : x = x' := h3.symm.trans h4
    subst h5
    exact (GroupoidStr.π_eq_π_iff _).2 (key x d d')

/-- The functor on `ℤ/2 ⋉ ℝ` (`-1` acts by `x ↦ -x`) with values `{1, -1}`, on which the group acts by multiplication. -/
def reflectionSystem : LocalSystem (tautStructure isScSmoothMap_units_smul) (translationFiber isScSmoothMap_units_smul ℤˣ) := translationSystem isScSmoothMap_units_smul ℤˣ

theorem reflection_hcov : (tautStructure isScSmoothMap_units_smul).HasCoveringUniformizers :=
  (tautStructure isScSmoothMap_units_smul).hasCoveringUniformizers_of_hasUniformizers (twistConstruction_hasUniformizers _ _)

/-- **The polyfold structure of `∫D`** over `ℤ/2 ⋉ ℝ` with fibre `{1, -1}`. -/
def reflectionTotal : (reflectionSystem.total reflection_hcov).PolyfoldConstruction := reflectionSystem.totalPolyfold reflection_hcov

theorem reflectionTotal_nondegenerate : reflectionTotal.IsTame ∧ reflectionTotal.HasUniformizers ∧ (∀ Φ : reflectionTotal.Unif, Subsingleton Φ.1.G) ∧
    (∃ φ ∈ GCT.reflection.toGroupoidStr.mor 0 0, φ ≠ GCT.reflection.toGroupoidStr.unit 0) ∧ (∃ g d : ℤˣ, g • d ≠ d) ∧ ∃ (g : ℤˣ) (x : Fin 1 → ℝ), g • x ≠ x := by
  refine ⟨reflectionSystem.totalPolyfold_isTame _ (twistConstruction_isTame _ _ isTame_reflection), reflectionSystem.totalPolyfold_hasUniformizers _ (twistConstruction_hasUniformizers _ _), ?_, GCT.reflection_exists_ne_unit,
    ⟨-1, 1, by decide⟩, LocalUniformizer.reflection_isCentredAt.2⟩
  rintro ⟨Φ, e, ⟨⟨Ψ, α, hΨ⟩, d⟩, -, -, rfl⟩
  obtain rfl : Ψ = _ := hΨ
  have h : ∀ d : ℤˣ, Subsingleton (MulAction.stabilizer ℤˣ d) := fun d => by
    have h1 : ∀ g : MulAction.stabilizer ℤˣ d, g.1 = 1 := fun g => mul_eq_right.1 (show g.1 * d = d from g.2)
    exact ⟨fun g g' => Subtype.ext ((h1 g).trans (h1 g').symm)⟩
  exact h d

end LocalSystem

end SFT
