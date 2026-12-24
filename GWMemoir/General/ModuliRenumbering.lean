import GWMemoir.General.ModuliRenumberingFamilies
import GWMemoir.General.ModelFunctors
import GWMemoir.General.RenumberingCohomology

/-!
# The action of the symmetric group on `M̄_{g,m}`

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1–2.2, Theorem 1.8, Theorem
1.12.

A permutation `σ` of `{1, …, m}` defines the map `[S, j, (z_i), D] ↦ [S, j, (z_{σ(i)}), D]` of the space `M̄_{g,m}`.  It is given by a
functor of the category of stable noded surfaces which carries universal families to universal families with the same parameters;
hence it is sc-smooth.  Since `(z_{σ(i)})_i` in the numbering `τ` is `(z_{σ(τ(i))})_i`, the maps satisfy `R_τ ∘ R_σ = R_{στ}`.

* `curveRenumbering`: the functor; `CurveGerm.permuted`: the germs of transitions correspond;
* `TypeFamily`, `typeFamilies`: the covering of `M̄_{g,m}` by all universal families of surfaces of type `(g, m)`;
* `typeRenumbering`: the functor of the model of this covering;
* **`moduliRenumbering`**: the sc-smooth map `R_σ : M̄_{g,m} → M̄_{g,m}`; `toFun_moduliRenumbering`;
* **`moduliRenumbering_pullback_mul`**, **`moduliRenumbering_pullback_one`**, `moduliRenumbering_pullback_inv`: the action on forms;
* **`renumberClass`**: the action on the de Rham cohomology of `M̄_{g,m}`; `renumberClass_mul`, `renumberClass_one`,
  `renumberClassEquiv`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.MPolyfold GroupoidStr

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure NodalSurface LocalFamily MarkedSurface

/-! ## 1. The functor -/

section Functor

variable {L : Type} (σ : Equiv.Perm L)

/-- The names in the other numbering. -/
def permutedCurveName : StableCurveName L → StableCurveName L :=
  Option.map fun x => ⟨x.1.permuted σ, x.2.1.permuted σ, x.2.2⟩

/-- The surface in the other numbering. -/
def permutedCurve (a : StableCurveObj L) : StableCurveObj L := (a.1.permuted σ, permutedCurveName σ a.2)

/-- The morphisms. -/
def permutedCurveMor (φ : (stableCurves L).Mor) : (stableCurves L).Mor :=
  stableCurveMor (a := permutedCurve σ (show StableCurveMor L from φ).1) (b := permutedCurve σ (show StableCurveMor L from φ).2.1)
    ((show StableCurveMor L from φ).2.2.permuted σ)

/-- **The functor `R_σ`** of the category of stable noded surfaces. -/
def curveRenumbering : Anafunctor.{1, 1} (stableCurves L).toGroupoidStr (stableCurves L).toGroupoidStr where
  St := StableCurveObj L
  base s := s
  obj s := permutedCurve σ s
  mor φ _ _ := permutedCurveMor σ φ
  src_mor φ s t hs _ := (congrArg (permutedCurve σ) hs).symm
  tgt_mor φ s t _ ht := (congrArg (permutedCurve σ) ht).symm
  mor_comp := by
    rintro ⟨b', c, g⟩ ⟨a, b, f⟩ _ _ _ (h : b' = b) - - -
    subst h
    exact (congrArg (permutedCurveMor σ) (stableCurveComp_mk g f)).trans
      (stableCurveComp_mk (a := permutedCurve σ a) (b := permutedCurve σ b') (c := permutedCurve σ c) (g.permuted σ) (f.permuted σ)).symm
  mor_unit _ := rfl

variable {κ : GluingProfile} {α β : MarkedSurface L} {F : LocalFamily α} {F' : LocalFamily β}

/-- The transitions in the other numbering. -/
def permutedTransition (h : IsUniformizing κ F) (h' : IsUniformizing κ F') (a : h.uniformizer.Trans h'.uniformizer) :
    (h.permuted σ).uniformizer.Trans (h'.permuted σ).uniformizer :=
  ⟨a.src, permutedCurveMor σ a.mor, a.tgt, congrArg (permutedCurve σ) a.src_mor, congrArg (permutedCurve σ) a.tgt_mor⟩

/-- **The germs of transitions correspond.** -/
theorem IsUniformizing.CurveGerm.permuted {h : IsUniformizing κ F} {h' : IsUniformizing κ F'}
    {Φ : h.uniformizer.O → h.uniformizer.Trans h'.uniformizer} {V : Set h.uniformizer.O} (hΦ : CurveGerm h h' Φ V) :
    CurveGerm (h.permuted σ) (h'.permuted σ) (fun q => permutedTransition σ h h' (Φ q)) V := by
  intro o₀ ho₀
  obtain ⟨μ, f, he⟩ := hΦ o₀ ho₀
  refine ⟨μ, f, Filter.Eventually.mono he fun o ho => ⟨ho.1.permuted σ, ?_⟩⟩
  obtain ⟨φ, h1, h2⟩ := ho.2
  exact ⟨φ.permuted σ, h1, congrArg (permutedTransition σ h h') h2⟩

end Functor

/-! ## 2. The lifts -/

section Lifts

variable {L : Type} (σ : Equiv.Perm L) {κ : GluingProfile} (DC : OrbifoldData (stableCurveUniformizers L κ) (curveCS L κ))
  {α β : MarkedSurface L} {F : LocalFamily α} {F' : LocalFamily β}

/-- **The local lift of `R_σ`** on a universal family: the identity of the parameters. -/
def renumberingLift (h : IsUniversalFamily κ F) :
    LocalLift (S := DC.construction) (curveRenumbering σ) DC.construction (h.constructionUnif DC) where
  target := (h.permuted σ).constructionUnif DC
  V := univ
  isOpen := isOpen_univ
  f x := x
  smooth := by
    have h1 : F.curvePolyfold.IsScSmoothMap F.curvePolyfold id := MPolyfold.isScSmoothMap_id
    exact h1
  s x := h.toIsUniformizing.curveObj (h.toIsUniformizing.curvePar x)
  base_s _ _ := rfl
  obj_s _ _ := rfl

private lemma continuousAt_map_src' {C : GroupoidalCategory.{1}} (B : C.BasicConstruction) {F : B.U.TransitionData}
    (hF : (⟦F⟧ : B.U.TransitionConstruction) = B.𝓕) (Ψ Ψ' : B.U.Unif) (h : Ψ.1.Trans Ψ'.1) :
    ContinuousAt (Y := B.M Ψ Ψ') (fun q => F.map Ψ Ψ' h q) h.src :=
  (((B.proposition_19_3_4 hF Ψ Ψ').2.1 h).1).continuousAt ((F.isOpen_dom Ψ Ψ' h).mem_nhds (F.mem_dom Ψ Ψ' h))

/-- **The lifts are compatible with the transitions.** -/
theorem isContinuous_renumberingLift (h : IsUniversalFamily κ F) (h' : IsUniversalFamily κ F') :
    (renumberingLift σ DC h).IsContinuous (renumberingLift σ DC h') := by
  refine LocalLift.isContinuous_of_germs _ _ fun a₀ h₁ h₂ => ?_
  let Ψ₁ : (stableCurveUniformizers L κ).Unif := ⟨_, _, h.uniformizer_mem⟩
  let Ψ₂ : (stableCurveUniformizers L κ).Unif := ⟨_, _, h'.uniformizer_mem⟩
  let Ψ₁' : (stableCurveUniformizers L κ).Unif := ⟨_, _, (h.permuted σ).uniformizer_mem⟩
  let Ψ₂' : (stableCurveUniformizers L κ).Unif := ⟨_, _, (h'.permuted σ).uniformizer_mem⟩
  let a : Ψ₁.1.Trans Ψ₂.1 := a₀
  let b₀ : Ψ₁'.1.Trans Ψ₂'.1 := permutedTransition σ h.toIsUniformizing h'.toIsUniformizing a
  obtain ⟨S, -, hS, haS, hΦ0, hsrc, -, hcs⟩ := DC.T_germ (Ψ := Ψ₁) (Ψ' := Ψ₂) a
  obtain ⟨S', -, hS', hbS, hΦ0', -, -, hcs'⟩ := DC.T_germ (Ψ := Ψ₁') (Ψ' := Ψ₂') b₀
  have k1 := IsUniformizing.CurveGerm.permuted σ ((curveCS_iff h h' _ _).1 hcs).2
  have k2 := ((curveCS_iff (h.permuted σ) (h'.permuted σ) _ _).1 hcs').2
  have key := IsUniformizing.CurveGerm.eventuallyEq k1 k2 (o₀ := (h.toIsUniformizing.permuted σ).curvePar a₀.src) haS hbS
    ((congrArg (permutedTransition σ h.toIsUniformizing h'.toIsUniformizing) hΦ0).trans hΦ0'.symm)
  refine ⟨fun q => DC.T.map Ψ₁ Ψ₂ a q, fun q => DC.T.map Ψ₁' Ψ₂' b₀ q, hΦ0,
    continuousAt_map_src' (basicOf (stableCurveUniformizers L κ) DC.T) (F := DC.T) rfl Ψ₁ Ψ₂ a,
    Filter.eventually_of_mem (hS.mem_nhds haS) hsrc,
    continuousAt_map_src' (basicOf (stableCurveUniformizers L κ) DC.T) (F := DC.T) rfl Ψ₁' Ψ₂' b₀, ?_⟩
  have key' := ((h.toIsUniformizing.permuted σ).continuous_curvePar.tendsto a₀.src).eventually key
  filter_upwards [key'] with q hq hq'
  refine Eq.trans ?_ hq
  exact TransitionSet.ext rfl rfl rfl

end Lifts

/-! ## 3. The covering by all universal families -/

section TypeSurfaces

variable (g : ℤ) (m : ℕ)

/-- **A universal family of surfaces of type `(g, m)`** with ordered marked points. -/
structure TypeFamily where
  γ : MarkedSurface (Fin m)
  F : LocalFamily γ
  universal : IsUniversalFamily .logarithmic F
  mem : ∀ o, universal.toIsUniformizing.curveObj o ∈ typeCurves g m

variable {g m}

/-- The surfaces of type `(g, m)` in the other numbering. -/
theorem permutedCurve_mem (σ : Equiv.Perm (Fin m)) {a : StableCurveObj (Fin m)} (h : a ∈ typeCurves g m) :
    permutedCurve σ a ∈ typeCurves g m :=
  permuteModuli_mem_typeSet (n := fun _ => 1) σ (show Moduli.mk a.1.surf a.1.adm a.1.stable ∈ _ from h)

/-- The family in the other numbering. -/
def TypeFamily.permuted (σ : Equiv.Perm (Fin m)) (G : TypeFamily g m) : TypeFamily g m :=
  ⟨G.γ.permuted σ, G.F.permuted σ, G.universal.permuted σ, fun o => permutedCurve_mem σ (G.mem o)⟩

lemma TypeFamily.permuted_permuted (σ τ : Equiv.Perm (Fin m)) (G : TypeFamily g m) : (G.permuted σ).permuted τ = G.permuted (σ * τ) := rfl

lemma TypeFamily.permuted_one (G : TypeFamily g m) : G.permuted 1 = G := rfl

/-- The polyfold construction of `M̄_{g,m}`. -/
abbrev typeCurvesConstruction (g : ℤ) (m : ℕ) :
    ((stableCurves_orbifoldData (Fin m) .logarithmic).gctOn (typeCurves g m)).PolyfoldConstruction :=
  (stableCurves_orbifoldData (Fin m) .logarithmic).constructionOn (isOpen_typeCurves (m := m) g)

/-- The family as a uniformizer for `M̄_{g,m}`. -/
def TypeFamily.unif (G : TypeFamily g m) : (typeCurvesConstruction g m).Unif :=
  SubGCT.unifOn (isOpen_typeCurves (m := m) g) (stableCurves_orbifoldData (Fin m) .logarithmic).construction
    (G.universal.constructionUnif (stableCurves_orbifoldData (Fin m) .logarithmic))
    (fun q => G.mem (G.universal.toIsUniformizing.curvePar q))

variable (g m) in
/-- **The covering of `M̄_{g,m}` by all universal families** of surfaces of type `(g, m)`. -/
def typeFamilies : (typeCurvesConstruction g m).CoveringFamily where
  ι := TypeFamily g m
  Ψ := TypeFamily.unif
  cover := eq_univ_of_forall fun z => by
    obtain ⟨a, rfl⟩ := ((stableCurves_orbifoldData (Fin m) .logarithmic).gctOn (typeCurves g m)).toGroupoidStr.surjective_π z
    have ha : Moduli.mk (show StableCurveObj (Fin m) from a.1).1.surf (show StableCurveObj (Fin m) from a.1).1.adm
      (show StableCurveObj (Fin m) from a.1).1.stable ∈ typeSet g fun _ => 1 := a.2
    obtain ⟨F, hF⟩ := hasUniversalFamilies (Fin m) .logarithmic _ (show StableCurveObj (Fin m) from a.1).1.adm
      (show StableCurveObj (Fin m) from a.1).1.stable
    obtain ⟨F', h', hw⟩ := hF.exists_within (isOpen_typeSet_moduli g fun _ => 1) ha
    refine mem_iUnion.2 ⟨⟨_, F', h', hw⟩, (GCT.LocalUniformizer.mem_footprint_iff _).2 ⟨(ULift.up 0 : ULift.{1} F'.O), ?_⟩⟩
    exact (stableCurves_orbifoldData (Fin m) .logarithmic).gct.toGroupoidStr.injective_orbitMap_fullSubInclusion (typeCurves g m)
      ((stableCurves_π_eq_iff _ _).2 ⟨(F'.isoZero .logarithmic).symm⟩)

/-- The functor `R_σ` on the surfaces of type `(g, m)`. -/
abbrev typeCurveRenumbering (g : ℤ) (σ : Equiv.Perm (Fin m)) :
    Anafunctor.{1, 1} ((stableCurves_orbifoldData (Fin m) .logarithmic).gctOn (typeCurves g m)).toGroupoidStr
      ((stableCurves_orbifoldData (Fin m) .logarithmic).gctOn (typeCurves g m)).toGroupoidStr :=
  (curveRenumbering σ).restrict (C := (stableCurves_orbifoldData (Fin m) .logarithmic).gct)
    (C' := (stableCurves_orbifoldData (Fin m) .logarithmic).gct) fun _ h => permutedCurve_mem σ h

/-- The lift on a family. -/
def TypeFamily.lift (σ : Equiv.Perm (Fin m)) (G : TypeFamily g m) :
    LocalLift (typeCurveRenumbering g σ) (typeCurvesConstruction g m) G.unif :=
  (renumberingLift σ (stableCurves_orbifoldData (Fin m) .logarithmic) G.universal).restrict (isOpen_typeCurves (m := m) g)
    (isOpen_typeCurves (m := m) g) (fun _ h => permutedCurve_mem σ h) (fun q => G.mem (G.universal.toIsUniformizing.curvePar q))
    (fun q => permutedCurve_mem σ (G.mem (G.universal.toIsUniformizing.curvePar q)))
    (fun q => G.mem (G.universal.toIsUniformizing.curvePar q))

theorem TypeFamily.isContinuous_lift (σ : Equiv.Perm (Fin m)) (G G' : TypeFamily g m) : (G.lift σ).IsContinuous (G'.lift σ) :=
  (isContinuous_renumberingLift σ (stableCurves_orbifoldData (Fin m) .logarithmic) G.universal G'.universal).restrict _ _ _ _ _ _

/-- **The functor `R_σ` of the model** of the covering: `(F, o) ↦ (F^σ, o)`. -/
def typeRenumbering (g : ℤ) (σ : Equiv.Perm (Fin m)) :
    FamilyLift (typeCurveRenumbering g σ) (typeFamilies g m).Ψ (typeFamilies g m).Ψ where
  e := TypeFamily.permuted σ
  f G := (G.lift σ).f
  smooth G := (G.lift σ).smooth
  s G := (G.lift σ).s
  base_s G q := (G.lift σ).base_s q (mem_univ _)
  obj_s G q := (G.lift σ).obj_s q (mem_univ _)
  continuous G G' := (G.isContinuous_lift σ G').comp
    (continuous_id.subtype_mk fun _ => ⟨mem_univ _, mem_univ _⟩)

/-! ## 4. The sc-smooth map -/

variable (g : ℤ) (σ τ : Equiv.Perm (Fin m))

/-- **The map `[S, j, (z_i), D] ↦ [S, j, (z_{σ(i)}), D]`** of the space `M̄_{g,m}`. -/
def permuteModuliBar : ModuliBar g m → ModuliBar g m := fun z =>
  ⟨permuteModuli σ z.1, permuteModuli_mem_typeSet (n := fun _ => 1) σ z.2⟩

/-- (ZHOU) for the construction of `M̄_{g,m}`. -/
theorem isZhou_typeCurves : (typeCurvesConstruction g m).IsZhou :=
  (stableCurves_orbifoldData (Fin m) .logarithmic).isZhou_on (isOpen_typeCurves (m := m) g)
    (exists_unif_curvesIn (hasUniversalFamilies (Fin m) .logarithmic) (isOpen_typeSet_moduli g fun _ => 1))

/-- The orbit space of the surfaces of type `(g, m)` is `M̄_{g,m}`. -/
abbrev typeCurvesHomeomorph (g : ℤ) (m : ℕ) :
    ((stableCurves_orbifoldData (Fin m) .logarithmic).gctOn (typeCurves g m)).toGroupoidStr.OrbitSpace ≃ₜ ModuliBar g m :=
  openModuliHomeomorph (stableCurves_orbifoldData (Fin m) .logarithmic) (isOpen_typeSet_moduli g fun _ => 1)

/-- **The sc-smooth map `R_σ : M̄_{g,m} → M̄_{g,m}`**, `[S, j, (z_i), D] ↦ [S, j, (z_{σ(i)}), D]`. -/
def moduliRenumbering : PolyfoldClass.ScMap (moduliBarClass .logarithmic g m) (moduliBarClass .logarithmic g m) :=
  (typeRenumbering g σ).scMap (c := typeFamilies g m) (c' := typeFamilies g m) (isZhou_typeCurves g) (isZhou_typeCurves g)
    (typeCurvesHomeomorph g m) (typeCurvesHomeomorph g m) rfl rfl (f := permuteModuliBar g σ) fun _ _ => rfl

theorem toFun_moduliRenumbering : (moduliRenumbering g σ).toFun = permuteModuliBar g σ := rfl

/-- **The value of `R_σ`** at the class of `(S, j, (z_i), D)` is the class of `(S, j, (z_{σ(i)}), D)`. -/
theorem toFun_moduliRenumbering_mk (α : MarkedSurface (Fin m)) (h : α.Admissible) (h' : α.IsStable)
    (hα : Moduli.mk α h h' ∈ typeSet g fun _ => 1) :
    ((moduliRenumbering g σ).toFun ⟨Moduli.mk α h h', hα⟩).1 = Moduli.mk (α.permuted σ) (h.permuted σ) (h'.permuted σ) := rfl

variable {g}

/-- A form on `M̄_{g,m}` on the model of all universal families. -/
abbrev formOnFamilies {k : ℕ} (β : PolyfoldClass.ScForm (moduliBarClass .logarithmic g m) k) :
    ((typeCurvesConstruction g m).modelEP (typeFamilies g m).Ψ).epFormsInfty k :=
  formOn (isZhou_typeCurves g) (typeCurvesHomeomorph g m) rfl (typeFamilies g m) β

/-- **The pull-back by `R_σ`** is on the model the pull-back by the functor `(F, o) ↦ (F^σ, o)`. -/
theorem formOnFamilies_pullback {k : ℕ} (β : PolyfoldClass.ScForm (moduliBarClass .logarithmic g m) k) :
    formOnFamilies ((moduliRenumbering g σ).pullback k β) = EP.epFormsInftyPullback (typeRenumbering g σ).functor k (formOnFamilies β) :=
  (typeRenumbering g σ).isPullback_scMap (c := typeFamilies g m) (c' := typeFamilies g m) (isZhou_typeCurves g) (isZhou_typeCurves g)
    (typeCurvesHomeomorph g m) (typeCurvesHomeomorph g m) rfl rfl (fun _ _ => rfl) β

private lemma formOnFamilies_injective (k : ℕ) :
    Injective (formOnFamilies : PolyfoldClass.ScForm (moduliBarClass .logarithmic g m) k → _) :=
  formOn_injective _ _ _ _

/-- **`R_σ^* ∘ R_τ^* = R_{στ}^*`** on forms. -/
theorem moduliRenumbering_pullback_mul {k : ℕ} (β : PolyfoldClass.ScForm (moduliBarClass .logarithmic g m) k) :
    (moduliRenumbering g σ).pullback k ((moduliRenumbering g τ).pullback k β) = (moduliRenumbering g (σ * τ)).pullback k β := by
  refine formOnFamilies_injective k ((formOnFamilies_pullback σ _).trans ?_)
  refine (congrArg _ (formOnFamilies_pullback τ β)).trans (Eq.trans ?_ (formOnFamilies_pullback (σ * τ) β).symm)
  exact epFormsInftyPullback_triangle (A := (typeCurvesConstruction g m).modelEP (typeFamilies g m).Ψ)
    (B := (typeCurvesConstruction g m).modelEP (typeFamilies g m).Ψ) (D := (typeCurvesConstruction g m).modelEP (typeFamilies g m).Ψ)
    (F := (typeRenumbering g σ).functor) (G := (typeRenumbering g τ).functor) (K := (typeRenumbering g (σ * τ)).functor)
    (fun _ => rfl) (formOnFamilies β)

/-- **`R_1^* = 1`** on forms. -/
theorem moduliRenumbering_pullback_one {k : ℕ} (β : PolyfoldClass.ScForm (moduliBarClass .logarithmic g m) k) :
    (moduliRenumbering g (1 : Equiv.Perm (Fin m))).pullback k β = β := by
  refine formOnFamilies_injective k ((formOnFamilies_pullback 1 β).trans ?_)
  exact epFormsInftyPullback_of_obj_eq (A := (typeCurvesConstruction g m).modelEP (typeFamilies g m).Ψ)
    (F := (typeRenumbering g 1).functor) (fun _ => rfl) (formOnFamilies β)

/-- The maps `R_σ` and `R_{σ⁻¹}` are inverse to each other on forms. -/
theorem moduliRenumbering_pullback_inv {k : ℕ} (β : PolyfoldClass.ScForm (moduliBarClass .logarithmic g m) k) :
    (moduliRenumbering g σ).pullback k ((moduliRenumbering g σ⁻¹).pullback k β) = β := by
  rw [moduliRenumbering_pullback_mul, mul_inv_cancel, moduliRenumbering_pullback_one]

/-- The maps `R_σ` and `R_{σ⁻¹}` are inverse to each other. -/
theorem moduliRenumbering_inverse (z : ModuliBar g m) :
    (moduliRenumbering g σ⁻¹).toFun ((moduliRenumbering g σ).toFun z) = z := Subtype.ext (permuteModuli_symm σ z.1)

/-! ## 5. The action on the cohomology -/

variable (g) in
/-- **The action `σ^* = R_σ^*` on the de Rham cohomology of `M̄_{g,m}`.** -/
def renumberClass : TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] TotalScCohomology (moduliBarClass .logarithmic g m) :=
  pullbackClass (moduliRenumbering g σ)

/-- **`σ^*[β] = [R_σ^* β]`.** -/
theorem renumberClass_totalScClass {l : ℕ} (β : closedScForms (moduliBarClass .logarithmic g m) l) :
    renumberClass g σ (totalScClass _ l β) =
      totalScClass _ l ⟨(moduliRenumbering g σ).pullback l β.1, LinearMap.mem_ker.2 (d_pullback_closed _ β)⟩ :=
  pullbackClass_totalScClass _ β

/-- `σ^*[1] = [1]`. -/
theorem renumberClass_oneClass : renumberClass g σ (oneClass _) = oneClass _ := pullbackClass_oneClass _

private lemma ext_classes {A : Type*} [AddCommMonoid A] [Module ℝ A] {f f' : TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] A}
    (h : ∀ (l : ℕ) (β : closedScForms (moduliBarClass .logarithmic g m) l), f (totalScClass _ l β) = f' (totalScClass _ l β)) : f = f' :=
  DirectSum.linearMap_ext ℝ fun l => LinearMap.ext fun x => by
    obtain ⟨β, rfl⟩ := scClassOf_surjective _ l x
    exact h l β

/-- **`σ^* ∘ τ^* = (στ)^*`.** -/
theorem renumberClass_mul : (renumberClass g σ).comp (renumberClass g τ) = renumberClass g (σ * τ) :=
  ext_classes fun l β => by
    rw [LinearMap.comp_apply, renumberClass_totalScClass, renumberClass_totalScClass, renumberClass_totalScClass]
    exact congrArg _ (Subtype.ext (moduliRenumbering_pullback_mul σ τ β.1))

/-- **`1^* = 1`.** -/
theorem renumberClass_one : renumberClass g (1 : Equiv.Perm (Fin m)) = LinearMap.id :=
  ext_classes fun l β => by
    rw [renumberClass_totalScClass]
    exact congrArg _ (Subtype.ext (moduliRenumbering_pullback_one β.1))

/-- **`σ^*` is an isomorphism.** -/
def renumberClassEquiv : TotalScCohomology (moduliBarClass .logarithmic g m) ≃ₗ[ℝ] TotalScCohomology (moduliBarClass .logarithmic g m) :=
  LinearEquiv.ofLinearMap (renumberClass g σ) (renumberClass g σ⁻¹)
    (by rw [renumberClass_mul, mul_inv_cancel, renumberClass_one]) (by rw [renumberClass_mul, inv_mul_cancel, renumberClass_one])

end TypeSurfaces

end GWMemoir.General
