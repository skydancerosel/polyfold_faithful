import GWMemoir.General.StableCurvesRestriction

/-!
# The Deligne–Mumford space `M̄_{g,m}` as a polyfold with finite-dimensional models

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8 (the space `M̄_{g,m}`), Theorems 2.2,
2.13, 2.19 and Remark 2.15 (ordered marked points).

* `PolyfoldStructure.alongHomeo`, `PolyfoldClass.alongHomeo`: a homeomorphism carries a polyfold structure over.
* `openModuliHomeomorph`: the orbit space of the surfaces with class in an open set `W` of the space of isomorphism
  classes is homeomorphic to `W`.
* **`openModuliClass`**: the polyfold class of an open set `W ⊆ Moduli L`, given by the uniformizing families for the
  gluing profile `κ`.
* `ModuliBar g m`: the space `M̄_{g,m}` of classes of arithmetic genus `g` with one marked point for each of the labels
  `1, …, m`; **`moduliBarClass`**: its polyfold class for the gluing profile `κ`.  For the logarithmic profile it is
  the smooth structure underlying the holomorphic orbifold of Theorem 1.8.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.MPolyfold

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure NodalSurface LocalFamily

/-! ## 1. Polyfold classes along homeomorphisms -/

section Homeo

universe u

variable {Z W : Type u} [TopologicalSpace Z] [TopologicalSpace W]

/-- The polyfold structure on `W` given by a homeomorphism `Z ≃ W`. -/
def _root_.Polyfold.PolyfoldStructure.alongHomeo (e : Z ≃ₜ W) (p : PolyfoldStructure Z) : PolyfoldStructure W :=
  ⟨p.X, p.paracompact, p.isZhou, p.β.trans e⟩

theorem _root_.Polyfold.PolyfoldStructure.Equiv.alongHomeo (e : Z ≃ₜ W) {p q : PolyfoldStructure Z}
    (h : PolyfoldStructure.Equiv p q) : PolyfoldStructure.Equiv (p.alongHomeo e) (q.alongHomeo e) := by
  obtain ⟨f, hf, hβ⟩ := h
  refine ⟨f, hf, funext fun z => ?_⟩
  exact congrArg e (congrFun hβ z)

/-- **The polyfold class on `W` given by a homeomorphism `Z ≃ W`.** -/
def _root_.Polyfold.PolyfoldClass.alongHomeo (e : Z ≃ₜ W) (c : PolyfoldClass Z) : PolyfoldClass W :=
  Quotient.map (PolyfoldStructure.alongHomeo e) (fun _ _ h => PolyfoldStructure.Equiv.alongHomeo e h) c

end Homeo

/-! ## 2. Open parts of the space of isomorphism classes -/

section Open

variable (L : Type) (κ : GluingProfile) {W : Set (Moduli L)}

variable {L} in
/-- The stable surfaces with class in `W`. -/
def curvesIn (W : Set (Moduli L)) : Set (stableCurves L).Obj := {a | stableCurvesOrbitEquiv L ((stableCurves L).π a) ∈ W}

variable {L κ}
variable (D : OrbifoldData (stableCurveUniformizers L κ) (curveCS L κ))

/-- The orbit space of all stable surfaces and the space of isomorphism classes. -/
def curvesHomeomorph : D.gct.toGroupoidStr.OrbitSpace ≃ₜ Moduli L :=
  stableCurvesOrbitHomeomorph D.compatible D.cover

lemma curvesHomeomorph_π (a : (stableCurves L).Obj) :
    curvesHomeomorph D ((stableCurves L).π a) = stableCurvesOrbitEquiv L ((stableCurves L).π a) := rfl

lemma image_curvesIn : D.gct.toGroupoidStr.π '' curvesIn W = curvesHomeomorph D ⁻¹' W := by
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hz
    obtain ⟨a, rfl⟩ := D.gct.toGroupoidStr.surjective_π z
    exact ⟨a, hz, rfl⟩

theorem isOpen_image_curvesIn (hW : IsOpen W) :
    IsOpen (X := D.gct.toGroupoidStr.OrbitSpace) (D.gct.toGroupoidStr.π '' curvesIn W) := by
  rw [image_curvesIn]
  exact hW.preimage (curvesHomeomorph D).continuous

/-- **Uniformizers with all values in an open set.** -/
theorem exists_unif_curvesIn (hU : HasUniversalFamilies L κ) (hW : IsOpen W) :
    ∀ a ∈ curvesIn W, ∃ Ψ : (stableCurveUniformizers L κ).Unif, (∀ q, Ψ.1.obj q ∈ curvesIn W) ∧
      ∃ q, (stableCurves L).π (Ψ.1.obj q) = (stableCurves L).π a := by
  intro a ha
  obtain ⟨F, hF⟩ := hU _ (show StableCurveObj L from a).1.adm
    (show StableCurveObj L from a).1.stable
  obtain ⟨F', h', hw⟩ := hF.exists_within hW ha
  exact ⟨h'.unif, fun q => hw (h'.toIsUniformizing.curvePar q), (ULift.up 0 : ULift.{1} F'.O),
    (stableCurves_π_eq_iff _ _).2 ⟨(F'.isoZero κ).symm⟩⟩

/-- **The orbit space of the surfaces with class in `W` is homeomorphic to `W`.** -/
def openModuliHomeomorph (hW : IsOpen W) : (D.gctOn (curvesIn W)).toGroupoidStr.OrbitSpace ≃ₜ W := by
  have hA := isOpen_image_curvesIn D hW
  have h1 := (curvesHomeomorph D).isOpenEmbedding.comp (SubGCT.isOpenEmbedding_subOrbitMap hA)
  have h2 : range (curvesHomeomorph D ∘ D.gct.subOrbitMap (curvesIn W)) = W := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨a, rfl⟩ := (D.gctOn (curvesIn W)).toGroupoidStr.surjective_π w
      exact a.2
    · intro hz
      obtain ⟨a, ha⟩ := D.gct.toGroupoidStr.surjective_π ((curvesHomeomorph D).symm z)
      have h3 : curvesHomeomorph D (D.gct.toGroupoidStr.π a) = z := by rw [ha]; exact (curvesHomeomorph D).apply_symm_apply z
      exact ⟨(D.gctOn (curvesIn W)).toGroupoidStr.π ⟨a, show curvesHomeomorph D (D.gct.toGroupoidStr.π a) ∈ W from
        h3 ▸ hz⟩, h3⟩
  exact h1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h2)

lemma openModuliHomeomorph_π (hW : IsOpen W) (a : (D.gctOn (curvesIn W)).Obj) :
    (openModuliHomeomorph D hW ((D.gctOn (curvesIn W)).toGroupoidStr.π a)).1 =
      stableCurvesOrbitEquiv L ((stableCurves L).π a.1) := rfl

variable (κ) [Finite L]

/-- **The polyfold class of an open set `W` of the space of isomorphism classes**, given by the uniformizing families for
the gluing profile `κ`. -/
def openModuliClass (hW : IsOpen W) : PolyfoldClass W :=
  ((stableCurves_orbifoldData L κ).polyfoldClassOn
    (isOpen_image_curvesIn (stableCurves_orbifoldData L κ) hW)
    (exists_unif_curvesIn (hasUniversalFamilies L κ) hW)).alongHomeo
      (openModuliHomeomorph (stableCurves_orbifoldData L κ) hW)

end Open

/-! ## 3. The space `M̄_{g,m}` -/

/-- **The space `M̄_{g,m}`** of the isomorphism classes of stable noded Riemann surfaces of arithmetic genus `g` with
`m` ordered marked points: for each label `i = 1, …, m` there is one marked point. -/
abbrev ModuliBar (g : ℤ) (m : ℕ) : Type 1 := typeSet (L := Fin m) g fun _ => 1

/-- **The polyfold class of `M̄_{g,m}`** for the gluing profile `κ` (Theorem 1.8 uses the logarithmic profile). -/
def moduliBarClass (κ : GluingProfile) (g : ℤ) (m : ℕ) : PolyfoldClass (ModuliBar g m) :=
  openModuliClass κ (isOpen_typeSet_moduli g fun _ => 1)

end GWMemoir.General
