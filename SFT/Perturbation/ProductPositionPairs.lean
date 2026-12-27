import SFT.Perturbation.ProductPositionForms

/-!
# Vectors of the bundle as pairs of a building and a form

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 12.3, §18.3.

A vector `w` of the bundle `A` of a representative of `∂̄_J̃` over an object near `x` is, in a trivialization `T` of `A` by a chart of `ℰ_J`, a pair of the building `Ψ(ψ(y))` and a form along it (`ChartTriv.form`).

* `Building.π_pair_act`, `Building.exists_iso_of_π_pair`: the classes of two pairs are equal if and only if an isomorphism carries one to the other;
* `ChartTriv.form_injective`; `ChartTriv.π_form`: the class of `w` is the class of its pair;
* **`ChartTriv.form_section`**: the section `∂̄_J̃` has the form `½(Tũ + J̃ Tũ j)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold Polyfold.SBLocalization ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}

namespace Building

variable [HasProperEmbedding E Q] {α β : Building H 3 (δ.δ 0).δ}

/-- The pair `(α, e)` as an object of the category `ℰ_J`, for a name `m` of the building. -/
def pair (α : Building H 3 (δ.δ 0).δ) (m : BuildingName δ) (e : α.mu δ 0) : (formsFunctor δ).EObj := (formsFunctor δ).objMk ((α, m) : (buildings δ).Obj) (Forms.up α e)

/-- **An isomorphism carries a pair to a pair of the same class.** -/
theorem π_pair_act (f : α.Iso β) (m m' : BuildingName δ) (e : α.mu δ 0) : (formsFunctor δ).groupoid.π (pair α m e) = (formsFunctor δ).groupoid.π (pair β m' (f.act 0 e)) :=

  (GroupoidStr.π_eq_π_iff _).2 ⟨(⟨(((⟨α, β, f⟩, m, m') : (buildings δ).Mor), pair α m e), rfl⟩ : (formsFunctor δ).EMor), rfl, rfl⟩

/-- **Two pairs of the same class are isomorphic.** -/
theorem exists_iso_of_π_pair {m m' : BuildingName δ} {e : α.mu δ 0} {e' : β.mu δ 0} (h : (formsFunctor δ).groupoid.π (pair α m e) = (formsFunctor δ).groupoid.π (pair β m' e')) : ∃ f : α.Iso β, f.act 0 e = e' := by
  obtain ⟨⟨⟨φ, e₁⟩, he⟩, h1, h2⟩ := (GroupoidStr.π_eq_π_iff _).1 h
  change e₁ = _ at h1
  subst h1
  have h3 : (formsFunctor δ).act φ (pair α m e) he = pair β m' e' := h2
  have ht : (buildings δ).toGroupoidStr.tgt φ = ((β, m') : (buildings δ).Obj) := congrArg Sigma.fst h3
  have h4 := (CRChart.act_morIso (δ := δ) he.symm ht (Forms.up α e)).symm.trans h3
  exact ⟨ChartData.morIso he.symm ht, congrArg ULift.down (eq_of_heq (Sigma.mk.inj_iff.1 h4).2)⟩

end Building

variable [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

namespace ChartTriv

variable {x : a.S.A.Obj} (T : ChartTriv a x)

/-- **The building over the object `y`** in the trivialization. -/
abbrev bld (y : a.S.A.Obj) : Building H 3 (δ.δ 0).δ := glued (T.pt y).1 (T.pt y).2

variable {T} {y : a.S.A.Obj}

theorem proj_Φ (hy : y ∈ T.V) (w : a.S.A.P ⁻¹' {y}) : T.i.D.proj (T.Φ w) = T.ψ y := by
  have h1 := T.iso.covers (w := w.1) ((show a.S.A.P w.1 = y from w.2).symm ▸ hy)
  rwa [show a.S.A.P w.1 = y from w.2] at h1

/-- A vector is determined by its form. -/
theorem form_injective (hy : y ∈ T.V) : Injective (T.form y) := by
  intro w w' h
  rw [T.form_apply hy w (proj_Φ hy w), T.form_apply hy w' (proj_Φ hy w')] at h
  have h1 := congrArg Subtype.val ((T.i.D.toForms (T.ψ y)).injective h)
  have h2 : ∀ w : a.S.A.P ⁻¹' {y}, T.Φinv (T.Φ w) = w := fun w => T.iso.zero.left_inv _ (show a.S.A.P w.1 ∈ T.V from (show a.S.A.P w.1 = y from w.2).symm ▸ hy)
  exact Subtype.ext ((h2 w).symm.trans ((congrArg T.Φinv h1).trans (h2 w')))

/-- **The class of a vector is the class of the pair of its building and its form.** -/
theorem π_form (hy : y ∈ T.V) (w : a.S.A.P ⁻¹' {y}) : a.S.Γ (a.S.A.E.toEpGroupoid.π w.1) = (formsFunctor δ).groupoid.π (Building.pair (T.bld y) (name (T.pt y).1) (T.form y w)) := by
  have h1 := T.orbit w.1 ((show a.S.A.P w.1 = y from w.2).symm ▸ hy)
  rw [h1, CRChart.obj_bundleChart, T.form_apply hy w (proj_Φ hy w)]
  have key : ∀ (z : T.i.X.Space) (k : T.i.D.Total) (hk : T.i.D.proj k = z), (formsFunctor δ).objMk (ChartData.obj (T.i.D.proj k)) (T.i.D.formsCLE (T.i.D.proj k) ⟨k, rfl⟩) =
      Building.pair (glued z.down.1 z.down.2) (name z.down.1) (T.i.D.toForms z ⟨k, hk⟩) := by
    rintro z k rfl
    exact congrArg _ (ULift.ext _ _ (T.i.D.formsCLE_down _ _))
  exact congrArg _ (key _ _ _)

/-- **The vector `∂̄_J̃(y)` has the form `½(Tũ + J̃ Tũ j)` along the building over `y`.** -/
theorem form_section (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hy : y ∈ T.V) (h : a.S.A.P (a.F y) = y) : T.form y ⟨a.F y, h⟩ = ⟨(T.bld y).crSection δ, (T.bld y).crSection_mem⟩ := by
  have h1 := T.iso.base.isOpen_source
  -- the class of the building over `y`
  have h2 := π_form hy ⟨a.F y, h⟩
  have h3 : a.S.γ (a.S.A.X.π y) = (buildings δ).toGroupoidStr.π ((T.bld y, name (T.pt y).1) : (buildings δ).Obj) := by
    have h4 := congrFun a.S.comm (a.S.A.E.toEpGroupoid.π (a.F y))
    have h5 : a.S.A.E.projFunctor.orbitMap (a.S.A.E.toEpGroupoid.π (a.F y)) = a.S.A.X.π y := (congrArg a.S.A.X.π h)
    rw [comp_apply, comp_apply, h5, h2] at h4
    exact h4.symm
  have h6 : (dbarJ 𝒬 h𝒞 H₃).toFun (a.S.γ (a.S.A.X.π y)) = a.S.Γ (a.S.A.E.toEpGroupoid.π (a.F y)) := by
    rw [← ha]
    exact a.comm y
  rw [h3] at h6
  have h7 := (dbarJ_apply (𝒬 := 𝒬) (h𝒞 := h𝒞) (H₃ := H₃) ((T.bld y, name (T.pt y).1) : (buildings δ).Obj)).symm.trans (h6.trans h2)
  obtain ⟨f, hf⟩ := Building.exists_iso_of_π_pair (e := ⟨(T.bld y).crSection δ, (T.bld y).crSection_mem⟩) h7
  rw [← hf]
  exact Building.act_crSection f

end ChartTriv

end SFT
