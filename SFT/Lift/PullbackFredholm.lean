import SFT.Lift.PullbackBundle
import SFT.Perturbation.TameFredholm
import GWMemoir.G1WC1
import GWMemoir.G2F2

/-!
# The pulled-back section is sc-Fredholm

HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 3.6.4, 6.2.1, 16.1.5, 16.6.1, 16.6.5 and 18.4.1, Lemma 5.3.3. Let `|E_μ| → |C|` be the strong polyfold bundle of a functor `μ` with charts, `σ(α) ∈ μ(α)` a natural family of
vectors, and `∫D → C` the covering of a local system. For the bundle `pullBundle` over `|∫D|` and the section `pullSection`, `[(α, d)] ↦ [((α, d), σ(α))]`:

* **`isFredholm_pullSection`**, **`isTameFredholm_pullSection`**: it is an sc-Fredholm section, with tame germ data in every representative, if `σ` is a tame sc-Fredholm section in the charts of `C`.
* `IndexIs E σ α n`: in every chart, `σ` has index `n` at the points which belong to `α`. **`indexIs_pull`**: the index at `(α, d)` is the index at `α`.
* **`hasScPlusSectionsThrough_pull`**: in the charts of `∫D` there are sc⁺-sections through all smooth vectors over smooth points if this holds in the charts of `C`; `hasScPlusSectionsThrough_model`: the same for the
  models of the bundle over `|∫D|`.
* **`Choice.admitsModelBumpFunctions`**: `∫D` admits sc-smooth bump functions if `C` does. **`hasScPlusSectionsThrough_of_bump`**: in this case every strong bundle structure in the class `pullBundle` has sc⁺-sections through
  all smooth vectors over smooth points, as required in Definition 16.6.5 (`OrientationRep`).
* `isTame_pullBundle`, `hasReflexiveFibers_pullBundle`: the other hypotheses of the perturbation theory.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace

noncomputable section

universe u

namespace SFT

open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle
open GWMemoir BundleChartOver

/-! ## 1. Bump functions and sc⁺-sections on disjoint unions -/

section Sigma

variable {ι : Type*} {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)] [∀ i, ParacompactSpace (X i)] {PX : ∀ i, MPolyfold (X i)}

/-- The summands of a disjoint union which admits sc-smooth bump functions admit sc-smooth bump functions. -/
theorem admitsBumpFunctions_of_sigma (h : (MPolyfold.sigma PX).AdmitsBumpFunctions) (i : ι) : (PX i).AdmitsBumpFunctions := fun x U hU hx => by
  obtain ⟨f, hf, hfx, hs⟩ := h ⟨i, x⟩ (Sigma.mk i '' U) (isOpenMap_sigmaMk _ hU) ⟨x, hx, rfl⟩
  refine ⟨f ∘ Sigma.mk i, (MPolyfold.isScSmoothMap_sigma_iff PX).1 hf i, hfx, fun y hy => ?_⟩
  obtain ⟨z, hz, e⟩ := hs (tsupport_comp_subset_preimage f continuous_sigmaMk hy)
  exact sigma_mk_injective e ▸ hz

variable {Y : ι → Type u} [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)] [∀ i, ParacompactSpace (Y i)] {p : ∀ i, Y i → X i}
  [∀ i x, AddCommGroup (p i ⁻¹' {x})] [∀ i x, Module ℝ (p i ⁻¹' {x})] (B : ∀ i, StrongBundle (PX i) (p i))

/-- **A disjoint union of strong bundles has sc⁺-sections through all smooth vectors over smooth points** if the summands have. -/
theorem hasScPlusSectionsThrough_sigma (h : ∀ i, (B i).HasScPlusSectionsThrough) : (StrongBundle.sigma B).HasScPlusSectionsThrough := by
  classical
  rintro ⟨i, x⟩ hx ⟨j, e⟩ he hxe
  obtain rfl : j = i := congrArg Sigma.fst hxe
  have hxe' : p j e = x := eq_of_heq (Sigma.mk.inj hxe).2
  obtain ⟨s, hs, hse⟩ := h j x ((MPolyfold.mem_smoothSet_sigma_iff PX x).1 hx) e ((MPolyfold.mem_smoothSet_sigma_iff (fun i => (B i).toMPolyfold0) e).1 (StrongBundle.sigma_toMPolyfold0 B ▸ he)) hxe'
  let g : ∀ i, X i → Y i := Function.update (fun i => fiberZero (p i)) j s
  have hg : ∀ i, (B i).IsScPlusSection (g i) := fun i => by
    by_cases hij : i = j
    · subst hij; simpa only [g, Function.update_self] using hs
    · simpa only [g, Function.update_of_ne hij] using isScPlusSection_fiberZero
  refine ⟨sigmaSection g, isScPlusSection_sigmaSection B hg, ?_⟩
  change (⟨j, g j x⟩ : Σ i, Y i) = ⟨j, e⟩
  rw [show g j = s from Function.update_self _ _ _, hse]

end Sigma

/-! ## 2. Bump functions on `∫D` -/

section Bump

variable {C : GCT.{u}} {S : C.PolyfoldConstruction}

/-- **If `S` admits sc-smooth bump functions** (Definition 18.4.1), then so does the M-polyfold of every uniformizer. -/
theorem admitsBumpFunctions_unif (h : S.AdmitsModelBumpFunctions) (Ψ : S.Unif) : Ψ.1.P.AdmitsBumpFunctions := by
  obtain ⟨c, hc⟩ := h
  let c' : S.CoveringFamily := ⟨PUnit ⊕ c.ι, Sum.elim (fun _ => Ψ) c.Ψ, eq_univ_of_forall fun z => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (c.cover.symm ▸ mem_univ z)
    exact mem_iUnion.2 ⟨Sum.inr i, hi⟩⟩
  have h1 := EpGroupoid.theorem_12_3_2_1.1 ((S.admitsBumpFunctionsPointwise_model_iff c c').1 hc)
  exact admitsBumpFunctions_of_sigma (PX := fun i => (c'.Ψ i).1.P) h1 (Sum.inl PUnit.unit)

/-- Bump functions on the M-polyfolds of all uniformizers give bump functions in the sense of Definition 18.4.1. -/
theorem admitsModelBumpFunctions_of_unif (hcov : S.HasCoveringUniformizers) (h : ∀ Ψ : S.Unif, Ψ.1.P.AdmitsBumpFunctions) : S.AdmitsModelBumpFunctions := by
  obtain ⟨c⟩ := (GCT.UniformizerConstruction.exists_coveringFamily_iff _).2 hcov
  exact ⟨c, EpGroupoid.theorem_12_3_2_1.2 (g2f_bump_sigma fun i => h (c.Ψ i))⟩

variable {D : FiberFunctor C.toGroupoidalCategory} {L : LocalSystem S D} {hcov : S.HasCoveringUniformizers} (c : L.Choice hcov)

theorem _root_.SFT.LocalSystem.Choice.admitsBumpFunctions_unif (h : ∀ Ψ : S.Unif, Ψ.1.P.AdmitsBumpFunctions) (Φ : c.polyfold.Unif) : Φ.1.P.AdmitsBumpFunctions := by
  have key : ∀ (i : L.Idx) (Φ : (L.total hcov).LocalUniformizer), Φ = L.sheet hcov i.1 i.2 → Φ.P.AdmitsBumpFunctions := by
    rintro i _ rfl; exact h i.1
  exact key _ _ (c.spec Φ)

/-- **`∫D` admits sc-smooth bump functions if `C` does** (Definition 18.4.1). -/
theorem _root_.SFT.LocalSystem.Choice.admitsModelBumpFunctions (h : S.AdmitsModelBumpFunctions) : c.polyfold.AdmitsModelBumpFunctions :=
  admitsModelBumpFunctions_of_unif c.hasCoveringUniformizers (c.admitsBumpFunctions_unif (admitsBumpFunctions_unif h))

end Bump

/-! ## 3. The section -/

namespace LocalSystem

variable {C : GCT.{1}} {S : C.PolyfoldConstruction} {D : FiberFunctor C.toGroupoidalCategory} {L : LocalSystem S D} {hcov : S.HasCoveringUniformizers} {c : L.Choice hcov}
  {μ : BanachFunctor C.toGroupoidalCategory} {κ : Type*} {Ψ : κ → S.Unif}
  (E : ∀ i, BundleChartOver μ (Ψ i).1) (H : HasBundleTransitions E) (hc : c.Prefers Ψ) (hΨ : IsCovering Ψ) (hZ : S.IsZhou) (hE : S.IsEffective) (hF : ∀ i q, (Ψ i).1 ∈ S.F ((Ψ i).1.obj q))
  {σ : ∀ α : C.Obj, μ.V α} (hσ : ∀ φ : C.Mor, μ.map φ (σ (C.toGroupoidStr.src φ)) = σ (C.toGroupoidStr.tgt φ)) (hs : ∀ i, (E i).B.IsScSmoothSection ((E i).secOf σ))

section Fredholm

variable (hfr : ∀ i, (E i).B.IsScFredholmSectionTame ((E i).secOf σ))

variable {E} in
include hfr in
/-- In the charts of `∫D` the section `(α, d) ↦ σ(α)` is tame sc-Fredholm. -/
theorem isScFredholmSectionTame_pull (k : c.PIdx Ψ) : (c.pullCharts E k).B.IsScFredholmSectionTame ((c.pullCharts E k).secOf fun e => σ e.1) :=
  c.forall_pullCharts σ (fun _ _ _ _ _ _ _ _ _ _ _ _ B s => B.IsScFredholmSectionTame s) k (hfr _)

include hfr in
/-- **The pulled-back section is sc-Fredholm, with tame germ data in every representative.** -/
theorem isTameFredholm_pullSection : (pullSection E H hc hΨ hZ hE hF hσ hs).IsTameFredholm :=
  isTameFredholm_naturalSection (S := c.polyfold) (Ψ := c.pUnif Ψ) _ _ _ _ _ _ _ _ (isScFredholmSectionTame_pull hfr)

include hfr in
/-- **The pulled-back section is sc-Fredholm** (Definition 16.6.1). -/
theorem isFredholm_pullSection : (pullSection E H hc hΨ hZ hE hF hσ hs).IsFredholm := (isTameFredholm_pullSection E H hc hΨ hZ hE hF hσ hs hfr).isFredholm

end Fredholm

/-- **The index of the section `σ` at the object `α` is `n`**: in every chart, `σ` has index `n` (Definition 6.2.1) at all points `q` with `Ψ(q) ≅ α`. -/
def _root_.SFT.IndexIs {C : GCT.{1}} {S : C.PolyfoldConstruction} {μ : BanachFunctor C.toGroupoidalCategory} {κ : Type*} {Ψ : κ → S.Unif} (E : ∀ i, BundleChartOver μ (Ψ i).1) (σ : ∀ α : C.Obj, μ.V α)
    (α : C.Obj) (n : ℤ) : Prop :=
  ∀ (i : κ) (q : (Ψ i).1.O), C.toGroupoidStr.π ((Ψ i).1.obj q) = C.toGroupoidStr.π α → (E i).B.IsIndexAt ((E i).secOf σ) q n

/-- **The index of the pulled-back section at `(α, d)` is the index at `α`.** -/
theorem indexIs_pull {e : D.EObj} {n : ℤ} (h : IndexIs E σ e.1 n) : IndexIs (S := c.polyfold) (Ψ := c.pUnif Ψ) (c.pullCharts E) (fun e => σ e.1) e n := fun k q hq => by
  have hq' : C.toGroupoidStr.π ((c.pUnif Ψ k).1.obj q).1 = C.toGroupoidStr.π e.1 := congrArg (L.totalProj hcov).orbitMap hq
  have h1 : ∀ (Ψ₀ : S.Unif) (h₀ : Ψ₀ = Ψ (c.ix k)) (x : Ψ₀.1.O), C.toGroupoidStr.π (Ψ₀.1.obj x) = C.toGroupoidStr.π e.1 →
      (castChart (E (c.ix k)) Ψ₀ h₀).B.IsIndexAt ((castChart (E (c.ix k)) Ψ₀ h₀).secOf σ) x n := by rintro _ rfl x hx; exact h _ x hx
  have h2 : ∀ (i : L.Idx) (E₀ : BundleChartOver μ i.1.1) (_ : ∀ x : i.1.1.O, C.toGroupoidStr.π (i.1.1.obj x) = C.toGroupoidStr.π e.1 → E₀.B.IsIndexAt (E₀.secOf σ) x n)
      (Φ : (L.total hcov).LocalUniformizer) (h₀ : Φ = L.sheet hcov i.1 i.2) (x : Φ.O), C.toGroupoidStr.π (Φ.obj x).1 = C.toGroupoidStr.π e.1 →
      (sheetChartOf i E₀ Φ h₀).B.IsIndexAt ((sheetChartOf i E₀ Φ h₀).secOf fun e => σ e.1) x n := by
    rintro i E₀ h₁ _ rfl x hx; exact h₁ x hx
  exact h2 _ _ (h1 _ _) _ _ q hq'

/-! ## 4. The other properties of the bundle -/

/-- A property of the strong bundles in the charts of `C` holds in the charts of `∫D`. -/
theorem forall_bundle_pull (p : ∀ (O : Type 1) [TopologicalSpace O] [T2Space O] [ParacompactSpace O] (P : MPolyfold O) (K : Type 1) [TopologicalSpace K] [T2Space K] [ParacompactSpace K] (q : K → O)
      [∀ x, AddCommGroup (q ⁻¹' {x})] [∀ x, Module ℝ (q ⁻¹' {x})] (_ : StrongBundle P q), Prop)
    (h : ∀ i, p (Ψ i).1.O (Ψ i).1.P (E i).K (E i).p (E i).B) (k : c.PIdx Ψ) : p (c.pUnif Ψ k).1.O (c.pUnif Ψ k).1.P (c.pullCharts E k).K (c.pullCharts E k).p (c.pullCharts E k).B :=
  c.forall_pullCharts (E := E) (fun _ => 0) (fun O _ _ _ P K _ _ _ q _ _ B _ => p O P K q B) k (h _)

/-- **The sc⁺-sections through given vectors in the charts of `∫D`.** -/
theorem hasScPlusSectionsThrough_pull (h : ∀ i, (E i).B.HasScPlusSectionsThrough) (k : c.PIdx Ψ) : (c.pullCharts E k).B.HasScPlusSectionsThrough :=
  forall_bundle_pull E (fun _ _ _ _ _ _ _ _ _ _ _ _ B => B.HasScPlusSectionsThrough) h k

/-- **The models of the bundle over `|∫D|` have sc⁺-sections through all smooth vectors over smooth points**, if the charts of the bundle over `C` have. -/
theorem hasScPlusSectionsThrough_model (h : ∀ i, (E i).B.HasScPlusSectionsThrough) {ι : Type 1}
    (Ψb : ι → (bundlePre (S := c.polyfold) (Ψ := c.pUnif Ψ) (c.pullCharts E) (hasBundleTransitions_pull c H).isBundleTrans (isCovering_pull hc hΨ)).Unif) :
    ((bundlePre (S := c.polyfold) (Ψ := c.pUnif Ψ) (c.pullCharts E) (hasBundleTransitions_pull c H).isBundleTrans (isCovering_pull hc hΨ)).modelSEP Ψb).B.HasScPlusSectionsThrough :=
  hasScPlusSectionsThrough_sigma _ (forall_bundlePre (S := c.polyfold) (Ψ := c.pUnif Ψ) (D := c.pullCharts E) _ _ Ψb (p := fun Φ => Φ.B.HasScPlusSectionsThrough) (hasScPlusSectionsThrough_pull E h))

/-- **The polyfold `|∫D|` of the bundle admits sc-smooth bump functions** (Definition 16.1.5) if `C` does. -/
theorem admitsBumpFunctions_pullBundle (h : S.AdmitsModelBumpFunctions) : (pullBundle E H hc hΨ hZ hE hF).polyfold.AdmitsBumpFunctions := by
  rw [polyfold_pullBundle]
  obtain ⟨c', hc'⟩ := c.admitsModelBumpFunctions h
  exact ⟨_, GCT.PolyfoldConstruction.polyfoldClass_eq _ (c.isZhou hZ) c', EpGroupoid.theorem_12_3_2_1.1 hc'⟩

/-- **Every strong bundle structure in the class of the bundle over `|∫D|` has sc⁺-sections through all smooth vectors over smooth points** (Lemma 5.3.3), if `C` admits sc-smooth bump functions. -/
theorem hasScPlusSectionsThrough_of_bump (h : S.AdmitsModelBumpFunctions) (R : StrongPolyfoldBundleStructure (pullGCT E H hc hΨ).proj.orbitMap) (hR : ⟦R⟧ = pullBundle E H hc hΨ hZ hE hF) :
    R.A.B.HasScPlusSectionsThrough := by
  have h1 := admitsBumpFunctions_pullBundle E H hc hΨ hZ hE hF h
  rw [← hR] at h1
  exact MPolyfold.AdmitsBumpFunctions.hasScPlusSectionsThrough ((PolyfoldClass.definition_16_1_5_one _).1 h1 _ rfl)

/-- The bundle over `|∫D|` is tame (Definition 16.3.5) if `S` is. -/
theorem isTame_pullBundle (h : S.IsTame) : (pullBundle E H hc hΨ hZ hE hF).IsTame := isTame_bundleClass _ _ _ _ _ (c.isTame h)

/-- The bundle over `|∫D|` has reflexive `1`-fibres (Definition 16.3.12) if the bundles in the charts have. -/
theorem hasReflexiveFibers_pullBundle (h : ∀ i, (E i).B.HasReflexiveFibers) : (pullBundle E H hc hΨ hZ hE hF).HasReflexiveFibers :=
  hasReflexiveFibers_bundleClass (S := c.polyfold) (Ψ := c.pUnif Ψ) _ _ _ _ _ (forall_bundle_pull E (fun _ _ _ _ _ _ _ _ _ _ _ _ B => B.HasReflexiveFibers) h)

end LocalSystem

end SFT
