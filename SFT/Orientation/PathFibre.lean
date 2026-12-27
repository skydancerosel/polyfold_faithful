import SFT.Orientation.PathSection
import SFT.Building.RetractBundle

/-!
# sc⁺-sections with values given by a family of fibre maps

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Proposition 6.6.3 (3).

The sc⁺-section `s(y, t) = R(y, f(ψ(t)))` of the text is the strong retraction `R` applied to a family of smooth vectors. The same construction applies when the fibres near `φ(y)` are the images of a family `Λ(w) : F'₀ → F₀` of fibre maps from another space.

* **`exists_isScPlusSection_fibre`**: for an sc-smooth family `e(t)` of vectors of `F'` there is an sc⁺-section with the principal part `w ↦ -Λ(w) e(t)` where the cut-off function is `1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint GWMemoir

noncomputable section

namespace SFT.Orientation

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {n : ℕ} [ParacompactSpace ((Fin n → ℝ) × X)]
  [ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]

/-- **The sc⁺-section `-Λ(w) e(t)`** in the chart `c`, where the cut-off function `β₂` is `1`. -/
theorem exists_isScPlusSection_fibre (hfs : IsSection P f) (x₀ : X) {c : StrongBundleChart PX P} (hc : B.IsChart c) {F' : ScBanach} {Λ : c.φ.model.E 0 → F' 0 →L[ℝ] c.F 0} (hΛ : ScFibMap (E := c.φ.model.E) (F := F') (F' := c.F) c.U fun w => Λ (r c.R w))
    (hK : ∀ w ∈ c.φ.model.O, ∀ η, (w, Λ w η) ∈ c.K) {e : (Fin n → ℝ) → F' 0} (he : IsScSmooth (E := rnSc n) (F := F') univ e) {β₂ : X → ℝ} (hβ₂ : PX.IsScSmoothMap realPolyfold β₂) (hβ₂s : tsupport β₂ ⊆ c.φ.source) :
    ∃ S : (Fin n → ℝ) × X → pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X), (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold n) PX)).IsScPlusSection S ∧
      ∀ t, ∀ y ∈ c.φ.source, β₂ y = 1 → c.principal (Polyfold.pullbackSlice S t) (c.φ y) = -(Λ (c.φ y) (e t)) := by
  classical
  have hlv : (rnSc n).lvlSet (univ : Set ((rnSc n) 0)) 1 = univ := by
    ext a; exact ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩
  have hg1 := he.shift (isScDomain_univ _)
  rw [hlv] at hg1
  obtain ⟨ê₁, hê₁, hê₁base⟩ : ∃ ê₁ : (Fin n → ℝ) → F' 1, IsScSmooth (E := rnSc n) (F := F'.shift) univ ê₁ ∧ ∀ a, F'.toBase 1 (ê₁ a) = e a := by
    refine ⟨fun a => levelMap (E := rnSc n) (F := F') e 1 a, hg1, fun a => ?_⟩
    have h := IsSc0.toBase_levelMap (he 0) (m := 1) (x := a) (by rw [ScBanach.mem_lvlSet]; exact mem_univ _)
    rwa [ScBanach.const_toBase] at h
  obtain ⟨Λ₁, hΛ₁, hΛb⟩ := hΛ.one
  -- the product chart at `0` over `c`
  set d := PullbackChartData.ofProd c (0 : Fin n → ℝ) with hd
  set q₀ : pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X) := paramLift f hfs ((0 : Fin n → ℝ), x₀) with hq₀
  set pc := d.toChart q₀ with hpc
  have hpcC : (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold n) PX)).IsChart pc := d.isChart_toChart B _ hc q₀
  -- the local section `τ(a, u) = -Λ₁(u, ê₁(a))`
  set τ : ((rnSc n).prod c.φ.model.E) 0 → c.F 1 := fun z => -(Λ₁ (z.2, ê₁ z.1)) with hτdef
  have hOU : ∀ {u}, u ∈ c.φ.model.O → u ∈ c.U := fun hu => StrongRetr.mem_U_of_mem_O c.isRetraction (c.r_image ▸ hu)
  have hτbase : ∀ z : ((rnSc n).prod c.φ.model.E) 0, z.2 ∈ c.φ.model.O → c.F.toBase 1 (τ z) = -(Λ z.2 (e z.1)) := fun z hz => by
    simp only [hτdef, map_neg]
    rw [hΛb _ (hOU hz), hê₁base, StrongRetr.r_eq_self c.isRetraction (c.r_image ▸ hz)]
  -- `(z, τ(z)) ∈ K[1]` for `z ∈ ℝⁿ × O`
  have hτK : ∀ z : ((rnSc n).prod c.φ.model.E) 0, z ∈ univ ×ˢ c.φ.model.O → (z, c.F.toBase 1 (τ z)) ∈ pc.K := fun z hz => by
    have hz2 : z.2 ∈ c.φ.model.O := hz.2
    change _ ∈ pullbackRetraction d.c.R d.RZ d.g '' (d.RZ.U ×ˢ univ)
    rw [d.image_eq_Kg]
    refine ⟨by rw [d.RZ_retract]; exact hz, ?_⟩
    have hgz : d.g z = z.2 := by
      change c.φ (c.φ.symm z.2) = z.2
      exact c.φ.apply_symm_apply hz2
    rw [hgz, hτbase z hz2]
    have := c.smul_mem_K (hK z.2 hz2 (e z.1)) (-1)
    rwa [neg_one_smul] at this
  have hτ : IsScSmoothRetractMap pc.φ.model.E pc.φ.model.C pc.φ.model.O (pc.φ.model.E.prod pc.F.shift) (pc.φ.model.C ×ˢ univ) (strongShiftOne pc.K) (fun z => (z, τ z)) := by
    refine ⟨fun z hz => hτK z hz, fun R hR => ?_⟩
    have hU := R.isScDomain
    set R' : pc.φ.model.E 0 → ((rnSc n).prod c.φ.model.E) 0 := fun w => R w with hR'def
    have hRO : ∀ w ∈ R.U, R' w ∈ univ ×ˢ c.φ.model.O := fun w hw => by
      change R w ∈ pc.φ.model.O
      rw [← hR]; exact R.apply_mem_retract hw
    have hRsm : IsScSmooth (E := pc.φ.model.E) (F := (rnSc n).prod c.φ.model.E) R.U R' := R.isScSmooth
    have hpair : IsScSmooth (E := pc.φ.model.E) (F := c.φ.model.E.prod F'.shift) R.U (fun w => ((R' w).2, ê₁ (R' w).1)) :=
      IsScSmooth.scPair hU (hRsm.snd hU) (IsScSmooth.comp hU (isScDomain_univ _) hê₁ (hRsm.fst hU) (mapsTo_univ _ _))
    have hmaps : MapsTo (fun w => ((R' w).2, ê₁ (R' w).1)) R.U (c.U ×ˢ univ) := fun w hw => ⟨hOU (hRO w hw).2, mem_univ _⟩
    have hsf := IsScSmooth.comp hU (c.relOpen.prod_univ F'.shift).isScDomain hΛ₁ hpair hmaps
    have hτR : IsScSmooth (E := pc.φ.model.E) (F := c.F.shift) R.U (τ ∘ R) := (hsf.neg hU).congr hU fun _ _ => rfl
    exact (R.isScSmooth.scPair hU hτR).congr hU fun _ _ => rfl
  -- the bump `β(t, x) = β₂(x)`
  set β : (Fin n → ℝ) × X → ℝ := fun p => β₂ p.2 with hβdef
  have hβ : ((rnPolyfold n).prod PX).IsScSmoothMap realPolyfold β := hβ₂.comp (MPolyfold.isScSmoothMap_snd (rnPolyfold n) PX)
  have hβs : tsupport β ⊆ pc.φ.source := by
    have : tsupport β ⊆ Prod.snd ⁻¹' tsupport β₂ := closure_minimal (fun p hp => subset_closure (show β₂ p.2 ≠ 0 from hp)) (isClosed_closure.preimage continuous_snd)
    exact fun p hp => ⟨mem_univ _, hβ₂s (this hp)⟩
  set S := StrongBundle.cutoffSection pc β τ with hSdef
  have hS : (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold n) PX)).IsScPlusSection S := StrongBundle.isScPlusSection_cutoffSection_of_isChart hpcC hβ hβs hτ
  refine ⟨S, hS, fun t y hy hβy => ?_⟩
  change (c (Polyfold.pullbackSlice S t (c.φ.symm (c.φ y)))).2 = _
  rw [c.φ.symm_apply_apply hy]
  have hty : (t, y) ∈ pc.φ.source := ⟨mem_univ _, hy⟩
  have hSval : (c (Polyfold.pullbackSlice S t y)).2 = c.F.toBase 1 (β (t, y) • τ (pc.φ (t, y))) := congrArg Prod.snd (StrongBundle.apply_cutoffSection hτ.mapsTo hty)
  rw [hSval, show β (t, y) = 1 from hβy, one_smul]
  have hpcφ : pc.φ (t, y) = (t - 0, c.φ y) := rfl
  rw [hpcφ, hτbase _ (c.φ.mapsTo_model _ hy)]
  change -(Λ (c.φ y) (e (t - 0))) = _
  rw [sub_zero]

end SFT.Orientation
