import GWMemoir.P1OrSm2Gen

/-!
# The sc⁺-section through the values of a section along a path

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Proposition 6.6.3 (3).

For a family `ψ(t)` of smooth points in the domain of a chart with strong retraction `R`, the text takes the sc⁺-section `s(y, t) = R(y, f(ψ(t)))`, multiplied by a cut-off function. Its sum `f - s(·, t)` is zero at `ψ(t)`.

* **`exists_isScPlusSection_principal`**: this section, with its principal part in the chart where the cut-off function is `1`.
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

/-- **The sc⁺-section `-s(y, t) = -R(y, f(ψ(t)))`**, in the chart `c`, where the cut-off function `β₂` is `1`. -/
theorem exists_isScPlusSection_principal (hf : B.IsScSmoothSection f) {ψ : (Fin n → ℝ) → X} (hψ : (rnPolyfold n).IsScSmoothMap PX ψ) {c : StrongBundleChart PX P} (hc : B.IsChart c) (hψc : ∀ t, ψ t ∈ c.φ.source) {β₂ : X → ℝ}
    (hβ₂ : PX.IsScSmoothMap realPolyfold β₂) (hβ₂s : tsupport β₂ ⊆ c.φ.source) :
    ∃ S : (Fin n → ℝ) × X → pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X), (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold n) PX)).IsScPlusSection S ∧
      ∀ t, ∀ y ∈ c.φ.source, β₂ y = 1 → c.principal (Polyfold.pullbackSlice S t) (c.φ y) = -(c.R (c.φ y, c.principal f (c.φ (ψ t)))).2 := by
  classical
  have hfs : IsSection P f := hf.1
  -- the curve `g(a) = Φ(f(ψ(a)))` is sc-smooth into `E ⊕ F`, hence into `E¹ ⊕ F¹`
  have hfψ : (rnPolyfold n).IsScSmoothMap B.toMPolyfold0 (f ∘ ψ) := hf.2.comp hψ
  have h1 := hfψ.smooth (rnChart n 0) (c.toMChart B.continuous) (isChart_rnChart 0)
    (StrongBundle.IsChart.toMChart (B := B) hc) univ isOpen_univ (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
    (fun t _ => c.mem_source_of_proj (by rw [Function.comp_apply, hfs]; exact hψc t))
  rw [← rnChart_source 0, (rnChart n 0).image_source, rnChart_model_O] at h1
  set g : (Fin n → ℝ) → (c.φ.model.E.prod c.F) 0 := fun a => c (f (ψ (a + 0))) with hgdef
  have hg : IsScSmooth (E := rnSc n) (F := c.φ.model.E.prod c.F) univ g :=
    h1.comp_isScSmooth (ScRetraction.id (rn_relOpen_univ n)) (image_id _)
  have hg1 := hg.shift (isScDomain_univ _)
  have hlv : (rnSc n).lvlSet (univ : Set ((rnSc n) 0)) 1 = univ := by
    ext a; exact ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩
  rw [hlv] at hg1
  have hg1' : IsScSmooth (E := rnSc n) (F := c.φ.model.E.shift.prod c.F.shift) univ
      (fun a => levelMap (E := rnSc n) (F := c.φ.model.E.prod c.F) g 1 a) := hg1
  set ê₁ : (Fin n → ℝ) → c.F 1 :=
    fun a => (levelMap (E := rnSc n) (F := c.φ.model.E.prod c.F) g 1 a).2 with hê₁def
  have hê₁ : IsScSmooth (E := rnSc n) (F := c.F.shift) univ ê₁ := hg1'.snd (isScDomain_univ _)
  have hê₁base : ∀ a, c.F.toBase 1 (ê₁ a) = (c (f (ψ a))).2 := fun a => by
    have h := IsSc0.toBase_levelMap (hg 0) (m := 1) (x := a)
      (by rw [ScBanach.mem_lvlSet]; exact mem_univ _)
    rw [ScBanach.prod_toBase, ScBanach.const_toBase] at h
    have h2 := congrArg Prod.snd h
    exact h2.trans (by simp only [hgdef, add_zero])
  -- the product chart at `(0 : Fin n → ℝ)` over `c`
  set d := PullbackChartData.ofProd c (0 : Fin n → ℝ) with hd
  set q₀ : pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X) := paramLift f hfs ((0 : Fin n → ℝ), ψ (0 : Fin n → ℝ))
    with hq₀
  set pc := d.toChart q₀ with hpc
  have hpcC : (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold n) PX)).IsChart pc := d.isChart_toChart B _ hc q₀
  -- the local section `τ(a, u) = −R[1](u, ê₁(a + (0 : Fin n → ℝ)))₂`
  set τ : ((rnSc n).prod c.φ.model.E) 0 → c.F 1 :=
    fun z => -(shiftFiber c.R (z.2, ê₁ (z.1 + (0 : Fin n → ℝ)))).2 with hτdef
  have hRfib : ∀ u ∈ c.U, ∀ b, (c.R (u, c.F.toBase 1 (ê₁ b))).2 ∈ range (c.F.toBase 1) :=
    fun u hu b => (c.isRetraction.preserves_filtration 0 1 (by norm_num) u hu ⟨u, rfl⟩ _
      ⟨ê₁ b, rfl⟩).2
  have hτbase : ∀ z : ((rnSc n).prod c.φ.model.E) 0, z.2 ∈ c.U →
      c.F.toBase 1 (τ z) = -(c.R (z.2, c.F.toBase 1 (ê₁ (z.1 + (0 : Fin n → ℝ))))).2 := fun z hz => by
    simp only [hτdef, map_neg, shiftFiber]
    rw [Function.invFun_eq (hRfib z.2 hz _)]
  -- `(z, τ(z)) ∈ K[1]` for `z ∈ ℝⁿ × O`
  have hτK : ∀ z : ((rnSc n).prod c.φ.model.E) 0, z ∈ univ ×ˢ c.φ.model.O →
      (z, c.F.toBase 1 (τ z)) ∈ pc.K := fun z hz => by
    have hz2 : z.2 ∈ c.φ.model.O := hz.2
    have hzU : z.2 ∈ c.U := StrongRetr.mem_U_of_mem_O c.isRetraction (c.r_image ▸ hz2)
    change _ ∈ pullbackRetraction d.c.R d.RZ d.g '' (d.RZ.U ×ˢ univ)
    rw [d.image_eq_Kg]
    refine ⟨by rw [d.RZ_retract]; exact hz, ?_⟩
    have hgz : d.g z = z.2 := by
      change c.φ (c.φ.symm z.2) = z.2
      exact c.φ.apply_symm_apply hz2
    rw [hgz, hτbase z hzU]
    set h := c.F.toBase 1 (ê₁ (z.1 + (0 : Fin n → ℝ))) with hh
    have hR : c.R (z.2, h) ∈ c.K := ⟨_, ⟨hzU, mem_univ _⟩, rfl⟩
    have hr : (c.R (z.2, h)).1 = z.2 :=
      (c.isRetraction.fst_independent z.2 hzU h 0).trans
        (StrongRetr.r_eq_self c.isRetraction (c.r_image ▸ hz2))
    have hmem : (z.2, (c.R (z.2, h)).2) ∈ c.K := by
      have : (z.2, (c.R (z.2, h)).2) = c.R (z.2, h) := Prod.ext hr.symm rfl
      rw [this]; exact hR
    have := c.smul_mem_K hmem (-1)
    rwa [neg_one_smul] at this
  have hτ : IsScSmoothRetractMap pc.φ.model.E pc.φ.model.C pc.φ.model.O
      (pc.φ.model.E.prod pc.F.shift) (pc.φ.model.C ×ˢ univ) (strongShiftOne pc.K)
      (fun z => (z, τ z)) := by
    refine ⟨fun z hz => hτK z hz, fun R hR => ?_⟩
    · have hU := R.isScDomain
      set R' : pc.φ.model.E 0 → ((rnSc n).prod c.φ.model.E) 0 := fun w => R w with hR'def
      have hRO : ∀ w ∈ R.U, R' w ∈ univ ×ˢ c.φ.model.O := fun w hw => by
        change R w ∈ pc.φ.model.O
        rw [← hR]; exact R.apply_mem_retract hw
      have hRsm : IsScSmooth (E := pc.φ.model.E) (F := (rnSc n).prod c.φ.model.E) R.U R' :=
        R.isScSmooth
      have hadd : IsScSmooth (E := pc.φ.model.E) (F := rnSc n) R.U
          (fun w => (R' w).1 + (0 : Fin n → ℝ)) :=
        (hRsm.fst hU).add hU (isScSmooth_const_of_mem_smooth hU
          ((rnSc n).mem_smooth_iff.2 fun m => ⟨(0 : Fin n → ℝ), ScBanach.const_toBase _ m _⟩))
      have hpair : IsScSmooth (E := pc.φ.model.E) (F := c.φ.model.E.prod c.F.shift) R.U
          (fun w => ((R' w).2, ê₁ ((R' w).1 + (0 : Fin n → ℝ)))) :=
        IsScSmooth.scPair hU (hRsm.snd hU)
          (IsScSmooth.comp hU (isScDomain_univ _) hê₁ hadd (mapsTo_univ _ _))
      have hmaps : MapsTo (fun w => ((R' w).2, ê₁ ((R' w).1 + (0 : Fin n → ℝ)))) R.U (c.U ×ˢ univ) :=
        fun w hw => ⟨StrongRetr.mem_U_of_mem_O c.isRetraction (c.r_image ▸ (hRO w hw).2),
          mem_univ _⟩
      have hsf := IsScSmooth.comp hU (c.relOpen.prod_univ c.F.shift).isScDomain
        c.isRetraction.isScSmooth_one hpair hmaps
      have hτR : IsScSmooth (E := pc.φ.model.E) (F := c.F.shift) R.U (τ ∘ R) :=
        ((hsf.snd hU).neg hU).congr hU fun _ _ => rfl
      exact (R.isScSmooth.scPair hU hτR).congr hU fun _ _ => rfl
  -- the bump `β(t, x) = β₂(x)`
  set β : (Fin n → ℝ) × X → ℝ := fun p => β₂ p.2 with hβdef
  have hβ : ((rnPolyfold n).prod PX).IsScSmoothMap realPolyfold β :=
    hβ₂.comp (MPolyfold.isScSmoothMap_snd (rnPolyfold n) PX)
  have hβs : tsupport β ⊆ pc.φ.source := by
    have : tsupport β ⊆ Prod.snd ⁻¹' tsupport β₂ :=
      closure_minimal (fun p hp => subset_closure (show β₂ p.2 ≠ 0 from hp))
        (isClosed_closure.preimage continuous_snd)
    exact fun p hp => ⟨mem_univ _, hβ₂s (this hp)⟩
  set S := StrongBundle.cutoffSection pc β τ with hSdef
  have hS : (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold n) PX)).IsScPlusSection S :=
    StrongBundle.isScPlusSection_cutoffSection_of_isChart hpcC hβ hβs hτ
  refine ⟨S, hS, fun t y hy hβy => ?_⟩
  change (c (Polyfold.pullbackSlice S t (c.φ.symm (c.φ y)))).2 = -(c.R (c.φ y, (c (f (c.φ.symm (c.φ (ψ t))))).2)).2
  rw [c.φ.symm_apply_apply hy, c.φ.symm_apply_apply (hψc t)]
  have hty : (t, y) ∈ pc.φ.source := ⟨mem_univ _, hy⟩
  have hSval : (c (Polyfold.pullbackSlice S t y)).2 = c.F.toBase 1 (β (t, y) • τ (pc.φ (t, y))) := congrArg Prod.snd (StrongBundle.apply_cutoffSection hτ.mapsTo hty)
  rw [hSval, show β (t, y) = 1 from hβy, one_smul]
  have hpcφ : pc.φ (t, y) = (t - 0, c.φ y) := rfl
  rw [hpcφ, hτbase _ (StrongRetr.mem_U_of_mem_O c.isRetraction (c.r_image ▸ c.φ.mapsTo_model _ hy))]
  change -(c.R (c.φ y, c.F.toBase 1 (ê₁ (t - 0 + 0)))).2 = _
  rw [sub_add_cancel, hê₁base t]

end SFT.Orientation
