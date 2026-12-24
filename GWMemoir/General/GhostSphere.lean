import GWMemoir.General.BubbleTreeUnstable
import GWMemoir.General.GenusTorus
import GWMemoir.General.DomainCompactnessGluing
import GWMemoir.General.DomainFamilyHolomorphic

/-!
# Simply connected components are standard spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.3, 1.4 and Remark 4.10.  A
component of a noded surface which is not stable is a sphere with at most two special points, or a torus without
special points.  A `J`-holomorphic map which is not constant on a component of genus zero has on it at least the
energy `ħ > 0` of a non-constant plane.

## Main results

* **`exists_spherePar`**: a simply connected component is parametrized by the standard sphere.
* `exists_sphereChart`: the coordinates of the standard sphere as holomorphic charts of the component.
* `IsJHolMap.energy_chart_le_area`: the energy in a chart of a component is at most the area on the component.
* **`exists_area_quantum`**: `∫_C u*ω ≥ ħ` on every component `C` of genus zero on which `u` is not constant.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric Function Module

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. The parametrization -/

/-- **A simply connected component is a standard sphere.** -/
theorem exists_spherePar {p : X.S} (h : SimplyConnectedSpace (connectedComponent p)) :
    ∃ g, P1soPar X p g := by
  classical
  rcases form_or_sphere X p with ⟨P, hP, hne⟩ | hg
  swap
  · exact hg
  exfalso
  have h0 : NodalSurface.genusOf (connectedComponent p) (compBase X p) = 0 := by
    have : Subsingleton (FundamentalGroup (connectedComponent p) (compBase X p)) := inferInstance
    have : Subsingleton (Additive (Abelianization (FundamentalGroup (connectedComponent p) (compBase X p)))) :=
      (QuotientGroup.mk_surjective (s := commutator
        (FundamentalGroup (connectedComponent p) (compBase X p)))).subsingleton
    rw [NodalSurface.genusOf, finrank_zero_of_subsingleton]
  have hsub : Subsingleton (PeriodSpace (connectedComponent p) (compBase X p)) := by
    refine (finrank_zero_iff (R := ℝ)).1 ?_
    rw [← two_mul_genusOf, h0]
  have hCo := p1ut_isOpen_comp X p
  have hco (ρ : ℂ →+ ℝ) :
      P1utCo fun y w => if y ∈ connectedComponent p then ρ (P y w) else 0 := by
    intro y
    by_cases hy : y ∈ connectedComponent p
    · filter_upwards [hP.co y hy, hCo.mem_nhds hy] with z h1 h2
      obtain ⟨k, hk⟩ := h1
      filter_upwards [hk] with w hw
      simp only [if_pos hy, if_pos h2]
      rw [hw, hk.self_of_nhds, map_add, map_add]; ring
    · have h1 : (connectedComponent p)ᶜ ∈ 𝓝 y := isClosed_connectedComponent.isOpen_compl.mem_nhds hy
      filter_upwards [h1] with z hz
      exact Eventually.of_forall fun w => by simp only [if_neg hy, if_neg hz]
  obtain ⟨G₁, h₁⟩ := (componentPeriods_eq_zero_iff p ⟨_, hco Complex.reAddGroupHom⟩).1
    (Subsingleton.elim _ _)
  obtain ⟨G₂, h₂⟩ := (componentPeriods_eq_zero_iff p ⟨_, hco Complex.imAddGroupHom⟩).1
    (Subsingleton.elim _ _)
  set f : X.S → ℂ := fun q => ⟨G₁ q, G₂ q⟩ with hf
  have hloc : ∀ y ∈ connectedComponent p, ∀ᶠ w in 𝓝 y, f w = P y w + (f y - P y y) := by
    intro y hy
    filter_upwards [h₁ y hy, h₂ y hy] with w a b
    simp only [if_pos hy, Complex.coe_reAddGroupHom, Complex.coe_imAddGroupHom] at a b
    apply Complex.ext
    · simp only [hf, Complex.add_re, Complex.sub_re]; linear_combination a
    · simp only [hf, Complex.add_im, Complex.sub_im]; linear_combination b
  have hhol : ∀ y ∈ connectedComponent p, P1uaHolAt X f y := fun y hy =>
    ((hP.hol y hy).add (P1uaHolAt.const _ y)).congr ((hloc y hy).mono fun w hw => hw.symm)
  have hconst := hol_const_on_component hhol
  refine hne p mem_connectedComponent ?_
  filter_upwards [hloc p mem_connectedComponent, hCo.mem_nhds mem_connectedComponent] with w a b
  rw [hconst w b] at a
  linear_combination -a

/-- The standard sphere with `m` marked points. -/
private def stdSphere (m : ℕ) : NodalSurface m :=
  have : Infinite S2 := Infinite.of_injective zetaS.symm fun z w h => by
    rw [← zetaS_symm_apply z, h, zetaS_symm_apply]
  sphere3.setMarked (fun i : Fin m => Infinite.natEmbedding S2 i.1)
    (fun i j h => Fin.ext ((Infinite.natEmbedding S2).injective h)) fun _ p hp => by cases hp

/-- **The coordinates of the sphere are holomorphic charts of the component.** -/
theorem exists_sphereChart {p : X.S} {g : S2 → X.S} (hg : P1soPar X p g)
    {ψ : OpenPartialHomeomorph S2 ℂ} (hψ : HolChart jStd ψ) :
    ∃ φ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X φ ∧ φ.target = ψ.target ∧ φ.source = g '' ψ.source ∧
      (∀ z, φ.symm z = g (ψ.symm z)) ∧ ∀ q ∈ ψ.source, φ (g q) = ψ q := by
  have h1 : ∀ q, HolMapAt (stdSphere m) X g q := fun q =>
    holMapAt_of_hasMFDerivAt (X := stdSphere m) (X' := X) hg.smooth.continuous.continuousAt
      (Eventually.of_forall fun y => ⟨_, ((hg.smooth y).mdifferentiableAt (by simp)).hasMFDerivAt, hg.holo y⟩)
  have hψ' : P1soHolChart (stdSphere m) ψ := ⟨hψ.smooth, hψ.smooth_symm, hψ.holo⟩
  have h2 : ∀ z ∈ ψ.target, HolInto X (fun z => g (ψ.symm z)) z := fun z hz => by
    obtain ⟨φ, hφ, hq, ha⟩ := h1 (ψ.symm z)
    have h3 : AnalyticAt ℂ (fun w => φ (ψ.symm w)) z :=
      p1ua_trans_analyticAt (X := stdSphere m) hψ' hφ hz hq
    refine (HolInto.comp_analytic (h := fun z => g (φ.symm z)) (τ := fun w => φ (ψ.symm w)) ha h3).congr ?_
    filter_upwards [(ψ.continuousAt_symm hz).eventually (φ.open_source.mem_nhds hq)] with w hw
    change g (φ.symm (φ (ψ.symm w))) = _
    rw [φ.left_inv hw]
  have h3 : InjOn (fun z => g (ψ.symm z)) ψ.target := fun z hz w hw h => ψ.symm.injOn hz hw (hg.inj h)
  obtain ⟨φ, a1, a2, a3, a4, a5⟩ := exists_holChart_of_injOn ψ.open_target h2 h3
  refine ⟨φ, a1, a2, ?_, a4, fun q hq => ?_⟩
  · rw [a3, ← ψ.symm_image_target_eq_source, image_image]
  · have := a5 (ψ q) (ψ.map_source hq)
    simpa only [ψ.left_inv hq] using this

/-! ## 2. The energy on a component -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q} {V : X.S → Q}

/-- **The energy in a chart of a component** is at most the area on the component. -/
theorem IsJHolMap.energy_chart_le_area (hJ : IsTame om J) (h : IsJHolMap J X V) {x : X.S}
    {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) (hx : φ.source ⊆ connectedComponent x) :
    energy om J (fun z => V (φ.symm z)) φ.target ≤ ENNReal.ofReal (X.area om V x) := by
  classical
  have hC := isClopen_component x
  set w : X.S → Q := fun p => if p ∈ connectedComponent x then V p else V x with hw
  have w1 : ∀ p ∈ connectedComponent x, w =ᶠ[𝓝 p] V := fun p hp => by
    filter_upwards [hC.isOpen.mem_nhds hp] with p' hp' using if_pos hp'
  have w2 : ∀ p ∉ connectedComponent x, w =ᶠ[𝓝 p] fun _ => V x := fun p hp => by
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hp] with p' hp' using if_neg hp'
  have hwh : IsJHolMap J X w := fun ψ hψ => by
    have key : ∀ z ∈ ψ.target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun z => w (ψ.symm z)) z ∧
        du E (fun z => w (ψ.symm z)) z Complex.I =
          J.J (w (ψ.symm z)) (du E (fun z => w (ψ.symm z)) z 1) := fun z hz => by
      by_cases hp : ψ.symm z ∈ connectedComponent x
      · have he : (fun z => w (ψ.symm z)) =ᶠ[𝓝 z] fun z => V (ψ.symm z) :=
          (ψ.continuousAt_symm hz).eventually (w1 _ hp)
        refine ⟨((h ψ hψ).smooth.contMDiffAt (ψ.open_target.mem_nhds hz)).congr_of_eventuallyEq he, ?_⟩
        have h9 : w (ψ.symm z) = V (ψ.symm z) := he.self_of_nhds
        have h8 : du E (fun z => w (ψ.symm z)) z = du E (fun z => V (ψ.symm z)) z := by
          rw [du, he.mfderiv_eq]; rfl
        rw [h8, h9]
        exact (h ψ hψ).holo z hz
      · have he : (fun z => w (ψ.symm z)) =ᶠ[𝓝 z] fun _ => V x :=
          (ψ.continuousAt_symm hz).eventually (w2 _ hp)
        refine ⟨contMDiffAt_const.congr_of_eventuallyEq he, ?_⟩
        have h0 : du E (fun z => w (ψ.symm z)) z = 0 := by
          rw [du, he.mfderiv_eq]; exact mfderiv_const
        rw [h0]; exact (map_zero _).symm
    exact ⟨fun z hz => (key z hz).1.contMDiffWithinAt, fun z hz => (key z hz).2⟩
  have h1 := hwh.energy_chart_le hJ hφ
  have e1 : p1naPull X om w = (connectedComponent x).indicator (p1naPull X om V) := by
    funext p
    by_cases hp : p ∈ connectedComponent x
    · rw [indicator_of_mem hp, p1naPull_congr X om (w1 p hp)]
    · rw [indicator_of_notMem hp, p1naPull_of_const (w2 p hp)]
  have e2 : areaOn X om w univ = X.area om V x := by
    rw [areaOn, indicator_univ, e1]; rfl
  rw [e2] at h1
  refine le_of_eq_of_le ?_ h1
  refine setLIntegral_congr_fun φ.open_target.measurableSet fun z hz => ?_
  have he : (fun z => w (φ.symm z)) =ᶠ[𝓝 z] fun z => V (φ.symm z) :=
    (φ.continuousAt_symm hz).eventually (w1 _ (hx (φ.map_target hz)))
  change ENNReal.ofReal _ = ENNReal.ofReal _
  rw [energyDensity_congr_ghost he]
where
  energyDensity_congr_ghost {u v : ℂ → Q} {z : ℂ} (h : u =ᶠ[𝓝 z] v) :
      energyDensity om J u z = energyDensity om J v z := by
    simp only [energyDensity, du]
    rw [h.mfderiv_eq, h.self_of_nhds]

/-- **The energy quantum of the components of genus zero.** -/
theorem exists_area_quantum [CompactSpace Q] [T2Space Q] (hJ : IsTame om J) :
    ∃ ħ : ℝ, 0 < ħ ∧ ∀ (X : NodalSurface m) (V : X.S → Q), IsJHolMap J X V → ∀ x : X.S,
      SimplyConnectedSpace (connectedComponent x) → 0 < X.area om V x → ħ ≤ X.area om V x := by
  obtain ⟨ħ, hħ, hq⟩ := exists_energy_quantum (om := om) hJ
  refine ⟨ħ, hħ, fun X V hV x hsc hpos => ?_⟩
  obtain ⟨g, hg⟩ := exists_spherePar hsc
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_sphereChart hg holChart_zetaS
  rw [zetaS_target] at h2
  have hsub : φ.source ⊆ connectedComponent x := by
    rw [h3]; rintro _ ⟨q, -, rfl⟩; exact hg.mem q
  have hE := hV.energy_chart_le_area hJ h1 hsub
  have hhol := hV φ h1
  rw [h2] at hE hhol
  refine (ENNReal.ofReal_le_ofReal_iff hpos.le).1 ((hq _ hhol ?_).trans hE)
  by_contra hcon
  push Not at hcon
  -- otherwise the map is constant on the component
  have h6 : ∀ y ∈ connectedComponent x, V y = V (φ.symm 0) := by
    have hd : Dense (g ⁻¹' φ.source) := by
      have : g ⁻¹' φ.source = {inftyS}ᶜ := by
        rw [h3, preimage_image_eq _ hg.inj]
        ext q; rw [mem_zetaS_source]; rfl
      rw [this]
      exact dense_compl_singleton_ghost
    have hc : Continuous fun q => V (g q) := hV.contMDiff.continuous.comp hg.smooth.continuous
    have h7 := hc.ext_on hd (continuous_const (y := V (φ.symm 0))) fun q hq => by
      have := hcon (φ (g q)) 0
      rwa [φ.left_inv hq] at this
    intro y hy
    rw [← hg.range_eq] at hy
    obtain ⟨q, rfl⟩ := hy
    exact congrFun h7 q
  have h8 : X.area om V x = 0 := by
    have e1 : (connectedComponent x).indicator (p1naPull X om V) = fun _ => 0 := by
      funext y
      by_cases hy : y ∈ connectedComponent x
      · rw [indicator_of_mem hy]
        exact p1naPull_of_const (q := V (φ.symm 0)) (by
          filter_upwards [(isClopen_component x).isOpen.mem_nhds hy] with z hz using h6 z hz)
      · exact indicator_of_notMem hy _
    rw [← areaOn_component, areaOn, e1]; exact surfaceIntegral_zero
  exact hpos.ne' h8
where
  dense_compl_singleton_ghost : Dense ({inftyS}ᶜ : Set S2) := by
    intro q
    by_cases hq : q = inftyS
    · subst hq
      rw [mem_closure_iff_nhds]
      intro U hU
      have h1 : etaS.symm ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
        etaS.continuousAt_symm (mem_univ _) (by
          rw [← etaS_inftyS, etaS.left_inv inftyS_mem_etaS]; exact hU)
      obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 h1
      refine ⟨etaS.symm ((r / 2 : ℝ) : ℂ), hrU (by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
        linarith), fun h => ?_⟩
      have h2 := congrArg etaS (mem_singleton_iff.1 h)
      rw [etaS_symm_apply, etaS_inftyS] at h2
      exact (half_pos hr).ne' (by exact_mod_cast h2)
    · exact subset_closure hq

end GWMemoir.General
