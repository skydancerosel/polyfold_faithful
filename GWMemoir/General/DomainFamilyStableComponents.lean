import GWMemoir.General.DeformationFlow
import GWMemoir.General.GenusOneAbelian
import GWMemoir.General.StabilizationSphere
import GWMemoir.General.NeckLimits

/-!
# Stability and stability by components

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Section 2.1: a noded surface with marked points is stable if its group of automorphisms is finite; equivalently every
component of genus `g` with `n` special points satisfies `2 g + n ≥ 3`.

One half is `isStable_of_components`.  Here is the converse.  On a sphere with at most two special points there is a
holomorphic vector field `w ∂/∂w` with zeros at these points; it is extended by zero to the other components.  A torus without
special points is the whole surface; it carries a holomorphic `1`-form without zeros, and the dual vector field.  For a stable
surface such fields vanish, as their flows are automorphisms.

## Main results

* `isHolField_of_read`: vector fields with analytic readings are holomorphic.
* `exists_field_of_sphere`, `exists_field_of_form`: the vector fields on a sphere and on a torus.
* **`hasStableComponents_of_isStable`**, `isStable_iff_hasStableComponents`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Complex

noncomputable section

namespace GWMemoir.General

open MarkedSurface

variable {m : ℕ} {X : NodalSurface m} {p : X.S}

/-! ## 1. Vector fields which are given in charts -/

/-- A vector field whose readings are analytic, in one chart at every point, is holomorphic. -/
theorem isHolField_of_read {V : X.S → E2} (h : ∀ x, ∃ φ : OpenPartialHomeomorph X.S ℂ, HolChart X.j φ ∧ x ∈ φ.source ∧
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f (φ x) ∧ ∀ᶠ z in 𝓝 x, V z = dci φ z (f (φ z))) : IsHolField X V := by
  have h' : ∀ x, ∃ φ : OpenPartialHomeomorph X.S ℂ, HolChart X.j φ ∧ x ∈ φ.source ∧
      AnalyticAt ℂ (readV φ V) (φ x) := fun x => by
    obtain ⟨φ, hφ, hx, f, hf, hV⟩ := h x
    refine ⟨φ, hφ, hx, hf.congr ?_⟩
    filter_upwards [SmoothChart.eventually_symm hx hV] with z hz
    rw [readV, hz.2, φ.right_inv hz.1]
    have := hφ.smoothChart.dc_dci (φ.map_target hz.1) (f z)
    exact this.symm
  have hs : SmoothVectorField V := smoothVectorField_of_read (F := ℂ) fun x => by
    obtain ⟨φ, hφ, hx, ha⟩ := h' x
    exact ⟨φ, hφ.smoothChart, hx, (ha.restrictScalars (𝕜 := ℝ)).contDiffAt⟩
  refine ⟨hs, isDbar_of_coeff hs 0 fun x => ?_⟩
  obtain ⟨φ, hφ, hx, ha⟩ := h' x
  refine ⟨φ, hφ, hx, ?_⟩
  have h1 := ha.differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [nodeKS_dbar_apply, h1.fderiv]
  have e0 : coeff φ (0 : Omega01 X.j).val (φ x) = 0 := by
    exact map_zero (dc φ (φ.symm (φ x)))
  rw [e0]
  have h2 : (fderiv ℂ (readV φ V) (φ x)) I = I * (fderiv ℂ (readV φ V) (φ x)) 1 := by
    have := (fderiv ℂ (readV φ V) (φ x)).map_smul I 1
    simpa only [smul_eq_mul, mul_one] using this
  simp only [ContinuousLinearMap.coe_restrictScalars']
  rw [h2, ← mul_assoc, I_mul_I]; ring

/-! ## 2. The field on a sphere -/

/-- **On a component of genus zero there is a holomorphic vector field with zeros at two given points**, which vanishes on
the other components. -/
theorem exists_field_of_sphere (h : SimplyConnectedSpace (connectedComponent p)) {a b : X.S} (hab : a ≠ b)
    (ha : a ∈ connectedComponent p) (hb : b ∈ connectedComponent p) :
    ∃ V, IsHolField X V ∧ V ≠ 0 ∧ V a = 0 ∧ V b = 0 ∧ ∀ x ∉ connectedComponent p, V x = 0 := by
  classical
  obtain ⟨g₀, hg₀⟩ := exists_spherePar h
  obtain ⟨g, hg, hga, hgb⟩ := exists_spherePar_two hg₀ hab ha hb
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_sphereChart hg holChart_zetaS
  obtain ⟨ψ, k1, k2, k3, k4, k5⟩ := exists_sphereChart hg holChart_etaS
  have hφ : HolChart X.j φ := holChart_of X h1
  have hψ : HolChart X.j ψ := holChart_of X k1
  rw [zetaS_target] at h2
  rw [etaS_target] at k2
  have hbφ : b ∈ φ.source := by rw [h3, ← hgb]; exact mem_image_of_mem _ zeroS_mem_zetaS
  have haψ : a ∈ ψ.source := by rw [k3, ← hga]; exact mem_image_of_mem _ inftyS_mem_etaS
  have haφ : a ∉ φ.source := by
    rw [h3, ← hga]; rintro ⟨q, hq, h⟩
    exact mem_zetaS_source.1 hq (hg.inj h)
  have hφb : φ b = 0 := by rw [← hgb, h5 _ zeroS_mem_zetaS, zetaS_zeroS]
  have hψa : ψ a = 0 := by rw [← hga, k5 _ inftyS_mem_etaS, etaS_inftyS]
  have hφC : φ.source ⊆ connectedComponent p := by rw [h3, ← hg.range_eq]; exact image_subset_range _ _
  have hψC : ψ.source ⊆ connectedComponent p := by rw [k3, ← hg.range_eq]; exact image_subset_range _ _
  have hinv : ∀ x ∈ φ.source, x ∈ ψ.source → φ x * ψ x = 1 := by
    intro x hx hx'
    rw [h3] at hx; rw [k3] at hx'
    obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨q', hq', h⟩ := hx'
    obtain rfl := hg.inj h
    rw [h5 _ hq, k5 _ hq']; exact stereo_mul hq hq'
  set V : X.S → E2 := extV φ id with hV
  have hVa : V a = 0 := extV_off _ haφ
  have hVb : V b = 0 := by rw [hV, extV_on _ hbφ, hφb]; exact map_zero _
  -- in the other coordinate
  have hVψ : ∀ x ∈ ψ.source, V x = dci ψ x (-ψ x) := by
    intro x hx
    by_cases hxφ : x ∈ φ.source
    · have e := hinv x hxφ hx
      have hx0 : φ x ≠ 0 := left_ne_zero_of_mul_eq_one e
      have c1 := hφ.smoothChart.hasFDerivAt_change hψ.smoothChart hxφ hx
      have c2 : HasFDerivAt (fun z => ψ (φ.symm z)) ((ContinuousLinearMap.toSpanSingleton ℂ (-(φ x ^ 2)⁻¹)).restrictScalars ℝ)
          (φ x) := by
        have c3 := (hasDerivAt_inv hx0).hasFDerivAt.restrictScalars ℝ
        refine c3.congr_of_eventuallyEq ?_
        have c4 := SmoothChart.eventually_symm hxφ (ψ.open_source.mem_nhds hx)
        filter_upwards [c4] with z hz
        have := hinv _ (φ.map_target hz.1) hz.2
        rw [φ.right_inv hz.1] at this
        exact eq_inv_of_mul_eq_one_right this
      have c5 := congrArg (fun T : ℂ →L[ℝ] ℂ => T (φ x)) (c1.unique c2)
      have c6 : dc ψ x (V x) = -ψ x := by
        rw [hV, extV_on _ hxφ]
        refine c5.trans ?_
        rw [eq_inv_of_mul_eq_one_right e]
        simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
        field_simp
      rw [← c6]; exact (hψ.smoothChart.dci_dc hx _).symm
    · have hxa : x = a := by
        obtain ⟨q, hq, rfl⟩ : x ∈ range g := by rw [hg.range_eq]; exact hψC hx
        rw [← hga]
        by_contra hne
        exact hxφ (h3 ▸ mem_image_of_mem _ (mem_zetaS_source.2 fun hq => hne (congrArg g hq)))
      rw [hxa, hVa, hψa, neg_zero, map_zero]
  refine ⟨V, isHolField_of_read fun x => ?_, ?_, hVa, hVb, fun x hx => extV_off _ fun hx' => hx (hφC hx')⟩
  · by_cases hx : x ∈ connectedComponent p
    · by_cases hxφ : x ∈ φ.source
      · refine ⟨φ, hφ, hxφ, id, analyticAt_id, ?_⟩
        filter_upwards [φ.open_source.mem_nhds hxφ] with z hz
        exact extV_on _ hz
      · have hxψ : x ∈ ψ.source := by
          rw [← hg.range_eq] at hx
          obtain ⟨q, rfl⟩ := hx
          rw [k3]
          refine mem_image_of_mem _ (mem_etaS_source.2 fun hq => hxφ ?_)
          rw [hq, hgb]; exact hbφ
        refine ⟨ψ, hψ, hxψ, fun z => -z, analyticAt_id.neg, ?_⟩
        filter_upwards [ψ.open_source.mem_nhds hxψ] with z hz
        exact hVψ z hz
    · obtain ⟨χ, hχ, hxχ⟩ := exists_holChart X X.j x
      refine ⟨χ, hχ, hxχ, fun _ => 0, analyticAt_const, ?_⟩
      filter_upwards [isClosed_connectedComponent.isOpen_compl.mem_nhds hx] with z hz
      rw [map_zero]; exact extV_off _ fun hz' => hz (hφC hz')
  · intro h0
    have h1t : (1 : ℂ) ∈ φ.target := h2 ▸ mem_univ _
    have e1 := congrFun h0 (φ.symm 1)
    rw [hV, extV_on _ (φ.map_target h1t), φ.right_inv h1t] at e1
    have e2 := hφ.smoothChart.dc_dci (φ.map_target h1t) (1 : ℂ)
    have e3 : dci φ (φ.symm 1) (1 : ℂ) = 0 := e1
    rw [e3, map_zero] at e2
    exact zero_ne_one e2

/-! ## 3. The field dual to a form without zeros -/

/-- **A connected closed surface with a holomorphic form without zeros has a holomorphic vector field without zeros.** -/
theorem exists_field_of_form {P : X.S → X.S → ℂ} (hP : LocalForm X p P) (hall : ∀ z, z ∈ connectedComponent p)
    (hinj : ∀ y, LocInj (P y) y) : ∃ V, IsHolField X V ∧ V ≠ 0 := by
  set F : X.S → ℂ → ℂ := fun y w => P y ((ctr y).symm w) with hF
  have hFa : ∀ y, AnalyticAt ℂ (F y) 0 := fun y => by
    have h := (hP.hol y (hall y)).read (ctr_hol y) (mem_ctr y)
    rwa [ctr_self] at h
  have hd : ∀ y, deriv (F y) 0 ≠ 0 := fun y => by
    obtain ⟨U, hU, hUi⟩ := hinj y
    have h1 := tendsto_symm (mem_ctr y)
    rw [ctr_self] at h1
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((h1.eventually hU).and
      ((hFa y).eventually_analyticAt.and ((ctr y).open_target.mem_nhds (zero_mem_ctr y))))
    refine GWMemoir.areaQ_deriv_ne_zero (hFa y) (Metric.ball_mem_nhds _ hr) ?_
    intro z hz w hw hzw
    have := hUi (hb z hz).1 (hb w hw).1 hzw
    exact (ctr y).symm.injOn (hb z hz).2.2 (hb w hw).2.2 this
  set V : X.S → E2 := fun y => dci (ctr y) y (deriv (F y) 0)⁻¹ with hV
  have hol : ∀ y, HolChart X.j (ctr y) := fun y => holChart_of X (ctr_hol y)
  refine ⟨V, isHolField_of_read fun y => ⟨ctr y, hol y, mem_ctr y, fun w => (deriv (F y) w)⁻¹, ?_, ?_⟩, fun h0 => ?_⟩
  · rw [ctr_self]; exact (hFa y).deriv.inv (hd y)
  · have h1 : ∀ᶠ z in 𝓝 y, AnalyticAt ℂ (F y) (ctr y z) := by
      have h2 := ((ctr y).continuousAt (mem_ctr y))
      rw [ContinuousAt, ctr_self] at h2
      exact h2.eventually (hFa y).eventually_analyticAt
    filter_upwards [h1, hP.co y (hall y), eventually_mem_ctr y] with z h2 h3 h4
    obtain ⟨c, hc⟩ := h3
    have h8 := analyticAt_trans (ctr_hol y) (ctr_hol z) h4 (mem_ctr z)
    rw [ctr_self] at h8
    have h9 : HasDerivAt (fun w => F y (ctr y ((ctr z).symm w))) (deriv (F y) (ctr y z) * coDeriv (ctr y) z) 0 :=
      HasDerivAt.comp (h₂ := F y) (h := fun w => ctr y ((ctr z).symm w)) 0
        (by rw [ctr_symm_zero]; exact h2.differentiableAt.hasDerivAt) h8.differentiableAt.hasDerivAt
    have h10 : deriv (F z) 0 = deriv (F y) (ctr y z) * coDeriv (ctr y) z := by
      rw [← (h9.sub_const c).deriv]
      refine Filter.EventuallyEq.deriv_eq ?_
      have h10 := tendsto_symm (mem_ctr z)
      rw [ctr_self] at h10
      filter_upwards [h10.eventually hc, h10.eventually ((ctr y).open_source.mem_nhds h4)] with w h11 h12
      simp only [hF]
      rw [(ctr y).left_inv h12, h11]; ring
    have h11 : dc (ctr y) z (V z) = (deriv (F y) (ctr y z))⁻¹ := by
      have a1 := (hol z).smoothChart.hasFDerivAt_change (hol y).smoothChart (mem_ctr z) h4
      rw [ctr_self] at a1
      have a2 := h8.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
      have a3 := congrArg (fun T : ℂ →L[ℝ] ℂ => T (deriv (F z) 0)⁻¹) (a1.unique a2)
      refine a3.trans ?_
      have a4 := hd z
      rw [h10] at a4 ⊢
      have a5 := left_ne_zero_of_mul a4
      have a6 := right_ne_zero_of_mul a4
      change (deriv (F y) (ctr y z) * coDeriv (ctr y) z)⁻¹ * coDeriv (ctr y) z = _
      field_simp
    rw [← h11]; exact ((hol y).smoothChart.dci_dc h4 _).symm
  · have e1 := congrFun h0 p
    have e2 := (hol p).smoothChart.dc_dci (mem_ctr p) (deriv (F p) 0)⁻¹
    have e3 : dci (ctr p) p (deriv (F p) 0)⁻¹ = 0 := e1
    rw [e3, map_zero] at e2
    exact inv_ne_zero (hd p) e2.symm

/-! ## 4. Stability by components -/

lemma exists_pair_of_ncard_le {S : Set X.S} (hS : S.ncard ≤ 2) (hf : S.Finite) (hsub : S ⊆ connectedComponent p) :
    ∃ a b, a ≠ b ∧ a ∈ connectedComponent p ∧ b ∈ connectedComponent p ∧ S ⊆ {a, b} := by
  have hinf : (connectedComponent p).Infinite :=
    infinite_of_mem_nhds p ((p1ut_isOpen_comp X p).mem_nhds mem_connectedComponent)
  obtain ⟨t, hSt, htC, ht⟩ : ∃ t, S ⊆ t ∧ t ⊆ connectedComponent p ∧ t.ncard = 2 := by
    obtain ⟨t, h1, h2, h3⟩ := hinf.exists_superset_ncard_eq hsub hf hS
    exact ⟨t, h1, h2, h3⟩
  obtain ⟨a, b, hab, rfl⟩ := ncard_eq_two.1 ht
  exact ⟨a, b, hab, htC (by simp), htC (by simp), hSt⟩

/-- **Stability is stability by components** (Definition 1.3 and Section 2.1): if the group of the automorphisms of `(S, j, M, D)`
is finite, then no component is a sphere with at most two special points or a torus without special points. -/
theorem hasStableComponents_of_isStable {L : Type} {α : MarkedSurface L} (h : α.Admissible) (hst : α.IsStable) :
    HasStableComponents α.X α.marks := by
  intro x hx
  have key : ∀ {V : α.X.S → E2}, IsHolField α.X V → V ≠ 0 → (∀ z ∈ α.Z, V z = 0) → False := fun hV h0 hz =>
    h0 (holomorphic_field_eq_zero_of_stable hst hV hz)
  have hZ : (α.marks ∪ nodalPts α.X).Finite := finite_Z h
  have hsph : SimplyConnectedSpace (connectedComponent x) →
      ((α.marks ∪ α.X.nodalPts) ∩ connectedComponent x).ncard ≤ 2 → False := fun h1 h2 => by
    obtain ⟨a, b, hab, ha, hb, hS⟩ := exists_pair_of_ncard_le h2 (hZ.subset inter_subset_left) inter_subset_right
    obtain ⟨V, hV, hV0, hVa, hVb, hVC⟩ := exists_field_of_sphere h1 hab ha hb
    refine key hV hV0 fun z hz => ?_
    by_cases hzC : z ∈ connectedComponent x
    · rcases hS ⟨hz, hzC⟩ with rfl | rfl
      exacts [hVa, hVb]
    · exact hVC z hzC
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hsph h1 h2
  · have hns : α.X.special ∩ connectedComponent x = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      have : z ∈ (α.marks ∪ α.X.nodalPts) ∩ connectedComponent x := by
        refine ⟨?_, hz.2⟩
        rcases hz.1 with ⟨i, -⟩ | h
        · exact i.elim0
        · exact Or.inr h
      rw [h2] at this; exact this
    have hall := mem_component_of_no_special hns
    obtain ⟨hn, hsn⟩ := stabilityNumber_of_no_special hns
    have hg : α.X.arithGenus ≤ 1 := by
      have := genusOf_le_one_of_commute (X := α.X) x (h1 _)
      rw [stabilityNumber, hns, ncard_empty] at hsn
      push_cast at hsn
      omega
    rcases form_or_sphere α.X x with ⟨P, hP, hne⟩ | ⟨g, hg'⟩
    · obtain ⟨V, hV, hV0⟩ := exists_field_of_form hP hall fun y => hP.locInj_of_index hne hall (by
        rw [index_funSys, hn, ncard_empty]; push_cast; omega) y
      refine key hV hV0 fun z hz => ?_
      have : z ∈ (α.marks ∪ α.X.nodalPts) ∩ connectedComponent x := ⟨hz, hall z⟩
      rw [h2] at this; exact this.elim
    · exact hsph (simplyConnected_of_par hg') (by rw [h2, ncard_empty]; omega)

/-- **The two definitions of stability agree.** -/
theorem isStable_iff_hasStableComponents {L : Type} {α : MarkedSurface L} (h : α.Admissible) :
    α.IsStable ↔ HasStableComponents α.X α.marks :=
  ⟨hasStableComponents_of_isStable h, isStable_of_components h⟩

end GWMemoir.General
