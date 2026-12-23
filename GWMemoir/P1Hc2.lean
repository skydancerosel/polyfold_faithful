import GWMemoir.P1Hc1
import GWMemoir.P1Zf11

/-!
# Regular values, integrality of the area, and isomorphisms of the domain

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1, 1.4, 1.5,
for maps `u : S → S²` of the class `(k, δ)`, `k ≥ 3`, `0 < δ ≤ 2π`, not necessarily holomorphic.

* **`p1hc_exists_regular`**: regular values exist, off any finite set (Sard's theorem).
* **`p1hc_integral`**, **`p1hc_area_int`**: the area `∫_C u*ω` of a component is an integral
  multiple of the area `p1soA` of `S²`.
* `p1hc_sgn_comp`, `p1hc_regVal_comp`, **`p1hc_T_comp`**, **`p1hc_area_comp`**: signs, regular
  values and areas are invariant under isomorphisms of the domain.
* **`p1hc_reg_comp`**: the regularity `P1jcReg` of the maps of stable maps is invariant under
  isomorphisms of the domain.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory

noncomputable section

namespace GWMemoir

/-! ## 1. Regular values -/

section Sard

variable {m : ℕ} {X : NodalSurface m} {u : X.S → S2}

lemma p1hc_DTau_inj (y : E2) : Injective (p1soDTau y) := by
  have hsurj : ∀ w, ∃ v, p1soDTau y v = w := fun w => by
    refine ⟨p1soC (DsigS 1 (by norm_num) (p1soTau y) w), ?_⟩
    change DtauS 1 _ (p1soC.symm y) (p1soC.symm (p1soC _)) = w
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact DtauS_DsigS 1 (by norm_num) _ w
  exact (LinearMap.injective_iff_surjective (f := (p1soDTau y : E2 →ₗ[ℝ] E2))).2 hsurj

lemma p1hc_inj_of_det {A : E2 →L[ℝ] E2} (h : A.det ≠ 0) : Injective A := by
  have h1 : IsUnit (A : E2 →ₗ[ℝ] E2) :=
    (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  exact ((Module.End.isUnit_iff _).1 h1).1

lemma p1hc_areaT_surj {i : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target) :
    Surjective (X.areaT i y) :=
  (LinearMap.injective_iff_surjective (f := (X.areaT i y : E2 →ₗ[ℝ] E2))).1 (p1hc_areaT_inj hy)

/-- **Regular values exist** (the theorem of Sard in equal dimensions): for `u` of class `C¹` off
the finite set `P` and a finite set `Z` there is `q ∉ Z ∪ u(P)`, not the pole of the stereographic
chart, such that `du` is injective at all preimages of `q`. -/
theorem p1hc_exists_regular {P : Set X.S} (hP : P.Finite)
    (hu : ∀ y ∉ P, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 u y) {Z : Set S2} (hZ : Z.Finite) :
    ∃ q ∈ (holChart 1 (by norm_num)).source, q ∉ Z ∧
      (∀ y, u y = q → y ∉ P) ∧ ∀ C : Set X.S, P1hcRegVal X u C q := by
  classical
  obtain ⟨ρ, s, hsupp, h1, -⟩ := p1na_surfaceIntegral_eq_sum X
  set R := (holChart 1 (by norm_num)).source with hR
  set K : X.S → Set E2 := fun i => {v | v ∈ (extChartAt 𝓘(ℝ, E2) i).target ∧ X.areaPt i v ∉ P ∧
    u (X.areaPt i v) ∈ R ∧ ¬ Injective (p1soDu X u (X.areaPt i v))} with hK
  set N : Set E2 := (⋃ i ∈ s, (fun v => p1soPsi (u (X.areaPt i v))) '' K i) ∪
    p1soTau ⁻¹' (Z ∪ u '' P) with hN
  have hN0 : volume N = 0 := by
    refine measure_union_null ((measure_biUnion_null_iff s.countable_toSet).2 fun i _ => ?_) ?_
    · choose! A hA hDA _ _ using fun v (hv : v ∈ K i) =>
        p1hc_dens hv.1 ((hu _ hv.2.1).mdifferentiableAt one_ne_zero) hv.2.2.1
      refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
        (fun v hv => (hA v hv).hasFDerivWithinAt) fun v hv => ?_
      by_contra hd
      refine hv.2.2.2 fun a b hab => ?_
      obtain ⟨a', rfl⟩ := p1hc_areaT_surj hv.1 a
      obtain ⟨b', rfl⟩ := p1hc_areaT_surj hv.1 b
      rw [← hDA v hv, ← hDA v hv] at hab
      rw [p1hc_inj_of_det hd (p1hc_DTau_inj _ hab)]
    · exact ((hZ.union (hP.image u)).preimage p1so_tau_inj.injOn).measure_zero volume
  obtain ⟨w, hw⟩ : ∃ w, w ∉ N := by
    by_contra h
    push Not at h
    rw [eq_univ_of_forall h] at hN0
    exact (isOpen_univ.measure_pos (volume : Measure E2) univ_nonempty).ne' hN0
  have hw2 : p1soTau w ∉ Z ∪ u '' P := fun h => hw (Or.inr h)
  have hnP : ∀ y, u y = p1soTau w → y ∉ P := fun y hy hyP => hw2 (Or.inr ⟨y, hyP, hy⟩)
  refine ⟨p1soTau w, p1so_tau_mem w, fun h => hw2 (Or.inl h), hnP, fun C y _ hy => ⟨?_, ?_⟩⟩
  · filter_upwards [hP.isClosed.isOpen_compl.mem_nhds (hnP y hy)] with z hz using hu z hz
  · by_contra hni
    obtain ⟨i, hi, hne⟩ : ∃ i ∈ s, ρ i y ≠ 0 := by
      by_contra h
      push Not at h
      have := h1 y
      rw [Finset.sum_eq_zero h] at this
      exact zero_ne_one this
    have hys : y ∈ (extChartAt 𝓘(ℝ, E2) i).source := hsupp i (subset_tsupport _ hne)
    have e := NodalSurface.areaPt_extChartAt (X := X) hys
    refine hw (Or.inl (mem_iUnion₂.2 ⟨i, hi, extChartAt 𝓘(ℝ, E2) i y,
      ⟨(extChartAt 𝓘(ℝ, E2) i).map_source hys, ?_, ?_, ?_⟩, ?_⟩))
    · rw [e]; exact hnP y hy
    · rw [e, hy]; exact p1so_tau_mem w
    · rw [e]; exact hni
    · change p1soPsi (u (X.areaPt i _)) = w
      rw [e, hy, p1so_psi_tau]

/-- **Integrality.**  The integral of `u*ω` over an open and closed set is an integral multiple of
the area of `S²`, for an admissible map which is `C¹` off a finite set. -/
theorem p1hc_integral (hu : P1jcAdm X u) {P : Set X.S} (hP : P.Finite)
    (hu1 : ∀ y ∉ P, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 u y) (huc : Continuous u) {C : Set X.S}
    (hCo : IsOpen C) (hCc : IsClosed C) :
    ∃ n : ℤ, p1jcT X C u (fun _ => 1) = n * p1soA := by
  obtain ⟨q, hq, -, -, hr⟩ := p1hc_exists_regular hP hu1 finite_empty
  have hf := p1hc_fib_finite huc hCc hq (hr C)
  exact ⟨_, p1hc_degree hu huc hCo hCc hq (hr C) (F := hf.toFinset) fun y => hf.mem_toFinset⟩

end Sard

/-! ## 2. Isomorphisms of the domain -/

section Iso

variable {m : ℕ} {X Y : NodalSurface m} (f : X.Iso Y) {v : Y.S → S2}

/-- The differential of an isomorphism, in the coordinates `E2`. -/
def p1hcDf (z : X.S) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ z

lemma p1hc_Df_J (z : X.S) (w : E2) : p1hcDf f z (X.j.J z w) = Y.j.J (f.φ z) (p1hcDf f z w) :=
  congrArg (fun T : E2 →L[ℝ] E2 => T w) (f.holo z)

lemma p1hc_Df_inj (z : X.S) : Injective (p1hcDf f z) := by
  have h1 := mfderiv_comp z (f.φ.symm.mdifferentiable (by simp) (f.φ z))
    (f.φ.mdifferentiable (by simp) z)
  have h2 : f.φ.symm ∘ f.φ = id := funext f.φ.symm_apply_apply
  rw [h2, mfderiv_id] at h1
  exact LeftInverse.injective (g := (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ.symm (f.φ z) : E2 →L[ℝ] E2))
    fun w => (congrArg (fun T : E2 →L[ℝ] E2 => T w) h1).symm

lemma p1hc_Du_comp {z : X.S} (hv : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) v (f.φ z)) (w : E2) :
    p1soDu X (fun y => v (f.φ y)) z w = p1soDu Y v (f.φ z) (p1hcDf f z w) := by
  have h1 := mfderiv_comp z hv (f.φ.mdifferentiable (by simp) z)
  exact congrArg (fun T : E2 →L[ℝ] E2 => T w) h1

/-- **The sign is invariant under isomorphisms.** -/
lemma p1hc_sgn_comp {z : X.S} (hv : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) v (f.φ z)) :
    p1hcSgn X (fun y => v (f.φ y)) z = p1hcSgn Y v (f.φ z) := by
  have h0 : p1hcDf f z (areaE 0) ≠ 0 := fun h =>
    p1hc_areaE_ne 0 (p1hc_Df_inj f z (h.trans (map_zero _).symm))
  rw [p1hc_sgn_eq (f.φ z) h0, ← p1hc_Df_J, ← p1hc_Du_comp f hv, ← p1hc_Du_comp f hv]
  rfl

lemma p1hc_regVal_comp {D : Set Y.S} {q : S2} (h : P1hcRegVal Y v D q) :
    P1hcRegVal X (fun y => v (f.φ y)) (f.φ ⁻¹' D) q := fun y hy hq => by
  obtain ⟨h1, h2⟩ := h (f.φ y) hy hq
  constructor
  · filter_upwards [f.φ.continuous.continuousAt.eventually h1] with z hz
    exact ContMDiffAt.comp z hz ((f.φ.contMDiff z).of_le (by simp))
  · intro a b hab
    have hd := h1.self_of_nhds.mdifferentiableAt one_ne_zero
    rw [p1hc_Du_comp f hd, p1hc_Du_comp f hd] at hab
    exact p1hc_Df_inj f y (h2 hab)

/-- **The integral of `u*ω` is invariant under isomorphisms of the domain.** -/
theorem p1hc_T_comp (hv : P1jcAdm Y v) (hu : P1jcAdm X fun y => v (f.φ y)) {P : Set Y.S}
    (hP : P.Finite) (hv1 : ∀ y ∉ P, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 v y) (hvc : Continuous v)
    {D : Set Y.S} (hDo : IsOpen D) (hDc : IsClosed D) :
    p1jcT X (f.φ ⁻¹' D) (fun y => v (f.φ y)) (fun _ => 1) = p1jcT Y D v fun _ => 1 := by
  classical
  obtain ⟨q, hq, -, -, hr⟩ := p1hc_exists_regular hP hv1 finite_empty
  have hf := p1hc_fib_finite hvc hDc hq (hr D)
  have hF : ∀ y, y ∈ hf.toFinset ↔ y ∈ D ∧ v y = q := fun y => hf.mem_toFinset
  have hF' : ∀ y, y ∈ hf.toFinset.image f.φ.symm ↔ y ∈ f.φ ⁻¹' D ∧ v (f.φ y) = q := fun y => by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have := (hF z).1 hz
      rw [mem_preimage, f.φ.apply_symm_apply]
      exact this
    · intro h
      exact ⟨f.φ y, (hF _).2 h, f.φ.symm_apply_apply y⟩
  rw [p1hc_degree hu (hvc.comp f.φ.continuous) (hDo.preimage f.φ.continuous)
    (hDc.preimage f.φ.continuous) hq (p1hc_regVal_comp f (hr D)) hF',
    p1hc_degree hv hvc hDo hDc hq (hr D) hF, Finset.sum_image (g := fun y : Y.S => f.φ.symm y)
      fun a _ b _ h => f.φ.symm.injective h]
  congr 2
  refine Finset.sum_congr rfl fun y hy => ?_
  have h1 := (hr D y ((hF y).1 hy).1 ((hF y).1 hy).2).1.self_of_nhds.mdifferentiableAt one_ne_zero
  have e : f.φ (f.φ.symm y) = y := f.φ.apply_symm_apply y
  rw [p1hc_sgn_comp f (by rw [e]; exact h1), e]

/-- An isomorphism maps components to components. -/
lemma p1hc_comp_preimage (x : X.S) :
    f.φ ⁻¹' connectedComponent (f.φ x) = connectedComponent x := by
  refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
  · have h1 := f.φ.symm.continuous.image_connectedComponent_subset (f.φ x)
    rw [f.φ.symm_apply_apply] at h1
    exact h1 ⟨f.φ y, hy, f.φ.symm_apply_apply y⟩
  · exact f.φ.continuous.image_connectedComponent_subset x ⟨y, hy, rfl⟩

lemma p1hc_K_iff (x y : X.S) :
    p1soK Y (f.φ x) = p1soK Y (f.φ y) ↔ p1soK X x = p1soK X y := by
  rw [p1soK_eq, p1soK_eq, ← p1hc_comp_preimage f y, mem_preimage]

/-! ### The regularity classes -/

/-- **The class `(k, δ)` at a point is invariant under isomorphisms.** -/
lemma p1hc_isClassNear_comp {k : ℕ} {δ : ℝ} {x : X.S}
    (h : Y.IsClassNear (E := E2) k δ v (f.φ x)) :
    X.IsClassNear (E := E2) k δ (fun y => v (f.φ y)) x := by
  obtain ⟨φ, hφ, s₀, hs, hH⟩ := h
  have hp : ∀ z, f.φ (f.φ.symm (φ.symm z)) = φ.symm z := fun z => f.φ.apply_symm_apply _
  refine ⟨f.φ.toHomeomorph.toOpenPartialHomeomorph.trans φ, ⟨?_, hφ.2.1, fun y hy => ?_⟩, s₀,
    fun p hp' => ⟨?_, ?_⟩, fun ℓ => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ _, hφ.1⟩
  · have hy' : f.φ y ∈ φ.source := by
      rw [OpenPartialHomeomorph.trans_source] at hy
      exact hy.2
    obtain ⟨h1, h2⟩ := hφ.2.2 (f.φ y) hy'
    have h3 := f.φ.mdifferentiable (by simp) y
    refine ⟨h1.comp y h3, fun w => ?_⟩
    have h4 : ∀ w : E2, (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun y => φ (f.φ y)) y w) =
        (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (f.φ y) (p1hcDf f y w)) := fun w =>
      congrArg (fun T : E2 →L[ℝ] ℂ => T w) (mfderiv_comp y h1 h3)
    refine (h4 _).trans ?_
    rw [p1hc_Df_J, h2]
    exact congrArg (Complex.I * ·) (h4 w).symm
  · rw [OpenPartialHomeomorph.trans_target]
    exact ⟨(hs p hp').1, mem_univ _⟩
  · change v (f.φ (f.φ.symm (φ.symm _))) ∈ _
    rw [hp]; exact (hs p hp').2
  · have e : ∀ p, v (f.φ (X.polar (f.φ.toHomeomorph.toOpenPartialHomeomorph.trans φ) p)) =
        v (Y.polar φ p) := fun p => congrArg v (hp _)
    simp only [e]
    exact hH ℓ

/-- **The class `H^k_loc` is invariant under isomorphisms.** -/
lemma p1hc_isHlocNear_comp {k : ℕ} (hv : Continuous v) {x : X.S}
    (h : Y.IsHlocNear (E := E2) k v (f.φ x)) :
    X.IsHlocNear (E := E2) k (fun y => v (f.φ y)) x := by
  refine p1jc_isHlocNear_of (hv.comp f.φ.continuous).continuousAt ?_
  have h1 := p1jc_sobInvHloc hv h
  set φc := f.φ.toHomeomorph.toOpenPartialHomeomorph.trans (chartAt E2 (f.φ x)) with hφc
  have hsrc : ∀ y ∈ φc.source, f.φ y ∈ (chartAt E2 (f.φ x)).source := fun y hy => by
    rw [hφc, OpenPartialHomeomorph.trans_source] at hy
    exact hy.2
  have htgt : ∀ w ∈ φc.target, w ∈ (chartAt E2 (f.φ x)).target := fun w hw => by
    rw [hφc, OpenPartialHomeomorph.trans_target] at hw
    exact hw.1
  refine (sobInvHloc_iff_chart (k := k) sobInv_LE2 φc (fun y hy => ?_) (fun w hw => ?_)
    (y := x) ?_ _).2 ?_
  · exact ContMDiffAt.comp (g := chartAt E2 (f.φ x)) y
      ((contMDiffOn_chart.contMDiffAt ((chartAt E2 (f.φ x)).open_source.mem_nhds (hsrc y hy))))
      (f.φ.contMDiff y)
  · exact ContMDiffAt.comp (g := f.φ.symm) w (f.φ.symm.contMDiff _)
      (contMDiffOn_chart_symm.contMDiffAt ((chartAt E2 (f.φ x)).open_target.mem_nhds (htgt w hw)))
  · rw [hφc, OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ _, mem_chart_source E2 (f.φ x)⟩
  · refine SobInvAt.congr h1 (Eventually.of_forall fun w => ?_)
    have e : f.φ (φc.symm w) = (extChartAt 𝓘(ℝ, E2) (f.φ x)).symm w := f.φ.apply_symm_apply _
    simp only [Function.comp]
    rw [e]

/-- **The regularity of a stable map is invariant under isomorphisms of the domain.** -/
theorem p1hc_reg_comp {k : ℕ} {δ : ℝ} (hv : P1jcReg Y k δ v) :
    P1jcReg X k δ fun y => v (f.φ y) where
  continuous := hv.continuous.comp f.φ.continuous
  nodal p hp x hx := p1hc_isClassNear_comp f (hv.nodal (Sym2.map f.φ p)
    (by rw [← f.nodes]; exact mem_image_of_mem _ hp) (f.φ x) (Sym2.mem_map.2 ⟨x, hx, rfl⟩))
  regular x hx := p1hc_isHlocNear_comp f hv.continuous (hv.regular (f.φ x) fun p hp hxp => by
    rw [← f.nodes] at hp
    obtain ⟨p', hp', rfl⟩ := hp
    obtain ⟨y, hy, he⟩ := Sym2.mem_map.1 hxp
    rw [f.φ.injective he] at hy
    exact hx p' hp' hy)

/-- The map of a stable map is `C¹` off the nodal points. -/
lemma p1hc_reg_C1 {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hv : P1jcReg Y k δ v) :
    ∀ y ∉ Y.nodalPts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 v y := fun y hy =>
  p1so_contMDiffAt_of_isHlocNear Y hk hv.continuous
    (hv.regular y fun p hp hyp => hy ⟨p, hp, hyp⟩)

/-- **The area of a component is invariant under isomorphisms of the domain.** -/
theorem p1hc_area_comp {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi)
    (hv : P1jcReg Y k δ v) (x : X.S) :
    X.area omS2 (fun y => v (f.φ y)) x = Y.area omS2 v (f.φ x) := by
  have : LocallyConnectedSpace Y.S := ChartedSpace.locallyConnectedSpace E2 Y.S
  rw [← p1jc_T_one, ← p1jc_T_one, ← p1hc_comp_preimage f x]
  exact p1hc_T_comp f (hv.adm hk hδ hδ') ((p1hc_reg_comp f hv).adm hk hδ hδ') Y.finite_nodalPts
    (p1hc_reg_C1 hk hv) hv.continuous isOpen_connectedComponent isClosed_connectedComponent

/-- **Integrality on the components.** -/
theorem p1hc_area_int {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi)
    (hv : P1jcReg Y k δ v) (y : Y.S) : ∃ n : ℤ, Y.area omS2 v y = n * p1soA := by
  have : LocallyConnectedSpace Y.S := ChartedSpace.locallyConnectedSpace E2 Y.S
  rw [← p1jc_T_one]
  exact p1hc_integral (hv.adm hk hδ hδ') Y.finite_nodalPts (p1hc_reg_C1 hk hv) hv.continuous
    isOpen_connectedComponent isClosed_connectedComponent

end Iso

end GWMemoir
