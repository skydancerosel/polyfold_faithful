import SFT.Invariance.ConstSphereKernel
import SFT.Building.CylRegularRepBuilding
import SFT.Building.FiltrationPeriods
import GWMemoir.General.GenusLocal
import GWMemoir.P1Hc2

/-!
# Holomorphic curves without punctures and with area `0` are constant

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 2 and 3.1; the setting is that of a stable Hamiltonian structure `(λ, ω)` on a closed manifold `Q` with a compatible `J`.

* `eq_zero_of_surfaceIntegral_eq_zero`: a continuous field of alternating forms which is not negative on complex lines and has the integral `0` vanishes on complex lines.
* **`NodedSurface.eq_const_of_hol`**: a `J̃`-holomorphic map `(a, u)` of a closed connected surface to `ℝ × Q` with `∫ u*ω = 0` is constant. First `u*ω = 0`, so `du` has values in the lines of the Reeb field and `u*dλ = 0`; then
  `0 = ∫ d(a u*λ) = ∫ da ∧ u*λ` by Stokes' theorem, and `(da ∧ u*λ)(v, jv) = da(v)² + λ(du v)²`.
* **`Building.IsHolomorphic.eq_const`**: the same for the buildings without punctures and nodes whose domain is connected and whose area is `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-! ## 1. Integral zero -/

/-- **A continuous field of alternating forms which is not negative on complex lines and has the integral `0`** vanishes on complex lines. -/
theorem eq_zero_of_surfaceIntegral_eq_zero {m : ℕ} {X : NodalSurface m} {σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} (halt : ∀ x a, σ x a a = 0) (hint : SurfIntegrable X σ)
    (hc : ∀ i, ∀ y ∈ (extChartAt 𝓘(ℝ, E2) i).target, ContinuousAt (X.areaDens i σ) y) (h : ∀ z v, 0 ≤ σ z v (X.j.J z v)) (h0 : X.surfaceIntegral σ = 0) (z : X.S) (v : E2) : σ z v (X.j.J z v) = 0 := by
  classical
  by_contra hne
  refine h0.not_gt ?_
  obtain ⟨ρ, s, hsupp, h1, hsum⟩ := p1na_surfaceIntegral_eq_sum X
  have hd : ∀ i y, X.areaDens i (fun z => ρ i z • σ z) y = ρ i (X.areaPt i y) * X.areaDens i σ y := fun i y => by
    simp only [NodalSurface.areaDens, _root_.smul_apply, smul_eq_mul]; ring
  have hnn : ∀ i, 0 ≤ᵐ[volume.restrict (extChartAt 𝓘(ℝ, E2) i).target] X.areaDens i fun z => ρ i z • σ z := fun i => by
    filter_upwards [ae_restrict_mem (isOpen_extChartAt_target i).measurableSet] with y hyt
    rw [hd]
    exact mul_nonneg (ρ.nonneg i _) (areaDens_nonneg halt hyt (h _))
  have h0' : ∀ i ∈ s, 0 ≤ X.chartIntegral i fun z => ρ i z • σ z := fun i _ => by
    rw [NodalSurface.chartIntegral_eq_areaDens]; exact integral_nonneg_of_ae (hnn i)
  obtain ⟨i, hi, hiz⟩ : ∃ i ∈ s, 0 < ρ i z := by
    by_contra hcon
    push Not at hcon
    have := h1 z ▸ Finset.sum_nonpos hcon
    linarith
  rw [hsum]
  refine Finset.sum_pos' h0' ⟨i, hi, ?_⟩
  rw [NodalSurface.chartIntegral_eq_areaDens, setIntegral_pos_iff_support_of_nonneg_ae (hnn i) (hint i _ (ρ i).contMDiff (hsupp i))]
  set κ := extChartAt 𝓘(ℝ, E2) i with hκ
  have hzs : z ∈ κ.source := hsupp i (subset_tsupport _ hiz.ne')
  have hyt : κ z ∈ κ.target := κ.map_source hzs
  have hpt : X.areaPt i (κ z) = z := κ.left_inv hzs
  have hpos : 0 < X.areaDens i σ (κ z) := by
    refine (areaDens_nonneg halt hyt (h _)).lt_of_ne' fun h2 => hne ?_
    have h3 : σ z (X.areaT i (κ z) (areaE 0)) (X.areaT i (κ z) (areaE 1)) = 0 := by
      have h4 : X.areaSgn i (κ z) * σ (X.areaPt i (κ z)) (X.areaT i (κ z) (areaE 0)) (X.areaT i (κ z) (areaE 1)) = 0 := h2
      rw [hpt] at h4
      refine (mul_eq_zero.1 h4).resolve_left fun h5 => ?_
      have h6 : (SignType.sign (X.areaJ i (κ z) (areaE 0) 1) : ℝ) = 0 := h5
      rcases lt_or_gt_of_ne (areaJ_one_ne_zero (X := X) hyt) with h7 | h7
      · rw [sign_neg h7] at h6; norm_num at h6
      · rw [sign_pos h7] at h6; norm_num at h6
    obtain ⟨v', hv'⟩ := p1hc_areaT_surj hyt v
    obtain ⟨w', hw'⟩ := p1hc_areaT_surj hyt (X.j.J z v)
    have h5 : σ z (X.areaT i (κ z) (areaE 1)) (X.areaT i (κ z) (areaE 0)) = 0 := by
      have h6 := halt z (X.areaT i (κ z) (areaE 0) + X.areaT i (κ z) (areaE 1))
      simp only [map_add, _root_.add_apply, halt, h3] at h6
      linarith
    rw [← hw', ← hv', area_decomp v', area_decomp w']
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, halt, h3, h5, smul_zero, add_zero]
  have hcont : ContinuousAt (X.areaDens i fun z => ρ i z • σ z) (κ z) := by
    have e1 : ContinuousAt (fun y => ρ i (X.areaPt i y)) (κ z) := ContinuousAt.comp (g := ρ i) (ρ i).contMDiff.continuous.continuousAt (NodalSurface.continuousAt_areaPt hyt)
    exact (e1.mul (hc i _ hyt)).congr (Eventually.of_forall fun y => (hd i y).symm)
  have hpos' : 0 < X.areaDens i (fun z => ρ i z • σ z) (κ z) := by rw [hd, hpt]; exact mul_pos hiz hpos
  obtain ⟨O, hO1, hO2, hO3⟩ := _root_.mem_nhds_iff.1 (hcont.eventually (lt_mem_nhds hpos'))
  refine ((hO2.inter (isOpen_extChartAt_target i)).measure_pos volume ⟨κ z, hO3, hyt⟩).trans_le (measure_mono ?_)
  rintro y ⟨hy, hy'⟩
  exact ⟨(hO1 hy).ne', hy'⟩

/-! ## 2. The derivative vanishes -/

/-- A function on a connected closed surface with the derivative `0` is constant. -/
theorem NodedSurface.eq_const_of_d_eq_zero (Y : NodedSurface) [ConnectedSpace Y.S] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : Y.S → V}
    (hf : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) f y) (h0 : ∀ y, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, V) f y = 0) (y y' : Y.S) : f y = f y' := by
  have key : ∀ l : V →L[ℝ] ℝ, l (f y) = l (f y') := fun l => by
    let L : V →L[ℝ] CxE 1 := (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℂ))).comp l
    have h1 : ∀ y, HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, CxE 1) (fun y => L (f y)) y (0 : E2 →L[ℝ] CxE 1) := fun y => by
      have h2 := L.hasMFDerivAt.comp y (hf y).hasMFDerivAt
      rw [h0 y] at h2
      exact h2.congr_mfderiv (ContinuousLinearMap.comp_zero L)
    have h3 := Y.eq_const_of_holo (f := fun y => L (f y)) (fun y => (h1 y).mdifferentiableAt) (fun y v => by
      have h4 : Y.d (fun y => L (f y)) y = 0 := (h1 y).mfderiv
      rw [h4]; simp) y y'
    have h5 := congrArg (fun w : CxE 1 => (w 0).re) h3
    simpa [L] using h5
  by_contra hne
  obtain ⟨l, hl⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hne
  exact hl (key l)

/-! ## 3. Holomorphic maps with area zero -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q]

/-- **A `J̃`-holomorphic map `(a, u)` of a closed connected surface with `∫ u*ω = 0` is constant.** -/
theorem NodedSurface.eq_const_of_hol [CompactSpace Q] (Y : NodedSurface) [ConnectedSpace Y.S] {a : Y.S → ℝ} {u : Y.S → Q} (ha : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) 1 a) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u)
    (hol : ∀ y v, Y.tmap a u y (Y.j.J y v) = J.Jtilde (u y) (Y.tmap a u y v)) (h0 : Y.surfaceIntegral (pullOm H.om u) = 0) (y y' : Y.S) : a y = a y' ∧ u y = u y' := by
  have hne : Nonempty Y.S := ⟨y⟩
  have hneQ : Nonempty Q := ⟨u y⟩
  obtain ⟨m, e, he, he', he''⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := Q)
  have hE : IsProperEmbedding E e := IsProperEmbedding.of_compactSpace he he'.injective he''
  obtain ⟨A, hA1, hA2⟩ := exists_global_prim H.smooth_lam hE
  have hud : ∀ z, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u z := fun z => (hu z).mdifferentiableAt one_ne_zero
  have had : ∀ z, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a z := fun z => (ha z).mdifferentiableAt one_ne_zero
  have hed : ∀ q, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) e q := fun q => (he q).mdifferentiableAt (by simp)
  set Du : ∀ z : Y.S, E2 →L[ℝ] E := fun z => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u z with hDu
  set Da : ∀ z : Y.S, E2 →L[ℝ] ℝ := fun z => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a z with hDa
  set De : ∀ q : Q, E →L[ℝ] EuclideanSpace ℝ (Fin m) := fun q => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) e q with hDe
  -- the two components of the equation
  have hol1 : ∀ z v, Da z (Y.j.J z v) = -H.lam (u z) ![Du z v] := fun z v => by
    have h1 := hol z v; rw [J.Jtilde_apply] at h1; exact congrArg Prod.fst h1
  have hol2 : ∀ z v, Du z (Y.j.J z v) = Da z v • H.reeb (u z) + J.J (u z) (Du z v) := fun z v => by
    have h1 := hol z v; rw [J.Jtilde_apply] at h1; exact congrArg Prod.snd h1
  -- `u*ω = 0`
  have hom : ∀ z v, pullOm H.om u z v (Y.j.J z v) = 0 := fun z v =>
    om_eq_zero_of_integral (X := Y.conn) (om := H.om) H.smooth_om (N := ∅) (V := univ) finite_empty isClopen_univ ((integrable_of_densBd fun x => NodedSurface.densBd_smooth H.smooth_om (hu x)) hne)
      (fun w _ _ => hu w) (fun w _ _ v => om_nonneg_of_hol (hol w v)) (by rw [indicator_univ]; exact h0) z (mem_univ _) (notMem_empty _) v
  have hxi : ∀ z v, Du z v = H.lam (u z) ![Du z v] • H.reeb (u z) := fun z v => by
    have h1 := hom z v
    replace h1 : H.om (u z) ![Du z v, Du z (Y.j.J z v)] = 0 := (twoL_apply _ _ _).symm.trans h1
    rw [hol2, J.two_apply_xi (H.om_reeb (u z))] at h1
    by_contra h2
    exact (J.pos (u z) _ (H.sub_mem_xi (u z) (Du z v)) (sub_ne_zero.2 h2)).ne' h1
  have hdlam : ∀ z v, pullOm (dForm H.lam) u z v (Y.j.J z v) = 0 := fun z v => by
    refine (twoL_apply (dForm H.lam (u z)) (Du z v) (Du z (Y.j.J z v))).trans ?_
    rw [hol2, J.two_apply_xi (H.dlam_reeb (u z)), sub_eq_zero.2 (hxi z v), ← twoL_apply, map_zero]; rfl
  -- Stokes' theorem for `a u*λ`
  let g : Y.S → ℝ × EuclideanSpace ℝ (Fin m) := fun z => (a z, e (u z))
  have heu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 1 fun z => e (u z) := (he.of_le (by simp)).comp hu
  have hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) 1 g := ha.prodMk_space heu
  have hs := NodalSurface.areaPConcl_of_C1 (X := Y.conn) (scaledPrim A) hg
  have hdg' : ∀ z : Y.S, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (fun z : Y.S => e (u z)) z : E2 →L[ℝ] _) = (De (u z)).comp (Du z) := fun z =>
    ((hed (u z)).hasMFDerivAt.comp z (hud z).hasMFDerivAt).mfderiv
  have hdg : ∀ (z : Y.S) (v : E2), Y.conn.areaMD (fun z => e (u z)) z v = De (u z) (Du z v) := fun z v =>
    congrArg (fun L : E2 →L[ℝ] EuclideanSpace ℝ (Fin m) => L v) (hdg' z)
  have hA1' : ∀ q v, A.lam (e q) (De q v) = H.lam q ![v] := hA1
  have hσ : ∀ (z : Y.S) (v : E2), Y.conn.areaHPull (scaledPrim A) g z v (Y.j.J z v) = Da z v ^ 2 + H.lam (u z) ![Du z v] ^ 2 := fun z v => by
    have h1 : ∀ w, Y.conn.areaMD g z w = (Da z w, Y.conn.areaMD (fun z => e (u z)) z w) := fun w => areaMD_prodMk (X := Y.conn) (had z) ((heu z).mdifferentiableAt one_ne_zero) w
    have h2 : A.om (e (u z)) (Y.conn.areaMD (fun z => e (u z)) z v) (Y.conn.areaMD (fun z => e (u z)) z (Y.j.J z v)) = 0 := by
      have h3 := hA2 (X := Y.conn) (hud z)
      exact (congrArg (fun B : E2 →L[ℝ] E2 →L[ℝ] ℝ => B v (Y.j.J z v)) h3).symm.trans (hdlam z v)
    change (scaledPrim A).om (g z) (Y.conn.areaMD g z v) (Y.conn.areaMD g z (Y.j.J z v)) = _
    rw [h1, h1, scaledPrim_om, h2, hdg, hdg, hA1', hA1', hol1, hol2]
    have h4 : H.lam (u z) ![Da z v • H.reeb (u z) + J.J (u z) (Du z v)] = Da z v := by
      rw [← oneL_apply, map_add, map_smul, oneL_apply, oneL_apply, H.lam_reeb, (H.mem_xi.1 (J.mem_xi (u z) (Du z v)) : H.lam (u z) ![J.J (u z) (Du z v)] = 0)]; simp
    rw [h4]; ring
  have hzero := eq_zero_of_surfaceIntegral_eq_zero (X := Y.conn) (σ := Y.conn.areaHPull (scaledPrim A) g) (NodalSurface.areaHPull_self _ _) hs.1
    (fun i y hy => continuousAt_areaDens_hpull hy (hg _)) (fun z v => (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans_eq (hσ z v).symm) hs.2
  have hz : ∀ z v, Da z v = 0 ∧ Du z v = 0 := fun z v => by
    have h1 : Da z v ^ 2 + H.lam (u z) ![Du z v] ^ 2 = 0 := (hσ z v).symm.trans (hzero z v)
    have h2 : Da z v = 0 := by nlinarith [sq_nonneg (Da z v), sq_nonneg (H.lam (u z) ![Du z v])]
    have h3 : H.lam (u z) ![Du z v] = 0 := by nlinarith [sq_nonneg (Da z v), sq_nonneg (H.lam (u z) ![Du z v])]
    exact ⟨h2, by rw [hxi z v, h3, zero_smul]⟩
  refine ⟨Y.eq_const_of_d_eq_zero had (fun z => ContinuousLinearMap.ext fun v => (hz z v).1) y y', he'.injective ?_⟩
  refine Y.eq_const_of_d_eq_zero (fun z => (heu z).mdifferentiableAt one_ne_zero) (fun z => (hdg' z).trans (ContinuousLinearMap.ext fun v => ?_)) y y'
  change De (u z) (Du z v) = 0
  rw [(hz z v).2, map_zero]

/-- **A holomorphic building without punctures and nodes, with a connected domain and area `0`, is constant.** -/
theorem Building.IsHolomorphic.eq_const [CompactSpace Q] {δ : WeightSequence J} {α : Building H 3 (δ.δ 0).δ} (h : α.IsHolomorphic) [ConnectedSpace α.dom.S] (hP : α.data.punct = ∅) (hN : α.dom.nodalPts = ∅) (h0 : α.inv.1.1 = 0)
    (y y' : α.dom.S) : α.data.a y = α.data.a y' ∧ α.data.u y = α.data.u y' := by
  have e1 : ∀ x, x ∉ α.data.punct := fun x => by rw [hP]; exact notMem_empty x
  have e2 : ∀ x, x ∉ α.dom.nodalPts := fun x => by rw [hN]; exact notMem_empty x
  refine α.dom.eq_const_of_hol (J := J) (fun x => α.isBuilding.contMDiffAt_a le_rfl (e1 x) (e2 x)) (fun x => α.isBuilding.contMDiffAt_u le_rfl (e1 x) (e2 x)) (fun x v => h x (e1 x) (e2 x) v) ?_ y y'
  have h1 : α.dom.surfaceIntegral (univ.indicator (pullOm H.om α.data.u)) = 0 := h0
  rwa [indicator_univ] at h1

end SFT
