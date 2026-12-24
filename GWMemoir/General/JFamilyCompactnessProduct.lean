import GWMemoir.General.ProductTarget
import GWMemoir.General.CompactnessRefinement
import GWMemoir.General.GhostType
import GWMemoir.NodeQSphere

/-!
# Holomorphic maps into a product with a constant second component

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (the independence of the almost complex
structure `J`), Theorem 2.2 and Proposition 4.9.

Let `J_s`, `s ∈ Q'`, be compatible almost complex structures on `(Q, ω)` which depend smoothly on `s`.  A `J_s`-holomorphic map
`u : S → Q` is the first component of the map `(u, s) : S → Q × Q'`, which is holomorphic for the one structure
`J_s ⊕ J'` on the product.  Therefore the compactness results for one structure apply to maps which are holomorphic for
varying `J_s`.  Here the properties of the maps `(u, s)` are compared with those of `u`.

## Main results

* `IsJHolMap.prodMk`, `IsJHolMap.of_prod`: holomorphic maps on surfaces with constant second component;
  `area_prodMk`: the areas of `u` and of `(u, s)` are equal;
* **`exists_sqNorm_le`**: the norms of two tame structures are uniformly equivalent on a closed manifold;
* `exists_type_bound_family`: the type of the domains is bounded, uniformly in `s`;
* `isHolSeq_prodMk`: the maps `(u_n, s_n)` form a holomorphic sequence;
* **`GluedPresentation.ConvTo.fst`**: convergence of `U_n` to `(v, s)` without loss of energy implies that of the first
  components;
* **`NeckEstimates.fst`**: the estimates on the necks pass to the first components.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter Metric MeasureTheory

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. Two tame structures -/

section Norms

variable {om : SymplecticForm E Q} {J₁ J₂ : AlmostComplexStructure E Q}

/-- **The norms given by two tame structures on a closed manifold are equivalent.** -/
theorem exists_sqNorm_le [CompactSpace Q] (h₁ : IsTame om J₁) (h₂ : IsTame om J₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ q v, sqNorm om J₁ q v ≤ C * sqNorm om J₂ q v := by
  have key : ∀ q₀ : Q, ∃ C : ℝ, ∀ᶠ q in 𝓝 q₀, ∀ v, sqNorm om J₁ q v ≤ C * sqNorm om J₂ q v := fun q₀ => by
    set e := chartAt E q₀
    have he : e.target ∈ 𝓝 (e q₀) := e.open_target.mem_nhds (e.map_source (mem_chart_source E q₀))
    obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 he
    have hK : IsCompact (closedBall (e q₀) r ×ˢ sphere (0 : E) 1) := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
    have hsub : closedBall (e q₀) r ×ˢ sphere (0 : E) 1 ⊆ e.target ×ˢ univ := fun p hp => ⟨hrs hp.1, trivial⟩
    have hpos : ∀ p ∈ closedBall (e q₀) r ×ˢ sphere (0 : E) 1, 0 < chartSq om J₂ q₀ p.1 p.2 := fun p hp =>
      h₂.chartSq_pos q₀ (hrs hp.1) (fun h => by have := mem_sphere_zero_iff_norm.1 hp.2; rw [h, norm_zero] at this; norm_num at this)
    have hc : ContinuousOn (fun p : E × E => chartSq om J₁ q₀ p.1 p.2 / chartSq om J₂ q₀ p.1 p.2)
        (closedBall (e q₀) r ×ˢ sphere (0 : E) 1) :=
      ((contDiffOn_chartSq om J₁ q₀).continuousOn.mono hsub).div ((contDiffOn_chartSq om J₂ q₀).continuousOn.mono hsub)
        fun p hp => (hpos p hp).ne'
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
    refine ⟨C, ?_⟩
    have h1 : ∀ᶠ q in 𝓝 q₀, e q ∈ closedBall (e q₀) r :=
      (e.continuousAt (mem_chart_source E q₀)).eventually (closedBall_mem_nhds _ hr)
    filter_upwards [h1, chart_source_mem_nhds E q₀] with q hq hqs v
    rw [sqNorm_eq_chartSq om J₁ q₀ hqs, sqNorm_eq_chartSq om J₂ q₀ hqs]
    set w := dchart e q v
    by_cases hw : w = 0
    · have h0 : ∀ J : AlmostComplexStructure E Q, chartSq om J q₀ (chartAt E q₀ q) w = 0 := fun J => by
        have := chartSq_smul (om := om) (J := J) q₀ (chartAt E q₀ q) w 0
        rwa [hw, smul_zero, zero_pow two_ne_zero, zero_mul, ← hw] at this
      rw [h0, h0, mul_zero]
    · have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
      set w₁ := ‖w‖⁻¹ • w
      have e1 : w = ‖w‖ • w₁ := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      have hm : (e q, w₁) ∈ closedBall (e q₀) r ×ˢ sphere (0 : E) 1 :=
        ⟨hq, mem_sphere_zero_iff_norm.2 (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])⟩
      have h2 := (le_abs_self _).trans (hC _ hm)
      rw [div_le_iff₀ (hpos _ hm)] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖w‖)
      have e2 : ∀ J : AlmostComplexStructure E Q, chartSq om J q₀ (e q) w = ‖w‖ ^ 2 * chartSq om J q₀ (e q) w₁ := fun J =>
        (congrArg (chartSq om J q₀ (e q)) e1).trans (chartSq_smul q₀ (e q) w₁ ‖w‖)
      refine (e2 J₁).le.trans (h3.trans_eq ?_)
      change _ = C * chartSq om J₂ q₀ (e q) w
      rw [e2 J₂]; ring
  choose C hC using key
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover _ hC
  refine ⟨1 + ∑ q ∈ t, |C q|, by positivity, fun q v => ?_⟩
  have hq : q ∈ ⋃ x ∈ t, {q | ∀ v, sqNorm om J₁ q v ≤ C x * sqNorm om J₂ q v} := by rw [ht]; trivial
  obtain ⟨q₀, hq₀, h⟩ := mem_iUnion₂.1 hq
  refine (h v).trans (mul_le_mul_of_nonneg_right ?_ (h₂.sqNorm_nonneg q v))
  have := Finset.single_le_sum (f := fun q => |C q|) (fun _ _ => abs_nonneg _) hq₀
  have h3 := le_abs_self (C q₀)
  linarith

end Norms

/-! ## 2. The neck charts of a presentation -/

section Necks

variable {m : ℕ} {X : NodalSurface m} {Y : ℕ → NodalSurface m} {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}

/-- The maps are holomorphic on the necks. -/
theorem GluedPresentation.isJHol_neck (P : GluedPresentation X Y) {U : ∀ n, (Y n).S → Q} {K : ℝ≥0∞} (hU : IsHolSeq om J U K)
    (x : nodalPts X) (n : ℕ) :
    IsJHol J (fun z => U n (P.toY n ((P.𝒟.chart x).symm z))) (annulus ‖(P.c n).at' x‖ 1) :=
  (AttachDisk.hol_pull (D := P.toGluedSeq) hU (attachDisk_nodal x) (n := n) (fun q hq =>
    P.agrees n x q (by rw [SmallDiskStructure.cdisk_eq_image le_rfl]; exact hq))
    (O := annulus ‖(P.c n).at' x‖ 1) (isOpen_annulus _ _) (fun z hz => mem_ball_zero_iff.2 hz.2)
    (fun z hz => Or.inl (by
      change ‖parAt x.1 (P.c n)‖ < _
      rw [parAt_of_eq x.1 (P.c n) (y := x) rfl]; exact hz.1))).1

/-- **The maps on the necks of a presentation.** -/
theorem GluedPresentation.ConvTo.neckMaps {P : GluedPresentation X Y} {U : ∀ n, (Y n).S → Q} {V : X.S → Q} {K : ℝ≥0∞}
    (h : P.ConvTo om J U V) (hU : IsHolSeq om J U K) (hV : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ V) (x : nodalPts X) :
    NeckMaps om J (fun n => (P.c n).at' x) (fun n z => U n (P.toY n ((P.𝒟.chart x).symm z)))
      (fun z => V ((P.𝒟.chart x).symm z)) where
  lim := P.c_lim x
  hol := .of_forall fun n => P.isJHol_neck hU x n
  mass := h.neck x
  conv z hz h0 := by
    have hz1 := mem_closedBall_zero_iff.1 hz
    have hA : AttachDisk P.𝒟 x.1 (P.𝒟.chart x) := attachDisk_nodal x
    exact smoothConvAt_symm_chart (P.𝒟.hol x) (hA.target hz)
      (h.conv _ (hA.notMem_nodalPts (mem_unit_disc _ hz1) (hA.symm_ne hz1 h0)))
  smooth z hz := hV.contMDiffAt.comp z ((P.𝒟.hol x).smooth_symm z (P.𝒟.target x hz))

end Necks

/-! ## 3. Maps on surfaces -/

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E' Q'] [IsManifold 𝓘(ℝ, E') ∞ Q']
  {J : Q' → AlmostComplexStructure E Q} {om : SymplecticForm E Q} {om' : SymplecticForm E' Q'} {m : ℕ}

section Surfaces

variable (hJ : SmoothStructures E' J) (J' : AlmostComplexStructure E' Q') {X : NodalSurface m} {u : X.S → Q} {s : Q'}

theorem IsJHolMap.prodMk (h : IsJHolMap (J s) X u) : IsJHolMap (productJ hJ J') X fun y => ProductTarget.mk (u y) s :=
  fun φ hφ => (h φ hφ).prodMk hJ J' φ.open_target

variable {J'} in
theorem IsJHolMap.of_prod {U : X.S → ProductTarget Q Q'} (h : IsJHolMap (productJ hJ J') X U)
    (hs : ∀ y, ProductTarget.snd (U y) = s) : IsJHolMap (J s) X fun y => ProductTarget.fst (U y) :=
  fun φ hφ => (h φ hφ).of_prod hJ J' φ.open_target fun _ _ => hs _

lemma p1naPull_prodMk (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (s : Q') :
    p1naPull X (om.prod om') (fun y => ProductTarget.mk (u y) s) = p1naPull X om u := by
  funext y
  ext v w
  change (om.prod om').form _ ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, WithLp 2 (E × E')) (fun y => ProductTarget.mk (u y) s) y :
    E2 →L[ℝ] WithLp 2 (E × E')) v) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, WithLp 2 (E × E')) (fun y => ProductTarget.mk (u y) s) y :
    E2 →L[ℝ] WithLp 2 (E × E')) w) = om.form (u y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) v)
      ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) w)
  rw [ProductTarget.mfderiv_mk_const (hu y), ProductTarget.mfderiv_mk_const (hu y), prod_form_apply]
  simp only [ProductTarget.fstL_pairL, ProductTarget.sndL_pairL, map_zero, add_zero, ProductTarget.fst_mk]

lemma area_prodMk (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (s : Q') (x : X.S) :
    X.area (om.prod om') (fun y => ProductTarget.mk (u y) s) x = X.area om u x := by
  rw [p1na_area_eq, p1na_area_eq, p1naPull_prodMk hu]

lemma areaOn_prodMk (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (s : Q') (W : Set X.S) :
    areaOn X (om.prod om') (fun y => ProductTarget.mk (u y) s) W = areaOn X om u W := by
  rw [areaOn, areaOn, p1naPull_prodMk hu]

end Surfaces

/-! ## 4. The bounds for stable maps of a fixed class -/

section Bounds

variable {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 2 * Real.pi) (g : ℤ) (A : Module.Dual ℝ (DeRhamH2 E Q))

/-- The area of a stable map of class `A`. -/
lemma areaOn_univ_of_hasInvariants {h0 : 0 < δ} {h1 : δ < 2 * Real.pi} {g : ℤ} {A : Module.Dual ℝ (DeRhamH2 E Q)}
    {α : StableMap om m 3 δ} (h : HasInvariants h0 h1 g A α) : areaOn α.dom om α.u univ = A (deRhamClass om.toClosed) := by
  rw [areaOn_univ_eq (StableMap.punctAdm le_rfl h0 h1.le α), ← h.2]; rfl

/-- **The maps `(u_n, s_n)`** of `J_{s_n}`-holomorphic stable maps of class `A` form a holomorphic sequence. -/
theorem isHolSeq_prodMk (hJ : SmoothStructures E' J) {J' : AlmostComplexStructure E' Q'} (hc : ∀ s, IsTame om (J s)) (hc' : IsTame om' J') {h0 : 0 < δ}
    {h1 : δ < 2 * Real.pi} {g : ℤ} {A : Module.Dual ℝ (DeRhamH2 E Q)} {s : ℕ → Q'} {αs : ℕ → StableMap om m 3 δ}
    (hα : ∀ n, IsJHolMap (J (s n)) (αs n).dom (αs n).u) (hA : ∀ n, HasInvariants h0 h1 g A (αs n)) :
    IsHolSeq (om.prod om') (productJ hJ J') (fun n y => ProductTarget.mk ((αs n).u y) (s n))
      (ENNReal.ofReal (A (deRhamClass om.toClosed))) where
  ne_top := ENNReal.ofReal_ne_top
  hol n φ hφ := (hα n).prodMk hJ J' φ hφ
  energy_le n φ hφ := by
    refine (((hα n).prodMk hJ J').energy_chart_le (isTame_productJ hJ hc hc') hφ).trans_eq ?_
    rw [areaOn_prodMk (hα n).contMDiff, areaOn_univ_of_hasInvariants (hA n)]
  matching n y := congrArg (fun q => ProductTarget.mk q (s n)) ((αs n).matching _ _ (pair_mem y))

/-- **The type of the domains is bounded, uniformly in `s`**, for `J_s`-holomorphic stable maps of given arithmetic genus,
number of marked points and class. -/
theorem exists_type_bound_family (hJ : SmoothStructures E' J) [CompactSpace Q] [T2Space Q] [CompactSpace Q'] [T2Space Q']
    {J' : AlmostComplexStructure E' Q'} (hc : ∀ s, IsTame om (J s)) (hc' : IsTame om' J') :
    ∃ N : ℕ, ∀ (s : Q') (α : StableMap om m 3 δ), IsJHolMap (J s) α.dom α.u → HasInvariants h0 h1 g A α →
      Nat.card (ConnectedComponents α.dom.S) ≤ N ∧ α.dom.nodes.ncard ≤ N ∧ α.dom.arithGenus ≤ N := by
  classical
  obtain ⟨ħ, hħ, hq⟩ := exists_area_quantum (m := m) (isTame_productJ hJ hc hc')
  set a : ℝ := A (deRhamClass om.toClosed) with ha
  set K : ℕ := ⌈a / ħ⌉₊ with hK
  refine ⟨(|2 * g - 2 + m| + 3 * K + 1 + |g|).toNat, fun s α hα hI => ?_⟩
  have : Fintype (ConnectedComponents α.dom.S) := Fintype.ofFinite _
  have k1 : (smallSpheres α.dom).card ≤ K := by
    have e1 := areaOn_univ_eq_sum (om := om) (StableMap.punctAdm le_rfl h0 h1.le α)
    have e2 : areaOn α.dom om α.u univ = a := areaOn_univ_of_hasInvariants hI
    have e3 : ∑ C ∈ smallSpheres α.dom, ħ ≤ ∑ C : ConnectedComponents α.dom.S, α.dom.area om α.u C.out := by
      refine (Finset.sum_le_sum fun C hC => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ (smallSpheres α.dom)) fun C _ _ => α.area_nonneg C.out)
      obtain ⟨c1, c2⟩ := mem_smallSpheres.1 hC
      have c3 := simplyConnected_of_genusOf_eq_zero (X := α.dom) c1
      have c4 := hq _ _ (hα.prodMk hJ J') C.out c3
      rw [area_prodMk hα.contMDiff] at c4
      exact c4 (α.stable _ (Or.inl ⟨c3, c2⟩))
    rw [← e1, e2, Finset.sum_const, nsmul_eq_mul] at e3
    have e4 : ((smallSpheres α.dom).card : ℝ) ≤ a / ħ := (le_div_iff₀ hħ).2 e3
    exact_mod_cast e4.trans (Nat.le_ceil _)
  have k2 := card_components_le (X := α.dom)
  have k3 := ncard_nodes_le (X := α.dom)
  rw [hI.1] at k2 k3 ⊢
  have k4 : ((smallSpheres α.dom).card : ℤ) ≤ K := by exact_mod_cast k1
  have k5 := le_abs_self g
  have k6 := abs_nonneg g
  have k7 := abs_nonneg (2 * g - 2 + m)
  rw [Nat.card_eq_fintype_card]
  refine ⟨?_, ?_, ?_⟩ <;> omega

end Bounds

/-! ## 5. The convergence of the first components -/

section Convergence

lemma smoothConvAt_fst {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
    {f : ℕ → M → ProductTarget Q Q'} {F : M → ProductTarget Q Q'} {x : M}
    (h : SmoothConvAt E2 (WithLp 2 (E × E')) atTop f F x) :
    SmoothConvAt E2 E atTop (fun n y => ProductTarget.fst (f n y)) (fun y => ProductTarget.fst (F y)) x :=
  (smoothConvAt_const (.of_forall fun y => ProductTarget.contMDiff_fst y)).comp h

variable {hJ : SmoothStructures E' J} {J' : AlmostComplexStructure E' Q'}

/-- The energy of the first component, for the structure `J_{s₀}`, is bounded by the energy of a holomorphic map. -/
theorem exists_energy_fst_le [CompactSpace Q] [CompactSpace Q'] (hJ : SmoothStructures E' J) (hc : ∀ s, IsTame om (J s))
    (hc' : IsTame om' J') (s₀ : Q') : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (U : ℂ → ProductTarget Q Q') (O : Set ℂ), IsOpen O →
      IsJHol (productJ hJ J') U O → energy om (J s₀) (fun z => ProductTarget.fst (U z)) O ≤
        C * energy (om.prod om') (productJ hJ J') U O := by
  have hs : SmoothStructures E' (fun _ : Q' => J s₀) := fun p₀ =>
    ContMDiffAt.comp (I' := 𝓘(ℝ, E)) p₀ (f := Prod.snd) ((J s₀).smooth p₀.2) contMDiffAt_snd
  obtain ⟨C, hC, h1⟩ := exists_sqNorm_le (isTame_productJ (om := om) hs (fun _ => hc s₀) hc') (isTame_productJ hJ hc hc')
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun U O hO hU => ?_⟩
  have h2 : ∀ q (v : WithLp 2 (E × E')), sqNorm om (J s₀) (ProductTarget.fst q) (ProductTarget.fstL E E' v) ≤
      C * sqNorm (om.prod om') (productJ hJ J') q v := fun q v => by
    refine le_trans ?_ (h1 q v)
    rw [sqNorm_prod]
    exact le_add_of_nonneg_right (hc'.sqNorm_nonneg _ _)
  rw [energy, energy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hO.measurableSet fun z hz => ?_
  rw [← ENNReal.ofReal_mul hC.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ∀ w, du E (fun z => ProductTarget.fst (U z)) z w =
      ProductTarget.fstL E E' (du (WithLp 2 (E × E')) U z w) := ProductTarget.mfderiv_fst_comp (hU.mdiff hO hz)
  rw [energyDensity, energyDensity, e, e]
  have a1 := h2 (U z) (du (WithLp 2 (E × E')) U z 1)
  have a2 := h2 (U z) (du (WithLp 2 (E × E')) U z Complex.I)
  nlinarith

/-- **Convergence without loss of energy passes to the first components.** -/
theorem GluedPresentation.ConvTo.fst [CompactSpace Q] [CompactSpace Q'] (hc : ∀ s, IsTame om (J s)) (hc' : IsTame om' J')
    (s₀ : Q') {X : NodalSurface m} {Y : ℕ → NodalSurface m} {P : GluedPresentation X Y} {U : ∀ n, (Y n).S → ProductTarget Q Q'}
    {V : X.S → ProductTarget Q Q'} {K : ℝ≥0∞} (hU : IsHolSeq (om.prod om') (productJ hJ J') U K)
    (h : P.ConvTo (om.prod om') (productJ hJ J') U V) :
    P.ConvTo om (J s₀) (fun n y => ProductTarget.fst (U n y)) fun y => ProductTarget.fst (V y) := by
  refine ⟨fun p hp => smoothConvAt_fst (h.conv p hp), fun x => LimMass.zero_of fun c hc0 => ?_⟩
  obtain ⟨C, hC, h1⟩ := exists_energy_fst_le (om := om) (om' := om') hJ hc hc' s₀
  obtain ⟨c', hc1, hc2⟩ : ∃ c' > (0 : ℝ≥0∞), C * c' < c := by
    rcases eq_or_ne C 0 with rfl | hC0
    · exact ⟨1, one_pos, by rwa [zero_mul]⟩
    · obtain ⟨c'', h2, h3⟩ := exists_between hc0
      refine ⟨c'' / C, ENNReal.div_pos h2.ne' hC, ?_⟩
      rwa [ENNReal.mul_div_cancel hC0 hC]
  obtain ⟨ρ, hρ, h2⟩ := (h.neck x).upper c' hc1
  refine ⟨min ρ 1, lt_min hρ one_pos, h2.mono fun n hn => ?_⟩
  have hρ1 : 0 < min ρ 1 := lt_min hρ one_pos
  have hs : annulus (‖(P.c n).at' x‖ / min ρ 1) (min ρ 1) ⊆ annulus ‖(P.c n).at' x‖ 1 := fun z hz =>
    ⟨lt_of_le_of_lt (le_div_self (norm_nonneg _) hρ1 (min_le_right _ _)) hz.1, hz.2.trans_le (min_le_right _ _)⟩
  have hs' : annulus (‖(P.c n).at' x‖ / min ρ 1) (min ρ 1) ⊆ annulus (‖(P.c n).at' x‖ / ρ) ρ := fun z hz =>
    ⟨lt_of_le_of_lt (div_le_div_of_nonneg_left (norm_nonneg _) hρ1 (min_le_left _ _)) hz.1, hz.2.trans_le (min_le_left _ _)⟩
  refine ((h1 _ _ (isOpen_annulus _ _) ((P.isJHol_neck hU x n).mono hs)).trans ?_).trans_lt hc2
  exact mul_le_mul_right ((lintegral_mono_set hs').trans hn.le) _

/-- **The estimates on the necks pass to the first components**, if the second component of the limit is constant. -/
theorem NeckEstimates.fst {c : ℕ → ℂ} {f : ℕ → ℂ → ProductTarget Q Q'} {F : ℂ → ProductTarget Q Q'} {s : Q'}
    (h : NeckEstimates (WithLp 2 (E × E')) c f F) (hs : ∀ z ∈ closedBall (0 : ℂ) 1, ProductTarget.snd (F z) = s)
    (hF' : ∀ z ∈ closedBall (0 : ℂ) 1, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun z => ProductTarget.fst (F z)) z) :
    NeckEstimates E c (fun n z => ProductTarget.fst (f n z)) fun z => ProductTarget.fst (F z) := by
  have key : ∀ {ψ : OpenPartialHomeomorph Q E}, ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q →
      (∀ z ∈ closedBall (0 : ℂ) 1, ProductTarget.fst (F z) ∈ ψ.source) →
      ProductTarget.prodChart ψ (chartAt E' s) ∈ IsManifold.maximalAtlas 𝓘(ℝ, WithLp 2 (E × E')) ∞ (ProductTarget Q Q') ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, F z ∈ (ProductTarget.prodChart ψ (chartAt E' s)).source := fun hψ hF =>
    ⟨ProductTarget.prodChart_mem hψ (IsManifold.chart_mem_maximalAtlas s), fun z hz =>
      ProductTarget.mem_prodChart_source.2 ⟨hF z hz, by rw [hs z hz]; exact mem_chart_source E' s⟩⟩
  have hL : ∀ (ψ : OpenPartialHomeomorph Q E) (x : ProductTarget Q Q'), ψ (ProductTarget.fst x) =
      ProductTarget.fstL E E' (ProductTarget.prodChart ψ (chartAt E' s) x) := fun ψ x => rfl
  refine ⟨fun hO => ?_, fun {ψ} hψ hF => ?_, fun {ψ} hψ hF μ hμ => ?_, fun {ψ} hψ hF ν hν hν' k ε hε => ?_⟩
  · exact h.exists_values (ProductTarget.continuous_fst.continuousAt.preimage_mem_nhds hO)
  · obtain ⟨h1, h2⟩ := key hψ hF
    filter_upwards [h.eventually_source h1 h2] with n hn p hp
    refine ⟨(ProductTarget.mem_prodChart_source.1 (hn p hp).1).1, ?_⟩
    simp only [hL]
    exact (ProductTarget.fstL E E').contDiff.contDiffAt.comp p (hn p hp).2
  · have h1 := neckReading_of_smooth (G := fun z => ψ (ProductTarget.fst (F z))) (fun z hz =>
      ((contMDiffAt_of_mem_maximalAtlas hψ (hF z hz)).comp z (hF' z hz)).contDiffAt) hμ
    simpa only [← expPolar_eq_cylMap] using h1
  · obtain ⟨h1, h2⟩ := key hψ hF
    set L := ProductTarget.fstL E E'
    have hr := h.reading h1 h2 le_rfl
    filter_upwards [h.small h1 h2 hν hν' k (ε / (‖L‖ + 1)) (by positivity), h.eventually_source h1 h2] with n a1 a2 p hp
    simp only [hL, ← map_sub]
    have a3 : ContDiffAt ℝ ∞ (fun p => ProductTarget.prodChart ψ (chartAt E' s) (f n (expPolar p)) -
        ProductTarget.prodChart ψ (chartAt E' s) (F (expPolar p))) p := (a2 p hp).2.sub (hr.smooth p hp.1)
    have a4 := L.norm_iteratedFDeriv_comp_left (a3.of_le (leInfty (k + 1))) (n := k + 1) le_rfl
    refine a4.trans ?_
    refine (mul_le_mul_of_nonneg_left (a1 p hp) (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg L]

end Convergence

end GWMemoir.General
