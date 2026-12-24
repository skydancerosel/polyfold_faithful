import GWMemoir.General.BubbleTreeCompactness
import GWMemoir.General.GluedMapHomology

/-!
# The energy balance for bubble trees

Memoir Section 4.1, Proposition 4.9.  Let `S_{c_n} ≅ Y_n` with `c_n → 0` and structures `k_n → j`, and let
the maps `U_n : Y_n → Q` converge to `V : S → Q` locally uniformly off the nodal points, and uniformly on the
necks `|c_x| / ρ < |z| < ρ` for `n → ∞`, `ρ → 0`.  Then `U_n` and `V` represent the same class in
`H₂(Q; ℝ)` for large `n`.  In particular no energy is lost: `∫ U_n*ω = ∫ V*ω` for large `n`.

For the proof the map `U_n`, read on `S`, is replaced in the discs `|z_x| ≤ r` at the glued nodal points by the
interpolation, in a chart of `Q` at `V(x)`, between `U_n` for `|z_x| ≥ 3r / 4` and `V` for `|z_x| ≤ r / 2`.
The interpolated map has the class of `U_n`, since both ends of a neck lie in one ball of a chart of `Q`,
and it converges to `V` uniformly on `S`.

## Main results

* `eventually_preservesOrientation_of_tendsto`: structures `k_n → j` induce the orientation of `j` for large `n`.
* `BubbleNeckData.eventually_mem`: on a neck of mass `0` the maps are uniformly close to the value at the node.
* `discPatch`, `contMDiff_discPatch`, `homologyClass_discPatch`: the interpolated map and its class.
* **`GluedSeq.eventually_homologyClass_eq`**: `[U_n] = [V]` for large `n`, for `C¹` maps.
* **`BubbleState.eventually_homologyClass_eq`**, **`BubbleState.eventually_area_eq`**: the energy balance for a
  final state of a bubble tree.
* **`GeometricConvergence.eventually_homologyClass_eq`**, `GeometricConvergence.represents`: the class of a
  geometric limit of stable maps.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric Function

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q} {m : ℕ}

/-! ## 1. The orientation -/

lemma areaJ_eq_readE {X : NodalSurface m} (x₀ : X.S) {y : E2} (hy : y ∈ (chartAt E2 x₀).target) :
    X.areaJ x₀ y = readE (chartAt E2 x₀) X.j.J y := by
  rw [← readField_eq_readE _ _ hy]
  have hy' : y ∈ (extChartAt 𝓘(ℝ, E2) x₀).target := by rw [extChartAt_target]; exact ⟨hy, mem_range_self _⟩
  set p := (extChartAt 𝓘(ℝ, E2) x₀).symm y with hp
  have hps : p ∈ (extChartAt 𝓘(ℝ, E2) x₀).source := (extChartAt 𝓘(ℝ, E2) x₀).map_target hy'
  have hps' : p ∈ (chartAt E2 x₀).source := by rwa [extChartAt_source] at hps
  have hpp : p ∈ (extChartAt 𝓘(ℝ, E2) p).source := mem_extChartAt_source p
  let T : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) x₀) p
  let T' : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) x₀).symm y
  have h1 : T = tangentCoordChange 𝓘(ℝ, E2) p x₀ p := mfderiv_chartAt_eq_tangentCoordChange hps'
  have d1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) x₀) p :=
    (contMDiffAt_extChartAt' (n := ∞) hps').mdifferentiableAt (by simp)
  have d2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) x₀).symm y :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy')).mdifferentiableAt (by simp)
  have h2 : T.comp T' = ContinuousLinearMap.id ℝ E2 := by
    have h4 : (extChartAt 𝓘(ℝ, E2) x₀ ∘ (extChartAt 𝓘(ℝ, E2) x₀).symm) =ᶠ[𝓝 y] id := by
      filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) x₀).mem_nhds hy'] with w hw
      exact (extChartAt 𝓘(ℝ, E2) x₀).right_inv hw
    have h3 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) x₀ ∘ (extChartAt 𝓘(ℝ, E2) x₀).symm) y
        : E2 →L[ℝ] E2) = T.comp T' := mfderiv_comp y d1 d2
    rw [← h3, h4.mfderiv_eq]
    exact mfderiv_id
  have h5 : T' = tangentCoordChange 𝓘(ℝ, E2) x₀ p p := by
    ext1 w
    have h6 : T (T' w) = w := congrArg (fun L : E2 →L[ℝ] E2 => L w) h2
    have h7 := congrArg (tangentCoordChange 𝓘(ℝ, E2) x₀ p p) h6
    rw [h1, tangentCoordChange_comp ⟨⟨hpp, hps⟩, hpp⟩, tangentCoordChange_self hpp] at h7
    exact h7
  change (tangentCoordChange 𝓘(ℝ, E2) p x₀ p).comp ((X.j.J p).comp (tangentCoordChange 𝓘(ℝ, E2) x₀ p p)) =
    T.comp ((X.j.J p).comp T')
  rw [h1, h5]

/-- The readings of `k_n → k` converge, jointly in the point. -/
lemma tendsto_readE_chartAt {M : Type} [TopologicalSpace M] [ChartedSpace E2 M]
    [IsManifold 𝓘(ℝ, E2) ∞ M] {ι : Type*} {l : Filter ι} {kk : ι → AlmostComplexStructure E2 M}
    {k : AlmostComplexStructure E2 M} (h : Tendsto kk l (𝓝 k)) (x₀ : M) :
    Tendsto (fun z : ι × M => readE (chartAt E2 x₀) (kk z.1).J (chartAt E2 x₀ z.2)) (l ×ˢ 𝓝 x₀)
      (𝓝 (readE (chartAt E2 x₀) k.J (chartAt E2 x₀ x₀))) := by
  have h1 : Tendsto (fun p : ι × E2 => readE (chartAt E2 x₀) (kk p.1).J p.2)
      (l ×ˢ 𝓝 (chartAt E2 x₀ x₀)) (𝓝 (readE (chartAt E2 x₀) k.J (chartAt E2 x₀ x₀))) :=
    (smoothConv_readE_chartAt h x₀ (mem_chart_target E2 x₀)).tendsto
  have h3 : Tendsto (chartAt E2 x₀) (𝓝 x₀) (𝓝 (chartAt E2 x₀ x₀)) :=
    (chartAt E2 x₀).continuousAt (mem_chart_source E2 x₀)
  have h2 : Tendsto (fun z : ι × M => (z.1, chartAt E2 x₀ z.2)) (l ×ˢ 𝓝 x₀)
      (l ×ˢ 𝓝 (chartAt E2 x₀ x₀)) :=
    tendsto_fst.prodMk (h3.comp tendsto_snd)
  have h4 := Tendsto.comp h1 h2
  exact h4

/-- The value which gives the sign of a structure. -/
private def sgnVal (T : E2 →L[ℝ] E2) : ℝ := T (areaE 0) 1

private lemma continuous_sgnVal : Continuous sgnVal := by
  have h2 : Continuous fun T : E2 →L[ℝ] E2 => T (areaE 0) := by fun_prop
  exact ((EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).continuous.comp h2 :)

/-- **Structures `k_n → j` induce the orientation of `j` for large `n`.** -/
theorem eventually_preservesOrientation_of_tendsto {X : NodalSurface m} {ι : Type*} {l : Filter ι}
    {kk : ι → AlmostComplexStructure E2 X.S} (h : Tendsto kk l (𝓝 X.j)) :
    ∀ᶠ n in l, PreservesOrientation X (kk n) := by
  have key : ∀ x₀ : X.S, ∀ᶠ z : ι × X.S in l ×ˢ 𝓝 x₀, z.2 ∈ (chartAt E2 x₀).source ∧
      (withJ X (kk z.1)).areaSgn x₀ (extChartAt 𝓘(ℝ, E2) x₀ z.2) =
        X.areaSgn x₀ (extChartAt 𝓘(ℝ, E2) x₀ z.2) := by
    intro x₀
    have hx₀ := mem_chart_source E2 x₀
    have hs : ∀ᶠ p in 𝓝 x₀, p ∈ (chartAt E2 x₀).source := (chartAt E2 x₀).open_source.mem_nhds hx₀
    set g₀ := sgnVal (readE (chartAt E2 x₀) X.j.J (chartAt E2 x₀ x₀)) with hg₀
    have hF := (continuous_sgnVal.tendsto _).comp (tendsto_readE_chartAt h x₀)
    have hF₀ := (continuous_sgnVal.tendsto _).comp
      (tendsto_readE_chartAt (tendsto_const_nhds (x := X.j) (f := l)) x₀)
    have hne : g₀ ≠ 0 := by
      have h1 := NodalSurface.areaJ_ne (X := X) (x₀ := x₀) (mem_extChartAt_target x₀)
      rw [show extChartAt 𝓘(ℝ, E2) x₀ x₀ = chartAt E2 x₀ x₀ from rfl, areaJ_eq_readE x₀ (mem_chart_target E2 x₀)] at h1
      exact h1
    have e : ∀ (K : AlmostComplexStructure E2 X.S), ∀ p ∈ (chartAt E2 x₀).source,
        (withJ X K).areaSgn x₀ (extChartAt 𝓘(ℝ, E2) x₀ p) =
          SignType.sign (sgnVal (readE (chartAt E2 x₀) K.J (chartAt E2 x₀ p))) := fun K p hp => by
      rw [NodalSurface.areaSgn]
      have h1 : (withJ X K).areaJ x₀ (extChartAt 𝓘(ℝ, E2) x₀ p) = readE (chartAt E2 x₀) K.J (chartAt E2 x₀ p) :=
        areaJ_eq_readE (X := withJ X K) x₀ ((chartAt E2 x₀).map_source hp)
      rw [h1]; rfl
    have hsg : ∀ᶠ t in 𝓝 g₀, SignType.sign t = SignType.sign g₀ := by
      rcases lt_or_gt_of_ne hne with h1 | h1
      · filter_upwards [gt_mem_nhds h1] with z hz
        rw [sign_neg hz, sign_neg h1]
      · filter_upwards [lt_mem_nhds h1] with z hz
        rw [sign_pos hz, sign_pos h1]
    filter_upwards [hF.eventually hsg, hF₀.eventually hsg, tendsto_snd.eventually hs] with z h1 h2 h3
    have h4 : X.areaSgn x₀ (extChartAt 𝓘(ℝ, E2) x₀ z.2) = _ := e X.j z.2 h3
    exact ⟨h3, by rw [e _ _ h3, h4]; exact congrArg _ (h1.trans h2.symm)⟩
  have hall : ∀ᶠ n in l, ∀ p ∈ (univ : Set X.S), ∃ x₀, p ∈ (chartAt E2 x₀).source ∧
      (withJ X (kk n)).areaSgn x₀ (extChartAt 𝓘(ℝ, E2) x₀ p) =
        X.areaSgn x₀ (extChartAt 𝓘(ℝ, E2) x₀ p) := by
    refine eventually_forall_of_prod isCompact_univ fun p _ => ?_
    filter_upwards [key p] with z hz using ⟨p, hz⟩
  filter_upwards [hall] with v hv i y hy
  obtain ⟨x₀, h1, h2⟩ := hv (X.areaPt i y) (mem_univ _)
  have h1' : X.areaPt i y ∈ (extChartAt 𝓘(ℝ, E2) x₀).source := by rwa [extChartAt_source]
  rw [NodalSurface.areaSgn_change (X := X) hy h1',
    NodalSurface.areaSgn_change (X := withJ X (kk v)) hy h1']
  exact congrArg _ h2

/-! ## 2. The maps on the necks are close to a constant -/

/-- **`C⁰`-convergence on the necks.** -/
theorem BubbleNeckData.eventually_mem [CompactSpace Q] [T2Space Q] {ε : ℝ} (hε : IsSmallEnergy om J ε)
    {u : ℕ → ℂ → Q} {a : ℕ → ℝ} {b : ℝ} {v : ℂ → Q} (h : BubbleNeckData om J u a b v 0) {O : Set Q}
    (hO : O ∈ 𝓝 (v 0)) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop, ∀ z : ℂ, z ≠ 0 → a n < ρ * ‖z‖ → ‖z‖ < ρ → u n z ∈ O := by
  by_contra hcon
  push Not at hcon
  have h1 := fun j : ℕ => hcon (1 / ((j : ℝ) + 1)) (by positivity)
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_frequently h1
  choose z hz0 hz1 hz2 hz3 using h2
  have : FirstCountableTopology Q := ⟨fun q => by
    rw [(chartAt E q).nhds_eq_comap_inf_principal (mem_chart_source E q)]; infer_instance⟩
  obtain ⟨x', ψ, hψ, hx'⟩ := CompactSpace.tendsto_subseq fun j => u (φ j) (z j)
  have hO' : x' ∉ interior O := fun hx => by
    obtain ⟨j, hj⟩ := (hx'.eventually (isOpen_interior.mem_nhds hx)).exists
    exact hz3 _ (interior_subset hj)
  have hχ := hφ.comp hψ
  have hlim : Tendsto (fun j => 1 / ((ψ j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop
  have hd := h.comp hχ.tendsto_atTop
  have e1 : ∀ {t : ℝ}, 0 < t → ‖(t : ℂ)‖ = t := fun ht => by
    rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  have key : v 0 = x' := by
    refine neck_match hε h.hb hd.ha hd.hol hd.mass (z := fun t _ => (t : ℂ)) (z' := fun _ j => z (ψ j))
      (y := fun t => v t) (y' := fun _ => x') ?_ ?_ ?_ ?_ ?_ tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : 0 < t := ht
      filter_upwards [hd.ha0.eventually_lt_const (mul_pos ht ht)] with j hj
      rw [e1 ht]
      exact ⟨by exact_mod_cast ht.ne', hj.le, le_rfl⟩
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [hlim.eventually_lt_const ht] with j hj
      exact ⟨hz0 _, (hz1 _).le.trans (mul_le_mul_of_nonneg_right hj.le (norm_nonneg _)), ((hz2 _).trans hj).le⟩
    · filter_upwards [Ioo_mem_nhdsGT h.hb] with t ht
      exact hd.conv.tendsto (z := (t : ℂ)) ⟨by rw [mem_ball_zero_iff, e1 ht.1]; exact ht.2,
        fun h0 => ht.1.ne' (Complex.ofReal_eq_zero.1 h0)⟩
    · exact Eventually.of_forall fun t => hx'
    · have h3 : ContinuousAt v 0 :=
        (h.lim.smooth.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self h.hb))).continuousAt
      have h4 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      exact h3.tendsto.comp h4
  exact hO' (key ▸ mem_interior_iff_mem_nhds.2 hO)

/-! ## 3. Interpolation in the discs at the nodal points -/

/-- A radius of a ball about `q` in the chart at `q`. -/
lemma exists_chartRadius (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Q : Type}
    [TopologicalSpace Q] [ChartedSpace E Q] (q : Q) :
    ∃ R : ℝ, 0 < R ∧ ball (extChartAt 𝓘(ℝ, E) q q) R ⊆ (extChartAt 𝓘(ℝ, E) q).target :=
  Metric.isOpen_iff.1 (isOpen_extChartAt_target q) _ (mem_extChartAt_target q)

/-- The radius of a ball about `q` in the chart at `q`. -/
def chartRadius (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Q : Type}
    [TopologicalSpace Q] [ChartedSpace E Q] (q : Q) : ℝ := (exists_chartRadius E q).choose

lemma chartRadius_pos (q : Q) : 0 < chartRadius E q := (exists_chartRadius E q).choose_spec.1

lemma ball_chartRadius (q : Q) :
    ball (extChartAt 𝓘(ℝ, E) q q) (chartRadius E q) ⊆ (extChartAt 𝓘(ℝ, E) q).target :=
  (exists_chartRadius E q).choose_spec.2

/-- A ball about `q` in the chart at `q`. -/
def centredBall (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Q : Type}
    [TopologicalSpace Q] [ChartedSpace E Q] (q : Q) : Set Q :=
  coordBall E q (extChartAt 𝓘(ℝ, E) q q) (chartRadius E q)

lemma centredBall_mem_nhds (q : Q) : centredBall E q ∈ 𝓝 q :=
  (isOpen_coordBall q _ _).mem_nhds ⟨mem_extChartAt_source q, mem_ball_self (chartRadius_pos q)⟩

/-- Short segments stay in small neighbourhoods. -/
lemma exists_nhds_chartSegment {q q₀ : Q} (h : q₀ ∈ (extChartAt 𝓘(ℝ, E) q).source) {O : Set Q}
    (hO : O ∈ 𝓝 q₀) : ∃ O' ∈ 𝓝 q₀, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a ∈ O', ∀ b ∈ O',
      chartSegment E q t a b ∈ O := by
  have h1 : (extChartAt 𝓘(ℝ, E) q).symm ⁻¹' O ∩ (extChartAt 𝓘(ℝ, E) q).target ∈
      𝓝 (extChartAt 𝓘(ℝ, E) q q₀) := by
    refine inter_mem ?_ ((isOpen_extChartAt_target q).mem_nhds ((extChartAt 𝓘(ℝ, E) q).map_source h))
    exact (continuousAt_extChartAt_symm'' ((extChartAt 𝓘(ℝ, E) q).map_source h)).preimage_mem_nhds
      (by rwa [(extChartAt 𝓘(ℝ, E) q).left_inv h])
  obtain ⟨R, hR, hRO⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨coordBall E q (extChartAt 𝓘(ℝ, E) q q₀) R, (isOpen_coordBall q _ _).mem_nhds
    ⟨h, mem_ball_self hR⟩, fun t ht a ha b hb => ?_⟩
  exact (hRO ((convex_ball _ R).add_smul_sub_mem ha.2 hb.2 ht)).1

/-- The segment depends smoothly on its end points and on the parameter. -/
lemma contMDiffAt_chartSegment {X : NodalSurface m} {q : Q} {e : E} {R : ℝ}
    (hR : ball e R ⊆ (extChartAt 𝓘(ℝ, E) q).target) {t : X.S → ℝ} {a b : X.S → Q} {p : X.S}
    (ht : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) 1 t p) (ha : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 a p)
    (hb : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 b p) (ht1 : t p ∈ Icc (0 : ℝ) 1)
    (haR : a p ∈ coordBall E q e R) (hbR : b p ∈ coordBall E q e R) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (fun p => chartSegment E q (t p) (a p) (b p)) p := by
  have hread : ∀ {z : X.S → Q}, z p ∈ coordBall E q e R → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 z p →
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (fun y => extChartAt 𝓘(ℝ, E) q (z y)) p := fun hy hz =>
    (contMDiffAt_extChartAt' (n := 1) ((extChartAt_source 𝓘(ℝ, E) q) ▸ hy.1)).comp _ hz
  have h1 := hread haR ha
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (fun p => extChartAt 𝓘(ℝ, E) q (a p) +
      t p • (extChartAt 𝓘(ℝ, E) q (b p) - extChartAt 𝓘(ℝ, E) q (a p))) p :=
    h1.add (ht.smul ((hread hbR hb).sub h1))
  have h3 := hR ((convex_ball e R).add_smul_sub_mem haR.2 hbR.2 ht1)
  exact ContMDiffAt.comp p (((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds h3)).of_le (by simp)) h2

/-- The cut-off function: `1` for `|z| ≤ r / 2`, `0` for `|z| ≥ 3r / 4`. -/
def bubbleDiscBump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : ℂ) := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩

section Patch

variable {X : NodalSurface m} (𝒟 : SmallDiskStructure X) (c : PlumbingPar X) {r : ℝ} (hr : 0 < r)
  (V w : X.S → Q)

/-- The segment from `w` to `V` in the disc at `x`. -/
def discPatchAt (x : nodalPts X) (p : X.S) : Q :=
  chartSegment E (V x.1) (bubbleDiscBump r hr (𝒟.chart x p)) (w p) (V p)

open Classical in
/-- **The map `w` with the values in the discs at the glued nodal points interpolated to `V`**: it is `w` off the
discs `|z_x| ≤ r`, `c_x ≠ 0`, and `V` for `|z_x| ≤ r / 2`. -/
def discPatch (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Q : Type} [TopologicalSpace Q]
    [ChartedSpace E Q] {X : NodalSurface m} (𝒟 : SmallDiskStructure X) (c : PlumbingPar X) {r : ℝ}
    (hr : 0 < r) (V w : X.S → Q) (p : X.S) : Q :=
  if h : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.cdisk x r then discPatchAt (E := E) 𝒟 hr V w h.choose p else w p

variable {𝒟 c hr V w}

lemma discPatch_of_outer {p : X.S} (hp : p ∈ 𝒟.outer c r) : discPatch E 𝒟 c hr V w p = w p :=
  dif_neg fun ⟨x, h0, hx⟩ => hp x h0 hx

lemma discPatch_of_mem (hr1 : r ≤ 1) {x : nodalPts X} (h0 : c.at' x ≠ 0) {p : X.S} (hp : p ∈ 𝒟.cdisk x r) :
    discPatch E 𝒟 c hr V w p = discPatchAt (E := E) 𝒟 hr V w x p := by
  have h : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.cdisk x r := ⟨x, h0, hp⟩
  have h1 : h.choose = x := SmallDiskStructure.eq_of_mem
    (SmallDiskStructure.cdisk_mono hr1 h.choose_spec.2) (SmallDiskStructure.cdisk_mono hr1 hp)
  rw [discPatch, dif_pos h, h1]

lemma discPatchAt_of_le {x : nodalPts X} {p : X.S} (hp : ‖𝒟.chart x p‖ ≤ r / 2)
    (hV : V p ∈ centredBall E (V x.1)) : discPatchAt (E := E) 𝒟 hr V w x p = V p := by
  have : bubbleDiscBump r hr (𝒟.chart x p) = 1 := (bubbleDiscBump r hr).one_of_mem_closedBall
    (mem_closedBall_zero_iff.2 hp)
  rw [discPatchAt, this, chartSegment_one hV.1]

lemma discPatchAt_of_ge {x : nodalPts X} {p : X.S} (hp : 3 * r / 4 ≤ ‖𝒟.chart x p‖)
    (hw : w p ∈ (extChartAt 𝓘(ℝ, E) (V x.1)).source) : discPatchAt (E := E) 𝒟 hr V w x p = w p := by
  have : bubbleDiscBump r hr (𝒟.chart x p) = 0 := (bubbleDiscBump r hr).zero_of_le_dist
    ((dist_zero_right (𝒟.chart x p)).symm ▸ hp)
  rw [discPatchAt, this, chartSegment_zero hw]

lemma discPatchAt_mem {x : nodalPts X} {p : X.S} (hV : V p ∈ centredBall E (V x.1))
    (hw : r / 2 < ‖𝒟.chart x p‖ → w p ∈ centredBall E (V x.1)) :
    discPatchAt (E := E) 𝒟 hr V w x p ∈ centredBall E (V x.1) := by
  rcases le_or_gt ‖𝒟.chart x p‖ (r / 2) with h | h
  · rw [discPatchAt_of_le h hV]; exact hV
  · exact (chartSegment_mem (ball_chartRadius _) ⟨(bubbleDiscBump r hr).nonneg, (bubbleDiscBump r hr).le_one⟩ (hw h) hV).1

/-- **The interpolated map is `C¹`.** -/
theorem contMDiff_discPatch (hr1 : r < 1) (hc : ∀ x, ‖c.at' x‖ ≤ r / 4)
    (hw : ∀ p ∈ 𝒟.dom c, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 w p) (hV : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 V)
    (hVB : ∀ x, ∀ p ∈ 𝒟.cdisk x r, V p ∈ centredBall E (V x.1))
    (hwB : ∀ x, c.at' x ≠ 0 → ∀ p ∈ 𝒟.cdisk x r, r / 4 < ‖𝒟.chart x p‖ → w p ∈ centredBall E (V x.1)) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (discPatch E 𝒟 c hr V w) := by
  intro p
  by_cases h : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.cdisk x r
  · obtain ⟨x, h0, hp⟩ := h
    have hs : ∀ᶠ q in 𝓝 p, q ∈ (𝒟.chart x).source := (𝒟.chart x).open_source.mem_nhds hp.1
    have hcn : ContinuousAt (fun q => ‖𝒟.chart x q‖) p := ((𝒟.chart x).continuousAt hp.1).norm
    rcases le_or_gt ‖𝒟.chart x p‖ (r / 4) with h1 | h1
    · refine (hV p).congr_of_eventuallyEq ?_
      filter_upwards [hs, hcn.eventually_lt_const (show ‖𝒟.chart x p‖ < r / 2 by linarith)] with q h2 h3
      have h4 : q ∈ 𝒟.cdisk x r := ⟨h2, by linarith⟩
      rw [discPatch_of_mem hr1.le h0 h4, discPatchAt_of_le h3.le (hVB x q h4)]
    · have hpd : p ∈ 𝒟.dom c := fun y hy hpy => by
        have : y = x := SmallDiskStructure.eq_of_mem
          (SmallDiskStructure.cdisk_mono ((hc y).trans (by linarith)) hpy)
          (SmallDiskStructure.cdisk_mono hr1.le hp)
        subst this
        linarith [hpy.2, hc y]
      have hwp := hwB x h0 p hp h1
      have hVp := hVB x p hp
      have hcw := (hw p hpd).continuousAt
      have hχ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) 1 (fun q => bubbleDiscBump r hr (𝒟.chart x q)) p :=
        ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) p (g := fun z : ℂ => bubbleDiscBump r hr z) (f := 𝒟.chart x)
          (bubbleDiscBump r hr).contDiff.contDiffAt.contMDiffAt
          (((𝒟.hol x).smooth p hp.1).of_le (by simp))
      refine (contMDiffAt_chartSegment (ball_chartRadius (V x.1)) hχ (hw p hpd) (hV p)
        ⟨(bubbleDiscBump r hr).nonneg, (bubbleDiscBump r hr).le_one⟩ hwp hVp).congr_of_eventuallyEq ?_
      filter_upwards [hs, hcn.eventually_lt_const (hp.2.trans_lt hr1),
        hcw.eventually ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (V x.1)).mem_nhds hwp.1)] with q h2 h3 h4
      by_cases h5 : ‖𝒟.chart x q‖ ≤ r
      · exact discPatch_of_mem hr1.le h0 ⟨h2, h5⟩
      · rw [discPatch_of_outer]
        · exact (discPatchAt_of_ge (hr := hr) (by push Not at h5; linarith) h4).symm
        · intro y hy hqy
          have : y = x := SmallDiskStructure.eq_of_mem (SmallDiskStructure.cdisk_mono hr1.le hqy)
            ⟨h2, h3.le⟩
          subst this
          exact h5 hqy.2
  · have hp : p ∈ 𝒟.outer c r := fun x h0 hx => h ⟨x, h0, hx⟩
    refine (hw p (SmallDiskStructure.outer_subset_dom (fun x => (hc x).trans (by linarith)) hp)).congr_of_eventuallyEq ?_
    filter_upwards [(SmallDiskStructure.isOpen_outer hr1.le).mem_nhds hp] with q hq using discPatch_of_outer hq

/-- **The class of the interpolated map is the class of the map on the glued surface.** -/
theorem homologyClass_discPatch {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k)
    (ho : PreservesOrientation X k) (hr1 : r < 1) (hc : ∀ x, ‖c.at' x‖ ≤ r ^ 2 / 4)
    {W : 𝒟.Glued c → Q} (hW : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 W) (hV : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 V)
    (hm : ∀ x : nodalPts X, V x.1 = V (partner x).1)
    (hVB : ∀ x, ∀ p ∈ 𝒟.cdisk x r, V p ∈ centredBall E (V x.1))
    (hwB : ∀ x, c.at' x ≠ 0 → ∀ p ∈ 𝒟.cdisk x r, ‖c.at' x‖ ≤ r * ‖𝒟.chart x p‖ →
      W (𝒟.proj c p) ∈ centredBall E (V x.1)) :
    ∃ hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (discPatch E 𝒟 c hr V fun p => W (𝒟.proj c p)),
      (punctAdm_of_contMDiff (X := 𝒟.glueC c k hk) hW ∅).homologyClass =
        (punctAdm_of_contMDiff (X := X) hu ∅).homologyClass := by
  have hc' : ∀ x, ‖c.at' x‖ ≤ r / 4 := fun x => (hc x).trans (by nlinarith)
  have hwB' : ∀ x, c.at' x ≠ 0 → ∀ p ∈ 𝒟.cdisk x r, r / 4 < ‖𝒟.chart x p‖ →
      W (𝒟.proj c p) ∈ centredBall E (V x.1) := fun x h0 p hp h1 =>
    hwB x h0 p hp ((hc x).trans (by nlinarith))
  have hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (discPatch E 𝒟 c hr V fun p => W (𝒟.proj c p)) :=
    contMDiff_discPatch hr1 hc' (fun p hp => (hW _).comp p ((GluingRel.contMDiffAt_proj hp).of_le (by simp)))
      hV hVB hwB'
  refine ⟨hu, ?_⟩
  have h1 := SmallDiskStructure.punctAdm_withJ k (punctAdm_of_contMDiff (X := X) hu ∅)
  have key : ∀ x, c.at' x ≠ 0 → ∀ p ∈ 𝒟.cdisk x r,
      discPatch E 𝒟 c hr V (fun p => W (𝒟.proj c p)) p ∈ centredBall E (V x.1) := fun x h0 p hp => by
    rw [discPatch_of_mem hr1.le h0 hp]
    exact discPatchAt_mem (hVB x p hp) fun h => hwB' x h0 p hp (by linarith)
  rw [← homologyClass_congr_orientation (punctAdm_of_contMDiff (X := X) hu ∅) k ho h1]
  refine SmallDiskStructure.homologyClass_glueC_of_discs hk hr.le hr1 (fun x => (hc x).trans (by nlinarith [sq_nonneg r])) h1 _
    (fun p hp => (discPatch_of_outer (w := fun p => W (𝒟.proj c p)) hp).symm) fun x h0 => ⟨V x.1, _, _, chartRadius_pos (E := E) (V x.1),
      ball_chartRadius _, ?_, fun p p' h2 hp hp' => ?_⟩
  · rintro p (hp | hp)
    · exact key x h0 p hp
    · have := key (partner x) (by rwa [c.at_partner]) p hp
      rwa [← hm x] at this
  · refine hwB x h0 p hp ?_
    rw [← h2.2.2.2, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hp'.2 (norm_nonneg _)

end Patch

/-! ## 4. The homology class of the maps -/

section Class

variable {Y : ℕ → NodalSurface m} {U : ∀ n, (Y n).S → Q} {C : ℝ≥0∞}

/-- **The maps on a neck**, for a presentation such that the maps converge off the nodal points. -/
theorem GluedSeq.neckData_of_conv (D : GluedSeq Y) {V : D.X.S → Q} (hU : IsHolSeq om J U C)
    (hV : IsJHolMap J D.X V) (hconv : ∀ p, p ∉ nodalPts D.X → SmoothConvAt E2 E atTop (D.pull U) V p)
    (y : nodalPts D.X) (hm : LimMass (D.neckEnergy om J U y.1 (D.𝒟.chart y)) 0) :
    BubbleNeckData om J (fun n z => D.pull U n ((D.𝒟.chart y).symm z)) (fun n => ‖(D.c n).at' y‖) 1
      (fun z => V ((D.𝒟.chart y).symm z)) 0 := by
  have hd : AttachDisk D.𝒟 y.1 (D.𝒟.chart y) := attachDisk_nodal y
  have hp : ∀ n, parAt y.1 (D.c n) = (D.c n).at' y := fun n => parAt_of_eq y.1 _ rfl
  have hk : ∀ n, ∀ q ∈ (D.𝒟.chart y).symm '' closedBall 0 1, (D.k n).J q = D.X.j.J q := fun n q hq => by
    rw [hd.norm_image] at hq
    exact D.agrees n y q hq
  have key : ∀ n, IsJHol J (fun z => D.pull U n ((D.𝒟.chart y).symm z)) (annulus ‖(D.c n).at' y‖ 1) ∧
      energy om J (fun z => D.pull U n ((D.𝒟.chart y).symm z)) (annulus ‖(D.c n).at' y‖ 1) ≤ C := fun n =>
    hd.hol_pull hU (hk n) (isOpen_annulus _ _) (fun z hz => by simpa using hz.2)
      fun z hz => Or.inl (by rw [hp]; exact hz.1)
  have hsub : ball (0 : ℂ) 1 ⊆ (D.𝒟.chart y).target := ball_subset_closedBall.trans hd.target
  unfold GluedSeq.neckEnergy at hm
  simp only [hp] at hm
  refine ⟨one_pos, fun n => norm_nonneg _, by simpa using (D.c_lim y).norm, fun n => (key n).1,
    ⟨C, hU.ne_top, fun n => (key n).2⟩, (hV _ hd.hol).mono hsub, ?_, hm⟩
  refine smoothLocConv_of_smoothConvAt (isOpen_ball.sdiff isClosed_singleton) fun z hz => ?_
  have hz1 : ‖z‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 hz.1).le
  exact smoothConvAt_symm_chart hd.hol (hsub hz.1) (hconv _
    (hd.notMem_nodalPts (mem_unit_disc _ hz1) (hd.symm_ne hz1 hz.2)))

/-- The maps read on `S` are smooth where the projection is defined. -/
lemma GluedSeq.contMDiffAt_pull (D : GluedSeq Y) (hU : ∀ n, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (U n)) (n : ℕ) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1
      (fun p : D.𝒟.Glued (D.c n) => U n ((D.iso n).φ p)) :=
  (hU n).comp ((D.iso n).φ.contMDiff.of_le (by simp))

/-- **Convergence of the interpolated maps**, uniformly on `S`. -/
theorem GluedSeq.eventually_discPatch_mem [T2Space Q] [CompactSpace Q] (D : GluedSeq Y) {V : D.X.S → Q}
    (hU : ∀ n, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (U n)) (hV : Continuous V)
    (conv : ∀ p, p ∉ nodalPts D.X →
      Tendsto (fun z : ℕ × D.X.S => D.pull U z.1 z.2) (atTop ×ˢ 𝓝 p) (𝓝 (V p)))
    (neck : ∀ x : nodalPts D.X, ∀ O ∈ 𝓝 (V x.1), ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop, ∀ z : ℂ, z ≠ 0 →
      ‖(D.c n).at' x‖ < ρ * ‖z‖ → ‖z‖ < ρ → D.pull U n ((D.𝒟.chart x).symm z) ∈ O)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hVB : ∀ x, ∀ p ∈ D.𝒟.cdisk x r, V p ∈ centredBall E (V x.1)) (p : D.X.S) {O : Set Q}
    (hO : O ∈ 𝓝 (V p)) :
    ∀ᶠ z : ℕ × D.X.S in atTop ×ˢ 𝓝 p, discPatch E D.𝒟 (D.c z.1) hr V (D.pull U z.1) z.2 ∈ O := by
  have hVO : ∀ᶠ z : ℕ × D.X.S in atTop ×ˢ 𝓝 p, V z.2 ∈ O :=
    (tendsto_snd (f := (atTop : Filter ℕ))).eventually (hV.continuousAt.eventually hO)
  -- off the discs
  have hA : ∀ᶠ z : ℕ × D.X.S in atTop ×ˢ 𝓝 p, z.2 ∈ D.𝒟.outer (D.c z.1) r → D.pull U z.1 z.2 ∈ O := by
    by_cases hp : p ∈ nodalPts D.X
    · obtain ⟨O', ⟨hO', hcl⟩, hO'O⟩ := (closed_nhds_basis (V p)).mem_iff.1 hO
      have hd : AttachDisk D.𝒟 p (D.𝒟.chart ⟨p, hp⟩) := attachDisk_nodal ⟨p, hp⟩
      obtain ⟨ρ, hρ, h1⟩ := neck ⟨p, hp⟩ O' hO'
      have hcn : ContinuousAt (fun q => ‖D.𝒟.chart ⟨p, hp⟩ q‖) p := ((D.𝒟.chart ⟨p, hp⟩).continuousAt hd.mem).norm
      have h0 : ‖D.𝒟.chart ⟨p, hp⟩ p‖ = 0 := by rw [hd.zero, norm_zero]
      have h2 : ∀ᶠ q in 𝓝 p, q ∈ (D.𝒟.chart ⟨p, hp⟩).source ∧ ‖D.𝒟.chart ⟨p, hp⟩ q‖ < min ρ r :=
        (show ∀ᶠ q in 𝓝 p, q ∈ (D.𝒟.chart ⟨p, hp⟩).source from
          (D.𝒟.chart ⟨p, hp⟩).open_source.mem_nhds hd.mem).and
          (hcn.eventually_lt_const (show ‖D.𝒟.chart ⟨p, hp⟩ p‖ < min ρ r by rw [h0]; positivity))
      filter_upwards [tendsto_fst.eventually h1, tendsto_snd.eventually h2] with ⟨n, q⟩ h3 ⟨h4, h5⟩ h6
      simp only at h3 h4 h5 h6 ⊢
      have hc : (D.c n).at' ⟨p, hp⟩ = 0 := by
        by_contra hc
        exact h6 _ hc ⟨h4, (h5.trans_le (min_le_right _ _)).le⟩
      have h7 : ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ → D.pull U n ((D.𝒟.chart ⟨p, hp⟩).symm z) ∈ O' := fun z hz hz' =>
        h3 z hz (by rw [hc, norm_zero]; positivity) hz'
      refine hO'O ?_
      by_cases hq : D.𝒟.chart ⟨p, hp⟩ q = 0
      · have hqp : q = (D.𝒟.chart ⟨p, hp⟩).symm 0 := by rw [← hq, (D.𝒟.chart _).left_inv h4]
        have hq' : q = p := hqp.trans hd.symm_zero
        have h8 : ContinuousAt (fun z => D.pull U n ((D.𝒟.chart ⟨p, hp⟩).symm z)) 0 := by
          have a1 : p ∈ D.𝒟.dom (D.c n) := fun y hy hpy => by
            have : y = ⟨p, hp⟩ := SmallDiskStructure.eq_of_mem
              (SmallDiskStructure.cdisk_mono (((D.c n).norm_lt y).le) hpy) ⟨hd.mem, by rw [h0]; exact zero_le_one⟩
            exact hy (this ▸ hc)
          have a2 : ContinuousAt (D.pull U n) p :=
            ((D.contMDiffAt_pull hU n).continuous.continuousAt).comp
              (GluingRel.contMDiffAt_proj a1).continuousAt
          have a3 := (D.𝒟.chart ⟨p, hp⟩).continuousAt_symm (hd.target (by simp : (0 : ℂ) ∈ closedBall (0 : ℂ) 1))
          exact ContinuousAt.comp (f := (D.𝒟.chart ⟨p, hp⟩).symm) (g := D.pull U n)
            (by rw [hd.symm_zero]; exact a2) a3
        rw [hqp]
        refine hcl.mem_of_tendsto (h8.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hρ)] with z hz hz'
        exact h7 z hz (mem_ball_zero_iff.1 hz')
      · have := h7 _ hq (h5.trans_le (min_le_left _ _))
        rwa [(D.𝒟.chart _).left_inv h4] at this
    · exact ((conv p hp).eventually hO).mono fun _ h _ => h
  -- in the discs
  have hB : ∀ x : nodalPts D.X, ∀ᶠ z : ℕ × D.X.S in atTop ×ˢ 𝓝 p, z.2 ∈ D.𝒟.cdisk x r →
      discPatchAt (E := E) D.𝒟 hr V (D.pull U z.1) x z.2 ∈ O := by
    intro x
    have hd : AttachDisk D.𝒟 x.1 (D.𝒟.chart x) := attachDisk_nodal x
    by_cases hpx : p ∈ D.𝒟.cdisk x r
    · by_cases hp : p ∈ nodalPts D.X
      · have hpx' : (⟨p, hp⟩ : nodalPts D.X) = x := SmallDiskStructure.eq_of_mem
          (SmallDiskStructure.self_mem_cdisk ⟨p, hp⟩ zero_le_one) (SmallDiskStructure.cdisk_mono hr1.le hpx)
        have h0 : ‖D.𝒟.chart x p‖ = 0 := by
          rw [← hpx', D.𝒟.zero ⟨p, hp⟩, norm_zero]
        have hcn : ContinuousAt (fun q => ‖D.𝒟.chart x q‖) p := ((D.𝒟.chart x).continuousAt hpx.1).norm
        filter_upwards [hVO, (tendsto_snd (f := (atTop : Filter ℕ))).eventually
          (hcn.eventually_lt_const (show ‖D.𝒟.chart x p‖ < r / 2 by rw [h0]; positivity))] with z h1 h2 h3
        rw [discPatchAt_of_le h2.le (hVB x _ h3)]
        exact h1
      · obtain ⟨O', hO', h1⟩ := exists_nhds_chartSegment (E := E) (hVB x p hpx).1 hO
        filter_upwards [(conv p hp).eventually hO', (tendsto_snd (f := (atTop : Filter ℕ))).eventually
          (hV.continuousAt.eventually hO')] with z h2 h3 _
        exact h1 _ ⟨(bubbleDiscBump r hr).nonneg, (bubbleDiscBump r hr).le_one⟩ _ h2 _ h3
    · filter_upwards [(tendsto_snd (f := (atTop : Filter ℕ))).eventually
        ((SmallDiskStructure.isClosed_cdisk (𝒟 := D.𝒟) x hr1.le).isOpen_compl.mem_nhds hpx)] with z h1 h2
      exact absurd h2 h1
  filter_upwards [hA, eventually_all.2 hB] with z h1 h2
  by_cases h : z.2 ∈ D.𝒟.outer (D.c z.1) r
  · rw [discPatch_of_outer h]; exact h1 h
  · simp only [SmallDiskStructure.outer, mem_ofPred_eq, not_forall, not_not] at h
    obtain ⟨x, h3, h4⟩ := h
    rw [discPatch_of_mem hr1.le h3 h4]
    exact h2 x h4

/-- **The homology class does not change in the limit.**  Let `S_{c_n} ≅ Y_n` with `c_n → 0`, `k_n → j`,
and let `C¹` maps `U_n : Y_n → Q` converge to the `C¹` map `V` locally uniformly off the nodal points and
uniformly on the necks.  Then `[U_n] = [V]` for large `n`. -/
theorem GluedSeq.eventually_homologyClass_eq [T2Space Q] [CompactSpace Q] (D : GluedSeq Y) {V : D.X.S → Q}
    (hU : ∀ n, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (U n)) (hV : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 V)
    (hm : ∀ x : nodalPts D.X, V x.1 = V (partner x).1)
    (conv : ∀ p, p ∉ nodalPts D.X →
      Tendsto (fun z : ℕ × D.X.S => D.pull U z.1 z.2) (atTop ×ˢ 𝓝 p) (𝓝 (V p)))
    (neck : ∀ x : nodalPts D.X, ∀ O ∈ 𝓝 (V x.1), ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop, ∀ z : ℂ, z ≠ 0 →
      ‖(D.c n).at' x‖ < ρ * ‖z‖ → ‖z‖ < ρ → D.pull U n ((D.𝒟.chart x).symm z) ∈ O) :
    ∀ᶠ n in atTop, (punctAdm_of_contMDiff (X := Y n) (hU n) ∅).homologyClass =
      (punctAdm_of_contMDiff (X := D.X) hV ∅).homologyClass := by
  -- the radius of the discs
  have hr : ∀ x : nodalPts D.X, ∀ᶠ r in 𝓝[>] (0 : ℝ), (∀ p ∈ D.𝒟.cdisk x r, V p ∈ centredBall E (V x.1)) ∧
      ∀ᶠ n in atTop, (D.c n).at' x ≠ 0 → ∀ p ∈ D.𝒟.cdisk x r, ‖(D.c n).at' x‖ ≤ r * ‖D.𝒟.chart x p‖ →
        D.pull U n p ∈ centredBall E (V x.1) := by
    intro x
    have hd : AttachDisk D.𝒟 x.1 (D.𝒟.chart x) := attachDisk_nodal x
    obtain ⟨ρ, hρ, h1⟩ := neck x _ (centredBall_mem_nhds (E := E) (V x.1))
    have h2 : ContinuousAt (fun z => V ((D.𝒟.chart x).symm z)) 0 := by
      have a3 := (D.𝒟.chart x).continuousAt_symm (hd.target (by simp : (0 : ℂ) ∈ closedBall (0 : ℂ) 1))
      exact hV.continuous.continuousAt.comp a3
    have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), V ((D.𝒟.chart x).symm z) ∈ centredBall E (V x.1) := by
      refine h2.eventually ?_
      change centredBall E (V x.1) ∈ 𝓝 (V ((D.𝒟.chart x).symm 0))
      rw [hd.symm_zero]
      exact centredBall_mem_nhds (V x.1)
    obtain ⟨s, hs, hs'⟩ := Metric.eventually_nhds_iff_ball.1 h3
    filter_upwards [Ioo_mem_nhdsGT (lt_min hρ hs)] with r hr
    refine ⟨fun p hp => ?_, h1.mono fun n hn h0 p hp hc => ?_⟩
    · have := hs' (D.𝒟.chart x p) (mem_ball_zero_iff.2 (hp.2.trans_lt (hr.2.trans_le (min_le_right _ _))))
      rwa [(D.𝒟.chart x).left_inv hp.1] at this
    · have hz : 0 < ‖D.𝒟.chart x p‖ := by
        by_contra hz
        have : ‖D.𝒟.chart x p‖ = 0 := le_antisymm (not_lt.1 hz) (norm_nonneg _)
        rw [this, mul_zero] at hc
        exact h0 (norm_le_zero_iff.1 hc)
      have hrρ : r < ρ := hr.2.trans_le (min_le_left _ _)
      have := hn (D.𝒟.chart x p) (norm_pos_iff.1 hz) (hc.trans_lt (mul_lt_mul_of_pos_right hrρ hz))
        (hp.2.trans_lt hrρ)
      rwa [(D.𝒟.chart x).left_inv hp.1] at this
  obtain ⟨r, ⟨hr0, hr1⟩, h1⟩ := ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) 1 from
    Ioo_mem_nhdsGT zero_lt_one).and (eventually_all.2 hr)).exists
  have hVB := fun x => (h1 x).1
  -- the interpolated maps
  have hcl : ∀ᶠ n in atTop, ∀ x, ‖(D.c n).at' x‖ ≤ r ^ 2 / 4 := eventually_all.2 fun x =>
    ((D.c_lim x).norm.eventually_le_const (by rw [norm_zero]; positivity))
  have hcls : ∀ᶠ n in atTop, ∃ hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (discPatch E D.𝒟 (D.c n) hr0 V (D.pull U n)),
      (punctAdm_of_contMDiff (X := Y n) (hU n) ∅).homologyClass =
        (punctAdm_of_contMDiff (X := D.X) hu ∅).homologyClass := by
    filter_upwards [hcl, eventually_all.2 fun x => (h1 x).2,
      eventually_preservesOrientation_of_tendsto D.k_lim] with n a1 a2 a3
    obtain ⟨hu, h⟩ := homologyClass_discPatch (𝒟 := D.𝒟) (c := D.c n) (hr := hr0) (D.agrees n) a3 hr1 a1
      (D.contMDiffAt_pull hU n) hV hm hVB a2
    refine ⟨hu, ?_⟩
    refine Eq.trans ?_ h
    exact (homologyClass_comp_iso (D.iso n).φ
      (fun x w => congrArg (fun T : E2 →L[ℝ] E2 => T w) ((D.iso n).holo x)) _ _ fun _ => rfl).symm
  -- they converge in `C(S, Q)`
  set Vc : C(D.X.S, Q) := ⟨V, hV.continuous⟩ with hVc
  classical
  set F : ℕ → C(D.X.S, Q) := fun n =>
    if h : Continuous (discPatch E D.𝒟 (D.c n) hr0 V (D.pull U n)) then ⟨_, h⟩ else Vc with hF
  have hFt : Tendsto F atTop (𝓝 Vc) := by
    refine ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK O hO hKO => ?_
    have h2 := eventually_forall_of_prod (l := atTop) hK
      (P := fun n q => discPatch E D.𝒟 (D.c n) hr0 V (D.pull U n) q ∈ O) fun p hp =>
        D.eventually_discPatch_mem hU hV.continuous conv neck hr0 hr1 hVB p (hO.mem_nhds (hKO hp))
    filter_upwards [h2] with n hn q hq
    by_cases h : Continuous (discPatch E D.𝒟 (D.c n) hr0 V (D.pull U n))
    · simp only [hF, dif_pos h]; exact hn q hq
    · simp only [hF, dif_neg h]; exact hKO hq
  have h2 := (hFt.prodMk_nhds tendsto_const_nhds).eventually (General.eventually_homologyClass_eq (E := E) Vc)
  filter_upwards [hcls, h2] with n ⟨hu, h3⟩ h4
  rw [h3]
  have hFn : F n = ⟨_, hu.continuous⟩ := dif_pos hu.continuous
  rw [hFn] at h4
  exact h4 ∅ (punctAdm_of_contMDiff (X := D.X) hu ∅) (punctAdm_of_contMDiff (X := D.X) hV ∅)

end Class

/-! ## 5. The energy balance -/

section Balance

variable {Y : ℕ → NodalSurface m} {U : ∀ n, (Y n).S → Q} {C : ℝ≥0∞} {ε : ℝ}

lemma IsHolSeq.contMDiff (hU : IsHolSeq om J U C) (n : ℕ) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (U n) :=
  (IsJHolMap.contMDiff (hU.hol n)).of_le (by simp)

lemma IsJHolMap.contMDiff_one {X : NodalSurface m} {V : X.S → Q} (h : IsJHolMap J X V) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 V := h.contMDiff.of_le (by simp)

/-- **`[U_n] = [V]` for large `n`** for `J`-holomorphic maps which converge off the nodal points without loss
of energy at the nodal points. -/
theorem GluedSeq.eventually_homologyClass_eq_of_hol [CompactSpace Q] [T2Space Q] (hε : IsSmallEnergy om J ε)
    (D : GluedSeq Y) {V : D.X.S → Q} (hU : IsHolSeq om J U C) (hV : IsJHolMap J D.X V)
    (hm : ∀ x : nodalPts D.X, V x.1 = V (partner x).1)
    (hconv : ∀ p, p ∉ nodalPts D.X → SmoothConvAt E2 E atTop (D.pull U) V p)
    (hneck : ∀ y : nodalPts D.X, LimMass (D.neckEnergy om J U y.1 (D.𝒟.chart y)) 0) :
    ∀ᶠ n in atTop, (punctAdm_of_contMDiff (X := Y n) (hU.contMDiff n) ∅).homologyClass =
      (punctAdm_of_contMDiff (X := D.X) hV.contMDiff_one ∅).homologyClass := by
  refine D.eventually_homologyClass_eq hU.contMDiff hV.contMDiff_one hm (fun p hp => (hconv p hp).tendsto) fun x O hO => ?_
  refine (D.neckData_of_conv hU hV hconv x (hneck x)).eventually_mem hε ?_
  rwa [(attachDisk_nodal (𝒟 := D.𝒟) x).symm_zero]

/-- The area of a map is the value of its class on `[ω]`. -/
lemma areaOn_univ_eq {X : NodalSurface m} {P : Finset X.S} {u : X.S → Q} (hu : PunctAdm E X P u) :
    areaOn X om u univ = hu.homologyClass (deRhamClass om.toClosed) := by
  rw [areaOn, indicator_univ]; rfl

/-- **The class of the limit of a bubble tree**: for a final state, `[U_n] = [V]` for large `n`. -/
theorem BubbleState.eventually_homologyClass_eq [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    (hε : IsSmallEnergy om J ε) {D : GluedSeq Y} {V : D.X.S → Q}
    {Ψ : D.X.S → OpenPartialHomeomorph D.X.S ℂ} {M : D.X.S → ℝ≥0∞} (h : BubbleState om J ε U D V ∅ Ψ M)
    (hU : IsHolSeq om J U C) :
    ∀ᶠ n in atTop, (punctAdm_of_contMDiff (X := Y n) (hU.contMDiff n) ∅).homologyClass =
      (punctAdm_of_contMDiff (X := D.X) h.hol.contMDiff_one ∅).homologyClass :=
  D.eventually_homologyClass_eq_of_hol hε hU h.hol (fun x => h.matching hJ hε hU x)
    (fun p hp => h.conv p (by simp) hp) fun y => h.neck y (by simp)

/-- **No energy is lost**: `∫ U_n*ω = ∫ V*ω` for large `n`. -/
theorem BubbleState.eventually_area_eq [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    (hε : IsSmallEnergy om J ε) {D : GluedSeq Y} {V : D.X.S → Q}
    {Ψ : D.X.S → OpenPartialHomeomorph D.X.S ℂ} {M : D.X.S → ℝ≥0∞} (h : BubbleState om J ε U D V ∅ Ψ M)
    (hU : IsHolSeq om J U C) :
    ∀ᶠ n in atTop, areaOn (Y n) om (U n) univ = areaOn D.X om V univ := by
  filter_upwards [h.eventually_homologyClass_eq hJ hε hU] with n hn
  rw [areaOn_univ_eq (punctAdm_of_contMDiff (X := Y n) (hU.contMDiff n) ∅),
    areaOn_univ_eq (punctAdm_of_contMDiff (X := D.X) h.hol.contMDiff_one ∅), hn]

/-- **The class of a geometric limit**: `[α_n] = [α]` for large `n`. -/
theorem GeometricConvergence.eventually_homologyClass_eq [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi) {αs : ℕ → StableMap om m k δ}
    {α : StableMap om m k δ} (G : GeometricConvergence J αs α) (hU : IsHolSeq om J (fun n => (αs n).u) C)
    (hα : IsJHolMap J α.dom α.u) :
    ∀ᶠ n in atTop, StableMap.homologyClass hk hδ hδ' (αs n) = StableMap.homologyClass hk hδ hδ' α := by
  obtain ⟨ε, hε0, hε⟩ := exists_isSmallEnergy (om := om) hJ
  have h := G.gluedSeq.eventually_homologyClass_eq_of_hol (hε ε hε0 le_rfl) hU hα
    (fun x => α.matching _ _ (pair_mem x)) G.conv fun y => G.limMass y
  exact h

/-- **Limits of stable maps of class `A` are of class `A`.** -/
theorem GeometricConvergence.represents [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi) {αs : ℕ → StableMap om m k δ}
    {α : StableMap om m k δ} (G : GeometricConvergence J αs α) (hU : IsHolSeq om J (fun n => (αs n).u) C)
    (hα : IsJHolMap J α.dom α.u) {A : Module.Dual ℝ (DeRhamH2 E Q)}
    (hA : ∀ n, StableMap.Represents hk hδ hδ' A (αs n)) : StableMap.Represents hk hδ hδ' A α := by
  obtain ⟨n, hn⟩ := (G.eventually_homologyClass_eq hJ hk hδ hδ' hU hα).exists
  exact hn.symm.trans (hA n)

end Balance

end GWMemoir.General
