import GWMemoir.General.HomologyClass

/-!
# The homology class: isomorphisms and local constancy

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §1.1 and §1.3: the class `A` depends only on the isomorphism class of a stable map, and is
constant on the maps near a given one, so that `Z_{A,g,m}` is open and closed in `Z_{g,m}`.  This file
treats the maps on one noded surface.

## Main results

* **`homologyClass_eq_of_partialBihol`**: maps on two surfaces which agree on a common open part and
  are locally constant on the rest have the same class.
* `homologyClass_congr_orientation`: the class depends on `j` only through the orientation.
* **`homologyClass_comp_iso`**, **`StableMap.homologyClass_iso`**: the class is invariant under
  isomorphisms.
* **`homologyClass_eq_of_chart`**: two admissible maps which agree off a closed set `K`, and map a
  neighbourhood of `K` into one ball of a chart of `Q`, have the same class.
* `interpolate`: the interpolation of two maps in a chart of `Q`; `PunctAdm.interpolate`.
* **`exists_nhd_homologyClass_eq`**, **`eventually_homologyClass_eq`**: the class is locally constant
  in the `C⁰`-topology, at every continuous map.
* **`homologyClass_eq_of_homotopy`**: it is constant along a homotopy through admissible maps, in
  particular `[ex_u(η)] = [u]` for a homotopy `ex_u(tη)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m m' : ℕ}

/-! ## 1. Isomorphisms -/

section Iso

variable {X : NodalSurface m} {Y : NodalSurface m'}

/-- `u*θ = f*(w*θ)` where `u = w ∘ f`, at every point of the domain of `f`. -/
lemma pullTwo_partialBihol (f : PartialBihol X Y) (θ : Q → E →L[ℝ] E →L[ℝ] ℝ) {u : X.S → Q}
    {w : Y.S → Q} (h : ∀ x ∈ f.e.source, u x = w (f.e x)) {x : X.S} (hx : x ∈ f.e.source) :
    pullTwo X θ u x = f.pull (pullTwo Y θ w) x := by
  have hφ := f.mdiff hx
  have hev : u =ᶠ[𝓝 x] fun z => w (f.e z) := by
    filter_upwards [f.e.open_source.mem_nhds hx] with z hz using h z hz
  have key : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u x : E2 →L[ℝ] E) =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w (f.e x) : E2 →L[ℝ] E).comp (f.D x) := by
    by_cases hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) w (f.e x)
    · exact hev.mfderiv_eq.trans (mfderiv_comp x hu hφ)
    · have hu' : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u x := fun h' => hu (by
        have ht := f.e.map_source hx
        have h'' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u (f.e.symm (f.e x)) := by
          rw [f.e.left_inv hx]; exact h'
        refine (h''.comp (f.e x) (f.mdiff_symm ht)).congr_of_eventuallyEq ?_
        filter_upwards [f.e.open_target.mem_nhds ht] with y hy
        rw [comp_apply, h _ (f.e.map_target hy), f.e.right_inv hy])
      have e1 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u x : E2 →L[ℝ] E) = 0 :=
        mfderiv_zero_of_not_mdifferentiableAt hu'
      have e2 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w (f.e x) : E2 →L[ℝ] E) = 0 :=
        mfderiv_zero_of_not_mdifferentiableAt hu
      rw [e1, e2]
      exact (ContinuousLinearMap.zero_comp (f.D x)).symm
  ext a b
  rw [pullTwo_apply, key, PartialBihol.pull_apply, pullTwo_apply, h x hx]
  rfl

/-- `u*θ = 0` where `u` is locally constant. -/
lemma pullTwo_eq_zero (θ : Q → E →L[ℝ] E →L[ℝ] ℝ) {u : X.S → Q} {x : X.S}
    (h : ∀ᶠ z in 𝓝 x, u z = u x) : pullTwo X θ u x = 0 := by
  have e : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u x : E2 →L[ℝ] E) = 0 :=
    (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E)) h).trans mfderiv_const
  ext a b
  rw [pullTwo_apply, e]
  have h0 : θ (u x) ((0 : E2 →L[ℝ] E) a) ((0 : E2 →L[ℝ] E) b) = 0 := by simp
  exact h0

/-- **Two surfaces with a common open part**: if `u = w ∘ f` on the domain of the biholomorphic map
`f` between open subsets of `S` and `S'`, and `u`, `w` are locally constant at the remaining points,
then `[u] = [w]`. -/
theorem homologyClass_eq_of_partialBihol (f : PartialBihol X Y) {P : Finset X.S} {P' : Finset Y.S}
    {u : X.S → Q} {w : Y.S → Q} (hu : PunctAdm E X P u) (hw : PunctAdm E Y P' w)
    (h : ∀ x ∈ f.e.source, u x = w (f.e x))
    (hX : ∀ x ∉ f.e.source, ∀ᶠ z in 𝓝 x, u z = u x)
    (hY : ∀ y ∉ f.e.target, ∀ᶠ z in 𝓝 y, w z = w y) : hu.homologyClass = hw.homologyClass := by
  refine homologyClass_ext fun θ => ?_
  rw [PunctAdm.homologyClass_apply, PunctAdm.homologyClass_apply]
  have hK : IsClosed {y : Y.S | ∀ᶠ z in 𝓝 y, w z = w y}ᶜ := by
    refine isOpen_compl_iff.1 ?_
    rw [compl_compl]
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    filter_upwards [eventually_eventually_nhds.2 hy, hy] with z hz hzy
    filter_upwards [hz] with z' hz'
    rw [hz', hzy]
  exact f.surfaceIntegral_eq (pullTwo_self θ w) (hw.surfIntegrable θ) (pullTwo_self θ u)
    (hu.surfIntegrable θ) (fun x hx => pullTwo_partialBihol f θ.1 h hx)
    (fun x hx => pullTwo_eq_zero θ.1 (hX x hx)) hK
    (fun y hy => by_contra fun h' => hy (hY y h'))
    fun y hy => pullTwo_eq_zero θ.1 (not_not.1 hy)

/-- **Invariance under holomorphic diffeomorphisms**: `[u ∘ φ] = [u]`. -/
theorem homologyClass_comp_iso (φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S Y.S ∞)
    (hφ : ∀ x, ∀ w : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ x : E2 →L[ℝ] E2) (X.j.J x w) =
      Y.j.J (φ x) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ x : E2 →L[ℝ] E2) w)) {P : Finset X.S}
    {P' : Finset Y.S} {u : Y.S → Q} (hu : PunctAdm E Y P' u) {w : X.S → Q} (hw : PunctAdm E X P w)
    (he : ∀ x, w x = u (φ x)) : hw.homologyClass = hu.homologyClass :=
  homologyClass_eq_of_partialBihol (PartialBihol.ofDiffeo φ hφ) hw hu (fun x _ => he x)
    (fun x hx => absurd (mem_univ x) hx) fun y hy => absurd (mem_univ y) hy

/-- The class depends on the complex structure of `S` only through the orientation. -/
theorem homologyClass_congr_orientation {P : Finset X.S} {u : X.S → Q} (hu : PunctAdm E X P u)
    (k : AlmostComplexStructure E2 X.S)
    (hk : ∀ i, ∀ y ∈ (extChartAt 𝓘(ℝ, E2) i).target,
      NodalSurface.areaSgn { X with j := k } i y = X.areaSgn i y)
    (hu' : PunctAdm E { X with j := k } P u) : hu'.homologyClass = hu.homologyClass :=
  homologyClass_ext fun θ => surfaceIntegral_congr_orientation (pullTwo X θ.1 u) k hk

/-- **Isomorphic stable maps have the same class.** -/
theorem StableMap.homologyClass_iso {om : SymplecticForm E Q} {k : ℕ} (hk : 3 ≤ k) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi) {α β : StableMap om m k δ} (f : StableMap.Iso α β) :
    StableMap.homologyClass hk hδ hδ' α = StableMap.homologyClass hk hδ hδ' β :=
  homologyClass_comp_iso f.φ.φ
    (fun x w => congrArg (fun T : E2 →L[ℝ] E2 => T w) (f.φ.holo x)) _ _
    fun x => (f.comm x).symm

end Iso

/-! ## 2. Replacing a map inside a chart ball -/

variable {X : NodalSurface m} {P : Finset X.S}

/-- The set of the points of `Q` read in the ball `B(c, R)` of the chart at `q`. -/
def coordBall (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] (q : Q) (c : E) (R : ℝ) : Set Q :=
  (extChartAt 𝓘(ℝ, E) q).source ∩ extChartAt 𝓘(ℝ, E) q ⁻¹' ball c R

lemma isOpen_coordBall (q : Q) (c : E) (R : ℝ) : IsOpen (coordBall E q c R) :=
  (continuousOn_extChartAt q).isOpen_inter_preimage (isOpen_extChartAt_source q) isOpen_ball

/-- **The homotopy formula in a chart ball**: if `w`, `w'` are admissible, agree off the closed set
`K` and map the open set `U ⊇ K` into one ball of a chart of `Q`, then `[w] = [w']`. -/
theorem homologyClass_eq_of_chart {P P' : Finset X.S} {w w' : X.S → Q} (hw : PunctAdm E X P w)
    (hw' : PunctAdm E X P' w') (q : Q) {c : E} {R : ℝ}
    (hR : ball c R ⊆ (extChartAt 𝓘(ℝ, E) q).target)
    {K U : Set X.S} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hwU : ∀ y ∈ U, w y ∈ coordBall E q c R) (hwU' : ∀ y ∈ U, w' y ∈ coordBall E q c R)
    (heq : ∀ y ∉ K, w y = w' y) : hw.homologyClass = hw'.homologyClass := by
  classical
  refine homologyClass_ext fun θ => ?_
  rw [PunctAdm.homologyClass_apply, PunctAdm.homologyClass_apply]
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [funext fun y => heq y (notMem_empty y)]
  -- a cut-off equal to `1` near `K` and the punctures in `U`
  set K' : Set X.S := K ∪ {p | p ∈ P ∪ P' ∧ p ∈ U} with hK'
  have hK'c : IsClosed K' := hK.union
    ((P ∪ P').finite_toSet.subset fun p hp => hp.1).isClosed
  have hK'U : K' ⊆ U := by
    rintro y (hy | hy)
    · exact hKU hy
    · exact hy.2
  obtain ⟨χ, hχ, hχ1, hχU, hχ01⟩ := p1na_exists_cutoff X hK'c hU hK'U
  -- a smaller ball
  have hcpt : ∀ v : X.S → Q, Continuous v → (∀ y ∈ U, v y ∈ coordBall E q c R) →
      ∃ r, 0 ≤ r ∧ r < R ∧ ∀ y ∈ tsupport χ, ‖extChartAt 𝓘(ℝ, E) q (v y) - c‖ < r := by
    intro v hv hvU
    have hc : IsCompact (tsupport χ) := (isClosed_tsupport χ).isCompact
    have hne : (tsupport χ).Nonempty := ⟨x₀, subset_tsupport _ (by
      rw [mem_support, (hχ1 x₀ (Or.inl hx₀)).self_of_nhds]; exact one_ne_zero)⟩
    have hcont : ContinuousOn (fun y => ‖extChartAt 𝓘(ℝ, E) q (v y) - c‖) (tsupport χ) :=
      (((continuousOn_extChartAt q).comp hv.continuousOn fun y hy =>
        (hvU y (hχU hy)).1).sub continuousOn_const).norm
    obtain ⟨y₁, hy₁, hmax⟩ := hc.exists_isMaxOn hne hcont
    have h1 : ‖extChartAt 𝓘(ℝ, E) q (v y₁) - c‖ < R := by
      rw [← dist_eq_norm]; exact (hvU y₁ (hχU hy₁)).2
    refine ⟨(‖extChartAt 𝓘(ℝ, E) q (v y₁) - c‖ + R) / 2, ?_, by linarith, fun y hy => ?_⟩
    · have := norm_nonneg (extChartAt 𝓘(ℝ, E) q (v y₁) - c); linarith
    · have : ‖extChartAt 𝓘(ℝ, E) q (v y) - c‖ ≤ ‖extChartAt 𝓘(ℝ, E) q (v y₁) - c‖ := hmax hy
      linarith
  obtain ⟨r, hr0, hrR, hr⟩ := hcpt w hw.continuous hwU
  obtain ⟨r', hr0', hrR', hr'⟩ := hcpt w' hw'.continuous hwU'
  obtain ⟨A, hA⟩ := exists_local_primitive θ (R₁ := max r r') hR (le_max_of_le_left hr0)
    (max_lt hrR hrR')
  have hadm : ∀ {P₁ : Finset X.S} {v : X.S → Q}, P₁ ⊆ P ∪ P' → PunctAdm E X P₁ v →
      (∀ y ∈ U, v y ∈ coordBall E q c R) → X.AreaPAdm P₁ (p1naCut X q c χ v) := by
    intro P₁ v hP₁ hv hvU
    refine p1naCut_adm hχ hU hχU hv.continuous.continuousOn (fun y hy => (hvU y hy).1)
      (fun y _ hyP => hv.contMDiffAt y hyP) fun p hp => ?_
    by_cases hpU : p ∈ U
    · exact Or.inr ⟨hχ1 p (Or.inr ⟨hP₁ hp, hpU⟩), hv.decay_chart hp (hvU p hpU).1⟩
    · exact Or.inl fun h => hpU (hχU h)
  have hG := hadm Finset.subset_union_left hw hwU
  have hG' := hadm Finset.subset_union_right hw' hwU'
  have hread : ∀ {v : X.S → Q}, Continuous v → (∀ y ∈ U, v y ∈ coordBall E q c R) →
      (∀ y ∈ tsupport χ, ‖extChartAt 𝓘(ℝ, E) q (v y) - c‖ < max r r') → ∀ y ∈ K,
      pullTwo X θ.1 v y = X.areaHPull A (p1naCut X q c χ v) y := by
    intro v hv hvU hvr y hy
    have h1 := hχ1 y (Or.inl hy)
    have hyχ : y ∈ tsupport χ := subset_tsupport _ (by
      rw [mem_support, h1.self_of_nhds]; exact one_ne_zero)
    have he : p1naCut X q c χ v =ᶠ[𝓝 y] fun z => extChartAt 𝓘(ℝ, E) q (v z) :=
      p1naCut_eventuallyEq h1
    ext a b
    rw [pullTwo_chart θ.1 q hv.continuousAt (hvU y (hKU hy)).1]
    simp only [NodalSurface.areaHPull, NodalSurface.areaMD]
    rw [he.mfderiv_eq, he.self_of_nhds, hA _ (hvr y hyχ)]
    rfl
  have key : (fun y => pullTwo X θ.1 w y + X.areaHPull A (p1naCut X q c χ w') y) =
      fun y => pullTwo X θ.1 w' y + X.areaHPull A (p1naCut X q c χ w) y := by
    funext y
    by_cases hy : y ∈ K
    · rw [hread hw.continuous hwU (fun y hy => (hr y hy).trans_le (le_max_left _ _)) y hy,
        hread hw'.continuous hwU' (fun y hy => (hr' y hy).trans_le (le_max_right _ _)) y hy,
        add_comm]
    · have he : w =ᶠ[𝓝 y] w' := by
        filter_upwards [hK.isOpen_compl.mem_nhds hy] with z hz using heq z hz
      have he' : p1naCut X q c χ w' =ᶠ[𝓝 y] p1naCut X q c χ w := by
        filter_upwards [he] with z hz
        simp only [p1naCut, hz]
      rw [pullTwo_congr θ.1 he, NodalSurface.areaHPull_congr A he']
  have h := congrArg X.surfaceIntegral key
  rw [surfaceIntegral_add (hw.surfIntegrable θ) (surfIntegrable_areaHPull A hG'),
    surfaceIntegral_add (hw'.surfIntegrable θ) (surfIntegrable_areaHPull A hG),
    (NodalSurface.areaP_stokes A P hG).2, (NodalSurface.areaP_stokes A P' hG').2, add_zero,
    add_zero] at h
  exact h

/-! ## 3. Interpolation in a chart -/

/-- The point of parameter `t` on the segment from `q₁` to `q₂` in the chart at `q`. -/
def chartSegment (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] (q : Q) (t : ℝ) (q₁ q₂ : Q) : Q :=
  (extChartAt 𝓘(ℝ, E) q).symm (extChartAt 𝓘(ℝ, E) q q₁ +
    t • (extChartAt 𝓘(ℝ, E) q q₂ - extChartAt 𝓘(ℝ, E) q q₁))

section Segment

variable {q : Q} {c : E} {R : ℝ} (hR : ball c R ⊆ (extChartAt 𝓘(ℝ, E) q).target)
  {q₁ q₂ : Q} {t : ℝ}

include hR in
lemma chartSegment_mem (ht : t ∈ Icc (0 : ℝ) 1) (h₁ : q₁ ∈ coordBall E q c R)
    (h₂ : q₂ ∈ coordBall E q c R) : chartSegment E q t q₁ q₂ ∈ coordBall E q c R ∧
      extChartAt 𝓘(ℝ, E) q (chartSegment E q t q₁ q₂) = extChartAt 𝓘(ℝ, E) q q₁ +
        t • (extChartAt 𝓘(ℝ, E) q q₂ - extChartAt 𝓘(ℝ, E) q q₁) := by
  have hb : extChartAt 𝓘(ℝ, E) q q₁ + t • (extChartAt 𝓘(ℝ, E) q q₂ - extChartAt 𝓘(ℝ, E) q q₁) ∈
      ball c R := (convex_ball c R).add_smul_sub_mem h₁.2 h₂.2 ht
  have he := (extChartAt 𝓘(ℝ, E) q).right_inv (hR hb)
  refine ⟨⟨(extChartAt 𝓘(ℝ, E) q).map_target (hR hb), ?_⟩, he⟩
  rw [mem_preimage, chartSegment, he]
  exact hb

lemma chartSegment_zero (h₁ : q₁ ∈ (extChartAt 𝓘(ℝ, E) q).source) :
    chartSegment E q 0 q₁ q₂ = q₁ := by
  rw [chartSegment, zero_smul, add_zero, (extChartAt 𝓘(ℝ, E) q).left_inv h₁]

lemma chartSegment_one (h₂ : q₂ ∈ (extChartAt 𝓘(ℝ, E) q).source) :
    chartSegment E q 1 q₁ q₂ = q₂ := by
  rw [chartSegment, one_smul, add_sub_cancel, (extChartAt 𝓘(ℝ, E) q).left_inv h₂]

lemma chartSegment_self (h₁ : q₁ ∈ (extChartAt 𝓘(ℝ, E) q).source) :
    chartSegment E q t q₁ q₁ = q₁ := by
  rw [chartSegment, sub_self, smul_zero, add_zero, (extChartAt 𝓘(ℝ, E) q).left_inv h₁]

end Segment

open Classical in
/-- The interpolation of `w` and `w'` in the chart at `q` with the cut-off `ρ`: equal to `w` off the
support of `ρ` and to `w'` where `ρ = 1`. -/
def interpolate (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] (X : NodalSurface m) (q : Q) (ρ : X.S → ℝ)
    (w w' : X.S → Q) (y : X.S) : Q :=
  if y ∈ tsupport ρ then chartSegment E q (ρ y) (w y) (w' y) else w y

section Interpolate

variable {q : Q} {c : E} {R : ℝ} {ρ : X.S → ℝ} {w w' : X.S → Q}

lemma interpolate_of_notMem {y : X.S} (hy : y ∉ tsupport ρ) : interpolate E X q ρ w w' y = w y :=
  if_neg hy

lemma interpolate_eq {y : X.S} (hy : w y ∈ (extChartAt 𝓘(ℝ, E) q).source) :
    interpolate E X q ρ w w' y = chartSegment E q (ρ y) (w y) (w' y) := by
  by_cases h : y ∈ tsupport ρ
  · exact if_pos h
  · rw [interpolate_of_notMem h, image_eq_zero_of_notMem_tsupport h, chartSegment_zero hy]

/-- **The interpolation of admissible maps is admissible.** -/
theorem PunctAdm.interpolate (hR : ball c R ⊆ (extChartAt 𝓘(ℝ, E) q).target)
    (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ) (hρ01 : ∀ y, ρ y ∈ Icc (0 : ℝ) 1)
    (hw : PunctAdm E X P w) (hw' : PunctAdm E X P w')
    (h1 : ∀ y ∈ tsupport ρ, w y ∈ coordBall E q c R)
    (h2 : ∀ y ∈ tsupport ρ, w' y ∈ coordBall E q c R) :
    PunctAdm E X P (General.interpolate E X q ρ w w') := by
  set v := General.interpolate E X q ρ w w' with hv
  set U : Set X.S := w ⁻¹' coordBall E q c R ∩ w' ⁻¹' coordBall E q c R with hU
  have hUo : IsOpen U := ((isOpen_coordBall q c R).preimage hw.continuous).inter
    ((isOpen_coordBall q c R).preimage hw'.continuous)
  have hoff : ∀ y ∉ tsupport ρ, v =ᶠ[𝓝 y] w := fun y hy => by
    filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hy] with z hz
    exact interpolate_of_notMem hz
  -- the reading in the chart
  set V : X.S → E := fun y => extChartAt 𝓘(ℝ, E) q (w y) +
    ρ y • (extChartAt 𝓘(ℝ, E) q (w' y) - extChartAt 𝓘(ℝ, E) q (w y)) with hV
  have hvV : ∀ y ∈ U, v y = (extChartAt 𝓘(ℝ, E) q).symm (V y) := fun y hy =>
    interpolate_eq hy.1.1
  have hVv : ∀ y ∈ U, v y ∈ coordBall E q c R ∧ extChartAt 𝓘(ℝ, E) q (v y) = V y := fun y hy => by
    have := chartSegment_mem hR (hρ01 y) hy.1 hy.2
    rw [hvV y hy]; exact this
  have hVt : ∀ y ∈ U, V y ∈ (extChartAt 𝓘(ℝ, E) q).target := fun y hy => by
    rw [← (hVv y hy).2]; exact (extChartAt 𝓘(ℝ, E) q).map_source (hVv y hy).1.1
  have hread : ∀ {z : X.S → Q} {y : X.S}, z y ∈ coordBall E q c R →
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 z y →
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (fun y => extChartAt 𝓘(ℝ, E) q (z y)) y := fun hy hz =>
    (contMDiffAt_extChartAt' (n := 1) ((extChartAt_source 𝓘(ℝ, E) q) ▸ hy.1)).comp _ hz
  have hVc : ContinuousOn V U := by
    have h := (continuousOn_extChartAt (I := 𝓘(ℝ, E)) q)
    have a1 : ContinuousOn (fun y => extChartAt 𝓘(ℝ, E) q (w y)) U :=
      h.comp hw.continuous.continuousOn fun y hy => hy.1.1
    have a2 : ContinuousOn (fun y => extChartAt 𝓘(ℝ, E) q (w' y)) U :=
      h.comp hw'.continuous.continuousOn fun y hy => hy.2.1
    exact a1.add (hρ.continuous.continuousOn.smul (a2.sub a1))
  have hvc : Continuous v := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ tsupport ρ
    · have hyU : y ∈ U := ⟨h1 y hy, h2 y hy⟩
      have h3 : ContinuousAt (fun y => (extChartAt 𝓘(ℝ, E) q).symm (V y)) y :=
        ((continuousOn_extChartAt_symm q).continuousAt
          ((isOpen_extChartAt_target q).mem_nhds (hVt y hyU))).comp
          (hVc.continuousAt (hUo.mem_nhds hyU))
      refine h3.congr ?_
      filter_upwards [hUo.mem_nhds hyU] with z hz using (hvV z hz).symm
    · exact hw.continuous.continuousAt.congr (hoff y hy).symm
  refine ⟨hvc, fun y hyP => ?_, fun p hp => ?_⟩
  · by_cases hy : y ∈ tsupport ρ
    · have hyU : y ∈ U := ⟨h1 y hy, h2 y hy⟩
      have a1 := hread hyU.1 (hw.contMDiffAt y hyP)
      have a2 := hread hyU.2 (hw'.contMDiffAt y hyP)
      have hV1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 V y :=
        a1.add (((hρ y).of_le (by simp)).smul (a2.sub a1))
      have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (fun y => (extChartAt 𝓘(ℝ, E) q).symm (V y)) y :=
        ContMDiffAt.comp y (((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
          ((isOpen_extChartAt_target q).mem_nhds (hVt y hyU))).of_le (by simp)) hV1
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [hUo.mem_nhds hyU] with z hz using hvV z hz
    · exact (hw.contMDiffAt y hyP).congr_of_eventuallyEq (hoff y hy)
  · by_cases hy : p ∈ tsupport ρ
    · have hpU : p ∈ U := ⟨h1 p hy, h2 p hy⟩
      refine decay_change hvc.continuousAt (hVv p hpU).1.1 (mem_extChartAt_source (v p)) ?_
      have d1 := hw.decay_chart hp hpU.1.1
      have d2 := hw'.decay_chart hp hpU.2.1
      have d3 : AreaPDecayAt (ρ ∘ X.areaPt p) (extChartAt 𝓘(ℝ, E2) p p) :=
        areaPDecayAt_of_contDiffAt (NodalSurface.contDiffAt_comp_areaPt
          (NodalSurface.center_mem_target p) ((hρ _).of_le (by simp)))
      have hc : ∀ {z : X.S → Q}, Continuous z → z p ∈ (extChartAt 𝓘(ℝ, E) q).source →
          ContinuousAt ((fun y => extChartAt 𝓘(ℝ, E) q (z y)) ∘ X.areaPt p)
            (extChartAt 𝓘(ℝ, E2) p p) := by
        intro z hz hzp
        refine ContinuousAt.comp (g := fun y => extChartAt 𝓘(ℝ, E) q (z y)) ?_
          (NodalSurface.continuousAt_areaPt (NodalSurface.center_mem_target p))
        rw [NodalSurface.areaPt_center]
        exact (continuousAt_extChartAt' (I := 𝓘(ℝ, E)) hzp).comp hz.continuousAt
      have hρc : ContinuousAt (ρ ∘ X.areaPt p) (extChartAt 𝓘(ℝ, E2) p p) :=
        hρ.continuous.continuousAt.comp
          (NodalSurface.continuousAt_areaPt (NodalSurface.center_mem_target p))
      have hτ : ContDiff ℝ 1 fun z : ℝ × E × E => z.2.1 + z.1 • (z.2.2 - z.2.1) := by fun_prop
      refine (p1zf_decay_postcomp (areaPDecayAt_prodMk d3 (areaPDecayAt_prodMk d1 d2))
        (hρc.prodMk ((hc hw.continuous hpU.1.1).prodMk (hc hw'.continuous hpU.2.1)))
        hτ.contDiffAt).congr ?_
      filter_upwards [(tendsto_areaPt p).eventually (hUo.mem_nhds hpU)] with y hy
      exact (hVv _ hy).2.symm
    · refine decay_change (q₀ := w p) hvc.continuousAt ?_ (mem_extChartAt_source (v p))
        ((hw.decay p hp).congr ?_)
      · rw [(hoff p hy).self_of_nhds]; exact mem_extChartAt_source (w p)
      · filter_upwards [(tendsto_areaPt p).eventually (hoff p hy)] with y hy
        simp only [comp_apply, hy]

/-- The interpolation has the class of `w`. -/
theorem homologyClass_interpolate (hR : ball c R ⊆ (extChartAt 𝓘(ℝ, E) q).target)
    (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ) (hρ01 : ∀ y, ρ y ∈ Icc (0 : ℝ) 1)
    (hw : PunctAdm E X P w) (hw' : PunctAdm E X P w')
    (h1 : ∀ y ∈ tsupport ρ, w y ∈ coordBall E q c R)
    (h2 : ∀ y ∈ tsupport ρ, w' y ∈ coordBall E q c R) :
    (PunctAdm.interpolate hR hρ hρ01 hw hw' h1 h2).homologyClass = hw.homologyClass := by
  refine homologyClass_eq_of_chart _ hw q hR (isClosed_tsupport ρ)
    (((isOpen_coordBall q c R).preimage hw.continuous).inter
      ((isOpen_coordBall q c R).preimage hw'.continuous)) (fun y hy => ⟨h1 y hy, h2 y hy⟩)
    (fun y hy => ?_) (fun y hy => hy.1) fun y hy => interpolate_of_notMem hy
  rw [interpolate_eq hy.1.1]
  exact (chartSegment_mem hR (hρ01 y) hy.1 hy.2).1

end Interpolate

/-! ## 4. Local constancy -/

/-- **One step**: a neighbourhood of the graph of `(u, u)` on which the interpolation is defined and
stays in a given neighbourhood `𝒱`. -/
lemma exists_step {u : X.S → Q} (huc : Continuous u) {q : Q} {c : E} {R : ℝ}
    (hR : ball c R ⊆ (extChartAt 𝓘(ℝ, E) q).target) {ρ : X.S → ℝ}
    (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ) (hρ01 : ∀ y, ρ y ∈ Icc (0 : ℝ) 1)
    (hu : ∀ y ∈ tsupport ρ, u y ∈ coordBall E q c R) {𝒱 : Set (X.S × Q × Q)} (h𝒱 : IsOpen 𝒱)
    (hu𝒱 : ∀ x, (x, u x, u x) ∈ 𝒱) :
    ∃ 𝒱' : Set (X.S × Q × Q), IsOpen 𝒱' ∧ (∀ x, (x, u x, u x) ∈ 𝒱') ∧
      ∀ w w' : X.S → Q, (∀ x, (x, w x, w' x) ∈ 𝒱') →
        (∀ y ∈ tsupport ρ, w y ∈ coordBall E q c R ∧ w' y ∈ coordBall E q c R) ∧
        ∀ x, (x, interpolate E X q ρ w w' x, w' x) ∈ 𝒱 := by
  set D : Set (X.S × Q × Q) := {z | z.2.1 ∈ coordBall E q c R ∧ z.2.2 ∈ coordBall E q c R} with hD
  have hDo : IsOpen D := ((isOpen_coordBall q c R).preimage (by fun_prop)).inter
    ((isOpen_coordBall q c R).preimage (by fun_prop))
  set F : X.S × Q × Q → X.S × Q × Q := fun z =>
    (z.1, chartSegment E q (ρ z.1) z.2.1 z.2.2, z.2.2) with hF
  have hFc : ContinuousOn F D := by
    have h := (continuousOn_extChartAt (I := 𝓘(ℝ, E)) q)
    have a1 : ContinuousOn (fun z : X.S × Q × Q => extChartAt 𝓘(ℝ, E) q z.2.1) D :=
      h.comp (by fun_prop) fun z hz => hz.1.1
    have a2 : ContinuousOn (fun z : X.S × Q × Q => extChartAt 𝓘(ℝ, E) q z.2.2) D :=
      h.comp (by fun_prop) fun z hz => hz.2.1
    have a3 : ContinuousOn (fun z : X.S × Q × Q => ρ z.1) D :=
      (hρ.continuous.comp continuous_fst).continuousOn
    have a4 : ContinuousOn (fun z : X.S × Q × Q => chartSegment E q (ρ z.1) z.2.1 z.2.2) D := by
      refine (continuousOn_extChartAt_symm q).comp (a1.add (a3.smul (a2.sub a1))) fun z hz => ?_
      exact hR ((convex_ball c R).add_smul_sub_mem hz.1.2 hz.2.2 (hρ01 z.1))
    exact continuousOn_fst.prodMk (a4.prodMk (by fun_prop))
  refine ⟨{z | z ∈ 𝒱 ∧ z.1 ∉ tsupport ρ} ∪ (D ∩ F ⁻¹' 𝒱), ?_, fun x => ?_, fun w w' h => ?_⟩
  · exact (h𝒱.inter ((isClosed_tsupport ρ).isOpen_compl.preimage continuous_fst)).union
      (hFc.isOpen_inter_preimage hDo h𝒱)
  · by_cases hx : x ∈ tsupport ρ
    · refine Or.inr ⟨⟨hu x hx, hu x hx⟩, ?_⟩
      simp only [hF, mem_preimage, chartSegment_self (hu x hx).1]
      exact hu𝒱 x
    · exact Or.inl ⟨hu𝒱 x, hx⟩
  · refine ⟨fun y hy => ?_, fun x => ?_⟩
    · rcases h y with h' | h'
      · exact absurd hy h'.2
      · exact h'.1
    · rcases h x with h' | h'
      · rw [interpolate_of_notMem h'.2]; exact h'.1
      · rw [interpolate_eq h'.1.1.1]; exact h'.2

/-- **The class is locally constant in the `C⁰`-topology.**  For a continuous `u : S → Q` there is an
open neighbourhood `𝒱` of the graph of `(u, u)` such that any two admissible maps `w`, `w'` with
`(x, w(x), w'(x)) ∈ 𝒱` for all `x` have the same class. -/
theorem exists_nhd_homologyClass_eq {u : X.S → Q} (huc : Continuous u) :
    ∃ 𝒱 : Set (X.S × Q × Q), IsOpen 𝒱 ∧ (∀ x, (x, u x, u x) ∈ 𝒱) ∧
      ∀ (P : Finset X.S) (w w' : X.S → Q) (hw : PunctAdm E X P w) (hw' : PunctAdm E X P w'),
        (∀ x, (x, w x, w' x) ∈ 𝒱) → hw.homologyClass = hw'.homologyClass := by
  classical
  -- charts and cut-offs
  have hloc : ∀ x : X.S, ∃ (R : ℝ) (ρ : X.S → ℝ),
      ball (extChartAt 𝓘(ℝ, E) (u x) (u x)) R ⊆ (extChartAt 𝓘(ℝ, E) (u x)).target ∧
      ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ y, ρ y ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ z in 𝓝 x, ρ z = 1) ∧
      ∀ y ∈ tsupport ρ, u y ∈ coordBall E (u x) (extChartAt 𝓘(ℝ, E) (u x) (u x)) R := by
    intro x
    obtain ⟨R, hR, hRt⟩ := Metric.mem_nhds_iff.1
      (extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) (u x))
    obtain ⟨ρ, h1, h2, h3, h4⟩ := p1na_exists_cutoff X (isClosed_singleton (x := x))
      ((isOpen_coordBall (u x) (extChartAt 𝓘(ℝ, E) (u x) (u x)) R).preimage huc)
      (singleton_subset_iff.2 ⟨mem_extChartAt_source (u x), mem_ball_self hR⟩)
    exact ⟨R, ρ, hRt, h1, h4, h2 x rfl, fun y hy => h3 hy⟩
  choose R ρ hR hρ hρ01 hρ1 hρu using hloc
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover (fun x => {z | ρ x z = 1})
    fun x _ => hρ1 x
  -- induction over the charts
  have ind : ∀ (T' : Finset X.S) (𝒱 : Set (X.S × Q × Q)), IsOpen 𝒱 → (∀ x, (x, u x, u x) ∈ 𝒱) →
      ∃ 𝒱' : Set (X.S × Q × Q), IsOpen 𝒱' ∧ (∀ x, (x, u x, u x) ∈ 𝒱') ∧
        ∀ (P : Finset X.S) (w w' : X.S → Q) (hw : PunctAdm E X P w) (_ : PunctAdm E X P w'),
          (∀ x, (x, w x, w' x) ∈ 𝒱') → ∃ (v : X.S → Q) (hv : PunctAdm E X P v),
            (∀ x, (x, v x, w' x) ∈ 𝒱) ∧ hv.homologyClass = hw.homologyClass ∧
            ∀ k ∈ T', ∀ y, ρ k y = 1 → v y = w' y := by
    intro T'
    induction T' using Finset.induction_on with
    | empty =>
      exact fun 𝒱 h𝒱 hu𝒱 => ⟨𝒱, h𝒱, hu𝒱, fun P w w' hw _ h => ⟨w, hw, h, rfl, by simp⟩⟩
    | insert a T' ha ih =>
      intro 𝒱 h𝒱 hu𝒱
      obtain ⟨𝒱₁, h1, hu1, hstep⟩ := exists_step huc (hR a) (hρ a) (hρ01 a) (hρu a) h𝒱 hu𝒱
      obtain ⟨𝒱₂, h2, hu2, hind⟩ := ih 𝒱₁ h1 hu1
      refine ⟨𝒱₂, h2, hu2, fun P w w' hw hw' h => ?_⟩
      obtain ⟨v, hv, hv1, hvc, hve⟩ := hind P w w' hw hw' h
      obtain ⟨hs1, hs2⟩ := hstep v w' hv1
      refine ⟨_, PunctAdm.interpolate (hR a) (hρ a) (hρ01 a) hv hw' (fun y hy => (hs1 y hy).1)
        fun y hy => (hs1 y hy).2, hs2, (homologyClass_interpolate (hR a) (hρ a) (hρ01 a) hv hw'
          (fun y hy => (hs1 y hy).1) fun y hy => (hs1 y hy).2).trans hvc, fun k hk y hy => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · have hyt : y ∈ tsupport (ρ k) := subset_tsupport _ (by
          rw [mem_support, hy]; exact one_ne_zero)
        rw [interpolate_eq (hs1 y hyt).1.1, hy, chartSegment_one (hs1 y hyt).2.1]
      · have he := hve k hk y hy
        by_cases hyt : y ∈ tsupport (ρ a)
        · rw [interpolate_eq (hs1 y hyt).1.1, he, chartSegment_self (hs1 y hyt).2.1]
        · rw [interpolate_of_notMem hyt, he]
  obtain ⟨𝒱, h𝒱, hu𝒱, h⟩ := ind T univ isOpen_univ fun _ => mem_univ _
  refine ⟨𝒱, h𝒱, hu𝒱, fun P w w' hw hw' hww => ?_⟩
  obtain ⟨v, hv, -, hvc, hve⟩ := h P w w' hw hw' hww
  have : v = w' := by
    funext y
    obtain ⟨k, hk, hy⟩ := mem_iUnion₂.1 (hT (mem_univ y))
    exact hve k hk y hy
  subst this
  exact hvc.symm

/-- **Local constancy in `C(S, Q)`** with the compact-open topology: admissible maps near a given
continuous map have the same class. -/
theorem eventually_homologyClass_eq (u : C(X.S, Q)) :
    ∀ᶠ p : C(X.S, Q) × C(X.S, Q) in 𝓝 (u, u), ∀ (P : Finset X.S) (hw : PunctAdm E X P p.1)
      (hw' : PunctAdm E X P p.2), hw.homologyClass = hw'.homologyClass := by
  obtain ⟨𝒱, h𝒱, hu𝒱, h⟩ := exists_nhd_homologyClass_eq (E := E) u.continuous
  have hc : Continuous fun p : C(X.S, Q) × C(X.S, Q) =>
      (ContinuousMap.id X.S).prodMk (p.1.prodMk p.2) :=
    ContinuousMap.continuous_of_continuous_uncurry _ <| continuous_snd.prodMk
      (((continuous_fst.comp continuous_fst).eval continuous_snd).prodMk
        ((continuous_snd.comp continuous_fst).eval continuous_snd))
  have ho := (ContinuousMap.isOpen_setOf_mapsTo (isCompact_univ (X := X.S)) h𝒱).preimage hc
  filter_upwards [ho.mem_nhds (show (u, u) ∈ _ from fun x _ => hu𝒱 x)] with p hp P hw hw'
  exact h P p.1 p.2 hw hw' fun x => hp (mem_univ x)

/-- **Constancy along homotopies**: `H : [0, 1] × S → Q` continuous with every `H(t, ·)` admissible;
nothing is asked of the dependence on `t` besides continuity.  With `H(t, ·) = ex_u(tη)` this gives
`[ex_u(η)] = [u]`. -/
theorem homologyClass_eq_of_homotopy {H : unitInterval → X.S → Q}
    (hH : Continuous fun p : unitInterval × X.S => H p.1 p.2) (hP : ∀ t, PunctAdm E X P (H t))
    (s t : unitInterval) : (hP s).homologyClass = (hP t).homologyClass := by
  have hlc : IsLocallyConstant fun t => (hP t).homologyClass := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
    let F : C(unitInterval, C(X.S, Q)) := (⟨fun p => H p.1 p.2, hH⟩ : C(unitInterval × X.S, Q)).curry
    have h := eventually_homologyClass_eq (E := E) (F t₀)
    have hF : Tendsto (fun t => (F t, F t₀)) (𝓝 t₀) (𝓝 (F t₀, F t₀)) :=
      F.continuous.continuousAt.prodMk_nhds tendsto_const_nhds
    filter_upwards [hF.eventually h] with t ht
    exact ht P (hP t) (hP t₀)
  exact hlc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ s) (mem_univ t)

end GWMemoir.General
