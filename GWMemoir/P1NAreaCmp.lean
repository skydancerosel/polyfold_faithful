import GWMemoir.NodeQHStokes

/-!
# The area of a map which lies in one chart of the target near finitely many punctures

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.4 (p. 4):
the area `∫_C u*ω` of a map `u : S → Q` on a domain component `C`.  Let `w, ŵ : S → Q` agree on
`C` off a closed set `K`, and let `U ⊇ K` be an open set which both maps send into a ball
`φ_q⁻¹(B(c, R))` of one chart `φ_q` of `Q`.  If `ŵ` is `C¹` on `C` and `w` is continuous on `U`,
`C¹` on `U` off a finite set `P ⊂ U`, and its chart reading `φ_q ∘ w` decays at the points of `P`
(`AreaPDecayAt`; this contains the class `(3, δ₀)` at a nodal point), then

  `∫_C w*ω = ∫_C ŵ*ω`.

On the ball `ω = dλ` (`nodeQH_prim`).  With a cut-off `θ` (`1` near `K ∪ P`, supported in
`U ∩ C`) the maps `G = c + θ (φ_q ∘ w - c)` and `Ĝ = c + θ (φ_q ∘ ŵ - c)` are globally defined
with values in the ball, they agree off `K`, and `w*ω - ŵ*ω = G*dλ - Ĝ*dλ` on `C`.  Stokes with
punctures (`NodalSurface.areaP_stokes`) gives `∫ G*dλ = 0 = ∫ Ĝ*dλ`.

* `p1naPull`: the field `u*ω`; `p1na_area_eq`: the area is the integral of its restriction to
  the component.
* `p1na_pull_chart`: `u*ω` read in a chart of `Q`, at a point of continuity.
* `p1na_exists_cutoff`: a smooth `θ` with `θ = 1` near `K` and support in `O`.
* `p1naCut`: the cut reading `c + θ (φ_q ∘ u - c)`; `p1naCut_adm`: it is of the class
  `AreaPAdm`.
* `p1na_continuousOn_dens`, **`p1na_integrableOn_dens`**: the chart densities of `ρ 1_C u*ω` are
  continuous and integrable for `u` of class `C¹` on `C`.
* **`p1na_area_eq_of_chart`**: the comparison `∫_C w*ω = ∫_C ŵ*ω`.
* **`p1na_area_eq_zero_of_chart`**: a map of class `AreaPAdm` read in one chart has area `0` on
  every component (`nodeQH_area_eq_zero`).

The hypotheses of `p1na_area_eq_of_chart` hold with `K = U = ∅`, `P = ∅` and `ŵ = w` for every
`w` which is `C¹` on `C` (`p1na_area_eq_of_chart_self`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

variable {m : ℕ} (X : NodalSurface m)

/-! ## 1. The pull-back field and its chart reading -/

/-- The pull-back `u*ω = ω(u)(du ·, du ·)` of a symplectic form on `Q`. -/
def p1naPull (om : SymplecticForm E Q) (u : X.S → Q) (y : X.S) : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  (om.form (u y)).bilinearComp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y)

/-- The area on the component through `x` is the integral of `1_C u*ω`. -/
lemma p1na_area_eq (om : SymplecticForm E Q) (u : X.S → Q) (x : X.S) :
    X.area om u x =
      X.surfaceIntegral ((connectedComponent x).indicator (p1naPull X om u)) := rfl

lemma p1naPull_congr (om : SymplecticForm E Q) {u v : X.S → Q} {y : X.S} (h : u =ᶠ[𝓝 y] v) :
    p1naPull X om u y = p1naPull X om v y := by
  simp only [p1naPull, h.mfderiv_eq, h.eq_of_nhds]

/-- **`u*ω` in a chart of `Q`**: at a point of continuity `y` with `u(y)` in the source of
`φ_q`, `u*ω = (φ_q ∘ u)*ω_q`, `ω_q = inChart ω q`. -/
lemma p1na_pull_chart (om : SymplecticForm E Q) (q : Q) {u : X.S → Q} {y : X.S}
    (hc : ContinuousAt u y) (hs : u y ∈ (extChartAt 𝓘(ℝ, E) q).source) :
    p1naPull X om u y = (inChart om.form q (extChartAt 𝓘(ℝ, E) q (u y))).bilinearComp
      (X.areaMD (fun z => extChartAt 𝓘(ℝ, E) q (u z)) y)
      (X.areaMD (fun z => extChartAt 𝓘(ℝ, E) q (u z)) y) := by
  set V : X.S → E := fun z => extChartAt 𝓘(ℝ, E) q (u z) with hVdef
  have hVt : V y ∈ (extChartAt 𝓘(ℝ, E) q).target := (extChartAt 𝓘(ℝ, E) q).map_source hs
  have hloc : u =ᶠ[𝓝 y] fun z => (extChartAt 𝓘(ℝ, E) q).symm (V z) := by
    filter_upwards [hc.preimage_mem_nhds ((isOpen_extChartAt_source q).mem_nhds hs)] with z hz
    exact ((extChartAt 𝓘(ℝ, E) q).left_inv hz).symm
  have hu : (extChartAt 𝓘(ℝ, E) q).symm (V y) = u y := (extChartAt 𝓘(ℝ, E) q).left_inv hs
  have hsd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q).symm (V y) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hVt)).mdifferentiableAt (by simp)
  have hform : om.form (u y) = om.form ((extChartAt 𝓘(ℝ, E) q).symm (V y)) := by rw [hu]
  unfold p1naPull
  rw [hloc.mfderiv_eq, hform]
  by_cases hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) V y
  · have hcomp : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun z => (extChartAt 𝓘(ℝ, E) q).symm (V z)) y =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q).symm (V y)).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) V y) :=
      mfderiv_comp (I' := 𝓘(ℝ, E)) y hsd hd
    rw [hcomp, nodeQH_mfderiv_symm q hVt]
    ext a b
    rfl
  · have hd' : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E)
        (fun z => (extChartAt 𝓘(ℝ, E) q).symm (V z)) y := by
      intro h
      apply hd
      have he : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q)
          ((extChartAt 𝓘(ℝ, E) q).symm (V y)) :=
        mdifferentiableAt_extChartAt
          ((extChartAt_source 𝓘(ℝ, E) q) ▸ (extChartAt 𝓘(ℝ, E) q).map_target hVt)
      refine (he.comp y h).congr_of_eventuallyEq ?_
      filter_upwards [hloc] with z hz
      change V z = extChartAt 𝓘(ℝ, E) q ((extChartAt 𝓘(ℝ, E) q).symm (V z))
      rw [← hz]
    simp only [NodalSurface.areaMD]
    rw [mfderiv_zero_of_not_mdifferentiableAt hd, mfderiv_zero_of_not_mdifferentiableAt hd']
    ext a b
    change (om.form _) ((0 : E2 →L[ℝ] E) a) ((0 : E2 →L[ℝ] E) b) =
      (inChart om.form q (V y)) ((0 : E2 →L[ℝ] E) a) ((0 : E2 →L[ℝ] E) b)
    simp

/-! ## 2. A cut-off on the surface -/

/-- **A cut-off**: for `K` closed inside the open set `O` there is a smooth `θ : S → [0, 1]`
with `θ = 1` near `K` and support in `O`. -/
lemma p1na_exists_cutoff {K O : Set X.S} (hK : IsClosed K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ θ : X.S → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ θ ∧ (∀ y ∈ K, ∀ᶠ z in 𝓝 y, θ z = 1) ∧
      tsupport θ ⊆ O ∧ ∀ y, θ y ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨f, h0, h1, hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ, E2)
    hO.isClosed_compl hK (disjoint_compl_left_iff_subset.2 hKO)
  refine ⟨f, f.contMDiff, fun y hy => ?_, fun y hy => ?_, hf⟩
  · exact (h1.filter_mono (nhds_le_nhdsSet hy))
  · by_contra hyO
    have h := h0.filter_mono (nhds_le_nhdsSet (show y ∈ Oᶜ from hyO))
    exact (notMem_tsupport_iff_eventuallyEq.2 h) hy

/-! ## 3. The cut reading -/

/-- The cut reading `c + θ (φ_q ∘ u - c)` of `u` in the chart at `q`. -/
def p1naCut (q : Q) (c : E) (θ : X.S → ℝ) (u : X.S → Q) (y : X.S) : E :=
  c + θ y • (extChartAt 𝓘(ℝ, E) q (u y) - c)

section Cut

variable {X}
variable {q : Q} {c : E} {R : ℝ} {θ : X.S → ℝ} {u : X.S → Q} {O : Set X.S}

lemma p1naCut_eventuallyEq_const {y : X.S} (hy : y ∉ tsupport θ) :
    p1naCut X q c θ u =ᶠ[𝓝 y] fun _ => c := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
  simp only [p1naCut]
  rw [hz]
  simp

lemma p1naCut_eventuallyEq {y : X.S} (hy : ∀ᶠ z in 𝓝 y, θ z = 1) :
    p1naCut X q c θ u =ᶠ[𝓝 y] fun z => extChartAt 𝓘(ℝ, E) q (u z) := by
  filter_upwards [hy] with z hz
  simp only [p1naCut]
  rw [hz, one_smul, add_sub_cancel]

lemma p1naCut_contMDiffAt (hθ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ θ) {y : X.S}
    (hs : u y ∈ (extChartAt 𝓘(ℝ, E) q).source)
    (hu : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (p1naCut X q c θ u) y := by
  have hV : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (fun z => extChartAt 𝓘(ℝ, E) q (u z)) y :=
    (contMDiffAt_extChartAt' (n := 1) ((extChartAt_source 𝓘(ℝ, E) q) ▸ hs)).comp y hu
  exact contMDiffAt_const.add (((hθ.of_le (by simp)).contMDiffAt).smul
    (hV.sub contMDiffAt_const))

lemma p1naCut_continuousAt (hθ : Continuous θ) {y : X.S}
    (hs : u y ∈ (extChartAt 𝓘(ℝ, E) q).source) (hu : ContinuousAt u y) :
    ContinuousAt (p1naCut X q c θ u) y := by
  have hV : ContinuousAt (fun z => extChartAt 𝓘(ℝ, E) q (u z)) y :=
    ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E) q) (continuousAt_extChartAt' hs) hu
  exact continuousAt_const.add (hθ.continuousAt.smul (hV.sub continuousAt_const))

/-- The cut reading of a map which is continuous on an open `O ⊇ supp θ` and maps `O` into the
source of `φ_q` is continuous. -/
lemma p1naCut_continuous (hθ : Continuous θ) (hO : IsOpen O) (hθO : tsupport θ ⊆ O)
    (huc : ContinuousOn u O) (hus : ∀ y ∈ O, u y ∈ (extChartAt 𝓘(ℝ, E) q).source) :
    Continuous (p1naCut X q c θ u) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ tsupport θ
  · exact p1naCut_continuousAt hθ (hus y (hθO hy)) (huc.continuousAt (hO.mem_nhds (hθO hy)))
  · exact continuousAt_const.congr (p1naCut_eventuallyEq_const hy).symm

/-- **A uniform radius**: the cut reading takes its values in a closed ball `B̄(c, R₀)`,
`R₀ < R`, if `φ_q ∘ u` maps `O ⊇ supp θ` into `B(c, R)`. -/
lemma p1naCut_bound (hR : 0 < R) (hθ01 : ∀ y, θ y ∈ Icc (0 : ℝ) 1)
    (hO : IsOpen O) (hθO : tsupport θ ⊆ O) (huc : ContinuousOn u O)
    (hus : ∀ y ∈ O, u y ∈ (extChartAt 𝓘(ℝ, E) q).source)
    (hub : ∀ y ∈ O, extChartAt 𝓘(ℝ, E) q (u y) ∈ ball c R) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ R₀ < R ∧ ∀ y, ‖p1naCut X q c θ u y - c‖ ≤ R₀ := by
  have hcut : ∀ y, p1naCut X q c θ u y - c = θ y • (extChartAt 𝓘(ℝ, E) q (u y) - c) := fun y => by
    simp [p1naCut]
  have hoff : ∀ y ∉ tsupport θ, ‖p1naCut X q c θ u y - c‖ = 0 := fun y hy => by
    rw [hcut, image_eq_zero_of_notMem_tsupport hy, zero_smul, norm_zero]
  rcases (tsupport θ).eq_empty_or_nonempty with he | hne
  · exact ⟨0, le_rfl, hR, fun y => (hoff y (by rw [he]; exact notMem_empty y)).le⟩
  · have hcK : IsCompact (tsupport θ) := (isClosed_tsupport θ).isCompact
    have hcont : ContinuousOn (fun y => ‖extChartAt 𝓘(ℝ, E) q (u y) - c‖) (tsupport θ) := by
      intro y hy
      have hV : ContinuousAt (fun z => extChartAt 𝓘(ℝ, E) q (u z)) y :=
        ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E) q) (continuousAt_extChartAt' (hus y (hθO hy)))
          (huc.continuousAt (hO.mem_nhds (hθO hy)))
      exact (hV.sub continuousAt_const).norm.continuousWithinAt
    obtain ⟨y₀, hy₀, hmax⟩ := hcK.exists_isMaxOn hne hcont
    refine ⟨‖extChartAt 𝓘(ℝ, E) q (u y₀) - c‖, norm_nonneg _, ?_, fun y => ?_⟩
    · rw [← dist_eq_norm]; exact hub y₀ (hθO hy₀)
    · by_cases hy : y ∈ tsupport θ
      · rw [hcut, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hθ01 y).1]
        calc θ y * ‖extChartAt 𝓘(ℝ, E) q (u y) - c‖
            ≤ 1 * ‖extChartAt 𝓘(ℝ, E) q (u y) - c‖ :=
              mul_le_mul_of_nonneg_right (hθ01 y).2 (norm_nonneg _)
          _ = ‖extChartAt 𝓘(ℝ, E) q (u y) - c‖ := one_mul _
          _ ≤ _ := hmax hy
      · rw [hoff y hy]; exact norm_nonneg _

/-- **The cut reading is of the class of Stokes with punctures**, if `u` is continuous on
`O ⊇ supp θ`, `C¹` on `O` off `P`, and at each `p ∈ P` either `θ = 0` near `p`, or `θ = 1` near
`p` and `φ_q ∘ u` decays at `p`. -/
lemma p1naCut_adm (hθ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ θ) (hO : IsOpen O)
    (hθO : tsupport θ ⊆ O) (huc : ContinuousOn u O)
    (hus : ∀ y ∈ O, u y ∈ (extChartAt 𝓘(ℝ, E) q).source) {P : Finset X.S}
    (hu1 : ∀ y ∈ O, y ∉ P → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y)
    (hP : ∀ p ∈ P, p ∉ tsupport θ ∨ ((∀ᶠ z in 𝓝 p, θ z = 1) ∧
      AreaPDecayAt ((fun z => extChartAt 𝓘(ℝ, E) q (u z)) ∘ X.areaPt p)
        (extChartAt 𝓘(ℝ, E2) p p))) :
    X.AreaPAdm P (p1naCut X q c θ u) := by
  refine ⟨p1naCut_continuous hθ.continuous hO hθO huc hus, fun y hy => ?_, fun p hp => ?_⟩
  · by_cases hyθ : y ∈ tsupport θ
    · exact p1naCut_contMDiffAt hθ (hus y (hθO hyθ)) (hu1 y (hθO hyθ) hy)
    · exact contMDiffAt_const.congr_of_eventuallyEq (p1naCut_eventuallyEq_const hyθ)
  · have h2 : Tendsto (X.areaPt p) (𝓝 (extChartAt 𝓘(ℝ, E2) p p)) (𝓝 p) := by
      have := NodalSurface.continuousAt_areaPt (X := X) (NodalSurface.center_mem_target p)
      rwa [ContinuousAt, NodalSurface.areaPt_center] at this
    rcases hP p hp with h | ⟨h1, hd⟩
    · exact (areaPDecayAt_const c _).congr ((p1naCut_eventuallyEq_const h).comp_tendsto h2).symm
    · exact hd.congr ((p1naCut_eventuallyEq h1).comp_tendsto h2).symm

end Cut

/-! ## 4. Integrable chart densities for maps of class `C¹` on a component -/

/-- **The chart densities of `ρ 1_C u*ω` are continuous** for `u` of class `C¹` on the open and
closed set `C` and `ρ` continuous. -/
lemma p1na_continuousOn_dens (om : SymplecticForm E Q) {u : X.S → Q} {C : Set X.S}
    (hCo : IsOpen C) (hCc : IsClosed C)
    (hu : ∀ y ∈ C, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y) (i : X.S) {ρ : X.S → ℝ}
    (hρ : Continuous ρ) :
    ContinuousOn (X.areaDens i fun z => ρ z • C.indicator (p1naPull X om u) z)
      (extChartAt 𝓘(ℝ, E2) i).target := by
  classical
  have hUo := isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) (M := X.S) i
  intro y₀ hy₀
  refine ContinuousAt.continuousWithinAt ?_
  have hpt : ContinuousAt (X.areaPt i) y₀ := NodalSurface.continuousAt_areaPt hy₀
  by_cases hz₀ : X.areaPt i y₀ ∈ C
  · set q := u (X.areaPt i y₀) with hq
    have huC : ContinuousOn u C := fun y hy => (hu y hy).continuousAt.continuousWithinAt
    set N : Set X.S := C ∩ u ⁻¹' (extChartAt 𝓘(ℝ, E) q).source with hN
    have hNo : IsOpen N := huC.isOpen_inter_preimage hCo (isOpen_extChartAt_source q)
    set W : Set E2 := (extChartAt 𝓘(ℝ, E2) i).target ∩ X.areaPt i ⁻¹' N with hW
    have hWo : IsOpen W :=
      (continuousOn_extChartAt_symm i).isOpen_inter_preimage hUo hNo
    have hy₀W : y₀ ∈ W := ⟨hy₀, hz₀, mem_extChartAt_source (I := 𝓘(ℝ, E)) q⟩
    set V : X.S → E := fun z => extChartAt 𝓘(ℝ, E) q (u z) with hV
    have hV1 : ∀ z ∈ N, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 V z := fun z hz =>
      (contMDiffAt_extChartAt' (n := 1) ((extChartAt_source 𝓘(ℝ, E) q) ▸ hz.2)).comp z
        (hu z hz.1)
    have hVW : ContDiffOn ℝ 1 (V ∘ X.areaPt i) W := by
      refine contMDiffOn_iff_contDiffOn.1 fun y hy => ?_
      have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (X.areaPt i) y :=
        ((contMDiffOn_extChartAt_symm (n := ∞) i).contMDiffAt (hUo.mem_nhds hy.1)).of_le
          (by simp)
      exact ((hV1 _ hy.2).comp y h1).contMDiffWithinAt
    have hF4 := hVW.continuousOn_fderiv_of_isOpen hWo le_rfl
    have hFa : ∀ a : Fin 2, ContinuousOn (fun y => fderiv ℝ (V ∘ X.areaPt i) y (areaE a)) W :=
      fun a => hF4.clm_apply continuousOn_const
    have hΩ : ContinuousOn (fun y => inChart om.form q ((V ∘ X.areaPt i) y)) W :=
      (om.smooth q).continuousOn.comp hVW.continuousOn fun y hy =>
        (extChartAt 𝓘(ℝ, E) q).map_source hy.2.2
    have hρc : ContinuousOn (fun y => ρ (X.areaPt i y)) W :=
      (hρ.comp_continuousOn (continuousOn_extChartAt_symm i)).mono inter_subset_left
    have hexpr : ContinuousOn (fun y => X.areaSgn i y * (ρ (X.areaPt i y) *
        inChart om.form q ((V ∘ X.areaPt i) y) (fderiv ℝ (V ∘ X.areaPt i) y (areaE 0))
          (fderiv ℝ (V ∘ X.areaPt i) y (areaE 1)))) W :=
      ((NodalSurface.continuousOn_areaSgn i).mono inter_subset_left).mul
        (hρc.mul ((hΩ.clm_apply (hFa 0)).clm_apply (hFa 1)))
    refine (hexpr.congr fun y hy => ?_).continuousAt (hWo.mem_nhds hy₀W)
    have hzN := hy.2
    have hpull := p1na_pull_chart X om q (hu _ hzN.1).continuousAt hzN.2
    have hVd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) V (X.areaPt i y) :=
      (hV1 _ hzN).mdifferentiableAt one_ne_zero
    simp only [NodalSurface.areaDens, indicator_of_mem hzN.1, hpull,
      _root_.smul_apply, ContinuousLinearMap.bilinearComp_apply, smul_eq_mul]
    rw [NodalSurface.fderiv_comp_areaPt hy.1 hVd, NodalSurface.fderiv_comp_areaPt hy.1 hVd]
    rfl
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hpt.preimage_mem_nhds (hCc.isOpen_compl.mem_nhds hz₀)] with y hy
    simp [NodalSurface.areaDens, indicator_of_notMem (show X.areaPt i y ∉ C from hy)]

/-- **The chart densities of `ρ 1_C u*ω` are integrable** for `u` of class `C¹` on the open and
closed set `C` and `ρ` continuous with support in the chart at `i`. -/
lemma p1na_integrableOn_dens (om : SymplecticForm E Q) {u : X.S → Q} {C : Set X.S}
    (hCo : IsOpen C) (hCc : IsClosed C)
    (hu : ∀ y ∈ C, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y) (i : X.S) {ρ : X.S → ℝ}
    (hρ : Continuous ρ) (hsupp : tsupport ρ ⊆ (extChartAt 𝓘(ℝ, E2) i).source) :
    IntegrableOn (X.areaDens i fun z => ρ z • C.indicator (p1naPull X om u) z)
      (extChartAt 𝓘(ℝ, E2) i).target :=
  NodalSurface.integrableOn_target (p1na_continuousOn_dens X om hCo hCc hu i hρ)
    (isClosed_tsupport ρ).isCompact hsupp fun y _ hyK => by
      simp [NodalSurface.areaDens, image_eq_zero_of_notMem_tsupport hyK]

/-! ## 5. The comparison -/

/-- Two maps which agree on the component through `x` have the same area there. -/
lemma p1na_area_congr (om : SymplecticForm E Q) {w w' : X.S → Q} (x : X.S)
    (h : ∀ y ∈ connectedComponent x, w y = w' y) : X.area om w x = X.area om w' x := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  rw [p1na_area_eq, p1na_area_eq]
  congr 1
  funext y
  by_cases hy : y ∈ connectedComponent x
  · rw [indicator_of_mem hy, indicator_of_mem hy]
    refine p1naPull_congr X om ?_
    filter_upwards [isOpen_connectedComponent.mem_nhds hy] with z hz using h z hz
  · rw [indicator_of_notMem hy, indicator_of_notMem hy]

/-- The surface integral as a finite sum over the charts of a partition of unity: outside a
finite set of indices all chart integrals vanish. -/
lemma p1na_surfaceIntegral_eq_sum :
    ∃ (ρ : SmoothPartitionOfUnity X.S 𝓘(ℝ, E2) X.S univ) (s : Finset X.S),
      (∀ i, tsupport (ρ i) ⊆ (extChartAt 𝓘(ℝ, E2) i).source) ∧
      (∀ z, ∑ i ∈ s, ρ i z = 1) ∧
      ∀ σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ,
        X.surfaceIntegral σ = ∑ i ∈ s, X.chartIntegral i fun y => ρ i y • σ y := by
  classical
  set ρ := (SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ, E2) X.S).choose
    with hρ
  have hQ := (SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ, E2) X.S).choose_spec
  have hfin := ρ.locallyFinite.finite_nonempty_of_compact
  set s := hfin.toFinset with hs
  have hz : ∀ i ∉ s, ∀ z, ρ i z = 0 := by
    intro i hi z
    by_contra h
    exact hi (hfin.mem_toFinset.2 ⟨z, h⟩)
  refine ⟨ρ, s, fun i => ?_, fun z => ?_, fun σ => ?_⟩
  · rw [extChartAt_source]; exact hQ i
  · rw [← ρ.sum_eq_one (mem_univ z)]
    refine (finsum_eq_sum_of_support_subset _ ?_).symm
    intro i hi
    exact hfin.mem_toFinset.2 ⟨z, hi⟩
  · change (∑ᶠ i : X.S, X.chartIntegral i fun y => ρ i y • σ y) = _
    refine finsum_eq_sum_of_support_subset _ ?_
    intro i hi
    by_contra h
    apply hi
    have : (fun y => ρ i y • σ y) = fun _ => 0 := by
      funext y; simp [hz i h y]
    simp only [this, NodalSurface.chartIntegral_zero]

/-- **The comparison of areas.**  Let `w, ŵ : S → Q` agree on the component `C` through `x` off
a closed set `K`, and let `U ⊇ K` be open with `φ_q ∘ w` and `φ_q ∘ ŵ` defined on `U` with values
in a ball `B(c, R)` inside the target of the chart `φ_q`.  If `ŵ` is `C¹` on `C` and `w` is
continuous on `U`, `C¹` on `U` off a finite set `P ⊂ U` and `φ_q ∘ w` decays at the points of
`P`, then `∫_C w*ω = ∫_C ŵ*ω`. -/
theorem p1na_area_eq_of_chart (om : SymplecticForm E Q) (q : Q) {c : E} {R : ℝ}
    (hR : ball c R ⊆ (extChartAt 𝓘(ℝ, E) q).target) {w w' : X.S → Q} (x : X.S)
    {K U : Set X.S} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    {P : Finset X.S} (hPU : ∀ p ∈ P, p ∈ U)
    (hwc : ContinuousOn w U)
    (hw1 : ∀ y ∈ U, y ∉ P → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 w y)
    (hwP : ∀ p ∈ P, AreaPDecayAt ((fun z => extChartAt 𝓘(ℝ, E) q (w z)) ∘ X.areaPt p)
      (extChartAt 𝓘(ℝ, E2) p p))
    (hws : ∀ y ∈ U, w y ∈ (extChartAt 𝓘(ℝ, E) q).source)
    (hwb : ∀ y ∈ U, extChartAt 𝓘(ℝ, E) q (w y) ∈ ball c R)
    (hw'1 : ∀ y ∈ connectedComponent x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 w' y)
    (hw's : ∀ y ∈ U, w' y ∈ (extChartAt 𝓘(ℝ, E) q).source)
    (hw'b : ∀ y ∈ U, extChartAt 𝓘(ℝ, E) q (w' y) ∈ ball c R)
    (heq : ∀ y ∈ connectedComponent x, y ∉ K → w y = w' y) :
    X.area om w x = X.area om w' x := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  set C := connectedComponent x with hC
  have hCo : IsOpen C := isOpen_connectedComponent
  have hCc : IsClosed C := isClosed_connectedComponent
  -- the case of an empty ball
  rcases le_or_gt R 0 with hR0 | hRpos
  · have hUe : ∀ y, y ∉ U := fun y hy => by
      have := hwb y hy
      rw [ball_eq_empty.2 hR0] at this
      exact this
    exact p1na_area_congr X om x fun y hy => heq y hy fun hyK => hUe y (hKU hyK)
  set O : Set X.S := U ∩ C with hOdef
  have hO : IsOpen O := hU.inter hCo
  set K' : Set X.S := (K ∪ (P : Set X.S)) ∩ C with hK'def
  have hK' : IsClosed K' := (hK.union P.finite_toSet.isClosed).inter hCc
  have hK'O : K' ⊆ O := by
    rintro y ⟨hy | hy, hyC⟩
    · exact ⟨hKU hy, hyC⟩
    · exact ⟨hPU y hy, hyC⟩
  obtain ⟨θ, hθ, hθ1, hθO, hθ01⟩ := p1na_exists_cutoff X hK' hO hK'O
  have hθz : ∀ z ∉ O, θ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hθO h)
  set G : X.S → E := p1naCut X q c θ w with hG
  set G' : X.S → E := p1naCut X q c θ w' with hG'
  have hw'c : ContinuousOn w' O := fun y hy => (hw'1 y hy.2).continuousAt.continuousWithinAt
  have hGadm : X.AreaPAdm P G := by
    refine p1naCut_adm hθ hO hθO (hwc.mono inter_subset_left) (fun y hy => hws y hy.1)
      (fun y hy hyP => hw1 y hy.1 hyP) fun p hp => ?_
    by_cases hpC : p ∈ C
    · exact Or.inr ⟨hθ1 p ⟨Or.inr hp, hpC⟩, hwP p hp⟩
    · exact Or.inl fun h => hpC (hθO h).2
  have hG'adm : X.AreaPAdm (∅ : Finset X.S) G' :=
    p1naCut_adm hθ hO hθO hw'c (fun y hy => hw's y hy.1) (fun y hy _ => hw'1 y hy.2)
      fun p hp => absurd hp (Finset.notMem_empty p)
  obtain ⟨R₀, hR₀0, hR₀R, hGb⟩ := p1naCut_bound (q := q) (c := c) hRpos hθ01 hO hθO
    (hwc.mono inter_subset_left) (fun y hy => hws y hy.1) (fun y hy => hwb y hy.1)
  obtain ⟨R₀', hR₀'0, hR₀'R, hG'b⟩ := p1naCut_bound (q := q) (c := c) hRpos hθ01 hO hθO
    hw'c (fun y hy => hw's y hy.1) (fun y hy => hw'b y hy.1)
  set Rm := max R₀ R₀' with hRm
  have hRm0 : 0 ≤ Rm := le_max_of_le_left hR₀0
  have hRmR : Rm < R := max_lt hR₀R hR₀'R
  have h0 : 0 ≤ Rm + (R - Rm) / 3 := by linarith
  have h12 : Rm + (R - Rm) / 3 < Rm + 2 * (R - Rm) / 3 := by linarith
  have h2 : Rm + 2 * (R - Rm) / 3 < R := by linarith
  set A := nodeQH_prim om q hR h0 h12 h2 with hAdef
  have hA : ∀ z : E, ‖z - c‖ ≤ Rm → A.om z = inChart om.form q z := fun z hz =>
    nodeQH_prim_om om q hR h0 h12 h2 (by linarith)
  have hAG : ∀ y, A.om (G y) = inChart om.form q (G y) := fun y =>
    hA _ ((hGb y).trans (le_max_left _ _))
  have hAG' : ∀ y, A.om (G' y) = inChart om.form q (G' y) := fun y =>
    hA _ ((hG'b y).trans (le_max_right _ _))
  -- the pull-backs near `K'`
  have hnear : ∀ (v : X.S → Q) (y : X.S), y ∈ K' → ContinuousAt v y →
      v y ∈ (extChartAt 𝓘(ℝ, E) q).source →
      (∀ z, A.om (p1naCut X q c θ v z) = inChart om.form q (p1naCut X q c θ v z)) →
      p1naPull X om v y = X.areaHPull A (p1naCut X q c θ v) y := by
    intro v y hy hvc hvs hAv
    have hev := p1naCut_eventuallyEq (q := q) (c := c) (u := v) (hθ1 y hy)
    rw [p1na_pull_chart X om q hvc hvs]
    simp only [NodalSurface.areaHPull, NodalSurface.areaMD]
    rw [hAv y, hev.mfderiv_eq, hev.eq_of_nhds]
  have hfield : ∀ y, C.indicator (p1naPull X om w) y + X.areaHPull A G' y =
      C.indicator (p1naPull X om w') y + X.areaHPull A G y := by
    intro y
    by_cases hy : y ∈ K'
    · have hyO := hK'O hy
      rw [indicator_of_mem hyO.2, indicator_of_mem hyO.2,
        hnear w y hy (hwc.continuousAt (hU.mem_nhds hyO.1)) (hws y hyO.1) hAG,
        hnear w' y hy (hw'1 y hyO.2).continuousAt (hw's y hyO.1) hAG', add_comm]
    · have hGG' : G =ᶠ[𝓝 y] G' := by
        filter_upwards [hK'.isOpen_compl.mem_nhds hy] with z hz
        by_cases hzO : z ∈ O
        · have hzK : z ∉ K := fun h => hz ⟨Or.inl h, hzO.2⟩
          simp only [hG, hG', p1naCut, heq z hzO.2 hzK]
        · simp only [hG, hG', p1naCut, hθz z hzO, zero_smul]
      rw [NodalSurface.areaHPull_congr A hGG']
      congr 1
      by_cases hyC : y ∈ C
      · rw [indicator_of_mem hyC, indicator_of_mem hyC]
        refine p1naPull_congr X om ?_
        have hyK : y ∉ K := fun h => hy ⟨Or.inl h, hyC⟩
        filter_upwards [hCo.mem_nhds hyC, hK.isOpen_compl.mem_nhds hyK] with z hzC hzK
        exact heq z hzC hzK
      · rw [indicator_of_notMem hyC, indicator_of_notMem hyC]
  -- the sum over the charts
  obtain ⟨ρ, s, hsupp, -, hsum⟩ := p1na_surfaceIntegral_eq_sum X
  have SG := NodalSurface.areaP_stokes A P hGadm
  have SG' := NodalSurface.areaP_stokes A ∅ hG'adm
  have hSG := SG.2
  have hSG' := SG'.2
  rw [hsum] at hSG hSG'
  rw [p1na_area_eq, p1na_area_eq, hsum, hsum]
  have hchart : ∀ i ∈ s,
      X.chartIntegral i (fun y => ρ i y • C.indicator (p1naPull X om w) y) =
        X.chartIntegral i (fun y => ρ i y • C.indicator (p1naPull X om w') y) +
          X.chartIntegral i (fun y => ρ i y • X.areaHPull A G y) -
          X.chartIntegral i (fun y => ρ i y • X.areaHPull A G' y) := by
    intro i _
    have hi1 := p1na_integrableOn_dens X om hCo hCc hw'1 i (ρ i).contMDiff.continuous (hsupp i)
    have hi2 := SG.1 i (ρ i) (ρ i).contMDiff (hsupp i)
    have hi3 := SG'.1 i (ρ i) (ρ i).contMDiff (hsupp i)
    have e : X.areaDens i (fun y => ρ i y • C.indicator (p1naPull X om w) y) = fun y =>
        X.areaDens i (fun y => ρ i y • C.indicator (p1naPull X om w') y) y +
          X.areaDens i (fun y => ρ i y • X.areaHPull A G y) y -
          X.areaDens i (fun y => ρ i y • X.areaHPull A G' y) y := by
      funext y
      have h := congrArg (fun L : E2 →L[ℝ] E2 →L[ℝ] ℝ =>
        L (X.areaT i y (areaE 0)) (X.areaT i y (areaE 1))) (hfield (X.areaPt i y))
      simp only [_root_.add_apply] at h
      simp only [NodalSurface.areaDens, _root_.smul_apply, smul_eq_mul]
      linear_combination (X.areaSgn i y * ρ i (X.areaPt i y)) * h
    rw [NodalSurface.chartIntegral_eq_areaDens, NodalSurface.chartIntegral_eq_areaDens,
      NodalSurface.chartIntegral_eq_areaDens, NodalSurface.chartIntegral_eq_areaDens, e]
    have h1 := integral_sub (hi1.add hi2) hi3
    have h2 := integral_add hi1 hi2
    exact h1.trans (congrArg (· - _) h2)
  rw [Finset.sum_congr rfl hchart, Finset.sum_sub_distrib, Finset.sum_add_distrib, hSG, hSG']
  ring

/-- The instance `ŵ = w`, `K = U = ∅`, `P = ∅` of `p1na_area_eq_of_chart`: its hypotheses hold
for every `w` of class `C¹` on the component. -/
theorem p1na_area_eq_of_chart_self (om : SymplecticForm E Q) (q : Q) {c : E} {R : ℝ}
    (hR : ball c R ⊆ (extChartAt 𝓘(ℝ, E) q).target) {w : X.S → Q} (x : X.S)
    (hw1 : ∀ y ∈ connectedComponent x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 w y) :
    X.area om w x = X.area om w x :=
  p1na_area_eq_of_chart X om q hR x (K := ∅) (U := ∅) (P := ∅) isClosed_empty isOpen_empty
    (empty_subset _) (fun p hp => absurd hp (Finset.notMem_empty p)) (continuousOn_empty _)
    (fun y hy => absurd hy (notMem_empty y)) (fun p hp => absurd hp (Finset.notMem_empty p))
    (fun y hy => absurd hy (notMem_empty y)) (fun y hy => absurd hy (notMem_empty y)) hw1
    (fun y hy => absurd hy (notMem_empty y)) (fun y hy => absurd hy (notMem_empty y))
    (fun _ _ _ => rfl)

/-! ## 6. A component in one chart -/

/-- **A map read in one chart has area `0`**: for `V : S → E` continuous, `C¹` off a finite set
`P` and of power decay at the points of `P` (`AreaPAdm`), with values in a ball `B(c, R)` inside
the target of the chart `φ_q`, the area of `φ_q⁻¹ ∘ V` vanishes on every component.  This is
`nodeQH_area_eq_zero`. -/
theorem p1na_area_eq_zero_of_chart (om : SymplecticForm E Q) (q : Q) {c : E} {R : ℝ}
    (hR : ball c R ⊆ (extChartAt 𝓘(ℝ, E) q).target) {P : Finset X.S} {V : X.S → E}
    (hV : X.AreaPAdm P V) (hVb : ∀ y, V y ∈ ball c R) (x : X.S) :
    X.area om (fun y => (extChartAt 𝓘(ℝ, E) q).symm (V y)) x = 0 :=
  nodeQH_area_eq_zero X om q hR hV hVb x

end GWMemoir
