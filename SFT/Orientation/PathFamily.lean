import SFT.Orientation.PathAt
import SFT.Orientation.PathMultiply
import SFT.Orientation.PathSections

/-!
# The factors of the isomorphisms along a segment

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §6.4.

Let `z_t` be the segment from the centre of a chart to a smooth point `z` near the centre, run through by all `t ∈ ℝ`. The isomorphisms of `CentreSetup.exists_sections` at the points `z_t` have the factors `R_t`, `N_t`, `R'_t`, `M_t`.

* `DiffCoeff.congr`: a family of coefficients can be changed at the points.
* `CentreSetup.IsNearPt`: the conditions on a point near the centre. **`CentreSetup.eventually_isNearPt`**: they hold near the centre.
* **`CentreSetup.exists_factors_seg`**: the factors along the segment. `N_t`, `M_t` depend continuously on `t` in the norm, `R_t`, `R'_t` and their inverses strongly, and `R'_t T_t R_t⁻¹` is continuous in the norm for the operators `T_t` of the structures `κ_t`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open Fredholm EndSystem EndSystem.EndBundle Orientation SFT.Glue BuildingDisks NodedSurface ChartData Filler SecCoord Building

/-! ## 1. Coefficients off the points -/

namespace Orientation

variable {X : NodedSurface} {W : EndSystem X} {φ : X.S → OpenPartialHomeomorph X.S ℂ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem StrongCoeff.congr (hφ : ∀ x ∈ W.pts, ∀ p : ℝ × ℝ, 0 ≤ p.1 → X.polar (φ x) p ∉ W.pts) {c c' : ℝ → X.S → V} (h : StrongCoeff W φ c) (e : ∀ t, ∀ y ∉ W.pts, c' t y = c t y) : StrongCoeff W φ c' where
  smooth t y hy := by
    refine (h.smooth t y hy).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd (X := ℝ) (Y := X.S)).continuousAt.eventually (W.finite_pts.isClosed.isOpen_compl.mem_nhds hy)] with q hq using e q.1 q.2 hq
  bdd t₀ x hx := by
    obtain ⟨s₀, hs⟩ := h.bdd t₀ x hx
    refine ⟨max s₀ 1, fun k => ?_⟩
    obtain ⟨C, hC⟩ := hs k
    refine ⟨C, hC.mono fun t ht p hp => ?_⟩
    have h1 : (fun p => c' t (X.polar (φ x) p)) =ᶠ[𝓝 p] fun p => c t (X.polar (φ x) p) := by
      filter_upwards [(continuous_fst.isOpen_preimage _ isOpen_Ioi).mem_nhds (show p ∈ Prod.fst ⁻¹' Ioi (0 : ℝ) from zero_lt_one.trans_le ((le_max_right _ _).trans hp))] with q hq
      exact e t _ (hφ x hx q (le_of_lt hq))
    rw [h1.iteratedFDeriv ℝ k |>.eq_of_nhds]
    exact ht p ((le_max_left _ _).trans hp)

theorem DiffCoeff.congr (hφ : ∀ x ∈ W.pts, ∀ p : ℝ × ℝ, 0 ≤ p.1 → X.polar (φ x) p ∉ W.pts) {c c' : ℝ → X.S → V} (h : DiffCoeff W φ c) (e : ∀ t, ∀ y ∉ W.pts, c' t y = c t y) : DiffCoeff W φ c' := by
  obtain ⟨h1, d, h2, h3⟩ := h
  exact ⟨h1.congr hφ e, d, h2, fun t y hy => (h3 t y hy).congr_of_eventuallyEq (Eventually.of_forall fun s => e s y hy)⟩

/-- A smooth family of structures along a smooth map of the parameters. -/
theorem smoothJ_comp {A P : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup P] [NormedSpace ℝ P] {κ : P → AlmostComplexStructure E2 X.S} {g : A → P} {a : A} (h : SmoothJ κ (g a)) (hg : ContDiffAt ℝ ∞ g a) : SmoothJ (fun a => κ (g a)) a := fun x₀ =>
  ContMDiffAt.comp (I' := 𝓘(ℝ, P).prod 𝓘(ℝ, E2)) (g := fun z : P × X.S => inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id ((κ z.1).J) x₀ z.2) (f := fun z : A × X.S => (g z.1, z.2)) (a, x₀) (h x₀)
    ((ContMDiffAt.comp (I' := 𝓘(ℝ, A)) (g := g) (a, x₀) hg.contMDiffAt contMDiffAt_fst).prodMk contMDiffAt_snd)

end Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype Shifted.dec Shifted.fin

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx)

/-! ## 2. The points near the centre -/

/-- The parameter `(v, -ϑ)` of the structure `κ_p`. -/
def wAtP (p : (KSrc S.T.i.X S.𝒜 S.h) 0) : S.T.i.X.VS × ((endSystem δ S.T.i.X.hB).Γ → ℝ) := ((S.pt p).2, -S.ang p)

theorem twistJ_wAtP (p : (KSrc S.T.i.X S.𝒜 S.h) 0) : S.T.i.X.twistJ (S.wAtP p) = S.jAt p := rfl

theorem tendsto_wAtP : Tendsto S.wAtP (𝓝 (kcen S.T.i.X S.𝒜 S.h)) (𝓝 0) := by
  have h1 : Tendsto (fun p => (S.pt p).2) (𝓝 (kcen S.T.i.X S.𝒜 S.h)) (𝓝 0) := (continuous_snd.tendsto S.T.i.X.center).comp (S.tendsto_pt.mono_right nhdsWithin_le_nhds)
  have h2 : Tendsto (fun p => -S.ang p) (𝓝 (kcen S.T.i.X S.𝒜 S.h)) (𝓝 0) := by simpa using S.tendsto_ang.neg
  exact h1.prodMk_nhds h2

theorem pt_seg_snd (z₀ z₁ : (KSrc S.T.i.X S.𝒜 S.h) 0) (t : ℝ) : (S.pt (S.seg z₀ z₁ t)).2 = z₀.2 + Real.smoothTransition t • (z₁.2 - z₀.2) := rfl

/-- **The conditions on a point near the centre.** -/
structure IsNearPt (r r' : ℝ) (p : (KSrc S.T.i.X S.𝒜 S.h) 0) : Prop where
  mem : S.pt p ∈ S.T.i.X.O
  w : S.wAtP p ∈ ball 0 r
  ang : ‖S.ang p‖ < r'
  map : ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, emC S.T.i.X.L (uAt mem y) = (coreW S.C p y).2
  small : ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, S.IsSmallAt p y
  fib : S.pt p ∈ S.Fc.𝒱 ∧ ∀ η : ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0, S.Fc.B (S.pt p) η ∈ S.T.i.D.model.fib ⟨S.pt p, mem⟩ ∧ S.Fc.A (S.pt p) (S.Fc.B (S.pt p) η) = η

/-- **All points near the centre satisfy these conditions.** -/
theorem eventually_isNearPt {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') : ∀ᶠ p in 𝓝 (kcen S.T.i.X S.𝒜 S.h), S.IsNearPt r r' p := by
  filter_upwards [S.tendsto_pt.eventually self_mem_nhdsWithin, S.tendsto_wAtP.eventually (ball_mem_nhds _ hr), S.tendsto_ang.eventually (ball_mem_nhds _ hr'), S.eventually_uAt, S.eventually_isSmallAt, S.eventually_fibre] with p h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, mem_ball_zero_iff.1 h3, h4 h1, h5, h6.1, h6.2 h1⟩

/-- The centre satisfies them. -/
example : S.IsNearPt 1 1 (kcen S.T.i.X S.𝒜 S.h) := (S.eventually_isNearPt one_pos one_pos).self_of_nhds

/-! ## 3. The factors along a segment -/

section Seg

variable {S}
variable {N : Set S.T.i.X.Srf.S} {r : ℝ} (hNo : IsOpen N) (hW : (endSystem δ S.T.i.X.hB).pts ⊆ N)
  (hr : ∀ w ∈ ball (0 : S.T.i.X.VS × ((endSystem δ S.T.i.X.hB).Γ → ℝ)) r, SmoothJ S.T.i.X.twistJ w ∧ (∀ y ∈ N, (S.T.i.X.twistJ w).J y = S.T.i.X.Srf.j.J y) ∧ ∀ y, Injective (shiftJ S.T.i.X.Srf.j (S.T.i.X.twistJ w) y))

include hr in
/-- The structures `j(v)` themselves. -/
theorem injective_strJ {p : (KSrc S.T.i.X S.𝒜 S.h) 0} (hp : S.wAtP p ∈ ball 0 r) (y : S.T.i.X.Srf.S) : Injective (shiftJ S.T.i.X.Srf.j (S.T.i.X.strJ (S.pt p).2) y) := by
  have h1 : ((S.pt p).2, (0 : (endSystem δ S.T.i.X.hB).Γ → ℝ)) ∈ ball (0 : S.T.i.X.VS × ((endSystem δ S.T.i.X.hB).Γ → ℝ)) r := by
    rw [mem_ball_zero_iff] at hp ⊢
    refine lt_of_le_of_lt ?_ hp
    rw [Prod.norm_def, Prod.norm_def, norm_zero]
    exact max_le_max le_rfl (norm_nonneg _)
  have h2 := (hr _ h1).2.2 y
  have h3 : (S.T.i.X.twistJ ((S.pt p).2, 0)).J y = (S.T.i.X.strJ (S.pt p).2).J y := S.T.i.X.chartTwist.rotJ_zero _ y
  have h4 : shiftJ S.T.i.X.Srf.j (S.T.i.X.twistJ ((S.pt p).2, 0)) y = shiftJ S.T.i.X.Srf.j (S.T.i.X.strJ (S.pt p).2) y := by
    simp only [shiftJ, h3]
  rwa [h4] at h2

theorem smoothJ_seg (z₀ z₁ : (KSrc S.T.i.X S.𝒜 S.h) 0) {t : ℝ} (hp : S.pt (S.seg z₀ z₁ t) ∈ S.T.i.X.O) : SmoothJ (fun t => S.T.i.X.strJ (S.pt (S.seg z₀ z₁ t)).2) t := by
  refine smoothJ_comp (g := fun t => (S.pt (S.seg z₀ z₁ t)).2) (smoothJ_strJ hp) ?_
  simp only [pt_seg_snd]
  exact (contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)).contDiffAt

theorem contDiff_ang_seg (z₀ z₁ : (KSrc S.T.i.X S.𝒜 S.h) 0) : ContDiff ℝ ∞ fun t => S.ang (S.seg z₀ z₁ t) := by
  simp only [S.ang_seg]
  exact contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)

/-- The charts at the punctures take their half-discs off the punctures. -/
theorem polar_chart_notMem : ∀ x ∈ (endSystem δ S.T.i.X.hB).pts, ∀ p : ℝ × ℝ, 0 ≤ p.1 → S.T.i.X.Srf.polar (S.T.i.X.𝓕.𝔅.chart x) p ∉ (endSystem δ S.T.i.X.hB).pts := fun x hx p hp h =>
  polar_notMem_special S.T.i.X.𝓕.𝔅 ((mem_pts_iff S.T.i.X.hB).1 hx) hp ((mem_pts_iff S.T.i.X.hB).1 h)

/-- The rotations along the segment. -/
theorem strongSubst_seg (z₀ z₁ : (KSrc S.T.i.X S.𝒜 S.h) 0) : StrongSubst (endSystem δ S.T.i.X.hB) S.T.i.X.𝓕.𝔅.chart (fun t => S.rotAt (S.seg z₀ z₁ t)) fun t => S.T.i.X.chartTwist.ρ (-S.ang (S.seg z₀ z₁ t)) :=
  strongSubst_ρ (T := S.T.i.X.chartTwist) S.noPairs (fun _ => rfl) (contDiff_ang_seg z₀ z₁)

/-- **The multiplications along the segment.** -/
theorem exists_mul_seg {r r' : ℝ} {z₀ z₁ : (KSrc S.T.i.X S.𝒜 S.h) 0} (h₀ : z₀ ∈ (KSrc S.T.i.X S.𝒜 S.h).smooth) (h₁ : z₁ ∈ (KSrc S.T.i.X S.𝒜 S.h).smooth) (hz : ∀ t, S.IsNearPt r r' (S.seg z₀ z₁ t)) :
    ∃ (N : ℝ → S.Sec₀ ≃L[ℝ] S.Sec₀) (M : ℝ → S.Frm₀ ≃L[ℝ] S.Frm₀),
      (∀ t ζ, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, S.ev₀ y (N t ζ) = secCoef S.𝒜 S.C.S.F (S.arg (S.seg z₀ z₁ t) y, emC S.T.i.X.L (S.T.i.X.B.u (S.rotAt (S.seg z₀ z₁ t) y))) (S.ev₀ y ζ)) ∧
      (∀ t ζ, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, ∀ v, evM S.𝒜 S.h y (M t ζ) v = cxMid S.𝒜 (emC S.T.i.X.L (uAt (hz t).mem y), emC S.T.i.X.L (S.T.i.X.B.u y), emC S.T.i.X.L (S.T.i.X.B.u (S.rotAt (S.seg z₀ z₁ t) y))) (evM S.𝒜 S.h y ζ v)) ∧
      (Continuous fun t => (N t : S.Sec₀ →L[ℝ] S.Sec₀)) ∧ Continuous fun t => (M t : S.Frm₀ →L[ℝ] S.Frm₀) := by
  have he := strongSubst_seg (S := S) z₀ z₁
  have hN := S.exists_mulSecs h₀ h₁ he S.noPairs (fun t y hy => ((hz t).small y hy).full) ((le_refl 2).trans (Nat.le_succ 2)) 0
  have hu : DiffCoeff (endSystem δ S.T.i.X.hB) S.T.i.X.𝓕.𝔅.chart fun t y => emC S.T.i.X.L (uAt (hz t).mem y) := (S.diffCoeff_seg h₀ h₁).congr polar_chart_notMem fun t y hy => (hz t).map y hy
  have hM := exists_mulForms S.𝒜 S.h (u := fun t => uAt (hz t).mem) he hu (fun t => near_rot (hz t).small) (fun t => near_pt (hz t).map (hz t).small) (fun t => near_ptRot (hz t).map (hz t).small) (le_refl 2) 0
  exact ⟨hN.choose, hM.choose, hN.choose_spec.1, hM.choose_spec.1, hN.choose_spec.2, hM.choose_spec.2⟩

variable (S) in
/-- **The rotations along the segment.** There is `r' > 0` such that along every segment with angles smaller than `r'` there are isomorphisms `R_t`, `R'_t` with the values of `IsFactors`, strongly continuous with their inverses, and `R'_t T_t R_t⁻¹` is continuous in the norm. -/
theorem exists_rot_seg : ∃ r' > 0, ∀ {N : Set S.T.i.X.Srf.S} {r : ℝ}, (∀ w ∈ ball (0 : S.T.i.X.VS × ((endSystem δ S.T.i.X.hB).Γ → ℝ)) r, SmoothJ S.T.i.X.twistJ w ∧ (∀ y ∈ N, (S.T.i.X.twistJ w).J y = S.T.i.X.Srf.j.J y) ∧ ∀ y, Injective (shiftJ S.T.i.X.Srf.j (S.T.i.X.twistJ w) y)) →
    ∀ {z₀ z₁ : (KSrc S.T.i.X S.𝒜 S.h) 0}, (∀ t, S.IsNearPt r r' (S.seg z₀ z₁ t)) → ∀ {T : ℝ → S.Sec₀ →L[ℝ] S.Frm₀},
    (∀ t v, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, ∀ w, (mapBundle S.𝒜 S.h).ev (le_refl 2) 0 y (T t v) w = (1 / 2 : ℝ) • ((mapBundle S.𝒜 S.h).P y (S.T.i.X.Srf.d (fun z => S.ev₀ z v) y (shiftInv S.T.i.X.Srf.j (S.jAt (S.seg z₀ z₁ t)) y w)) +
      (mapBundle S.𝒜 S.h).K y (S.T.i.X.Srf.d (fun z => S.ev₀ z v) y ((S.jAt (S.seg z₀ z₁ t)).J y (shiftInv S.T.i.X.Srf.j (S.jAt (S.seg z₀ z₁ t)) y w)))) + mapTerm S.𝒜 S.T.i.X.B.a S.T.i.X.B.u y (S.ev₀ y v) w) →
    ∃ (R : ℝ → S.Sec₀ ≃L[ℝ] S.Sec₀) (R' : ℝ → S.Frm₀ ≃L[ℝ] S.Frm₀),
      (∀ t ζ, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, S.ev₀ y (R t ζ) = cxNear S.𝒜 (emC S.T.i.X.L (S.T.i.X.B.u y), emC S.T.i.X.L (S.T.i.X.B.u (S.rotAt (S.seg z₀ z₁ t) y))) (S.ev₀ (S.rotAt (S.seg z₀ z₁ t) y) ζ)) ∧
      (∀ t ζ, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, ∀ v, evM S.𝒜 S.h y (R' t ζ) v = cxNear S.𝒜 (emC S.T.i.X.L (S.T.i.X.B.u y), emC S.T.i.X.L (S.T.i.X.B.u (S.rotAt (S.seg z₀ z₁ t) y))) (evM S.𝒜 S.h (S.rotAt (S.seg z₀ z₁ t) y) ζ
        (shiftDiff S.T.i.X.Srf (fun t => S.T.i.X.chartTwist.ρ (- -S.ang (S.seg z₀ z₁ t))) (fun t => S.T.i.X.strJ (S.pt (S.seg z₀ z₁ t)).2) t y v))) ∧
      ((∀ ζ, Continuous fun t => R t ζ) ∧ (∀ t₀, ∃ C, ∀ᶠ t in 𝓝 t₀, ‖(R t : S.Sec₀ →L[ℝ] S.Sec₀)‖ ≤ C) ∧ (∀ ζ, Continuous fun t => (R t).symm ζ) ∧ ∀ t₀, ∃ C, ∀ᶠ t in 𝓝 t₀, ‖((R t).symm : S.Sec₀ →L[ℝ] S.Sec₀)‖ ≤ C) ∧
      ((∀ ζ, Continuous fun t => R' t ζ) ∧ (∀ t₀, ∃ C, ∀ᶠ t in 𝓝 t₀, ‖(R' t : S.Frm₀ →L[ℝ] S.Frm₀)‖ ≤ C) ∧ (∀ ζ, Continuous fun t => (R' t).symm ζ) ∧ ∀ t₀, ∃ C, ∀ᶠ t in 𝓝 t₀, ‖((R' t).symm : S.Frm₀ →L[ℝ] S.Frm₀)‖ ≤ C) ∧
      Continuous fun t => (R' t : S.Frm₀ →L[ℝ] S.Frm₀) ∘L T t ∘L ((R t).symm : S.Sec₀ →L[ℝ] S.Sec₀) := by
  have := S.node; have := S.iface; have := S.top
  have h := exists_rotated S.𝒜 S.h S.T.i.X.chartTwist S.noPairs
  refine ⟨h.choose, h.choose_spec.1, fun {N r} hr {z₀ z₁} hz {T} hT => ?_⟩
  obtain ⟨N₀, n1, n2, n3⟩ := exists_strJ_eq S.T.i.X.nodalPts_eq_empty
  have hi := fun t => injective_strJ hr (hz t).w
  have hJ : ∀ t, ∀ y ∈ N₀, (S.T.i.X.strJ (S.pt (S.seg z₀ z₁ t)).2).J y = S.T.i.X.Srf.j.J y := fun t => n3 _ (hz t).mem
  let sh := fun t => Shifted.map S.𝒜 n1 n2 (hJ t) S.h (EndSystem.IsSmoothCylMap.withJ (eventually_eq_of_nhds n1 n2 (hJ t)) S.h) (hi t)
  have k := h.choose_spec.2 (fun t => -S.ang (S.seg z₀ z₁ t)) (contDiff_ang_seg z₀ z₁).neg (fun t => (norm_neg _).trans_lt (hz t).ang) _ (fun t => smoothJ_seg z₀ z₁ (hz t).mem) N₀ n1 n2 hJ hi (fun t => (hr _ (hz t).w).2.2) (isZeroOrder_mapTerm S.𝒜 S.h) (le_refl 2) 0 T
    (fun t => ((sh t).op (m := 0) (isMatched_mapBundle S.𝒜 S.h) (isMatched_mapBundle S.𝒜 _) (le_refl 2) (Shifted.isZeroOrder_pullTerm (sh t) (isZeroOrder_mapTerm S.𝒜 S.h)) (Shifted.hasFrame_pullTerm (sh t) (exists_mapFrame S.𝒜 S.h S.𝒪.hasOrbitEnds))).1) hT
    fun t v y hy w => Shifted.ev_op (sh t) v hy w
  have k' := k.choose_spec.choose_spec
  have e : ∀ t, S.T.i.X.chartTwist.ρ (- -S.ang (S.seg z₀ z₁ t)) = S.rotAt (S.seg z₀ z₁ t) := fun t => by rw [neg_neg]
  exact ⟨k.choose, k.choose_spec.choose, fun t ζ y hy => (k'.1 t ζ y hy).trans (by rw [e t]), fun t ζ y hy v => (k'.2.1 t ζ y hy v).trans (by rw [e t]), k'.2.2.1, k'.2.2.2.1, k'.2.2.2.2⟩

/-- The linear maps `D_t` have the property which is used in `CentreSetup.exists_sections`. -/
theorem shiftDiff_chP {z₀ z₁ : (KSrc S.T.i.X S.𝒜 S.h) 0} {t : ℝ} (hp : S.pt (S.seg z₀ z₁ t) ∈ S.T.i.X.O) (hi : ∀ y, Injective (shiftJ S.T.i.X.Srf.j (S.T.i.X.strJ (S.pt (S.seg z₀ z₁ t)).2) y)) (y : S.T.i.X.Srf.S) (v : E2) :
    shiftDiff S.T.i.X.Srf (fun t => S.T.i.X.chartTwist.ρ (- -S.ang (S.seg z₀ z₁ t))) (fun t => S.T.i.X.strJ (S.pt (S.seg z₀ z₁ t)).2) t y (chP S.T.i.X (S.pt (S.seg z₀ z₁ t)) y v) =
      shiftJ S.T.i.X.Srf.j (S.jAt (S.seg z₀ z₁ t)) (S.rotAt (S.seg z₀ z₁ t) y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (S.T.i.X.chartTwist.ρ (S.ang (S.seg z₀ z₁ t))) y v : E2) := by
  have h1 : chP S.T.i.X (S.pt (S.seg z₀ z₁ t)) y = shiftJ S.T.i.X.Srf.j (S.T.i.X.strJ (S.pt (S.seg z₀ z₁ t)).2) y := congrArg (fun k => shiftJ S.T.i.X.Srf.j k y) (withK_str hp)
  have h2 := shiftDiff_shiftJ S.T.i.X.chartTwist (fun t => -S.ang (S.seg z₀ z₁ t)) (fun t => S.T.i.X.strJ (S.pt (S.seg z₀ z₁ t)).2) (hi y) v
  rw [h1]
  refine h2.trans ?_
  have e : S.T.i.X.chartTwist.ρ (- -S.ang (S.seg z₀ z₁ t)) = S.T.i.X.chartTwist.ρ (S.ang (S.seg z₀ z₁ t)) := by rw [neg_neg]
  rw [e]

variable (S) in
/-- **The factors along the segment.** -/
theorem exists_factors_seg : ∃ r' > 0, ∀ {N : Set S.T.i.X.Srf.S} {r : ℝ}, (∀ w ∈ ball (0 : S.T.i.X.VS × ((endSystem δ S.T.i.X.hB).Γ → ℝ)) r, SmoothJ S.T.i.X.twistJ w ∧ (∀ y ∈ N, (S.T.i.X.twistJ w).J y = S.T.i.X.Srf.j.J y) ∧ ∀ y, Injective (shiftJ S.T.i.X.Srf.j (S.T.i.X.twistJ w) y)) →
    ∀ {z₀ z₁ : (KSrc S.T.i.X S.𝒜 S.h) 0}, z₀ ∈ (KSrc S.T.i.X S.𝒜 S.h).smooth → z₁ ∈ (KSrc S.T.i.X S.𝒜 S.h).smooth → ∀ hz : ∀ t, S.IsNearPt r r' (S.seg z₀ z₁ t), ∀ {T : ℝ → S.Sec₀ →L[ℝ] S.Frm₀},
    (∀ t v, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, ∀ w, (mapBundle S.𝒜 S.h).ev (le_refl 2) 0 y (T t v) w = (1 / 2 : ℝ) • ((mapBundle S.𝒜 S.h).P y (S.T.i.X.Srf.d (fun z => S.ev₀ z v) y (shiftInv S.T.i.X.Srf.j (S.jAt (S.seg z₀ z₁ t)) y w)) +
      (mapBundle S.𝒜 S.h).K y (S.T.i.X.Srf.d (fun z => S.ev₀ z v) y ((S.jAt (S.seg z₀ z₁ t)).J y (shiftInv S.T.i.X.Srf.j (S.jAt (S.seg z₀ z₁ t)) y w)))) + mapTerm S.𝒜 S.T.i.X.B.a S.T.i.X.B.u y (S.ev₀ y v) w) →
    ∃ (R N : ℝ → S.Sec₀ ≃L[ℝ] S.Sec₀) (R' M : ℝ → S.Frm₀ ≃L[ℝ] S.Frm₀) (De : ℝ → S.T.i.X.Srf.S → E2 →L[ℝ] E2),
      (∀ t, S.IsFactors (S.seg z₀ z₁ t) (uAt (hz t).mem) (R t) (N t) (R' t) (M t) (De t)) ∧
      ((∀ ζ, Continuous fun t => R t ζ) ∧ (∀ t₀, ∃ C, ∀ᶠ t in 𝓝 t₀, ‖(R t : S.Sec₀ →L[ℝ] S.Sec₀)‖ ≤ C) ∧ (∀ ζ, Continuous fun t => (R t).symm ζ) ∧ ∀ t₀, ∃ C, ∀ᶠ t in 𝓝 t₀, ‖((R t).symm : S.Sec₀ →L[ℝ] S.Sec₀)‖ ≤ C) ∧
      ((∀ ζ, Continuous fun t => R' t ζ) ∧ (∀ t₀, ∃ C, ∀ᶠ t in 𝓝 t₀, ‖(R' t : S.Frm₀ →L[ℝ] S.Frm₀)‖ ≤ C) ∧ (∀ ζ, Continuous fun t => (R' t).symm ζ) ∧ ∀ t₀, ∃ C, ∀ᶠ t in 𝓝 t₀, ‖((R' t).symm : S.Frm₀ →L[ℝ] S.Frm₀)‖ ≤ C) ∧
      (Continuous fun t => (N t : S.Sec₀ →L[ℝ] S.Sec₀)) ∧ (Continuous fun t => (M t : S.Frm₀ →L[ℝ] S.Frm₀)) ∧
      Continuous fun t => (R' t : S.Frm₀ →L[ℝ] S.Frm₀) ∘L T t ∘L ((R t).symm : S.Sec₀ →L[ℝ] S.Sec₀) := by
  obtain ⟨r', hr', h⟩ := S.exists_rot_seg
  refine ⟨r', hr', fun {N r} hr {z₀ z₁} h₀ h₁ hz {T} hT => ?_⟩
  have k := h hr hz hT
  have k' := k.choose_spec.choose_spec
  have m := exists_mul_seg h₀ h₁ hz
  have m' := m.choose_spec.choose_spec
  exact ⟨k.choose, m.choose, k.choose_spec.choose, m.choose_spec.choose, _, fun t => ⟨k'.1 t, m'.1 t, k'.2.1 t, m'.2.1 t, shiftDiff_chP (hz t).mem (injective_strJ hr (hz t).w)⟩, k'.2.2.1, k'.2.2.2.1, m'.2.2.1, m'.2.2.2, k'.2.2.2.2⟩

end Seg

end CentreSetup

end SFT
