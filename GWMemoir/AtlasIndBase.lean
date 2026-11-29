import GWMemoir.FormsDensity

/-!
# Section atlases at a nonconstant centre: discs inside the charts, and the matrix fields

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7) and §3.1
(p. 66): the semi-norms of the section and fibre spaces are taken in disc charts of `S` and
charts of `Q` at the images of their centres.  For a nonconstant `u`, the passage between two
disc charts multiplies the representatives by the matrix of the change of charts of `Q`.

* `DiscsInCharts A`: the image under `u` of every disc `r² ≤ 3/16` of the atlas (a margin beyond
  the support `r² ≤ 1/8` of the cut-off) lies in the chart of `Q` at the image of its centre.  The
  memoir reads each semi-norm in one chart; we ask that a neighbourhood of the closed disc lies in
  it, so that the changes of trivialization are smooth up to the boundary of the cut-off.
  **`exists_sectionAtlas_discsInCharts`**: on a surface without nodes, every continuous `u` has
  such an atlas.
* `qMat u z ε z' k l`: the matrix entries of the change of charts of `Q` from `u(z')` to `u(z)`,
  read along the disc of `(z, ε)`; **`contDiffOn_qMat`**: it is smooth where `u` of the disc point
  lies in both charts (`u` smooth, charts of `S` onto `ℝ²`).
* `qJMat c y = Γ_{y→c} ∘ J(y) ∘ Γ_{c→y}`: the almost complex structure read in the chart at `c`;
  **`contMDiffAt_qJMat`**: it is smooth on the chart domain.
* `contDiff_mul_of_compact`: a smooth coefficient vanishing off a compact set times a function
  smooth on an open neighbourhood of it is smooth.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Bundle
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Discs inside the charts of `Q` -/

section Discs

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-- The discs `r² ≤ 3/16` of the atlas are mapped by `u` into the charts of `Q` at the images of
their centres. -/
def DiscsInCharts (A : SectionAtlas (E := E) X u) : Prop :=
  ∀ i, ∀ p ∈ KP, u (X.discPt (A.center i) (A.ε i) p) ∈
    (extChartAt 𝓘(ℝ, E) (u (A.center i))).source

lemma closedDisc_sub_KP : closedDisc ⊆ KP := fun p hp => by
  simp only [closedDisc, KP, mem_ofPred_eq] at hp ⊢; linarith

lemma discD_sub_KP : discD ⊆ KP := fun _ hp => closedDisc_sub_KP (discD_sub_closedDisc hp)

/-- A point of the disc of `(z, ε)` is the disc point of its strip coordinate. -/
lemma discPt_stripPt {z : X.S} {ε : ℝ} (hε : ε ≠ 0) {y : X.S}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) : X.discPt z ε (stripPt z ε y) = y := by
  rw [NodalSurface.discPt, stripPt, place_placeInv z hε]
  exact (extChartAt 𝓘(ℝ, E2) z).left_inv hy

/-- On the disc of the chart `j` of an atlas, `u` lies in the chart of `Q` at `u(z_j)`. -/
lemma mem_source_of_mem_discSet (A : SectionAtlas (E := E) X u) (j : Fin A.nd) {y : X.S}
    (hy : y ∈ discSet (A.center j) (A.ε j)) :
    u y ∈ (extChartAt 𝓘(ℝ, E) (u (A.center j))).source := by
  have h := (A.disc_chart j (stripPt (A.center j) (A.ε j) y) hy.2).2
  rwa [discPt_stripPt (A.ε_pos j).ne' hy.1] at h

/-- **Witness**: on a surface without nodes, every continuous `u` has an atlas whose discs lie
in the charts with a margin. -/
theorem exists_sectionAtlas_discsInCharts (X : NodalSurface m) (u : X.S → Q) (hu : Continuous u)
    (hX : X.nodes = ∅) : ∃ A : SectionAtlas (E := E) X u, DiscsInCharts A := by
  have hW : ∀ z : X.S, ∃ ε > 0, ∀ w ∈ Metric.ball (extChartAt 𝓘(ℝ, E2) z z) ε,
      w ∈ (extChartAt 𝓘(ℝ, E2) z).target ∧
        u ((extChartAt 𝓘(ℝ, E2) z).symm w) ∈ (extChartAt 𝓘(ℝ, E) (u z)).source := by
    intro z
    have h1 : (extChartAt 𝓘(ℝ, E2) z).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z) :=
      extChartAt_target_mem_nhds z
    have h2 : (fun w => u ((extChartAt 𝓘(ℝ, E2) z).symm w)) ⁻¹' (extChartAt 𝓘(ℝ, E) (u z)).source
        ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z) := by
      have hc : ContinuousAt (fun w => u ((extChartAt 𝓘(ℝ, E2) z).symm w))
          (extChartAt 𝓘(ℝ, E2) z z) :=
        hu.continuousAt.comp (continuousAt_extChartAt_symm z)
      refine hc.preimage_mem_nhds ?_
      rw [extChartAt_to_inv]
      exact extChartAt_source_mem_nhds (u z)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem h1 h2)
    exact ⟨ε, hε, fun w hw => hball hw⟩
  choose ε hε hball using hW
  set U : X.S → Set X.S := fun z => (extChartAt 𝓘(ℝ, E2) z).source ∩
    (extChartAt 𝓘(ℝ, E2) z) ⁻¹' Metric.ball (extChartAt 𝓘(ℝ, E2) z z) (ε z / 4) with hU
  have hUo : ∀ z, IsOpen (U z) := fun z =>
    (continuousOn_extChartAt z).isOpen_inter_preimage (isOpen_extChartAt_source z)
      Metric.isOpen_ball
  have hUz : ∀ z, z ∈ U z := fun z =>
    ⟨mem_extChartAt_source z, Metric.mem_ball_self (by linarith [hε z])⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun y _ => mem_iUnion.2 ⟨y, hUz y⟩)
  have hplace : ∀ z (p : ℝ × ℝ), p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 →
      X.place z (ε z) p ∈ Metric.ball (extChartAt 𝓘(ℝ, E2) z z) (ε z) := by
    intro z p hp
    rw [Metric.mem_ball, NodalSurface.place, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hε z).le]
    have hn :
        ‖EuclideanSpace.single (0 : Fin 2) p.1 + EuclideanSpace.single 1 (p.2 - 1 / 2)‖ < 1 := by
      have := norm_sq_single_add_single p.1 (p.2 - 1 / 2)
      nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) p.1 +
        EuclideanSpace.single 1 (p.2 - 1 / 2))]
    have := hε z
    nlinarith
  refine ⟨{
    nd := t.card
    center := fun i => (t.equivFin.symm i).1
    ε := fun i => ε (t.equivFin.symm i).1
    ε_pos := fun i => hε _
    disc_chart := fun i p hp => hball _ _ (hplace _ p (by linarith))
    disc_avoid := fun i p _ q hq => by rw [hX] at hq; exact absurd hq (notMem_empty q)
    nn := 0
    node := Fin.elim0
    hol := Fin.elim0
    s0 := Fin.elim0
    isHol := fun j => j.elim0
    neck_chart := fun j => j.elim0
    node_nodal := fun j => j.elim0
    nodal_node := fun q hq => by rw [hX] at hq; exact absurd hq (notMem_empty q)
    cover := fun y => Or.inl ?_ }, fun i p hp => (hball _ _ (hplace _ p (by
      simp only [KP, mem_ofPred_eq] at hp; linarith))).2⟩
  obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  obtain ⟨hys, hyb⟩ := hyz
  refine ⟨t.equivFin ⟨z, hzt⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  set w : E2 := (ε z)⁻¹ • (extChartAt 𝓘(ℝ, E2) z y - extChartAt 𝓘(ℝ, E2) z z) with hw
  have hεz := hε z
  have hwn : ‖w‖ < 1 / 4 := by
    rw [hw, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hεz.le), ← dist_eq_norm]
    rw [mem_preimage, Metric.mem_ball] at hyb
    rw [inv_mul_lt_iff₀ hεz]; linarith
  refine ⟨(w 0, w 1 + 1 / 2), ?_, ?_⟩
  · have h := norm_sq_single_add_single (w 0) (w 1)
    rw [single_add_single_eq] at h
    simp only [add_sub_cancel_right]
    nlinarith [norm_nonneg w]
  · have hpl : X.place z (ε z) (w 0, w 1 + 1 / 2) = extChartAt 𝓘(ℝ, E2) z y := by
      rw [NodalSurface.place]
      simp only [add_sub_cancel_right]
      rw [single_add_single_eq, hw, smul_smul, mul_inv_cancel₀ hεz.ne', one_smul,
        add_sub_cancel]
    rw [NodalSurface.discPt, hpl, (extChartAt 𝓘(ℝ, E2) z).left_inv hys]

end Discs

/-! ## 2. The change of charts of `Q` along a disc -/

section QMat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m}

/-- The entry `(k, l)` of the change of charts of `Q` from `u(z')` to `u(z)` at `u(discPt z ε p)`:
`e_k*(Γ_{u(z') → u(z)} e_l)`. -/
def qMat (u : X.S → Q) (z : X.S) (ε : ℝ) (z' : X.S) (k l : Fin (Module.finrank ℝ E))
    (p : ℝ × ℝ) : ℝ :=
  crd k (tangentCoordChange 𝓘(ℝ, E) (u z') (u z) (u (X.discPt z ε p)) (Module.finBasis ℝ E l))

/-- The open set of the strip where `u` of the disc point lies in both charts. -/
def qDom (u : X.S → Q) (z : X.S) (ε : ℝ) (z' : X.S) : Set (ℝ × ℝ) :=
  {p | u (X.discPt z ε p) ∈ (extChartAt 𝓘(ℝ, E) (u z)).source ∩
    (extChartAt 𝓘(ℝ, E) (u z')).source}

variable (hT : ChartsOnto X) {u : X.S → Q} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

include hT hu in
lemma isOpen_qDom (z : X.S) (ε : ℝ) (z' : X.S) : IsOpen (qDom (E := E) u z ε z') :=
  ((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).preimage
    (hu.continuous.comp (continuous_discPt hT z ε))

lemma sum_crd_basis (L : E →L[ℝ] E) (k : Fin (Module.finrank ℝ E)) (w : E) :
    ∑ l, crd k (L (Module.finBasis ℝ E l)) * crd l w = crd k (L w) := by
  conv_rhs => rw [← (Module.finBasis ℝ E).sum_repr w]
  simp only [map_sum, map_smul, smul_eq_mul, crd, Module.Basis.coord_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

lemma contDiff_crd (k : Fin (Module.finrank ℝ E)) : ContDiff ℝ ∞ (crd (E := E) k) :=
  (LinearMap.toContinuousLinearMap (crd (E := E) k)).contDiff

include hT hu in
/-- **The change of charts of `Q` along a disc is smooth** where `u` of the disc point lies in
both charts. -/
theorem contDiffOn_qMat (z : X.S) (ε : ℝ) (z' : X.S) (k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (qMat u z ε z' k l) (qDom (E := E) u z ε z') := by
  set g : ℝ × ℝ → E := fun p => extChartAt 𝓘(ℝ, E) (u z') (u (X.discPt z ε p))
  have hg : ContDiffOn ℝ ∞ g (qDom (E := E) u z ε z') := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun p => u (X.discPt z ε p)) :=
      hu.comp (contMDiff_discPt hT z ε)
    have h2 := contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := u z')
    refine contMDiffOn_iff_contDiffOn.1 (h2.comp h1.contMDiffOn fun p hp => ?_)
    rw [← extChartAt_source 𝓘(ℝ, E)]; exact hp.2
  have hinst : IsManifold 𝓘(ℝ, E) (∞ + 1) Q := by
    have e : ((∞ : ℕ∞ω) + 1) = ∞ := by simp
    rw [e]; infer_instance
  have hF := contDiffOn_fderiv_coord_change (I := 𝓘(ℝ, E)) (n := ∞)
    ⟨chartAt E (u z'), chart_mem_atlas E (u z')⟩ ⟨chartAt E (u z), chart_mem_atlas E (u z)⟩
  have hmaps : MapsTo g (qDom (E := E) u z ε z')
      (((chartAt E (u z')).extend 𝓘(ℝ, E)).symm ≫ (chartAt E (u z)).extend 𝓘(ℝ, E)).source := by
    intro p hp
    refine ⟨(extChartAt 𝓘(ℝ, E) (u z')).map_source hp.2, ?_⟩
    change (extChartAt 𝓘(ℝ, E) (u z')).symm (g p) ∈ (extChartAt 𝓘(ℝ, E) (u z)).source
    rw [(extChartAt 𝓘(ℝ, E) (u z')).left_inv hp.2]; exact hp.1
  have hc := (hF.comp hg hmaps).clm_apply (contDiffOn_const (c := Module.finBasis ℝ E l))
  refine ((contDiff_crd k).comp_contDiffOn hc).congr fun p _ => ?_
  simp only [qMat, tangentCoordChange_def]
  rfl

/-- A smooth coefficient vanishing off a compact set `K`, times a function smooth on an open
neighbourhood of `K`, is smooth. -/
lemma contDiff_mul_of_compact {c f : ℝ × ℝ → ℝ} {K U : Set (ℝ × ℝ)} (hc : ContDiff ℝ ∞ c)
    (hcK : ∀ p ∉ K, c p = 0) (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiff ℝ ∞ fun p => c p * f p := by
  refine contDiff_of_open_cover hU hK.isOpen_compl (fun p => ?_) (hc.contDiffOn.mul hf)
    fun p hp => by simp [hcK p hp]
  by_cases h : p ∈ K
  · exact Or.inl (hKU h)
  · exact Or.inr h

end QMat

/-! ## 3. The almost complex structure of `Q` read in a chart -/

section QJMat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  (J : AlmostComplexStructure E Q)

/-- `J(y)` read in the chart at `c`: `Γ_{y→c} ∘ J(y) ∘ Γ_{c→y}`. -/
def qJMat (c y : Q) : E →L[ℝ] E :=
  (tangentCoordChange 𝓘(ℝ, E) y c y).comp ((J.J y).comp (tangentCoordChange 𝓘(ℝ, E) c y y))

lemma qJMat_eq_inTangentCoordinates {c y : Q} (hy : y ∈ (extChartAt 𝓘(ℝ, E) c).source) :
    qJMat J c y = inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id J.J c y := by
  rw [inTangentCoordinates_eq _ _ _ (by simpa using hy) (by simpa using hy)]
  rfl

/-- **`J` read in the chart at `c` is smooth on the chart domain.** -/
theorem contMDiffAt_qJMat {c y₁ : Q} (hy : y₁ ∈ (extChartAt 𝓘(ℝ, E) c).source) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞ (qJMat J c) y₁ := by
  let F : Q → TotalSpace (E →L[ℝ] E)
      (fun x : Q => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :=
    fun x => ⟨x, J.J x⟩
  have hF : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ F y₁ :=
    (contMDiffAt_hom_bundle F).2 ⟨contMDiffAt_id, J.smooth y₁⟩
  let e := trivializationAt (E →L[ℝ] E)
      (fun x : Q => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) c
  have he : F y₁ ∈ e.source := by
    simp only [e, hom_trivializationAt_source]
    exact ⟨by simpa using hy, by simpa using hy⟩
  refine ((e.contMDiffAt_iff he).1 hF).2.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_source c).mem_nhds hy] with x hx
  rw [qJMat_eq_inTangentCoordinates J hx]
  rfl

lemma tcc_qJMat {c y : Q} (hy : y ∈ (extChartAt 𝓘(ℝ, E) c).source) (v : E) :
    qJMat J c y (tangentCoordChange 𝓘(ℝ, E) y c y v) =
      tangentCoordChange 𝓘(ℝ, E) y c y (J.J y v) := by
  simp only [qJMat, ContinuousLinearMap.comp_apply]
  rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hy⟩, mem_extChartAt_source _⟩,
    tangentCoordChange_self (mem_extChartAt_source _)]

variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → Q}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

include hT hu in
/-- `J` along `u`, read in the chart at `u(z)` along the disc of `(z, ε)`, is smooth where `u`
of the disc point lies in that chart. -/
theorem contDiffOn_qJMat_disc (z : X.S) (ε : ℝ) :
    ContDiffOn ℝ ∞ (fun p => qJMat J (u z) (u (X.discPt z ε p)))
      {p | u (X.discPt z ε p) ∈ (extChartAt 𝓘(ℝ, E) (u z)).source} := by
  intro p hp
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun p => qJMat J (u z) (u (X.discPt z ε p))) p :=
    (contMDiffAt_qJMat J hp).comp p ((hu.comp (contMDiff_discPt hT z ε)) p)
  exact (contMDiffAt_iff_contDiffAt.1 h1).contDiffWithinAt

end QJMat

end GWMemoir
