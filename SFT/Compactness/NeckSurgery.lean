import GWMemoir.General.CompactnessContractionLimits
import GWMemoir.General.BubbleTreeAttach
import GWMemoir.General.CompactnessChangeOfDisks

/-!
# No area is lost in the necks: removal and insertion of a sphere

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.  Surfaces `Y_n` are glued surfaces of a noded surface `X`, with parameters which tend to `0` (`GluedSeq`), and `ν_n` is a measure
on `Y_n`; in the application it is the `ω`-area of a curve.  The property that no area is lost in the necks speaks of the images of the necks in `Y_n` only.  It does not depend on the presentation, and it is preserved if a sphere without area is
removed and if a sphere is put in at a given depth of a neck.  The statements and the proofs are ours.

* `neckImage D x χ n ρ`: the image in `Y_n` of the neck `|c_n|/ρ < |z| < ρ` at `x`; for `c_n = 0` it is a punctured disc.
* `NoLossAt`, `NoNeckLoss`: for each `ε` there is `ρ` such that the area of the neck is less than `ε` for large `n`, at the nodal points and at the marked points.
* `NoNeckLoss.of_closeTo`: the property does not depend on the presentation.
* **`NoNeckLoss.of_detaches`**: the removal of a sphere whose parts without special points lose their area.
* `neckImage_attach_base`, `neckImage_attach_infty`, `neckImage_attach_zero`, **`neckImage_subset_attach`**: the two necks at a sphere which is put in at the depth `r_n` lie in the old neck, and the old neck is their union with a compact part of the sphere.
* **`NoNeckLoss.attach`**: the insertion of a sphere.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff ENNReal
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Compactness

variable {m : ℕ} {Y : ℕ → NodalSurface m}

/-! ## 1. The necks and their area -/

/-- **The neck at `x`** in the coordinate `χ`, as a subset of `Y_n`. -/
def neckImage (D : GluedSeq Y) (x : D.X.S) (χ : OpenPartialHomeomorph D.X.S ℂ) (n : ℕ) (ρ : ℝ) : Set (Y n).S :=
  (fun z => D.toY n (χ.symm z)) '' annulus (‖parAt x (D.c n)‖ / ρ) ρ

theorem annulus_div_mono {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hab : a ≤ b) : annulus (c / a) a ⊆ annulus (c / b) b := fun _ hz =>
  ⟨(div_le_div_of_nonneg_left hc ha hab).trans_lt hz.1, hz.2.trans_le hab⟩

theorem annulus_node (D : GluedSeq Y) (y : nodalPts D.X) (n : ℕ) (ρ : ℝ) : annulus (‖parAt y.1 (D.c n)‖ / ρ) ρ = annulus (‖(D.c n).at' y‖ / ρ) ρ := by
  rw [parAt_of_eq y.1 _ rfl]

theorem mem_annulus_marked (D : GluedSeq Y) (i : Fin m) (n : ℕ) {ρ : ℝ} {z : ℂ} (hz : z ≠ 0) (h : ‖z‖ < ρ) : z ∈ annulus (‖parAt (D.X.marked i) (D.c n)‖ / ρ) ρ := by
  refine ⟨?_, h⟩
  rw [parAt_of_notMem (GWMemoir.General.marked_not_mem_nodalPts i), norm_zero, zero_div]
  exact norm_pos_iff.2 hz

theorem neckImage_mono (D : GluedSeq Y) (x : D.X.S) (χ : OpenPartialHomeomorph D.X.S ℂ) (n : ℕ) {ρ ρ' : ℝ} (h0 : 0 < ρ) (h : ρ ≤ ρ') : neckImage D x χ n ρ ⊆ neckImage D x χ n ρ' :=
  image_mono (annulus_div_mono (norm_nonneg _) h0 h)

theorem exists_attachDisk_marked {X : NodalSurface m} (𝒟 : SmallDiskStructure X) (i : Fin m) : ∃ ψ, AttachDisk 𝒟 (X.marked i) ψ := by
  classical
  set C : Set X.S := 𝒟.union ∪ (range X.marked \ {X.marked i}) with hC
  have hCc : IsClosed C := SmallDiskStructure.isClosed_union.union ((finite_range _).subset sdiff_subset).isClosed
  have hxC : X.marked i ∉ C := by
    rintro (h | h)
    · obtain ⟨y, hy⟩ := SmallDiskStructure.mem_union.1 h
      exact 𝒟.marked y i ((attachDisk_nodal (𝒟 := 𝒟) y).norm_image.2 hy)
    · exact h.2 rfl
  obtain ⟨ψ, a1, a2, a3, a4, a5⟩ := exists_unit_chart (k := X.j) (X.marked i) (hCc.isOpen_compl.mem_nhds hxC)
  have hs : ψ.symm '' closedBall 0 1 ⊆ Cᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    exact a5 (ψ.map_target (a4 hz))
  exact ⟨ψ, ⟨a1.smooth, a1.smooth_symm, a1.holo⟩, a2, a3, a4, fun y hy => absurd (hy ▸ y.2) (GWMemoir.General.marked_not_mem_nodalPts i),
    fun y _ => disjoint_left.2 fun q hq hq' => hs hq' (Or.inl (SmallDiskStructure.mem_union.2 ⟨y, hq⟩)),
    fun j hj hq => hs hq (Or.inr ⟨mem_range_self j, hj⟩)⟩

variable [∀ n, MeasurableSpace (Y n).S]

/-- **No area is lost in the neck at `x`.** -/
def NoLossAt (D : GluedSeq Y) (ν : ∀ n, Measure (Y n).S) (x : D.X.S) (χ : OpenPartialHomeomorph D.X.S ℂ) : Prop :=
  LimMass (fun ρ n => ν n (neckImage D x χ n ρ)) 0

/-- **No area is lost in the necks**: at the nodal points, and in the punctured discs at the marked points. -/
structure NoNeckLoss (D : GluedSeq Y) (ν : ∀ n, Measure (Y n).S) : Prop where
  node : ∀ y : nodalPts D.X, NoLossAt D ν y.1 (D.𝒟.chart y)
  marked : ∀ i χ, AttachDisk D.𝒟 (D.X.marked i) χ → NoLossAt D ν (D.X.marked i) χ

variable {ν : ∀ n, Measure (Y n).S}

/-- Images of necks which lie in a neck without loss. -/
theorem NoLossAt.of_subset {D D' : GluedSeq Y} {p : D.X.S} {q : D'.X.S} {φ : OpenPartialHomeomorph D.X.S ℂ} {χ : OpenPartialHomeomorph D'.X.S ℂ} (h : NoLossAt D ν p φ)
    (hs : ∀ n ρ, 0 < ρ → ρ ≤ 1 → neckImage D' q χ n ρ ⊆ neckImage D p φ n ρ) : NoLossAt D' ν q χ := LimMass.zero_of fun c hc => by
  obtain ⟨ρ, hρ, h1⟩ := h.upper c hc
  refine ⟨min ρ 1, lt_min hρ one_pos, h1.mono fun n hn => (measure_mono ?_).trans_lt hn⟩
  exact (hs n _ (lt_min hρ one_pos) (min_le_right _ _)).trans (neckImage_mono D p φ n (lt_min hρ one_pos) (min_le_left _ _))

/-- **The punctured disc at a point which is not nodal** may be computed in another presentation, if the change is continuous at the point. -/
theorem NoLossAt.of_transfer {D D' : GluedSeq Y} {p : D.X.S} {q : D'.X.S} {φ : OpenPartialHomeomorph D.X.S ℂ} {χ : OpenPartialHomeomorph D'.X.S ℂ} (hφ : AttachDisk D.𝒟 p φ) (hχ : AttachDisk D'.𝒟 q χ)
    (hp : p ∉ nodalPts D.X) (hν : ∀ n y, ν n {y} = 0) {F : ℕ × D'.X.S → D.X.S} (hF : Tendsto F (atTop ×ˢ 𝓝 q) (𝓝 p))
    (hFe : ∀ᶠ z in atTop ×ˢ 𝓝 q, D.toY z.1 (F z) = D'.toY z.1 z.2) (h : NoLossAt D ν p φ) : NoLossAt D' ν q χ := LimMass.zero_of fun c hc => by
  obtain ⟨ρ, hρ, h1⟩ := h.upper c hc
  have hO : φ.source ∩ φ ⁻¹' ball 0 ρ ∈ 𝓝 p := (φ.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hφ.mem, by rw [mem_preimage, hφ.zero]; exact mem_ball_self hρ⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 ((hF.eventually hO).and hFe)
  have hχ0 : Tendsto χ.symm (𝓝 0) (𝓝 q) := by
    have := (χ.continuousAt_symm (hχ.target (mem_closedBall_self zero_le_one))).tendsto
    rwa [hχ.symm_zero] at this
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 (hχ0.eventually hB)
  refine ⟨r, hr, ?_⟩
  filter_upwards [hA, h1] with n hn h2
  have hs : neckImage D' q χ n r ⊆ neckImage D p φ n ρ ∪ {D.toY n p} := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨⟨e1, e2⟩, e3⟩ := hAB hn (hrB (mem_ball_zero_iff.2 hw.2))
    dsimp only at e1 e2 e3 ⊢
    rw [← e3]
    by_cases h0 : φ (F (n, χ.symm w)) = 0
    · refine Or.inr ?_
      rw [mem_singleton_iff, ← φ.left_inv e1, h0, hφ.symm_zero]
    · refine Or.inl ⟨φ (F (n, χ.symm w)), ⟨?_, mem_ball_zero_iff.1 e2⟩, by dsimp only; rw [φ.left_inv e1]⟩
      rw [parAt_of_notMem hp, norm_zero, zero_div]
      exact norm_pos_iff.2 h0
  calc ν n (neckImage D' q χ n r) ≤ ν n (neckImage D p φ n ρ) + ν n {D.toY n p} := (measure_mono hs).trans (measure_union_le _ _)
    _ < c := by rw [hν, add_zero]; exact h2

private theorem exists_small' (N : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ ε' : ℝ≥0∞, 0 < ε' ∧ (N : ℝ≥0∞) * ε' ≤ ε := by
  refine ⟨ε / (N + 1), ENNReal.div_pos hε.ne' (by simp), ?_⟩
  rw [← mul_div_assoc, mul_comm]
  exact ENNReal.div_le_of_le_mul (mul_le_mul' le_rfl (by simp))

/-- Finitely many necks without loss, with one radius. -/
theorem exists_common_radius (D : GluedSeq Y) {ι : Type*} [Finite ι] (p : ι → D.X.S) (φ : ι → OpenPartialHomeomorph D.X.S ℂ) (h : ∀ i, NoLossAt D ν (p i) (φ i)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ᶠ n in atTop, ν n (⋃ i, neckImage D (p i) (φ i) n ρ) ≤ ε := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨ε', hε', hle⟩ := exists_small' (Fintype.card ι) hε
  choose r hr hre using fun i => (h i).upper ε' hε'
  obtain ⟨ρ, hρ, hρ1, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ i, ρ ≤ r i := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, le_rfl, fun i => hι.elim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min r
      exact ⟨min 1 (r i₀), lt_min one_pos (hr i₀), min_le_left _ _, fun i => (min_le_right _ _).trans (hi₀ i)⟩
  refine ⟨ρ, hρ, hρ1, (eventually_all.2 hre).mono fun n hn => ?_⟩
  calc ν n (⋃ i, neckImage D (p i) (φ i) n ρ) ≤ ∑ i, ν n (neckImage D (p i) (φ i) n ρ) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : ι, ε' := Finset.sum_le_sum fun i _ => (measure_mono (neckImage_mono D _ _ n hρ (hρr i))).trans (hn i).le
    _ ≤ ε := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hle

/-! ## 2. Another presentation -/

section CloseTo

variable {X : NodalSurface m} {P P₁ : GluedPresentation X Y}

/-- **The property does not depend on the presentation.** -/
theorem NoNeckLoss.of_closeTo (h : NoNeckLoss P.toGluedSeq ν) (hν : ∀ n y, ν n {y} = 0) (hc : P.CloseTo P₁) : NoNeckLoss P₁.toGluedSeq ν where
  node x := LimMass.zero_of fun c hc' => by
    obtain ⟨c', hc0, hcc⟩ := exists_between hc'
    obtain ⟨ρ', hρ', hρ1, h1⟩ := exists_common_radius P.toGluedSeq (fun z : nodalPts X => z.1) (fun z => P.𝒟.chart z) h.node hc0
    obtain ⟨ρ, hρ, -, h2⟩ := hc.exists_neck_subset hρ' hρ1 x
    refine ⟨ρ, hρ, ?_⟩
    filter_upwards [h1, h2] with n h1 h2
    refine ((measure_mono ?_).trans h1).trans_lt hcc
    rintro _ ⟨w, hw, rfl⟩
    have hw' : w ∈ annulus (‖(P₁.c n).at' x‖ / ρ) ρ := (annulus_node P₁.toGluedSeq x n ρ).subset hw
    obtain ⟨z, v, hv, hvw⟩ := h2 w (norm_pos_iff.1 ((div_nonneg (norm_nonneg _) hρ.le).trans_lt hw.1)) hw'
    exact mem_iUnion.2 ⟨z, v, (annulus_node P.toGluedSeq z n ρ').superset hv, hvw⟩
  marked i χ hχ := by
    obtain ⟨φ, hφ⟩ := exists_attachDisk_marked P.𝒟 i
    obtain ⟨F, hF, hFe⟩ := hc.symm _ (GWMemoir.General.marked_not_mem_nodalPts i)
    exact (h.marked i φ hφ).of_transfer (D := P.toGluedSeq) (D' := P₁.toGluedSeq) hφ hχ (GWMemoir.General.marked_not_mem_nodalPts i) hν (F := F) hF hFe

end CloseTo

/-! ## 3. Removal of a sphere -/

section Detach

variable {X : NodalSurface m} {x : X.S} {P : GluedPresentation (attach X x) Y} {R : GluedPresentation X Y}

/-- **The neck at `x₀` after the sphere is removed**, if the area of the sphere without its special points tends to `0`, locally. -/
theorem NoNeckLoss.detachedAt (h : NoNeckLoss P.toGluedSeq ν) (hd : P.Detaches R)
    (hS : ∀ s : S2, (Sum.inr s : X.S ⊕ S2) ∉ nodalPts (attach X x) → (Sum.inr s : X.S ⊕ S2) ∉ range (attach X x).marked → ∃ O ∈ 𝓝 s, Tendsto (fun n => ν n ((fun s => P.toY n (Sum.inr s : X.S ⊕ S2)) '' O)) atTop (𝓝 0))
    (hν : ∀ n y, ν n {y} = 0) {x₀ : X.S} {χ : OpenPartialHomeomorph X.S ℂ} (hχ : AttachDisk R.𝒟 x₀ χ) (hx₀ : x₀ ∈ nodalPts X ∨ x₀ = x) : NoLossAt R.toGluedSeq ν x₀ χ := LimMass.zero_of fun c hc => by
  classical
  obtain ⟨c', hc0, hcc⟩ := exists_between hc
  have h3 : 0 < c' / 3 := ENNReal.div_pos hc0.ne' (by simp)
  obtain ⟨ρ', hρ', hρ1, h1⟩ := exists_common_radius P.toGluedSeq (fun z : nodalPts (attach X x) => z.1) (fun z => P.𝒟.chart z) h.node h3
  -- the discs at the marked points
  choose φ hφ using fun i => exists_attachDisk_marked P.𝒟 i
  obtain ⟨ρ₁, hρ₁, -, h2⟩ := exists_common_radius P.toGluedSeq (attach X x).marked φ (fun i => h.marked i _ (hφ i)) h3
  set O₁ : Set (X.S ⊕ S2) := ⋃ i, ((φ i).source ∩ φ i ⁻¹' ball 0 ρ₁) with hO₁
  have hO₁o : IsOpen O₁ := isOpen_iUnion fun i => (φ i).isOpen_inter_preimage isOpen_ball
  have hO₁s : ∀ n, P.toY n '' O₁ ⊆ (⋃ i, neckImage P.toGluedSeq ((attach X x).marked i) (φ i) n ρ₁) ∪ ⋃ i, {P.toY n ((attach X x).marked i)} := by
    rintro n _ ⟨q, hq, rfl⟩
    obtain ⟨i, q1, q2⟩ := mem_iUnion.1 hq
    by_cases h0 : φ i q = 0
    · exact Or.inr (mem_iUnion.2 ⟨i, by rw [mem_singleton_iff, ← (hφ i).symm_zero, ← h0, (φ i).left_inv q1]⟩)
    · refine Or.inl (mem_iUnion.2 ⟨i, φ i q, mem_annulus_marked P.toGluedSeq i n h0 (mem_ball_zero_iff.1 q2), ?_⟩)
      · change P.toY n ((φ i).symm (φ i q)) = _
        rw [(φ i).left_inv q1]
  -- the rest of the sphere
  set K : Set S2 := P.spherePart ρ' \ Sum.inr ⁻¹' O₁ with hK
  have hKc : IsCompact K := (P.isCompact_spherePart ρ').diff (hO₁o.preimage continuous_inr)
  have hK1 : ∀ s ∈ K, ∃ O ∈ 𝓝 s, Tendsto (fun n => ν n ((fun s => P.toY n (Sum.inr s : X.S ⊕ S2)) '' O)) atTop (𝓝 0) := fun s hs =>
    hS s (GluedPresentation.inr_notMem_nodalPts_of_spherePart hρ' hs.1) fun ⟨i, hi⟩ => hs.2 (mem_iUnion.2 ⟨i, by
      rw [← hi]; exact ⟨(hφ i).mem, mem_ball_zero_iff.2 (by rw [(hφ i).zero, norm_zero]; exact hρ₁)⟩⟩)
  choose! O hO hOt using hK1
  obtain ⟨t, htK, htc⟩ := hKc.elim_nhds_subcover O hO
  have h4 : Tendsto (fun n => ∑ s ∈ t, ν n ((fun s => P.toY n (Sum.inr s : X.S ⊕ S2)) '' O s)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum t fun s hs => hOt s (htK s hs)
  obtain ⟨ρ, hρ, -, hsub⟩ := hd.exists_neck_subset hρ' hρ1 hχ hx₀
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hsub, h1, h2, h4.eventually (gt_mem_nhds h3)] with n hn h1 h2 h4
  have hs : neckImage R.toGluedSeq x₀ χ n ρ ⊆ (⋃ z : nodalPts (attach X x), neckImage P.toGluedSeq z.1 (P.𝒟.chart z) n ρ') ∪
      (((⋃ i, neckImage P.toGluedSeq ((attach X x).marked i) (φ i) n ρ₁) ∪ ⋃ i, {P.toY n ((attach X x).marked i)}) ∪ ⋃ s ∈ t, (fun s => P.toY n (Sum.inr s : X.S ⊕ S2)) '' O s) := by
    rintro _ ⟨w, hw, rfl⟩
    rcases hn w (norm_pos_iff.1 ((div_nonneg (norm_nonneg _) hρ.le).trans_lt hw.1)) hw with ⟨z, v, hv, hvw⟩ | ⟨s, hs, hsw⟩
    · exact Or.inl (mem_iUnion.2 ⟨z, v, (annulus_node P.toGluedSeq z n ρ').superset hv, hvw⟩)
    · refine Or.inr ?_
      by_cases hs1 : (Sum.inr s : X.S ⊕ S2) ∈ O₁
      · exact Or.inl (hO₁s n ⟨_, hs1, hsw⟩)
      · obtain ⟨s₀, hs₀, hs₀'⟩ := mem_iUnion₂.1 (htc ⟨hs, hs1⟩)
        exact Or.inr (mem_iUnion₂.2 ⟨s₀, hs₀, s, hs₀', hsw⟩)
  have h5 : ν n (⋃ i, {P.toY n ((attach X x).marked i)}) = 0 := measure_iUnion_null fun i => hν n _
  calc ν n (neckImage R.toGluedSeq x₀ χ n ρ) ≤ c' / 3 + ((c' / 3 + 0) + c' / 3) :=
        (measure_mono hs).trans ((measure_union_le _ _).trans (add_le_add h1 ((measure_union_le _ _).trans
          (add_le_add ((measure_union_le _ _).trans (add_le_add h2 h5.le)) ((measure_biUnion_finset_le _ _).trans h4.le)))))
    _ = c' := by rw [add_zero, ← add_assoc, ENNReal.add_thirds]
    _ < c := hcc

/-- **Removal of a sphere**: no area is lost in the necks of the presentation without the sphere. -/
theorem NoNeckLoss.of_detaches (h : NoNeckLoss P.toGluedSeq ν) (hd : P.Detaches R)
    (hS : ∀ s : S2, (Sum.inr s : X.S ⊕ S2) ∉ nodalPts (attach X x) → (Sum.inr s : X.S ⊕ S2) ∉ range (attach X x).marked → ∃ O ∈ 𝓝 s, Tendsto (fun n => ν n ((fun s => P.toY n (Sum.inr s : X.S ⊕ S2)) '' O)) atTop (𝓝 0))
    (hν : ∀ n y, ν n {y} = 0) : NoNeckLoss R.toGluedSeq ν where
  node y := h.detachedAt hd hS hν (attachDisk_nodal y) (Or.inl y.2)
  marked i χ hχ := by
    change NoLossAt R.toGluedSeq ν (show R.toGluedSeq.X.S from X.marked i) χ
    by_cases hi : X.marked i = x
    · exact h.detachedAt hd hS hν hχ (Or.inr hi)
    have hm : (attach X x).marked i = Sum.inl (X.marked i) := attachPt_of_ne hi
    obtain ⟨φ, hφ⟩ := exists_attachDisk_marked P.𝒟 i
    have h1 := h.marked i φ hφ
    have hn := GWMemoir.General.marked_not_mem_nodalPts (X := attach X x) i
    have h2 : Tendsto (fun z : ℕ × X.S => (Sum.inl z.2 : X.S ⊕ S2)) (atTop ×ˢ 𝓝 (X.marked i)) (𝓝 ((attach X x).marked i)) := by
      rw [hm]; exact (continuous_inl.tendsto _).comp tendsto_snd
    refine h1.of_transfer (D := P.toGluedSeq) (D' := R.toGluedSeq) hφ hχ hn hν (F := fun z => Sum.inl z.2) h2 ?_
    filter_upwards [(tendsto_fst.prodMk h2).eventually (P.eventually_mem_dom hn)] with z hz using (hd z.1 z.2 hz).2.symm

end Detach

/-! ## 4. Insertion of a sphere at a given depth -/

section Attach

variable (D : GluedSeq Y) {x : D.X.S} {ψ : OpenPartialHomeomorph D.X.S ℂ} (l : SphereScale) (h : AttachDisk D.𝒟 x ψ)
  (hk : ∀ n, ∀ q ∈ ψ.symm '' closedBall 0 1, (D.k n).J q = D.X.j.J q) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr2 : ∀ n, r n < 1 / 2) (hc : ∀ n, l.1 * ‖parAt x (D.c n)‖ < r n)
  (hr0 : Tendsto r atTop (𝓝 0)) (har : Tendsto (fun n => ‖parAt x (D.c n)‖ / r n) atTop (𝓝 0))

/-- The points of `X` after the insertion. -/
theorem toY_attach_inl {n : ℕ} {q : D.X.S} (hq : (Sum.inl q : D.X.S ⊕ S2) ∈ (D.attach l h hk r hr hr2 hc hr0 har).𝒟.dom ((D.attach l h hk r hr hr2 hc hr0 har).c n)) :
    (D.attach l h hk r hr hr2 hc hr0 har).toY n (Sum.inl q : D.X.S ⊕ S2) = D.toY n q :=
  congrArg (fun p => (D.iso n).φ p) (attachIso_proj h (hr n) (hr2 n) (hc n) (D.agrees n) (hk n) hq)

/-- **The points of the sphere** are the points `z = r_n ζ` of the old neck. -/
theorem toY_attach_inr {n : ℕ} {p : S2} (hp : (Sum.inr p : D.X.S ⊕ S2) ∈ (D.attach l h hk r hr hr2 hc hr0 har).𝒟.dom ((D.attach l h hk r hr hr2 hc hr0 har).c n)) :
    (D.attach l h hk r hr hr2 hc hr0 har).toY n (Sum.inr p : D.X.S ⊕ S2) = D.toY n (ψ.symm (r n * zetaS p)) :=
  congrArg (fun p => (D.iso n).φ p) (attachIso_proj h (hr n) (hr2 n) (hc n) (D.agrees n) (hk n) hp)

/-- The parameter of the neck between `X` and the sphere. -/
theorem norm_parAt_attach_base (n : ℕ) : ‖parAt (X := (D.attach l h hk r hr hr2 hc hr0 har).X) (Sum.inl x : D.X.S ⊕ S2) ((D.attach l h hk r hr hr2 hc hr0 har).c n)‖ = 2 * r n := by
  refine (congrArg norm (parAt_base (x := x) (l := l) (hr := hr n) (hr2 := hr2 n) (hc := hc n))).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr n)]; norm_num

theorem norm_parAt_attach_infty (n : ℕ) : ‖parAt (X := (D.attach l h hk r hr hr2 hc hr0 har).X) (Sum.inr inftyS : D.X.S ⊕ S2) ((D.attach l h hk r hr hr2 hc hr0 har).c n)‖ = 2 * r n := by
  refine (congrArg norm (parAt_infty (x := x) (l := l) (hr := hr n) (hr2 := hr2 n) (hc := hc n))).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr n)]; norm_num

/-- The parameter of the other neck at the sphere.  The product of the two parameters is `2 l |c_n|`: the lengths of the two necks add up to the length of the old neck, up to a constant. -/
theorem norm_parAt_attach_zero (n : ℕ) : ‖parAt (X := (D.attach l h hk r hr hr2 hc hr0 har).X) (Sum.inr zeroS : D.X.S ⊕ S2) ((D.attach l h hk r hr hr2 hc hr0 har).c n)‖ = l.1 * ‖parAt x (D.c n)‖ / r n :=
  norm_parAt_zero (hr := hr n) (hr2 := hr2 n) (hc := hc n)

private theorem lt_of_div_lt' {a ρ t : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (h1 : ρ ≤ 1) (h : a / ρ < t) : a < t :=
  (le_div_self ha hρ h1).trans_lt h

include hc in
private theorem parAt_le (n : ℕ) : ‖parAt x (D.c n)‖ ≤ r n := by
  have := hc n; nlinarith [l.2, norm_nonneg (parAt x (D.c n))]

/-- The point `z` of the new neck at `x` is the point `z` of the old neck. -/
theorem toY_attach_base {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) {w : ℂ} (hw : w ∈ annulus (2 * r n / ρ) ρ) :
    (D.attach l h hk r hr hr2 hc hr0 har).toY n (Sum.inl (ψ.symm w) : D.X.S ⊕ S2) = D.toY n (ψ.symm w) :=
  toY_attach_inl D l h hk r hr hr2 hc hr0 har ((attachDisk_base (l := l) h).mem_dom (hw.2.trans_le h1) (Or.inl
    ((norm_parAt_attach_base D l h hk r hr hr2 hc hr0 har n).trans_lt (lt_of_div_lt' (by linarith [hr n]) hρ h1 hw.1))))

/-- The point `ζ = 2 / w` of the sphere, near `ζ = ∞`, is the point `z = 2 r_n / w` of the old neck. -/
theorem toY_attach_infty {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) {w : ℂ} (hw : w ∈ annulus (2 * r n / ρ) ρ) :
    (D.attach l h hk r hr hr2 hc hr0 har).toY n ((chartInr (scl twoScale etaS) : OpenPartialHomeomorph (D.X.S ⊕ S2) ℂ).symm w) = D.toY n (ψ.symm (2 * r n / w)) := by
  have hw0 : w ≠ 0 := norm_pos_iff.1 ((div_nonneg (by linarith [hr n]) hρ.le).trans_lt hw.1)
  have h2 := toY_attach_inr D l h hk r hr hr2 hc hr0 har (n := n) (p := (scl twoScale etaS).symm w) ((attachDisk_infty (l := l) h).mem_dom (hw.2.trans_le h1) (Or.inl
    ((norm_parAt_attach_infty D l h hk r hr hr2 hc hr0 har n).trans_lt (lt_of_div_lt' (by linarith [hr n]) hρ h1 hw.1))))
  refine h2.trans (congrArg (fun z => D.toY n (ψ.symm z)) ?_)
  have h3 : w / (twoScale.1 : ℂ) ≠ 0 := div_ne_zero hw0 (by simp [twoScale])
  rw [scl_symm, etaS_symm_of_ne h3, zetaS_symm_apply]
  simp only [twoScale, Complex.ofReal_ofNat]
  field_simp

/-- The point `ζ = w / l` of the sphere, near `ζ = 0`, is the point `z = r_n w / l` of the old neck. -/
theorem toY_attach_zero {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) {w : ℂ} (hw : w ∈ annulus (l.1 * ‖parAt x (D.c n)‖ / r n / ρ) ρ) :
    (D.attach l h hk r hr hr2 hc hr0 har).toY n ((chartInr (scl l zetaS) : OpenPartialHomeomorph (D.X.S ⊕ S2) ℂ).symm w) = D.toY n (ψ.symm (r n * (w / l.1))) := by
  have h2 := toY_attach_inr D l h hk r hr hr2 hc hr0 har (n := n) (p := (scl l zetaS).symm w) ((attachDisk_zero (l := l) h).mem_dom (hw.2.trans_le h1) (Or.inl
    ((norm_parAt_attach_zero D l h hk r hr hr2 hc hr0 har n).trans_lt (lt_of_div_lt' (div_nonneg (mul_nonneg l.pos.le (norm_nonneg _)) (hr n).le) hρ h1 hw.1))))
  refine h2.trans (congrArg (fun z => D.toY n (ψ.symm z)) ?_)
  rw [scl_symm, zetaS_symm_apply]

theorem neckImage_attach_base (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) :
    neckImage (D.attach l h hk r hr hr2 hc hr0 har) (Sum.inl x : D.X.S ⊕ S2) (chartInl ψ) n ρ ⊆ neckImage D x ψ n ρ := by
  rintro _ ⟨w, hw, rfl⟩
  rw [norm_parAt_attach_base] at hw
  refine ⟨w, ⟨lt_of_le_of_lt ?_ hw.1, hw.2⟩, (toY_attach_base D l h hk r hr hr2 hc hr0 har hρ h1 hw).symm⟩
  exact div_le_div_of_nonneg_right (by linarith [parAt_le D l r hc n, hr n]) hρ.le

theorem neckImage_attach_infty (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) :
    neckImage (D.attach l h hk r hr hr2 hc hr0 har) (Sum.inr inftyS : D.X.S ⊕ S2) (chartInr (scl twoScale etaS)) n ρ ⊆ neckImage D x ψ n ρ := by
  rintro _ ⟨w, hw, rfl⟩
  rw [norm_parAt_attach_infty] at hw
  have hr' := hr n
  have hw0 : 0 < ‖w‖ := (div_nonneg (by linarith) hρ.le).trans_lt hw.1
  have h3 : ‖(2 * r n / w : ℂ)‖ = 2 * r n / ‖w‖ := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr']; norm_num
  refine ⟨2 * r n / w, ⟨?_, ?_⟩, (toY_attach_infty D l h hk r hr hr2 hc hr0 har hρ h1 hw).symm⟩
  · rw [h3]
    calc ‖parAt x (D.c n)‖ / ρ ≤ 2 * r n / ρ := div_le_div_of_nonneg_right (by linarith [parAt_le D l r hc n]) hρ.le
      _ < 2 * r n / ‖w‖ := div_lt_div_of_pos_left (by linarith) hw0 hw.2
  · rw [h3, div_lt_comm₀ hw0 hρ]; exact hw.1

theorem neckImage_attach_zero (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) :
    neckImage (D.attach l h hk r hr hr2 hc hr0 har) (Sum.inr zeroS : D.X.S ⊕ S2) (chartInr (scl l zetaS)) n ρ ⊆ neckImage D x ψ n ρ := by
  rintro _ ⟨w, hw, rfl⟩
  rw [norm_parAt_attach_zero] at hw
  have hr' := hr n
  have hl := l.pos
  have h3 : ‖(r n * (w / l.1) : ℂ)‖ = r n / l.1 * ‖w‖ := by
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr', abs_of_pos hl]; ring
  refine ⟨r n * (w / l.1), ⟨?_, ?_⟩, (toY_attach_zero D l h hk r hr hr2 hc hr0 har hρ h1 hw).symm⟩
  · rw [h3]
    calc ‖parAt x (D.c n)‖ / ρ = r n / l.1 * (l.1 * ‖parAt x (D.c n)‖ / r n / ρ) := by field_simp
      _ < r n / l.1 * ‖w‖ := mul_lt_mul_of_pos_left hw.1 (div_pos hr' hl)
  · rw [h3]
    have h4 : r n / l.1 ≤ 1 := (div_le_one hl).2 (by linarith [hr2 n, l.2])
    exact (mul_le_of_le_one_left (norm_nonneg _) h4).trans_lt hw.2

/-- **The old neck is the union of the two new necks and the compact part `ρ/l ≤ |ζ| ≤ 2/ρ` of the sphere.** -/
theorem neckImage_subset_attach (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) :
    neckImage D x ψ n ρ ⊆ neckImage (D.attach l h hk r hr hr2 hc hr0 har) (Sum.inl x : D.X.S ⊕ S2) (chartInl ψ) n ρ ∪
      neckImage (D.attach l h hk r hr hr2 hc hr0 har) (Sum.inr zeroS : D.X.S ⊕ S2) (chartInr (scl l zetaS)) n ρ ∪
      (fun ζ : ℂ => D.toY n (ψ.symm (r n * ζ))) '' {ζ | ρ / l.1 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2 / ρ} := by
  rintro _ ⟨w, hw, rfl⟩
  have hr' := hr n
  have hl := l.pos
  have hrc : (r n : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
  have hlc : (l.1 : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have h3 : ‖(w / r n : ℂ)‖ = ‖w‖ / r n := by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr']
  by_cases a1 : 2 * r n / ρ < ‖w‖
  · have hw' : w ∈ annulus (2 * r n / ρ) ρ := ⟨a1, hw.2⟩
    exact Or.inl (Or.inl ⟨w, by rw [norm_parAt_attach_base]; exact hw', toY_attach_base D l h hk r hr hr2 hc hr0 har hρ h1 hw'⟩)
  by_cases a2 : ‖w‖ / r n < ρ / l.1
  · have h4 : ‖(l.1 * (w / r n) : ℂ)‖ = l.1 * (‖w‖ / r n) := by rw [l.norm_mul, h3]
    have hw' : (l.1 * (w / r n) : ℂ) ∈ annulus (l.1 * ‖parAt x (D.c n)‖ / r n / ρ) ρ := by
      refine ⟨?_, ?_⟩
      · rw [h4]
        calc l.1 * ‖parAt x (D.c n)‖ / r n / ρ = l.1 * (‖parAt x (D.c n)‖ / ρ / r n) := by field_simp
          _ < l.1 * (‖w‖ / r n) := mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hw.1 hr') hl
      · rw [h4, mul_comm]; exact (lt_div_iff₀ hl).1 a2
    refine Or.inl (Or.inr ⟨l.1 * (w / r n), by rw [norm_parAt_attach_zero]; exact hw', (toY_attach_zero D l h hk r hr hr2 hc hr0 har hρ h1 hw').trans ?_⟩)
    refine congrArg (fun z => D.toY n (ψ.symm z)) ?_
    field_simp
  · refine Or.inr ⟨w / r n, ⟨by rw [h3]; exact not_lt.1 a2, ?_⟩, congrArg (fun z => D.toY n (ψ.symm z)) ?_⟩
    · rw [h3, div_le_iff₀ hr']
      calc ‖w‖ ≤ 2 * r n / ρ := not_lt.1 a1
        _ = 2 / ρ * r n := by ring
    · field_simp

/-- **Insertion of a sphere**: no area is lost in the necks of the new presentation. -/
theorem NoNeckLoss.attach (hD : NoNeckLoss D ν) (hx : x ∈ nodalPts D.X ∨ x ∈ range D.X.marked) (hν : ∀ n y, ν n {y} = 0) : NoNeckLoss (D.attach l h hk r hr hr2 hc hr0 har) ν := by
  have hxψ : NoLossAt D ν x ψ := by
    rcases hx with hx | ⟨i, rfl⟩
    · have := hD.node ⟨x, hx⟩
      rwa [h.nodal ⟨x, hx⟩ rfl] at this
    · exact hD.marked i ψ h
  refine ⟨fun y => ?_, fun i χ hχ => ?_⟩
  · rcases nodal_cases x y with rfl | rfl | ⟨y, rfl⟩
    · have h1 : (D.attach l h hk r hr hr2 hc hr0 har).𝒟.chart (nodeBase D.X x) = chartInl ψ := attachChart_base D.𝒟 x ψ l
      rw [h1]
      exact hxψ.of_subset fun n ρ => neckImage_attach_base D l h hk r hr hr2 hc hr0 har n
    · have h1 : (D.attach l h hk r hr hr2 hc hr0 har).𝒟.chart (nodeInfty D.X x) = chartInr (scl twoScale etaS) := attachChart_infty D.𝒟 x ψ l
      rw [h1]
      exact hxψ.of_subset fun n ρ => neckImage_attach_infty D l h hk r hr hr2 hc hr0 har n
    · by_cases hy : y.1 = x
      · have h1 : (D.attach l h hk r hr hr2 hc hr0 har).𝒟.chart (nodeOld x y) = chartInr (scl l zetaS) := attachChart_old_eq D.𝒟 x ψ l hy
        rw [h1, nodeOld_of_eq hy]
        exact hxψ.of_subset fun n ρ => neckImage_attach_zero D l h hk r hr hr2 hc hr0 har n
      · have h1 : (D.attach l h hk r hr hr2 hc hr0 har).𝒟.chart (nodeOld x y) = chartInl (D.𝒟.chart y) := attachChart_old_ne D.𝒟 x ψ l hy
        rw [h1, nodeOld_of_ne hy]
        refine (hD.node y).of_subset fun n ρ hρ hρ1 => ?_
        have h2 : ‖parAt y.1 (D.c n)‖ ≤ ‖parAt (X := (D.attach l h hk r hr hr2 hc hr0 har).X) (Sum.inl y.1 : D.X.S ⊕ S2) ((D.attach l h hk r hr hr2 hc hr0 har).c n)‖ := by
          by_cases hp : (partner y).1 = x
          · refine le_of_le_of_eq ?_ (norm_parAt_partner (hr := hr n) (hr2 := hr2 n) (hc := hc n) hp).symm
            rw [parAt_of_eq y.1 _ (y := y) rfl, parAt_of_eq x _ hp, PlumbingPar.at_partner, le_div_iff₀ (hr n), mul_comm]
            exact mul_le_mul_of_nonneg_right (by linarith [hr2 n, l.2]) (norm_nonneg _)
          · refine le_of_eq (congrArg norm (parAt_inl (hr := hr n) (hr2 := hr2 n) (hc := hc n) hy fun y' hy' => ?_).symm)
            rwa [show y' = y from Subtype.ext hy']
        have h3 := attachDisk_nodal (𝒟 := (D.attach l h hk r hr hr2 hc hr0 har).𝒟) (nodeOld x y)
        rw [h1, nodeOld_of_ne hy] at h3
        rintro _ ⟨w, hw, rfl⟩
        refine ⟨w, ⟨(div_le_div_of_nonneg_right h2 hρ.le).trans_lt hw.1, hw.2⟩, (toY_attach_inl D l h hk r hr hr2 hc hr0 har (h3.mem_dom (hw.2.trans_le hρ1) (Or.inl ?_))).symm⟩
        exact lt_of_div_lt' (norm_nonneg _) hρ hρ1 hw.1
  · by_cases hi : D.X.marked i = x
    · have hm : (D.attach l h hk r hr hr2 hc hr0 har).X.marked i = Sum.inr zeroS := by
        change attachPt D.X x (D.X.marked i) = _; rw [hi, attachPt_self]
      have h1 : NoLossAt (D.attach l h hk r hr hr2 hc hr0 har) ν (Sum.inr zeroS : D.X.S ⊕ S2) (chartInr (scl l zetaS)) :=
        hxψ.of_subset fun n ρ => neckImage_attach_zero D l h hk r hr hr2 hc hr0 har n
      have hn := GWMemoir.General.marked_not_mem_nodalPts (X := (D.attach l h hk r hr hr2 hc hr0 har).X) i
      rw [hm] at hn hχ ⊢
      exact h1.of_transfer (attachDisk_zero (l := l) h) hχ hn hν (F := fun z => z.2) tendsto_snd (Eventually.of_forall fun _ => rfl)
    · have hm : (D.attach l h hk r hr hr2 hc hr0 har).X.marked i = Sum.inl (D.X.marked i) := attachPt_of_ne hi
      have hn := GWMemoir.General.marked_not_mem_nodalPts (X := (D.attach l h hk r hr hr2 hc hr0 har).X) i
      obtain ⟨φ, hφ⟩ := exists_attachDisk_marked D.𝒟 i
      rw [hm] at hn hχ ⊢
      have h2 : Tendsto (Sum.elim id fun _ => x : D.X.S ⊕ S2 → D.X.S) (𝓝 (Sum.inl (D.X.marked i))) (𝓝 (D.X.marked i)) := (continuous_id.sumElim continuous_const).tendsto (Sum.inl (D.X.marked i))
      refine (hD.marked i φ hφ).of_transfer hφ hχ (GWMemoir.General.marked_not_mem_nodalPts i) hν (F := fun z => Sum.elim id (fun _ => x) z.2) (h2.comp tendsto_snd) ?_
      have h3 : ∀ᶠ z : ℕ × (D.X.S ⊕ S2) in atTop ×ˢ 𝓝 (Sum.inl (D.X.marked i)), z.2 ∈ range (Sum.inl : D.X.S → D.X.S ⊕ S2) := tendsto_snd.eventually (isOpen_range_inl.mem_nhds ⟨_, rfl⟩)
      filter_upwards [h3, (D.attach l h hk r hr hr2 hc hr0 har).eventually_mem_dom hn] with z ⟨q, hq⟩ hz
      rw [← hq] at hz ⊢
      exact (toY_attach_inl D l h hk r hr hr2 hc hr0 har hz).symm

end Attach

end SFT.Compactness
