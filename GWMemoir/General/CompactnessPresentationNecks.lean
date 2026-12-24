import GWMemoir.General.CompactnessPresentations

/-!
# The necks of two presentations of a sequence by glued surfaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Remark 4.10.  Let `Y_n` be noded surfaces with
two presentations as glued surfaces of the same noded surface, whose change converges to the identity off the nodal
points.  Then the thin necks of the second presentation lie in the thin necks of the first.  By the conformal
invariance of the energy, if no energy is lost in the necks of the first presentation, then no energy is lost in the
necks of the second.

## Main results

* `energy_le_sum_of_charts`: the energy on a set which is covered by the images of holomorphic charts.
* `GluedPresentation.exists_neckChart`: the coordinate of a neck.
* **`GluedPresentation.CloseTo.exists_neck_subset`**: the necks of the second presentation lie in those of the first.
* **`GluedPresentation.CloseTo.limMass`**: the vanishing of the neck energies does not depend on the presentation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter Metric Function

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}
variable {m : ℕ}

/-! ## 1. The energy and coverings by charts -/

/-- **The energy on a set which is covered by the images of holomorphic charts.** -/
theorem energy_le_sum_of_charts {Z : NodalSurface m} {U : Z.S → Q}
    (hU : ∀ φ, P1soHolChart Z φ → IsJHol J (fun z => U (φ.symm z)) φ.target)
    {φ : OpenPartialHomeomorph Z.S ℂ} (hφ : P1soHolChart Z φ) {A : Set ℂ} (hA : IsOpen A) (hAt : A ⊆ φ.target)
    {ι : Type*} [Fintype ι] {ψ : ι → OpenPartialHomeomorph Z.S ℂ} (hψ : ∀ i, P1soHolChart Z (ψ i))
    {B : ι → Set ℂ} (hB : ∀ i, IsOpen (B i)) (hBt : ∀ i, B i ⊆ (ψ i).target)
    (hc : ∀ z ∈ A, ∃ i, ∃ w ∈ B i, (ψ i).symm w = φ.symm z) :
    energy om J (fun z => U (φ.symm z)) A ≤ ∑ i, energy om J (fun z => U ((ψ i).symm z)) (B i) := by
  set T : ι → OpenPartialHomeomorph ℂ ℂ := fun i => φ.symm.trans (ψ i) with hT
  have hTs : ∀ i z, z ∈ (T i).source ↔ z ∈ φ.target ∧ φ.symm z ∈ (ψ i).source := fun i z => by
    rw [hT, OpenPartialHomeomorph.trans_source]; rfl
  set A' : ι → Set ℂ := fun i => A ∩ ((T i).source ∩ T i ⁻¹' B i) with hA'
  have hAo : ∀ i, IsOpen (A' i) := fun i => hA.inter ((T i).isOpen_inter_preimage (hB i))
  have hcov : A ⊆ ⋃ i, A' i := fun z hz => by
    obtain ⟨i, w, hw, hwz⟩ := hc z hz
    have h1 : φ.symm z ∈ (ψ i).source := hwz ▸ (ψ i).map_target (hBt i hw)
    refine mem_iUnion.2 ⟨i, hz, (hTs i z).2 ⟨hAt hz, h1⟩, ?_⟩
    change ψ i (φ.symm z) ∈ B i
    rw [← hwz, (ψ i).right_inv (hBt i hw)]; exact hw
  have hi : ∀ i, energy om J (fun z => U (φ.symm z)) (A' i) ≤ energy om J (fun z => U ((ψ i).symm z)) (B i) := by
    intro i
    have h1 : EqOn (fun z => U (φ.symm z)) (fun z => (fun w => U ((ψ i).symm w)) (T i z)) (A' i) := fun z hz => by
      change _ = U ((ψ i).symm (ψ i (φ.symm z)))
      rw [(ψ i).left_inv ((hTs i z).1 hz.2.1).2]
    rw [energy_congr (hAo i) h1]
    have hd : DifferentiableOn ℂ (T i) (T i).source := fun z hz =>
      (p1ua_trans_analyticAt hφ (hψ i) ((hTs i z).1 hz).1 ((hTs i z).1 hz).2).differentiableAt.differentiableWithinAt
    have hm : MapsTo (T i) (T i).source (ψ i).target := fun z hz => (ψ i).map_source ((hTs i z).1 hz).2
    rw [energy_comp_hol (hU _ (hψ i)) (ψ i).open_target (T i).open_source hd hm (hAo i).measurableSet
      (fun z hz => hz.2.1) ((T i).injOn.mono fun z hz => hz.2.1)]
    refine energy_mono _ ?_
    rintro _ ⟨z, hz, rfl⟩; exact hz.2.2
  calc energy om J (fun z => U (φ.symm z)) A ≤ energy om J (fun z => U (φ.symm z)) (⋃ i, A' i) := energy_mono _ hcov
    _ ≤ ∑' i, energy om J (fun z => U (φ.symm z)) (A' i) := MeasureTheory.lintegral_iUnion_le _ _
    _ = ∑ i, energy om J (fun z => U (φ.symm z)) (A' i) := tsum_fintype _
    _ ≤ _ := Finset.sum_le_sum fun i _ => hi i

/-! ## 2. The necks -/

namespace GluedPresentation

variable {X : NodalSurface m} {Y : ℕ → NodalSurface m} (P : GluedPresentation X Y) {P₁ : GluedPresentation X Y}

/-- The coordinate of the neck at a nodal point, in the surface `Y_n`. -/
theorem exists_neckChart (n : ℕ) (x : nodalPts X) : ∃ Φ : OpenPartialHomeomorph (Y n).S ℂ, P1soHolChart (Y n) Φ ∧
    {z | ‖(P.c n).at' x‖ < ‖z‖ ∧ ‖z‖ < 1} ⊆ Φ.target ∧
      ∀ z, Φ.symm z = P.toY n (P.𝒟.pt x z) := by
  have h1 := SmallDiskStructure.annulusChart_hol (c := P.c n) (x := x) (P.agrees n)
  have h2 := iso_holChart₂ (P.iso n).symm h1
  refine ⟨_, h2, fun z hz => ?_, fun z => rfl⟩
  rw [OpenPartialHomeomorph.trans_target]
  refine ⟨?_, trivial⟩
  change z ∈ (P.𝒟.annulusChart (P.c n) x).target
  have h3 := SmallDiskStructure.pt_mem_dom (𝒟 := P.𝒟) hz.1 hz.2.le
  have h4 := SmallDiskStructure.pt_mem_disk (𝒟 := P.𝒟) (x := x) hz.2.le hz.2
  have h5 : P.𝒟.proj (P.c n) (P.𝒟.pt x z) ∈ (P.𝒟.annulusChart (P.c n) x).source := by
    rw [SmallDiskStructure.annulusChart_source]; exact ⟨_, ⟨h3, h4⟩, rfl⟩
  have h6 := (P.𝒟.annulusChart (P.c n) x).map_source h5
  rwa [SmallDiskStructure.annulusChart_proj h3 h4, SmallDiskStructure.chart_pt hz.2.le] at h6

variable {P}

lemma toY_eq_iff {n : ℕ} {p q : X.S} (hp : p ∈ P.𝒟.dom (P.c n)) (hq : q ∈ P.𝒟.dom (P.c n)) :
    P.toY n p = P.toY n q ↔ p = q ∨ ∃ x, P.𝒟.RelAt (P.c n) x p q := by
  rw [← SmallDiskStructure.proj_eq_iff hp hq]
  exact (P.iso n).φ.injective.eq_iff

lemma toY_mem_nodalPts_iff {n : ℕ} {p : X.S} (hp : p ∈ P.𝒟.dom (P.c n)) :
    P.toY n p ∈ nodalPts (Y n) ↔ p ∈ nodalPts X := by
  rw [toY, mem_nodalPts_iso]
  constructor
  · intro h
    obtain ⟨y, h0, hy⟩ := (SmallDiskStructure.mem_nodalPts_glueC (P.agrees n)).1 h
    exact (SmallDiskStructure.proj_nodal_eq_iff h0 hp).1 hy ▸ y.2
  · intro h
    exact (SmallDiskStructure.mem_nodalPts_glueC (P.agrees n)).2
      ⟨⟨p, h⟩, (SmallDiskStructure.nodal_mem_dom_iff ⟨p, h⟩).1 hp, rfl⟩

variable (P) in
lemma exists_toY (n : ℕ) (ζ : (Y n).S) : ∃ p ∈ P.𝒟.dom (P.c n), P.toY n p = ζ := by
  obtain ⟨p, hp, h⟩ := GluingRel.exists_rep (G := P.𝒟.plumb (P.c n)) ((P.iso n).φ.symm ζ)
  refine ⟨p, hp, ?_⟩
  change (P.iso n).φ ((P.𝒟.plumb (P.c n)).proj p) = ζ
  rw [h]; exact (P.iso n).φ.apply_symm_apply ζ

/-- **The thin necks of the second presentation lie in the thin necks of the first.** -/
theorem CloseTo.exists_neck_subset (h : P.CloseTo P₁) {ρ' : ℝ} (hρ' : 0 < ρ') (hρ1 : ρ' ≤ 1) (x : nodalPts X) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ᶠ n in atTop, ∀ w : ℂ, w ≠ 0 → w ∈ annulus (‖(P₁.c n).at' x‖ / ρ) ρ →
      ∃ z : nodalPts X, ∃ v ∈ annulus (‖(P.c n).at' z‖ / ρ') ρ', P.toY n (P.𝒟.pt z v) = P₁.toY n (P₁.𝒟.pt x w) := by
  classical
  set good : ℕ × ℂ → Prop := fun t => ∃ z : nodalPts X, ∃ v ∈ annulus (‖(P.c t.1).at' z‖ / ρ') ρ',
    P.toY t.1 (P.𝒟.pt z v) = P₁.toY t.1 (P₁.𝒟.pt x t.2) with hgood
  set L : Filter (ℕ × ℂ) := (atTop ×ˢ 𝓝 0 ⊓ comap (fun t : ℕ × ℂ => (P₁.c t.1).at' x / t.2) (𝓝 0)) ⊓
    𝓟 {t | t.2 ≠ 0} with hL
  have key : ∀ᶠ t in L, good t := by
    refine mem_iff_ultrafilter.2 fun g hg => ?_
    change ∀ᶠ t in (g : Filter (ℕ × ℂ)), good t
    have g1 : Tendsto (fun t : ℕ × ℂ => t) g (atTop ×ˢ 𝓝 0) := hg.trans (inf_le_left.trans inf_le_left)
    have gn : Tendsto (fun t : ℕ × ℂ => t.1) g atTop := tendsto_fst.comp g1
    have gw : Tendsto (fun t : ℕ × ℂ => t.2) g (𝓝 0) := tendsto_snd.comp g1
    have gc : Tendsto (fun t : ℕ × ℂ => (P₁.c t.1).at' x / t.2) g (𝓝 0) :=
      tendsto_iff_comap.2 (hg.trans (inf_le_left.trans inf_le_right))
    have g0 : ∀ᶠ t in (g : Filter (ℕ × ℂ)), t.2 ≠ 0 := hg.trans inf_le_right (mem_principal_self _)
    have hpt0 : ∀ y : nodalPts X, Tendsto (P₁.𝒟.pt y) (𝓝 0) (𝓝 y.1) := fun y => by
      have := (SmallDiskStructure.contMDiffAt_pt (𝒟 := P₁.𝒟) (x := y) (z := 0) (by simp)).continuousAt.tendsto
      rwa [SmallDiskStructure.pt_zero] at this
    have small : ∀ {f : ℕ × ℂ → ℂ}, Tendsto f g (𝓝 0) → ∀ r : ℝ, 0 < r → ∀ᶠ t in (g : Filter (ℕ × ℂ)), ‖f t‖ < r :=
      fun {f} hf r hr => by
        have := hf.norm; rw [norm_zero] at this; exact this.eventually (gt_mem_nhds hr)
    -- the lifts to the second presentation
    have hq : ∀ᶠ t in (g : Filter (ℕ × ℂ)), P₁.𝒟.pt x t.2 ∈ P₁.𝒟.dom (P₁.c t.1) ∧ ‖t.2‖ < 1 := by
      filter_upwards [small gw 1 one_pos, small gc 1 one_pos, g0] with t a1 a2 a3
      rw [norm_div, div_lt_one (norm_pos_iff.2 a3)] at a2
      exact ⟨SmallDiskStructure.pt_mem_dom a2 a1.le, a1⟩
    -- limits of the lifts to the first presentation are nodal
    have claim : ∀ (p : ℕ × ℂ → X.S) (p₀ : X.S), (∀ᶠ t in (g : Filter (ℕ × ℂ)), P.toY t.1 (p t) =
        P₁.toY t.1 (P₁.𝒟.pt x t.2)) → Tendsto p g (𝓝 p₀) → p₀ ∈ nodalPts X := by
      intro p p₀ hp hlim
      by_contra hn
      obtain ⟨F, hF, hFe⟩ := h p₀ hn
      have b1 : Tendsto (fun t : ℕ × ℂ => (t.1, p t)) g (atTop ×ˢ 𝓝 p₀) := gn.prodMk hlim
      have b2 : Tendsto (fun t : ℕ × ℂ => F (t.1, p t)) g (𝓝 p₀) := hF.comp b1
      have b3 := (gn.prodMk b2).eventually (P₁.eventually_mem_dom hn)
      have b4 : ∀ᶠ t in (g : Filter (ℕ × ℂ)), F (t.1, p t) = P₁.𝒟.pt x t.2 ∨
          F (t.1, p t) = P₁.𝒟.pt (partner x) ((P₁.c t.1).at' x / t.2) := by
        filter_upwards [hp, b1.eventually hFe, b3, hq] with t c1 c2 c3 c4
        have c5 : P₁.toY t.1 (P₁.𝒟.pt x t.2) = P₁.toY t.1 (F (t.1, p t)) := (c2.trans c1).symm
        rcases (toY_eq_iff c4.1 c3).1 c5 with c6 | ⟨y, c6⟩
        · exact Or.inl c6.symm
        · obtain rfl : y = x := SmallDiskStructure.eq_of_mem (SmallDiskStructure.disk_subset_cdisk _ _ c6.2.1)
            (SmallDiskStructure.pt_mem_cdisk c4.2.le c4.2.le)
          right
          rw [c6.eq_trans, SmallDiskStructure.trans, SmallDiskStructure.chart_pt c4.2.le]
      rcases Ultrafilter.eventually_or.1 b4 with b5 | b5
      · exact hn (tendsto_nhds_unique (b2.congr' b5) ((hpt0 x).comp gw) ▸ x.2)
      · exact hn (tendsto_nhds_unique (b2.congr' b5) ((hpt0 (partner x)).comp gc) ▸ (partner x).2)
    choose p hpd hpe using fun t : ℕ × ℂ => P.exists_toY t.1 (P₁.toY t.1 (P₁.𝒟.pt x t.2))
    obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.ultrafilter_le_nhds (g.map p) (by simp)
    have hpl : Tendsto p g (𝓝 p₀) := hp₀
    have hz := claim p p₀ (Eventually.of_forall hpe) hpl
    set z : nodalPts X := ⟨p₀, hz⟩ with hzd
    have hsrc : ∀ᶠ t in (g : Filter (ℕ × ℂ)), p t ∈ P.𝒟.disk z ρ' :=
      hpl.eventually ((SmallDiskStructure.isOpen_disk z ρ').mem_nhds (SmallDiskStructure.self_mem_disk z hρ'))
    have hne : ∀ᶠ t in (g : Filter (ℕ × ℂ)), P.𝒟.chart z (p t) ≠ 0 := by
      filter_upwards [hsrc, hq, g0] with t c1 c2 c3 c4
      have c5 : p t = p₀ := by
        have := SmallDiskStructure.pt_chart c1.1
        rw [c4, SmallDiskStructure.pt_zero] at this; exact this.symm
      have c6 : P₁.𝒟.pt x t.2 ∈ nodalPts X := by
        rw [← toY_mem_nodalPts_iff c2.1, ← hpe t, toY_mem_nodalPts_iff (hpd t), c5]; exact hz
      have c7 : (⟨_, c6⟩ : nodalPts X) = x :=
        SmallDiskStructure.eq_of_nodal_mem (SmallDiskStructure.pt_mem_cdisk (𝒟 := P₁.𝒟) c2.2.le c2.2.le)
      have c8 := congrArg (fun y : nodalPts X => P₁.𝒟.chart x y.1) c7
      dsimp only at c8
      rw [SmallDiskStructure.chart_pt c2.2.le, P₁.𝒟.zero] at c8
      exact c3 c8
    rcases Ultrafilter.eventually_or.1 (Eventually.of_forall (f := (g : Filter (ℕ × ℂ))) fun t =>
      lt_or_ge (‖(P.c t.1).at' z‖ / ρ') ‖P.𝒟.chart z (p t)‖) with d | d
    · filter_upwards [d, hsrc] with t c1 c2
      exact ⟨z, P.𝒟.chart z (p t), ⟨c1, c2.2⟩, by rw [SmallDiskStructure.pt_chart c2.1]; exact hpe t⟩
    · exfalso
      have e1 : ∀ᶠ t in (g : Filter (ℕ × ℂ)), P.𝒟.RelAt (P.c t.1) z (p t) (P.𝒟.trans (P.c t.1) z (p t)) ∧
          ρ' ≤ ‖(P.c t.1).at' z / P.𝒟.chart z (p t)‖ := by
        filter_upwards [d, hsrc, hne] with t c1 c2 c3
        have c4 : 0 < ‖P.𝒟.chart z (p t)‖ := norm_pos_iff.2 c3
        have c5 : (P.c t.1).at' z ≠ 0 := fun c6 => by
          rw [c6, norm_zero, zero_div] at c1; exact absurd c1 (not_le.2 c4)
        have c7 : p t ∈ P.𝒟.disk z 1 := SmallDiskStructure.disk_mono hρ1 c2
        refine ⟨SmallDiskStructure.relAt_trans c5 c7 ((SmallDiskStructure.mem_dom_iff
          (SmallDiskStructure.disk_subset_cdisk _ _ c7)).1 (hpd t) c5), ?_⟩
        rw [norm_div, le_div_iff₀ c4]
        rw [le_div_iff₀ hρ'] at c1; linarith
      set p' : ℕ × ℂ → X.S := fun t => P.𝒟.trans (P.c t.1) z (p t) with hp'
      obtain ⟨p₁, -, hp₁⟩ := isCompact_univ.ultrafilter_le_nhds (g.map p') (by simp)
      have hpl' : Tendsto p' g (𝓝 p₁) := hp₁
      have e2 := claim p' p₁ (by
        filter_upwards [e1] with t c1
        rw [← hpe t]
        exact ((toY_eq_iff c1.1.mem_dom c1.1.symm.mem_dom).2 (Or.inr ⟨z, c1.1⟩)).symm) hpl'
      have e3 : ∀ᶠ t in (g : Filter (ℕ × ℂ)), p' t ∈ P.𝒟.cdisk (partner z) 1 ∧ p' t ∉ P.𝒟.disk (partner z) ρ' := by
        filter_upwards [e1] with t c1
        refine ⟨SmallDiskStructure.disk_subset_cdisk _ _ c1.1.2.2.1, fun c2 => ?_⟩
        have c3 := c1.1.2.2.2
        have c4 : P.𝒟.chart (partner z) (p' t) = (P.c t.1).at' z / P.𝒟.chart z (p t) := by
          rw [← c3, mul_div_cancel_left₀ _ c1.1.chart_ne_zero]
        have := c2.2
        rw [c4] at this
        exact absurd this (not_lt.2 c1.2)
      have e4 : p₁ ∈ P.𝒟.cdisk (partner z) 1 :=
        (SmallDiskStructure.isClosed_cdisk _ le_rfl).mem_of_tendsto hpl' (e3.mono fun t h => h.1)
      have e5 : p₁ ∉ P.𝒟.disk (partner z) ρ' :=
        (SmallDiskStructure.isOpen_disk _ _).isClosed_compl.mem_of_tendsto hpl' (e3.mono fun t h => h.2)
      have e6 : (⟨p₁, e2⟩ : nodalPts X) = partner z := SmallDiskStructure.eq_of_nodal_mem e4
      rw [← e6] at e5
      exact e5 (SmallDiskStructure.self_mem_disk (𝒟 := P.𝒟) ⟨p₁, e2⟩ hρ')
  obtain ⟨S₁, hS₁, S₂, hS₂, hS⟩ := mem_inf_iff_superset.1 key
  obtain ⟨S₃, hS₃, S₄, hS₄, hS'⟩ := mem_inf_iff_superset.1 hS₁
  obtain ⟨a, ha, b, hb, hab⟩ := eventually_prod_iff.1 (show ∀ᶠ t in atTop ×ˢ 𝓝 (0 : ℂ), t ∈ S₃ from hS₃)
  obtain ⟨r, hr, hrb⟩ := Metric.mem_nhds_iff.1 hb
  obtain ⟨N, hN, hNS⟩ := mem_comap.1 hS₄
  obtain ⟨r', hr', hrN⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨min 1 (min r r'), by positivity, min_le_left _ _, ha.mono fun n hn w hw0 hw => ?_⟩
  have hρ0 : 0 < min 1 (min r r') := by positivity
  refine hS ⟨hS' ⟨hab hn (hrb ?_), hNS (hrN ?_)⟩, hS₂ hw0⟩
  · rw [mem_ball_zero_iff]; exact hw.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  · rw [mem_ball_zero_iff, norm_div, div_lt_iff₀ (norm_pos_iff.2 hw0)]
    have := hw.1
    rw [div_lt_iff₀ hρ0] at this
    refine this.trans_le ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (norm_nonneg _)

/-! ## 3. The energy of the necks -/

/-- The energy of the necks at `x`. -/
def neckEnergy (P : GluedPresentation X Y) (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q)
    (U : ∀ n, (Y n).S → Q) (x : nodalPts X) (ρ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  energy om J (fun z => U n (P.toY n (P.𝒟.pt x z))) (annulus (‖(P.c n).at' x‖ / ρ) ρ)

/-- **The vanishing of the neck energies does not depend on the presentation.** -/
theorem CloseTo.limMass (h : P.CloseTo P₁) {U : ∀ n, (Y n).S → Q}
    (hU : ∀ n φ, P1soHolChart (Y n) φ → IsJHol J (fun z => U n (φ.symm z)) φ.target)
    (hP : ∀ x, LimMass (P.neckEnergy om J U x) 0) (x : nodalPts X) : LimMass (P₁.neckEnergy om J U x) 0 := by
  classical
  haveI : Fintype (nodalPts X) := Fintype.ofFinite _
  refine ⟨fun ρ _ c hc => absurd hc not_lt_zero, fun ε hε => ?_⟩
  set M : ℝ≥0∞ := (Fintype.card (nodalPts X) : ℝ≥0∞) + 1 with hM
  have hM0 : M ≠ 0 := by simp [hM]
  have hMt : M ≠ ⊤ := by simp [hM]
  obtain ⟨ε', hε', hε't, hεε'⟩ : ∃ ε' : ℝ≥0∞, 0 < ε' ∧ ε' ≠ ⊤ ∧ M * ε' ≤ ε := by
    refine ⟨min 1 (ε / M), lt_min one_pos (ENNReal.div_pos hε.ne' hMt),
      ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _), ?_⟩
    calc M * min 1 (ε / M) ≤ M * (ε / M) := by gcongr; exact min_le_right _ _
      _ = ε := ENNReal.mul_div_cancel hM0 hMt
  choose r hr hre using fun z => (hP z).upper ε' hε'
  -- one radius
  obtain ⟨ρ', hρ', hρ1, hρr⟩ : ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ 1 ∧ ∀ z, ρ' ≤ r z := by
    haveI : Nonempty (nodalPts X) := ⟨x⟩
    obtain ⟨z₀, hz₀⟩ := Finite.exists_min r
    exact ⟨min 1 (r z₀), lt_min one_pos (hr z₀), min_le_left _ _, fun z => (min_le_right _ _).trans (hz₀ z)⟩
  obtain ⟨ρ, hρ, hρle, hsub⟩ := h.exists_neck_subset hρ' hρ1 x
  refine ⟨ρ, hρ, ?_⟩
  have hann : ∀ (c a b : ℝ), 0 ≤ c → 0 < a → a ≤ b → annulus (c / a) a ⊆ annulus (c / b) b := fun c a b hc ha hab z hz =>
    ⟨(div_le_div_of_nonneg_left hc ha hab).trans_lt hz.1, hz.2.trans_le hab⟩
  have hsm : ∀ (R : GluedPresentation X Y) (n : ℕ) (y : nodalPts X) (a : ℝ), 0 < a → a ≤ 1 →
      annulus (‖(R.c n).at' y‖ / a) a ⊆ {z | ‖(R.c n).at' y‖ < ‖z‖ ∧ ‖z‖ < 1} := fun R n y a ha ha1 z hz => by
    have := hann _ _ _ (norm_nonneg ((R.c n).at' y)) ha ha1 hz
    rw [div_one] at this
    exact this
  filter_upwards [hsub, eventually_all.2 hre] with n hn hr'
  choose Φ hΦ hΦt hΦs using fun z => P.exists_neckChart n z
  obtain ⟨Φ₁, hΦ₁, hΦ₁t, hΦ₁s⟩ := P₁.exists_neckChart n x
  have h1 := energy_le_sum_of_charts (om := om) (hU n) hΦ₁ (A := annulus (‖(P₁.c n).at' x‖ / ρ) ρ)
    (isOpen_annulus _ _) ((hsm P₁ n x ρ hρ hρle).trans hΦ₁t) hΦ
    (B := fun z => annulus (‖(P.c n).at' z‖ / ρ') ρ')
    (fun z => isOpen_annulus _ _) (fun z => (hsm P n z ρ' hρ' hρ1).trans (hΦt z))
    (fun w hw => by
      have hw0 : w ≠ 0 := norm_pos_iff.1 ((div_nonneg (norm_nonneg _) hρ.le).trans_lt hw.1)
      obtain ⟨z, v, hv, hvw⟩ := hn w hw0 hw
      exact ⟨z, v, hv, by rw [hΦs, hΦ₁s, hvw]⟩)
  simp only [hΦs, hΦ₁s] at h1
  calc P₁.neckEnergy om J U x ρ n ≤ _ := h1
    _ ≤ ∑ _z : nodalPts X, ε' := Finset.sum_le_sum fun z _ =>
      (energy_mono _ (hann _ _ _ (norm_nonneg _) hρ' (hρr z))).trans (hr' z).le
    _ = Fintype.card (nodalPts X) * ε' := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ < M * ε' := by
      rw [hM, add_mul, one_mul]
      exact ENNReal.lt_add_right (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hε't) hε'.ne'
    _ ≤ ε := hεε'

end GluedPresentation

end GWMemoir.General
