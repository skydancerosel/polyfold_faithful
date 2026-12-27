import SFT.Perturbation.InductionStepBasics
import SFT.Perturbation.EndBlindSectionsTriv
import SFT.Building.FamConvLimit

/-!
# The support of the forms of the end-blind class along convergent buildings

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; HWZ, *Polyfold and Fredholm Theory* (2021), Definition 13.2.1.

Let `Λ` be a functor of the end-blind class, and let `α_i → q` be solutions of `∂̄ α_i = t_i e_i`, `Λ(α_i, e_i) > 0`.  Then there is one depth `ℓ₀` such that `α_i` is holomorphic, for all large `i`, at all points at depth `> ℓ₀` in the discs at the
punctures and nodal points of `q`: at the free punctures by the first condition on the sections, at the nodal points and at the interfaces by the condition near the nodes.

* `VanishesOffCore T Λ V Z ℓ₀`: the forms `e` with `Λ(e) > 0` over points of `V` vanish at the points all representatives of which lie in `Z` or at depth `> ℓ₀`;
* `exists_vanishesOffCore` (`Z = ∅`, from `ebClass`), `exists_vanishesOffCore_cyl` (`Z` the trivial cylinders of the centre, from `ebClass` and `IsNeckBlind`);
* **`exists_gluedHolOff_cyl`**, **`exists_gluedHolOff`** (no trivial cylinders): `GluedHolOff` along a convergent sequence of solutions, in the coordinates of a chart centred at `q`.

The class alone makes no statement on the parts of the trivial cylinders of `q` between the discs; there `HasNeckRep` is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. Points of the discs -/

variable {X : ChartData δ}

section Discs

/-- **The points in the discs at the free punctures** are not identified with other points. -/
theorem ChartData.eq_of_free {p : X.Sp 0} (hp : p ∈ X.O) {z y y' : X.Srf.S} (hz : z ∈ X.B.neg ∪ X.B.pos) (hy : y ∈ (X.𝓕.𝔅.chart z).symm '' closedBall 0 1)
    (h1 : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) (h2 : y' ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) (e : ChartData.pr p y = ChartData.pr p y') : y = y' := by
  refine ((MultiDisks.proj_eq_iff (X.𝓕.agrees_parO p) h1 h2).1 e).resolve_right fun h => ?_
  obtain ⟨j, b, r, -, hr, -, e1, -⟩ := exists_polar_of_rel (ChartData.mem_glueDom hp) h
  have h3 : y ∈ (X.𝓕.𝔅.chart (pairPt (j, b))).symm '' closedBall 0 1 := e1 ▸ ⟨expPolar r, expPolar_mem_ball hr.le, rfl⟩
  have hzp : z ∈ X.B.punct ∪ X.Srf.nodalPts := (show z ∈ X.B.punct from hz.elim (fun h => .inr (.inl h)) fun h => .inl (.inl h)) |> .inl
  have h4 : z ≠ pairPt (j, b) := fun h => disjoint_left.1 X.hB.free_nodal (hz.elim (fun h => .inl (.inl h)) .inr) (h ▸ ⟨_, pairPt_nodes' j b, Sym2.mem_mk_left _ _⟩)
  exact disjoint_left.1 (X.𝓕.𝔅.disjoint_disc hzp (pairPt_mem _) h4) hy h3

/-- **From the vanishing of `∂̄` on the points all representatives of which lie off the core** to `GluedHolOff`. -/
theorem gluedHolOff_of_vanishes {p : X.Sp 0} (hp : p ∈ X.O) {α : Building H 3 (δ.δ 0).δ} (Φ : Building.Iso (ChartData.glued p hp) α) {T : Set X.Srf.S} {ℓ₀ : ℝ}
    (h : ∀ ζ ∈ ChartData.deep p (coreSet X.hB X.𝓕.𝔅 T ℓ₀)ᶜ, (ChartData.glued p hp).crSection δ ζ = 0) : GluedHolOff X.𝓕 X.L X.β T ℓ₀ p α := by
  refine ⟨(ChartData.mem_glueDom hp).2, ChartData.isBuilding hp, ChartData.glueMap_mem hp, Φ, fun x hx => ?_⟩
  obtain ⟨ζ, rfl⟩ := Φ.φ.φ.surjective x
  refine (Φ.holAt_iff ζ).2 (Building.crSection_eq_zero_at.1 (h ζ fun y _ e hy => ?_))
  exact hx y hy (congrArg Φ.φ.φ e)

end Discs

/-! ## 2. The forms of the class -/

/-- A vector over `y` for every form on a building which represents `y`. -/
theorem exists_vec_of_form {R : CRRep δ} {x y : R.S.A.Obj} (T : ChartTriv R x) (hy : y ∈ T.V) {α : Building H 3 (δ.δ 0).δ} (hα : buildingClass δ α = R.g y) (e : α.Forms) :
    ∃ (w : R.S.A.P ⁻¹' {y}) (Φ : Building.Iso (T.bld y) α), Φ.actCLE (Building.Forms.up _ (T.form y w)) = e := by
  obtain ⟨f⟩ := buildingClass_eq.1 ((buildingClass_bld T hy).trans hα.symm)
  obtain ⟨w₀, h₀⟩ := (R.S.Γ.surjective.comp R.S.A.E.toEpGroupoid.surjective_π) ((formsFunctor δ).groupoid.π (Building.pair (T.bld y) (ChartData.name (T.pt y).1) (f.symm.actCLE e).down))
  replace h₀ : R.S.Γ (R.S.A.E.toEpGroupoid.π w₀) = _ := h₀
  have h1 : R.g (R.S.A.P w₀) = R.g y := by
    rw [← formBase_Γ, h₀, ← buildingClass_bld T hy]
    exact ((buildingClass_eq_iff _).2 ⟨Building.Iso.refl _⟩).symm
  obtain ⟨φ, h2, h3⟩ := R.S.A.X.π_eq_π_iff.1 ((g_eq_iff R).1 h1)
  have h4 : R.S.A.E.toEpGroupoid.π (R.S.A.E.μ ⟨(φ, w₀), h2.symm⟩) = R.S.A.E.toEpGroupoid.π w₀ := EpStrongBundle.π_μ _ _
  let w : R.S.A.P ⁻¹' {y} := ⟨R.S.A.E.μ ⟨(φ, w₀), h2.symm⟩, (R.S.A.E.P_μ _).trans h3⟩
  have h5 := ChartTriv.π_form hy w
  rw [show (w : R.S.A.W) = R.S.A.E.μ ⟨(φ, w₀), h2.symm⟩ from rfl, h4, h₀] at h5
  obtain ⟨g, h⟩ := Building.exists_iso_of_π_pair h5.symm
  refine ⟨w, g.trans f, ?_⟩
  have h7 : g.actCLE (Building.Forms.up _ (T.form y w)) = f.symm.actCLE e := ULift.ext _ _ h
  have h6 : f.actCLE (f.symm.actCLE e) = e := by
    rw [← Building.Iso.actCLE_trans, show f.symm.trans f = Building.Iso.refl _ from Building.Iso.ext (NodedSurface.Iso.ext fun z => f.φ.φ.apply_symm_apply z), Building.Iso.actCLE_refl]
  exact (Building.Iso.actCLE_trans g f _).trans ((congrArg f.actCLE h7).trans h6)

/-- **The points of a disc in a neighbourhood**, at all depths `≥ ℓ`. -/
theorem exists_depth_subset {B : BuildingData H X.Srf} (𝔅 : BuildingDisks B) {Z : Set X.Srf.S} (hZ : Z ⊆ B.punct ∪ X.Srf.nodalPts) (hf : Z.Finite) {W : Set X.Srf.S} (hW : IsOpen W) (h : Z ⊆ W) :
    ∃ ℓ : ℝ, ∀ z ∈ Z, (𝔅.chart z).symm '' ball 0 (Real.exp (-2 * Real.pi * ℓ)) ⊆ W := by
  have h1 : ∀ z ∈ Z, ∀ᶠ ℓ : ℝ in atTop, (𝔅.chart z).symm '' ball 0 (Real.exp (-2 * Real.pi * ℓ)) ⊆ W := fun z hz => by
    have hc := 𝔅.isHolChart (hZ hz)
    have h2 : (𝔅.chart z).symm 0 = z := by rw [← hc.1.2.1]; exact (𝔅.chart z).left_inv hc.1.1
    have h3 : ∀ᶠ w in 𝓝 (0 : ℂ), (𝔅.chart z).symm w ∈ W := ((𝔅.chart z).continuousAt_symm (hc.2 (mem_closedBall_self zero_le_one))).eventually (hW.mem_nhds (by rw [h2]; exact h hz))
    obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 h3
    have h5 : Tendsto (fun ℓ : ℝ => Real.exp (-2 * Real.pi * ℓ)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]))
    filter_upwards [h5.eventually (gt_mem_nhds hε)] with ℓ hℓ
    rintro _ ⟨w, hw, rfl⟩
    exact h4 ((mem_ball.1 hw).trans hℓ)
  exact ((eventually_all_finite hf).2 h1).exists

/-- The points of the discs at the depth `ℓ'` are at the depth `ℓ ≤ ℓ'`. -/
lemma image_ball_anti {φ : OpenPartialHomeomorph X.Srf.S ℂ} {ℓ ℓ' : ℝ} (h : ℓ ≤ ℓ') : φ.symm '' ball 0 (Real.exp (-2 * Real.pi * ℓ')) ⊆ φ.symm '' ball 0 (Real.exp (-2 * Real.pi * ℓ)) :=
  image_mono (ball_subset_ball (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])))

/-- **Points of the model over a convergent sequence of buildings** which converge to the centre of the chart. -/
theorem exists_pts_tendsto {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x) (hT : T.ψ x = T.i.X.centerPt) {V : Set R.S.A.Obj} (hV : IsOpen V) (hxV : x ∈ V) (hs : V ⊆ T.V) {z : ℕ → BldSpace δ} (hz : Tendsto z atTop (𝓝 (R.g x))) :
    ∃ y : ℕ → R.S.A.Obj, (∀ᶠ i in atTop, y i ∈ V ∧ R.g (y i) = z i) ∧ Tendsto (fun i => (T.pt (y i)).1) atTop (𝓝 T.i.X.center) := by
  have hψ : ContinuousAt (fun y => (T.pt y).1) x :=
    (continuous_subtype_val.comp Homeomorph.ulift.continuous).continuousAt.comp (T.iso.base.isScSmoothOn.continuousOn.continuousAt (T.iso.base.isOpen_source.mem_nhds T.mem))
  have hx0 : (T.pt x).1 = T.i.X.center := by rw [ChartTriv.pt, hT]; rfl
  have hc : ∀ k : ℕ, ∀ᶠ i in atTop, ∃ y, y ∈ V ∧ (T.pt y).1 ∈ ball T.i.X.center (1 / ((k : ℝ) + 1)) ∧ R.g y = z i := fun k => by
    have c0 : ∀ᶠ y in 𝓝 x, y ∈ V ∧ (T.pt y).1 ∈ ball T.i.X.center (1 / ((k : ℝ) + 1)) :=
      Filter.Eventually.and (hV.mem_nhds hxV) (hψ.eventually (isOpen_ball.mem_nhds (by change (T.pt x).1 ∈ _; rw [hx0]; exact mem_ball_self (by positivity))))
    obtain ⟨O, hO, hO', hxO⟩ := eventually_nhds_iff.1 c0
    filter_upwards [hz.eventually ((isOpen_image_g R hO').mem_nhds ⟨x, hxO, rfl⟩)] with i ⟨y, a1, a2⟩
    exact ⟨y, (hO y a1).1, (hO y a1).2, a2⟩
  obtain ⟨φ, hφ, hφ'⟩ := exists_seq_of_forall_eventually hc
  have hp : ∀ i, ∃ y : R.S.A.Obj, (∃ y, y ∈ V ∧ (T.pt y).1 ∈ ball T.i.X.center (1 / ((φ i : ℝ) + 1)) ∧ R.g y = z i) → y ∈ V ∧ (T.pt y).1 ∈ ball T.i.X.center (1 / ((φ i : ℝ) + 1)) ∧ R.g y = z i := fun i => by
    by_cases h : ∃ y, y ∈ V ∧ (T.pt y).1 ∈ ball T.i.X.center (1 / ((φ i : ℝ) + 1)) ∧ R.g y = z i
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨x, fun h' => absurd h' h⟩
  choose y hy using hp
  exact ⟨y, hφ'.mono fun i hi => ⟨(hy i hi).1, (hy i hi).2.2⟩, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hφ'.mono fun i hi => (mem_ball.1 (hy i hi).2.1).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ))⟩

/-- The chart of a trivialization centred over `q` is centred at `q`. -/
theorem exists_iso_center {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x) (hT : T.ψ x = T.i.X.centerPt) {q : Building H 3 (δ.δ 0).δ} (hx : R.g x = buildingClass δ q) : Nonempty (Building.Iso q (bld T.i.X.hB)) := by
  obtain ⟨Φ, -⟩ := T.i.X.exists_isoCenter
  have h8 : ∀ q : T.i.X.Space, q = T.i.X.centerPt → buildingClass δ (ChartData.glued q.down.1 q.down.2) = buildingClass δ (bld T.i.X.hB) := by
    rintro _ rfl
    exact buildingClass_eq.2 ⟨Φ.symm⟩
  exact buildingClass_eq.1 (hx.symm.trans ((buildingClass_bld T T.mem).symm.trans (h8 _ hT)))

/-- **`Λ` vanishes off the cores, near `x`, in a trivialization**: every form `e` over a point of `V` with `Λ(e) > 0` vanishes at the points all representatives of which lie in `Z` or at depth `> ℓ₀` in the discs at the punctures and nodal points of the centre. -/
def VanishesOffCore {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x) (Λ : FormSpace δ → ℚ≥0) (V : Set R.S.A.Obj) (Z : Set T.i.X.Srf.S) (ℓ₀ : ℝ) : Prop :=
  ∀ y ∈ V, ∀ w : R.S.A.P ⁻¹' {y}, 0 < pullΛ R Λ w → ChartData.VanishesOn (coreSet T.i.X.hB T.i.X.𝓕.𝔅 Z ℓ₀)ᶜ (T.form y w)

/-- **Solutions along a convergent sequence.** -/
theorem VanishesOffCore.gluedHolOff {R : CRRep δ} {x : R.S.A.Obj} {T : ChartTriv R x} (hT : T.ψ x = T.i.X.centerPt) {Λ : FormSpace δ → ℚ≥0} {V : Set R.S.A.Obj} (hV : IsOpen V) (hxV : x ∈ V) (hVT : V ⊆ T.V) {Z : Set T.i.X.Srf.S} {ℓ₀ : ℝ}
    (h : VanishesOffCore T Λ V Z ℓ₀) {q : Building H 3 (δ.δ 0).δ} (hx : R.g x = buildingClass δ q) {α : ℕ → Building H 3 (δ.δ 0).δ} {t : ℕ → ℝ} (hα : Tendsto (β := BldSpace δ) (fun i => buildingClass δ (α i)) atTop (@nhds (BldSpace δ) _ (buildingClass δ q)))
    (hs : ∀ᶠ i in atTop, ∃ e : (α i).Forms, 0 < Λ (formClass (α i) e) ∧ (α i).cr = t i • e) :
    ∃ p : ℕ → T.i.X.Sp 0, Tendsto p atTop (𝓝 T.i.X.center) ∧ ∀ᶠ i in atTop, GluedHolOff T.i.X.𝓕 T.i.X.L T.i.X.β Z ℓ₀ (p i) (α i) := by
  obtain ⟨y, hy, hy'⟩ := exists_pts_tendsto T hT hV hxV hVT (z := fun i => buildingClass δ (α i)) (by rw [hx]; exact hα)
  refine ⟨fun i => (T.pt (y i)).1, hy', ?_⟩
  filter_upwards [hy, hs] with i ⟨hyV, hyi⟩ ⟨e, he, hcr⟩
  obtain ⟨w, Φ, hw⟩ := exists_vec_of_form T (hVT hyV) hyi.symm e
  have g1 : pullΛ R Λ w = Λ (formClass (α i) e) := by
    rw [pullΛ, ChartTriv.π_form (hVT hyV) w, ← hw, formClass_iso]
    exact congrArg Λ ((Building.π_pair_act (Building.Iso.refl _) _ none _).trans (by rw [Building.Iso.act_refl]; rfl))
  have g3 : (T.bld (y i)).cr = t i • Building.Forms.up _ (T.form (y i) w) := Φ.actCLE.injective (by rw [Building.actCLE_cr, hcr, map_smul, hw])
  refine gluedHolOff_of_vanishes (T.pt (y i)).2 Φ fun ζ hζ => ?_
  have g4 : (T.form (y i) w).1 ζ = 0 := h _ hyV w (by rw [g1]; exact he) ζ hζ
  have g7 := congrArg (fun e : (T.bld (y i)).Forms => e.down.1 ζ) g3
  exact g7.trans ((congrArg (t i • ·) g4).trans (smul_zero _))

/-- A value of `Λ` is taken by one of the sections. -/
theorem exists_sec_of_pos {R : CRRep δ} {Λ : FormSpace δ → ℚ≥0} {V : Set R.S.A.Obj} {k : ℕ} {s : Fin k → R.S.A.Obj → R.S.A.W} {σ : Fin k → ℚ≥0} (h : IsLocalRepOn R.S.A (pullΛ R Λ) V s σ) {y : R.S.A.Obj} (hy : y ∈ V) (w : R.S.A.P ⁻¹' {y}) (hw : 0 < pullΛ R Λ w) : ∃ j, w.1 = s j y := by
  have hPw : R.S.A.P w.1 = y := w.2
  have g2 := h.2.2.2 w.1 (by rw [hPw]; exact hy)
  by_contra hne
  push_neg at hne
  rw [Finset.sum_eq_zero fun j _ => if_neg (by rw [hPw]; exact hne j)] at g2
  exact hw.ne' g2

theorem mem_discPart_chart {z : X.Srf.S} (hz : z ∈ X.B.punct ∪ X.Srf.nodalPts) {ℓ₀ : ℝ} (h0 : 0 ≤ ℓ₀) {y : X.Srf.S} : y ∈ (X.𝓕.𝔅.chart z).symm '' ball 0 (Real.exp (-2 * Real.pi * ℓ₀)) ↔ y ∈ (X.𝓕.𝔅.chart z).source ∧ ‖X.𝓕.𝔅.chart z y‖ < Real.exp (-2 * Real.pi * ℓ₀) := by
  have ht : ball (0 : ℂ) (Real.exp (-2 * Real.pi * ℓ₀)) ⊆ (X.𝓕.𝔅.chart z).target := (ball_subset_closedBall.trans (closedBall_subset_closedBall (by
    rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos]))).trans (X.𝓕.𝔅.isHolChart hz).2
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨(X.𝓕.𝔅.chart z).map_target (ht hc), by rw [(X.𝓕.𝔅.chart z).right_inv (ht hc)]; exact mem_ball_zero_iff.1 hc⟩
  · exact fun h => ⟨_, mem_ball_zero_iff.2 h.2, (X.𝓕.𝔅.chart z).left_inv h.1⟩

/-- The complement of the core. -/
theorem compl_coreSet {Z : Set X.Srf.S} {ℓ₀ : ℝ} (h0 : 0 ≤ ℓ₀) : (coreSet X.hB X.𝓕.𝔅 Z ℓ₀)ᶜ = Z ∪ discPart X.𝓕.𝔅.chart (X.B.punct ∪ X.Srf.nodalPts) ℓ₀ := by
  ext y
  simp only [coreSet, mem_compl_iff, mem_setOf_eq, not_and_or, not_not, not_forall, mem_union, discPart]
  refine or_congr_right ⟨fun ⟨z, hz, h⟩ => ⟨z, (mem_pts_iff X.hB).1 hz, (mem_discPart_chart ((mem_pts_iff X.hB).1 hz) h0).1 h⟩, fun ⟨z, hz, h⟩ => ⟨z, (mem_pts_iff X.hB).2 hz, (mem_discPart_chart hz h0).2 h⟩⟩

theorem discPart_subset_disc {z y : X.Srf.S} (hz : z ∈ X.B.punct ∪ X.Srf.nodalPts) {ℓ₀ : ℝ} (h0 : 0 ≤ ℓ₀) (h : y ∈ (X.𝓕.𝔅.chart z).source ∧ ‖X.𝓕.𝔅.chart z y‖ < Real.exp (-2 * Real.pi * ℓ₀)) : y ∈ (X.𝓕.𝔅.chart z).symm '' closedBall 0 1 := by
  refine image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall ?_)) ((mem_discPart_chart hz h0).2 h)
  rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos]

/-- The discs at the nodal points inside the floors do not meet the trivial cylinders. -/
theorem disjoint_cylSet_disc {z : X.Srf.S} (hz : z ∈ X.Srf.nodalPts) (hz' : z ∉ X.B.punct) : Disjoint (cylSet X.B) ((X.𝓕.𝔅.chart z).symm '' closedBall 0 1) := by
  rw [Set.disjoint_left]
  rintro _ hy ⟨c, hc, rfl⟩
  have h1 := X.𝓕.𝔅.isHolChart (.inr hz)
  have h2 : (X.𝓕.𝔅.chart z).symm c ∈ connectedComponent z :=
    ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ ((X.𝓕.𝔅.chart z).continuousOn_symm.mono h1.2)).subset_connectedComponent (X.𝓕.𝔅.mem_disc (.inr hz)) ⟨c, hc, rfl⟩
  obtain ⟨-, a, ha, b, hb, -, hS, -⟩ := (BuildingData.isTrivialCyl_congr (connectedComponent_eq h2)).2 hy
  rcases (hS ▸ ⟨.inr hz, mem_connectedComponent⟩ : z ∈ ({a, b} : Set _)) with rfl | rfl
  · exact hz' (.inl ha)
  · exact hz' (.inr hb)

/-- **The points at large depth, first case.**  Let all representatives of `ζ` lie in `Z` or in the discs `s > ℓ₀`.  Then all of them lie in discs at nodal points inside the floors, or all in `Z` or in discs at punctures. -/
theorem deep_nodes_or {p : X.Sp 0} (hp : p ∈ X.O) {ℓ₀ : ℝ} (h0 : 0 ≤ ℓ₀) {Z : Set X.Srf.S} (hZ : ∀ z ∈ X.Srf.nodalPts, z ∉ X.B.punct → Disjoint Z ((X.𝓕.𝔅.chart z).symm '' closedBall 0 1)) {ζ : (ChartData.glued p hp).dom.S}
    (hζ : ζ ∈ ChartData.deep p (Z ∪ discPart X.𝓕.𝔅.chart (X.B.punct ∪ X.Srf.nodalPts) ℓ₀)) : ζ ∈ ChartData.deep p (discPart X.𝓕.𝔅.chart X.Srf.nodalPts ℓ₀) ∨ ζ ∈ ChartData.deep p (discPart X.𝓕.𝔅.chart X.B.punct ℓ₀ ∪ Z) := by
  by_cases h : ∃ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), ChartData.pr p y = ζ ∧ ∃ z ∈ X.Srf.nodalPts, z ∉ X.B.punct ∧ y ∈ (X.𝓕.𝔅.chart z).source ∧ ‖X.𝓕.𝔅.chart z y‖ < Real.exp (-2 * Real.pi * ℓ₀)
  · obtain ⟨y, d1, rfl, z, hz, hz', h1⟩ := h
    refine .inl fun y' d2 e => ?_
    rcases (MultiDisks.proj_eq_iff (X.𝓕.agrees_parO p) d1 d2).1 e.symm with rfl | h2
    · exact ⟨z, hz, h1⟩
    obtain ⟨j, b, r, -, hr, hr', e1, e2⟩ := exists_polar_of_rel (ChartData.mem_glueDom hp) h2
    have h3 : z = pairPt (j, b) := by
      by_contra hne
      exact disjoint_left.1 (X.𝓕.𝔅.disjoint_disc (.inr hz) (pairPt_mem _) hne) (discPart_subset_disc (.inr hz) h0 h1) (e1 ▸ ⟨expPolar r, expPolar_mem_ball hr.le, rfl⟩)
    obtain ⟨f, rfl⟩ : ∃ f, j = .inr f := by
      rcases j with i | f
      · exact absurd (h3 ▸ (by cases b; exacts [(iface_punct i).1, (iface_punct i).2])) hz'
      · exact ⟨f, rfl⟩
    have hq : pairPt (B := X.B) (.inr f, !b) ∈ X.Srf.nodalPts := ⟨_, pairPt_nodes' (.inr f) b, Sym2.mem_mk_right _ _⟩
    have hq' : pairPt (B := X.B) (.inr f, !b) ∉ X.B.punct := by cases b; exacts [nodeR_notMem f, nodeL_notMem f]
    have h4 : y' ∈ (X.𝓕.𝔅.chart (pairPt (.inr f, !b))).symm '' closedBall 0 1 := e2 ▸ ⟨_, expPolar_mem_ball (by simp only; linarith), rfl⟩
    rcases hζ y' d2 e with h5 | ⟨z', h5, h6⟩
    · exact absurd h4 (disjoint_left.1 (hZ _ hq hq') h5)
    · obtain rfl : z' = pairPt (.inr f, !b) := by
        by_contra hne
        exact disjoint_left.1 (X.𝓕.𝔅.disjoint_disc h5 (pairPt_mem _) hne) (discPart_subset_disc h5 h0 h6) h4
      exact ⟨_, hq, h6⟩
  · refine .inr fun y d1 e => ?_
    rcases hζ y d1 e with h1 | ⟨z, hz, h1⟩
    · exact .inr h1
    · refine .inl ⟨z, by_contra fun hn => h ⟨y, d1, e, z, hz.resolve_left hn, hn, h1⟩, h1⟩

/-- **The points at large depth, second case**: the discs at the free punctures and those at the interfaces. -/
theorem deep_free_or {p : X.Sp 0} (hp : p ∈ X.O) {ℓ₀ : ℝ} (h0 : 0 ≤ ℓ₀) {ζ : (ChartData.glued p hp).dom.S} (hζ : ζ ∈ ChartData.deep p (discPart X.𝓕.𝔅.chart X.B.punct ℓ₀)) :
    ζ ∈ ChartData.deep p (discPart X.𝓕.𝔅.chart X.freePts ℓ₀) ∨ ζ ∈ ChartData.deep p (discPart X.𝓕.𝔅.chart X.Srf.nodalPts ℓ₀) := by
  by_cases h : ∃ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), ChartData.pr p y = ζ ∧ y ∈ discPart X.𝓕.𝔅.chart X.freePts ℓ₀
  · obtain ⟨y, d1, rfl, z, hz, h1⟩ := h
    refine .inl fun y' d2 e => ?_
    obtain rfl : y = y' := ChartData.eq_of_free hp hz (discPart_subset_disc (.inl (hz.elim (fun h => .inr (.inl h)) fun h => .inl (.inl h))) h0 h1) d1 d2 e.symm
    exact ⟨z, hz, h1⟩
  · refine .inr fun y d1 e => ?_
    obtain ⟨z, hz, h1⟩ := hζ y d1 e
    exact ⟨z, mem_nodalPts_sigma.2 ((BuildingDisks.free_or_nodal (.inl hz)).resolve_left fun hn => h ⟨y, d1, e, z, hn, h1⟩), h1⟩

/-- **The end-blind class, discs at the free punctures and at the nodal points.** -/
theorem exists_vanish_of_ebClass {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x) (hT : T.ψ x = T.i.X.centerPt) {Λ : FormSpace δ → ℚ≥0} (h : (ebClass R).mem (pullΛ R Λ) x) :
    ∃ (V : Set R.S.A.Obj) (ℓ₀ : ℝ), 0 ≤ ℓ₀ ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ T.V ∧ ∀ ℓ, ℓ₀ ≤ ℓ → ∀ y ∈ V, ∀ w : R.S.A.P ⁻¹' {y}, 0 < pullΛ R Λ w →
      ChartData.VanishesOn (discPart T.i.X.𝓕.𝔅.chart T.i.X.freePts ℓ) (T.form y w) ∧ ChartData.VanishesOn (discPart T.i.X.𝓕.𝔅.chart T.i.X.Srf.nodalPts ℓ) (T.form y w) := by
  obtain ⟨L, V, k, s, σ, h1, h2, h3, h4, hb⟩ := h.2 T T.i.X.𝓕.𝔅.chart T.i.X.isDiscs_chart
  have hN : ∀ z ∈ T.i.X.Srf.nodalPts, z ∈ ChartData.openNodes (T.pt x).1 := fun z hz => ⟨hz, by
    have h8 : (T.pt x).1 = T.i.X.center := by rw [ChartTriv.pt, hT]; rfl
    rw [h8, show gluePar T.i.X.center.1 = 0 from gluePar_center T.i.X.v₀, dom_zero]
    exact mem_univ _⟩
  have hd : ∀ j, ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∀ y ∈ V, ∀ w : R.S.A.P ⁻¹' {y}, w.1 = s j y → ChartData.VanishesOn (discPart T.i.X.𝓕.𝔅.chart T.i.X.Srf.nodalPts ℓ) (T.form y w) := fun j => by
    obtain ⟨W, w1, w2, w3⟩ := (hb j).nodes
    obtain ⟨ℓ, hℓ⟩ := exists_depth_subset T.i.X.𝓕.𝔅 (Z := T.i.X.Srf.nodalPts) subset_union_right T.i.X.Srf.finite_nodalPts w1 fun z hz => w2 (hN z hz)
    refine ⟨max ℓ 0, le_max_right _ _, fun y hy w hw => (w3 y hy w hw).mono ?_⟩
    rintro y' ⟨z, hz, h5⟩
    refine hℓ z hz ?_
    exact image_ball_anti (le_max_left _ _) ((mem_discPart_chart (.inr hz) (le_max_right _ _)).2 h5)
  choose ℓ hℓ0 hℓ using hd
  obtain ⟨ℓ₀, k0, k1, k2⟩ : ∃ ℓ₀ : ℝ, 0 ≤ ℓ₀ ∧ L - 1 ≤ ℓ₀ ∧ ∀ j, ℓ j ≤ ℓ₀ :=
    ((eventually_ge_atTop 0).and ((eventually_ge_atTop (L - 1)).and (eventually_all.2 fun j => eventually_ge_atTop (ℓ j)))).exists
  refine ⟨V, ℓ₀, k0, h1, h2, h3, fun ℓ' hℓ' y hy w hw => ?_⟩
  obtain ⟨j, hj⟩ := exists_sec_of_pos h4 hy w hw
  exact ⟨((hb j).vanish y hy w hj).mono (discPart_anti _ _ (k1.trans hℓ')), (hℓ j y hy w hj).mono (discPart_anti _ _ ((k2 j).trans hℓ'))⟩

/-- **The end-blind class at a building without trivial cylinders**, or with `Z = ∅` in general: near `x` the forms with `Λ(e) > 0` vanish at depth `> ℓ₀` in the discs at the punctures and nodal points. -/
theorem exists_vanishesOffCore {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x) (hT : T.ψ x = T.i.X.centerPt) {Λ : FormSpace δ → ℚ≥0} (h : (ebClass R).mem (pullΛ R Λ) x) :
    ∃ (V : Set R.S.A.Obj) (ℓ₀ : ℝ), 0 ≤ ℓ₀ ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ T.V ∧ VanishesOffCore T Λ V ∅ ℓ₀ := by
  obtain ⟨V, ℓ₀, k0, h1, h2, h3, h4⟩ := exists_vanish_of_ebClass T hT h
  refine ⟨V, ℓ₀, k0, h1, h2, h3, fun y hy w hw ζ hζ => ?_⟩
  obtain ⟨a1, a2⟩ := h4 ℓ₀ le_rfl y hy w hw
  rw [compl_coreSet k0] at hζ
  rcases deep_nodes_or (T.pt y).2 k0 (Z := ∅) (fun _ _ _ => empty_disjoint _) hζ with h5 | h5
  · exact a2 ζ h5
  · rw [union_empty] at h5
    exact (deep_free_or (T.pt y).2 k0 h5).elim (a1 ζ) (a2 ζ)

/-- **The end-blind class with one section structure which does not see the necks and the trivial cylinders**: near `x` the forms with `Λ(e) > 0` vanish on the trivial cylinders of the centre and at depth `> ℓ₀` in the discs, also at the points which have one representative of each kind. -/
theorem exists_vanishesOffCore_cyl {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x) (hT : T.ψ x = T.i.X.centerPt) {Λ : FormSpace δ → ℚ≥0} (h : (ebClass R).mem (pullΛ R Λ) x) {d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ} (hd : ∀ z ∈ T.i.X.B.punct, T.i.X.Srf.IsHolChart (d z) z)
    {L : ℝ} {O : Set R.S.A.Obj} (hO : IsOpen O) (hxO : x ∈ O) {k : ℕ} {s : Fin k → R.S.A.Obj → R.S.A.W} {σ : Fin k → ℚ≥0} (hs : IsLocalRepOn R.S.A (pullΛ R Λ) O s σ) (hb : ∀ j, IsNeckBlind T d L O (s j)) :
    ∃ (V : Set R.S.A.Obj) (ℓ₀ : ℝ), 0 ≤ ℓ₀ ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ T.V ∧ VanishesOffCore T Λ V (cylSet T.i.X.B) ℓ₀ := by
  obtain ⟨V, ℓ₀, k0, h1, h2, h3, h4⟩ := exists_vanish_of_ebClass T hT h
  have hf : T.i.X.B.punct.Finite := T.i.X.hB.finite_special.subset BuildingData.punct_subset_special
  obtain ⟨C, hC, hC'⟩ := exists_discPart_subset hf hd fun z hz => (T.i.X.𝓕.𝔅.isHolChart (.inl hz)).1
  refine ⟨V ∩ O, max ℓ₀ (max (L - 1) 0 + C), k0.trans (le_max_left _ _), h1.inter hO, ⟨h2, hxO⟩, inter_subset_left.trans h3, fun y hy w hw ζ hζ => ?_⟩
  have k1 := k0.trans (le_max_left ℓ₀ (max (L - 1) 0 + C))
  rw [compl_coreSet k1] at hζ
  rcases deep_nodes_or (T.pt y).2 k1 (fun z hz hz' => disjoint_cylSet_disc hz hz') hζ with h5 | h5
  · exact (h4 _ (le_max_left _ _) y hy.1 w hw).2 ζ h5
  · obtain ⟨j, hj⟩ := exists_sec_of_pos hs hy.2 w hw
    refine ((hb j).vanish y hy.2 w hj).mono (union_subset_union_left _ ?_) ζ h5
    exact (discPart_anti _ _ (le_max_right _ _)).trans (((hC' _ (le_max_right _ _)).2).trans (discPart_anti _ _ (le_max_left _ _)))

/-- **Solutions near a building, with the depth from the class.**  Let `Λ` be of the end-blind class at `x` over `q`, with one section structure near `q` which does not see the necks and the trivial cylinders of `q`.  Let `α_i → q` in the space of buildings, `∂̄ α_i = t_i e_i`, `Λ(α_i, e_i) > 0`.  Then there are a chart `X` centred
at `q`, a depth `ℓ₀` and parameters `p_i → 0` with `α_i ≅ Ψ(p_i)`, and `α_i` is holomorphic at all points which do not come from the cores of the components of `q` which are no trivial cylinders. -/
theorem exists_gluedHolOff_cyl {R : CRRep δ} {Λ : FormSpace δ → ℚ≥0} {q : Building H 3 (δ.δ 0).δ} (hn : HasNeckRep R Λ (buildingClass δ q)) (h : ∀ x, R.g x = buildingClass δ q → (ebClass R).mem (pullΛ R Λ) x) {α : ℕ → Building H 3 (δ.δ 0).δ} {t : ℕ → ℝ}
    (hα : Tendsto (β := BldSpace δ) (fun i => buildingClass δ (α i)) atTop (@nhds (BldSpace δ) _ (buildingClass δ q))) (hs : ∀ᶠ i in atTop, ∃ e : (α i).Forms, 0 < Λ (formClass (α i) e) ∧ (α i).cr = t i • e) :
    ∃ X : ChartData δ, Nonempty (Building.Iso q (bld X.hB)) ∧ ∃ (ℓ₀ : ℝ) (p : ℕ → X.Sp 0), 0 ≤ ℓ₀ ∧ Tendsto p atTop (𝓝 X.center) ∧ ∀ᶠ i in atTop, GluedHolOff X.𝓕 X.L X.β (cylSet X.B) ℓ₀ (p i) (α i) := by
  obtain ⟨x, T, d, L, O, hx, hT, hd, hO, hxO, -, k, s, σ, h1, h2⟩ := hn
  obtain ⟨V, ℓ₀, k0, v1, v2, v3, v4⟩ := exists_vanishesOffCore_cyl T hT (h x hx) hd hO hxO h1 h2
  obtain ⟨p, p1, p2⟩ := v4.gluedHolOff hT v1 v2 v3 hx hα hs
  exact ⟨T.i.X, exists_iso_center T hT hx, ℓ₀, p, k0, p1, p2⟩

/-- **The case without trivial cylinders**: the end-blind class is enough. -/
theorem exists_gluedHolOff {R : CRRep δ} {Λ : FormSpace δ → ℚ≥0} {q : Building H 3 (δ.δ 0).δ} (hq : ∀ y, ¬ q.data.IsTrivialCyl y) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ q) (h : (ebClass R).mem (pullΛ R Λ) x) {α : ℕ → Building H 3 (δ.δ 0).δ} {t : ℕ → ℝ}
    (hα : Tendsto (β := BldSpace δ) (fun i => buildingClass δ (α i)) atTop (@nhds (BldSpace δ) _ (buildingClass δ q))) (hs : ∀ᶠ i in atTop, ∃ e : (α i).Forms, 0 < Λ (formClass (α i) e) ∧ (α i).cr = t i • e) :
    ∃ X : ChartData δ, Nonempty (Building.Iso q (bld X.hB)) ∧ ∃ (ℓ₀ : ℝ) (p : ℕ → X.Sp 0), 0 ≤ ℓ₀ ∧ Tendsto p atTop (𝓝 X.center) ∧ ∀ᶠ i in atTop, GluedHolOff X.𝓕 X.L X.β (cylSet X.B) ℓ₀ (p i) (α i) := by
  obtain ⟨T, hT, -⟩ := exists_triv_centered (a := R) x
  obtain ⟨V, ℓ₀, k0, v1, v2, v3, v4⟩ := exists_vanishesOffCore T hT h
  obtain ⟨p, p1, p2⟩ := v4.gluedHolOff hT v1 v2 v3 hx hα hs
  obtain ⟨Φ⟩ := exists_iso_center T hT hx
  refine ⟨T.i.X, ⟨Φ⟩, ℓ₀, p, k0, p1, ?_⟩
  rwa [show cylSet T.i.X.B = ∅ from eq_empty_of_forall_notMem fun y hy => hq (Φ.symm.φ.φ y) ((Building.isTrivialCyl_iso Φ.symm y).2 hy)]

end SFT
