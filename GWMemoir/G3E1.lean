import GWMemoir.G1WF3
import GWMemoir.G1WF4

/-!
# A sheet parametrized by a torus in an ep-groupoid

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Theorem 7.1.13 (p. 299), Definitions 9.1.2
and 9.3.5 (p. 426), Theorem 9.5.4 (p. 438) and Definition 9.5.6 (p. 439).

Let `Q = E/Λ` be a torus and `X` an ep-groupoid.

* **`G3eSec X L k s r`**: an sc-smooth map `s : Q → X` with an sc-smooth left inverse `r` which is
  constant on the isomorphism classes, whose points have isotropy groups of order `k`, and which is
  affine in suitable charts of `X`.
* `G3eSec.fr b e`: the frame of `s(Q)` at `s(π e)`, the image of the frame `b` of `T_{π e}Q`.
* `G3eSec.exists_graphChart`: graph charts of the pieces of `s(Q)` with the frame `fr b`.
* `G3eSec.weight`: near `s(Q)` a functor `Θ` with support the saturation of `s(Q)` is
  `q · 1_{s(Q)}`: the natural action of the isotropy group of `s(m₀)` fixes `s(Q)` pointwise.
* **`G3eSec.latticeSheet`**: `Θ` is a `LatticeSheet`, so that its integrals are given by
  `LatticeSheet.integral_eq`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.MPolyfold Polyfold.EpGroupoid

universe u

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `π e = π e'` iff `e - e' ∈ Λ`. -/
theorem g3e_pi_eq_iff (L : TorusLattice E) {e e' : E} :
    torusPi L e = torusPi L e' ↔ e - e' ∈ L.Λ := by
  rw [← torus_pi_eq_zero_iff, map_sub, sub_eq_zero]

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor]

/-- **A section over the torus**: `s : E/Λ → X` is sc-smooth with the sc-smooth left inverse `r`,
`r` is constant on the isomorphism classes, the isotropy groups along `s` have order `k`, and near
every point `s ∘ π` is an affine map `e ↦ c₀ + A e` in a chart, `A` with a continuous linear left
inverse. -/
structure G3eSec (X : EpGroupoid Obj Mor) (L : TorusLattice E) [Fact L.Cocompact] (k : ℕ)
    (s : TorusQ L → Obj) (r : Obj → TorusQ L) : Prop where
  smooth : (g1wTP L).IsScSmoothMap X.PObj s
  ret : X.PObj.IsScSmoothMap (g1wTP L) r
  left : ∀ m, r (s m) = m
  inv : ∀ φ, r (X.src φ) = r (X.tgt φ)
  card : ∀ m, Nat.card (X.Isotropy (s m)) = k
  flat : ∀ e₀ : E, ∃ (φ : MChart Obj) (_ : X.PObj.IsChart φ) (A : E →L[ℝ] φ.model.E 0)
    (c₀ : φ.model.E 0) (l : φ.model.E 0 →L[ℝ] E) (ρ : ℝ), 0 < ρ ∧ (∀ e, l (A e) = e) ∧
      ∀ e ∈ Metric.ball e₀ ρ, s (torusPi L e) ∈ φ.source ∧ φ (s (torusPi L e)) = c₀ + A e

namespace G3eSec

variable {X : EpGroupoid Obj Mor} {L : TorusLattice E} [Fact L.Cocompact] {k : ℕ}
  {s : TorusQ L → Obj} {r : Obj → TorusQ L} (S : G3eSec X L k s r)

/-- **The frame of the sheet at `s(π e)`**: the image of the frame `b` of `T_{π e}(E/Λ)`. -/
def fr {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (e : E) : Fin n → X.PObj.TangentSpace :=
  fun j => tangentMap S.smooth (g1wTVec L (torusPi L e) (b j))

include S in
theorem injective : Injective s := LeftInverse.injective S.left

include S in
theorem continuous_s : Continuous s := continuousOn_univ.1 (IsScSmoothOn.continuousOn S.smooth)

include S in
theorem continuous_r : Continuous r := continuousOn_univ.1 (IsScSmoothOn.continuousOn S.ret)

include S in
/-- `s(Q)` is a smooth submanifold. -/
theorem submanifold {V : Set (TorusQ L)} (hV : IsOpen V) :
    X.PObj.IsSmoothSubmanifold (s '' V) :=
  (isSmoothSubmanifold_g1wTP L hV).image_of_leftInverse S.smooth S.ret S.left

/-- The vectors of the frame are tangent to the sheet. -/
theorem fr_mem {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) {V : Set (TorusQ L)} (hV : IsOpen V)
    {e : E} (he : torusPi L e ∈ V) (j : Fin n) :
    S.fr b e j ∈ X.PObj.submanifoldTangent (s '' V) (s (torusPi L e)) := by
  rw [submanifoldTangent_image_of_leftInverse S.smooth S.ret S.left
    (isSmoothSubmanifold_g1wTP L hV) he]
  refine mem_image_of_mem _ ?_
  have hT := chartTangent_g1wTP L hV he (mem_g1wTCh L _)
  obtain ⟨β, hβ, hβv⟩ := hT.symm ▸ mem_univ (b j)
  have : β = g1wTVec L (torusPi L e) (b j) :=
    chartVec_injOn (isChart_g1wTCh L _) (mem_g1wTCh L _) (levelVal_tangentProj_of_mem hβ)
      (levelVal_g1wTVec L _ _) (hβv.trans (chartVec_g1wTVec L (mem_g1wTCh L _) _).symm)
  exact this ▸ hβ

/-- The base point of the vectors of the frame. -/
theorem levelVal_fr {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (e : E) (j : Fin n) :
    X.PObj.levelVal 1 (X.PObj.tangentProj (S.fr b e j)) = s (torusPi L e) :=
  (levelVal_tangentProj_tangentMap S.smooth _).trans (congrArg s (levelVal_g1wTVec L _ _))

/-- `Tr` maps the frame back to the frame of the torus. -/
theorem tangentMap_ret_fr {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (e : E) (j : Fin n) :
    tangentMap S.ret (S.fr b e j) = g1wTVec L (torusPi L e) (b j) :=
  tangentMap_tangentMap_of_leftInverse S.smooth S.ret S.left _

/-! ### The graph charts -/

/-- **`Ts` in the charts**: if `s ∘ π` is `e ↦ c₀ + A e` near `e₀` in the chart `φ`, a tangent
vector with chart vector `v` is sent by `Ts` to the one with chart vector `A v`. -/
theorem chartVec_tangentMap {φ : MChart Obj} (hφ : X.PObj.IsChart φ) {A : E →L[ℝ] φ.model.E 0}
    {c₀ : φ.model.E 0} {e₀ : E} {ρ : ℝ} (hρ : ρ ≤ 1 / 4)
    (hA : ∀ e ∈ Metric.ball e₀ ρ, s (torusPi L e) ∈ φ.source ∧ φ (s (torusPi L e)) = c₀ + A e)
    {e : E} (he : e ∈ Metric.ball e₀ ρ) {α : (g1wTP L).TangentSpace}
    (hα : (g1wTP L).levelVal 1 ((g1wTP L).tangentProj α) = torusPi L e) :
    chartVec hφ (tangentMap S.smooth α) =
      A (chartVec (isChart_g1wTCh L (torusPi L e₀)) α) := by
  have hq : ∀ e ∈ Metric.ball e₀ ρ, ‖e - e₀‖ < 1 / 4 := fun e he => by
    rw [Metric.mem_ball, dist_eq_norm] at he
    exact he.trans_le hρ
  have h1 := g1wTCh_pi_near L (hq e he)
  set κ := torusLift L (torusPi L e₀) - e₀ with hκ
  refine t4zl_tangentChartMap_of_hasFDerivAt (P := g1wTP L) S.smooth
    (isChart_g1wTCh L (torusPi L e₀)) (isOpen_g1wTCh_O L _) (isRelOpen_g1wTCh L _) hφ hα h1.1
    (hA e he).1 ?_
  change HasFDerivAt (fun z : E => φ (s ((torusChart L (torusPi L e₀)).symm z))) A
    (g1wTCo L (torusPi L e₀) (torusPi L e))
  rw [h1.2]
  have h2 : HasFDerivAt (fun z : E => (c₀ - A κ) + A z) A (e + κ) :=
    (A.hasFDerivAt).const_add _
  refine h2.congr_of_eventuallyEq ?_
  have h3 : ∀ᶠ z in 𝓝 (e + κ), z - κ ∈ Metric.ball e₀ ρ := by
    refine (continuous_sub_right κ).continuousAt.eventually_mem ?_
    rw [add_sub_cancel_right]
    exact Metric.isOpen_ball.mem_nhds he
  filter_upwards [h3] with z hz
  have h4 := g1wTCh_pi_near L (hq _ hz)
  have h5 : (torusChart L (torusPi L e₀)).symm z = torusPi L (z - κ) := by
    have h6 : torusChart L (torusPi L e₀) (torusPi L (z - κ)) = z := by
      refine h4.2.trans ?_
      rw [← hκ]; abel
    have h7 := (torusChart L (torusPi L e₀)).left_inv h4.1
    rw [h6] at h7
    exact h7
  rw [h5, (hA _ hz).2, map_sub]
  abel

/-- **A graph chart of a piece of the sheet** near `s(π e₀)`: its coordinate is an isometry
of `E`, and its frame is `fr b`. -/
theorem exists_graphChart [MeasurableSpace E] [BorelSpace E] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) {φ : MChart Obj} (hφ : X.PObj.IsChart φ)
    {A : E →L[ℝ] φ.model.E 0} {c₀ : φ.model.E 0} {l : φ.model.E 0 →L[ℝ] E}
    (hl : ∀ e, l (A e) = e) {e₀ : E} {ρ : ℝ} (hρ : ρ ≤ 1 / 4)
    (hA : ∀ e ∈ Metric.ball e₀ ρ, s (torusPi L e) ∈ φ.source ∧ φ (s (torusPi L e)) = c₀ + A e)
    {V : Set (TorusQ L)} (hV : IsOpen V) (hVb : V ⊆ torusPi L '' Metric.ball e₀ ρ)
    {N : Set Obj} (hN : N = s '' V) :
    ∃ (c : X.PObj.GraphChart n N) (ψ : E ≃ₜ EuclideanSpace ℝ (Fin n)),
      MeasurePreserving ψ volume volume ∧
      (∀ e ∈ Metric.ball e₀ ρ, torusPi L e ∈ V → c.coord (s (torusPi L e)) = ψ e) ∧
      ∀ e ∈ Metric.ball e₀ ρ, torusPi L e ∈ V → c.tvec (s (torusPi L e)) = S.fr b e := by
  subst hN
  let ψ₀ : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := b.repr.toContinuousLinearEquiv
  have hpt : ∀ y ∈ s '' V, ∃ e ∈ Metric.ball e₀ ρ, torusPi L e ∈ V ∧ s (torusPi L e) = y := by
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨e, he, rfl⟩ := hVb hm
    exact ⟨e, he, hm, rfl⟩
  have hp : ∀ e ∈ Metric.ball e₀ ρ, ψ₀ (l (φ (s (torusPi L e)))) = ψ₀ (l c₀ + e) := fun e he => by
    rw [(hA e he).2, map_add, hl]
  have hdom : (fun y => ψ₀ (l (φ y))) '' (s '' V) =
      (fun e => ψ₀ (l c₀ + e)) '' (Metric.ball e₀ ρ ∩ torusPi L ⁻¹' V) := by
    ext u
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨e, he, heV, rfl⟩ := hpt y hy
      exact ⟨e, ⟨he, heV⟩, (hp e he).symm⟩
    · rintro ⟨e, ⟨he, heV⟩, rfl⟩
      exact ⟨_, mem_image_of_mem s heV, hp e he⟩
  have hdo : IsOpen ((fun e => ψ₀ (l c₀ + e)) '' (Metric.ball e₀ ρ ∩ torusPi L ⁻¹' V)) :=
    ((Homeomorph.addLeft (l c₀)).trans ψ₀.toHomeomorph).isOpenMap _
      (Metric.isOpen_ball.inter (hV.preimage (torus_continuous_pi L)))
  let c : X.PObj.GraphChart n (s '' V) :=
    { φ := φ
      isChart := hφ
      subset_source := fun y hy => by
        obtain ⟨e, he, -, rfl⟩ := hpt y hy
        exact (hA e he).1
      p := (ψ₀ : E →L[ℝ] EuclideanSpace ℝ (Fin n)).comp l
      q := fun u => s (torusPi L (ψ₀.symm u - l c₀))
      q_coord := fun y hy => by
        obtain ⟨e, he, -, rfl⟩ := hpt y hy
        change s (torusPi L (ψ₀.symm (ψ₀ (l (φ (s (torusPi L e))))) - l c₀)) = _
        rw [hp e he, ψ₀.symm_apply_apply, add_sub_cancel_left]
      L := fun _ => A.comp (ψ₀.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] E)
      measurableSet_dom := by
        change MeasurableSet ((fun y => ψ₀ (l (φ y))) '' (s '' V))
        rw [hdom]; exact hdo.measurableSet
      p_L := fun y hy v => by
        change ψ₀ (l (A (ψ₀.symm v))) = v
        rw [hl, ψ₀.apply_symm_apply]
      range_L := fun y hy => by
        obtain ⟨e, he, heV, rfl⟩ := hpt y hy
        have h1 : torusPi L e ∈ (g1wTCh L (torusPi L e₀)).source := by
          rw [Metric.mem_ball, dist_eq_norm] at he
          exact (g1wTCh_pi_near L (he.trans_le hρ)).1
        unfold MPolyfold.chartTangent
        rw [submanifoldTangent_image_of_leftInverse S.smooth S.ret S.left
          (isSmoothSubmanifold_g1wTP L hV) heV, image_image]
        have h2 : (fun α => chartVec hφ (tangentMap S.smooth α)) ''
            (g1wTP L).submanifoldTangent V (torusPi L e) = (fun v : E => A v) ''
              ((g1wTP L).chartTangent (isChart_g1wTCh L (torusPi L e₀)) V (torusPi L e)) :=
          (image_congr fun α hα => S.chartVec_tangentMap hφ hρ hA he
            (levelVal_tangentProj_of_mem hα)).trans (image_comp (fun v : E => A v)
              (fun α => chartVec (isChart_g1wTCh L (torusPi L e₀)) α) _)
        have h3 : (fun v : E => A v) '' ((g1wTP L).chartTangent
            (isChart_g1wTCh L (torusPi L e₀)) V (torusPi L e)) = range (fun v : E => A v) :=
          (congrArg (fun T : Set E => (fun v : E => A v) '' T)
            (chartTangent_g1wTP L hV heV h1)).trans image_univ
        exact (ψ₀.symm.surjective.range_comp A).trans (h2.trans h3).symm
      hasFDerivWithinAt := fun y hy => by
        obtain ⟨e, he, heV, rfl⟩ := hpt y hy
        change HasFDerivWithinAt (fun u => φ (s (torusPi L (ψ₀.symm u - l c₀)))) _ _
          (ψ₀ (l (φ (s (torusPi L e)))))
        rw [hp e he]
        refine HasFDerivAt.hasFDerivWithinAt ?_
        have h2 : HasFDerivAt (fun u => (c₀ - A (l c₀)) +
            (A.comp (ψ₀.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] E)) u)
            (A.comp (ψ₀.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] E)) (ψ₀ (l c₀ + e)) :=
          (ContinuousLinearMap.hasFDerivAt _).const_add _
        refine h2.congr_of_eventuallyEq ?_
        have h3 : ∀ᶠ u in 𝓝 (ψ₀ (l c₀ + e)), ψ₀.symm u - l c₀ ∈ Metric.ball e₀ ρ := by
          refine ((ψ₀.symm.continuous.sub continuous_const).continuousAt
            (x := ψ₀ (l c₀ + e))).eventually_mem ?_
          change _ ∈ 𝓝 (ψ₀.symm (ψ₀ (l c₀ + e)) - l c₀)
          rw [ψ₀.symm_apply_apply, add_sub_cancel_left]
          exact Metric.isOpen_ball.mem_nhds he
        filter_upwards [h3] with u hu
        rw [(hA _ hu).2, map_sub]
        change _ = c₀ - A (l c₀) + A (ψ₀.symm u)
        abel
      continuousOn_L := continuousOn_const }
  refine ⟨c, (Homeomorph.addLeft (l c₀)).trans b.repr.toHomeomorph, ?_, fun e he _ => hp e he,
    fun e he heV => funext fun j => ?_⟩
  · exact b.measurePreserving_repr.comp (measurePreserving_add_left volume (l c₀))
  · have hy : s (torusPi L e) ∈ s '' V := mem_image_of_mem s heV
    refine chartVec_injOn hφ (hA e he).1 (levelVal_tangentProj_of_mem (c.tvec_mem hy j))
      (S.levelVal_fr b e j) ?_
    refine (c.chartVec_tvec hy j).trans ?_
    have h1 : torusPi L e ∈ (g1wTCh L (torusPi L e₀)).source := by
      rw [Metric.mem_ball, dist_eq_norm] at he
      exact (g1wTCh_pi_near L (he.trans_le hρ)).1
    rw [fr, S.chartVec_tangentMap hφ hρ hA he (levelVal_g1wTVec L _ _), chartVec_g1wTVec L h1]
    change A (ψ₀.symm (GraphChart.bvec j)) = A (b j)
    exact congrArg A (b.repr_symm_single j)

/-! ### The weight near the sheet -/

include S in
/-- The points of the sheet near `s(m₀)` are fixed by the natural action of the isotropy group of
`s(m₀)`, as all isotropy groups along the sheet have the same order. -/
theorem isotropy_smul_eq {m₀ : TorusQ L} (R : X.NaturalRep (s m₀)) {m : TorusQ L}
    (hm : s m ∈ R.U) (g : X.Isotropy (s m₀)) : R.Φ g (s m) = s m := by
  classical
  have hsrc : ∀ h : X.Isotropy (s m), X.src h.1 = s m := fun h => h.src_val
  have htgt : ∀ h : X.Isotropy (s m), X.tgt h.1 = s m := fun h => h.tgt_val
  have hex : ∀ h : X.Isotropy (s m), ∃ g, R.Γ g (s m) = h.1 := fun h => by
    obtain ⟨g, hg, -⟩ := R.existsUnique_Γ h.1 (by rw [hsrc]; exact hm) (by rw [htgt]; exact hm)
    change R.Γ g (X.src h.1) = h.1 at hg
    rw [hsrc] at hg
    exact ⟨g, hg⟩
  choose F hF using hex
  have hinj : Injective F := fun h h' e => GroupoidStr.Isotropy.ext (by rw [← hF h, ← hF h', e])
  have hb := hinj.bijective_of_nat_card_le (by rw [S.card, S.card])
  obtain ⟨h, rfl⟩ := hb.2 g
  rw [← R.tgt_Γ _ _ hm, hF, htgt]

include S in
/-- **Near the sheet a functor with support the saturation of the sheet is the sheet with its
weight.** -/
theorem weight {Θ : Obj → ℚ} (h0 : ∀ y, 0 ≤ Θ y)
    {q : ℚ} (hq : ∀ m, Θ (s m) = q)
    (hsupp : ∀ y, 0 < Θ y → ∃ m, X.π (s m) = X.π y) (m₀ : TorusQ L) :
    ∃ W, IsOpen W ∧ s m₀ ∈ W ∧ ∀ y ∈ W, Θ y = (range s).indicator (fun _ => q) y := by
  obtain ⟨R, -⟩ := X.theorem_7_1_13 (s m₀) isOpen_univ (mem_univ _)
  have hc : Continuous fun y => s (r y) := S.continuous_s.comp S.continuous_r
  refine ⟨R.U ∩ (fun y => s (r y)) ⁻¹' R.U, R.isOpen_U.inter (R.isOpen_U.preimage hc),
    ⟨R.mem_U, by change s (r (s m₀)) ∈ R.U; rw [S.left]; exact R.mem_U⟩, fun y hy => ?_⟩
  by_cases h : y ∈ range s
  · rw [indicator_of_mem h]
    obtain ⟨m, rfl⟩ := h
    exact hq m
  · rw [indicator_of_notMem h]
    refine le_antisymm (not_lt.1 fun hpos => h ?_) (h0 y)
    obtain ⟨m, hm⟩ := hsupp y hpos
    obtain ⟨φ, hφs, hφt⟩ := (X.π_eq_π_iff).1 hm
    have hr : r y = m := by
      rw [← hφt, ← S.inv φ, hφs, S.left]
    have hmU : s m ∈ R.U := by have := hy.2; rw [mem_preimage, hr] at this; exact this
    obtain ⟨g, hg, -⟩ := R.existsUnique_Γ φ (by rw [hφs]; exact hmU) (by rw [hφt]; exact hy.1)
    change R.Γ g (X.src φ) = φ at hg
    refine ⟨m, ?_⟩
    have h1 := R.tgt_Γ g _ hmU
    rw [S.isotropy_smul_eq R hmU g] at h1
    rw [← h1, ← hφs, hg, hφt]

/-! ### The lattice sheet -/

/-- **A functor `Θ` with support the saturation of the sheet and value `q > 0` on it is a
`LatticeSheet`.** -/
theorem latticeSheet [MeasurableSpace E] [BorelSpace E] {Θ : Obj → ℚ}
    (h0 : ∀ y, 0 ≤ Θ y)
    {q : ℚ} (hq0 : 0 < q) (hq : ∀ m, Θ (s m) = q)
    (hsupp : ∀ y, 0 < Θ y → ∃ m, X.π (s m) = X.π y) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) :
    G1WLat.LatticeSheet (X := X) L Θ n q k (fun e => s (torusPi L e)) (S.fr b) := by
  have hrange : range (fun e => s (torusPi L e)) = range s := by
    rw [show (fun e => s (torusPi L e)) = s ∘ torusPi L from rfl,
      (torus_pi_surjective L).range_comp]
  exact
  { continuous_obj := S.continuous_s.comp (torus_continuous_pi L)
    obj_eq := fun e e' h => congrArg s ((g3e_pi_eq_iff L).2 h)
    mem_of_π_eq := fun e e' h => (g3e_pi_eq_iff L).1 (by
      obtain ⟨φ, hs, ht⟩ := (X.π_eq_π_iff).1 h
      rw [← S.left (torusPi L e), ← S.left (torusPi L e')]
      rw [← hs, ← ht]
      exact S.inv φ)
    exists_π_eq := fun y hy => by
      obtain ⟨m, hm⟩ := hsupp y hy
      obtain ⟨e, rfl⟩ := torus_pi_surjective L m
      exact ⟨e, hm⟩
    card_isotropy := fun e => S.card _
    pos := hq0
    weight := fun e₀ => by
      rw [hrange]
      exact S.weight h0 hq hsupp (torusPi L e₀)
    chart := fun e₀ => by
      obtain ⟨φ, hφ, A, c₀, l, ρ₀, hρ₀, hl, hA₀⟩ := S.flat e₀
      set ρ := min ρ₀ (1 / 4) with hρdef
      have hρ : ρ ≤ 1 / 4 := min_le_right _ _
      have hρ0 : 0 < ρ := lt_min hρ₀ (by norm_num)
      have hA : ∀ e ∈ Metric.ball e₀ ρ, s (torusPi L e) ∈ φ.source ∧
          φ (s (torusPi L e)) = c₀ + A e := fun e he =>
        hA₀ e (Metric.ball_subset_ball (min_le_left _ _) he)
      have hVo : IsOpen (torusPi L '' Metric.ball e₀ ρ) :=
        torus_isOpenMap_pi L _ Metric.isOpen_ball
      refine ⟨ρ, hρ0, hρ.trans (by norm_num), r ⁻¹' (torusPi L '' Metric.ball e₀ ρ),
        hVo.preimage S.continuous_r, ?_, ?_, fun U hU hxU hUW => ?_⟩
      · rw [mem_preimage, S.left]
        exact mem_image_of_mem _ (Metric.mem_ball_self hρ0)
      · rintro _ ⟨⟨e', rfl⟩, h⟩
        rw [mem_preimage, S.left] at h
        obtain ⟨e, he, hee⟩ := h
        exact ⟨e, he, congrArg s hee⟩
      · have hVb : s ⁻¹' U ⊆ torusPi L '' Metric.ball e₀ ρ := fun m hm => by
          have := hUW hm
          rwa [mem_preimage, S.left] at this
        obtain ⟨c, ψ, h1, h2, h3⟩ := S.exists_graphChart b hφ hl hρ hA
          (hU.preimage S.continuous_s) hVb
          (N := range (fun e => s (torusPi L e)) ∩ U) (by
            rw [hrange, inter_comm, image_preimage_eq_inter_range])
        exact ⟨c, ψ, h1, h2, h3⟩ }

end G3eSec

end GWMemoir
