import SFT.Orientation.PathOr
import SFT.Orientation.PointExists
import SFT.Orientation.PointNear
import SFT.Orientation.PointContinuous

/-!
# The orientations on a ball around the centre of a chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §6.4.

For the smooth points `p` near the centre of a chart the operator of the floor at `p` has an orientation, and `Λ_p`, `Γ_p` carry it to an orientation of the linearization `Df(p)` of the filled section.

* `CentreSetup.IsPtOr`: an orientation of `Df(p)` which corresponds to the orientation of the floor at `p`.
* **`CentreSetup.exists_isOrn_ball`**: if these orientations are continuous along the segments from the centre of a ball, then they are continuous on the smooth points of the ball.
* `CentreSetup.exists_ball`: a ball in which all the conditions hold.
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype Shifted.dec Shifted.fin

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} {S : CentreSetup a 𝔉 bp hx}

/-! ## 1. Orientations at a point -/

/-- **The orientation `r` of `A` corresponds to the orientation of the floor at `p`**, for all choices at `p`. -/
def IsPtOr {p : (KSrc S.T.i.X S.𝒜 S.h) 0} (hp : S.pt p ∈ S.T.i.X.O) (A : FredholmOp ((KSrc S.T.i.X S.𝒜 S.h) 0) S.Frm₀) (r : Or A) : Prop :=
  ∀ (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) (Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm) (Γ : S.Frm₀ ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0), IsGoodPt d Λ Γ → ∀ hn : Orientation.Near Λ Γ A d.op, Orientation.glue hn r = d.or S.nodup S.all

/-- There are choices at `p` for which the operator of the floor is near to `A`. -/
def HasPt {p : (KSrc S.T.i.X S.𝒜 S.h) 0} (hp : S.pt p ∈ S.T.i.X.O) (A : FredholmOp ((KSrc S.T.i.X S.𝒜 S.h) 0) S.Frm₀) : Prop :=
  ∃ (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) (Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm) (Γ : S.Frm₀ ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0), IsGoodPt d Λ Γ ∧ Orientation.Near Λ Γ A d.op

/-- Such an orientation is unique. -/
theorem IsPtOr.eq {p : (KSrc S.T.i.X S.𝒜 S.h) 0} {hp : S.pt p ∈ S.T.i.X.O} {A : FredholmOp ((KSrc S.T.i.X S.𝒜 S.h) 0) S.Frm₀} {r r' : Or A} (h : IsPtOr hp A r) (h' : IsPtOr hp A r') (hA : HasPt hp A) : r = r' := by
  obtain ⟨d, Λ, Γ, hg, hn⟩ := hA
  exact glue_injective hn ((h d Λ Γ hg hn).trans (h' d Λ Γ hg hn).symm)

/-- The point can be replaced by an equal one. -/
theorem IsPtOr.cast {p p' : (KSrc S.T.i.X S.𝒜 S.h) 0} {hp : S.pt p ∈ S.T.i.X.O} {A : FredholmOp ((KSrc S.T.i.X S.𝒜 S.h) 0) S.Frm₀} {r : Or A} (h : IsPtOr hp A r) (e : p = p') (hp' : S.pt p' ∈ S.T.i.X.O) : IsPtOr hp' A r := by
  subst e; exact h

theorem HasPt.cast {p p' : (KSrc S.T.i.X S.𝒜 S.h) 0} {hp : S.pt p ∈ S.T.i.X.O} {A : FredholmOp ((KSrc S.T.i.X S.𝒜 S.h) 0) S.Frm₀} (h : HasPt hp A) (e : p = p') (hp' : S.pt p' ∈ S.T.i.X.O) : HasPt hp' A := by
  subst e; exact h

/-- The condition of `HasPointOr` at one point. -/
theorem exists_read_at {p : (KSrc S.T.i.X S.𝒜 S.h) 0} {hp : S.pt p ∈ S.T.i.X.O} {A : FredholmOp ((KSrc S.T.i.X S.𝒜 S.h) 0) S.Frm₀} {r : Or A} (hA : HasPt hp A) (h : IsPtOr hp A r) :
    ∃ (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) (Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm) (Γ : S.Frm₀ ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0), IsDerPt d Λ ∧ IsFibrePt d Γ ∧ ∃ hn : Orientation.Near Λ Γ A d.op, Orientation.glue hn r = d.or S.nodup S.all := by
  obtain ⟨d, Λ, Γ, hg, hn⟩ := hA
  exact ⟨d, Λ, Γ, hg.der, hg.fib, hn, h d Λ Γ hg hn⟩

/-! ## 2. The smooth points of a ball -/

/-- The smooth points of a ball are a convex set. -/
theorem convex_smPts (c : (KSrc S.T.i.X S.𝒜 S.h) 0) (ρ : ℝ) : Convex ℝ {z : (KSrc S.T.i.X S.𝒜 S.h) 1 | (KSrc S.T.i.X S.𝒜 S.h).toBase 1 z ∈ ball c ρ ∧ (KSrc S.T.i.X S.𝒜 S.h).toBase 1 z ∈ (KSrc S.T.i.X S.𝒜 S.h).smooth} :=
  ((convex_ball c ρ).inter (KSrc S.T.i.X S.𝒜 S.h).smooth.convex).linear_preimage ((KSrc S.T.i.X S.𝒜 S.h).toBase 1 : (KSrc S.T.i.X S.𝒜 S.h) 1 →ₗ[ℝ] (KSrc S.T.i.X S.𝒜 S.h) 0)

/-- The segment between two smooth points of a ball, on the level `1`. -/
def segPt {c : (KSrc S.T.i.X S.𝒜 S.h) 0} {ρ : ℝ} (z₀ z₁ : S.SmPts (ball c ρ)) (t : ℝ) : S.SmPts (ball c ρ) :=
  ⟨z₀.1 + Real.smoothTransition t • (z₁.1 - z₀.1), (convex_smPts c ρ).add_smul_sub_mem z₀.2 z₁.2 ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩⟩

variable {c : (KSrc S.T.i.X S.𝒜 S.h) 0} {ρ : ℝ} (z₀ z₁ : S.SmPts (ball c ρ))

theorem base_segPt (t : ℝ) : (segPt z₀ z₁ t).base = S.seg z₀.base z₁.base t := by
  simp only [segPt, SmPts.base, seg, map_add, map_smul, map_sub]

theorem segPt_zero : segPt z₀ z₁ 0 = z₀ := Subtype.ext (by simp [segPt])

theorem segPt_one : segPt z₀ z₁ 1 = z₁ := Subtype.ext (by simp [segPt])

theorem continuous_segPt : Continuous (segPt z₀ z₁) := (continuous_const.add (Real.smoothTransition.continuous.smul continuous_const)).subtype_mk _

/-! ## 3. The orientations near the centre -/

theorem contractible_smPts (z₀ : S.SmPts (ball c ρ)) : ContractibleSpace (S.SmPts (ball c ρ)) := (convex_smPts c ρ).contractibleSpace ⟨z₀.1, z₀.2⟩

theorem locPath_smPts (c : (KSrc S.T.i.X S.𝒜 S.h) 0) (ρ : ℝ) : LocallyPathConnectedSpace (S.SmPts (ball c ρ)) := (convex_smPts c ρ).locallyPathConnectedSpace

variable {hO : ∀ p ∈ ball c ρ, S.pt p ∈ S.T.i.X.O} {D : S.SmPts (ball c ρ) → FredholmOp ((KSrc S.T.i.X S.𝒜 S.h) 0) S.Frm₀}

/-- The orientations along a segment, for the points on the level `1`. -/
theorem exists_isOrn_segPt {hm : ∀ t, S.pt (S.seg z₀.base z₁.base t) ∈ S.T.i.X.O} (h : SegOr z₀.base z₁.base hm fun t => D (segPt z₀ z₁ t)) :
    ∃ θ : ∀ t, Or (D (segPt z₀ z₁ t)), IsOrn (fun t => D (segPt z₀ z₁ t)) θ ∧ ∀ t, IsPtOr (hO _ (segPt z₀ z₁ t).2.1) (D (segPt z₀ z₁ t)) (θ t) :=
  ⟨h.choose, h.choose_spec.1, fun t => IsPtOr.cast (h.choose_spec.2 t) (base_segPt z₀ z₁ t).symm _⟩

/-- The property of the orientation depends only on the point. -/
theorem IsPtOr.move {θ : ∀ z, Or (D z)} {y y' : S.SmPts (ball c ρ)} (e : y = y') (h : IsPtOr (hO _ y.2.1) (D y) (θ y)) : IsPtOr (hO _ y'.2.1) (D y') (θ y') := by
  subst e; exact h

/-- An orientation of the floor at one point is carried along the segments. -/
theorem isPtOr_of_seg (hD : Continuous D) (hP : ∀ z, HasPt (hO _ z.2.1) (D z)) {θ : ∀ z, Or (D z)} (hθ : IsOrn D θ) (h₀ : IsPtOr (hO _ z₀.2.1) (D z₀) (θ z₀)) {hm : ∀ t, S.pt (S.seg z₀.base z₁.base t) ∈ S.T.i.X.O} (h : SegOr z₀.base z₁.base hm fun t => D (segPt z₀ z₁ t)) :
    IsPtOr (hO _ z₁.2.1) (D z₁) (θ z₁) := by
  have k := exists_isOrn_segPt (hO := hO) z₀ z₁ h
  have k1 := k.choose_spec.1
  have k2 := k.choose_spec.2
  have h3 : IsOrn (fun t => D (segPt z₀ z₁ t)) fun t => θ (segPt z₀ z₁ t) := hθ.comp (continuous_segPt z₀ z₁)
  have h4 : θ (segPt z₀ z₁ 0) = k.choose 0 := (IsPtOr.move (hO := hO) (segPt_zero z₀ z₁).symm h₀).eq (k2 0) (hP _)
  have h5 := IsOrn.eq_of_eq (hD.comp (continuous_segPt z₀ z₁)) h3 k1 0 h4 1
  refine IsPtOr.move (hO := hO) (segPt_one z₀ z₁) ?_
  rw [h5]; exact k2 1

/-- At the start of the segments there is an orientation. -/
theorem exists_isPtOr_start {hm : ∀ t, S.pt (S.seg z₀.base z₀.base t) ∈ S.T.i.X.O} (h : SegOr z₀.base z₀.base hm fun t => D (segPt z₀ z₀ t)) : ∃ r : Or (D z₀), IsPtOr (hO _ z₀.2.1) (D z₀) r := by
  have k := exists_isOrn_segPt (hO := hO) z₀ z₀ h
  have key : ∀ y : S.SmPts (ball c ρ), y = z₀ → ∀ r : Or (D y), IsPtOr (hO _ y.2.1) (D y) r → ∃ r : Or (D z₀), IsPtOr (hO _ z₀.2.1) (D z₀) r := fun y e r hr => by subst e; exact ⟨r, hr⟩
  exact key _ (segPt_zero z₀ z₀) _ (k.choose_spec.2 0)

/-- **The orientations on a ball.** If the orientations which correspond to the floors are continuous along all segments from the centre, then they are continuous on the smooth points of the ball. -/
theorem exists_isOrn_ball (hD : Continuous D) (hP : ∀ z, HasPt (hO _ z.2.1) (D z))
    (hs : ∀ z : S.SmPts (ball c ρ), ∃ (hm : ∀ t, S.pt (S.seg z₀.base z.base t) ∈ S.T.i.X.O), SegOr z₀.base z.base hm fun t => D (segPt z₀ z t)) : ∃ θ : ∀ z, Or (D z), IsOrn D θ ∧ ∀ z, IsPtOr (hO _ z.2.1) (D z) (θ z) := by
  have := contractible_smPts z₀
  have := locPath_smPts (S := S) c ρ
  have h₀ := exists_isPtOr_start (hO := hO) z₀ (hs z₀).choose_spec
  have h := Orientation.exists_isOrn ⟨D, hD⟩ z₀ h₀.choose
  have h1 : IsPtOr (hO _ z₀.2.1) (D z₀) (h.choose z₀) := by rw [h.choose_spec.2]; exact h₀.choose_spec
  exact ⟨h.choose, h.choose_spec.1, fun z => isPtOr_of_seg z₀ z hD hP h.choose_spec.1 h1 (hs z).choose_spec⟩

variable (S) in
/-- Near the centre every smooth point has good choices. -/
theorem exists_isGoodPt (hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hA : S.T.i.X.AreaNear) :
    ∃ W₀ : Set ((KSrc S.T.i.X S.𝒜 S.h) 0), IsOpen W₀ ∧ kcen S.T.i.X S.𝒜 S.h ∈ W₀ ∧ ∃ hO : ∀ p ∈ W₀, S.pt p ∈ S.T.i.X.O,
      ∀ z : S.SmPts W₀, ∃ (d : PtChoice (hO _ z.2.1) S.𝒜 𝔉 S.d.ray S.l) (Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm) (Γ : S.Frm₀ ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0), IsGoodPt d Λ Γ := by
  have h := S.exists_ptChoice hd hF hn hb hA
  have h' := h.choose_spec
  refine ⟨h.choose, h'.1, h'.2.1, h'.2.2.choose, fun z => ?_⟩
  have e := h'.2.2.choose_spec z
  have e' := e.choose_spec.choose_spec.choose_spec
  exact ⟨e.choose, e.choose_spec.choose, e.choose_spec.choose_spec.choose, ⟨e'.1, e'.2.1, e'.2.2.1, e'.2.2.2⟩⟩

/-- Good choices at a point of a set with the property `NearPt`. -/
theorem hasPt_of_nearPt {W₁ : Set ((KSrc S.T.i.X S.𝒜 S.h) 0)} {hO₁ : ∀ p ∈ W₁, S.pt p ∈ S.T.i.X.O} (hW₁ : S.NearPt W₁ hO₁) (z : S.SmPts W₁)
    (h : ∃ (d : PtChoice (hO₁ _ z.2.1) S.𝒜 𝔉 S.d.ray S.l) (Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm) (Γ : S.Frm₀ ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0), IsGoodPt d Λ Γ) : ∃ hf : (fderiv ℝ S.f z.base).IsFredholm, HasPt (hO₁ _ z.2.1) ⟨fderiv ℝ S.f z.base, hf⟩ := by
  obtain ⟨d, Λ, Γ, hg⟩ := h
  have k := hW₁ z d Λ Γ hg.der hg.fib
  exact ⟨k.choose, d, Λ, Γ, hg, k.choose_spec⟩

variable (S) in
/-- Near the centre the linearization at a smooth point is Fredholm and near to the operators of the floors. -/
theorem exists_hasPt (hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough) (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hA : S.T.i.X.AreaNear) :
    ∃ W₀ : Set ((KSrc S.T.i.X S.𝒜 S.h) 0), IsOpen W₀ ∧ kcen S.T.i.X S.𝒜 S.h ∈ W₀ ∧ ∃ hO : ∀ p ∈ W₀, S.pt p ∈ S.T.i.X.O, ∀ z : S.SmPts W₀, ∃ hf : (fderiv ℝ S.f z.base).IsFredholm, HasPt (hO _ z.2.1) ⟨fderiv ℝ S.f z.base, hf⟩ := by
  obtain ⟨W₁, a1, a2, hO₁, hW₁⟩ := S.exists_nearPt hd hF hsec hn hb hA
  obtain ⟨W₂, b1, b2, hO₂, hW₂⟩ := S.exists_isGoodPt hd hF hn hb hA
  have hN : S.NearPt (W₁ ∩ W₂) fun p hp => hO₁ p hp.1 := NearPt.mono S hW₁ inter_subset_left
  exact ⟨W₁ ∩ W₂, a1.inter b1, ⟨a2, b2⟩, fun p hp => hO₁ p hp.1, fun z => hasPt_of_nearPt hN z (hW₂ ⟨z.1, z.2.1.2, z.2.2⟩)⟩

variable (S) in
/-- `Df` is continuous near the centre. -/
theorem exists_continuousOn_fderiv : ∃ W₀ : Set ((KSrc S.T.i.X S.𝒜 S.h) 0), IsOpen W₀ ∧ kcen S.T.i.X S.𝒜 S.h ∈ W₀ ∧ ContinuousOn (fderiv ℝ S.f) W₀ := by
  have := S.node; have := S.iface; have := S.top
  have h := S.filled.exists_contDiffOn S.level S.top_eq
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.2.2.2.2.1⟩

variable (S) in
/-- **A ball around the centre** in which all the conditions hold. -/
theorem exists_ball (B : S.JBall) {r' : ℝ} (hr' : 0 < r') (hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough) (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hA : S.T.i.X.AreaNear) :
    ∃ ν, ∃ ρ > 0, ContinuousOn (fderiv ℝ S.f) (ball (kcen S.T.i.X S.𝒜 S.h) ρ) ∧ ∃ h : ∀ p ∈ ball (kcen S.T.i.X S.𝒜 S.h) ρ, S.IsNearPt B.r r' p ∧ S.IsFloorPt ν p,
      ∀ z : S.SmPts (ball (kcen S.T.i.X S.𝒜 S.h) ρ), ∃ hf : (fderiv ℝ S.f z.base).IsFredholm, HasPt (h _ z.2.1).1.mem ⟨fderiv ℝ S.f z.base, hf⟩ := by
  obtain ⟨ν, hν⟩ := S.eventually_isFloorPt
  obtain ⟨W₁, a1, a2, hO₁, hW₁⟩ := S.exists_hasPt hd hF hsec hn hb hA
  obtain ⟨W₃, c1, c2, c3⟩ := S.exists_continuousOn_fderiv
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff_ball.1 ((S.eventually_isNearPt B.pos hr').and (hν.and ((a1.eventually_mem a2).and (c1.eventually_mem c2))))
  exact ⟨ν, ρ, hρ, c3.mono fun p hp => (h p hp).2.2.2, fun p hp => ⟨(h p hp).1, (h p hp).2.1⟩, fun z => hW₁ ⟨z.1, (h _ z.2.1).2.2.1, z.2.2⟩⟩

/-- The centre as a point on the level `1`. -/
def cenPt (hρ : 0 < ρ) : S.SmPts (ball (kcen S.T.i.X S.𝒜 S.h) ρ) := ⟨S.M.cen, by rw [S.M_cen]; exact ⟨mem_ball_self hρ, kcen_mem_smooth⟩⟩

/-- The orientations along the segments from the centre. -/
theorem exists_segOr_ball {B : S.JBall} {r' : ℝ} (hseg : ∀ {ν : S.ConOr} {z₀ z₁ : (KSrc S.T.i.X S.𝒜 S.h) 0}, z₀ ∈ (KSrc S.T.i.X S.𝒜 S.h).smooth → z₁ ∈ (KSrc S.T.i.X S.𝒜 S.h).smooth → ∀ hz : ∀ t, S.IsNearPt B.r r' (S.seg z₀ z₁ t), (∀ t, S.IsFloorPt ν (S.seg z₀ z₁ t)) →
      ∀ {L : ℝ → FredholmOp ((KSrc S.T.i.X S.𝒜 S.h) 0) S.Frm₀}, Continuous L → (∀ t, HasPt (hz t).mem (L t)) → SegOr z₀ z₁ (fun t => (hz t).mem) L)
    {ν : S.ConOr} (h : ∀ p ∈ ball c ρ, S.IsNearPt B.r r' p ∧ S.IsFloorPt ν p) (hD : Continuous D) (hP : ∀ z, HasPt (h _ z.2.1).1.mem (D z)) :
    ∃ hm : ∀ t, S.pt (S.seg z₀.base z₁.base t) ∈ S.T.i.X.O, SegOr z₀.base z₁.base hm fun t => D (segPt z₀ z₁ t) := by
  have hmem : ∀ t, S.seg z₀.base z₁.base t ∈ ball c ρ := fun t => base_segPt z₀ z₁ t ▸ (segPt z₀ z₁ t).2.1
  exact ⟨fun t => (h _ (hmem t)).1.mem, hseg z₀.2.2 z₁.2.2 (fun t => (h _ (hmem t)).1) (fun t => (h _ (hmem t)).2) (hD.comp (continuous_segPt z₀ z₁)) fun t => HasPt.cast (hP (segPt z₀ z₁ t)) (base_segPt z₀ z₁ t) _⟩

/-- The statement `HasPointOr` from the orientations on a ball. -/
theorem hasPointOr_of_ball {ρ : ℝ} {D : S.SmPts (ball (kcen S.T.i.X S.𝒜 S.h) ρ) → FredholmOp ((KSrc S.T.i.X S.𝒜 S.h) 0) S.Frm₀} {hO : ∀ p ∈ ball (kcen S.T.i.X S.𝒜 S.h) ρ, S.pt p ∈ S.T.i.X.O} (hρ : 0 < ρ) (hD : Continuous D) (hDe : ∀ z, (D z).1 = fderiv ℝ S.f z.base)
    (hP : ∀ z, HasPt (hO _ z.2.1) (D z)) (hθ : ∃ θ : ∀ z, Or (D z), IsOrn D θ ∧ ∀ z, IsPtOr (hO _ z.2.1) (D z) (θ z)) : S.HasPointOr :=
  ⟨ball (kcen S.T.i.X S.𝒜 S.h) ρ, isOpen_ball, mem_ball_self hρ, hO, D, hD, hDe, hθ.choose, hθ.choose_spec.1, fun z => exists_read_at (hP z) (hθ.choose_spec.2 z)⟩

/-- The family of the linearizations on a ball. -/
theorem exists_family_ball (hc : ContinuousOn (fderiv ℝ S.f) (ball c ρ)) (hP : ∀ z : S.SmPts (ball c ρ), ∃ hf : (fderiv ℝ S.f z.base).IsFredholm, HasPt (hO _ z.2.1) ⟨fderiv ℝ S.f z.base, hf⟩) :
    ∃ D : S.SmPts (ball c ρ) → FredholmOp ((KSrc S.T.i.X S.𝒜 S.h) 0) S.Frm₀, Continuous D ∧ (∀ z, (D z).1 = fderiv ℝ S.f z.base) ∧ ∀ z, HasPt (hO _ z.2.1) (D z) :=
  ⟨fun z => ⟨fderiv ℝ S.f z.base, (hP z).choose⟩, continuous_induced_rng.2 (hc.comp_continuous (((KSrc S.T.i.X S.𝒜 S.h).toBase 1).continuous.comp continuous_subtype_val) fun z => z.2.1), fun _ => rfl, fun z => (hP z).choose_spec⟩

end CentreSetup

end SFT
