import SFT.Orientation.PathFamily
import SFT.Orientation.PathFloorAt

/-!
# The orientations along a segment

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §6.4.

Let `z_t` be the segment from the centre of a chart to a smooth point `z` near the centre. The operators of the floors at the points `z_t` have orientations, and the isomorphisms `Λ_t`, `Γ_t` carry them to orientations of the linearizations `L_t` of the section in the chart.

* `CentreSetup.IsFloorPt`: the conditions on a point near the centre. **`CentreSetup.eventually_isFloorPt`**: they hold near the centre.
* **`CentreSetup.exists_glue_seg`**: the comparison at one point, with the factors of the isomorphisms.
* **`CentreSetup.exists_isOrn_seg`**: along the segment the orientations of `L_t` which correspond to the orientations of the floors are continuous in `t`.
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

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx)

/-! ## 1. The conditions on a point -/

/-- The orientations of the values of the constraints. -/
abbrev ConOr : Type := Or (Orientation.zK (∀ z : S.T.i.X.K.pts, RN (S.T.i.X.K.type z).d × (Fin (levN S.T.i.X z) → ℝ)))

/-- **The conditions on a point near the centre**, for the floors. -/
structure IsFloorPt (ν : S.ConOr) (p : (KSrc S.T.i.X S.𝒜 S.h) 0) : Prop where
  full : ∀ {hp : S.pt p ∈ S.T.i.X.O} (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) {Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm}, IsDerPt d Λ → ∀ q, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts,
    fullEv 0 (isMatched_mapBundle S.𝒜 d.h) (d.D₀.fields S.𝒜 d.h) (le_refl 2) y (d.c.incl (Λ q : d.X₁)).2 = addD S.C.S.F (S.arg p y) (S.vel p q y)
  lev : ∃ g : S.CLSp →L[ℝ] S.CLSp, ‖g - ContinuousLinearMap.id ℝ S.CLSp‖ < 1 ∧ ∀ {hp : S.pt p ∈ S.T.i.X.O} (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) {Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm}, IsDerPt d Λ →
    ∀ (s : (SecX S.T.i.X S.𝒜 S.h) 0) (s' : (sec (isMatched_mapBundle S.𝒜 d.h) 3 (Nat.le_succ 2)) 0),
      (∀ y ∉ (endSystem δ S.T.i.X.hB).pts, sev (isMatched_mapBundle S.𝒜 d.h) (Nat.le_succ 2) 0 y s' = addD S.C.S.F (S.arg p y) (sev (isMatched_mapBundle S.𝒜 S.h) (Nat.le_succ 2) 0 y s)) →
      ∀ v k k', clP d (v, (k', s')) = g (S.clC (v, (k, s)))
  con : ∀ (hp : S.pt p ∈ S.T.i.X.O) (ht : PointCon.IsTransversal (W := S.T.i.X.ptEnds (S.pt p).2) (𝓁 := S.T.i.X.floorLevAt (S.pt p).2) (emC S.T.i.X.L) (aAt hp) (uAt hp) (pointConAt hp S.𝒜)), (pointConAt hp S.𝒜).conOr ht = ν

/-- **All points near the centre satisfy these conditions.** -/
theorem eventually_isFloorPt : ∃ ν, ∀ᶠ p in 𝓝 (kcen S.T.i.X S.𝒜 S.h), S.IsFloorPt ν p := by
  obtain ⟨ν, hν⟩ := S.eventually_conOr
  refine ⟨ν, ?_⟩
  filter_upwards [S.eventually_fullEv, S.eventually_conLev, hν] with p h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The centre satisfies them. -/
example : ∃ ν, S.IsFloorPt ν (kcen S.T.i.X S.𝒜 S.h) := S.eventually_isFloorPt.imp fun _ h => h.self_of_nhds

variable {S}

/-- **The isomorphism of a choice at a point is of the kind which is used here**: it is the derivative of the maps, it keeps the constants, and the slopes at the punctures are those of the centre. -/
structure IsGoodPt {p : (KSrc S.T.i.X S.𝒜 S.h) 0} {hp : S.pt p ∈ S.T.i.X.O} (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) (Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm) (Γ : S.Frm₀ ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0) : Prop where
  der : IsDerPt d Λ
  fib : IsFibrePt d Γ
  const : ∀ q, (d.c.incl (Λ q : d.X₁)).2.1 = S.T.i.X.constEquiv (SecSp.par (kerIncl S.T.i.X S.𝒜 S.h 0 q.1.2.2))
  slope : ∀ x, (d.D₀ x).A = (S.D₀ x).A

/-! ## 2. The comparison at a point -/

/-- **The comparison at a point, with the factors.** -/
theorem exists_glue_seg {ν : S.ConOr} {p : (KSrc S.T.i.X S.𝒜 S.h) 0} {r r' : ℝ} (hz : S.IsNearPt r r' p) (hfl : S.IsFloorPt ν p) {N' : Set S.T.i.X.Srf.S} (hNo : IsOpen N') (hW : (endSystem δ S.T.i.X.hB).pts ⊆ N') (hκ : ∀ y ∈ N', (S.jAt p).J y = S.T.i.X.Srf.j.J y)
    {h' : ((endSystem δ S.T.i.X.hB).withJ (S.jAt p)).IsSmoothCylMap J.Jtilde S.T.i.X.B.a S.T.i.X.B.u}
    (s : Shifted (S.jAt p) N' (mapBundle S.𝒜 S.h) (mapBundle S.𝒜 h') (mapTerm S.𝒜 S.T.i.X.B.a S.T.i.X.B.u) (Shifted.pullTerm S.T.i.X.Srf (S.jAt p) (mapTerm S.𝒜 S.T.i.X.B.a S.T.i.X.B.u)))
    {hA' : (mapBundle S.𝒜 h').IsZeroOrder (Shifted.pullTerm S.T.i.X.Srf (S.jAt p) (mapTerm S.𝒜 S.T.i.X.B.a S.T.i.X.B.u))}
    {hE' : ∀ x ∈ ((endSystem δ S.T.i.X.hB).withJ (S.jAt p)).pts, ∃ U, x ∈ U ∧ HasFrame (mapBundle S.𝒜 h') (Shifted.pullTerm S.T.i.X.Srf (S.jAt p) (mapTerm S.𝒜 S.T.i.X.B.a S.T.i.X.B.u)) U}
    (hc : Cpt (crF 0 (isMatched_mapBundle S.𝒜 h') (le_refl 2) hA' hE') (floorSec S.𝒜 h' (S.𝒪.withJ hNo hW hκ).hasOrbitEnds (le_refl 2) 0))
    {R N : S.Sec₀ ≃L[ℝ] S.Sec₀} {R' M : S.Frm₀ ≃L[ℝ] S.Frm₀} {De : S.T.i.X.Srf.S → E2 →L[ℝ] E2} (hf : S.IsFactors p (uAt hz.mem) R N R' M De)
    {L : FredholmOp ((KSrc S.T.i.X S.𝒜 S.h) 0) S.Frm₀} (d : PtChoice hz.mem S.𝒜 𝔉 S.d.ray S.l) {Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm} {Γ : S.Frm₀ ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0} (hg : IsGoodPt d Λ Γ) (hn : Orientation.Near Λ Γ L d.op) :
    ∃ h₁ : Orientation.Near ((tailE _ _ (R.trans N)).trans S.domE) (tailE PUnit.{1} PUnit.{1} (R'.trans M)) (Orientation.prodOp (Orientation.zK _) (Orientation.prodOp (Orientation.zK _) (s.op (m := 0) (isMatched_mapBundle S.𝒜 S.h) (isMatched_mapBundle S.𝒜 h') (le_refl 2) hA' hE'))) (Orientation.prodOp (Orientation.zK _) (Orientation.prodOp (Orientation.zK _) L)),
      ∀ θ : Or L, sumRay ν (sumRay (oneFloorOr S.T.i.X.B.top) θ) = Orientation.glue h₁ (sumRay (vcx (varAt S.T.i.X.center_mem).rot_rot) (sumRay (vcx (constRot_sq S.𝒪.hasOrbitEnds S.D₀))
        (conjOr (s.secI (isMatched_mapBundle S.𝒜 S.h) (isMatched_mapBundle S.𝒜 h') ((le_refl 2).trans (Nat.le_succ 2)) 0).symm (s.formI (le_refl 2) 0).symm (conjOp_spec _ _ _)
          (tr hc.symm (mapOr (W := (endSystem δ S.T.i.X.hB).withJ (S.jAt p)) S.𝒜 h' (le_refl 2) (S.uses.withJ hNo hW hκ) (l := S.l) S.nodup S.all))))) → Orientation.glue hn θ = d.or S.nodup S.all := by
  have h := exists_sections hz.map hz.small hz.fib.1 hz.fib.2 d hg.fib hNo hW hκ s hc hf
  have h2 := h.choose_spec.choose_spec
  have g := hfl.lev.choose_spec
  have hF := nonempty_floorsNear d hg.der hg.const (fun q y hy => hfl.full d hg.der q y hy) h2.2 g.1 fun v k ζ => g.2 d hg.der ζ _ (h2.2 ζ) v k k
  exact exists_glue_at d hF.some h.choose_spec.choose hn h2.1 ((var_orient d).trans (vcx_varAt hz.mem S.T.i.X.center_mem)) (const_orient d hg.slope) (hfl.con hz.mem d.trans)

/-! ## 3. The orientations along the segment -/

theorem continuous_wAtP_seg (z₀ z₁ : (KSrc S.T.i.X S.𝒜 S.h) 0) : Continuous fun t => S.wAtP (S.seg z₀ z₁ t) := by
  have h1 : Continuous fun t => (S.pt (S.seg z₀ z₁ t)).2 := by
    simp only [pt_seg_snd]
    exact continuous_const.add (Real.smoothTransition.continuous.smul continuous_const)
  exact h1.prodMk (contDiff_ang_seg z₀ z₁).continuous.neg

variable (S) in
/-- **The structures `κ_w = ρ_ϑ^* j(v)` for `w = (v, ϑ)` in a ball**, on which they are smooth in `w` and equal to `j` on one neighbourhood of the punctures. -/
structure JBall where
  N : Set S.T.i.X.Srf.S
  isOpen : IsOpen N
  sub : (endSystem δ S.T.i.X.hB).pts ⊆ N
  r : ℝ
  pos : 0 < r
  fam : ∀ w ∈ ball (0 : S.T.i.X.VS × ((endSystem δ S.T.i.X.hB).Γ → ℝ)) r, SmoothJ S.T.i.X.twistJ w ∧ (∀ y ∈ N, (S.T.i.X.twistJ w).J y = S.T.i.X.Srf.j.J y) ∧ ∀ y, Injective (shiftJ S.T.i.X.Srf.j (S.T.i.X.twistJ w) y)

variable (S) in
/-- There is such a ball. -/
theorem nonempty_jBall : Nonempty S.JBall := by
  have := S.node; have := S.iface; have := S.top
  obtain ⟨N', n1, n2, r, hr, hN⟩ := exists_twistJ S.T.i.D.toFormData S.T.i.X.nodalPts_eq_empty
  exact ⟨⟨N', n1, n2, r, hr, hN⟩⟩

namespace JBall

variable (B : S.JBall)

/-- The ball. -/
abbrev Bl : Set (S.T.i.X.VS × ((endSystem δ S.T.i.X.hB).Γ → ℝ)) := ball 0 B.r

theorem eq (w : B.Bl) : ∀ y ∈ B.N, (S.T.i.X.twistJ w).J y = S.T.i.X.Srf.j.J y := (B.fam w w.2).2.1

theorem map (w : B.Bl) : ((endSystem δ S.T.i.X.hB).withJ (S.T.i.X.twistJ w)).IsSmoothCylMap J.Jtilde S.T.i.X.B.a S.T.i.X.B.u := EndSystem.IsSmoothCylMap.withJ (eventually_eq_of_nhds B.isOpen B.sub (B.eq w)) S.h

theorem shifted (w : B.Bl) : Shifted (S.T.i.X.twistJ w) B.N (mapBundle S.𝒜 S.h) (mapBundle S.𝒜 (B.map w)) (mapTerm S.𝒜 S.T.i.X.B.a S.T.i.X.B.u) (Shifted.pullTerm S.T.i.X.Srf (S.T.i.X.twistJ w) (mapTerm S.𝒜 S.T.i.X.B.a S.T.i.X.B.u)) :=
  Shifted.map S.𝒜 B.isOpen B.sub (B.eq w) S.h (B.map w) (B.fam w w.2).2.2

theorem zeroOrder (w : B.Bl) : (mapBundle S.𝒜 (B.map w)).IsZeroOrder (Shifted.pullTerm S.T.i.X.Srf (S.T.i.X.twistJ w) (mapTerm S.𝒜 S.T.i.X.B.a S.T.i.X.B.u)) := Shifted.isZeroOrder_pullTerm (B.shifted w) (isZeroOrder_mapTerm S.𝒜 S.h)

theorem frame (w : B.Bl) : ∀ x ∈ ((endSystem δ S.T.i.X.hB).withJ (S.T.i.X.twistJ w)).pts, ∃ U, x ∈ U ∧ HasFrame (mapBundle S.𝒜 (B.map w)) (Shifted.pullTerm S.T.i.X.Srf (S.T.i.X.twistJ w) (mapTerm S.𝒜 S.T.i.X.B.a S.T.i.X.B.u)) U :=
  Shifted.hasFrame_pullTerm (B.shifted w) (exists_mapFrame S.𝒜 S.h S.𝒪.hasOrbitEnds)

theorem cpt (w : B.Bl) : Cpt (crF 0 (isMatched_mapBundle S.𝒜 (B.map w)) (le_refl 2) (B.zeroOrder w) (B.frame w)) (floorSec S.𝒜 (B.map w) (S.𝒪.withJ B.isOpen B.sub (B.eq w)).hasOrbitEnds (le_refl 2) 0) :=
  Shifted.cpt_floorSec B.isOpen B.sub (B.eq w) (B.shifted w) (le_refl 2) S.uses (B.zeroOrder w) (B.frame w)

/-- The operator for `κ_w` on the sections and forms of the centre. -/
def opJ (w : B.Bl) : FredholmOp S.Sec₀ S.Frm₀ := (B.shifted w).op (m := 0) (isMatched_mapBundle S.𝒜 S.h) (isMatched_mapBundle S.𝒜 (B.map w)) (le_refl 2) (B.zeroOrder w) (B.frame w)

/-- Its orientation. -/
def orJ (w : B.Bl) : Or (B.opJ w) :=
  conjOr ((B.shifted w).secI (isMatched_mapBundle S.𝒜 S.h) (isMatched_mapBundle S.𝒜 (B.map w)) ((le_refl 2).trans (Nat.le_succ 2)) 0).symm ((B.shifted w).formI (le_refl 2) 0).symm (conjOp_spec _ _ _)
    (tr (B.cpt w).symm (mapOr (W := (endSystem δ S.T.i.X.hB).withJ (S.T.i.X.twistJ w)) S.𝒜 (B.map w) (le_refl 2) (S.uses.withJ B.isOpen B.sub (B.eq w)) (l := S.l) S.nodup S.all))

theorem isOrn_orJ : IsOrn B.opJ B.orJ :=
  isOrn_mapOr_withJ B.isOpen B.sub (le_refl 2) S.uses S.nodup S.all isOpen_ball (convex_ball 0 B.r) ⟨0, mem_ball_self B.pos⟩ (fun w hw => (B.fam w hw).1) B.eq B.shifted B.cpt

theorem continuous_opJ : Continuous B.opJ := Shifted.continuous_op (κ := S.T.i.X.twistJ) B.shifted (fun w => isMatched_mapBundle S.𝒜 (B.map w)) isOpen_ball fun w hw => (B.fam w hw).1

end JBall

/-- Orientations of the operators `L_t` along the segment, continuous in `t`, which correspond to the orientations of the floors for all choices at the points of the segment. -/
def SegOr (z₀ z₁ : (KSrc S.T.i.X S.𝒜 S.h) 0) (hm : ∀ t, S.pt (S.seg z₀ z₁ t) ∈ S.T.i.X.O) (L : ℝ → FredholmOp ((KSrc S.T.i.X S.𝒜 S.h) 0) S.Frm₀) : Prop :=
  ∃ θ : ∀ t, Or (L t), IsOrn L θ ∧ ∀ t (d : PtChoice (hm t) S.𝒜 𝔉 S.d.ray S.l) (Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm) (Γ : S.Frm₀ ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0), IsGoodPt d Λ Γ →
    ∀ hn : Orientation.Near Λ Γ (L t) d.op, Orientation.glue hn (θ t) = d.or S.nodup S.all

/-- The comparison at a point of the segment, for the family of the ball. -/
theorem exists_glue_ball (B : S.JBall) {ν : S.ConOr} {p : (KSrc S.T.i.X S.𝒜 S.h) 0} {r' : ℝ} (hz : S.IsNearPt B.r r' p) (hfl : S.IsFloorPt ν p) {R N : S.Sec₀ ≃L[ℝ] S.Sec₀} {R' M : S.Frm₀ ≃L[ℝ] S.Frm₀} {De : S.T.i.X.Srf.S → E2 →L[ℝ] E2} (hf : S.IsFactors p (uAt hz.mem) R N R' M De)
    {L : FredholmOp ((KSrc S.T.i.X S.𝒜 S.h) 0) S.Frm₀} (d : PtChoice hz.mem S.𝒜 𝔉 S.d.ray S.l) {Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm} {Γ : S.Frm₀ ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0} (hg : IsGoodPt d Λ Γ) (hn : Orientation.Near Λ Γ L d.op) :
    ∃ h₁ : Orientation.Near ((tailE _ _ R).trans ((tailE _ _ N).trans S.domE)) ((tailE PUnit.{1} PUnit.{1} R').trans (tailE PUnit.{1} PUnit.{1} M)) (Orientation.prodOp (Orientation.zK _) (Orientation.prodOp (Orientation.zK _) (B.opJ ⟨S.wAtP p, hz.w⟩))) (Orientation.prodOp (Orientation.zK _) (Orientation.prodOp (Orientation.zK _) L)),
      ∀ θ : Or L, sumRay ν (sumRay (oneFloorOr S.T.i.X.B.top) θ) = Orientation.glue h₁ (sumRay (vcx (varAt S.T.i.X.center_mem).rot_rot) (sumRay (vcx (constRot_sq S.𝒪.hasOrbitEnds S.D₀)) (B.orJ ⟨S.wAtP p, hz.w⟩))) → Orientation.glue hn θ = d.or S.nodup S.all := by
  have h := exists_glue_seg hz hfl B.isOpen B.sub (B.eq ⟨S.wAtP p, hz.w⟩) (B.shifted ⟨S.wAtP p, hz.w⟩) (B.cpt ⟨S.wAtP p, hz.w⟩) hf d hg hn
  have h₁ := h.choose
  exact ⟨h₁.congr (fun _ => rfl) fun _ => rfl, fun θ hθ => h.choose_spec θ (hθ.trans (Orientation.glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _))⟩

/-- **The orientations along a segment**, from the factors. -/
theorem segOr_of_factors (B : S.JBall) {ν : S.ConOr} {r' : ℝ} {z₀ z₁ : (KSrc S.T.i.X S.𝒜 S.h) 0} (hz : ∀ t, S.IsNearPt B.r r' (S.seg z₀ z₁ t)) (hfl : ∀ t, S.IsFloorPt ν (S.seg z₀ z₁ t)) {L : ℝ → FredholmOp ((KSrc S.T.i.X S.𝒜 S.h) 0) S.Frm₀} (hL : Continuous L)
    (hd : ∀ t, ∃ (d : PtChoice (hz t).mem S.𝒜 𝔉 S.d.ray S.l) (Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm) (Γ : S.Frm₀ ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0), IsGoodPt d Λ Γ ∧ Orientation.Near Λ Γ (L t) d.op)
    {R N : ℝ → S.Sec₀ ≃L[ℝ] S.Sec₀} {R' M : ℝ → S.Frm₀ ≃L[ℝ] S.Frm₀} {De : ℝ → S.T.i.X.Srf.S → E2 →L[ℝ] E2} (hf : ∀ t, S.IsFactors (S.seg z₀ z₁ t) (uAt (hz t).mem) (R t) (N t) (R' t) (M t) (De t))
    (h1 : (∀ ζ, Continuous fun t => R t ζ) ∧ (∀ t₀, ∃ C, ∀ᶠ t in 𝓝 t₀, ‖(R t : S.Sec₀ →L[ℝ] S.Sec₀)‖ ≤ C) ∧ (∀ ζ, Continuous fun t => (R t).symm ζ) ∧ ∀ t₀, ∃ C, ∀ᶠ t in 𝓝 t₀, ‖((R t).symm : S.Sec₀ →L[ℝ] S.Sec₀)‖ ≤ C)
    (h2 : (∀ ζ, Continuous fun t => R' t ζ) ∧ (∀ t₀, ∃ C, ∀ᶠ t in 𝓝 t₀, ‖(R' t : S.Frm₀ →L[ℝ] S.Frm₀)‖ ≤ C) ∧ (∀ ζ, Continuous fun t => (R' t).symm ζ) ∧ ∀ t₀, ∃ C, ∀ᶠ t in 𝓝 t₀, ‖((R' t).symm : S.Frm₀ →L[ℝ] S.Frm₀)‖ ≤ C)
    (hN : Continuous fun t => (N t : S.Sec₀ →L[ℝ] S.Sec₀)) (hM : Continuous fun t => (M t : S.Frm₀ →L[ℝ] S.Frm₀))
    (hP : Continuous fun t => (R' t : S.Frm₀ →L[ℝ] S.Frm₀) ∘L (B.opJ ⟨S.wAtP (S.seg z₀ z₁ t), (hz t).w⟩).1 ∘L ((R t).symm : S.Sec₀ →L[ℝ] S.Sec₀)) : SegOr z₀ z₁ (fun t => (hz t).mem) L := by
  have hw : Continuous fun t => (⟨S.wAtP (S.seg z₀ z₁ t), (hz t).w⟩ : B.Bl) := (continuous_wAtP_seg z₀ z₁).subtype_mk _
  have hg := fun t => exists_glue_ball B (hz t) (hfl t) (hf t) (hd t).choose (hd t).choose_spec.choose_spec.choose_spec.1 (hd t).choose_spec.choose_spec.choose_spec.2
  have hG := IsOrn.glue_tail S.domE (vcx (varAt S.T.i.X.center_mem).rot_rot) (vcx (constRot_sq S.𝒪.hasOrbitEnds S.D₀)) (B.continuous_opJ.comp hw) hL h1.1 h1.2.1 h1.2.2.2 h2.1 h2.2.1 h2.2.2.2 hN hM hP
    (fun t => ContinuousLinearMap.ext fun ζ => congrArg (fun z => R' t ((B.opJ ⟨S.wAtP (S.seg z₀ z₁ t), (hz t).w⟩).1 z)) ((R t).symm_apply_apply ζ)) (fun t => (hg t).choose) (B.isOrn_orJ.comp hw)
  have hT := exists_isOrn_tail hL ν (oneFloorOr S.T.i.X.B.top) hG
  exact ⟨hT.choose, hT.choose_spec.1, fun t d Λ Γ hg' hn => (exists_glue_ball B (hz t) (hfl t) (hf t) d hg' hn).choose_spec _ (hT.choose_spec.2 t)⟩

variable (S) in
/-- **The orientations along a segment.** For the points near the centre the orientations of the linearizations `L_t` which correspond to the orientations of the floors are continuous along every segment. -/
theorem exists_isOrn_seg (B : S.JBall) : ∃ r' > 0, ∀ {ν : S.ConOr} {z₀ z₁ : (KSrc S.T.i.X S.𝒜 S.h) 0}, z₀ ∈ (KSrc S.T.i.X S.𝒜 S.h).smooth → z₁ ∈ (KSrc S.T.i.X S.𝒜 S.h).smooth → ∀ hz : ∀ t, S.IsNearPt B.r r' (S.seg z₀ z₁ t), (∀ t, S.IsFloorPt ν (S.seg z₀ z₁ t)) →
    ∀ {L : ℝ → FredholmOp ((KSrc S.T.i.X S.𝒜 S.h) 0) S.Frm₀}, Continuous L →
    (∀ t, ∃ (d : PtChoice (hz t).mem S.𝒜 𝔉 S.d.ray S.l) (Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm) (Γ : S.Frm₀ ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0), IsGoodPt d Λ Γ ∧ Orientation.Near Λ Γ (L t) d.op) →
    SegOr z₀ z₁ (fun t => (hz t).mem) L := by
  have h := S.exists_factors_seg
  refine ⟨h.choose, h.choose_spec.1, fun {ν z₀ z₁} h₀ h₁ hz hfl {L} hL hd => ?_⟩
  have k := h.choose_spec.2 B.fam h₀ h₁ hz (T := fun t => (B.opJ ⟨S.wAtP (S.seg z₀ z₁ t), (hz t).w⟩).1) fun t v y hy w => Shifted.ev_op (B.shifted ⟨S.wAtP (S.seg z₀ z₁ t), (hz t).w⟩) v hy w
  have k' := k.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact segOr_of_factors B hz hfl hL hd k'.1 k'.2.1 k'.2.2.1 k'.2.2.2.1 k'.2.2.2.2.1 k'.2.2.2.2.2

end CentreSetup

end SFT
