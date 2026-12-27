import SFT.Orientation.NeckGluedApply
import SFT.Orientation.NeckBuildingFamily
import SFT.Orientation.PointSections
import SFT.Orientation.ValueTransport
import SFT.Orientation.CentreForms
import SFT.Orientation.FillTgt
import SFT.Orientation.GluedLine
import SFT.Building.FilledCoreAverage

/-!
# Forms and points off the necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1, 11.2 and §18.3–18.4; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4.

Near a building the necks are long. This file treats the finitely many forms and points which lie away from the necks.

* `gam_offNecks`, `eventually_gam`: a form which vanishes near the punctures of the pairs satisfies the matching conditions at the points of the chart whose necks are long.
* `wC_cen`, `value_B`, `eventually_value_B`: off the necks the map at `P(r, a, v₀)` has the component `u` in `Q`, and there the change of the fibres is the identity.
* `snd_offNecks`, `ev_glueF`, `ev_neck_zero`: such a form has no part in the necks under the gluing map of the forms; the glued form is the form itself off the necks and zero in them.
* `eventually_form`: the forms of the chart and the glued forms agree off the necks.
* `exists_condCoeff`: the conditions at finitely many points are limits of the conditions read through the derivative of the coordinates by sections.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (glLength glTwist IsCutoff)
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT.Orientation

open EndSystem EndBundle BuildingDisks NodedSurface ChartData SFT.Filler SecCoord Building SFT.Glue

/-! ## 1. The matching conditions -/

/-- **Two functions which vanish for `s > r` satisfy the matching conditions of a long neck.** -/
theorem hatEq_of_zero {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} {r : ℝ} (ha : 2 * r + 8 ≤ glLength a) {ξ ζ : ℝ × ℝ → G} (h1 : ∀ p : ℝ × ℝ, r < p.1 → ξ p = 0) (h2 : ∀ p : ℝ × ℝ, r < p.1 → ζ p = 0) : HatEq β a ξ ζ := by
  have b0 : ∀ s, 1 ≤ s → β s = 0 := fun s hs => by
    have := hβ.symm s; rw [hβ.one_of_le (-s) (by linarith)] at this; linarith
  refine ⟨fun s t hs => ⟨h1 _ (by change r < s; linarith), h2 _ (by change r < s; linarith)⟩, fun s t h0 hs => ⟨?_, ?_⟩⟩
  · rcases le_or_gt s r with h | h
    · rw [hβ.one_of_le (s - glLength a / 2 - 2) (by linarith), hβ.one_of_le (s - glLength a / 2) (by linarith)]; simp
    · rw [h1 (s, t) h, smul_zero, zero_add]
      rcases le_or_gt (glLength a - s) r with h' | h'
      · rw [b0 _ (by linarith), zero_smul]
      · rw [h2 _ h', smul_zero, smul_zero]
  · rcases le_or_gt s r with h | h
    · have e : β (glLength a / 2 - s) = 0 := b0 _ (by linarith)
      rw [hβ.one_of_le (s - glLength a / 2 - 2) (by linarith), e]; simp
    · rw [h2 (s, t) h, smul_zero, add_zero]
      rcases le_or_gt (glLength a - s) r with h' | h'
      · rw [b0 _ (by linarith), zero_smul]
      · rw [h1 _ h', smul_zero, smul_zero]

/-! ## 2. The glued maps off the necks -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

section Off

attribute [-instance] fintypePr

variable {X : ChartData δ}

variable (X) in
/-- **The points with `s ≤ r`** on the discs of all pairs, and all points off these discs. -/
def OffNecks (r : ℝ) (y : X.Srf.S) : Prop := ∀ j b, ∀ z : ℝ × ℝ, y = pairPol X j b z → z.1 ≤ r

theorem OffNecks.isLow {r : ℝ} {p : X.Sp 0} (hp : ∀ i, hatPar p.1 i ≠ 0 → 2 * r + 4 ≤ glLength (hatPar p.1 i)) {y : X.Srf.S} (hy : OffNecks X r y) : IsLow X p y := fun i b z e h0 => by
  obtain ⟨b', hb⟩ := pairOf_spec X i b
  have h1 := hy (pairOf X i) b' z (by rw [e]; change _ = (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (pairOf X i, b'))) z; rw [hb]; rfl)
  linarith [hp i h0]

/-- **At the points with `s < R/2 - 1` the glued map of the centre has the component `u` in `Q`.** -/
theorem wC_cen {w : GlPar X} (hw : cenP X w ∈ X.retr.U) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (hl : IsLow X (X.retr.toFun (cenP X w)) y) :
    wC X (X.retr.toFun (cenP X w)) y = emC X.L (X.B.u y) := by
  obtain ⟨hp, hx⟩ := cen_mem X hw
  have hyp : y ∉ X.B.punct := fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  have hpx : (X.retr.toFun (cenP X w)).1 = tgt X.hβ X.𝓕.𝔅 X.R X.hB (cenX X w) := congrArg Prod.fst (retr_cen X w)
  have hxd : cenX X w ∈ glueDom X.hB := mem_glueDom_of_tauDom hx.1
  have eh : ∀ i, hatPar (X.retr.toFun (cenP X w)).1 i = hatPar (cenX X w) i := fun i => by rw [hpx]; exact glPar_tgt _ _
  have hd : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (cenX X w)) := by
    have h1 := below_eq_dom X.𝓕.𝔅 X.hB (mem_hatDom hp) ▸ Necks.NeckGluing.mid_subset (hatPar_mem (mem_hatDom hp)) (hl.mid hy)
    rwa [hpx, gluePar_tgt] at h1
  have h1 : glueAt X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO (X.retr.toFun (cenP X w))) (X.retr.toFun (cenP X w)).1 y = ((glueAt X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO (X.retr.toFun (cenP X w))) (cenX X w) y).1, X.R.toFun (glueAt X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO (X.retr.toFun (cenP X w))) (cenX X w) y).2) :=
    (congrArg (fun z => glueAt X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO (X.retr.toFun (cenP X w))) z y) hpx).trans (glueAt_tgt _ hx hd hyp)
  have h2 := glueMap_low (X.𝓕.agrees_parO (X.retr.toFun (cenP X w))) hxd hy fun i b z e h0 => by
    have := hl i b z e (by rw [eh]; exact h0)
    rw [eh] at this; exact this.le
  rw [h2, shiftedMap_apply X.𝓕.𝔅 X.L _ hyp] at h1
  have h3 : mapOf δ X.𝓕.𝔅 X.L X.hB (cenX X w).2.2 y = (X.B.a y, X.L.emb (X.B.u y)) := X.h₀.1 y hyp
  rw [h3] at h1
  refine congrArg (crdN X.N) ((congrArg Prod.snd h1).trans ?_)
  exact X.R.apply_emb _

variable {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

/-- **Where the map of `p` has the component `u` in `Q`, the map `B(p)` of the fibres is the identity**: `(B(p) η)(y) v` is the vector `η(y) v`, as an element of the fibre in `(ℝ × ℝᴺ) ⊗ ℂ`. -/
theorem value_B (Fc : FibreChange C) {p : X.Sp 0} (hp : p ∈ X.O ∩ Fc.𝒱) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (hk : y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1)) (hw : wC X p y = emC X.L (X.B.u y)) (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (v : E2) :
    crdL X.N (evF 0 y (Fc.B p η) v) = upC 𝒜.aP 𝒜.aK (emC X.L (X.B.u y)) (evM 𝒜 h y η v) := by
  have hd : ∀ x ∈ (endSystem δ X.hB).pts, (endSystem δ X.hB).IsDisk (X.𝓕.𝔅.chart x) x := fun x hx => X.𝓕.𝔅.isDisk X.hB hx
  have h2 : fibG C (emC X.L (X.B.u y)) (emC X.L (X.B.u y)) (Fc.χ y) = 1 := fibM_diag (fibLaw_ambient 𝒜 _) fun j hj => chM_diag C (Fc.mem_K y hy j hj)
  have hK : ∀ v, evM 𝒜 h y η (X.Srf.j.J y v) = -𝒜.aK (emC X.L (X.B.u y)) (evM 𝒜 h y η v) := fun v => ((mapBundle 𝒜 h).ev_mem_forms η).1.anti _ hy v
  rcases polar_or hd hy with h1 | ⟨x, hx, z, hz, rfl⟩
  · have h0 : Fc.χ y = 0 := Fc.cut.core y hy h1
    rw [h0] at h2
    have := Fc.B_core p hp η y hy hk h0 v
    rw [hw, h2] at this; exact this
  · let g : E2 →L[ℝ] Cx (RN X.N) := ((crdL X.N).symm : Cx (Fin X.N → ℝ) →L[ℝ] Cx (RN X.N)) ∘L upC 𝒜.aP 𝒜.aK (emC X.L (X.B.u (X.Srf.polar (X.𝓕.𝔅.chart x) z))) ∘L evM 𝒜 h (X.Srf.polar (X.𝓕.𝔅.chart x) z) η
    have key : evF 0 (X.Srf.polar (X.𝓕.𝔅.chart x) z) (Fc.B p η) = g := by
      refine ext_of_anti ((endSystem δ X.hB).cxBundle (RN X.N)) (hd x hx) (by linarith) ((((endSystem δ X.hB).cxBundle (RN X.N)).ev_mem_forms (Fc.B p η)).1.anti _ hy) (fun v => ?_) ?_
      · change (crdL X.N).symm (upC 𝒜.aP 𝒜.aK _ (evM 𝒜 h _ η _)) = -mulI _ ((crdL X.N).symm _)
        rw [hK, map_neg, map_neg, ← (fibLaw_ambient 𝒜 _).mulI_upC, crdL_symm_mulI]; rfl
      · have := Fc.B_disc p hp η x hx z hz _ rfl hk
        rw [hw, h2] at this
        exact ((crdL X.N).eq_symm_apply.2 this)
    rw [key]; exact (crdL X.N).apply_symm_apply _

/-! ## 3. The caps -/

variable {T : ∀ j, PairFrameAt 𝒜 h j} {M : ℕ} {e : Fin M ≃ Pr X.B}

/-- The sets `s > r` of a frame at a pair are those of the disc of the chart. -/
theorem pairPol_mem_cap {r : ℝ} (b : Bool) (i : Fin M) {z : ℝ × ℝ} (hz : 0 ≤ z.1) (hr : r < z.1) : pairPol X (e i) (!b) z ∈ cap (nbF e T b i) r := by
  have hd := X.𝓕.𝔅.isDisk X.hB (pairPt_mem_pts X (e i, !b))
  have e1 : ∃ ϑ, (nbF e T b i).φ = rotChart ϑ (X.𝓕.𝔅.chart (pairPt (e i, !b))) := by
    cases b
    exacts [⟨_, (T (e i)).chart₂⟩, ⟨_, (T (e i)).chart₁⟩]
  obtain ⟨ϑ, e1⟩ := e1
  have e2 : pairPol X (e i) (!b) z = X.Srf.polar (rotChart ϑ (X.𝓕.𝔅.chart (pairPt (e i, !b)))) (z.1, z.2 - ϑ) := by
    rw [polar_rotChart]; exact congrArg _ (Prod.ext rfl (sub_add_cancel _ _).symm)
  have h1 : pairPol X (e i) (!b) z ∈ (X.𝓕.𝔅.chart (pairPt (e i, !b))).source := hd.polar_mem hz
  refine ⟨by rw [e1]; exact h1, ?_⟩
  have h2 : ‖(nbF e T b i).φ (pairPol X (e i) (!b) z)‖ = ‖X.𝓕.𝔅.chart (pairPt (e i, !b)) (pairPol X (e i) (!b) z)‖ := by
    rw [e1]
    change ‖(Complex.exp (2 * Real.pi * (ϑ * Complex.I))) * X.𝓕.𝔅.chart (pairPt (e i, !b)) _‖ = _
    rw [norm_mul, show (2 * Real.pi * (ϑ * Complex.I) : ℂ) = ((2 * Real.pi * ϑ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [h2, hd.apply_polar hz, GWMemoir.norm_expPolar, Real.exp_lt_exp]
  nlinarith [Real.pi_pos]

/-- **The points off the caps** `s > r`. -/
theorem offNecks_of_cap {r : ℝ} {y : X.Srf.S} (hy : ∀ b i, y ∉ cap (nbF e T b i) r) : OffNecks X (max r 0) y := fun j b z hz => by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hc
  have := pairPol_mem_cap (T := T) (e := e) (!b) (e.symm j) h2.le h1
  rw [e.apply_symm_apply, Bool.not_not, ← hz] at this
  exact hy _ _ this

/-- A form which vanishes on the caps vanishes at the points `s > r` of the discs. -/
theorem zero_of_cap {r : ℝ} {η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (hη : ∀ b i, ∀ y ∈ cap (nbF e T b i) r, evM 𝒜 h y η = 0) (j : Pr X.B) (b : Bool) (z : ℝ × ℝ) (hz : max r 0 < z.1) : evM 𝒜 h (pairPol X j b z) η = 0 := by
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hz
  have := pairPol_mem_cap (T := T) (e := e) (!b) (e.symm j) h2.le h1
  rw [e.apply_symm_apply, Bool.not_not] at this
  exact hη _ _ _ this

/-! ## 4. The matching conditions for forms off the necks -/

/-- **A form which vanishes for `s > r` on the discs of the pairs satisfies the matching conditions** at the points whose glued necks have length `≥ 2 r + 8`. -/
theorem gam_offNecks {Fc : FibreChange C} {D : X.CRData} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰) {r : ℝ} {u : (KSrc X 𝒜 h) 0} (hu : u ∈ Fch.O)
    (hl : ∀ i, hatPar (C.fwd (inclK u)).1 i ≠ 0 → 2 * r + 8 ≤ glLength (hatPar (C.fwd (inclK u)).1 i)) {η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (hη : ∀ j b, ∀ z : ℝ × ℝ, r < z.1 → evM 𝒜 h (pairPol X j b z) η = 0) :
    Fch.𝓜.gam u η = η := by
  refine Fch.𝓜.gam_fib (u := ⟨u, hu⟩) ((Fch.fib ⟨u, hu⟩ η).2 fun i h0 => ?_)
  have key : ∀ b, ∀ z : ℝ × ℝ, r < z.1 → Filler.side C i b η z = 0 := fun b z hz => by
    obtain ⟨b', hb⟩ := pairOf_spec X i b
    have h1 := hη (pairOf X i) b' z hz
    have e1 : pairPol X (pairOf X i) b' z = Filler.neckPt X i b z := by
      change (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (pairOf X i, b'))) z = _
      rw [hb]; rfl
    rw [e1] at h1
    rw [Filler.side, h1, _root_.zero_apply, map_zero, smul_zero]
  exact hatEq_of_zero X.hβ (hl i h0) (key true) (key false)

/-- **The points of a chart which tend to the centre**: finally the form satisfies the matching conditions. -/
theorem eventually_gam {Fc : FibreChange C} {D : X.CRData} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰) {κ : Type*} {l : Filter κ} {q : κ → (KSrc X 𝒜 h) 0} (hq : ∀ᶠ t in l, q t ∈ trU Fch.r) (hp : Tendsto (fun t => Fch.par (q t)) l (𝓝 X.center))
    {r : ℝ} {ι : Type*} {c : ι → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (hc : ∀ x b i, ∀ y ∈ cap (nbF e T b i) r, evM 𝒜 h y (c x) = 0) :
    ∀ᶠ t in l, ∀ x, Fch.𝓜.gam (Fch.r (kcen X 𝒜 h + q t)) (c x) = c x := by
  filter_upwards [hq, hp.eventually (eventually_neckLength X (2 * max r 0 + 8))] with t h1 h2 x
  exact gam_offNecks Fch (Fch.hrO (Fch.r.apply_mem_retract h1)) h2 (zero_of_cap (hc x))

/-! ## 5. The conditions at the points -/

/-- **The coefficients of the conditions.** Let `M t` tend to a map which is the identity on the image of `P`. Then the maps `f` are limits of maps `g t` with `g t (M t z) = f z` for `P z = z`. -/
theorem exists_coeff {F B₀ : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] {κ : Type*} {l : Filter κ} {P : F →L[ℝ] F} {M : κ → F →L[ℝ] F} {M₀ : F →L[ℝ] F} (hM : Tendsto M l (𝓝 M₀)) (h0 : M₀ ∘L P = P) (f : F →L[ℝ] B₀) :
    ∃ g : κ → F →L[ℝ] B₀, Tendsto g l (𝓝 f) ∧ ∀ᶠ t in l, ∀ z, P z = z → g t (M t z) = f z := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  let A : κ → F →L[ℝ] F := fun t => M t ∘L P + (1 - P)
  have hA : Tendsto A l (𝓝 1) := by
    have h1 : Tendsto A l (𝓝 (M₀ ∘L P + (1 - P))) := ((((ContinuousLinearMap.compL ℝ F F F).flip P).continuous.tendsto _).comp hM).add_const _
    rwa [h0, add_sub_cancel] at h1
  have h2 : Tendsto (fun t => Ring.inverse (A t)) l (𝓝 1) := by
    have := (NormedRing.inverse_continuousAt (1 : (F →L[ℝ] F)ˣ)).tendsto.comp hA
    rw [Units.val_one, Ring.inverse_one] at this; exact this
  refine ⟨fun t => f ∘L Ring.inverse (A t), ?_, ?_⟩
  · have := ((ContinuousLinearMap.compL ℝ F F B₀ f).continuous.tendsto _).comp h2
    exact this
  · have hu : ∀ᶠ t in l, IsUnit (A t) := hA.eventually ((Units.isOpen (R := F →L[ℝ] F)).mem_nhds isUnit_one)
    filter_upwards [hu] with t ht z hz
    have h3 : A t z = M t z := by change M t (P z) + (z - P z) = _; rw [hz, sub_self, add_zero]
    have h4 : Ring.inverse (A t) (A t z) = z := congrArg (fun L : F →L[ℝ] F => L z) (Ring.inverse_mul_cancel _ ht)
    rw [← h3]
    exact congrArg f h4

variable (C) in
/-- The argument of the map `F` at the point `y`, for the field and the section of `p`. -/
def argK (p : (KSrc X 𝒜 h) 0) (y : X.Srf.S) : (C.P → ℝ) × (Fin X.N → ℝ) × (Fin X.N → ℝ) := (C.S.χ y, emC X.L (X.B.u y), (SecSp.tot C.D (kerIncl X 𝒜 h 0 p.1.2.2) y).2)

theorem argK_kcen {y : X.Srf.S} (hy : y ∉ X.B.punct) : argK C (kcen X 𝒜 h) y = (C.S.χ y, emC X.L (X.B.u y), 0) := by
  have h1 : kerIncl X 𝒜 h 0 (kcen X 𝒜 h).1.2.2 = SecSp.cen 𝒜 h X.v₀ := congrArg (fun q : (PSrc X 𝒜 h) 0 => q.1.2.2) (inclK_kcen C)
  rw [argK, h1, SecSp.tot, SecSp.par_cen, SecSp.val_cen, C.D.fld_zero 𝒜 hy, add_zero]; rfl

theorem continuous_argK {y : X.Srf.S} (hy : y ∉ X.B.punct) : Continuous fun p => argK C p y := by
  have h0 : Continuous fun p : (KSrc X 𝒜 h) 0 => kerIncl X 𝒜 h 0 p.1.2.2 := (kerIncl X 𝒜 h 0).continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
  have h1 : Continuous fun p : (KSrc X 𝒜 h) 0 => SecSp.tot C.D (kerIncl X 𝒜 h 0 p.1.2.2) y :=
    ((C.D.contDiff_fld 𝒜 hy).continuous.comp (SecSp.continuous_par.comp h0)).add ((SecSp.valL 𝒜 h y).continuous.comp h0)
  exact continuous_const.prodMk (continuous_const.prodMk (continuous_snd.comp h1))

/-- The derivative of the map `e_y` of the coordinates by sections. -/
theorem fderiv_map_eq (p : (KSrc X 𝒜 h) 0) (y : X.Srf.S) : fderiv ℝ (C.S.map X.B.a y) (SecSp.tot C.D (secO p) y) = addD C.S.F (argK C p y) :=
  (hasFDerivAt_addD C.S.F (X.B.a y) (C.S.χ y) (emC X.L (X.B.u y)) (SecSp.tot C.D (secO p) y)).fderiv

/-- **The conditions at finitely many points off the punctures.** The derivative of the map `e_y` at the field and the section of `p` tends to the identity on the tangent vectors for `p` near the centre; so there are `g_t → f` with `g_{t,j} (D e_{y_j} z) = f_j z` for all `z` tangent at `u(y_j)`. -/
theorem exists_condCoeff {κ : Type*} {l : Filter κ} {p : κ → (KSrc X 𝒜 h) 0} (hp : Tendsto p l (𝓝 (kcen X 𝒜 h))) {B₀ : Type} [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] {P : Type} [Finite P] {y : P → X.Srf.S} (hy : ∀ j, y j ∉ X.B.punct) (f : P → ℝ × (Fin X.N → ℝ) →L[ℝ] B₀) :
    ∃ g : κ → P → ℝ × (Fin X.N → ℝ) →L[ℝ] B₀, (∀ j, Tendsto (fun t => g t j) l (𝓝 (f j))) ∧
      ∀ᶠ t in l, ∀ j z, 𝒜.aP (emC X.L (X.B.u (y j))) z = z → g t j (fderiv ℝ (C.S.map X.B.a (y j)) (SecSp.tot C.D (secO (p t)) (y j)) z) = f j z := by
  have key : ∀ j, Tendsto (fun t => fderiv ℝ (C.S.map X.B.a (y j)) (SecSp.tot C.D (secO (p t)) (y j))) l (𝓝 (addD C.S.F (C.S.χ (y j), emC X.L (X.B.u (y j)), 0))) := fun j => by
    have h1 := ((contDiff_addD C.S.F).continuous.comp (continuous_argK (C := C) (hy j))).tendsto (kcen X 𝒜 h)
    rw [comp_apply, argK_kcen (hy j)] at h1
    exact (h1.comp hp).congr fun t => (fderiv_map_eq (p t) (y j)).symm
  choose g g1 g2 using fun j => exists_coeff (key j) (ContinuousLinearMap.ext fun v => addD_zero 𝒜 C.S.F (C.S.χ (y j)) (X.B.u (y j)) v) (f j)
  exact ⟨fun t j => g j t, g1, eventually_all.2 g2⟩

/-! ## 6. The family of the glued maps of the centre -/

/-- **The fibres off the necks, for small positive gluing parameters**: at all points off the discs `s > r` the map of `P(r, a, v₀)` has the component `u` in `Q`, and `B` is the identity of the fibres. -/
theorem eventually_value_B (Fc : FibreChange C) {κ : Type*} {l : Filter κ} {w : κ → GlPar X} (hw : Tendsto w l (𝓝 0)) (h0 : ∀ t m, 0 ≤ (w t).1 m) (r : ℝ) :
    ∀ᶠ t in l, ∀ y ∉ (endSystem δ X.hB).pts, OffNecks X r y → IsLow X (X.retr.toFun (cenP X (w t))) y ∧ wC X (X.retr.toFun (cenP X (w t))) y = emC X.L (X.B.u y) ∧
      ∀ (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) v, crdL X.N (evF 0 y (Fc.B (X.retr.toFun (cenP X (w t))) η) v) = upC 𝒜.aP 𝒜.aK (emC X.L (X.B.u y)) (evM 𝒜 h y η v) := by
  have h1 : ∀ᶠ t in l, cenP X (w t) ∈ X.retr.U := (hw.eventually (eventually_cenP X)).mono fun t ht => ht (h0 t)
  have h2 : cenP X 0 = X.center := rfl
  have h3 : Tendsto (fun t => X.retr.toFun (cenP X (w t))) l (𝓝 X.center) := by
    have c1 : ContinuousWithinAt X.retr.toFun X.retr.U (cenP X 0) := (X.retr.isScSmooth.isSc1.isSc0.continuousOn_base) _ (X.retr.retract_subset X.center_mem)
    have c2 : X.retr.toFun (cenP X 0) = X.center := X.retr.apply_eq_self_of_mem_retract X.center_mem
    rw [← c2]
    exact c1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨((continuous_cenP X).tendsto 0).comp hw, h1⟩)
  filter_upwards [h1, h3.eventually (eventually_neckLength X (2 * r + 4)), h3.eventually Fc.nhds] with t a1 a2 a3 y hy hr
  have hl := hr.isLow a2
  have ho := (cen_mem X a1).1
  have e := wC_cen a1 hy hl
  exact ⟨hl, e, fun η v => value_B Fc ⟨ho, a3⟩ hy (mid_subset_kept X.𝓕.𝔅 X.hB (mem_hatDom ho) (hl.mid hy)) e η v⟩

end Off

/-! ## 7. The forms on the glued surfaces -/

section Forms

open NeckSurf SFT.Fredholm

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {n : ℕ} {V : Fin n → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)] {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {ℓ m : ℕ} {δ : Fin n → ℝ}
  {hB : B.IsMatched} {hℓ : 2 ≤ ℓ} {S : ∀ i, SmLoop (V i)} [∀ i, FiniteDimensional ℝ (kerLoops (J i) (S i).1)]
  {h : FramePairs (Φ true) (Φ false) m J (fun i => (S i).1) δ} {hA : B.IsZeroOrder A} {hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U} {eδ : ∀ b i, W.w m (Φ b i).x = δ i} {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ}
  {lam : ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (h.pos i).le →L[ℝ] kerLoops (J i) (S i).1} {c₀ : Csts J S →L[ℝ] (B.sp ℓ hℓ) m} {K : Type} (𝒢 : Glued h hA hE hB hℓ eδ hM lam c₀ K)

/-- **A form which vanishes near the punctures of the pairs has no part in the necks** under the gluing map of the forms. -/
theorem snd_offNecks {t : K} {r₀ : ℝ} (hr : ∀ i, |r₀| + 8 ≤ 𝒢.R t i) {ζ : (B.sp ℓ hℓ) m} (hζ : ∀ b i, ∀ y ∈ cap (Φ b i) r₀, B.ev hℓ m y ζ = 0) : (𝒢.T' t ζ).2 = 0 := by
  have h1 := Glued.symm_offNecks h hA hE eδ hM 𝒢 hr hζ
  rw [ContinuousLinearEquiv.symm_apply_eq] at h1
  exact (congrArg Prod.snd h1).symm

/-- **The glued form off the necks**, pulled back to the surface before gluing, is the form itself. -/
theorem ev_glueF {t : K} (ζ : (B.sp ℓ hℓ) m) {y : X.S} (hy : y ∈ (𝒢.a t).τ.target) (v : E2) :
    (𝒢.B' t).ev hℓ m ((𝒢.a t).τ.symm y) (𝒢.T' t ζ).1 (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒢.a t).τ.symm y v) = B.ev hℓ m y ζ v := by
  have hs := (𝒢.a t).τ.map_target hy
  have hr := (𝒢.a t).τ.right_inv hy
  have h1 : ∀ w, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒢.a t).τ.symm y ((𝒢.a t).D ((𝒢.a t).τ.symm y) w) : E2) = w := fun w => by
    have := (𝒢.a t).symm_D hs w
    rwa [hr] at this
  have h2 : Function.Injective ((𝒢.a t).D ((𝒢.a t).τ.symm y) : E2 →ₗ[ℝ] E2) := fun w w' hw => by rw [← h1 w, ← h1 w']; exact congrArg _ hw
  obtain ⟨w, rfl⟩ := LinearMap.injective_iff_surjective.1 h2 v
  have h3 := (𝒢.glueF t).core ζ _ hs
  rw [hr] at h3
  exact (congrArg _ (h1 w)).trans (congrArg (fun L : E2 →L[ℝ] F => L w) h3)

/-- **In the necks the glued form is zero.** -/
theorem ev_neck_zero {t : K} {r₀ : ℝ} (hr : ∀ i, |r₀| + 8 ≤ 𝒢.R t i) {ζ : (B.sp ℓ hℓ) m} (hζ : ∀ b i, ∀ y ∈ cap (Φ b i) r₀, B.ev hℓ m y ζ = 0) {i : Fin n} {y' : (𝒢.X' t).S} (hy : y' ∈ ((𝒢.N t).θ i).τ.source) :
    (𝒢.B' t).ev hℓ m y' (𝒢.T' t ζ).1 = 0 := by
  have hk : 2 ≤ ℓ + m := by omega
  obtain ⟨q, hq, e⟩ := ((𝒢.N t).neck i _).1 (((𝒢.N t).θ i).τ.map_source hy)
  have ey : (𝒢.N t).pt i q = y' := by rw [NeckSurf.pt, e]; exact ((𝒢.N t).θ i).τ.left_inv hy
  have hq' := abs_lt.1 hq
  have hp : ∀ c, 𝒢.R t i - 6 < (pos c (𝒢.R t i) q).1 := fun c => by
    cases c
    · change _ < 𝒢.R t i - q.1; linarith
    · change _ < q.1 + 𝒢.R t i; linarith
  have h1 : ∀ c, Mdl.val hk (cmp c (SFT.Orientation.B _ _ (h.pos i).le (𝒢.R t i) ((𝒢.N t).nz (fun i => (h.pos i).le) hℓ eδ i ζ))) q = 0 := fun c => by
    have h2 : B.ev hℓ m ((𝒢.N t).ed c i q) ζ = 0 := hζ c i _ (cap_anti (by linarith [hr i, le_abs_self r₀]) ((ed_mem_cap (hp c)).2 (hp c)))
    rw [(𝒢.N t).val_nz (fun i => (h.pos i).le) hℓ eδ c i ζ (hp c), h2]
    change _ • _ • (Φ c i).Λ' _ (0 : F) = 0
    rw [map_zero, smul_zero, smul_zero]
  have h3 := (𝒢.glueF t).neck ζ i q hq
  have h4 : Mdl.val hk ((𝒢.N t).ntF (fun i => (h.pos i).le) hℓ eδ hM i ζ).1 q = 0 := by
    refine (val_mulM hk hM _ q).1.trans ?_
    have e1 : Mdl.val hk (SFT.Orientation.B _ _ (h.pos i).le (𝒢.R t i) ((𝒢.N t).nz (fun i => (h.pos i).le) hℓ eδ i ζ)).1 q = 0 := h1 true
    have e2 : Mdl.val hk (SFT.Orientation.B _ _ (h.pos i).le (𝒢.R t i) ((𝒢.N t).nz (fun i => (h.pos i).le) hℓ eδ i ζ)).2 q = 0 := h1 false
    exact (congrArg₂ (· + ·) (congrArg (mC ρ θ 1 q.1 • ·) e1) (congrArg (mS ρ θ 1 q.1 • ·) e2)).trans (by rw [smul_zero, smul_zero, add_zero])
  rw [h4, map_zero, ey, smul_eq_zero] at h3
  have hn : y' ∉ (𝒢.W' t).pts := (𝒢.N t).free i _ hy
  refine ext_vs (N := 𝒢.N t) hy (K := (𝒢.B' t).K y') (((𝒢.B' t).ev_mem_forms (𝒢.T' t ζ).1).1.anti _ hn) (fun v => ?_) (h3.resolve_left two_ne_zero)
  simp

end Forms

/-! ## 8. The forms along the maps of the chart -/

section Chart

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

/-- At the points of the chart with the structure of the centre the map `χ` of the forms is the identity. -/
theorem chP_of_zero {p : X.Sp 0} (hp : p ∈ X.O) (h0 : p.2 = 0) (y : X.Srf.S) (v : E2) : chP X p y v = v := by
  have h1 : shiftJ X.Srf.j (MultiDisks.withK (X.str p)).j y = shiftJ X.Srf.j (X.strJ 0) y := congrArg (fun k => shiftJ X.Srf.j k y) ((withK_str hp).trans (by rw [h0]))
  exact (congrArg (fun T : E2 →L[ℝ] E2 => T v) h1).trans (chV_zero y v)

variable {M : ℕ} {V : Fin M → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)] {Φ : Bool → ∀ i, (mapBundle 𝒜 h.free).Frame (V i) (mapTerm 𝒜 X.B.a X.B.u)} {J' : ∀ i, ComplexStr (V i)} {δ' : Fin M → ℝ}
  {hB : (mapBundle 𝒜 h.free).IsMatched} {S : ∀ i, SFT.Fredholm.SmLoop (V i)} [∀ i, FiniteDimensional ℝ (SFT.Fredholm.kerLoops (J' i) (S i).1)]
  {H' : FramePairs (Φ true) (Φ false) 0 J' (fun i => (S i).1) δ'} {hA : (mapBundle 𝒜 h.free).IsZeroOrder (mapTerm 𝒜 X.B.a X.B.u)} {hE : ∀ x ∈ (endSystem δ X.hB).free.pts, ∃ U, x ∈ U ∧ HasFrame (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) U}
  {eδ : ∀ b i, (endSystem δ X.hB).free.w 0 (Φ b i).x = δ' i} {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ} {lam : ∀ i, Mdl.Sp (V i) (2 + 0 + 1) (H'.pos i).le →L[ℝ] SFT.Fredholm.kerLoops (J' i) (S i).1} {c₀ : NeckSurf.Csts J' S →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0}
  {K : Type} (𝒟 : Glued H' hA hE hB le_rfl eδ hM lam c₀ K)

/-- **The forms of the chart and the glued forms agree off the necks**, for small positive gluing parameters `(r, a)`: at `p = P(r, a, v₀)` the form `B(p) ζ` along the glued map is the form which the gluing map of the forms gives. -/
theorem eventually_form (Fc : FibreChange C) {l : Filter K} {w : K → GlPar X} (hw : Tendsto w l (𝓝 0)) (h0 : ∀ t m, 0 ≤ (w t).1 m) (r : ℝ) :
    ∀ᶠ t in l, ∀ (ζ : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0), ∀ y ∉ (endSystem δ X.hB).pts, OffNecks X r y → y ∈ (𝒟.a t).τ.target → ∀ v,
      upC 𝒜.aP 𝒜.aK (glW X (X.retr.toFun (cenP X (w t))) y).2 ((𝒟.B' t).ev le_rfl 0 ((𝒟.a t).τ.symm y) (𝒟.T' t ζ).1 (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟.a t).τ.symm y v)) =
        crdL X.N (evF 0 y (Fc.B (X.retr.toFun (cenP X (w t))) (frI 𝒜 h ζ)) (chP X (X.retr.toFun (cenP X (w t))) y v)) := by
  have h1 : ∀ᶠ t in l, cenP X (w t) ∈ X.retr.U := (hw.eventually (eventually_cenP X)).mono fun t ht => ht (h0 t)
  filter_upwards [h1, eventually_value_B Fc hw h0 r] with t a1 a2 ζ y hy hr ht v
  obtain ⟨-, b1, b2⟩ := a2 y hy hr
  have e1 : (glW X (X.retr.toFun (cenP X (w t))) y).2 = emC X.L (X.B.u y) := b1
  have e2 : chP X (X.retr.toFun (cenP X (w t))) y v = v := chP_of_zero (cen_mem X a1).1 (congrArg Prod.snd (retr_cen X (w t))) y v
  have e3 := congrArg (fun T : E2 →L[ℝ] ℝ × (Fin X.N → ℝ) => T v) (evM_frI (𝒜 := 𝒜) (h := h) ζ y)
  refine (congrArg₂ (fun c z => upC 𝒜.aP 𝒜.aK c z) e1 ((ev_glueF 𝒟 ζ ht v).trans e3.symm)).trans ?_
  exact (b2 (frI 𝒜 h ζ) v).symm.trans (congrArg (fun z => crdL X.N (evF 0 y (Fc.B (X.retr.toFun (cenP X (w t))) (frI 𝒜 h ζ)) z)) e2.symm)

end Chart

end SFT.Orientation
