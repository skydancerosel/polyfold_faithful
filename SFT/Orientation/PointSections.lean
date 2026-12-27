import SFT.Orientation.PathSections
import SFT.Orientation.PointChoice
import SFT.Filler.SectionTangent
import SFT.Invariance.ConstSphereDeriv

/-!
# The variables at a point near the centre by sections along the building at the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6.

For one floor without nodes the map of a point `p` near the centre of a chart is `y ↦ (a₀(y) + w¹_p(y), F(χ(y), Φ(u₀(y)), w²_p(y)))`, where `w_p` is the sum of the field and of the section of `p`. So its derivative in the direction `q` at `p` is `D F` applied to the derivative of the field and to the section of `q`.

* `CentreSetup.vel`: the derivative of `p ↦ w_p(y)` at `p` in the direction `q`.
* **`CentreSetup.eventually_mapOf`**: near the centre the map of `p` is the map of its field and its section.
* **`CentreSetup.eventually_fullEv`**: near the centre the elements `Λ_p q` of the domain of the operator of the floor at `p` have the values `D F(arg_p(y)) (vel_p q (y))`.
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

open Fredholm EndSystem EndSystem.EndBundle SFT.Orientation SFT.Glue BuildingDisks NodedSurface ChartData Filler SecCoord Building

namespace Orientation

section Map

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {P : Type} [Fintype P] (F : FibreAdd E Φ P)

/-- `D (r, w) ↦ (a + r, F(c, u, w))` is `addD`. -/
theorem hasFDerivAt_addD (a : ℝ) (c : P → ℝ) (u : ι → ℝ) (w : ℝ × (ι → ℝ)) : HasFDerivAt (fun w : ℝ × (ι → ℝ) => (a + w.1, F.e (c, u, w.2))) (addD F (c, u, w.2)) w := by
  let L : ℝ × (ι → ℝ) →L[ℝ] (P → ℝ) × (ι → ℝ) × (ι → ℝ) := (0 : ℝ × (ι → ℝ) →L[ℝ] (P → ℝ)).prod ((0 : ℝ × (ι → ℝ) →L[ℝ] (ι → ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)))
  have h1 : HasFDerivAt (fun w : ℝ × (ι → ℝ) => (c, u, w.2)) L w := (hasFDerivAt_const c w).prodMk ((hasFDerivAt_const u w).prodMk hasFDerivAt_snd)
  have h2 : HasFDerivAt F.e (fderiv ℝ F.e (c, u, w.2)) (c, u, w.2) := (F.smooth.differentiable (by simp) _).hasFDerivAt
  have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (p := w)).const_add a |>.prodMk (h2.comp w h1)
  exact h3.congr_fderiv (ContinuousLinearMap.ext fun v => (addD_apply F _ v).symm)

end Map

end Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx)

/-- **The derivative at `p` in the direction `q` of the field and the section** along the building at the centre. -/
def vel (p q : (KSrc S.T.i.X S.𝒜 S.h) 0) (y : S.T.i.X.Srf.S) : ℝ × (Fin S.T.i.X.N → ℝ) :=
  fderiv ℝ (fun m => S.C.D.fld S.𝒜 m y) (SecSp.par (S.ξL p)) (SecSp.par (S.ξL q)) + SecSp.val (S.ξL q) y

/-- **Near the centre the map of `p`** is the map of the field and the section of `p`. -/
theorem eventually_mapOf : ∀ᶠ p in 𝓝 (kcen S.T.i.X S.𝒜 S.h), ∀ y ∉ (endSystem δ S.T.i.X.hB).pts,
    mapOf δ S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.hB (S.pt p).1.2.2 y = cvT S.T.i.X.N (S.C.S.map S.T.i.X.B.a y (SecSp.tot S.C.D (S.ξL p) y)) := by
  have := S.node; have := S.iface; have := S.top
  have hN : S.T.i.X.Srf.nodalPts = ∅ := S.T.i.X.nodalPts_eq_empty
  have hN' : S.T.i.X.Srf.nodes = ∅ := eq_empty_iff_forall_notMem.2 fun i hi => notMem_empty i.out.1 (hN ▸ ⟨i, hi, Sym2.out_fst_mem i⟩)
  have hq : kquad S.T.i.X S.𝒜 S.h = univ := eq_univ_of_forall fun p m => isEmptyElim m
  have h1 := eventually_kfix S.Fc one_pos one_pos (N := univ) univ_mem
  rw [hq, nhdsWithin_univ] at h1
  filter_upwards [h1] with p ⟨a1, a2, _, a3⟩ y hy
  rw [S.kfix_eq] at a1 a2 a3
  have hl : IsLow S.T.i.X (S.C.fwd (inclK p)) y := fun i => absurd i.2 fun h => notMem_empty _ (hN'.subset h)
  have h2 := glW_core (C := S.C) a1.1 a3 hy hl
  have hy' : y ∉ S.T.i.X.B.punct := fun h => hy ((mem_pts_iff S.T.i.X.hB).2 (Or.inl h))
  have h3 := glW_free hN' a2.1 (fun m => isEmptyElim m) hy'
  have h4 : gluedShift p.1.1 (flo S.T.i.X.hB y) = 0 := by
    unfold gluedShift floorShift; exact Finset.sum_eq_zero fun m _ => isEmptyElim m
  rw [h4, add_zero] at h2
  exact ((cvT S.T.i.X.N).symm_apply_eq.1 (h3.symm.trans h2))

/-- The field and the section along a line. -/
theorem hasDerivAt_tot (p q : (KSrc S.T.i.X S.𝒜 S.h) 0) {y : S.T.i.X.Srf.S} (hy : y ∉ (endSystem δ S.T.i.X.hB).pts) : HasDerivAt (fun t : ℝ => SecSp.tot S.C.D (S.ξL (p + t • q)) y) (S.vel p q y) 0 := by
  have hy' : y ∉ S.T.i.X.B.punct := fun h => hy ((mem_pts_iff S.T.i.X.hB).2 (Or.inl h))
  have e1 : ∀ t : ℝ, SecSp.par (S.ξL (p + t • q)) = SecSp.par (S.ξL p) + t • SecSp.par (S.ξL q) := fun t => by rw [map_add, map_smul]; rfl
  have e2 : ∀ t : ℝ, SecSp.val (S.ξL (p + t • q)) y = SecSp.val (S.ξL p) y + t • SecSp.val (S.ξL q) y := fun t => by
    rw [map_add, map_smul]; exact (map_add (SecSp.valL S.𝒜 S.h y) _ _).trans (congrArg _ (map_smul (SecSp.valL S.𝒜 S.h y) _ _))
  have line : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (v w : V), HasDerivAt (fun t : ℝ => v + t • w) w 0 := fun v w => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have h1 : HasFDerivAt (fun m => S.C.D.fld S.𝒜 m y) (fderiv ℝ (fun m => S.C.D.fld S.𝒜 m y) (SecSp.par (S.ξL p))) (SecSp.par (S.ξL p)) := ((S.C.D.contDiff_fld S.𝒜 hy').differentiable (by simp) _).hasFDerivAt
  have h2 := (h1.comp_hasDerivAt_of_eq (0 : ℝ) (line (SecSp.par (S.ξL p)) (SecSp.par (S.ξL q))) (by rw [zero_smul, add_zero])).add (line (SecSp.val (S.ξL p) y) (SecSp.val (S.ξL q) y))
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change S.C.D.fld S.𝒜 (SecSp.par (S.ξL (p + t • q))) y + SecSp.val (S.ξL (p + t • q)) y = _
  rw [e1, e2]; rfl

/-- **The derivative of the map of the chart** at a point `p` near which it is the map of the field and the section. -/
theorem fderiv_mapOf {p : (KSrc S.T.i.X S.𝒜 S.h) 0} {y : S.T.i.X.Srf.S} (hy : y ∉ (endSystem δ S.T.i.X.hB).pts)
    (h : ∀ᶠ p' in 𝓝 p, mapOf δ S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.hB (S.pt p').1.2.2 y = cvT S.T.i.X.N (S.C.S.map S.T.i.X.B.a y (SecSp.tot S.C.D (S.ξL p') y)))
    {T : (KSrc S.T.i.X S.𝒜 S.h) 0 →L[ℝ] ℝ × RN S.T.i.X.N} (hT : HasFDerivAt (fun p' => mapOf δ S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.hB (S.pt p').1.2.2 y) T p) (q : (KSrc S.T.i.X S.𝒜 S.h) 0) :
    T q = cvT S.T.i.X.N (addD S.C.S.F (S.arg p y) (S.vel p q y)) := by
  have hl : HasDerivAt (fun t : ℝ => p + t • q) q 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add p
  have h1 := hT.comp_hasDerivAt_of_eq (0 : ℝ) hl (by rw [zero_smul, add_zero])
  have h2 : HasDerivAt (fun t : ℝ => S.C.S.map S.T.i.X.B.a y (SecSp.tot S.C.D (S.ξL (p + t • q)) y)) (addD S.C.S.F (S.arg p y) (S.vel p q y)) 0 :=
    (hasFDerivAt_addD S.C.S.F (S.T.i.X.B.a y) (S.C.S.χ y) (emC S.T.i.X.L (S.T.i.X.B.u y)) (SecSp.tot S.C.D (S.ξL p) y)).comp_hasDerivAt_of_eq (0 : ℝ) (S.hasDerivAt_tot p q hy) (by rw [zero_smul, add_zero])
  have h3 := (cvT S.T.i.X.N : ℝ × (Fin S.T.i.X.N → ℝ) →L[ℝ] ℝ × RN S.T.i.X.N).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  have hc : Tendsto (fun t : ℝ => p + t • q) (𝓝 0) (𝓝 p) := by simpa using hl.continuousAt.tendsto
  exact h1.unique (h3.congr_of_eventuallyEq (hc.eventually h))

set_option maxHeartbeats 1000000 in
/-- **The values of `Λ_p q`.** For all `p` near the centre and all choices at `p`: the element of the domain of the operator at `p` which belongs to `q` has the values `D F(arg_p(y)) (vel_p q (y))`. -/
theorem eventually_fullEv : ∀ᶠ p in 𝓝 (kcen S.T.i.X S.𝒜 S.h), ∀ {hp : S.pt p ∈ S.T.i.X.O} (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) {Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm}, IsDerPt d Λ → ∀ q, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts,
    fullEv 0 (isMatched_mapBundle S.𝒜 d.h) (d.D₀.fields S.𝒜 d.h) (le_refl 2) y (d.c.incl (Λ q : d.X₁)).2 = addD S.C.S.F (S.arg p y) (S.vel p q y) := by
  filter_upwards [S.eventually_mapOf.eventually_nhds] with p hp0 hp d Λ hΛ q y hy
  obtain ⟨k1, k2⟩ := (hΛ q).2 y hy
  exact (cvT S.T.i.X.N).injective (k2.symm.trans (S.fderiv_mapOf hy (hp0.mono fun p' h => h y hy) k1 q))

end CentreSetup

end SFT
