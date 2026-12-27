import SFT.Orientation.PointGlue
import SFT.Orientation.CentreNear

/-!
# Curves in a chart satisfy the linearized constraints

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §14.4 and §18.3.

The points of a chart satisfy the constraints at the additional points, and the levels at the anchors are those of the centre. Hence the derivative of a curve in the chart satisfies the linearized constraints, with vanishing levels.

* **`ChartData.PtChoice.lev_eq_zero`**, **`ChartData.PtChoice.conV_eq_zero`**: the variables `w` of the floor at `p`, which describe the derivative of a curve in the chart through `p`, satisfy `ℓ (w) = 0` and `e_p (w) = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype

namespace ChartData

/-- The points of a chart satisfy the constraints. -/
theorem sat_of_mem_O {X : ChartData δ} {p : X.Sp 0} (hp : p ∈ X.O) : X.K.Sat X.L X.hB p.1.2.2 := by
  obtain ⟨⟨-, -, h1, -, h2⟩, -⟩ := mem_O_iff.1 hp
  have h3 := Constraints.sat_kap h1
  rwa [h2] at h3

variable {X : ChartData δ} [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)] {p : X.Sp 0} {hp : p ∈ X.O} {𝒜 : Ambient J (emC X.L)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {ray : X.Srf.S → E2} {l : List (endSystem δ X.hB).Γ}
  (d : PtChoice hp 𝒜 𝔉 ray l) {γ : ℝ → X.Sp 0} {γ' : X.Sp 0} {w : X.𝓕.DefPar × Dom ((X.ptEnds p.2).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 d.h) (le_refl 2)}

/-- The values of the equations of the constraints at the points of the chart. -/
theorem conExt_eq_zero (𝒜 : Ambient J (emC X.L)) (z : X.K.pts) {q : X.Sp 0} (hq : q ∈ X.O) : (exists_conExt 𝒜 z).choose (crdN X.N (uOf q z.1).2) = 0 := by
  have hz : z.1 ∉ X.B.punct := fun h1 => con_notMem_pts z.2 ((mem_pts_iff X.hB).2 (Or.inl h1))
  have h1 := sat_of_mem_O hq z.1 z.2
  have h2 : uOf q z.1 = (aAt hq z.1, X.L.emb (uAt hq z.1)) := mapOf_eq_at hq hz
  have h3 := h1.1
  have h4 := h1.2.1
  have h5 : (uOf q z.1).2 = X.L.emb (uAt hq z.1) := congrArg Prod.snd h2
  have h3' : X.L.emb (uAt hq z.1) ∈ (X.K.type z.1).C.ψ.source := h5 ▸ h3
  have h4' : (X.K.type z.1).C.pr ((X.K.type z.1).C.ψ (X.L.emb (uAt hq z.1))) = 0 := h5 ▸ h4
  rw [h5]
  exact ((exists_conExt 𝒜 z).choose_spec.2 _).trans (((X.K.type z.1).C.pr_emb _ h3').2.symm.trans h4')

/-- The level at the point `z` of a point of the chart, if the constraint at `z` is of the second kind. -/
theorem fst_eq_of_lev (z : X.K.pts) {r : ℝ} (hr : (X.K.type z.1).lev = some r) {q : X.Sp 0} (hq : q ∈ X.O) : (uOf q z.1).1 = X.lam (flo X.hB z.1) + r := by
  have h1 := (sat_of_mem_O hq z.1 z.2).2.2
  have h2 : X.level q (flo X.hB z.1) = X.lam (flo X.hB z.1) := congrFun (level_eq hq) _
  unfold ConstraintType.dev at h1
  rw [hr] at h1
  have h3 : (uOf q z.1).1 - X.level q (flo X.hB z.1) - r = 0 := h1
  linarith

namespace PtChoice

/-- **The levels of the derivative of a curve in the chart** vanish. -/
theorem lev_eq_zero (h0 : γ 0 = p) (hγ : HasDerivAt γ γ' 0) (hO : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ X.O) (hw : d.IsVar γ' w) :
    (X.floorLevAt p.2).lev 0 (isMatched_mapBundle 𝒜 d.h) (d.D₀.fields 𝒜 d.h) (le_refl 2) w.2 = 0 := funext fun i => by
  have hy : ∀ y ∈ X.A.Υ i, y ∉ X.B.punct := X.A.off i
  have hy' : ∀ y ∈ X.A.Υ i, y ∉ (endSystem δ X.hB).pts := (X.floorLevAt p.2).off i
  have h1 : HasDerivAt (fun t => ((X.A.Υ i).card : ℝ)⁻¹ * ∑ y ∈ X.A.Υ i, (uOf (γ t) y).1) (((X.A.Υ i).card : ℝ)⁻¹ * ∑ y ∈ X.A.Υ i, (derMap X.𝓕.𝔅 X.L p.1.2.2 y γ'.1.2.2).1) 0 :=
    (HasDerivAt.fun_sum fun y h => (ContinuousLinearMap.fst ℝ ℝ (RN X.N)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (Perturbation.Change.hasDerivAt_uOf_pt h0 hγ (hy y h))).const_mul _
  have h2 : HasDerivAt (fun t => ((X.A.Υ i).card : ℝ)⁻¹ * ∑ y ∈ X.A.Υ i, (uOf (γ t) y).1) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (X.lam i)).congr_of_eventuallyEq (hO.mono fun t ht => congrFun (level_eq ht) i)
  rw [FloorLevels.lev_apply]
  refine Eq.trans ?_ (h1.unique h2)
  exact congrArg _ (Finset.sum_congr rfl fun y h => (congrArg Prod.fst (hw.2 y (hy' y h))).symm)

/-- **The derivative of a curve in the chart satisfies the linearized constraints.** -/
theorem conV_eq_zero (h0 : γ 0 = p) (hγ : HasDerivAt γ γ' 0) (hO : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ X.O) (hw : d.IsVar γ' w) :
    (pointConAt hp 𝒜).conV 𝒜 d.h d.D₀ (le_refl 2) 0 X.𝓕.DefPar w = 0 := funext fun z => by
  have hz' : z.1 ∉ (endSystem δ X.hB).pts := con_notMem_pts z.2
  have hz : z.1 ∉ X.B.punct := fun h1 => hz' ((mem_pts_iff X.hB).2 (Or.inl h1))
  let ξ : ℝ × (Fin X.N → ℝ) := fullEv 0 (isMatched_mapBundle 𝒜 d.h) (d.D₀.fields 𝒜 d.h) (le_refl 2) z.1 w.2
  have h1 : HasDerivAt (fun t => uOf (γ t) z.1) (cvT X.N ξ) 0 := (hw.2 z.1 hz') ▸ Perturbation.Change.hasDerivAt_uOf_pt h0 hγ hz
  have hl := lev_eq_zero d h0 hγ hO hw
  have e1 : (pointConAt hp 𝒜).conV 𝒜 d.h d.D₀ (le_refl 2) 0 X.𝓕.DefPar w z = (pointConAt hp 𝒜).L z ξ := by
    refine (PointCon.con_apply (pointConAt hp 𝒜) w.2 z).trans (congrArg ((pointConAt hp 𝒜).L z) ?_)
    rw [hl]; exact sub_zero ξ
  rw [e1]
  refine Prod.ext ?_ (funext fun j => ?_)
  · -- the equation of the submanifold
    let g := (exists_conExt 𝒜 z).choose
    have hg : ContDiff ℝ ∞ g := (exists_conExt 𝒜 z).choose_spec.1
    have hg' : ∀ q, g (emC X.L q) = (X.K.type z).H.h q := (exists_conExt 𝒜 z).choose_spec.2
    have e2 : crdN X.N (uOf (γ 0) z.1).2 = emC X.L (uAt hp z.1) := by rw [h0]; exact congrArg (fun q : ℝ × RN X.N => crdN X.N q.2) (mapOf_eq_at hp hz)
    have k1 : HasDerivAt (fun t => crdN X.N (uOf (γ t) z.1).2) ξ.2 0 := by
      have k2 := ((crdN X.N : RN X.N →L[ℝ] (Fin X.N → ℝ)) ∘L ContinuousLinearMap.snd ℝ ℝ (RN X.N)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
      have k3 : ((crdN X.N : RN X.N →L[ℝ] (Fin X.N → ℝ)) ∘L ContinuousLinearMap.snd ℝ ℝ (RN X.N)) (cvT X.N ξ) = ξ.2 := (crdN X.N).apply_symm_apply ξ.2
      rw [k3] at k2; exact k2
    have k4 := ((hg.differentiable (by simp)) (emC X.L (uAt hp z.1))).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) k1 e2.symm
    have k5 : HasDerivAt (g ∘ fun t => crdN X.N (uOf (γ t) z.1).2) 0 0 := (hasDerivAt_const (0 : ℝ) (0 : RN (X.K.type z).d)).congr_of_eventuallyEq (hO.mono fun t ht => conExt_eq_zero 𝒜 z ht)
    have k6 : fderiv ℝ g (emC X.L (uAt hp z.1)) ξ.2 = 0 := k4.unique k5
    have k7 : 𝒜.aP (emC X.L (uAt hp z.1)) ξ = ξ := aP_fullEv 𝒜 d.h (le_refl 2) 0 d.D₀ w.2 hz'
    obtain ⟨v, hv⟩ := exists_aP 𝒜 (uAt hp z.1) ξ
    have k8 : ξ.2 = tanMap E (emC X.L) (uAt hp z.1) v := congrArg Prod.snd (k7.symm.trans hv)
    change trL 𝒜.emb (X.K.type z).H (uAt hp z.1) ξ.2 = 0
    rw [k8, trL_tan]
    rw [k8] at k6
    refine Eq.trans ?_ k6
    have m1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, RN (X.K.type z).d) (g ∘ emC X.L) (uAt hp z.1) (fderiv ℝ g (emC X.L (uAt hp z.1)) ∘L tanMap E (emC X.L) (uAt hp z.1)) :=
      ((hg.differentiable (by simp)) (emC X.L (uAt hp z.1))).hasFDerivAt.hasMFDerivAt.comp _ (𝒜.hasMFDerivAt_emb _)
    have m2 : g ∘ emC X.L = (X.K.type z).H.h := funext hg'
    rw [m2] at m1
    exact congrArg (fun T : E →L[ℝ] RN (X.K.type z).d => T v) (((X.K.type z).H.hasMFDerivAt (uAt hp z.1)).mfderiv.symm.trans m1.mfderiv)
  · -- the level
    change ξ.1 = 0
    have hj : 0 < levN X z := j.pos
    rw [levN] at hj
    split_ifs at hj with h
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
      have k1 : HasDerivAt (fun t => (uOf (γ t) z.1).1) ξ.1 0 := (ContinuousLinearMap.fst ℝ ℝ (RN X.N)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
      exact k1.unique ((hasDerivAt_const (0 : ℝ) (X.lam (flo X.hB z.1) + r)).congr_of_eventuallyEq (hO.mono fun t ht => fst_eq_of_lev z hr ht))
    · exact absurd hj (lt_irrefl _)

end PtChoice

end ChartData

end SFT
