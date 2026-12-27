import SFT.Orientation.NeckFrameModel
import SFT.Fredholm.OrbitFiller
import SFT.Building.CRNodes

/-!
# The coefficients and the frames at the orbits and at the nodes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11, Definition 18.21 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4, §4.4.

* `isNeckCoef_orbit`, `isNeckCoef_node`: at a periodic orbit and at a node the coefficients of the filler are those of the linearization at the trivial cylinder.
* `exists_loopReading_orbit`: the frame along a non-degenerate periodic orbit, with the asymptotic operator of the orbit.
* `exists_loopReading_node`: a complex linear frame at a node, with the operator `-J₀ ∂_t`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module MeasureTheory
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck SFT.Orbit SFT.Filler SFT.Fredholm
open GWMemoir (StdE)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

/-- Two matrices with the same entries act in the same way. -/
theorem app_congrB {P ι κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype ι] {A B : LoopMat P κ ι} {p : P} {t : ℝ} (h : ∀ i j, A.B i j (p, t) = B.B i j (p, t)) (x : ι → ℝ) :
    A.app p t x = B.app p t x := funext fun i => Finset.sum_congr rfl fun j _ => by rw [h]

/-! ## 1. Periodic orbits -/

section Orbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The coefficients at a periodic orbit.** -/
theorem isNeckCoef_orbit {γ : S¹ → Q} (c : OrbitChart E γ ι) (hγ : IsEmbeddedLoop E γ) {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A) {k : ℕ} (hk : k ≠ 0) (T : ℝ) (p₀ : Par4) :
    IsNeckCoef (c.neck hγ hA hk T p₀) (c.dataAt hγ hA k (contDiff_phX p₀)) where
  J p t z := by
    change vecE ι (_) = _
    rw [app_congrB (fun i j => (c.neck_J hγ hA hk T p₀ i j (p, t)).1), Fredholm.app_crMatJ, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  S p t z := by
    change vecE ι (_) = _
    rw [app_congrB (fun i j => (c.neck_S hγ hA hk T p₀ i j (p, t)).1), Fredholm.app_crMatS, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

variable [T2Space Q] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : ComplexStr F} {φ : SpecialCoord J J₀} {P : PeriodicOrbit E Q}

/-- The loop of the asymptotic operator of an orbit. -/
def orbLoop (hP : IsReebOrbit H P) (hφ : φ.IsFor P) : SmLoop (SumV F) := ⟨asymS φ P, isSymm_asymS hP hφ, isLoopSmooth_asymS φ P⟩

/-- **The frame along a non-degenerate periodic orbit**; the rotation is `μ/k`, `μ` the phase. -/
theorem exists_loopReading_orbit (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (hnd : P.IsNondegenerate H) (c : OrbitChart E φ.loop ι) (hγ : IsEmbeddedLoop E φ.loop)
    {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A) (hE : c.Extends J A) {G : Frame (SumV F) (Option ι)} (hG : G.G = c.frameK P) (hk : P.k ≠ 0) (T : ℝ) (p₀ : Par4) (v : ℝ × Par4) :
    ∃ 𝔏 : LoopReading (c.neck hγ hA hk T p₀) v (sumCS J₀) (orbLoop hP hφ) (phX p₀ v / P.k), 𝔏.F = G := by
  have h0 : (0 : ℝ) ∉ specSet (Fredholm.asymOp J₀ (skewLoop J₀ (asymLoop φ P))) := by
    rw [asymOp_skewLoop]; exact (remark_18_20 hP hφ).1 hnd
  obtain ⟨e, he0, he1⟩ := exists_kerBasis h0 P.minPeriod_pos.ne'
  have hI := intertwines_orbit hP hφ hG (D := c.dataAt hγ hA P.k (contDiff_phX p₀)) (p := v) (μ := phX p₀ v) ⟨hE, fun t => rfl⟩
  have he : ∀ j, (e j : C(S¹, SumV F)) = if j = 0 then cstLoop F 1 else cstLoop F (P.minPeriod * Complex.I) := fun j => by
    fin_cases j
    · exact he0
    · exact he1
  refine ⟨{ F := G, e := e, span := fun a => ⟨e.repr a, (e.sum_repr a).symm⟩, X_eq := fun t x => ?_, dual := fun i j => ?_ }, rfl⟩
  · rw [app_congrB (fun i j => (c.neck_X hγ hA hk T p₀ i j (v, t)).1)]
    refine (hI.X_eq t x).trans (congrArg (G.G _) (Finset.sum_congr rfl fun j _ => ?_))
    exact congrArg (fun l : C(S¹, SumV F) => x j • l ((t + phX p₀ v / P.k : ℝ) : S¹)) (he j).symm
  · let L := c.loops hγ hA P.k
    exact (integral_covered (f := fun u => ∑ l, L.Y i l u * L.X l j u)
      (continuous_finsetSum _ fun l _ => (L.smooth_Y i l).continuous.mul (L.smooth_X l j).continuous) (fun u => by simp only [L.periodic_Y _ _ u, L.periodic_X _ _ u]) (k := (P.k : ℤ))
        (by exact_mod_cast hk) (phX p₀ v)).trans (L.dual i j)

end Orbit

/-! ## 2. Nodes -/

section Node

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι : Type} [Fintype ι] [DecidableEq ι]
  {J : P × (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hJ : ContDiff ℝ ∞ J) {b : P → ι → ℝ} (hb : ContDiff ℝ ∞ b)
  {a : P → ℂ} {O : Set P} (hO : IsOpen O) (ha : ContDiffOn ℝ ∞ a O) (ha4 : ∀ p ∈ O, ‖a p‖ < 1 / 4)

/-- **The coefficients at a node.** -/
theorem isNeckCoef_node : IsNeckCoef (Node.neck hJ hb hO ha ha4) (Node.crData hJ hb) where
  J p t z := by
    change vecE ι ((crMatJ (Node.crData hJ hb)).app p t _) = _
    rw [Fredholm.app_crMatJ, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  S p t z := by
    have h1 : (Node.neck hJ hb hO ha ha4).Sx.app p t ((vecE ι).symm z) = 0 := funext fun i => Finset.sum_eq_zero fun j _ => zero_mul _
    change vecE ι _ = _
    rw [h1, map_zero, CRData.zeroOrd_apply, Node.crData_qt]
    first | exact map_zero _ | exact (map_zero _).symm

/-- The loop `0`. -/
def zeroLoop (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : SmLoop V := ⟨0, Node.isSymm_zero, Node.isLoopSmooth_zero⟩

/-- **The frame at a node**: constant and complex linear; every rotation is admitted. -/
theorem exists_loopReading_node {p : P} (hp : ∀ v, J (p, b p) (J (p, b p) v) = -v) (ϑ : ℝ) :
    ∃ (k : ℕ) (G : StdE k ≃L[ℝ] SFT.Orbit.Tgt ι) (𝔏 : LoopReading (Node.neck hJ hb hO ha ha4) p (stdCS k) (zeroLoop (StdE k)) ϑ),
      (∀ v, G ((stdCS k).J v) = J (p, b p) (G v)) ∧ ∀ t v, vecE ι (𝔏.F.G t v) = G v := by
  obtain ⟨k, G, hG⟩ := Node.exists_complexFrame (J (p, b p)) hp
  let G' : StdE k ≃L[ℝ] (Option ι → ℝ) := G.trans (vecE ι).symm
  obtain ⟨F, hF⟩ := Fredholm.exists_frame (V := StdE k) (ι := Option ι) (G := fun _ => (G' : StdE k →L[ℝ] (Option ι → ℝ))) contDiff_const (fun _ => rfl)
    fun _ => G'.injective
  let e : Basis (Option ι) ℝ (kerLoops (stdCS k) 0) := ((Pi.basisFun ℝ (Option ι)).map G'.symm.toLinearEquiv).map (Node.constLoops (stdCS k))
  have he : ∀ j (x : S¹), (e j : C(S¹, StdE k)) x = G'.symm (Pi.single j 1) := fun j x => by
    change ((Node.constLoops (stdCS k)) (G'.symm (Pi.basisFun ℝ (Option ι) j)) : C(S¹, StdE k)) x = _
    rw [Node.constLoops_apply, Pi.basisFun_apply]
  have hGa : ∀ t v, F.G t v = G' v := fun t v => by rw [hF]; rfl
  refine ⟨k, G, { F := F, e := e, span := fun a => ⟨e.repr a, (e.sum_repr a).symm⟩, X_eq := fun t c => ?_, dual := fun i j => ?_ }, hG, fun t v => ?_⟩
  · rw [hGa, map_sum]
    funext i
    have h3 : ∀ j, G' (c j • (e j : C(S¹, StdE k)) ((t + ϑ : ℝ) : S¹)) = c j • Pi.single j (1 : ℝ) := fun j => by
      rw [he, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    simp only [h3]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (1 : Matrix (Option ι) (Option ι) ℝ) i j * c j = c j * (Pi.single j (1 : ℝ) : Option ι → ℝ) i
    rw [mul_comm, Matrix.one_apply, Pi.single_apply]
  · have h : ∑ l, (1 : Matrix (Option ι) (Option ι) ℝ) i l * (1 : Matrix (Option ι) (Option ι) ℝ) l j = if i = j then 1 else 0 := by
      rw [← Matrix.mul_apply, one_mul, Matrix.one_apply]
    change ∫ t in Ioc (0 : ℝ) 1, ∑ l, (1 : Matrix (Option ι) (Option ι) ℝ) i l * (1 : Matrix (Option ι) (Option ι) ℝ) l j = _
    rw [h]; simp
  · change vecE ι (F.G t v) = G v
    rw [hGa]; exact ContinuousLinearEquiv.apply_symm_apply _ _

end Node

end SFT.Orientation
