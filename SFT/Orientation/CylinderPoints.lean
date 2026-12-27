import SFT.Orientation.CylinderConstraint
import SFT.Orientation.UnitSum
import SFT.Orientation.FloorPull

/-!
# A union of trivial cylinders with one constraint point on each

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8 and Proposition 1.7.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

Trivial cylinders at a floor of a building do not contribute to the count: with the shift along the orbit removed by one constraint point on each cylinder, their operator is an isomorphism, and its orientation is `1 ⊗ 1*`.

* `Orientation.ptConstraint`, `Orientation.IsPtTransversal`, `Orientation.ptNormalOr`: the constraints `ξ ↦ (Λ_q (ξ (z_q)))_q`, the condition that `Λ_q ∘ T(a,u)` is an isomorphism at `z_q`, and the orientation of the values which is the image of the complex orientation of `∏ T_{z_q} S`.
* `exists_cylPlane`: on a trivial cylinder `T(a,u)` is a complex linear isomorphism to the plane `⟨∂_a, R⟩`.
* **`exists_constrOr_eq_unitOr_cyl`**: one cylinder over a good orbit, in any coordinates at the punctures.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap iStr)
open SFT.OrbitData (cxSec)

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

open NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u)

/-! ## 1. The tangent planes of a trivial cylinder -/

include 𝒜 in
/-- The derivative of a multiply covered Reeb orbit in the ambient space. -/
theorem hasDerivAt_orbit_emb {P : PeriodicOrbit E Q} (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Φ (γ.1 ((P.k * t : ℝ) : S¹))) (P.T • tanMap E Φ (γ.1 ((P.k * t : ℝ) : S¹)) (H.reeb (γ.1 ((P.k * t : ℝ) : S¹)))) t := by
  have e1 := (hP γ hγ (P.k * t) (mem_univ _)).hasMFDerivAt univ_mem
  have e2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => P.k * t) t ((1 : ℝ →L[ℝ] ℝ).smulRight (P.k : ℝ)) := by
    have := ((hasDerivAt_id t).const_mul (P.k : ℝ)).hasFDerivAt
    rw [mul_one] at this
    exact this.hasMFDerivAt
  have e3 := e1.comp t e2
  have e4 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ι → ℝ) (fun t : ℝ => Φ (γ.1 ((P.k * t : ℝ) : S¹))) t _ := (((𝒜.emb.contMDiff (γ.1 ((P.k * t : ℝ) : S¹))).mdifferentiableAt (by simp)).hasMFDerivAt).comp t e3
  obtain ⟨L, h1, h2⟩ : ∃ L : ℝ →L[ℝ] (ι → ℝ), HasFDerivAt (fun t : ℝ => Φ (γ.1 ((P.k * t : ℝ) : S¹))) L t ∧ L 1 = P.T • tanMap E Φ (γ.1 ((P.k * t : ℝ) : S¹)) (H.reeb (γ.1 ((P.k * t : ℝ) : S¹))) := by
    refine ⟨_, e4.hasFDerivAt, ?_⟩
    change tanMap E Φ _ (((1 : ℝ) • (P.k : ℝ)) • P.minPeriod • H.reeb (γ.1 ((P.k * t : ℝ) : S¹))) = _
    rw [one_smul, smul_smul, P.k_mul_minPeriod, map_smul]
  exact h2 ▸ h1.hasDerivAt

variable {𝒜} in
include 𝒜 in
theorem cxSec_injective (y : X.S) : Injective fun ζ => cxSec H u Φ ζ y := fun ζ ζ' e => by
  have h1 : ζ.re = ζ'.re := congrArg Prod.fst e
  have h2 : ζ.im • tanMap E Φ (u y) (H.reeb (u y)) = ζ'.im • tanMap E Φ (u y) (H.reeb (u y)) := congrArg Prod.snd e
  have h3 : tanMap E Φ (u y) (H.reeb (u y)) ≠ 0 := fun h0 => reeb_ne_zero H (u y) (𝒜.emb.injective_mfderiv (u y) (h0.trans (map_zero (tanMap E Φ (u y))).symm))
  exact Complex.ext h1 (smul_left_injective ℝ h3 h2)

variable {𝒜} in
include 𝒜 h in
/-- **The tangent planes of a trivial cylinder.** At a point `y ≠ z, z'` of a trivial cylinder `T(a,u)` is a complex linear isomorphism of `T_y S` to the plane `⟨∂_a, R⟩`. -/
theorem exists_cylPlane {z : X.S} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ z) (ht : φ.target = univ) {P : PeriodicOrbit E Q} (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) {c : ℝ}
    (h1 : ∀ q, a (X.polar φ q) = P.T * q.1 + c) (h2 : ∀ q : ℝ × ℝ, u (X.polar φ q) = γ.1 ((P.k * q.2 : ℝ) : S¹)) {y : X.S} (hy : y ∈ φ.source) (hyz : y ≠ z) (hW : y ∉ W.pts) :
    ∃ A : ℂ ≃L[ℝ] E2, (∀ ζ, A (Complex.I * ζ) = X.j.J y (A ζ)) ∧ ∀ ζ, X.d (ambMap Φ a u) y (A ζ) = cxSec H u Φ ζ y := by
  have h0 : φ y ≠ 0 := fun e => hyz (φ.injOn hy hφ.1 (e.trans hφ.2.1.symm))
  obtain ⟨q, rfl⟩ : ∃ q, X.polar φ q = y := ⟨SFT.cyl (φ y), by rw [NodedSurface.polar, expPolar_cyl h0, φ.left_inv hy]⟩
  have hT : P.T ≠ 0 := P.T_pos.ne'
  obtain ⟨g1, g2⟩ := hφ.fderiv_st (p := q) (ht ▸ mem_univ _) (h := ambMap Φ a u) ((smooth_ambMap 𝒜 (h.smooth _ hW).1 (h.smooth _ hW).2).mdifferentiableAt (n := ∞) (by simp))
  have e2 : (fun r => ambMap Φ a u (X.polar φ r)) = fun r : ℝ × ℝ => (P.T * r.1 + c, Φ (γ.1 ((P.k * r.2 : ℝ) : S¹))) := funext fun r => Prod.ext (h1 r) (congrArg Φ (h2 r))
  have d1 : HasFDerivAt (fun r : ℝ × ℝ => P.T * r.1 + c) _ q := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).const_mul P.T).add_const c
  have d2 : HasFDerivAt (fun r : ℝ × ℝ => Φ (γ.1 ((P.k * r.2 : ℝ) : S¹))) _ q := (hasDerivAt_orbit_emb 𝒜 hP hγ q.2).hasFDerivAt.comp q (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q))
  rw [e2, (d1.prodMk d2).fderiv] at g1 g2
  generalize hy' : X.polar φ q = y at *
  let v : E2 := X.ds φ y
  have k1 : X.d (ambMap Φ a u) y v = (P.T, 0) := g1.symm.trans (by simp)
  have k2 : X.d (ambMap Φ a u) y (X.j.J y v) = (0, P.T • tanMap E Φ (u y) (H.reeb (u y))) := g2.symm.trans (by rw [← hy', h2]; simp)
  let A₀ : ℂ →ₗ[ℝ] E2 := { toFun := fun ζ => P.T⁻¹ • (ζ.re • v + ζ.im • X.j.J y v), map_add' := fun ζ ζ' => by simp only [Complex.add_re, Complex.add_im]; module, map_smul' := fun r ζ => by simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, RingHom.id_apply]; module }
  have k3 : ∀ ζ, X.d (ambMap Φ a u) y (A₀ ζ) = cxSec H u Φ ζ y := fun ζ => by
    change X.d (ambMap Φ a u) y (P.T⁻¹ • (ζ.re • v + ζ.im • X.j.J y v)) = _
    rw [map_smul, map_add, map_smul, map_smul, k1, k2]
    refine Prod.ext ?_ ?_
    · change P.T⁻¹ * (ζ.re * P.T + ζ.im * 0) = ζ.re
      field_simp; ring
    · change P.T⁻¹ • (ζ.re • (0 : ι → ℝ) + ζ.im • P.T • tanMap E Φ (u y) (H.reeb (u y))) = ζ.im • tanMap E Φ (u y) (H.reeb (u y))
      rw [smul_zero, zero_add, smul_comm ζ.im, smul_smul, inv_mul_cancel₀ hT, one_smul]
  have k4 : Injective A₀ := fun ζ ζ' e => cxSec_injective (𝒜 := 𝒜) (H := H) (u := u) y ((k3 ζ).symm.trans ((congrArg _ e).trans (k3 ζ')))
  have k5 : finrank ℝ ℂ = finrank ℝ E2 := by rw [Complex.finrank_real_complex]; simp
  refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq A₀ k4 k5).toContinuousLinearEquiv, fun ζ => ?_, k3⟩
  change P.T⁻¹ • ((Complex.I * ζ).re • v + (Complex.I * ζ).im • X.j.J y v) = X.j.J y (P.T⁻¹ • (ζ.re • v + ζ.im • X.j.J y v))
  rw [map_smul, map_add, map_smul, map_smul, GWMemoir.General.J_J, Complex.I_mul_re, Complex.I_mul_im]
  module

/-! ## 2. The constraints at points -/

namespace Orientation

variable [Fintype W.Γ] (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
  {C : Type} [Fintype C] {N : C → Type} [∀ q, NormedAddCommGroup (N q)] [∀ q, NormedSpace ℝ (N q)] [∀ q, FiniteDimensional ℝ (N q)] [∀ q, CompleteSpace (N q)] (z : C → X.S) (Λ : ∀ q, ℝ × (ι → ℝ) →L[ℝ] N q)

/-- **The constraints `(v, ξ) ↦ (Λ_q (ξ (z_q)))_q`** on the sections with constants. -/
def ptConstraint : (V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) →L[ℝ] (∀ q, N q) :=
  ContinuousLinearMap.pi fun q => Λ q ∘L fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (z q) ∘L ContinuousLinearMap.snd ℝ _ _

variable (Φ a u) in
/-- `Λ_q ∘ T(a,u)` is an isomorphism at every `z_q`. -/
def IsPtTransversal : Prop := ∀ q, Bijective (Λ q ∘L X.d (ambMap Φ a u) (z q))

variable {z Λ}

/-- `∏ T_{z_q} S ≅ ∏ N_q`. -/
def ptTanE (ht : IsPtTransversal Φ a u z Λ) : (C → E2) ≃L[ℝ] (∀ q, N q) := ContinuousLinearEquiv.piCongrRight fun q => (LinearEquiv.ofBijective (Λ q ∘L X.d (ambMap Φ a u) (z q) : E2 →ₗ[ℝ] N q) (ht q)).toContinuousLinearEquiv

theorem ptTanE_apply (ht : IsPtTransversal Φ a u z Λ) (v : C → E2) (q : C) : ptTanE ht v q = Λ q (X.d (ambMap Φ a u) (z q) (v q)) := rfl

/-- **The orientation of `∏ N_q`**, the image of the complex orientation of `∏ T_{z_q} S`. -/
def ptNormalOr (ht : IsPtTransversal Φ a u z Λ) : Or (zK (∀ q, N q)) := conjOr (ptTanE ht) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (vcx (tanRot_sq z))

end Orientation

/-! ## 3. One cylinder -/

section One

variable [Fintype W.Γ] [DecidableEq W.Γ] {ℓ m : ℕ} {hℓ : 2 ≤ ℓ} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} {𝒪 : OrbitData W J a u} (hU : 𝒪.Uses 𝔉 m) (D₀ : PunctChoice W J a u)

/-- **A trivial cylinder with one constraint point.** The map is a cylinder over a good orbit in some coordinates `φ`, `1/φ`; the data `𝒪` at the two punctures, from which `mapOr` is made, may have other coordinates. The constraint is `ξ ↦ Λ (ξ (z))` with `Λ ∘ T(a,u)` an isomorphism at `z`, and `N` has the image of the complex
orientation of `T_z S`. Then the operator on the kernel of the constraint is an isomorphism with the orientation `1 ⊗ 1*`. -/
theorem exists_constrOr_eq_unitOr_cyl (hk : 2 ≤ ℓ + m) {p n' : W.Γ} (hl : [p, n'].Nodup) (hl' : ∀ x, x ∈ [p, n']) {φ φ' : OpenPartialHomeomorph X.S ℂ} (hconn : connectedComponent p.1 = univ) (hc : X.IsCylCoord p.1 n'.1 φ φ') (hpts : ∀ y ∈ W.pts, y = p.1 ∨ y = n'.1)
    {γ : EmbeddedLoop E Q} (hγ : γ ∈ (𝒪.P p).reps) {c₀ : ℝ} (h1 : ∀ q, a (X.polar φ q) = (𝒪.P p).T * q.1 + c₀) (h2 : ∀ q : ℝ × ℝ, u (X.polar φ q) = γ.1 (((𝒪.P p).k * q.2 : ℝ) : S¹)) (hw : ∀ m, W.w m p.1 = W.w m n'.1) (hg : ¬ IsBad H (𝒪.P p))
    {N V X₁ : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [Subsingleton V] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    {JV : V →L[ℝ] V} (hJV : ∀ v, JV (JV v) = -v) (B : V →L[ℝ] (mapBundle 𝒜 h).sp ℓ hℓ m) {z : X.S} (hz : z ∉ W.pts) (Λ : ℝ × (ι → ℝ) →L[ℝ] N) (T : E2 ≃L[ℝ] N) (hT : ∀ v, T v = Λ (X.d (ambMap Φ a u) z v))
    {e : (V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) →L[ℝ] N} (he : ∀ w, e w = Λ (fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ z w.2)) (c : ConstraintCut e X₁) :
    ∃ hI : IsIso (c.op B (floorMapOp 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m)),
      constrOr c B (vcx hJV) (conjOr T (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv T) (vcx (GWMemoir.General.J_J X.j z))) (floorConstOr 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m (mapOr 𝒜 h hℓ hU hl hl')) = unitOr hI := by
  have hne : p ≠ n' := by simpa using hl
  obtain ⟨𝒪', hC, hU', hP, eO⟩ := exists_mapOr_eq_isCylinder (𝒜 := 𝒜) (h := h) (hℓ := hℓ) hl hl' hU hconn hc hpts hne hγ h1 h2 hw hg
  have z1 : z ∈ φ.source := by
    rw [hc.source, hconn]
    exact ⟨mem_univ _, fun e => hz (e ▸ Or.inl n'.2)⟩
  obtain ⟨A, a1, a2⟩ := exists_cylPlane (𝒜 := 𝒜) h hc.pos hc.target (𝒪.end_ p).reeb hγ h1 h2 z1 (fun e => hz (e ▸ Or.inl p.2)) hz
  have hν : conjOr T (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv T) (vcx (GWMemoir.General.J_J X.j z)) = conjOr (A.trans T) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (vcx iStr.sq) := by
    rw [← conjOr_vcx iStr.sq (GWMemoir.General.J_J X.j z) A a1 (zK_equiv A)]
    exact conjOr_conjOr_congr _ _ _ (fun _ => rfl) (fun _ => rfl) _
  rw [hν, ← eO]
  exact hC.constrOr_eq_unitOr D₀ hU' hk hJV B hz Λ (A.trans T) (fun ζ => (hT _).trans (congrArg Λ (a2 ζ))) he c

end One

end SFT
