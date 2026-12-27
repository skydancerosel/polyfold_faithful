import SFT.Building.IndexGlobalChange
import SFT.Building.MapAsymptotic

/-!
# The index of the reversed loop

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3. At a negative puncture the coordinate `s + it` runs against the cylinder over the periodic orbit, and the
asymptotic operator has the loop `S~(t) = -S(-t)`.

* `revArc Φ`: the arc `t ↦ Φ(1 - t) Φ(1)⁻¹`; `cz_revArc`: `μ(revArc Φ) = -μ(Φ)`.
* `isFundamental_neg`: it is the fundamental arc of `S~`, if `Φ` is the one of `S`.
* **`SmLoop.cz_neg`**: `μ(S~) = -μ(S)`.
* **`czE_orbit_pos`**, **`czE_orbit_neg`**: the contribution of a puncture at a nondegenerate periodic orbit `P` in special coordinates `ψ`. The loop is the direct sum of `0` on `ℂ`, that is on the
  `ℝ`-direction and the Reeb direction, and the loop on the contact plane; the numbers are `μ^ψ(P) - 1` at a positive and `-μ^ψ(P) - 1` at a negative puncture.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace unitInterval
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

local notation "S¹" => AddCircle (1 : ℝ)

/-! ## 1. The reversed arc -/

section Rev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J : ComplexStr F}

/-- `t ↦ Φ((1 - τ)(1 - t)) Φ((1 - τ) + τ t)⁻¹`: a homotopy from the reversed arc to the arc of the inverse maps. -/
def revHom (Φ : SpArc J) (τ : I) : SpArc J where
  path := ⟨fun t => Φ.path (unitInterval.symm τ * unitInterval.symm t) * (Φ.path (unitInterval.symm (τ * unitInterval.symm t)))⁻¹, by fun_prop⟩
  zero := by
    change Φ.path _ * (Φ.path _)⁻¹ = 1
    simp
  nondeg := by
    change Nondeg (Φ.path _ * (Φ.path _)⁻¹)
    simpa [Φ.zero] using Φ.nondeg.inv

/-- The reversed arc `t ↦ Φ(1 - t) Φ(1)⁻¹`. -/
def revArc (Φ : SpArc J) : SpArc J := revHom Φ 0

lemma revArc_path (Φ : SpArc J) (t : I) : (revArc Φ).path t = Φ.path (unitInterval.symm t) * (Φ.path 1)⁻¹ := by
  change Φ.path _ * (Φ.path _)⁻¹ = _
  simp

theorem cz_revArc (Φ : SpArc J) : cz (revArc Φ) = -cz Φ := by
  have h1 : Continuous (revHom Φ) := continuous_arc_family (by
    change Continuous fun p : I × I => Φ.path (unitInterval.symm p.1 * unitInterval.symm p.2) * (Φ.path (unitInterval.symm (p.1 * unitInterval.symm p.2)))⁻¹
    fun_prop)
  have h2 : cz (revHom Φ 0) = cz (revHom Φ 1) := cz_eq_of_homotopy h1 0 1
  have h3 : revHom Φ 1 = Φ.inv := SpArc.ext fun t => by
    change Φ.path _ * (Φ.path _)⁻¹ = (Φ.path t)⁻¹
    simp [Φ.zero]
  have h4 := cz_inv Φ
  rw [revArc, h2, h3]; omega

lemma coe_one_sub (t : ℝ) : ((1 - t : ℝ) : S¹) = -(t : S¹) := by
  have h : ((1 : ℝ) : S¹) = 0 := AddCircle.coe_period 1
  rw [AddCircle.coe_sub, h, zero_sub]

end Rev

section Neg

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J : ComplexStr V}

/-- **The reversed arc is the fundamental arc of the reversed loop.** -/
theorem isFundamental_neg {S : C(S¹, V →L[ℝ] V)} {Φ : SpArc J} (h : IsFundamental (Fredholm.jLoop J S) Φ) : IsFundamental (Fredholm.jLoop J (negLoop S)) (revArc Φ) := by
  obtain ⟨X, h1, h2⟩ := h
  let R : V →L[ℝ] V := ((Φ.path 1)⁻¹ : Sp J)
  refine ⟨fun t => X (1 - t) ∘L R, fun t ht => ?_, fun t => ?_⟩
  · have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have e1 : HasDerivWithinAt (fun t : ℝ => 1 - t) (-1) (Icc 0 1) t := ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt
    have e2 := (h1 (1 - t) ht').scomp t e1 fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have e3 := ((ContinuousLinearMap.compL ℝ V V V).flip R).hasFDerivAt.comp_hasDerivWithinAt t e2
    refine e3.congr_deriv (ContinuousLinearMap.ext fun v => ?_)
    change (-1 : ℝ) • J.J (S ((1 - t : ℝ) : S¹) (X (1 - t) (R v))) = J.J (-S (-(t : S¹)) (X (1 - t) (R v)))
    rw [coe_one_sub, neg_one_smul]; exact (map_neg J.J _).symm
  · rw [revArc_path]
    have e := h2 (unitInterval.symm t)
    rw [unitInterval.coe_symm_eq] at e
    refine ContinuousLinearMap.ext fun v => ?_
    change (Φ.path (unitInterval.symm t) : V →L[ℝ] V) (R v) = X (1 - t) (R v)
    rw [e]

namespace Fredholm.SmLoop

/-- The reversed loop `S~(t) = -S(-t)`. -/
def neg (S : SmLoop V) : SmLoop V := ⟨negLoop S.1, isSymm_negLoop S.2.1, isLoopSmooth_negLoop S.2.2⟩

lemma neg_neg (S : SmLoop V) : S.neg.neg = S := Subtype.ext (ContinuousMap.ext fun x => by
  change - -S.1 (- -x) = S.1 x
  rw [_root_.neg_neg, _root_.neg_neg])

lemma Nd.neg {S : SmLoop V} (h : S.Nd J) : S.neg.Nd J := fun h0 => h (by have := neg_mem_spec h0; rwa [neg_zero] at this)

lemma neg_shift (S : SmLoop V) (ε : ℝ) : S.neg.shift (-ε) = (S.shift ε).neg := Subtype.ext (ContinuousMap.ext fun x => ContinuousLinearMap.ext fun v => by
  change -S.1 (-x) v - (- -ε) • v = -(S.1 (-x) v - (-ε) • v)
  rw [_root_.neg_neg, neg_smul]; abel)

/-- **`μ(S~) = -μ(S)`.** -/
theorem cz_neg {S : SmLoop V} (h : S.Nd J) (h' : S.neg.Nd J) : S.neg.cz h' = -S.cz h := by
  obtain ⟨Φ, hΦ⟩ := exists_arc h
  rw [cz_eq h' (isFundamental_neg hΦ), cz_eq h hΦ, cz_revArc]

end Fredholm.SmLoop

end Neg

/-! ## 2. The contribution of a puncture -/

section Orbit

open Fredholm

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V}

/-- The loop `0 ⊕ S` at a positive end. -/
theorem czE_sum_pos {S : SmLoop V} (h : S.Nd J₀) {ε : ℝ} (hε : 0 < ε) (hc : ε < 2 * Real.pi) (hs : ∀ μ ∈ specSet (Fredholm.asymOp J₀ S.1), ε < |μ|) :
    czE (sumCS J₀) (sumSmLoop S) ε = S.cz h - 1 := by
  have n1 : (S.shift (-ε)).Nd J₀ := SmLoop.nd_shift.2 fun hm => by have := hs _ hm; rw [abs_neg, abs_of_pos hε] at this; exact this.false
  have n2 : ((sumSmLoop S).shift (-ε)).Nd (sumCS J₀) := SmLoop.nd_shift.2 fun hm => by
    have h1 := spec_sum hc hs _ hm (by rw [abs_neg, abs_of_pos hε])
    linarith
  rw [czE_eq n2, cz_sumLoop_neg S hε hc n1, SmLoop.cz_shift_of_gap S h (fun μ hμ => by rw [abs_neg, abs_of_pos hε]; exact hs μ hμ)]

/-- The reversed loop of `0 ⊕ S`, at a negative end. -/
theorem czE_sum_neg {S : SmLoop V} (h : S.Nd J₀) {ε : ℝ} (hε : 0 < ε) (hc : ε < 2 * Real.pi) (hs : ∀ μ ∈ specSet (Fredholm.asymOp J₀ S.1), ε < |μ|) :
    czE (sumCS J₀) (sumSmLoop S).neg ε = -S.cz h - 1 := by
  have n1 : (S.shift ε).Nd J₀ := SmLoop.nd_shift.2 fun hm => by have := hs _ hm; rw [abs_of_pos hε] at this; exact this.false
  have n2 : ((sumSmLoop S).shift ε).Nd (sumCS J₀) := SmLoop.nd_shift.2 fun hm => by
    have h1 := spec_sum hc hs _ hm (by rw [abs_of_pos hε])
    linarith
  have n3 : ((sumSmLoop S).neg.shift (-ε)).Nd (sumCS J₀) := by rw [SmLoop.neg_shift]; exact n2.neg
  rw [czE_eq n3, SmLoop.cz_congr (SmLoop.neg_shift _ _) n3, SmLoop.cz_neg n2, cz_sumLoop_pos S hε hc n1, SmLoop.cz_shift_of_gap S h (fun μ hμ => by rw [abs_of_pos hε]; exact hs μ hμ)]
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P : PeriodicOrbit E Q} {ψ : SpecialCoord J (stdCS (n - 1))}

/-- The loop of the asymptotic operator on the contact plane, in special coordinates. -/
def orbS (hP : IsReebOrbit H P) (hψ : ψ.IsFor P) : SmLoop (GWMemoir.StdE (n - 1)) := twOrbit hP hψ 0 (UnitaryLoop.isSmooth_one (J₀ := stdCS (n - 1)))

variable (hP : IsReebOrbit H P) (hψ : ψ.IsFor P) {d : ℝ} (hd : IsAdmissibleWeight J P d)
include hP hψ hd

lemma nondeg_of_admissible (hd0 : 0 < d) : P.IsNondegenerate H := (remark_18_20 hP hψ).2 fun h => by
  have := spec_of_admissible hP hψ hd 0 h
  rw [abs_zero] at this; linarith

lemma spec_orbS : ∀ μ ∈ specSet (Fredholm.asymOp (stdCS (n - 1)) (orbS hP hψ).1), d < |μ| := fun μ hμ => by
  rw [orbS, spec_twOrbit] at hμ
  exact spec_of_admissible hP hψ hd μ hμ

lemma nd_orbS (hd0 : 0 < d) : (orbS hP hψ).Nd (stdCS (n - 1)) := fun h => by
  have := spec_orbS hP hψ hd 0 h
  rw [abs_zero] at this; linarith

lemma cz_orbS (hd0 : 0 < d) : (orbS hP hψ).cz (nd_orbS hP hψ hd hd0) = orbitIndex hP hψ (nondeg_of_admissible hP hψ hd hd0) := by
  obtain ⟨Ψ, h1, h2⟩ := exists_arc_twOrbit hP hψ 0 (UnitaryLoop.isSmooth_one (J₀ := stdCS (n - 1))) (nondeg_of_admissible hP hψ hd hd0)
  rw [SmLoop.cz_eq (S := orbS hP hψ) _ h1, h2, UnitaryLoop.maslov_one]; ring

/-- **A positive puncture** contributes `μ^ψ(P) - 1`. -/
theorem czE_orbit_pos (hd0 : 0 < d) {ε : ℝ} (hε : 0 < ε) (hεd : ε ≤ d) (hc : d < 2 * Real.pi) :
    czE (sumCS (stdCS (n - 1))) (sumSmLoop (orbS hP hψ)) ε = orbitIndex hP hψ (nondeg_of_admissible hP hψ hd hd0) - 1 := by
  rw [czE_sum_pos (nd_orbS hP hψ hd hd0) hε (hεd.trans_lt hc) fun μ hμ => hεd.trans_lt (spec_orbS hP hψ hd μ hμ), cz_orbS hP hψ hd hd0]

/-- **A negative puncture** contributes `-μ^ψ(P) - 1`. -/
theorem czE_orbit_neg (hd0 : 0 < d) {ε : ℝ} (hε : 0 < ε) (hεd : ε ≤ d) (hc : d < 2 * Real.pi) :
    czE (sumCS (stdCS (n - 1))) (sumSmLoop (orbS hP hψ)).neg ε = -orbitIndex hP hψ (nondeg_of_admissible hP hψ hd hd0) - 1 := by
  rw [czE_sum_neg (nd_orbS hP hψ hd hd0) hε (hεd.trans_lt hc) fun μ hμ => hεd.trans_lt (spec_orbS hP hψ hd μ hμ), cz_orbS hP hψ hd hd0]

end Orbit

end SFT
