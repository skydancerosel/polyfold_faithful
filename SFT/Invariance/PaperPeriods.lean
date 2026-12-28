import SFT.Building.PeriodBound
import SFT.Invariance.HolomorphicMonomials
import SFT.Invariance.PaperConjugation
import SFT.EllipsoidOrbits

/-!
# The periods of the monomials under a condition on `(λ, ω, J)`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2. For contact forms the area of a curve is the sum of the periods at its upper ends minus the sum at its lower ends, so both the area and the lower ends are bounded by the upper ends. This is used for the algebra of 2.2.3, in which the coefficient of `p^Γ ħ^g` is a polynomial in the `q`.

* **`StableHamiltonian.CompatibleJ.DlamNonneg`**: the condition `dλ(v, Jv) ≥ 0` for all `v ∈ ker λ`. It is a condition on `(λ, ω, J)` and not on the curves. It holds if `ω = dλ` (`dlamNonneg_of_contact`) and if `dλ = 0` (`dlamNonneg_of_closed`), as for mapping tori.
* **`Building.totalPeriod_neg_le`**: under this condition `T(N) ≤ T(P)` for all `J̃`-holomorphic buildings.
* **`isPeriodic_holMons`**: the monomials of the holomorphic buildings satisfy the conditions `IsPeriodic`; for `ω = dλ` with the equation `A = T(P) - T(N)`.
* `dlamNonneg_ell`: the ellipsoids in `ℂ²` with irrational ratio are examples, with non-degenerate periodic orbits.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. The condition -/

namespace StableHamiltonian.CompatibleJ

/-- **The condition `dλ(v, Jv) ≥ 0` on `ker λ`**, a condition on `(λ, ω, J)`. -/
def DlamNonneg (J : H.CompatibleJ) : Prop := ∀ q, ∀ v ∈ H.xi q, 0 ≤ dForm H.lam q ![v, J.J q v]

/-- The condition holds for contact forms, `ω = dλ`. -/
theorem dlamNonneg_of_contact (J : H.CompatibleJ) (h : H.om = dForm H.lam) : J.DlamNonneg := fun q v hv => by
  rw [← h]
  rcases eq_or_ne v 0 with h0 | h0
  · rw [h0, map_zero, two_self]
  · exact (J.pos q v hv h0).le

/-- The condition holds if `dλ = 0`. -/
theorem dlamNonneg_of_closed (J : H.CompatibleJ) (h : dForm H.lam = 0) : J.DlamNonneg := fun q v _ => by
  rw [h]; exact le_rfl

/-- `dλ(v, r R + J v) ≥ 0` for all tangent vectors `v`. -/
theorem DlamNonneg.le {J : H.CompatibleJ} (h : J.DlamNonneg) (q : Q) (v : E) (r : ℝ) : 0 ≤ dForm H.lam q ![v, r • H.reeb q + J.J q v] := by
  rw [J.two_apply_xi (H.dlam_reeb q)]
  exact h q _ (H.sub_mem_xi q v)

end StableHamiltonian.CompatibleJ

/-! ## 2. The periods -/

/-- **`T(N) ≤ T(P)` for an open and closed part of a building** on which `(a, u)` is `J̃`-holomorphic. -/
theorem BuildingData.IsBuilding.totalPeriod_neg_le [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {X : NodedSurface} {B : BuildingData H X} {k : ℕ} {δ : OrbitsStar H → ℝ} (hJ : J.DlamNonneg)
    (hB : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {W : Set X.S} (hW : IsClopen W)
    (hol : ∀ x ∈ W, x ∉ B.punct → x ∉ X.nodalPts → ∀ v, X.tmap B.a B.u x (X.j.J x v) = J.Jtilde (B.u x) (X.tmap B.a B.u x v)) :
    totalPeriod (labels (B.negAll ∩ W) B.orbit) ≤ totalPeriod (labels (B.posAll ∩ W) B.orbit) := by
  classical
  obtain ⟨x₀, -, -⟩ := hB.nontrivial 0 (Nat.zero_le _)
  have : Nonempty X.S := ⟨x₀⟩
  rw [← sub_nonneg, ← hB.integral_dlam_eq hk hδ hW]
  have halt : ∀ (x : X.S) (a : E2), W.indicator (pullOm (dForm H.lam) B.u) x a a = 0 := fun x a => by
    by_cases hx : x ∈ W
    · rw [indicator_of_mem hx]; exact pullOm_self _
    · rw [indicator_of_notMem hx]; rfl
  refine surfaceIntegral_nonneg (X := X.conn) halt (N := B.punct ∪ X.nodalPts) (hB.finite_punct.union X.finite_nodalPts) fun (z : X.S) hz (v : E2) => ?_
  by_cases hzW : z ∈ W
  · have h1 := hol z hzW (fun h => hz (Or.inl h)) (fun h => hz (Or.inr h)) v
    rw [J.Jtilde_apply] at h1
    have h2 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) B.u z : E2 →L[ℝ] E) (X.j.J z v) = X.d B.a z v • H.reeb (B.u z) + J.J (B.u z) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) B.u z : E2 →L[ℝ] E) v) := congrArg Prod.snd h1
    have h3 : W.indicator (pullOm (dForm H.lam) B.u) z v (X.j.J z v) =
        dForm H.lam (B.u z) ![(mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) B.u z : E2 →L[ℝ] E) v, X.d B.a z v • H.reeb (B.u z) + J.J (B.u z) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) B.u z : E2 →L[ℝ] E) v)] := by
      rw [indicator_of_mem hzW, ← h2]
      exact (pullOm_apply _ _).trans (twoL_apply _ _ _)
    exact (hJ.le (B.u z) _ _).trans_eq h3.symm
  · have h0 : W.indicator (pullOm (dForm H.lam) B.u) z v (X.j.J z v) = 0 := by rw [indicator_of_notMem hzW]; rfl
    exact h0.symm.le

/-- **`T(N) ≤ T(P)` for `J̃`-holomorphic buildings**, if `dλ(v, Jv) ≥ 0` on `ker λ`. -/
theorem Building.totalPeriod_neg_le [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} (hJ : J.DlamNonneg) {δ : WeightSequence J} (α : Building H 3 (δ.δ 0).δ) (hα : α.IsHolomorphic) : totalPeriod α.inv.2.1 ≤ totalPeriod α.inv.2.2 := by
  have h1 := α.isBuilding.totalPeriod_neg_le hJ le_rfl (δ.δ 0).pos isClopen_univ fun x _ h2 h3 v => hα x h2 h3 v
  rw [inter_univ, inter_univ, ← sub_nonneg, α.isBuilding.totalPeriod_posAll_sub] at h1
  exact sub_nonneg.1 h1

/-- **The monomials of the holomorphic buildings satisfy the conditions on the periods**: `T(N) ≤ T(P)` if `dλ(v, Jv) ≥ 0` on `ker λ`, and `A = T(P) - T(N)` if `ω = dλ`. -/
theorem isPeriodic_holMons [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J} (hN : H.IsNondegenerate) (par : orbits H → ZMod 2) (hJ : J.DlamNonneg) {pol : Prop} (hpol : pol → H.om = dForm H.lam) :
    Weyl.IsPeriodic (vars hN par) pol (holMons δ) where
  period m hm := by
    obtain ⟨γ, hγ, h⟩ := maxHeight_ne_zero_iff.1 hm
    have h1 := γ.totalPeriod_neg_le hJ hγ
    rw [h] at h1
    change totalPeriod (ends m.q) ≤ totalPeriod (ends m.p) at h1
    rwa [totalPeriod_ends hN par, totalPeriod_ends hN par] at h1
  area hp m hm := by
    obtain ⟨γ, -, h⟩ := maxHeight_ne_zero_iff.1 hm
    have h1 := Building.totalPeriod_sub_eq_area (hpol hp) le_rfl (δ.δ 0).pos γ
    rw [h] at h1
    change totalPeriod (ends m.p) - totalPeriod (ends m.q) = m.A at h1
    rw [totalPeriod_ends hN par, totalPeriod_ends hN par] at h1
    exact h1.symm

/-- **The ellipsoids are examples**: for irrational `b ≥ 1` the periodic orbits are non-degenerate, `ω = dλ`, and `dλ(v, Jv) ≥ 0`. -/
theorem dlamNonneg_ell {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) : (ellSH hb).IsNondegenerate ∧ (ellSH hb).om = dForm (ellSH hb).lam ∧ (ellCJ hb).DlamNonneg :=
  ⟨Ellipsoid.isNondegenerate_ell hb hirr, rfl, (ellCJ hb).dlamNonneg_of_contact rfl⟩

end SFT
