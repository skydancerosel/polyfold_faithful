import GWMemoir.CompletenessNodes
import GWMemoir.NodalPair
import GWMemoir.NcAnyLocEmbed

/-!
# A sup bound for the sections at the nodal constant map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66): the norm of
`H^{3,δ₀}_c(S, u*TQ)` controls the values of the sections.  At a constant map `u ≡ q₀` from two
spheres joined at a node into `E`, for any section atlas: if the blocks `v` represent a
continuous section `η`, then `‖η(y)‖ ≤ K ‖v‖` for every `y` (`saQ_sup_bound`).

Every point of `S` lies in the core of a disc chart, at a nodal point, or on a neck at
`s ≥ s₀ + 1` (`SectionAtlas.cover`).  On a disc the representative is the coordinate of `η`; at
a nodal point the coordinate is the asymptotic constant; on a neck it is the constant plus the
remainder, where the cut-off is `1`.  The Sobolev embedding `H^{3,δ} → C⁰` on the cylinder
(`abs_le_of_ae_eq_three`, `abs_le_of_ae_eq_half`) bounds the disc blocks and the remainders by
`3` times their norms.

* **`saQ_sup_bound`**: `‖η(y)‖ ≤ saQK E * ‖v‖`;
* **`saQ_norm_lt`**: if `‖v‖ < r / (saQK E + 1)`, then `‖η(y)‖ < r` for every `y`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {q₀ : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => q₀)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

variable (E) in
/-- The constant of the sup bound at the nodal constant map. -/
def saQK : ℝ := 4 * ∑ k, ‖Module.finBasis ℝ E k‖

lemma saQK_nonneg : 0 ≤ saQK E :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- Every coordinate of `η(y)` is bounded by `4 ‖v‖`. -/
theorem saQ_crd_bound {η : Section E twoSpheres} (hc : IsContSection (fun _ => q₀) η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) (y : twoSpheres.S)
    (k : Fin (Module.finrank ℝ E)) : |crd k (η y)| ≤ 4 * ‖v‖ := by
  have hv := norm_nonneg v
  have hself : ∀ w : E, tangentCoordChange 𝓘(ℝ, E) q₀ q₀ q₀ w = w := fun w =>
    tangentCoordChange_self (mem_extChartAt_source q₀)
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · have h1 := abs_le_of_ae_eq_three (discBlock v i k) isOpen_discD discD_sub
      (continuousOn_discRep A continuous_const hc i k) (hr.1 i k) p (mem_discD_of_core hp)
    have e : discRep A i k η p = crd k (η (twoSpheres.discPt (A.center i) (A.ε i) p)) := by
      simp only [discRep, discCut_eq_one hp, one_mul, hself]
    rw [e] at h1
    have h2 : ‖discBlock v i k‖ ≤ ‖v‖ := (norm_le_pi_norm (v.1) (i, k)).trans (norm_fst_le v)
    linarith
  · have e : crd k (η (A.node j)) = (neckBlock v j k).1 := ((hr.2 j k).1).symm
    rw [e]
    have h2 : ‖neckBlock v j k‖ ≤ ‖v‖ := (norm_le_pi_norm (v.2) (j, k)).trans (norm_snd_le v)
    have h3 : |(neckBlock v j k).1| ≤ ‖neckBlock v j k‖ := by
      rw [← Real.norm_eq_abs]; exact norm_fst_le _
    linarith
  · have hp1 : (0 : ℝ) < p.1 - A.s0 j := by linarith
    have hp' : (1 : ℝ) ≤ p.1 - A.s0 j := by linarith
    have h1 := abs_le_of_ae_eq_half (neckBlock v j k).2
      (continuousOn_neckRep A continuous_const hc j k) (fun s t => neckRep_add_one A j k η s t)
      ((hr.2 j k).2) (p := (p.1 - A.s0 j, p.2)) hp1
    have e : neckRep A j k η (p.1 - A.s0 j, p.2) =
        crd k (η (twoSpheres.polar (A.hol j) p)) - (neckBlock v j k).1 := by
      rw [(hr.2 j k).1]
      simp only [neckRep, Real.smoothTransition.one_of_one_le hp', one_mul, sub_add_cancel,
        Prod.mk.eta, hself]
    rw [e] at h1
    have h2 : ‖neckBlock v j k‖ ≤ ‖v‖ := (norm_le_pi_norm (v.2) (j, k)).trans (norm_snd_le v)
    have h3 : |(neckBlock v j k).1| ≤ ‖neckBlock v j k‖ := by
      rw [← Real.norm_eq_abs]; exact norm_fst_le _
    have h4 : ‖(neckBlock v j k).2‖ ≤ ‖neckBlock v j k‖ := norm_snd_le _
    have h5 := abs_sub_abs_le_abs_sub (crd k (η (twoSpheres.polar (A.hol j) p)))
      (neckBlock v j k).1
    linarith

/-- **The sup bound**: if `v` represents a continuous section `η` at the nodal constant map
`u ≡ q₀`, then `‖η(y)‖ ≤ K ‖v‖` for every `y`. -/
theorem saQ_sup_bound {η : Section E twoSpheres} (hc : IsContSection (fun _ => q₀) η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) (y : twoSpheres.S) :
    ‖η y‖ ≤ saQK E * ‖v‖ := by
  refine (ncLoc_norm_le_crd _).trans ?_
  rw [saQK, mul_comm 4, mul_assoc, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_comm (‖Module.finBasis ℝ E k‖)]
  exact mul_le_mul_of_nonneg_right (saQ_crd_bound hc hr y k) (norm_nonneg _)

/-- **Sections of small blocks are small**: if `‖v‖ < r / (K + 1)` and `v` represents a
continuous `η`, then `‖η(y)‖ < r` for every `y`. -/
theorem saQ_norm_lt {r : ℝ} {η : Section E twoSpheres} (hc : IsContSection (fun _ => q₀) η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) (hv : ‖v‖ < r / (saQK E + 1))
    (y : twoSpheres.S) : ‖η y‖ < r := by
  have hK := saQK_nonneg (E := E)
  have h1 := saQ_sup_bound hc hr y
  have hK1 : 0 < saQK E + 1 := by linarith
  rw [lt_div_iff₀ hK1] at hv
  nlinarith [norm_nonneg v]

end GWMemoir
