import GWMemoir.P1CCa5
import GWMemoir.P1CrSepN
import GWMemoir.P1CrSepNT

/-!
# The type of a corner object isomorphic to an object of a one-node chart over its node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2 (the strata of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`).

A corner object over `(a₁, a₂)` whose domain is isomorphic to a domain with one node lies over
a point with exactly one vanishing gluing parameter; the type of the one-node domain decides which:

* **`p1mx_type_N`**: isomorphic to the nodal domain of `N_s` (one marked point on the main sphere,
  two on the ghost): `a₁ ≠ 0`, `a₂ = 0`, and the corner is `τ_{s'}` with `s' = p1NMain s`;
* **`p1mx_type_T`**: isomorphic to the nodal domain at `D₁₂₃` (three marked points on the ghost):
  `a₁ = 0`, `a₂ ≠ 0`.
-/

open Set Function Polyfold
open GWMemoir.Neck (IsCutoff)

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

lemma P1crsSame.symm {m : ℕ} {X : NodalSurface m} {i j : Fin m} (h : P1crsSame X i j) :
    P1crsSame X j i := by
  unfold P1crsSame at *
  rw [← connectedComponent_eq h]
  exact mem_connectedComponent

variable {C : NTChart chain3 ntCentre3} {κ : p1Conf3} {r : ℝ} (hR : P1coRad C κ r)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (q : p1coO C r)

/-- A corner object whose domain has one node has exactly one vanishing gluing parameter. -/
theorem p1mx_nodes_one (τ : Equiv.Perm (Fin 3)) (h : (p1CObjF hR hβ q τ).dom.nodes.ncard = 1) :
    (q.1.1.1 = 0 ∧ q.1.1.2 ≠ 0) ∨ (q.1.1.1 ≠ 0 ∧ q.1.1.2 = 0) := by
  by_cases h₁ : q.1.1.1 = 0
  · by_cases h₂ : q.1.1.2 = 0
    · have := (p1cc_nodes_00 hR hβ q τ h₁ h₂).symm.trans h
      omega
    · exact Or.inl ⟨h₁, h₂⟩
  · by_cases h₂ : q.1.1.2 = 0
    · exact Or.inr ⟨h₁, h₂⟩
    · rw [p1CObjF_dom_11 hR hβ q τ h₁ h₂] at h
      have := (p1cd11c_nodes_ncard (p1cdPar_c h₁ (p1co_half₁ q))
        (p1cdPar_c h₂ (p1co_half₂ q))).symm.trans h
      omega

/-- **Type `10`**: a corner object isomorphic to a nodal object of `N_s`. -/
theorem p1mx_type_N {s s' : Fin 3}
    (f : (p1NDom0 s).Iso (p1CObjF hR hβ q (p1cdTau s')).dom) :
    p1NMain s = s' ∧ q.1.1.1 ≠ 0 ∧ q.1.1.2 = 0 := by
  have hm : p1NMain s = s' := by
    by_contra hm
    by_cases h₂ : q.1.1.2 = 0
    · obtain ⟨v, hvm, hvs'⟩ := p1crs_exists_third hm
      exact p1crs_C_not_same (p1crs_objN2 hR hβ q h₂) hvs'
        (P1crsSame.iso f (p1crs_N0_same s (Ne.symm hm) hvm))
    · exact p1crs_N0_not_same s (Ne.symm hm)
        (P1crsSame.iso f.symm (p1crs_C_same (p1crs_objConn hR hβ q h₂) hm))
  have h₂ : q.1.1.2 = 0 := by
    by_contra h₂
    obtain ⟨v, hv, -⟩ := p1crs_exists_third (show s' ≠ s' + 1 by fin_cases s' <;> decide)
    have h := (P1crsSame.iso f.symm (p1crs_C_same (p1crs_objConn hR hβ q h₂) hv)).symm
    rw [← hm] at h
    exact p1crs_N0_not_same s (by rw [hm]; exact hv) h
  have hn : (p1CObjF hR hβ q (p1cdTau s')).dom.nodes.ncard = 1 :=
    (p1cd_nodes_ncard f).symm.trans (Set.ncard_singleton _)
  rcases p1mx_nodes_one hR hβ q _ hn with h | h
  · exact absurd h₂ h.2
  · exact ⟨hm, h.1, h₂⟩

/-- **Type `01`**: a corner object isomorphic to a nodal object of a chart at `D₁₂₃`. -/
theorem p1mx_type_T {l k : ℂ} (hl : P1TripLam l k) {s' : Fin 3}
    (f : (p1TripDom0F l k hl).Iso (p1CObjF hR hβ q (p1cdTau s')).dom) :
    q.1.1.1 = 0 ∧ q.1.1.2 ≠ 0 := by
  have hn : (p1CObjF hR hβ q (p1cdTau s')).dom.nodes.ncard = 1 :=
    (p1cd_nodes_ncard f).symm.trans (Set.ncard_singleton _)
  rcases p1mx_nodes_one hR hβ q _ hn with h | h
  · exact h
  · obtain ⟨v, hv, -⟩ := p1crs_exists_third (show s' ≠ s' + 1 by fin_cases s' <;> decide)
    exact absurd (P1crsSame.iso f (p1crs_T0_same hl s' v))
      (p1crs_C_not_same (p1crs_objN2 hR hβ q h.2) hv)

end GWMemoir
