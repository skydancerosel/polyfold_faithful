import GWMemoir.P1Hv4
import GWMemoir.P1Hk4

/-!
# Two twisted charts on the chain at the objects with two nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 and
Theorem 3.13 (pp. 69–75), for the charts `GWMemoir.p1hhUnif` at two twisted centres on the chain
`A – B – C`.

* `p1hv5_isoLift`: near an object over `a₁ = a₂ = 0` the isomorphisms are given by an sc-smooth map
  of the ambient spaces;
* **`p1hv5_locAt`**: there is a bound `ρ` for the radius, which does not depend on the twists, such
  that any two charts of radius at most `ρ`, whose labels do not differ by the exchange of the two
  marked points on `C`, are locally comparable at the objects with two nodes.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

section Pair

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc) {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "ET" => parDom (ℂ × ℂ) (ntEuSc C)

include hσ h1 hL hW in
/-- **The lift of the isomorphisms near an object with two nodes.** -/
theorem p1hv5_isoLift : ∃ ρ > 0, ∀ (D D' : P1hhDat) (h : P1hhOK C D) (h' : P1hhOK C D'),
    D.r ≤ ρ → D'.r ≤ ρ → D'.lab ≠ Equiv.swap 0 1 * D.lab →
    ∀ (q : p1hhO C hβ D) (q' : p1hhO C hβ D'), q.1.1.1 = 0 → q.1.1.2 = 0 →
      Nonempty ((p1hhObj h q).Iso (p1hhObj h' q')) →
      ∃ (V : Set (ET 0)) (F : ET 0 → ET 0), IsOpen V ∧ q.1 ∈ V ∧
        IsScSmooth (E := ET) (F := ET) V F ∧ F q.1 = q'.1 ∧
        (∀ y ∈ V, y ∈ p1hhO C hβ D → F y ∈ p1hhO C hβ D') ∧
        ∀ (y : p1hhO C hβ D) (y' : p1hhO C hβ D'), y.1 ∈ V → y'.1 = F y.1 →
          Nonempty ((p1hhObj h y).Iso (p1hhObj h' y')) := by
  obtain ⟨ρ, hρ, key⟩ := p1hv3_exists_lift hσ h1 hW hβ
  refine ⟨ρ, hρ, fun D D' h h' hr hr' hl q q' h₁ h₂ hi => ?_⟩
  obtain ⟨f⟩ := hi
  obtain ⟨hlab, h₁', h₂', e, he⟩ := p1hv4_iso_zero h h' hL q q' hl h₁ h₂ f
  have hx' := p1hh_norm_lt q'
  obtain ⟨W, F, hW, hqW, hFs, hF0, hF⟩ := key D.A D'.A ((p1hh_norm_lt q).trans_le hr)
    (hx'.trans_le hr') he (fun p hp => h'.nondeg hσ h1 hL hx' hp) hx' D'.spos
  have e0 : q.1 = ((0 : ℂ × ℂ), q.1.2) := Prod.ext (Prod.ext h₁ h₂) rfl
  have e0' : q'.1 = ((0 : ℂ × ℂ), q'.1.2) := Prod.ext (Prod.ext h₁' h₂') rfl
  refine ⟨W, F, hW, e0 ▸ hqW, hFs, ?_, fun y hy _ => ⟨(hF y hy).1, (hF y hy).2.1⟩,
    fun y y' hy hyy => ?_⟩
  · rw [e0, e0']; exact hF0
  · obtain ⟨-, -, eA, eB, eC, eE, H⟩ := hF y.1 hy
    rw [← hyy] at H
    exact p1hv4_iso_of_rel h h' hL y y' hlab H

lemma p1hv5_swap {τ τ' : Equiv.Perm (Fin 3)} (h : τ' ≠ Equiv.swap 0 1 * τ) :
    τ ≠ Equiv.swap 0 1 * τ' := fun e => h (by
  rw [e, ← mul_assoc, Equiv.swap_mul_self, one_mul])

include hσ h1 hL hW in
/-- **Two twisted charts on the chain are locally comparable at the objects with two nodes.** -/
theorem p1hv5_locAt : ∃ ρ > 0, ∀ (D D' : P1hhDat) (h : P1hhOK C D) (h' : P1hhOK C D'),
    D.r ≤ ρ → D'.r ≤ ρ → D'.lab ≠ Equiv.swap 0 1 * D.lab →
    ∀ (q : (p1hhUnif C hβ h h1 hL).O) (q' : (p1hhUnif C hβ h' h1 hL).O),
      q.down.1.1.1 = 0 → q.down.1.1.2 = 0 →
      Nonempty (StableMap.Iso ((p1hhUnif C hβ h h1 hL).obj q).1
        ((p1hhUnif C hβ h' h1 hL).obj q').1) →
      P1zfLocAt (p1hhUnif C hβ h h1 hL).P (fun q => ((p1hhUnif C hβ h h1 hL).obj q).1)
        (p1hhUnif C hβ h' h1 hL).P (fun q => ((p1hhUnif C hβ h' h1 hL).obj q).1) q q' := by
  obtain ⟨ρ, hρ, key⟩ := p1hv5_isoLift hσ h1 hL hW hβ
  refine ⟨ρ, hρ, fun D D' h h' hr hr' hl q q' h₁ h₂ hi => ?_⟩
  obtain ⟨-, h₁', h₂', -⟩ := p1hv4_iso_zero h h' hL q.down q'.down hl h₁ h₂ hi.some
  have hi' : Nonempty ((p1hhObj h' q'.down).Iso (p1hhObj h q.down)) := hi.map fun f => f.symm
  obtain ⟨V, F, k1, k2, k3, k4, k5, k6⟩ := key D D' h h' hr hr' hl q.down q'.down h₁ h₂ hi
  obtain ⟨V', G, m1, m2, m3, m4, m5, m6⟩ :=
    key D' D h' h hr' hr (p1hv5_swap hl) q'.down q.down h₁' h₂' hi'
  exact p1hk4_locAt (p1hh_isScRetract C hβ D) _ (p1hh_isScRetract C hβ D') _
    (ob₁ := fun q => p1hhObj h q.down) (ob₂ := fun q => p1hhObj h' q.down) univ_prod_univ
    univ_prod_univ
    (fun x x' hx => ULift.ext _ _ ((p1hh_iso_iff h h1 hL _ _).1 hx))
    (fun x x' hx => ULift.ext _ _ ((p1hh_iso_iff h' h1 hL _ _).1 hx))
    k1 k2 k3 k4 k5 (fun x x' hx hx' => k6 x.down x'.down hx hx') m1 m2 m3 m5
    fun x x' hx hx' => m6 x.down x'.down hx hx'

end Pair

end GWMemoir
