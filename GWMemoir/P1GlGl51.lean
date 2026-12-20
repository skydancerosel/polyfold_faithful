import GWMemoir.P1GlGl50

/-!
# The corner charts into the model at a smooth centre: the representation on the chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1GlGl50`.

At a point `q = ((a₁, a₂), x')` of a corner chart `C_{s,j}` of the family with `a₁, a₂ ≠ 0`,
the object is the marked sphere `(S², W(a₂))` (`p1cst_obj_ne`, `p1cstW_eq_csW`) with the map
`u_q = M_κ ∘ p1cgGl11` (`p1cstU`).

* **`p1g51_Tx_eq`**: `T_x(y) = u_x(Θ_C(a₂)(y))`, from the closed form of the glued map of type
  `11` (`p1cst_gl_eq_retr`) and `p1csKz_eq`;
* `p1g51Tx`: the glued point of a point of `C_{s,j}`;
* **`p1g51_rep_C`**: the object of `C_{s,j}` at `q`, `a₁, a₂ ≠ 0`, is represented at a centre
  `C` at every `z` whose blocks represent the continuous section `ex_{u_C}⁻¹ ∘ T_q`
  (`p1g38_rep_sph`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Eq

variable (C : NTChart chain3 ntCentre3) (τ : Equiv.Perm (Fin 3)) (κ : p1Conf3)

local notation "DC" => parDom (ℂ × ℂ) (ntEuSc C)

/-- **The glued point is the glued map of type `11` on `Θ_C(a₂)(y)`**: for
`0 < |a₁|, |a₂| < 1/2` and `C.L = p1NLoc`, `T_x(y) = u_x(Θ_C(a₂)(y))`. -/
theorem p1g51_Tx_eq (hL : C.L = p1NLoc) {x : DC 0} (ha : x.1 ∈ t4kΛ ×ˢ t4kΛ) (y : S2) :
    p1g49Tx C τ κ x y = p1cstU C κ stdCutoff x (p1csTh τ x.1.2 y) := by
  set θ := p1csTh τ x.1.2 y with hθ
  change p1Mob κ (retr (p1csKE stdCutoff x.1.1 θ (p1csAz C τ x y) (p1csZ1z C τ x y)
    (p1csZ2z C τ x y))) =
      p1Mob κ (p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C x.2)) stdCutoff x.1.1 x.1.2 θ)
  rw [hL, p1cst_gl_eq_retr isCutoff_stdCutoff ha.1 ha.2 _ θ
    (A := p1csAf (ntocEta C x.2) (p1tsS x.1.1 θ)) fun h => ?_]
  · exact congrArg (fun K => p1Mob κ (retr K)) (p1csKz_eq isCutoff_stdCutoff ha.1 _ θ _)
  · rw [p1cgSc_eq_S ha.1] at h ⊢
    exact p1csAf_far _ h

end Eq

section Glob

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- The glued point `T_q` of a point of `C_{s,j}`. -/
abbrev p1g51Tx (s : Fin 3) (j : Fin nC) (q : (p1g2Psi D (.C s j)).O) : S2 → S2 :=
  p1g49Tx D.CC (p1cdTau s) (D.κC s j) q.down.1

lemma p1g51_mem (s : Fin 3) (j : Fin nC) (q : (p1g2Psi D (.C s j)).O)
    (ha : q.down.1.1.1 ≠ 0 ∧ q.down.1.1.2 ≠ 0) : q.down.1.1 ∈ t4kΛ ×ˢ t4kΛ :=
  ⟨⟨ha.1, p1co_half₁ (p1cuPt q.down)⟩, ⟨ha.2, p1co_half₂ (p1cuPt q.down)⟩⟩

/-- **The object of `C_{s,j}` at `q`, `a₁, a₂ ≠ 0`, is represented at a centre `C` at every `z`
whose blocks represent the continuous section `ex_{u_C}⁻¹ ∘ T_q`.** -/
theorem p1g51_rep_C (s : Fin 3) (j : Fin nC) (q : (p1g2Psi D (.C s j)).O)
    (ha : q.down.1.1.1 ≠ 0 ∧ q.down.1.1.2 ≠ 0)
    {C : P1ggCentre} {R : ℝ} {z : p1ggcO C.W R}
    (hh : ∀ y, p1g51Tx D s j q y ∈ ncM_hemi (C.u y))
    (hc : IsContSection (X := sphere3) C.u (p1g6Eta C.u (p1g51Tx D s j q)))
    (hr : IsRep (p1g6Eta C.u (p1g51Tx D s j q)) (C.blk z)) :
    p1ggcRep C R ((p1g2Psi D (.C s j)).obj q).1 z := by
  have hne := p1cst_obj_ne (D.hRC s j) isCutoff_stdCutoff (p1cdTau s) (p1cuPt q.down) ha.1 ha.2
  refine p1g38_rep_sph hne.1 hne.2 (p1csW (p1cdTau s) q.down.1.1.2) (fun i => ?_)
    (fun y => p1g51_Tx_eq D.CC (p1cdTau s) (D.κC s j) D.hL (p1g51_mem D s j q ha) y) hh hc hr
  rw [← p1cstW_eq_csW (p1cdTau s) ha.1 (p1co_half₁ (p1cuPt q.down)) ha.2
    (p1co_half₂ (p1cuPt q.down))]
  exact p1Pt_p1cstWc (p1cdTau s) _ _ i

end Glob

end GWMemoir
