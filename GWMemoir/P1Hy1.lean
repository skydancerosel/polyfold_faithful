import GWMemoir.P1Ht7
import GWMemoir.P1BunC2
import GWMemoir.P1Hg5

/-!
# The Cauchy–Riemann section in a chart at a twisted triple point: the Fredholm part

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 4 (Propositions 4.7,
4.23, 4.25 and Theorem 4.6, pp. 101–121), for the charts
`(λ, a, η) ↦ M_{A(y)}(⊕_a exp_{u₀}(η))` of `GWMemoir.P1Hg4`, with the three marked points on the
ghost sphere.

In the fibre coordinate `dM_{A(y)} Γ(u₀, η)` the Cauchy–Riemann section of the chart is
`(λ, a, η) ↦ f′(a, η) + s_A(η)`, with `f′` the filled section of the tree chart and `s_A` the term
of order zero `p1htOp C A` of `GWMemoir.P1Ht5`.  Neither term depends on the modulus `λ`.

* `P1hyFit C D`: the tree chart has the local addition `p1NLoc`, the necks `s₀ = 1` and two
  stabilization points; the radius of the sections is at most the radii of `C`, and the disc of the
  moduli has radius at most `1`.  `P1hyFit.hmain`: the conclusions of step 7 with the index `4`;
* `p1hyDB`: the base retraction; `p1hyG₀`, `p1hyTw`, `p1hySec`: the maps `f′`, `s_A`, `f′ + s_A`;
  `p1hyG₀_modulus`, `p1hyTw_modulus`: they do not depend on `λ`;
* `p1hyTw_plus`, **`p1hyTw_fix`**: `s_A` is of order zero, and `P_a s_A = s_A` in the chart;
* `p1hyG₀_fix`, `p1hyG₀_prop_4_7`, `p1hyG₀_point`, `p1hyG₀_idx`: the hypotheses of
  `GWMemoir.P1Ho2` for `f′`, with the index `6 = 4 + dim_ℝ ℂ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- **The tree chart fits the chart** at a twisted triple point. -/
structure P1hyFit (C : NTChart sphTree2 ntCentre2) (D : P1hgDat) : Prop where
  hL : C.L = p1NLoc
  hs0 : ∀ o, C.A.s0 o = 1
  hs : C.s = 2
  hrR : D.r ≤ ntIdxRad C ntNodeDiscs_centre2
  hrz : D.r ≤ p1bzRad C hL hs0
  ht : D.t ≤ 1

/-- **Step 7 for `f′` with the index `4`** at every smooth point `e`. -/
theorem P1hyFit.hmain {C : NTChart sphTree2 ntCentre2} {D : P1hgDat} (F : P1hyFit C D)
    {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0}
    (he : ∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) :
    NTFinMainOf C ntNodeDiscs_centre2 (ntFillG C ntNodeDiscs_centre2 e) 4 4 2 := by
  have hend : sphTree2.endPt (0, true) ∈ sphTree2.X.nodalPts :=
    (nt_endPt_nodal_iff sphTree2 (0, true)).2 ⟨⟨0, by decide⟩, Or.inl rfl⟩
  have h := nt_mainG (C := C) (hcap := ntNodeDiscs_centre2) F.hL (by rw [F.hs]; norm_num) hend he
  refine h.congr ?_ ?_ ?_ <;> rw [F.hs] <;> rfl

section Fred

variable {C : NTChart sphTree2 ntCentre2} {D : P1hgDat} (F : P1hyFit C D)

local notation "ΦT" => p1bcTFam C
local notation "ET" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)
local notation "OT" => p1hgO C isCutoff_stdCutoff D

include F in
lemma p1hy_ball : ∀ κ ∈ ball D.κ₀ D.t, ‖κ - D.κ₀‖ < 1 := fun κ hκ => by
  rw [← dist_eq_norm]; exact (mem_ball.1 hκ).trans_le F.ht

include F in
lemma p1hy_capBall : NTCapBall C (ntPtdRad C ntNodeDiscs_centre2) := ntCapBall_p1NLoc C F.hL _

/-- **The base retraction of the chart**, the one of the chart without twist. -/
def p1hyDB : P1BgBase (OT) (ΦT) :=
  p1bcTDB C isOpen_ball D.s ntNodeDiscs_centre2 F.hrR (p1hy_ball F)

variable (C) in
/-- **The Cauchy–Riemann section of the untwisted chart**: `(λ, a, η) ↦ f′(a, η)`. -/
def p1hyG₀ : (ET) 0 → (ΦT).X 0 := p1bcTG C ntNodeDiscs_centre2 fun _ => ntcE C

variable (C D) in
/-- **The twist term** `(λ, a, η) ↦ s_A(η)`. -/
def p1hyTw (y : (ET) 0) : (ΦT).X 0 := p1htOp C D.A y.2

variable (C D) in
/-- **The Cauchy–Riemann section of the chart** in the fibre coordinate: `f′ + s_A`. -/
def p1hySec (y : (ET) 0) : (ΦT).X 0 := p1hyG₀ C y + p1hyTw C D y

/-- The untwisted section does not depend on the modulus. -/
theorem p1hyG₀_modulus (μ μ' : ℂ) (a : Fin sphTree2.k → ℂ) (v : (ntEuSc C) 0) :
    p1hyG₀ C ((μ, a), v) = p1hyG₀ C ((μ', a), v) := rfl

/-- The twist term does not depend on the modulus, nor on the gluing parameter. -/
theorem p1hyTw_modulus (q q' : ℂ × (Fin sphTree2.k → ℂ)) (v : (ntEuSc C) 0) :
    p1hyTw C D (q, v) = p1hyTw C D (q', v) := rfl

lemma p1hy_mem_O {x : (ET) 0} (hx : x ∈ OT) :
    ‖x.1.2‖ < ntSpA1 C ∧ ntProj C isCutoff_stdCutoff x.1.2 x.2 = x.2 ∧ ‖x.2‖ < D.r := by
  obtain ⟨⟨-, hO, -⟩, -⟩ := hx
  exact (ntO_mem_iff C isCutoff_stdCutoff).1 hO

lemma p1hyDB_a {y : (ET) 0} (hy : y ∈ (p1hyDB F).r.U) :
    ‖y.1.2‖ < ntSpA1 C ∧ ‖y.1.2‖ < D.s := by
  have h : y.1 ∈ (p1bcTSpl C isOpen_ball D.κ₀ D.s).V := hy.1
  exact h.2

/-- The projection of the family is `ρ_a` over the chart. -/
lemma p1hy_P {q : ℂ × (Fin sphTree2.k → ℂ)} (h : ‖q.2‖ ≤ ntSpA1 C) :
    (ΦT).P q = p1b3Rho C q.2 :=
  p1bcFam_P ℂ (p1b3Fam C) (ntSpA1_pos C) (p1bc_ntSpA1_lt_ntA0 C) one_pos h

/-- **The twist term is `C^∞` into the next level.** -/
theorem p1hyTw_lvl : P1hoLvl univ (p1hyTw C D) :=
  (p1htOp_lvl C D.A).comp_op
    ((ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))).prodSndOp (ntEuSc C)) (ScOperator.id _)

theorem p1hyTw_plus : P1hoPlus (p1hyDB F).r.U (p1hyTw C D) := by
  refine P1hoLvl.plus (p1hyDB F).isOpen fun m => ?_
  obtain ⟨S, hS, hSb⟩ := p1hyTw_lvl (C := C) (D := D) m
  exact ⟨S, hS.mono fun _ _ => mem_univ _, fun x _ => hSb x (mem_univ _)⟩

variable (hO : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)

include hO in
/-- **`P_a s_A = s_A` over the chart**: the necks are longer than the part on which `A` varies. -/
theorem p1hyTw_fix : ∀ y ∈ (p1hyDB F).r.U,
    (ΦT).P y.1 0 (p1hyTw C D y) = p1hyTw C D y := fun y hy => by
  obtain ⟨κ, e, ε, hR⟩ := hO
  obtain ⟨h1, h2⟩ := p1hyDB_a F hy
  rw [p1hy_P h1.le]
  exact p1htOp_rho C hR.flat y.1.2
    (fun j hj => hR.thin _ hj ((norm_le_pi_norm _ j).trans_lt h2)) _

include F in
/-- The untwisted section lies in the fibres. -/
theorem p1hyG₀_fix : ∀ x ∈ OT, (ΦT).P x.1 0 (p1hyG₀ C x) = p1hyG₀ C x :=
  p1bcT_hgK C isOpen_ball D.s ntNodeDiscs_centre2 F.hrR (p1hy_capBall F)
    (ntDeNear_ntcE C (ntCentreUp_two C) 1)

/-- Proposition 4.7 for the untwisted section on the domain of the base retraction. -/
theorem p1hyG₀_prop_4_7 : Prop_4_7 (p1hyDB F).r.U (p1hyG₀ C) :=
  p1bcT_prop_4_7 C isOpen_ball (mem_ball_self D.tpos) D.s ntNodeDiscs_centre2 F.hrR (p1hy_ball F)
    (F.hmain fun _ => ntcE_smooth C)

/-- `P1BgPoint` for the untwisted section at every smooth point. -/
theorem p1hyG₀_point : ∀ y ∈ OT, y ∈ (ET).smooth → P1BgPoint (p1hyDB F) (p1hyG₀ C) y :=
  p1bcT_point C isOpen_ball (mem_ball_self D.tpos) D.s ntNodeDiscs_centre2 F.hrR (p1hy_ball F)
    (p1hy_capBall F) (ntDeNear_ntcE C (ntCentreUp_two C) 1) (fun _ => ntcE_smooth C)
    (F.hmain fun _ => ntcE_smooth C)

/-- The linearizations of the translates of the untwisted section have index `6`. -/
theorem p1hyG₀_idx : ∀ y ∈ OT, y ∈ (ET).smooth →
    (scDeriv ((fun v => v + y) ⁻¹' (p1hyDB F).r.U) (fun v => p1hyG₀ C (v + y)) 0).IsFredholm ∧
      fredholmIndex (scDeriv ((fun v => v + y) ⁻¹' (p1hyDB F).r.U)
        (fun v => p1hyG₀ C (v + y)) 0) = 6 :=
  p1bcT_idx C isOpen_ball (mem_ball_self D.tpos) D.s ntNodeDiscs_centre2 F.hrR (p1hy_ball F)
    (F.hmain fun _ => ntcE_smooth C)

include F hO in
/-- **The section lies in the fibres.** -/
theorem p1hySec_fix : ∀ x ∈ OT, (ΦT).P x.1 0 (p1hySec C D x) = p1hySec C D x :=
  p1ho_hgK (p1hyDB F) (p1hyG₀_fix F) (p1hyTw_fix F hO)

end Fred

end GWMemoir
