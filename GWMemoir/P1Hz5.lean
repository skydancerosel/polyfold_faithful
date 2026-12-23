import GWMemoir.P1Hz4
import GWMemoir.P1BunC3
import GWMemoir.P1BunW11B
import GWMemoir.P1Hh8

/-!
# The Cauchy–Riemann section of a chart at a twisted centre on the chain in the fibre coordinate

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 and 1.12
(pp. 8–9), Proposition 4.7, Proposition 4.25 and Theorem 4.6, for the charts `p1hhUnif` of
`GWMemoir.P1Hh6`, with two gluing parameters `(a₁, a₂)`.

The fibre over `((a₁, a₂), η)` is `P_a(F₀)`, as for the chart without twist, and a vector represents
a form along the twisted map after `dM_{A(y)}`.  In this coordinate the Cauchy–Riemann section is
`g + s_A`, `g` the section of the chart without twist and `s_A` the term of `GWMemoir.P1Hz2`.

* `P1hzFit`: the tree chart and the radius fit the constructions of the fibre;
  **`p1hz_exists_fit`**: they do for all small radii;
* `p1hzDB`, `p1hzG₀`, `p1hzTw`, `p1hzSec`: the base retraction, `g`, `s_A` and `g + s_A`;
* `p1hzTw_plus`, **`p1hzTw_fix`**: `s_A` is of order zero, and `P_a s_A = s_A` in the chart;
* `p1hzG₀_prop_4_7`, `p1hzG₀_point`, `p1hzG₀_idx`: the hypotheses of `GWMemoir.P1Ho2` for `g`, with
  the index `6`;
* **`p1hz_exists_all`**: at every twisted centre of the class `[ℙ¹]` there is a chart which fits.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- **The tree chart `C` fits the chart of radius `r`** at a twisted centre on the chain: necks
`s₀ = 1`, local addition `p1NLoc`, two stabilization points, and `r` at most the radii of `C`. -/
structure P1hzFit (C : NTChart chain3 ntCentre3) (r : ℝ) : Prop where
  h1 : ∀ j, C.A.s0 j = 1
  hL : C.L = p1NLoc
  hs : C.s = 2
  hrR : r ≤ ntIdxRad C ntNodeDiscs_centre3
  hrz : r ≤ p1bwRad C ntNodeDiscs_centre3 (ntCapBall_p1NLoc C hL _)
  hr7 : r ≤ p1bw12R7 C

/-- **The conditions hold for all small radii.** -/
theorem p1hz_exists_fit (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1)
    (hL : C.L = p1NLoc) (hs : C.s = 2) : ∃ r₀ > 0, ∀ r ≤ r₀, P1hzFit C r :=
  ⟨min (ntIdxRad C ntNodeDiscs_centre3)
      (min (p1bwRad C ntNodeDiscs_centre3 (ntCapBall_p1NLoc C hL _)) (p1bw12R7 C)),
    lt_min (ntIdxRad_pos C _) (lt_min (p1bwRad_pos _ _ _) (p1bw12R7_pos C)), fun _ hr =>
    ⟨h1, hL, hs, hr.trans (min_le_left _ _),
      hr.trans ((min_le_right _ _).trans (min_le_left _ _)),
      hr.trans ((min_le_right _ _).trans (min_le_right _ _))⟩⟩

/-- **Step 7 for `f′` with the index `6`** at every smooth point `e`. -/
theorem P1hzFit.hmain {C : NTChart chain3 ntCentre3} {r : ℝ} (F : P1hzFit C r)
    {e : Fin chain3.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0}
    (he : ∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) :
    NTFinMainOf C ntNodeDiscs_centre3 (ntFillG C ntNodeDiscs_centre3 e) 6 6 2 := by
  have hend : chain3.endPt (0, true) ∈ chain3.X.nodalPts :=
    (nt_endPt_nodal_iff chain3 (0, true)).2 ⟨⟨0, by decide⟩, Or.inl rfl⟩
  have h := nt_mainG (C := C) (hcap := ntNodeDiscs_centre3) F.hL (by rw [F.hs]; norm_num) hend he
  refine h.congr ?_ ?_ ?_ <;> rw [F.hs] <;> rfl

section Res

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} {Φ : P1FibFam V}

/-- The linearization at a translate does not change on the smaller domain. -/
lemma p1hz_scDeriv_res (DB : P1BgBase O Φ) (s : ℝ) {g : (parDom V W) 0 → Φ.X 0}
    (hg : IsScSmooth DB.r.U g) {y : (parDom V W) 0} (hy : y ∈ (p1gb6Res DB s).r.U)
    (hys : y ∈ (parDom V W).smooth) :
    scDeriv ((fun v => v + y) ⁻¹' (p1gb6Res DB s).r.U) (fun v => g (v + y)) 0 =
      scDeriv ((fun v => v + y) ⁻¹' DB.r.U) (fun v => g (v + y)) 0 := by
  have hsub : (fun v => v + y) ⁻¹' (p1gb6Res DB s).r.U ⊆ (fun v => v + y) ⁻¹' DB.r.U :=
    fun v hv => p1gb6_res_U_sub DB s hv
  have hU' : IsOpen ((fun v => v + y) ⁻¹' (p1gb6Res DB s).r.U) :=
    (p1gb6Res DB s).isOpen.preimage (continuous_id.add continuous_const)
  refine scDeriv_eqOn_of_subset (relOpen_of_isOpen hU').isScDomain hsub
    (p1b4_isScSmooth_transl DB.isOpen hys hg).isSc1 ?_
  rw [ScBanach.mem_lvlSet, map_zero]
  change 0 + y ∈ (p1gb6Res DB s).r.U
  rw [zero_add]; exact hy

end Res

section Fred

variable {C : NTChart chain3 ntCentre3} {D : P1hhDat} (F : P1hzFit C D.r)

local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam C)
local notation "EC" => parDom (ℂ × ℂ) (ntEuSc C)
local notation "OC" => p1hhO C isCutoff_stdCutoff D

/-- The base retraction of the chart without twist. -/
abbrev p1hzDB0 : P1BgBase (p1cuO C isCutoff_stdCutoff D.r) (ΦC) :=
  p1bcCDB C ntNodeDiscs_centre3 F.hrR

/-- **The base retraction of the chart**, on the part `|a₁|, |a₂| < s`. -/
def p1hzDB : P1BgBase (OC) (ΦC) := p1gb6Res (p1hzDB0 F) D.s

variable (C) in
/-- **The Cauchy–Riemann section of the untwisted chart**: `((a₁, a₂), η) ↦ f′(a, η)`. -/
def p1hzG₀ : (EC) 0 → (ΦC).X 0 := p1bcCG C ntNodeDiscs_centre3 fun _ => ntcE C

/-- **The twist term** `((a₁, a₂), η) ↦ s_A(η)`. -/
def p1hzTw (y : (EC) 0) : (ΦC).X 0 := p1hzOp D.A C F.h1 y.2

/-- **The Cauchy–Riemann section of the chart** in the fibre coordinate: `g + s_A`. -/
def p1hzSec (y : (EC) 0) : (ΦC).X 0 := p1hzG₀ C y + p1hzTw F y

include F in
lemma p1hz_capBall : NTCapBall C (ntPtdRad C ntNodeDiscs_centre3) := ntCapBall_p1NLoc C F.hL _

lemma p1hzDB_a {y : (EC) 0} (hy : y ∈ (p1hzDB F).r.U) : ‖y.1‖ < D.s := hy.2

/-- **The twist term is `C^∞` into the next level.** -/
theorem p1hzTw_lvl : P1hoLvl univ (p1hzTw F) :=
  (p1hzOp_lvl D.A C F.h1).comp_op ((ScBanach.const (ℂ × ℂ)).prodSndOp (ntEuSc C)) (ScOperator.id _)

theorem p1hzTw_plus : P1hoPlus (p1hzDB F).r.U (p1hzTw F) := by
  refine P1hoLvl.plus (p1hzDB F).isOpen fun m => ?_
  obtain ⟨S, hS, hSb⟩ := p1hzTw_lvl F m
  exact ⟨S, hS.mono fun _ _ => mem_univ _, fun x _ => hSb x (mem_univ _)⟩

/-- The gluing parameters at the two nodes. -/
lemma p1hz_thin {q : ℂ × ℂ} (hq : ‖q‖ < D.s) {s₁ : ℝ}
    (h : ∀ a : ℂ, a ≠ 0 → ‖a‖ < D.s → s₁ + 1 ≤ glLength a / 2) (j : Fin chain3.k)
    (hj : p1bcℓ q j ≠ 0) : s₁ + 1 ≤ glLength (p1bcℓ q j) / 2 :=
  h _ hj ((norm_le_pi_norm (p1bcℓ q) j).trans_lt (by rw [p1bcℓ_norm]; exact hq))

variable (hO : P1hhOK C D)

include hO in
/-- **`P_a s_A = s_A` over the chart**: the necks are longer than the part on which `A` varies. -/
theorem p1hzTw_fix : ∀ y ∈ (p1hzDB F).r.U,
    (ΦC).P y.1 0 (p1hzTw F y) = p1hzTw F y := fun y hy => by
  obtain ⟨κ, e, ε, hR⟩ := hO
  exact p1hzOp_rho C F.h1 hR.flat (p1bcℓ y.1) (p1hz_thin (p1hzDB_a F hy) hR.thin) _

include F in
/-- The untwisted section lies in the fibres. -/
theorem p1hzG₀_fix : ∀ x ∈ OC, (ΦC).P x.1 0 (p1hzG₀ C x) = p1hzG₀ C x := fun x hx =>
  p1bcC_hgK C ntNodeDiscs_centre3 F.hrR (p1hz_capBall F)
    (ntDeNear_ntcE C (ntCentreUp_three C) 1) x hx.1

lemma p1hzG₀_prop_4_7' : Prop_4_7 (p1hzDB0 F).r.U (p1hzG₀ C) :=
  p1bcC_prop_4_7 C ntNodeDiscs_centre3 F.hrR (F.hmain fun _ => ntcE_smooth C)

/-- Proposition 4.7 for the untwisted section on the domain of the base retraction. -/
theorem p1hzG₀_prop_4_7 : Prop_4_7 (p1hzDB F).r.U (p1hzG₀ C) :=
  p1gb6_prop_4_7_res (DB := p1hzDB0 F) (p1hzG₀_prop_4_7' F)

/-- `P1BgPoint` for the untwisted section at every smooth point. -/
theorem p1hzG₀_point : ∀ y ∈ OC, y ∈ (EC).smooth → P1BgPoint (p1hzDB F) (p1hzG₀ C) y :=
  fun y hy hys => p1gb6_point_res (DB := p1hzDB0 F) (p1hzG₀_prop_4_7' F).1 hys
    (p1bg_mem_O_U (p1hzDB F) hy)
    (p1bcC_point C ntNodeDiscs_centre3 F.hrR (p1hz_capBall F)
      (ntDeNear_ntcE C (ntCentreUp_three C) 1) (fun _ => ntcE_smooth C)
      (F.hmain fun _ => ntcE_smooth C) y hy.1 hys)

/-- The linearizations of the translates of the untwisted section have index `6`. -/
theorem p1hzG₀_idx : ∀ y ∈ OC, y ∈ (EC).smooth →
    (scDeriv ((fun v => v + y) ⁻¹' (p1hzDB F).r.U) (fun v => p1hzG₀ C (v + y)) 0).IsFredholm ∧
      fredholmIndex (scDeriv ((fun v => v + y) ⁻¹' (p1hzDB F).r.U)
        (fun v => p1hzG₀ C (v + y)) 0) = 6 := fun y hy hys => by
  have e := p1hz_scDeriv_res (p1hzDB0 F) D.s (p1hzG₀_prop_4_7' F).1
    (p1bg_mem_O_U (p1hzDB F) hy) hys
  have h := p1bcC_idx C ntNodeDiscs_centre3 F.hrR (F.hmain fun _ => ntcE_smooth C) y hy.1 hys
  change (scDeriv ((fun v => v + y) ⁻¹' (p1gb6Res (p1hzDB0 F) D.s).r.U)
    (fun v => p1hzG₀ C (v + y)) 0).IsFredholm ∧ fredholmIndex (scDeriv
      ((fun v => v + y) ⁻¹' (p1gb6Res (p1hzDB0 F) D.s).r.U) (fun v => p1hzG₀ C (v + y)) 0) = 6
  rw [e]
  exact h

include hO in
/-- **The section lies in the fibres.** -/
theorem p1hzSec_fix : ∀ x ∈ OC, (ΦC).P x.1 0 (p1hzSec F x) = p1hzSec F x :=
  p1ho_hgK (p1hzDB F) (p1hzG₀_fix F) (p1hzTw_fix F hO)

end Fred

/-! ## Witness -/

/-- **A tree chart on the chain with a fitting chart at every twisted centre**: one tree chart with
the weights `nodeWeights` serves all centres of the class `[ℙ¹]`, the conditions on the radii and
the fit hold together, and the two radii can be taken below any `t > 0`. -/
theorem p1hz_exists_all : ∃ C : NTChart chain3 ntCentre3, (∀ j, C.A.s0 j = 1) ∧ C.L = p1NLoc ∧
    C.δ = nodeWeights ∧ C.s = 2 ∧ ∀ (A : P1hdTw chain3.X), P1hhCls A →
      ∀ (lab : Equiv.Perm (Fin 3)) (t : ℝ), 0 < t →
        ∃ (D : P1hhDat) (f : (chain3Dom lab).Iso (chain3Dom lab)), P1hhOK C D ∧ P1hzFit C D.r ∧
          D.lab = lab ∧ D.r ≤ t ∧ D.s ≤ t ∧ ∀ y : chain3.X.S, p1hhV D.A y = p1hhV A (f.φ y) := by
  obtain ⟨C, h1, -, hL, -, hδ, e, hσ⟩ := p1corner_chart
  obtain ⟨r₀, hr₀, hF⟩ := p1hz_exists_fit C h1 hL e
  refine ⟨C, h1, hL, hδ, e, fun A hA lab t ht => ?_⟩
  obtain ⟨D, f, hD, hl, hr, hs, hV⟩ :=
    p1hh_exists_chart_at hL (p1corner_stab e hσ) A hA lab (lt_min hr₀ ht)
  exact ⟨D, f, hD, hF D.r (hr.trans (min_le_left _ _)), hl, hr.trans (min_le_right _ _),
    hs.trans (min_le_right _ _), hV⟩

end GWMemoir
