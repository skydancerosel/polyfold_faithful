import GWMemoir.P1BunW1

/-!
# The zeros of the Cauchy–Riemann section on the corner charts `C_{s,j}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116),
Propositions 4.7, 4.23 (pp. 102–118) and Theorem 1.12 (p. 9: the section `∂̄_J` vanishes exactly
at the holomorphic objects), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the corner charts `C_{s,j}` of the family
`P1GData2`.

The corner chart lives on `O_C ⊂ (ℂ × ℂ) ⊕ E_c`, `C = D.CC` a tree chart on the chain `chain3`
of three spheres, with the gluing parameters `(a₁, a₂)`; the section `p1bcCg` is the filled
section `f′ = ntFillG C hcap e` of the tree chart at `(![a₁, a₂], η)` (`GWMemoir.P1BunC3`).  The
object over `(a₁, a₂)` is of type `00`, `10`, `01` or `11` (`GWMemoir.p1CObj`).

## Over `a₁ = a₂ = 0`

The object is `M_κ ∘ exp_c(η)` on the nodal domain `chain3`, and the section is `ntN C hcap η`
(`GWMemoir.ntFillG_zero`); the two directions follow from those on any tree chart
(`GWMemoir.p1bw_ntN_zero_of_dbar`, `GWMemoir.p1bw_dbar_of_ntN_zero`) for `‖η‖ < p1bwRad D.CC`:

* **`p1bwC_hz0_zero`**, **`p1bwC_hz1_zero`**.

## A zero is a smooth point

* **`p1bwC_smooth_of_zero`**: the section is sc-Fredholm (`GWMemoir.p1bcC_fredholm`), so a zero
  is a smooth point.

## Over `(a₁, a₂) ≠ 0`

The identification of the zeros with the holomorphic glued maps of types `10`, `01`, `11` needs
the analysis of the glued maps at the two necks of `chain3` (the analogue of
`GWMemoir.p1bz_zero_iff_regO` and `GWMemoir.p1bz6_fillG_zero` on `sphTree2`); it is named here:

* `P1BWCGlued CF In h322`: over `(a₁, a₂) ≠ 0`, a holomorphic object is a zero of `p1bcCg`, and
  at the smooth points a zero of `p1bcCg` has a holomorphic object;
* **`p1bwC_zeros`**: `P1GBCZeros` from `rC s j ≤ p1bwRad D.CC` and `P1BWCGlued`;
  `p1bwC_holSmooth`: under `P1BWCGlued` the holomorphic objects over `(a₁, a₂) ≠ 0` are smooth
  points; `p1bwC_glued_nil`: `P1BWCGlued` holds when there is no corner chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

section C

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (CF : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

set_option hygiene false in
local notation "EC" => ntEuSc D.CC

/-- The object of `C_{s,j}` at `x` (`GWMemoir.p1CornerUnif_obj`) is holomorphic iff the object
with the stabilization points kept is. -/
lemma p1bwC_obj_dbar (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0 ↔
      (p1CObj (D.hRC s j) isCutoff_stdCutoff (p1cuPt x.down)).dbar jStd = 0 := Iff.rfl

/-- **The object over `a₁ = a₂ = 0`**: it is holomorphic iff `M_κ ∘ exp_c(η)` is. -/
theorem p1bwC_obj_dbar_zero (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O)
    (h₁ : x.down.1.1.1 = 0) (h₂ : x.down.1.1.2 = 0) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0 ↔
      chain3.X.dbar jStd ((p1MobAut (D.κC s j)).φ ∘
        ntExp ntCentre3 D.CC.L (ntKEta D.CC x.down.1.2)) = 0 := by
  rw [p1bwC_obj_dbar, p1CObj_of_00 _ _ _ h₁ h₂]
  exact Iff.rfl

/-- **The continuity of `∂̄` of the object over `a₁ = a₂ = 0`** is that of
`∂̄(M_κ ∘ exp_c(η))`. -/
theorem p1bwC_isContForm_zero (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O)
    (h₁ : x.down.1.1.1 = 0) (h₂ : x.down.1.1.2 = 0)
    (hc : IsContForm ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).u
      (((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd)) :
    IsContForm (X := chain3.X) ((p1MobAut (D.κC s j)).φ ∘
        ntExp ntCentre3 D.CC.L (ntKEta D.CC x.down.1.2))
      (chain3.X.dbar jStd ((p1MobAut (D.κC s j)).φ ∘
        ntExp ntCentre3 D.CC.L (ntKEta D.CC x.down.1.2))) := by
  have hc' : IsContForm (X := (p1CObj (D.hRC s j) isCutoff_stdCutoff (p1cuPt x.down)).dom)
      (p1CObj (D.hRC s j) isCutoff_stdCutoff (p1cuPt x.down)).u
      ((p1CObj (D.hRC s j) isCutoff_stdCutoff (p1cuPt x.down)).dbar jStd) := hc
  rw [p1CObj_of_00 _ _ _ h₁ h₂] at hc'
  exact hc'

lemma p1bwC_g_iff (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O) :
    p1bcCg CF In h322 s j x = 0 ↔
      ntFillG D.CC ntNodeDiscs_centre3 (fun _ => ntcE D.CC) (p1bcCL D.CC 0 x.down.1) = 0 := by
  constructor
  · intro h; exact congrArg ULift.down (congrArg Subtype.val h)
  · intro h; exact Subtype.ext (ULift.ext _ _ h)

omit CF in
lemma p1bwC_L_zero (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O)
    (h : x.down.1.1 = 0) :
    p1bcCL D.CC 0 x.down.1 = ((0 : Fin chain3.k → ℂ), x.down.1.2) := by
  rw [p1gtPar_apply, h, map_zero]
  rfl

omit CF in
/-- `‖η‖ < rC s j` at the points of `C_{s,j}`. -/
lemma p1bwC_norm_lt (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O) :
    ‖x.down.1.2‖ < D.rC s j :=
  (p1cuO_mem_iff D.CC isCutoff_stdCutoff).1 x.down.2 |>.2.2.1

/-- **A zero of `p1bcCg` is a zero of the section of the strong bundle of `C_{s,j}`.** -/
theorem p1bwC_isZeroAt (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O)
    (h : p1bcCg CF In h322 s j x = 0) :
    IsZeroAt (p1bcCB CF In h322 s j).p
      (fun z => (p1bcCB CF In h322 s j).lift z (p1bcCg CF In h322 s j z)) x := by
  unfold IsZeroAt
  rw [p1bcC_sec_eq]
  have h0 : p1bcCGj (D := D) x.down.1 = 0 := congrArg ULift.down (congrArg Subtype.val h)
  apply ULift.ext
  apply Subtype.ext
  refine Prod.ext rfl ?_
  exact h0

/-- **A zero of `p1bcCg` is a smooth point** of `(ℂ × ℂ) ⊕ E_c` (the section is sc-Fredholm,
hence regularizing). -/
theorem p1bwC_smooth_of_zero (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O)
    (h : p1bcCg CF In h322 s j x = 0) :
    x.down.1 ∈ (parDom (ℂ × ℂ) (EC)).smooth := by
  have hx := (p1bcC_fredholm CF In h322 s j).1.mem_smoothSet_of_isZeroAt
    (p1bwC_isZeroAt CF In h322 s j x h)
  have hc := (saUPolyR (p1cu_isScRetract D.CC isCutoff_stdCutoff (D.rC s j))
    (p1cuO0 D.CC isCutoff_stdCutoff (D.hRC s j).pos)).isChart_of_mem (mem_singleton _)
  exact (MPolyfold.mem_smoothSet_iff hc (mem_univ _)).1 hx

/-- **At a zero of `p1bcCg` the section `η` is a smooth point of `E_c`.** -/
theorem p1bwC_eta_smooth_of_zero (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O)
    (h : p1bcCg CF In h322 s j x = 0) : x.down.1.2 ∈ (EC).smooth := by
  have hx : x.down.1 ∈ (parDom (ℂ × ℂ) (EC)).smoothLvl 0 := p1bwC_smooth_of_zero CF In h322 s j x h
  rw [ScBanach.prod_smoothLvl] at hx
  exact hx.2

omit In h322 in
/-- **The radius over `a₁ = a₂ = 0`** on the corner chart `D.CC` (`GWMemoir.p1bwRad`). -/
abbrev p1bwCRad (D : P1GData2 nN nT nC) : ℝ :=
  p1bwRad D.CC ntNodeDiscs_centre3 p1bcC_capBall

/-- **The first direction over `a₁ = a₂ = 0`**: on the points of `C_{s,j}` with `a₁ = a₂ = 0`
and `‖η‖ < p1bwRad D.CC` (no smoothness of `η`), a holomorphic object is a zero of
`p1bcCg`. -/
theorem p1bwC_hz0_zero (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O)
    (h0 : x.down.1.1 = 0) (hr : ‖x.down.1.2‖ < p1bwCRad D)
    (h : ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0) :
    p1bcCg CF In h322 s j x = 0 := by
  rw [p1bwC_obj_dbar_zero In h322 s j x (congrArg Prod.fst h0) (congrArg Prod.snd h0)] at h
  obtain ⟨H, -⟩ := p1bwRad_spec D.CC ntNodeDiscs_centre3 p1bcC_capBall hr
  have hN := p1bw_ntN_zero_of_dbar D.CC ntNodeDiscs_centre3 H _ h
  rw [p1bwC_g_iff, p1bwC_L_zero In h322 s j x h0, ntFillG_zero]
  exact hN

/-- **The second direction over `a₁ = a₂ = 0`**: on the points of `C_{s,j}` with
`a₁ = a₂ = 0` and `‖η‖ < p1bwRad D.CC` (no smoothness of `η`), at a zero of `p1bcCg` whose
object has a continuous `∂̄`, the object is holomorphic. -/
theorem p1bwC_hz1_zero (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O)
    (h0 : x.down.1.1 = 0) (hr : ‖x.down.1.2‖ < p1bwCRad D) (h : p1bcCg CF In h322 s j x = 0)
    (hc : IsContForm ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).u
      (((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd)) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0 := by
  obtain ⟨H, hsm⟩ := p1bwRad_spec D.CC ntNodeDiscs_centre3 p1bcC_capBall hr
  have hN : ntN D.CC ntNodeDiscs_centre3 x.down.1.2 = 0 := by
    have h' := (p1bwC_g_iff CF In h322 s j x).1 h
    rw [p1bwC_L_zero In h322 s j x h0, ntFillG_zero] at h'
    exact h'
  rw [p1bwC_obj_dbar_zero In h322 s j x (congrArg Prod.fst h0) (congrArg Prod.snd h0)]
  exact p1bw_dbar_of_ntN_zero D.CC ntNodeDiscs_centre3 H hsm _ hN
    (p1bwC_isContForm_zero In h322 s j x (congrArg Prod.fst h0) (congrArg Prod.snd h0) hc)

/-- **The zeros over `(a₁, a₂) ≠ 0`** on the corner charts (the glued maps of types `10`, `01`,
`11`): a holomorphic object is a zero of `p1bcCg`, and at a smooth point a zero of `p1bcCg`
has a holomorphic object. -/
def P1BWCGlued : Prop :=
  ∀ (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O), x.down.1.1 ≠ 0 →
    (((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0 →
        p1bcCg CF In h322 s j x = 0) ∧
      (x.down.1.2 ∈ (EC).smooth → p1bcCg CF In h322 s j x = 0 →
        ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0)

variable {CF} in
/-- **The holomorphic objects over `(a₁, a₂) ≠ 0` are smooth points** (the statement of
`GWMemoir.P1BZHolSmooth` for `C_{s,j}`), under `P1BWCGlued`. -/
theorem p1bwC_holSmooth (hgl : P1BWCGlued CF In h322) (s : Fin 3) (j : Fin nC)
    (x : (p1gbΨ D In h322 (.C s j)).O) (ha0 : x.down.1.1 ≠ 0)
    (h : ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0) :
    x.down.1.2 ∈ (EC).smooth :=
  p1bwC_eta_smooth_of_zero CF In h322 s j x ((hgl s j x ha0).1 h)

variable {CF} in
/-- **The zeros on the corner charts**: for radii `rC s j ≤ p1bwRad D.CC` and under
`P1BWCGlued`, the fields `hz0C`, `hz1C` of `P1GBNodalTC` hold for `p1bcCg` on every
`C_{s,j}`. -/
theorem p1bwC_zeros (hrC : ∀ s j, D.rC s j ≤ p1bwCRad D) (hgl : P1BWCGlued CF In h322) :
    P1GBCZeros CF In h322 := fun s j x => by
  have hr := (p1bwC_norm_lt In h322 s j x).trans_le (hrC s j)
  by_cases h0 : x.down.1.1 = 0
  · exact ⟨p1bwC_hz0_zero CF In h322 s j x h0 hr,
      fun h hc => p1bwC_hz1_zero CF In h322 s j x h0 hr h hc⟩
  · exact ⟨(hgl s j x h0).1, fun h _ =>
      (hgl s j x h0).2 (p1bwC_eta_smooth_of_zero CF In h322 s j x h) h⟩

end C

/-- **`P1BWCGlued` holds when there is no corner chart.** -/
theorem p1bwC_glued_nil {nN nT : ℕ} {D : P1GData2 nN nT 0} (CF : P1GBCFit D)
    (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) :
    P1BWCGlued CF In h322 :=
  fun _ j => j.elim0

end GWMemoir
