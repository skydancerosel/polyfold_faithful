import GWMemoir.P1BunC4
import GWMemoir.P1BunZ6

/-!
# The zeros of the Cauchy–Riemann section on the charts `T_j` at `D₁₂₃`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116),
Propositions 4.7, 4.23 (pp. 102–118) and Theorem 1.12 (p. 9: the section `∂̄_J` vanishes exactly
at the holomorphic objects), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the charts `T_j` of the family
`P1GData2`.

The chart `T_j` lives on `O_T ⊂ (ℂ × ℂ^1) ⊕ E_c`, `C = D.CT` a tree chart on `sphTree2`; the
parameter `λ` does not enter the object's map, and the section `p1bcTg` is the filled section
`f′ = ntFillG C hcap e` of the tree chart composed with the projection `(λ, a, η) ↦ (a, η)`
(`GWMemoir.P1BunC2`).  So the zeros reduce to those of the tree chart, as for the ghost-bubble
charts `N_{s,j}` (`GWMemoir.P1BunZ1`, `GWMemoir.P1BunZ4`, `GWMemoir.P1BunZ6`), with `D.CT` in
place of the fitting tree chart and with no transport `ι`.

## Over `a = 0`, on any tree chart

* `p1bw_ntN_zero_of_dbar`, `p1bw_dbar_of_ntN_zero`: for a tree chart `C` on any tree, a point `y`
  of `E_c` with `NTZeroHypO` and `P1nzSmall`, and a holomorphic automorphism `Φ` of `S²`, the map
  `Φ ∘ exp_c(η_y)` of the nodal domain is holomorphic iff `ntN C hcap y = 0` (the second
  direction for a continuous `∂̄`);
* `p1bwRad`: a radius on a tree chart (any tree) with `NTCapBall` below which `NTZeroHypO` and
  `P1nzSmall` hold.

## The charts `T_j`

* `p1bw_kEta`: the section `η` of `E_{u₀}` of the object is the section `ntKEta C η` of the tree
  chart; `p1bwT_obj_dbar_zero`, `p1bwT_obj_dbar_ne`: the object over `a = 0` and over `a ≠ 0`;
* **`p1bwT_smooth_of_zero`**: a zero of `p1bcTg` is a smooth point (the section is sc-Fredholm,
  `GWMemoir.p1bcT_fredholm`);
* **`p1bwT_hz0_zero`**, **`p1bwT_hz1_zero`**: the two directions over `a = 0`, for
  `‖η‖ < p1bzRad D.CT` (no smoothness of `η`);
* **`p1bwT_zero_iff_ne`**: over `a ≠ 0` at the smooth points, `p1bcTg` vanishes iff the object is
  holomorphic (`GWMemoir.p1bz_zero_iff_regO` on `D.CT`);
* **`p1bwT_g_zero`**: over `a ≠ 0`, a holomorphic object is a zero of `p1bcTg`, with no
  smoothness of `η` (`GWMemoir.p1bz6_fillG_zero` on `D.CT`, with the `C¹` regularity
  `GWMemoir.p1bz6_regD`); `p1bwT_holSmooth`: such a point is a smooth point;
* **`p1bwT_zeros`**: `P1GBTZeros` for radii `rT j ≤ p1bzRad D.CT`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Over `a = 0`, on any tree chart -/

section Gen

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

/-- **A holomorphic map `Φ ∘ exp_c(η_y)` gives `ntN C hcap y = 0`**, under `NTZeroHypO`. -/
theorem p1bw_ntN_zero_of_dbar {y : (ntEuSc C) 0} (H : NTZeroHypO C hcap y) (Φ : HolAutS2)
    (h : T.X.dbar jStd (Φ.φ ∘ ntExp c C.L (ntKEta C y)) = 0) : ntN C hcap y = 0 := by
  have h1 : T.X.dbar jStd (ntExp c C.L (ntKEta C y)) = 0 :=
    funext fun y' => (p1nc_dbar_aut_eq_zero_iff T.X Φ _ y').1 (congrFun h y')
  have hsec : ntSecF c C.L (ntKEta C y) = 0 := (ntbg_secF_zero_iff C.L _ H.unit).2 h1
  have hrep := H.rep
  rw [hsec] at hrep
  exact Subtype.ext (hrep.unique isFormRep_zero)

/-- **`ntN C hcap y = 0` gives a holomorphic map `Φ ∘ exp_c(η_y)`** when its `∂̄` is continuous,
under `NTZeroHypO` and `P1nzSmall`: off the nodal points by `GWMemoir.g5_eq_zero_of_far`, at the
nodal points by continuity along the necks. -/
theorem p1bw_dbar_of_ntN_zero {y : (ntEuSc C) 0} (H : NTZeroHypO C hcap y)
    (hsm : P1nzSmall C.L C.ntAtlas (ntKEta C y)) (Φ : HolAutS2) (hN : ntN C hcap y = 0)
    (hc : IsContForm (Φ.φ ∘ ntExp c C.L (ntKEta C y))
      (T.X.dbar jStd (Φ.φ ∘ ntExp c C.L (ntKEta C y)))) :
    T.X.dbar jStd (Φ.φ ∘ ntExp c C.L (ntKEta C y)) = 0 := by
  have hrep := H.rep
  rw [hN] at hrep
  have hf : ∀ σ : ℝ, _ := fun σ => g5_eq_zero_of_far C H.unit H.c1 hrep (ntFi_isFar_zero σ)
  set u := Φ.φ ∘ ntExp c C.L (ntKEta C y) with hu
  have hz : ∀ y' : T.X.S, T.X.dbar jStd (ntExp c C.L (ntKEta C y)) y' = 0 →
      T.X.dbar jStd u y' = 0 := fun y' h' =>
    (p1nc_dbar_aut_eq_zero_iff T.X Φ _ y').2 h'
  have hcont : Continuous u := by
    have h1 : Continuous fun y' => id (ntExp c C.L (ntKEta C y) y') :=
      ntoc_continuous C C.L (M := id) contMDiff_id (ntKEta_spec C y).1 hsm
    exact Φ.smooth_φ.continuous.comp h1
  have hZ := nodeFib_isClosed_zero hcont hc
  funext y'
  rcases C.A.cover y' with ⟨i, p, hp, rfl⟩ | ⟨o, rfl | ⟨p, hp, rfl⟩⟩
  · exact hz _ ((hf 0).1 i p hp)
  · have hU : closure (T.X.polar (C.A.hol o) '' Ici (C.A.s0 o + 1) ×ˢ {1 / 2}) ⊆
        {y' | T.X.dbar jStd u y' = 0} := closure_minimal (by
      rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
      exact hz _ ((hf (q.1 + 1)).2 o q hq (by linarith))) hZ
    refine hU (mem_closure_of_tendsto (f := fun t : ℝ => T.X.polar (C.A.hol o) (t, 1 / 2))
      (b := atTop) ?_ ?_)
    · have ht : Tendsto (fun t : ℝ => (C.A.hol o).symm (expPolar (t, 1 / 2))) atTop
          (𝓝 ((C.A.hol o).symm 0)) :=
        ((C.hG.smooth_symm o).continuous.tendsto 0).comp nodeFib_tendsto_expPolar
      rw [nodeFib_polar_symm_zero (A := C.A) o] at ht
      exact ht
    · filter_upwards [eventually_ge_atTop (C.A.s0 o + 1)] with t ht
      exact ⟨(t, 1 / 2), ⟨ht, rfl⟩, rfl⟩
  · exact hz _ ((hf (p.1 + 1)).2 o p hp (by linarith))

variable (hb : NTCapBall C (ntPtdRad C hcap))

include hb in
/-- **A radius for the points over `a = 0`**: there is `r > 0` such that every `x` of `E_c` with
`‖x‖ < r` has `NTZeroHypO` and the smallness `P1nzSmall` of `η_x`. -/
theorem p1bw_exists_rad : ∃ r > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < r →
    NTZeroHypO C hcap x ∧ P1nzSmall C.L C.ntAtlas (ntKEta C x) := by
  obtain ⟨r₂, hr₂, hH⟩ := ntZeroHypO_exists C hcap hb
  obtain ⟨r₃, hr₃, hsm⟩ := ntoc_exists_small C C.L
  refine ⟨min (min r₂ r₃) (ntPtdRad C hcap),
    lt_min (lt_min hr₂ hr₃) (ntPtdRad_pos C hcap), fun x hx => ?_⟩
  have h2 := hx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h3 := hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h4 := hx.trans_le (min_le_right _ _)
  obtain ⟨hc, -, hrep, -⟩ := ntKEta_spec C x
  exact ⟨hH x h2 h4, hsm (ntKEta C x) x.1 hc hrep h3⟩

/-- **The radius over `a = 0`** of a tree chart with `NTCapBall` (for instance with the local
addition `p1NLoc`, `ntCapBall_p1NLoc`). -/
def p1bwRad : ℝ := (p1bw_exists_rad C hcap hb).choose

lemma p1bwRad_pos : 0 < p1bwRad C hcap hb := (p1bw_exists_rad C hcap hb).choose_spec.1

lemma p1bwRad_spec {x : (ntEuSc C) 0} (hx : ‖x‖ < p1bwRad C hcap hb) :
    NTZeroHypO C hcap x ∧ P1nzSmall C.L C.ntAtlas (ntKEta C x) :=
  (p1bw_exists_rad C hcap hb).choose_spec.2 x hx

end Gen

/-! ## 2. The objects of the charts `T_j` -/

section Obj

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C)

/-- **The section `η` of `E_{u₀}` of the object is `ntKEta C η`.** -/
theorem p1bw_kEta (v : (ntEuSc C) 0) :
    p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nbIncl C hle v) = ntKEta C v := by
  obtain ⟨hc, -, hr, -⟩ := p1NEta_spec (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
    (p1nbIncl C hle v)
  refine (ntKEta_eq C (p1nb_isContSection_iff.2 hc) ?_).symm
  rw [p1nbIncl_val] at hr
  exact (p1nb_isRep_iff C).2 hr

/-- The map over `a = 0` is `M_c ∘ exp_c(η)`. -/
lemma p1bw_map0 (hL : C.L = p1NLoc) (c : p1Conf3) (v : (ntEuSc C) 0) :
    p1NMap0 p1NLoc c (p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
      (p1nbIncl C hle v)) = (p1MobAut c).φ ∘ ntExp ntCentre2 C.L (ntKEta C v) := by
  have he : ntExp ntCentre2 C.L (ntKEta C v) = p1NPre p1NLoc (ntKEta C v) :=
    (ntbg_exp_two C (ntKEta C v)).trans (by rw [hL])
  rw [p1bw_kEta, he]
  rfl

end Obj

/-! ## 3. The zeros on the charts `T_j` -/

section T

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (TF : P1GBTFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

set_option hygiene false in
local notation "ET" => ntEuSc D.CT

omit In h322 in
lemma p1bwT_hs0 : ∀ o, D.CT.A.s0 o = 1 := fun o => D.hT1 o

/-- **The radius of the zeros on `D.CT`** (`GWMemoir.p1bzRad`). -/
abbrev p1bwTRad : ℝ := p1bzRad D.CT TF.hL p1bwT_hs0

/-- The object of `T_j` at `x` (`GWMemoir.p1t1Unif_obj`) is holomorphic iff the object with the
stabilization points kept is: the two have the same `∂̄`. -/
lemma p1bwT_obj_dbar (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).dbar jStd = 0 ↔
      (p1TripObj (p1tuLam (D.hΛT j) (p1t1In x.down)) (D.hRT j)
        (p1toPt D.CT D.hle isCutoff_stdCutoff (p1tuPt (p1t1In x.down))
          (p1tuPt_lt _))).dbar jStd = 0 := Iff.rfl

lemma p1bwT_obj_u (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).u =
      (p1TripObj (p1tuLam (D.hΛT j) (p1t1In x.down)) (D.hRT j)
        (p1toPt D.CT D.hle isCutoff_stdCutoff (p1tuPt (p1t1In x.down))
          (p1tuPt_lt _))).u := rfl

lemma p1bwT_a_eq {j : Fin nT} (x : (p1gbΨ D In h322 (.T j)).O) :
    (p1toPt D.CT D.hle isCutoff_stdCutoff (p1tuPt (p1t1In x.down)) (p1tuPt_lt _)).1.1 =
      x.down.1.1.2 p1nbJ := rfl

lemma p1bwT_g_iff (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O) :
    p1bcTg TF In h322 j x = 0 ↔
      ntFillG D.CT ntNodeDiscs_centre2 (fun _ => ntcE D.CT)
        (parPr ℂ (Fin sphTree2.k → ℂ) (ET) 0 x.down.1) = 0 := by
  constructor
  · intro h; exact congrArg ULift.down (congrArg Subtype.val h)
  · intro h; exact Subtype.ext (ULift.ext _ _ h)

/-- The point `(a, η)` of a point of `T_j`: `‖a‖ < a₁`, `π_a η = η`, `‖η‖ < rT j`. -/
lemma p1bwT_mem (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O) :
    ‖x.down.1.1.2‖ < ntSpA1 D.CT ∧
      ntProj D.CT isCutoff_stdCutoff x.down.1.1.2 x.down.1.2 = x.down.1.2 ∧
      ‖x.down.1.2‖ < D.rT j := by
  obtain ⟨⟨-, hO, -⟩, -⟩ := x.down.2
  exact (ntO_mem_iff D.CT isCutoff_stdCutoff).1 hO

include TF in
/-- The point `(a, η)` lies in the domain of the patching of `D.CT`. -/
lemma p1bwT_pp (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O) :
    parPr ℂ (Fin sphTree2.k → ℂ) (ET) 0 x.down.1 ∈ ppDom (Fin sphTree2.k → ℂ) (ET)
      (ntA0 D.CT) {x | ‖x‖ < ntPtdRad D.CT ntNodeDiscs_centre2} := by
  obtain ⟨ha, -, hr⟩ := p1bwT_mem In h322 j x
  exact ⟨ha.trans_le (p1gb9_ntSpA1_le_ntA0 D.CT),
    hr.trans_le ((TF.hrT j).trans (ntIdxRad_le D.CT ntNodeDiscs_centre2))⟩

omit TF in
lemma p1bwT_half (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O) :
    ‖x.down.1.1.2 p1nbJ‖ < 1 / 2 :=
  (norm_le_pi_norm _ p1nbJ).trans_lt ((p1bwT_mem In h322 j x).1.trans_le (ntSpA1_le_half D.CT))

omit TF in
lemma p1bwT_ne_iff {a : Fin sphTree2.k → ℂ} : a ≠ 0 ↔ a p1nbJ ≠ 0 := by
  constructor
  · intro h h0; exact h (funext fun j => by rw [p1nb_fin_eq j]; exact h0)
  · intro h h0; exact h (by rw [h0]; rfl)

include TF in
/-- **The object over `a = 0`**: it is holomorphic iff `M_c ∘ exp_c(η)` is. -/
theorem p1bwT_obj_dbar_zero (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O)
    (ha0 : x.down.1.1.2 p1nbJ = 0) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).dbar jStd = 0 ↔
      sphTree2.X.dbar jStd ((p1MobAut (D.cT j)).φ ∘
        ntExp ntCentre2 D.CT.L (ntKEta D.CT x.down.1.2)) = 0 := by
  rw [p1bwT_obj_dbar, p1TripObj_of_zero _ _ _ ha0]
  change NodalSurface.dbar jStd twoSpheres (p1NMap0 p1NLoc (D.cT j)
    (p1NEta _ _ _ _ _ (p1nbIncl D.CT D.hle x.down.1.2))) = 0 ↔ _
  rw [p1bw_map0 D.CT D.hle TF.hL]
  exact Iff.rfl

omit TF in
/-- **The object over `a ≠ 0`**: it is holomorphic iff the glued map
`p1NMapSa p1NLoc c β a (ntKEta C η)` is. -/
theorem p1bwT_obj_dbar_ne (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O)
    (ha0 : x.down.1.1.2 p1nbJ ≠ 0) (ha : ‖x.down.1.1.2 p1nbJ‖ < 1 / 2) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).dbar jStd = 0 ↔
      (p1NDomSa 0 (x.down.1.1.2 p1nbJ) ha0 ha).dbar jStd (p1NMapSa p1NLoc (D.cT j)
        Neck.stdCutoff (x.down.1.1.2 p1nbJ) (ntKEta D.CT x.down.1.2)) = 0 := by
  rw [p1bwT_obj_dbar, p1TripObj_of_ne _ _ _ ha0]
  change NodalSurface.dbar jStd (nodeSa_surf (x.down.1.1.2 p1nbJ) ha0 ha)
    (p1NMapSa p1NLoc (D.cT j) Neck.stdCutoff (x.down.1.1.2 p1nbJ)
      (p1NEta _ _ _ _ _ (p1nbIncl D.CT D.hle x.down.1.2))) = 0 ↔ _
  rw [p1bw_kEta]
  exact Iff.rfl

include TF in
/-- **The continuity of `∂̄` of the object over `a = 0`** is that of `∂̄(M_c ∘ exp_c(η))`. -/
theorem p1bwT_isContForm_zero (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O)
    (ha0 : x.down.1.1.2 p1nbJ = 0)
    (hc : IsContForm ((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).u
      (((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).dbar jStd)) :
    IsContForm (X := sphTree2.X) ((p1MobAut (D.cT j)).φ ∘
        ntExp ntCentre2 D.CT.L (ntKEta D.CT x.down.1.2))
      (sphTree2.X.dbar jStd ((p1MobAut (D.cT j)).φ ∘
        ntExp ntCentre2 D.CT.L (ntKEta D.CT x.down.1.2))) := by
  have hc' : IsContForm (X := (p1TripObj (p1tuLam (D.hΛT j) (p1t1In x.down)) (D.hRT j)
        (p1toPt D.CT D.hle isCutoff_stdCutoff (p1tuPt (p1t1In x.down))
          (p1tuPt_lt _))).dom)
      (p1TripObj (p1tuLam (D.hΛT j) (p1t1In x.down)) (D.hRT j)
        (p1toPt D.CT D.hle isCutoff_stdCutoff (p1tuPt (p1t1In x.down))
          (p1tuPt_lt _))).u
      ((p1TripObj (p1tuLam (D.hΛT j) (p1t1In x.down)) (D.hRT j)
        (p1toPt D.CT D.hle isCutoff_stdCutoff (p1tuPt (p1t1In x.down))
          (p1tuPt_lt _))).dbar jStd) := hc
  rw [p1TripObj_of_zero _ _ _ ha0] at hc'
  have hc'' : IsContForm (X := twoSpheres) (p1NMap0 p1NLoc (D.cT j)
      (p1NEta _ _ _ _ _ (p1nbIncl D.CT D.hle x.down.1.2)))
      (NodalSurface.dbar jStd twoSpheres (p1NMap0 p1NLoc (D.cT j)
        (p1NEta _ _ _ _ _ (p1nbIncl D.CT D.hle x.down.1.2)))) := hc'
  rw [p1bw_map0 D.CT D.hle TF.hL] at hc''
  exact hc''

/-- **A zero of `p1bcTg` is a zero of the section of the strong bundle of `T_j`.** -/
theorem p1bwT_isZeroAt (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O)
    (h : p1bcTg TF In h322 j x = 0) :
    IsZeroAt (p1bcTB TF In h322 j).p
      (fun z => (p1bcTB TF In h322 j).lift z (p1bcTg TF In h322 j z)) x := by
  unfold IsZeroAt
  rw [p1bcT_sec_eq]
  have h0 : p1bcTGj (D := D) x.down.1 = 0 := congrArg ULift.down (congrArg Subtype.val h)
  apply ULift.ext
  apply Subtype.ext
  refine Prod.ext rfl ?_
  exact h0

/-- **A zero of `p1bcTg` is a smooth point** of `(ℂ × ℂ^1) ⊕ E_c` (the section is sc-Fredholm,
hence regularizing). -/
theorem p1bwT_smooth_of_zero (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O)
    (h : p1bcTg TF In h322 j x = 0) :
    x.down.1 ∈ (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ET)).smooth := by
  have hx := (p1bcT_fredholm TF In h322 j).1.mem_smoothSet_of_isZeroAt
    (p1bwT_isZeroAt TF In h322 j x h)
  have hc := (saUPolyR (p1t1_isScRetract D.CT isCutoff_stdCutoff (D.hΛo j) (D.κT j) (D.rT j)
      (D.ρT j)) (p1t1O0 D.CT isCutoff_stdCutoff (D.hκT j) (D.hRT j).pos
      (D.hρT j))).isChart_of_mem (mem_singleton _)
  exact (MPolyfold.mem_smoothSet_iff hc (mem_univ _)).1 hx

/-- **At a zero of `p1bcTg` the section `η` is a smooth point of `E_c`.** -/
theorem p1bwT_eta_smooth_of_zero (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O)
    (h : p1bcTg TF In h322 j x = 0) : x.down.1.2 ∈ (ET).smooth := by
  have hx : x.down.1 ∈ (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ET)).smoothLvl 0 :=
    p1bwT_smooth_of_zero TF In h322 j x h
  rw [ScBanach.prod_smoothLvl] at hx
  exact hx.2

omit TF in
lemma p1bwT_pr_zero (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O)
    (ha0 : x.down.1.1.2 p1nbJ = 0) :
    parPr ℂ (Fin sphTree2.k → ℂ) (ET) 0 x.down.1 = ((0 : Fin sphTree2.k → ℂ), x.down.1.2) := by
  have ha : x.down.1.1.2 = 0 := funext fun k => by rw [p1nb_fin_eq k]; exact ha0
  exact Prod.ext ha rfl

/-- **The first direction over `a = 0`**: on the points of `T_j` with `a = 0` and
`‖η‖ < p1bzRad D.CT` (no smoothness of `η`), a holomorphic object is a zero of `p1bcTg`. -/
theorem p1bwT_hz0_zero (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O)
    (ha0 : x.down.1.1.2 p1nbJ = 0) (hr : ‖x.down.1.2‖ < p1bwTRad TF)
    (h : ((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).dbar jStd = 0) :
    p1bcTg TF In h322 j x = 0 := by
  rw [p1bwT_obj_dbar_zero TF In h322 j x ha0] at h
  obtain ⟨H, -, -⟩ := p1bzRad_spec D.CT TF.hL p1bwT_hs0 hr
  have hN := p1bw_ntN_zero_of_dbar D.CT ntNodeDiscs_centre2 H _ h
  rw [p1bwT_g_iff, p1bwT_pr_zero In h322 j x ha0, ntFillG_zero]
  exact hN

/-- **The second direction over `a = 0`**: on the points of `T_j` with `a = 0` and
`‖η‖ < p1bzRad D.CT` (no smoothness of `η`), at a zero of `p1bcTg` whose object has a
continuous `∂̄`, the object is holomorphic. -/
theorem p1bwT_hz1_zero (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O)
    (ha0 : x.down.1.1.2 p1nbJ = 0) (hr : ‖x.down.1.2‖ < p1bwTRad TF)
    (h : p1bcTg TF In h322 j x = 0)
    (hc : IsContForm ((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).u
      (((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).dbar jStd)) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).dbar jStd = 0 := by
  obtain ⟨H, hsm, -⟩ := p1bzRad_spec D.CT TF.hL p1bwT_hs0 hr
  have hN : ntN D.CT ntNodeDiscs_centre2 x.down.1.2 = 0 := by
    have h0 := (p1bwT_g_iff TF In h322 j x).1 h
    rw [p1bwT_pr_zero In h322 j x ha0, ntFillG_zero] at h0
    exact h0
  rw [p1bwT_obj_dbar_zero TF In h322 j x ha0]
  exact p1bw_dbar_of_ntN_zero D.CT ntNodeDiscs_centre2 H hsm _ hN
    (p1bwT_isContForm_zero TF In h322 j x ha0 hc)

/-- **The zeros over `a ≠ 0` at the smooth points**: at every point `(λ, a, η)` of `T_j` with
`a ≠ 0`, `η` a smooth point and `‖η‖ < p1bzRad D.CT`, the section `p1bcTg` vanishes iff the
object is holomorphic. -/
theorem p1bwT_zero_iff_ne (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O)
    (ha0 : x.down.1.1.2 p1nbJ ≠ 0) (hsm : x.down.1.2 ∈ (ET).smooth)
    (hr : ‖x.down.1.2‖ < p1bwTRad TF) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).dbar jStd = 0 ↔
      p1bcTg TF In h322 j x = 0 := by
  obtain ⟨hpa, hproj, -⟩ := p1bwT_mem In h322 j x
  obtain ⟨H, -, hreg⟩ := p1bzRad_spec D.CT TF.hL p1bwT_hs0 hr
  have ha := p1bwT_half In h322 j x
  rw [p1bwT_obj_dbar_ne In h322 j x ha0 ha, p1bwT_g_iff]
  exact p1bz_zero_iff_regO D.CT ntNodeDiscs_centre2 TF.hL p1bwT_hs0 (p1bcT_capBall TF)
    (parPr ℂ (Fin sphTree2.k → ℂ) (ET) 0 x.down.1) (p1bwT_pp TF In h322 j x) hpa hproj ha0 ha H
    (hreg hsm) 0 (D.cT j)

/-- **A holomorphic object over `a ≠ 0` is a zero of the section**: at every point
`(λ, a, η)` of `T_j` with `a ≠ 0` and `‖η‖ < p1bzRad D.CT` (no smoothness of `η`), if the object
is holomorphic then `p1bcTg` vanishes (`GWMemoir.p1bz6_fillG_zero` on `D.CT`). -/
theorem p1bwT_g_zero (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O)
    (ha0 : x.down.1.1.2 p1nbJ ≠ 0) (hr : ‖x.down.1.2‖ < p1bwTRad TF)
    (h : ((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).dbar jStd = 0) :
    p1bcTg TF In h322 j x = 0 := by
  obtain ⟨hpa, hproj, -⟩ := p1bwT_mem In h322 j x
  obtain ⟨H, hsm, -⟩ := p1bzRad_spec D.CT TF.hL p1bwT_hs0 hr
  have ha := p1bwT_half In h322 j x
  rw [p1bwT_obj_dbar_ne In h322 j x ha0 ha] at h
  rw [p1bwT_g_iff]
  exact p1bz6_fillG_zero ntNodeDiscs_centre2 TF.hL p1bwT_hs0 (p1bcT_capBall TF)
    (parPr ℂ (Fin sphTree2.k → ℂ) (ET) 0 x.down.1) (p1bwT_pp TF In h322 j x) hpa hproj ha0 ha H
    (p1bz6_regD D.CT TF.hL _ hsm) 0 (D.cT j) h

variable {TF} in
/-- **The holomorphic objects over `a ≠ 0` are smooth points** (the statement of
`GWMemoir.P1BZHolSmooth` for `T_j`), for radii `rT j ≤ p1bzRad D.CT`. -/
theorem p1bwT_holSmooth (hrT : ∀ j, D.rT j ≤ p1bwTRad TF) (j : Fin nT)
    (x : (p1gbΨ D In h322 (.T j)).O) (ha0 : x.down.1.1.2 ≠ 0)
    (h : ((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).dbar jStd = 0) :
    x.down.1.2 ∈ (ET).smooth :=
  p1bwT_eta_smooth_of_zero TF In h322 j x (p1bwT_g_zero TF In h322 j x (p1bwT_ne_iff.1 ha0)
    ((p1bwT_mem In h322 j x).2.2.trans_le (hrT j)) h)

variable {TF} in
/-- **The zeros on the charts `T_j`**: for radii `rT j ≤ p1bzRad D.CT`, the fields `hz0T`,
`hz1T` of `P1GBNodalTC` hold for `p1bcTg` on every `T_j`. -/
theorem p1bwT_zeros (hrT : ∀ j, D.rT j ≤ p1bwTRad TF) : P1GBTZeros TF In h322 := fun j x => by
  have hr := (p1bwT_mem In h322 j x).2.2.trans_le (hrT j)
  by_cases ha0 : x.down.1.1.2 p1nbJ = 0
  · exact ⟨p1bwT_hz0_zero TF In h322 j x ha0 hr,
      fun h hc => p1bwT_hz1_zero TF In h322 j x ha0 hr h hc⟩
  · exact ⟨p1bwT_g_zero TF In h322 j x ha0 hr, fun h _ =>
      (p1bwT_zero_iff_ne TF In h322 j x ha0 (p1bwT_eta_smooth_of_zero TF In h322 j x h) hr).2 h⟩

end T

end GWMemoir
