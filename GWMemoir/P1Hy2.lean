import GWMemoir.P1Hy1
import GWMemoir.P1Ht8
import GWMemoir.P1BunZ13

/-!
# The realisation of the fibres of a chart at a twisted triple point by `(0,1)`-forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8: the fibre of
`W` over a stable map and `∂̄_J`), (4.2) (p. 102) and (4.18) (p. 116), for the charts of
`GWMemoir.P1Hg4`.

A vector of the fibre over `(λ, a, η)` represents a form `ζ` along the twisted map
`y ↦ M_{A(y)}(u(y))` when it represents `dM_{A(y)}⁻¹ ζ` along the untwisted map `u`.

* `p1hyg`: the section `f′ + s_A` with values in the fibres; `p1hyJ`: the complex structure of the
  fibres, `p1hyJ_sq`;
* `p1hy_map0`, `p1hy_mapSa`: the maps of the objects in the form of `GWMemoir.P1Ht8`;
* **`p1hyAt0`**, **`p1hyAtSa`**: the realisations over `a = 0` and over `a ≠ 0`;
* **`p1hyAt`**: every vector represents a form along the map of the object, a form has at most one
  representative, `f′ + s_A` represents `∂̄` of the object, and `J` represents `ζ ↦ ζ ∘ j`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

section At

variable {C : NTChart sphTree2 ntCentre2} {D : P1hgDat} (F : P1hyFit C D)
  (hle : P1NBLe C) (hE : P1TripObjE0 C)
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)

local notation "ΦT" => p1bcTFam C
local notation "OT" => p1hgO C isCutoff_stdCutoff D

/-! ## 1. The vectors -/

/-- **The value `f′ + s_A` of the section** in the fibre. -/
def p1hyg (x : OT) : p1fLU (ΦT) x.1.1 :=
  ⟨ULift.up (p1hySec C D x.1), (p1f_mem_LU (ΦT)).2 (p1hySec_fix F h _ x.2)⟩

/-- The value `f′` of the untwisted section in the fibre. -/
def p1hyg₀ (x : OT) : p1fLU (ΦT) x.1.1 :=
  ⟨ULift.up (p1hyG₀ C x.1), (p1f_mem_LU (ΦT)).2 (p1hyG₀_fix F _ x.2)⟩

variable (C) in
/-- **The complex structure of the fibre.** -/
abbrev p1hyJ (q : ℂ × (Fin sphTree2.k → ℂ)) : p1fLU (ΦT) q →L[ℝ] p1fLU (ΦT) q :=
  p1bz9JL (ΦT) (p1bz9JC C 0) (fun _ w => p1bz9_rho C _ w) q

lemma p1hy_rd_inj (q : ℂ × (Fin sphTree2.k → ℂ)) :
    Injective fun v : p1fLU (ΦT) q => (v.1.down : (ntFib C) 0) :=
  fun _ _ e => Subtype.ext (ULift.ext _ _ e)

/-- The complex structure has square `-1`. -/
theorem p1hyJ_sq (q : ℂ × (Fin sphTree2.k → ℂ)) (v : p1fLU (ΦT) q) :
    p1hyJ C q (p1hyJ C q v) = -v :=
  p1bz9JL_sq (ΦT) (p1bz9JC C 0) (fun _ w => p1bz9_rho C _ w) (fun w => p1bz9JF_sq _ w) q v

/-- The vectors of the fibre are the forms with `ρ_a w = w`. -/
lemma p1hy_fix (x : OT) (v : p1fLU (ΦT) x.1.1) :
    p1b3Rho C (fun _ => x.1.1.2 p1nbJ) 0 v.1.down = v.1.down := by
  have hae : (fun _ => x.1.1.2 p1nbJ : Fin sphTree2.k → ℂ) = x.1.1.2 :=
    funext fun k => by rw [p1nb_fin_eq k]
  have h := (p1f_mem_LU (ΦT)).1 v.2
  rw [p1hy_P (p1hy_mem_O x.2).1.le] at h
  rw [hae]; exact h

/-! ## 2. The maps of the objects -/

include F in
/-- The map over `a = 0`. -/
lemma p1hy_map0 (v : (ntEuSc C) 0) :
    p1hfMap0 D.A (p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nbIncl C hle v)) =
      fun y => p1Mob (D.A.c y) (ntExp ntCentre2 C.L (ntKEta C v) y) := by
  have he : ntExp ntCentre2 C.L (ntKEta C v) = p1NPre p1NLoc (ntKEta C v) :=
    (ntbg_exp_two C (ntKEta C v)).trans (by rw [F.hL])
  rw [p1bw_kEta, he]
  rfl

/-- The map over `a ≠ 0`. -/
lemma p1hy_mapSa (v : (ntEuSc C) 0) {a : ℂ} (ha : a ∈ t4kΛ) :
    p1hfMapSa D.A stdCutoff a (p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
      (p1nbIncl C hle v)) =
      fun y => p1Mob (p1htCc D.A a y) (p1bz12U a (ntKEta C v) p1bxId y) := by
  rw [p1bw_kEta]
  funext y
  change p1Mob (p1hfC D.A a (nodeSa_mobInv (nodeSa_c a) y)) (p1NGl stdCutoff a _
    (nodeSa_mobInv (nodeSa_c a) y)) = p1Mob (p1hfC D.A a ((t4kM a).symm y))
      (p1NGl stdCutoff a (p1NPre p1NLoc _) ((t4kM a).symm y))
  rw [t4kM_symm_eq ha]

/-! ## 3. The realisations -/

lemma p1hy_aJ {a : Fin sphTree2.k → ℂ} (ha : a p1nbJ = 0) : a = 0 :=
  funext fun k => by rw [p1nb_fin_eq k]; exact ha

include F in
lemma p1hy_hyp (x : OT) : NTZeroHypO C ntNodeDiscs_centre2 x.1.2 ∧
    P1nzSmall C.L C.ntAtlas (ntKEta C x.1.2) ∧
      (x.1.2 ∈ (ntEuSc C).smooth → P1NGlRegO (ntKEta C x.1.2)) :=
  p1bzRad_spec C F.hL F.hs0 ((p1hy_mem_O x.2).2.2.trans_le F.hrz)

lemma p1hyg₀_zero (x : OT) (ha0 : x.1.1.2 p1nbJ = 0) :
    (p1hyg₀ F x).1.down = ntN C ntNodeDiscs_centre2 x.1.2 := by
  change ntFillG C ntNodeDiscs_centre2 (fun _ => ntcE C)
    (parPr ℂ (Fin sphTree2.k → ℂ) (ntEuSc C) 0 x.1) = _
  have e : parPr ℂ (Fin sphTree2.k → ℂ) (ntEuSc C) 0 x.1 = ((0 : Fin sphTree2.k → ℂ), x.1.2) :=
    Prod.ext (p1hy_aJ ha0) rfl
  rw [e, ntFillG_zero]

/-- **The realisation over `a = 0`** on the nodal sphere. -/
def p1hyAt0 (x : OT) (ha0 : x.1.1.2 p1nbJ = 0) :
    P1Bz10At (p1fLU (ΦT) x.1.1) (p1hyg F h x) (p1hyJ C x.1.1) sphTree2.X
      fun y => p1Mob (D.A.c y) (ntExp ntCentre2 C.L (ntKEta C x.1.2) y) :=
  p1htAt0 C (p1hy_hyp F x).1 F.hL D.A (g₀ := p1hyg₀ F x) (fun v => v.1.down) (p1hy_rd_inj _)
    (fun _ => rfl) (p1hyg₀_zero F x ha0) rfl

lemma p1hy_half (x : OT) : ‖x.1.1.2 p1nbJ‖ < 1 / 2 :=
  (norm_le_pi_norm _ p1nbJ).trans_lt ((p1hy_mem_O x.2).1.trans_le (ntSpA1_le_half C))

lemma p1hy_as (x : OT) : ‖x.1.1.2 p1nbJ‖ < D.s := (norm_le_pi_norm _ p1nbJ).trans_lt x.2.2

include F in
lemma p1hy_pp (x : OT) : parPr ℂ (Fin sphTree2.k → ℂ) (ntEuSc C) 0 x.1 ∈
    ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C ntNodeDiscs_centre2} := by
  obtain ⟨ha, -, hr⟩ := p1hy_mem_O x.2
  exact ⟨ha.trans_le (p1gb9_ntSpA1_le_ntA0 C),
    hr.trans_le (F.hrR.trans (ntIdxRad_le C ntNodeDiscs_centre2))⟩

include F in
/-- The glued map is differentiable. -/
lemma p1hy_mdiff (x : OT) (ha0 : x.1.1.2 p1nbJ ≠ 0) (z : S2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bu1G (x.1.1.2 p1nbJ) (ntKEta C x.1.2)) z := by
  have hlen : 8 < glLength (x.1.1.2 p1nbJ) :=
    p1bv_len (p := parPr ℂ (Fin sphTree2.k → ℂ) (ntEuSc C) 0 x.1) (p1hy_mem_O x.2).1 ha0
  exact p1bz5_gl_mdifferentiableAt isCutoff_stdCutoff
    (p1bv_reg C ntNodeDiscs_centre2 F.hL (p1hy_hyp F x).1).regD (by linarith) z

include h in
/-- The twist is constant beyond the length `s₁` of the necks. -/
lemma p1hy_flat : P1hfFlat D.A (p1hfRho D.s₁) := let ⟨_, _, _, hR⟩ := h; hR.flat

include h in
/-- The necks of the chart are longer than the part on which the twist varies. -/
lemma p1hy_thin (x : OT) (ha0 : x.1.1.2 p1nbJ ≠ 0) : D.s₁ + 1 ≤ glLength (x.1.1.2 p1nbJ) / 2 :=
  let ⟨_, _, _, hR⟩ := h; hR.thin _ ha0 (p1hy_as x)

/-- **The realisation over `a ≠ 0`** on `S²`. -/
def p1hyAtSa (x : OT) (ha0 : x.1.1.2 p1nbJ ≠ 0) :
    P1Bz10At (p1fLU (ΦT) x.1.1) (p1hyg F h x) (p1hyJ C x.1.1) sphere3
      fun y : S2 => p1Mob (p1htCc D.A (x.1.1.2 p1nbJ) y)
        (p1bz12U (x.1.1.2 p1nbJ) (ntKEta C x.1.2) p1bxId y) :=
  have hm := p1hy_mem_O x.2
  have ha : x.1.1.2 p1nbJ ∈ t4kΛ := ⟨ha0, p1hy_half x⟩
  p1htAtSa C ha (ntKEta C x.1.2) (A := D.A) (s₁ := D.s₁) F.hs0
    ((norm_le_pi_norm _ p1nbJ).trans_lt hm.1) (g₀ := p1hyg₀ F x)
    (fun v => v.1.down) (p1hy_rd_inj _) (p1hy_fix x) (fun _ => rfl) (p1hy_mdiff F x ha0)
    (p1bvF_isFormRep F.hL F.hs0 (p1hy_capBall F) (p1hy_pp F x) hm.1 hm.2.1 (p1hy_hyp F x).1 ha)
    (ntKEta_spec C x.1.2).2.2.1
    (p1hy_flat h) (p1hy_thin h x ha0) rfl

/-- The object of a point of the chart. -/
abbrev p1hyOb (x : OT) : StableMap omS2 3 3 (C.δ 0) := p1hgObj h (p1hgParC hle hE x)

/-- The realisation at the points with a node. -/
def p1hyAt0' (x : OT) (ha0 : x.1.1.2 p1nbJ = 0) :
    P1Bz10At (p1fLU (ΦT) x.1.1) (p1hyg F h x) (p1hyJ C x.1.1) (p1hyOb hle hE h x).dom
      (p1hyOb hle hE h x).u :=
  p1bz13Eq (p1hgObj_of_zero h (p1hgParC hle hE x) ha0)
    (p1bz13Forget (p1bz13Set (X := twoSpheres) (p1bz13Map (X := twoSpheres)
      (p1hy_map0 F hle x.1.2) (p1bz13Two (p1hyAt0 F h x ha0)))
        (p1TripMarked D.l (p1hgParC hle hE x).κ)
        (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).inj
        (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).not_nodal) p1TripLab)

/-- The realisation at the points without a node. -/
def p1hyAtSa' (x : OT) (ha0 : x.1.1.2 p1nbJ ≠ 0) :
    P1Bz10At (p1fLU (ΦT) x.1.1) (p1hyg F h x) (p1hyJ C x.1.1) (p1hyOb hle hE h x).dom
      (p1hyOb hle hE h x).u :=
  p1bz13Eq (p1hgObj_of_ne h (p1hgParC hle hE x) ha0)
    (p1bz13Forget (p1bz13Set (X := sphere3) (p1bz13Map (X := sphere3)
      (p1hy_mapSa hle x.1.2 ⟨ha0, p1hy_half x⟩) (p1hyAtSa F h x ha0)) _
        (nodeSaMarkM_injective ha0 (p1hy_half x)
          (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).inj)
        (fun _ _ hp => absurd hp (notMem_empty _))) p1TripLab)

open scoped Classical in
/-- **The realisation of the fibres by forms** at every point of the chart. -/
def p1hyAt (x : OT) :
    P1Bz10At (p1fLU (ΦT) x.1.1) (p1hyg F h x) (p1hyJ C x.1.1) (p1hyOb hle hE h x).dom
      (p1hyOb hle hE h x).u :=
  if ha0 : x.1.1.2 p1nbJ = 0 then p1hyAt0' F hle hE h x ha0 else p1hyAtSa' F hle hE h x ha0

end At

end GWMemoir
