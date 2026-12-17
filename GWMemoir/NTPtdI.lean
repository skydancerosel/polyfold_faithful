import GWMemoir.NTPtdMod

/-!
# The identities of the patching of a tree chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102)
and 4.23 (p. 118), for the filled section
`f̃(a, x) = ntN x + Σⱼ Θ⁺ⱼ (T⁽ʲ⁾_{aⱼ} − T⁽ʲ⁾_0)(eⱼ + Θ⁻ⱼ x)` of a tree chart (`GWMemoir.ntFill`) and the models of `GWMemoir.NTPtdMod`; the generalization
of `GWMemoir.P1NCTFill` §4 and `GWMemoir.P1NCYZero` from one node to the nodes of a tree.

On the domain `{‖a‖ < ntA0 C} × {‖x‖ < ntPtdRad C hcap}` the patching asks for

* (I₁, component `v`) `qFᵥ(R₁ᵥ x) = Q₁ᵥ f̃(a, x) + K₁ᵥ x`, `K₁ᵥ = D₁ᵥ R₁ᵥ − Q₁ᵥ D'`;
* (I₂, node `j`) `T⁽ʲ⁾_{aⱼ}(eⱼ + R₂ⱼ x) = Q₂ⱼ f̃(a, x) + K₂ⱼ x + T⁽ʲ⁾_0 eⱼ`,
  `K₂ⱼ = D R₂ⱼ − Q₂ⱼ D'`.

Since `f̃(a, x) = f̃(0, x) + ntGl C e (a, x)`, both split into a statement on `a = 0` and a
statement on the part of the gluing parameters.

## Main results

* `NTPtdI1`, `NTPtdI2`: the two identities; `NTPtdZ1`: the first one on `a = 0`;
  `NTPtdG2`: `Q₂ⱼ` recovers the part of the gluing parameter at the node `j`;
* **`ntPtd_Q₁_of_disc_zero`**, **`ntPtd_glue1`**: `Q₁ᵥ` only reads the disc blocks, and the part
  of the gluing parameters has none (`GWMemoir.ntGlJ_isFar`), so `Q₁ᵥ ntGl = 0`;
* **`ntPtd_I1_of`**: `NTPtdZ1 → NTPtdI1`;
* **`ntPtd_Q₂_fill_zero`**, **`ntPtd_Z2`**: on `a = 0`, `Q₂ⱼ f̃(0, x) = Q₂ⱼ D' x` (the section is
  linear where `χ₄ⱼ ≠ 0`, `GWMemoir.nt_secF_eq_form`), so the second identity holds on `a = 0`
  under `NTCapBall C (ntPtdRad C hcap)`;
* **`ntPtd_I2_of`**: `NTPtdG2 → NTPtdI2` under `NTCapBall`;
* `ntPtd_G2_zero`, `ntPtd_G2_axis`: `NTPtdG2` holds on `a = 0`, and on `V ⊕ 0` for `e = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Ident

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

local notation "CA" v => ntCompAtlas (ntPart_hA C) (ntPart_hs0 C) hcap v
local notation "HD" v => ntCompAtlas_discsInCharts (ntPart_hA C) (ntPart_hs0 C) hcap v
  (ntPart_discsInCharts C)
local notation "SB" v => S2Q.qSecSc (c.contMDiff_u v) (HD v) C.δ C.h0 C.hmono
local notation "FS" v => S2Q.qFibSc jStd (c.contMDiff_u v) (HD v) C.δ C.h0 C.hmono
local notation "R1" v => ntR₁ (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono
  (ntPart_discsInCharts C) (nt_isScSubspace_Eu C) (ntEu_le C)
local notation "Q1" v => ntQ₁ (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono
  (ntPart_discsInCharts C) (nt_formsDense C)
local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "VV" => Fin T.k → ℂ

set_option quotPrecheck false in
local notation "WW" => {x : (ntEuSc C) 0 | ‖x‖ < ntPtdRad C hcap}

set_option quotPrecheck false in
local notation "TT" j => (ntFiMod C j).M.T

/-! ## 1. The identities -/

variable {C hcap} in
/-- **The first identity at the component `v`**: `qFᵥ(R₁ᵥ x) = Q₁ᵥ f̃(a, x) + K₁ᵥ x` on the
domain. -/
def NTPtdI1 {ι : Fin (T.k + 1) → ℕ} (I : NTPtdInputs C hcap ι) (e : Fin T.k → SC 0)
    (v : Fin (T.k + 1)) : Prop :=
  ∀ p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW,
    ntFiQ C hcap v ((R1 v) 0 p.2) =
      (Q1 v) 0 (ntFill C hcap e p) + (ntPtdK₁v I v).toScOperator 0 p.2

/-- **The second identity at the node `j`**:
`T⁽ʲ⁾_{aⱼ}(eⱼ + R₂ⱼ x) = Q₂ⱼ f̃(a, x) + K₂ⱼ x + T⁽ʲ⁾_0 eⱼ` on the domain. -/
def NTPtdI2 (e : Fin T.k → SC 0) (j : Fin T.k) : Prop :=
  ∀ p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW,
    (TT j) (p.1 j) 0 (e j + ntFiDn C j 0 p.2) =
      ntRegQ₂ C j 0 (ntFill C hcap e p) + (ntPtdK₂j C j).toScOperator 0 p.2 + (TT j) 0 0 (e j)

variable {C hcap} in
/-- **The first identity on `a = 0`** at the component `v`:
`qFᵥ(R₁ᵥ x) = Q₁ᵥ ntN x + K₁ᵥ x` on the ball. -/
def NTPtdZ1 {ι : Fin (T.k + 1) → ℕ} (I : NTPtdInputs C hcap ι) (v : Fin (T.k + 1)) : Prop :=
  ∀ x ∈ WW, ntFiQ C hcap v ((R1 v) 0 x) = (Q1 v) 0 (ntN C hcap x) + (ntPtdK₁v I v).toScOperator 0 x

/-- **`Q₂ⱼ` recovers the part of the gluing parameter at the node `j`**:
`Q₂ⱼ Σᵢ Θ⁺ᵢ (T⁽ⁱ⁾_{aᵢ} − T⁽ⁱ⁾_0)(eᵢ + Θ⁻ᵢ x) = (T⁽ʲ⁾_{aⱼ} − T⁽ʲ⁾_0)(eⱼ + R₂ⱼ x)` on the
domain. -/
def NTPtdG2 (e : Fin T.k → SC 0) (j : Fin T.k) : Prop :=
  ∀ p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW,
    ntRegQ₂ C j 0 (ntGl C e p) =
      (TT j) (p.1 j) 0 (e j + ntFiDn C j 0 p.2) - (TT j) 0 0 (e j + ntFiDn C j 0 p.2)

/-! ## 2. The first identity: `Q₁ᵥ` kills the part of the gluing parameters -/

/-- **`Q₁ᵥ` vanishes on the elements of the fibre with no disc blocks.** -/
theorem ntPtd_Q₁_of_disc_zero (v : Fin (T.k + 1)) {w : (ntFib C) 0}
    (hw : (w.1 : fibreBlocks C.ntAtlas C.δ C.h0 C.hmono 0).1 = 0) : (Q1 v) 0 w = 0 := by
  have hM : (ntMF v C.δ C.h0 C.hmono 0 w.1).1 = 0 := by
    funext o
    obtain ⟨i, d, k⟩ := o
    refine H_ext_ae ((coeFn_p1ncbMulF C.δ C.h0 C.hmono
      (fun i => contDiff_p1ncbC (A := C.ntAtlas) T.chartsOnto (ntCompMul_smooth v) i)
      (fun i => tsupport_p1ncbC (A := C.ntAtlas) _ i) w.1 i d k).trans ?_)
    filter_upwards [val_zero_ae (k := 2 + 0) (hd := Neck.δ_nonneg C.δ C.h0 C.hmono 0)] with y hy
    rw [hw]
    change _ * H.val (0 : H (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)) y = _
    rw [hy]
    change _ = H.val (0 : H (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)) y
    rw [hy]; simp
  refine Subtype.ext ?_
  rw [ntQ₁_coe]
  refine Prod.ext ?_ (funext fun jk => jk.1.elim0)
  change (p1ncbPull (Neck.scCylOff 2 C.δ C.h0 C.hmono) (ntIxQ C.ntAtlas v)) 0
    (ntMF v C.δ C.h0 C.hmono 0 w.1).1 = _
  rw [hM, map_zero]
  rfl

/-- **`Q₁ᵥ` kills the part of the gluing parameters** on `{‖a‖ < ntA0 C}`. -/
theorem ntPtd_glue1 (e : Fin T.k → SC 0) (v : Fin (T.k + 1))
    {p : (parDom VV (ntEuSc C)) 0} (hp : ‖p.1‖ < ntA0 C) : (Q1 v) 0 (ntGl C e p) = 0 := by
  unfold ntGl
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have ha0 : ‖p.1 j‖ < (ntFiMod C j).r :=
    ((norm_le_pi_norm p.1 j).trans_lt hp).trans_le (ntA0_le C j)
  have hfar := ntGlJ_isFar C e j ha0
    (σ := Neck.glLength (p.1 j) / 2 - ∑ j, |C.A.s0 j| - 3) (fun _ j' => by
      have hj : |C.A.s0 j'| ≤ ∑ j, |C.A.s0 j| :=
        Finset.single_le_sum (f := fun j => |C.A.s0 j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j')
      linarith [neg_abs_le (C.A.s0 j')])
  exact ntPtd_Q₁_of_disc_zero C hcap v hfar.1

/-- `f̃(a, x) = ntN x + ntGl C e (a, x)`. -/
lemma ntPtd_fill_split (e : Fin T.k → SC 0) (p : (parDom VV (ntEuSc C)) 0) :
    ntFill C hcap e p = ntN C hcap p.2 + ntGl C e p := rfl

variable {C hcap} in
/-- **The first identity from `a = 0`.** -/
theorem ntPtd_I1_of {ι : Fin (T.k + 1) → ℕ} {I : NTPtdInputs C hcap ι} (e : Fin T.k → SC 0)
    {v : Fin (T.k + 1)} (h : NTPtdZ1 I v) : NTPtdI1 I e v := fun p hp => by
  rw [ntPtd_fill_split, map_add, ntPtd_glue1 C hcap e v hp.1, add_zero]
  exact h p.2 hp.2

/-! ## 3. The second identity -/

/-- **On the ball, `Q₂ⱼ ntN x = Q₂ⱼ D' x`**: where `χ₄ⱼ ≠ 0` the section of the chart is the
form `ntForm` (`GWMemoir.nt_secF_eq_form`). -/
theorem ntPtd_Q₂_N (hb : NTCapBall C (ntPtdRad C hcap)) (j : Fin T.k) {x : (ntEuSc C) 0}
    (hx : ‖x‖ < ntPtdRad C hcap) : ntRegQ₂ C j 0 (ntN C hcap x) = ntRegQ₂ C j 0 (ntD C 0 x) := by
  obtain ⟨η, hc, -, hr, -⟩ := (mem_ntEu_iff C).1 x.2
  have hη := hb x hx η hc hr
  have hN := ntN_rep C hcap (hx.trans_le (ntPtdRad_le C hcap)) hc hr hη
  have hD := ntDN_rep C (ntLD C) x hc hr
  have h1 := ntDownF_isFormRep C (ntNChi4_for C j) hN
  have h2 := ntDownF_isFormRep C (ntNChi4_for C j) hD
  have e : ntDownF c (ntNChi4 T j) (ntSecF c C.L η) = ntDownF c (ntNChi4 T j) (ntForm c η) := by
    funext y
    by_cases h : ntNChi4 T j y = 0
    · simp only [ntDownF, h, zero_smul]
    · simp only [ntDownF, nt_secF_eq_form (hη j y h)]
  rw [e] at h1
  refine Subtype.ext ?_
  rw [ntRegQ₂_coe, ntRegQ₂_coe, ntQ₂B, ntDnFB_zero]
  exact h1.unique h2

/-- **The second identity on `a = 0`**: `T⁽ʲ⁾_0(R₂ⱼ x) = Q₂ⱼ f̃(0, x) + K₂ⱼ x` on the ball. -/
theorem ntPtd_Z2 (hb : NTCapBall C (ntPtdRad C hcap)) (e : Fin T.k → SC 0) (j : Fin T.k)
    {x : (ntEuSc C) 0} (hx : ‖x‖ < ntPtdRad C hcap) :
    (TT j) 0 0 (ntFiDn C j 0 x) =
      ntRegQ₂ C j 0 (ntFill C hcap e ((0 : VV), x)) + (ntPtdK₂j C j).toScOperator 0 x := by
  rw [ntFill_zero, ntPtdK₂j_apply, ntPtd_Q₂_N C hcap hb j hx, add_sub_cancel]
  exact (ntFiMod C j).zero 0 _

/-- **The second identity from the part of the gluing parameter**, under `NTCapBall`. -/
theorem ntPtd_I2_of (hb : NTCapBall C (ntPtdRad C hcap)) (e : Fin T.k → SC 0) {j : Fin T.k}
    (hg : NTPtdG2 C hcap e j) : NTPtdI2 C hcap e j := fun p hp => by
  rw [ntPtd_fill_split, map_add (ntRegQ₂ C j 0), hg p hp, ← ntFill_zero C hcap e p.2,
    map_add ((TT j) 0 0),
    eq_sub_of_add_eq (ntPtd_Z2 C hcap hb e j hp.2).symm]
  abel

/-- `NTPtdG2` holds on `a = 0`. -/
lemma ntPtd_G2_zero (e : Fin T.k → SC 0) (j : Fin T.k) (x : (ntEuSc C) 0) :
    ntRegQ₂ C j 0 (ntGl C e ((0 : VV), x)) =
      (TT j) 0 0 (e j + ntFiDn C j 0 x) - (TT j) 0 0 (e j + ntFiDn C j 0 x) := by
  rw [ntGl_zero, map_zero, sub_self]

/-- `NTPtdG2` holds on `V ⊕ 0` for `e = 0`. -/
lemma ntPtd_G2_axis (j : Fin T.k) (a : VV) :
    ntRegQ₂ C j 0 (ntGl C (fun _ => 0) (a, (0 : (ntEuSc C) 0))) =
      (TT j) (a j) 0 (0 + ntFiDn C j 0 0) - (TT j) 0 0 (0 + ntFiDn C j 0 0) := by
  rw [ntGl_zero_right, map_zero, map_zero, add_zero, map_zero, map_zero, sub_zero]

end Ident

end GWMemoir
