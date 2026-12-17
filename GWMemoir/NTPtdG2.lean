import GWMemoir.NTPtdI

/-!
# The second identity of the patching of a tree chart on the part of the gluing parameters

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116) and
Propositions 4.7, 4.23 (pp. 102, 118), for the part
`ntGl C e (a, x) = Σᵢ Θ⁺ᵢ (T⁽ⁱ⁾_{aᵢ} − T⁽ⁱ⁾_0)(eᵢ + Θ⁻ᵢ x)` of the filled section of a tree chart;
the generalization of `GWMemoir.P1NCYGlue` §§1, 4 from one node to the nodes of a tree.

On a tree chart `Θ⁻ⱼ = R₂ⱼ = χ₄ⱼ Γ⁻¹` (`ntFiDn`), so no comparison of two cut-offs on the
necks is needed.  The three facts are:

* `χ Γ^{±1}` (`ntThUpF`, `ntThDownF`) on a tuple of form blocks without disc blocks keeps no disc
  blocks and keeps the neck rows of the necks of the node, `0` on the other necks
  (`ntPtd_thUp_of_fst`, `ntPtd_thDown_of_fst`);
* `(T⁽ʲ⁾_{aⱼ} − T⁽ʲ⁾_0) y = K y + (1 − π̂)(…)` has no disc blocks and no neck rows off the two
  necks of the node `j` (`ntPtd_filled_sub_rows`);
* a neck lies at the ends of at most one node (`ntPtd_neckOf_unique`).

## Main results

* **`ntPtd_Q₂_up_self`**: `Q₂ⱼ Θ⁺ⱼ (T⁽ʲ⁾_{aⱼ} − T⁽ʲ⁾_0) y = (T⁽ʲ⁾_{aⱼ} − T⁽ʲ⁾_0) y`;
* **`ntPtd_Q₂_glJ_of_ne`**: `Q₂ⱼ Θ⁺ᵢ (…) = 0` for `i ≠ j`;
* **`ntPtd_G2`**: `NTPtdG2 C hcap e j` for every `e` and every node `j`;
* **`ntPtd_I2`**: the second identity `NTPtdI2 C hcap e j` under `NTCapBall C (ntPtdRad C hcap)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

section Blocks

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-! ## 1. `χ Γ^{±1}` on form blocks without disc blocks -/

variable {C} {χ : T.X.S → ℝ} {S : Fin C.A.nn → Prop} [DecidablePred S]

/-- **`Θ⁺ = χ Γ` on form blocks without disc blocks**: no disc blocks, and the neck rows of the
necks of `S`. -/
lemma ntPtd_thUp_of_fst (hχ : NTCutFor C χ S) {z : (fibreBlocks C.A C.δ C.h0 C.hmono) 0}
    (hz : z.1 = 0) :
    (ntThUpF C hχ 0 z).1 = 0 ∧ ∀ o, (ntThUpF C hχ 0 z).2 o = if S o.1 then z.2 o else 0 := by
  refine ⟨funext fun o => H_ext_ae ?_, fun o => ?_⟩
  · obtain ⟨i, d, k⟩ := o
    refine (coeFn_p1ncgMul (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (contDiff_ntCoefUp hχ) (tsupport_ntCoefUp (C := C) (χ := χ)) z i d k).trans ?_
    filter_upwards [val_zero_ae (k := 2 + 0) (hd := Neck.δ_nonneg C.δ C.h0 C.hmono 0)] with x hx
    rw [hz]
    change _ = H.val (0 : H (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)) x
    rw [hx]
    refine Finset.sum_eq_zero fun l _ => ?_
    change _ * H.val (0 : H (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)) x = 0
    rw [hx]; simp
  · change (ntNeckSelF S C.δ C.h0 C.hmono 0 (p1ncgMul C.δ C.h0 C.hmono (contDiff_ntCoefUp hχ)
      (tsupport_ntCoefUp (C := C) (χ := χ)) 0 z)).2 o = _
    rw [ntNeckSelF_snd, p1ncgMul_snd]

/-- **`Θ⁻ = χ Γ⁻¹` on form blocks without disc blocks**: no disc blocks, and the neck rows of the
necks of `S`. -/
lemma ntPtd_thDown_of_fst (hχ : NTCutFor C χ S) {z : (fibreBlocks C.A C.δ C.h0 C.hmono) 0}
    (hz : z.1 = 0) :
    (ntThDownF C hχ 0 z).1 = 0 ∧ ∀ o, (ntThDownF C hχ 0 z).2 o = if S o.1 then z.2 o else 0 := by
  refine ⟨funext fun o => H_ext_ae ?_, fun o => ?_⟩
  · obtain ⟨i, d, k⟩ := o
    refine (coeFn_p1ncgMul (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (contDiff_ntCoefDown hχ) (tsupport_ntCoefDown (C := C) (χ := χ)) z i d k).trans ?_
    filter_upwards [val_zero_ae (k := 2 + 0) (hd := Neck.δ_nonneg C.δ C.h0 C.hmono 0)] with x hx
    rw [hz]
    change _ = H.val (0 : H (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)) x
    rw [hx]
    refine Finset.sum_eq_zero fun l _ => ?_
    change _ * H.val (0 : H (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)) x = 0
    rw [hx]; simp
  · change (ntNeckSelF S C.δ C.h0 C.hmono 0 (p1ncgMul C.δ C.h0 C.hmono (contDiff_ntCoefDown hχ)
      (tsupport_ntCoefDown (C := C) (χ := χ)) 0 z)).2 o = _
    rw [ntNeckSelF_snd, p1ncgMul_snd]

variable (C)

/-! ## 2. The necks of a node -/

/-- The first neck of the node `j` is a neck of `j`. -/
lemma ntPtd_neckOf_X (j : Fin T.k) : ntNeckOf C j (ntNodeX C.A j) := by
  unfold ntNeckOf
  rw [ntNodeX_spec, ntEndOf_endPt]
  exact Or.inl rfl

/-- The second neck of the node `j` is a neck of `j`. -/
lemma ntPtd_neckOf_Y (j : Fin T.k) : ntNeckOf C j (ntNodeY C.A j) := by
  unfold ntNeckOf
  rw [ntNodeY_spec, ntEndOf_endPt]
  exact Or.inr rfl

/-- **A neck lies at the ends of at most one node.** -/
lemma ntPtd_neckOf_unique {i j : Fin T.k} {j' : Fin C.A.nn} (hi : ntNeckOf C i j')
    (hj : ntNeckOf C j j') : i = j := by
  unfold ntNeckOf NTIsEnd at hi hj
  set vb := ntEndOf T (C.A.node j')
  have key : ∀ a a' : Bool, vb = (bif a then (T.ends i).2 else (T.ends i).1) →
      vb = (bif a' then (T.ends j).2 else (T.ends j).1) → i = j := fun a a' h1 h2 =>
    (T.ends_inj (a := a) (a' := a') (by rw [← h1, ← h2])).1
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact key false false hi hj
  · exact key false true hi hj
  · exact key true false hi hj
  · exact key true true hi hj

/-! ## 3. The difference `T⁽ʲ⁾_a − T⁽ʲ⁾_0` -/

/-- **`T⁽ʲ⁾_a y − T⁽ʲ⁾_0 y` has no disc blocks and no neck rows off the necks of `j`.** -/
lemma ntPtd_filled_sub_rows (j : Fin T.k) (a : ℂ) (y : (blocks C.A C.δ C.h0 C.hmono) 0) :
    (ntFilled jStd T.chartsOnto C.G C.δ C.h0 C.hmono (ntNodeX C.A j) (ntNodeY C.A j) a y -
        linOpNL T.chartsOnto C.G C.δ C.h0 C.hmono 0 (jStd.J (pt 2 : S2)) y).1 = 0 ∧
      ∀ o, ¬ ntNeckOf C j o.1 →
        (ntFilled jStd T.chartsOnto C.G C.δ C.h0 C.hmono (ntNodeX C.A j) (ntNodeY C.A j) a y -
          linOpNL T.chartsOnto C.G C.δ C.h0 C.hmono 0 (jStd.J (pt 2 : S2)) y).2 o = 0 := by
  set L := linOpNL T.chartsOnto C.G C.δ C.h0 C.hmono 0 (jStd.J (pt 2 : S2)) y
  set K := ntKL C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a)
    (ntNodeX C.A j) (ntNodeY C.A j) 0 y
  set Th := ntThL C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a)
    (ntNodeX C.A j) (ntNodeY C.A j) 0 (L + (fibreBlocks C.A C.δ C.h0 C.hmono).incl 0 K)
  have e : ntFilled jStd T.chartsOnto C.G C.δ C.h0 C.hmono (ntNodeX C.A j) (ntNodeY C.A j) a y -
      L = (fibreBlocks C.A C.δ C.h0 C.hmono).incl 0 K + Th := by
    rw [ntFilled]
    abel
  rw [e]
  refine ⟨?_, fun o ho => ?_⟩
  · change ((fibreBlocks C.A C.δ C.h0 C.hmono).toBase 1 K).1 + Th.1 = 0
    rw [p1ncg_fibre_toBase]
    change (finPiSc fun _ => Neck.scCylOff 2 C.δ C.h0 C.hmono).toBase 1 0 + 0 = 0
    rw [map_zero, add_zero]
  · have hx : o.1 ≠ ntNodeX C.A j := fun h => ho (h ▸ ntPtd_neckOf_X C j)
    have hy : o.1 ≠ ntNodeY C.A j := fun h => ho (h ▸ ntPtd_neckOf_Y C j)
    change ((fibreBlocks C.A C.δ C.h0 C.hmono).toBase 1 K).2 o + Th.2 o = 0
    rw [p1ncg_fibre_toBase]
    have hK : K.2 o = 0 := by
      change ntKBlk C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a)
        (ntNodeX C.A j) (ntNodeY C.A j) 0 o y = 0
      rw [ntKBlk, if_neg hx, if_neg hy]
      rfl
    have hT : Th.2 o = 0 := by
      change ntThBlk C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a)
        (ntNodeX C.A j) (ntNodeY C.A j) 0 o (L + (fibreBlocks C.A C.δ C.h0 C.hmono).incl 0 K) = 0
      rw [ntThBlk, if_neg hx, if_neg hy]
      rfl
    rw [hT, add_zero]
    change ((finPiSc fun _ : Fin C.A.nn × Fin (Module.finrank ℝ E2) =>
      Neck.scCylOff 2 C.δ C.h0 C.hmono).toBase 1 K.2) o = 0
    rw [nt_pi_toBase, hK, map_zero]

end Blocks

/-! ## 4. The part of the gluing parameters -/

section Glue

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "VV" => Fin T.k → ℂ

set_option quotPrecheck false in
local notation "TT" j => (ntFiMod C j).M.T

/-- **`Q₂ⱼ Θ⁺ⱼ z = z`** for form blocks `z` without disc blocks and with neck rows only on the
necks of `j`. -/
lemma ntPtd_Q₂_up_self (j : Fin T.k) {z : (fibreBlocks C.A C.δ C.h0 C.hmono) 0} (hz : z.1 = 0)
    (hz2 : ∀ o, ¬ ntNeckOf C j o.1 → z.2 o = 0) : ntQ₂B C j 0 (ntUB C j 0 z) = z := by
  have hu := ntPtd_thUp_of_fst (ntNChi3_for C j) hz
  rw [ntUB, ntUpFB_zero] at *
  have hd := ntPtd_thDown_of_fst (ntNChi4_for C j) hu.1
  rw [ntQ₂B, ntDnFB_zero]
  refine Prod.ext (hd.1.trans hz.symm) (funext fun o => ?_)
  rw [hd.2 o, hu.2 o]
  by_cases h : ntNeckOf C j o.1
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, hz2 o h]

/-- **`Q₂ⱼ Θ⁺ᵢ y = 0` for `i ≠ j`** and form blocks `y` without disc blocks. -/
lemma ntPtd_Q₂_up_of_ne {i j : Fin T.k} (hij : i ≠ j) {z : (fibreBlocks C.A C.δ C.h0 C.hmono) 0}
    (hz : (ntUB C i 0 z).1 = 0) : ntQ₂B C j 0 (ntUB C i 0 z) = 0 := by
  rw [ntQ₂B, ntDnFB_zero]
  have hd := ntPtd_thDown_of_fst (ntNChi4_for C j) hz
  refine Prod.ext hd.1 (funext fun o => ?_)
  rw [hd.2 o]
  by_cases h : ntNeckOf C j o.1
  · rw [if_pos h, ntUB, ntUpFB_zero]
    change (ntNeckSelF (ntNeckOf C i) C.δ C.h0 C.hmono 0 _).2 o = 0
    rw [ntNeckSelF_snd, if_neg fun h' => hij (ntPtd_neckOf_unique C h' h)]
  · rw [if_neg h]
    rfl

/-- **`Q₂ⱼ` kills the part of the gluing parameter at a node `i ≠ j`.** -/
theorem ntPtd_Q₂_glJ_of_ne (e : Fin T.k → SC 0) {i j : Fin T.k} (hij : i ≠ j)
    {p : (parDom VV (ntEuSc C)) 0} (hp : ‖p.1‖ < ntA0 C) : ntRegQ₂ C j 0 (ntGlJ C e i p) = 0 := by
  have ha0 : ‖p.1 i‖ < (ntFiMod C i).r :=
    ((norm_le_pi_norm p.1 i).trans_lt hp).trans_le (ntA0_le C i)
  have hfar := ntGlJ_isFar C e i ha0
    (σ := Neck.glLength (p.1 i) / 2 - ∑ j, |C.A.s0 j| - 3) (fun _ j' => by
      have hj : |C.A.s0 j'| ≤ ∑ j, |C.A.s0 j| :=
        Finset.single_le_sum (f := fun j => |C.A.s0 j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j')
      linarith [neg_abs_le (C.A.s0 j')])
  refine Subtype.ext ?_
  rw [ntRegQ₂_coe]
  exact ntPtd_Q₂_up_of_ne C hij hfar.1

/-- **`Q₂ⱼ` recovers the part of the gluing parameter at the node `j`**:
`Q₂ⱼ Θ⁺ⱼ (T⁽ʲ⁾_{aⱼ} − T⁽ʲ⁾_0)(eⱼ + Θ⁻ⱼ x) = (T⁽ʲ⁾_{aⱼ} − T⁽ʲ⁾_0)(eⱼ + Θ⁻ⱼ x)`. -/
theorem ntPtd_Q₂_glJ_self (e : Fin T.k → SC 0) (j : Fin T.k) {p : (parDom VV (ntEuSc C)) 0}
    (hp : ‖p.1‖ < ntA0 C) :
    ntRegQ₂ C j 0 (ntGlJ C e j p) =
      (TT j) (p.1 j) 0 (e j + ntFiDn C j 0 p.2) - (TT j) 0 0 (e j + ntFiDn C j 0 p.2) := by
  have ha0 : ‖p.1 j‖ < (ntFiMod C j).r :=
    ((norm_le_pi_norm p.1 j).trans_lt hp).trans_le (ntA0_le C j)
  by_cases ha : p.1 j = 0
  · have e0 : ntGlJ C e j p = 0 := by
      unfold ntGlJ
      rw [ha, sub_self, map_zero]
    rw [e0, map_zero, ha, sub_self]
  refine Subtype.ext ?_
  rw [ntRegQ₂_coe, ntGlJ_of_ne C e j ha ha0]
  set y := (e j + ntFiDn C j 0 p.2).1
  have hR := ntPtd_filled_sub_rows C j (p.1 j) y
  rw [ntPtd_Q₂_up_self C j hR.1 hR.2]
  change _ = ((TT j) (p.1 j) 0 (e j + ntFiDn C j 0 p.2)).1 -
    ((TT j) 0 0 (e j + ntFiDn C j 0 p.2)).1
  rw [(ntFiMod C j).glue _ ha ha0, (ntFiMod C j).zero]
  rfl

/-- **`NTPtdG2` holds**: `Q₂ⱼ` recovers the part of the gluing parameter at the node `j`, for
every `e` and every node. -/
theorem ntPtd_G2 (e : Fin T.k → SC 0) (j : Fin T.k) : NTPtdG2 C hcap e j := fun p hp => by
  unfold ntGl
  rw [map_sum, Finset.sum_eq_single j (fun i _ hij => ntPtd_Q₂_glJ_of_ne C e hij hp.1)
    (fun h => absurd (Finset.mem_univ j) h)]
  exact ntPtd_Q₂_glJ_self C e j hp.1

/-- **The second identity at every node**, under `NTCapBall C (ntPtdRad C hcap)`:
`T⁽ʲ⁾_{aⱼ}(eⱼ + R₂ⱼ x) = Q₂ⱼ f̃(a, x) + K₂ⱼ x + T⁽ʲ⁾_0 eⱼ` on the domain. -/
theorem ntPtd_I2 (hb : NTCapBall C (ntPtdRad C hcap)) (e : Fin T.k → SC 0) (j : Fin T.k) :
    NTPtdI2 C hcap e j :=
  ntPtd_I2_of C hcap hb e (ntPtd_G2 C hcap e j)

end Glue

end GWMemoir
