import GWMemoir.NcFrozenRegBlock
import GWMemoir.NcFrozenRegCore
import GWMemoir.NcFrozenRegMul2

/-!
# Regularity of the frozen operator at every point: Proposition 4.7 at the nonconstant `J`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102)
and Theorem 4.17 (p. 110), in the instance of `GWMemoir.NcRegular`: `sphere3`, `Q = ℝ⁴`,
`J = jR4`, `u ≡ 0`, the section `f(η) = Γ(η, 0)⁻¹ ∂̄_J(η)`.

`GWMemoir.NcRegular` reduces the regularizing clause of Proposition 4.7 to the linear statement
`NcRegFrozenAt m v`: for `v, ξ` of class `(3+m, δ_m)`, if the frozen operator `L_v ξ` is of class
`(3+m, δ_{m+1})`, then `ξ` is of class `(4+m, δ_{m+1})`.  Here it is proved at every point.

## The argument (standard elliptic regularity, by difference quotients)

* `GWMemoir.NcFrozenRegBlock` (`ncFR_blockEq`): in the disc chart `i`, the block `w = ξ_i`
  satisfies `C ∂_s w + b J(0) C ∂_t w = F` with `C = Γ(η, 0)⁻¹`, whose entries are
  `1 + H^{3+m}` functions with inverse `Γ(η, 0)` of the same kind (`ncFR_coef_inv`), and
  `F ∈ H^{3+m}`.
* `GWMemoir.NcFrozenRegCore` (`ncFR_core`): such a `w ∈ H^{3+m}` lies in `H^{4+m}`.  The level
  estimate comes from `cyl_estimate` by conjugation with `C`; the difference quotients
  `D_h w` in `s` (`GWMemoir.NcFrozenRegShift`) are bounded in `H^{3+m}`, so `∂_s w ∈ H^{3+m}`
  (a weak limit in `L²`); `∂_t w` is then read off the equation.  The products used are those of
  `GWMemoir.SobolevAlgebraH` (one factor in `H^{≥3}`) and, for `m = 0`, the product
  `H² · H² ⊂ H²` of `GWMemoir.NcFrozenRegMul2` (Ladyzhenskaya's inequality on the cylinder).
* Here: the blocks of class `H^{4+m,0}` are carried to the weight `δ_{m+1}` by the cut-off
  (`χ w = w`), and assembled into a point of level `m + 1`.

## Main results

* **`ncFR_frozenAt`**: `NcRegFrozenAt m v` for every `m` and every `v` of class `(3+m, δ_m)`.
* **`ncFR_frozen`**: `NcRegFrozen`.
* **`memoir_proposition_4_7_nonconst_full`**: Proposition 4.7 in full memoir form for the
  section at the nonconstant `J = jR4`, with no hypothesis.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-- **A bounded product on `H^{2+m,0}`** for every `m`: for `m = 0` the borderline product
`H² · H² ⊂ H²` (`ncFR_mul2`), for `m ≥ 1` the product of `GWMemoir.SobolevAlgebraH`. -/
theorem ncFR_hasMul (m : ℕ) : ncFR_HasMul (2 + m) := by
  rcases m with _ | m
  · exact ncFR_hasMul_of_exists ncFR_mul2
  · exact ncFR_hasMul_of_three (by omega)

section Frozen

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Each disc block is of class `H^{4+m,0}`** when `L_v ξ` is on level `m + 1`. -/
theorem ncFR_disc_up (m : ℕ) (v ξ : (secSc A δ h0 hmono) m)
    (hL : (fibreBlocks A δ h0 hmono).toBase m (ncReg_L G δ h0 hmono m v.1 ξ.1) ∈
      range ((fibreBlocks A δ h0 hmono).toBase (m + 1)))
    (i : Fin A.nd) (l : Fin (Module.finrank ℝ Euc4)) :
    ∃ u : H (2 + m + 2) (le_refl (0:ℝ)), H.val u = H.val (ξ.1.1 (i, l)) := by
  obtain ⟨b, hb2, hb⟩ := jMat_disc_const (A.center i) (A.ε i)
  obtain ⟨F, hF⟩ := ncFR_blockEq G δ h0 hmono m v ξ hL i hb
  obtain ⟨u, hu⟩ := ncFR_core (k := 2 + m) (by omega) (ncFR_hasMul m)
    (fun a j => b * Jc (jR4.J 0) a j) (isCxMat_Jc (jR4.sq 0) hb2)
    (ncFR_coef G δ h0 hmono m v.1 i) (ncFR_coefI G δ h0 hmono m v.1 i)
    (ncFR_coef_inv G δ h0 hmono m v.1 i) (ncFR_coef_inv' G δ h0 hmono m v.1 i)
    (fun l => incT δ h0 hmono m (ξ.1.1 (i, l))) F hF l
  exact ⟨u, hu⟩

/-- **Regularity of the frozen operator at every point** `v` of level `m`: a section `ξ` of class
`(3+m, δ_m)` with `L_v ξ` of class `(3+m, δ_{m+1})` is of class `(4+m, δ_{m+1})`. -/
theorem ncFR_frozenAt (m : ℕ) (v : (secSc A δ h0 hmono) m) : NcRegFrozenAt G δ h0 hmono m v := by
  intro ξ hL
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  choose u hu using fun il : Fin A.nd × Fin (Module.finrank ℝ Euc4) =>
    ncFR_disc_up G δ h0 hmono m v ξ hL il.1 il.2
  set hd := Neck.δ_nonneg δ h0 hmono (m + 1)
  set chiT : H (2 + m + 2) (le_refl (0:ℝ)) →L[ℝ] H (3 + (m + 1)) hd :=
    (inclH hd hd (by omega : 3 + (m + 1) ≤ 2 + m + 2) le_rfl).comp
      (idCC.op (2 + m + 2) (le_refl 0) contDiff_chiP tsupport_chiP hd) with hchiT
  let z : (blocks A δ h0 hmono) (m + 1) :=
    ⟨fun il => chiT (u il), fun jk => hnn.elim jk.1⟩
  have hξ0 : (blocks A δ h0 hmono).toBase m ξ.1 ∈ sectionSpace A δ h0 hmono := ξ.2
  have hz : (blocks A δ h0 hmono).toBase (m + 1) z = (blocks A δ h0 hmono).toBase m ξ.1 := by
    refine Prod.ext (funext fun il => ?_) (funext fun jk => hnn.elim jk.1)
    apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    change H.val (((blocks A δ h0 hmono).toBase (m + 1) z).1 il) =
      H.val (((blocks A δ h0 hmono).toBase m ξ.1).1 il)
    obtain ⟨i, l⟩ := il
    have hc := chiP_mul_of_mem hξ0 (i, l)
    rw [val_blocks_toBase] at hc
    rw [val_blocks_toBase, val_blocks_toBase, ← hc]
    change H.val (idCC.op (2 + m + 2) (le_refl 0) contDiff_chiP tsupport_chiP hd (u (i, l))) = _
    rw [ChartChange.val_op contDiff_chiP tsupport_chiP hd _, hu (i, l)]
  refine (mem_range_toBase_ofSubspace (blocks A δ h0 hmono)
    (sphere3_sectionsDense 0 A δ h0 hmono) (m + 1) _).2 ⟨z, ?_⟩
  rw [hz, secSc_coe_toBase]

/-- **`NcRegFrozen`** holds: the frozen Cauchy–Riemann operator is regularizing at every point. -/
theorem ncFR_frozen : NcRegFrozen G δ h0 hmono := fun m v => ncFR_frozenAt G δ h0 hmono m v

/-- **Memoir Proposition 4.7, p. 102, in full memoir form, at the nonconstant `J = jR4`**: the
section `f = Γ(η, 0)⁻¹ ∂̄_J(η)` of `sphere3`, `Q = ℝ⁴`, `u ≡ 0`, is sc-smooth and regularizing. -/
theorem memoir_proposition_4_7_nonconst_full : Prop_4_7 univ (ncBlock_F G δ h0 hmono) :=
  memoir_proposition_4_7_nonconst_full_of G δ h0 hmono (ncFR_frozen G δ h0 hmono)

end Frozen

end GWMemoir
