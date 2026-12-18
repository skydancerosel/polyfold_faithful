import GWMemoir.P1MobCompNPc
import GWMemoir.NTDense
import GWMemoir.P1NCBOp
import GWMemoir.NTChartEx

/-!
# Target composition on the section space of a tree chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type act on the sections by target composition with
`g = M_{c'}⁻¹ M_c`), §3.1 (pp. 66–68, the section spaces along the centre), for every chart
`C : NTChart T c` on a tree of spheres (in particular `sphTree2` with `ntCentre2`, and `chain3`).

A pointwise nonlinear map of sections is applied to the blocks of `H^{3,δ₀}_c(c*TS²)` by cutting
the section with a partition of unity whose pieces are read where the cut-offs of the blocks are
bounded below (`GWMemoir.P1MobCompNData`), composing on each piece (`GWMemoir.P1MobCompNPc`:
on the discs through `sobCompN_compShift`, on the necks through the neck map `p1mcLvl` of
`GWMemoir.P1MobComp`), and reassembling with a linear sc-operator (`GWMemoir.P1MobCompNOp`,
`GWMemoir.P1MobCompNRep`).

The family is given by its readings in the charts (`MobN C d`): `Fᵢ` on the disc `i`, `G` with the
background `U` on the caps in the chart at `e₂`.  `MobN.Reads D Θ r` says that these readings are
those of a family `Θ_w` of maps of the fibres, `ζ(y) = Θ_w(y, η(y))`, for `‖w‖ < r` and vectors
with coordinates `< r`; for a local addition `ex` and maps `g_w` of `S²`, `Θ_w(y, v)` is the vector
with `ex_{c(y)}(Θ_w(y, v)) = g_w(ex_{c(y)}(v))`.

* **`isScSmooth_mcPhi`** (in `GWMemoir.P1MobCompNPc`): `(w, v) ↦ mcPhi D (w, v)` is sc-smooth on
  `ℝᵈ × H^{3,δ₀}_c(c*TS²)`; **`isScSmooth_mcPhi_Eu`**: also on `ℝᵈ × E_c` (`ntEuSc`).
* **`mcPhi_rep`**: it maps the blocks of `η` to the blocks of `ζ` wherever the readings of the
  family send `η` to `ζ` on the supports of the pieces.
* **`mcPhi_target`**: for `MobN.Reads D Θ r`, `‖w‖ < r` and `η` with coordinates `< r`
  (`MobSmall`), `mcPhi D (w, v)` holds the blocks of `y ↦ Θ_w(y, η(y))`.
* **`mcPhi_zero`**: `mcPhi D (0, v) = v` on `H^{3,δ₀}_c` (`ntFu`).
* `mcPhi_mem_ntFu`, `mcPhi_mem_ntEu`: the image lies in `ntFu`, resp. `ntEu`, when the new
  section is continuous and matching, resp. also vanishes at the stabilization points (for
  `Θ_w(σ_l, 0) = 0`, i.e. `g_w` leaving `c(σ_l)` in place; this is not the case for a general
  Möbius path).
* Witnesses: the identity family (`mcIdN`, `mcIdN_reads`, `mcPhi_mcIdN`), the fibrewise scaling
  `Θ_w(y, v) = (1 + w₀) v` (`mcSclN`, `mcSclN_reads`, `mcPhi_mcSclN_rep`, `mcPhi_mcSclN_Eu`),
  and the charts at a ghost bubble and on `chain3` (`mcPhi_witness_sphTree2`,
  `mcPhi_witness_chain3`).

The readings `Fᵢ` of a Möbius family `g_w` through the radial local addition `p1NLoc` on the discs
(smooth in `(w, q, v)` near `v = 0`, with `Fᵢ(0, ·) = id`) are not constructed here; on the caps
the reading `G` is `p1mcExt` of `GWMemoir.P1MobComp2`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} {C : NTChart T c} {d : ℕ} (D : MobN C d)

/-! ## 1. The pieces on representatives -/

section PcRep

variable {η ζ : Section E2 T.X} {x : (mcB C) 0} (w : Fin d → ℝ)

/-- **The disc pieces on representatives.** -/
lemma mcPcDL_rep (hx : IsRep (A := C.ntAtlas) η x)
    (hD : ∀ i q, mcMu C q ≠ 0 →
      D.F i (w, q, secAt c.fold (C.A.center i) η (T.X.discPt (C.A.center i) (C.A.ε i) q)) =
        secAt c.fold (C.A.center i) ζ (T.X.discPt (C.A.center i) (C.A.ε i) q))
    (i : Fin C.A.nd) (l : Fin p1mcN) :
    (H.val (mcPcDL D 0 i l w x) : ℝ × ℝ → ℝ) =ᵐ[cyl] mcPcD C ζ i l := by
  set R := mcDR (d := d) C 0 i x with hRdef
  have hW : ∀ᵐ q ∂cyl, ∀ k : Fin d, H.val (R (Fin.castAdd (2 + p1mcN) k)) q = 0 :=
    ae_all_iff.2 fun k => by
      simp only [R, mcDR, Fin.append_left, Pi.zero_apply]
      exact Lp.coeFn_zero ℝ 2 cyl
  have hZ : ∀ᵐ q ∂cyl, ∀ a : Fin 2,
      H.val (R (Fin.natAdd d (Fin.castAdd p1mcN a))) q = mcPt a q :=
    ae_all_iff.2 fun a => by
      simp only [R, mcDR, Fin.append_right, Fin.append_left]
      exact val_toHK _ _ _ _
  have hV : ∀ᵐ q ∂cyl, ∀ l', H.val (R (Fin.natAdd d (Fin.natAdd 2 l'))) q =
      mcKD C q * discRep C.ntAtlas i l' η q :=
    ae_all_iff.2 fun l' => by
      simp only [R, mcDR, Fin.append_right, mcXv, ContinuousLinearMap.comp_apply]
      filter_upwards [ChartChange.coeFn_op (D := idCC) (contDiff_mcKD C) (tsupport_mcKD C)
        (mc_hδ C 0)
        (mcPD C 0 (i, l') x), hx.1 i l'] with q h1 h2
      rw [h1]
      change mcKD C q * H.val (discBlock x i l') q = _
      exact congrArg _ h2
  filter_upwards [ChartChange.coeFn_op (D := idCC) (contDiff_mcMu C) (tsupport_mcMu_KP C)
      (mc_hδ C 0)
      (SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + 0) (mc_hδ C 0) (contDiff_mcGd D i l)
        (mcDc w) R),
    SobCompN.sobCompN_val_compShift (by omega : 3 ≤ 3 + 0) (mc_hδ C 0) (contDiff_mcGd D i l)
      (mcDc w) R, hW, hZ, hV] with q h1 h2 h3 h4 h5
  refine h1.trans ?_
  change mcMu C q * H.val (SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + 0) (mc_hδ C 0)
    (contDiff_mcGd D i l) (mcDc w) R) q = _
  rw [h2, mcGd_mcDc, sub_zero]
  have eW : mcW (mcDc w + fun k => H.val (R k) q) = w := funext fun k => by
    simp [mcW, mcDc, h3 k]
  have eZ : mcZ (mcDc w + fun k => H.val (R k) q) = (mcPt 0 q, mcPt 1 q) := by
    simp [mcZ, mcDc, h4]
  have eV : mcV (mcDc w + fun k => H.val (R k) q) =
      ncAny_vec fun l' => mcKD C q * discRep C.ntAtlas i l' η q := by
    simp [mcV, mcDc, h5]
  simp only [mcGd, eW, eZ, eV, mcPcD]
  by_cases hμ : mcMu C q = 0
  · simp [hμ]
  have hq := mcMu_discD C hμ
  have hκ := mcKap_of_mu C hμ
  have hpt : (mcPt 0 q, mcPt 1 q) = q := mcPt_eq (discD_sub_closedDisc hq)
  have hv : (fun l' => mcKD C q * discRep C.ntAtlas i l' η q) =
      fun l' => crd l' (secAt c.fold (C.A.center i) η (T.X.discPt (C.A.center i) (C.A.ε i) q)) :=
    funext fun l' => by
      simp only [discRep]
      rw [← mul_assoc, mcKD_mul_discCut C (by rw [hκ]; exact one_ne_zero), hκ, one_mul]
      rfl
  rw [hpt, hκ, one_mul, hv, ncAny_vec_crd, hD i q hμ]

/-- **The neck pieces on representatives.** -/
lemma mcPcN_rep (hx : IsRep (A := C.ntAtlas) η x)
    (hN : ∀ j (p : ℝ × ℝ), C.A.s0 j + 3 / 8 ≤ p.1 →
      D.G (w, D.U (T.X.polar (C.A.hol j) p) +
          secAt c.fold (C.A.node j) η (T.X.polar (C.A.hol j) p)) -
        D.U (T.X.polar (C.A.hol j) p) = secAt c.fold (C.A.node j) ζ (T.X.polar (C.A.hol j) p))
    (hC : ∀ j, D.G (w, η (C.A.node j)) = ζ (C.A.node j)) (j : Fin C.A.nn) (l : Fin p1mcN) :
    mcPC C 0 (j, l) (mcPc D 0 (w, x)) = crd l (ζ (C.A.node j)) ∧
      (H.val (mcPN C 0 (j, l) (mcPc D 0 (w, x))) : ℝ × ℝ → ℝ) =ᵐ[cyl] mcPcN C ζ j l := by
  set q := mcNq D 0 j w x
  have hq1 : q.1 = w := rfl
  have hc : p1mcC C.δ C.h0 C.hmono 0 q.2.1 = fun l' => crd l' (η (C.A.node j)) :=
    funext fun l' => (hx.2 j l').1
  have hvc : ncAny_vec (p1mcC C.δ C.h0 C.hmono 0 q.2.1) = η (C.A.node j) := by
    rw [hc]; exact ncAny_vec_crd _
  refine ⟨?_, ?_⟩
  · change (p1mcNeck D.G_smooth C.δ C.h0 C.hmono q l : ℝ × H (3 + 0) (mc_hδ C 0)).1 = _
    rw [p1mc_const, hvc, hq1, hC]
  have hU : ∀ᵐ x' ∂cyl, ∀ l', H.val (p1mcU C.δ C.h0 C.hmono 0 q.2.2 l') x' =
      mcLam x'.1 * neckRep C.A j l' D.U x' :=
    ae_all_iff.2 fun l' => by
      filter_upwards [Neck.val_mulHL mcLam (mult_mcLam (3 + 0))
        (ntNeckHL (ξ := D.U) D.U_smooth (mc_neckSymm C) C.δ C.h0 C.hmono 0 (C.hδ 0) j l'),
        (ntMemLp_neckRep D.U_smooth (mc_neckSymm C) j l').coeFn_toLp] with x' h1 h2
      exact h1.trans (by rw [← h2]; rfl)
  have hR : ∀ᵐ x' ∂cyl, ∀ l', H.val (p1mcR C.δ C.h0 C.hmono 0 q.2.1 l') x' =
      mcLam x'.1 * neckRep C.ntAtlas j l' η x' :=
    ae_all_iff.2 fun l' => by
      filter_upwards [Neck.val_mulHL mcLam (mult_mcLam (3 + 0)) (mcPN C 0 (j, l') x),
        (hx.2 j l').2] with x' h1 h2
      exact h1.trans (by rw [← h2]; rfl)
  filter_upwards [Neck.val_mulHL mcM (mult_mcM (3 + 0))
      (mcNo D 0 j w x l : ℝ × H (3 + 0) (mc_hδ C 0)).2, p1mc_val D.G_smooth q l, hU, hR]
    with x' h1 h2 h3 h4
  refine h1.trans ?_
  change mcM x'.1 * H.val (p1mcNeck D.G_smooth C.δ C.h0 C.hmono q l :
    ℝ × H (3 + 0) (mc_hδ C 0)).2 x' = _
  rw [h2, hvc, hq1, hC]
  by_cases hm : mcM x'.1 = 0
  · simp [hm, mcPcN]
  have hs := mcM_pos hm
  have hlb := mcLam_mul hs
  set pol := T.X.polar (C.A.hol j) (x'.1 + C.A.s0 j, x'.2)
  have eU : ∀ l', mcLam x'.1 * neckRep C.A j l' D.U x' = crd l' (D.U pol) := fun l' => by
    simp only [neckRep, neckConst, tcc_const_q, D.U_node, map_zero, sub_zero]
    rw [← mul_assoc, hlb, one_mul]
  have eR : ∀ l', mcLam x'.1 * neckRep C.ntAtlas j l' η x' =
      crd l' (secAt c.fold (C.A.node j) η pol) - crd l' (η (C.A.node j)) := fun l' => by
    simp only [neckRep, neckConst]
    rw [← mul_assoc, hlb, one_mul]
    rfl
  have hv : ∀ l', p1mcC C.δ C.h0 C.hmono 0 q.2.1 l' +
      (H.val (p1mcU C.δ C.h0 C.hmono 0 q.2.2 l') x' +
        H.val (p1mcR C.δ C.h0 C.hmono 0 q.2.1 l') x') =
      crd l' (D.U pol + secAt c.fold (C.A.node j) η pol) := fun l' => by
    rw [congrFun hc l', h3 l', h4 l', eU l', eR l', map_add]; ring
  simp only [hv, ncAny_vec_crd, h3 l, eU l]
  have hN' : D.G (w, D.U pol + secAt c.fold (C.A.node j) η pol) =
      secAt c.fold (C.A.node j) ζ pol + D.U pol :=
    sub_eq_iff_eq_add.1 (hN j (x'.1 + C.A.s0 j, x'.2) (by simp only; linarith))
  simp only [mcPcN]
  change _ = mcM x'.1 * (crd l (secAt c.fold (C.A.node j) ζ pol) - crd l (ζ (C.A.node j)))
  rw [hN', map_add]
  ring

/-- **The pieces of the map are the pieces of `ζ`.** -/
theorem mcPc_rep (hx : IsRep (A := C.ntAtlas) η x)
    (hD : ∀ i q, mcMu C q ≠ 0 →
      D.F i (w, q, secAt c.fold (C.A.center i) η (T.X.discPt (C.A.center i) (C.A.ε i) q)) =
        secAt c.fold (C.A.center i) ζ (T.X.discPt (C.A.center i) (C.A.ε i) q))
    (hN : ∀ j (p : ℝ × ℝ), C.A.s0 j + 3 / 8 ≤ p.1 →
      D.G (w, D.U (T.X.polar (C.A.hol j) p) +
          secAt c.fold (C.A.node j) η (T.X.polar (C.A.hol j) p)) -
        D.U (T.X.polar (C.A.hol j) p) = secAt c.fold (C.A.node j) ζ (T.X.polar (C.A.hol j) p))
    (hC : ∀ j, D.G (w, η (C.A.node j)) = ζ (C.A.node j)) :
    McPcRep C ζ (mcPc D 0 (w, x)) :=
  ⟨fun i l => mcPcDL_rep D w hx hD i l, fun j l => mcPcN_rep D w hx hN hC j l⟩

/-- **The map on representatives**: where the readings of the family send `η` to `ζ` on the
supports of the pieces, `mcPhi D (w, v)` holds the blocks of `ζ`. -/
theorem mcPhi_rep (hx : IsRep (A := C.ntAtlas) η x)
    (hD : ∀ i q, mcMu C q ≠ 0 →
      D.F i (w, q, secAt c.fold (C.A.center i) η (T.X.discPt (C.A.center i) (C.A.ε i) q)) =
        secAt c.fold (C.A.center i) ζ (T.X.discPt (C.A.center i) (C.A.ε i) q))
    (hN : ∀ j (p : ℝ × ℝ), C.A.s0 j + 3 / 8 ≤ p.1 →
      D.G (w, D.U (T.X.polar (C.A.hol j) p) +
          secAt c.fold (C.A.node j) η (T.X.polar (C.A.hol j) p)) -
        D.U (T.X.polar (C.A.hol j) p) = secAt c.fold (C.A.node j) ζ (T.X.polar (C.A.hol j) p))
    (hC : ∀ j, D.G (w, η (C.A.node j)) = ζ (C.A.node j)) :
    IsRep (A := C.ntAtlas) ζ (mcPhi D (w, x)) :=
  mcT_isRep C (mcPc_rep D w hx hD hN hC)

/-- **The identity at `w = 0`**: `mcPhi D (0, v) = v` on `H^{3,δ₀}_c(c*TS²)`. -/
theorem mcPhi_zero (hx : x ∈ ntFu C) : mcPhi D (0, x) = x := by
  obtain ⟨η, -, -, hr⟩ := (mem_ntFu_iff C).1 hx
  have h : IsRep (A := C.ntAtlas) η (mcPhi D (0, x)) :=
    mcPhi_rep D 0 hr (fun i q _ => D.F_zero i q _)
      (fun j p _ => by rw [D.G_zero, add_sub_cancel_left]) (fun j => D.G_zero _)
  exact secRep_unique (A := C.ntAtlas) h hr

end PcRep

/-! ## 2. Families of maps of the fibres -/

section Reads

/-- **The readings of `D` are those of the family `Θ_w`** for `‖w‖ < r` and vectors with
coordinates `< r`: on the discs, on the necks `s ≥ s₀`, and at the nodal points. -/
def MobN.Reads (Θ : (Fin d → ℝ) → T.X.S → E2 → E2) (r : ℝ) : Prop :=
  (∀ i w q v, ‖w‖ < r → q ∈ discD →
    (∀ l, |crd l (secAt c.fold (C.A.center i) (fun _ => v)
      (T.X.discPt (C.A.center i) (C.A.ε i) q))| < r) →
    D.F i (w, q, secAt c.fold (C.A.center i) (fun _ => v)
      (T.X.discPt (C.A.center i) (C.A.ε i) q)) =
      secAt c.fold (C.A.center i) (fun y => Θ w y v) (T.X.discPt (C.A.center i) (C.A.ε i) q)) ∧
  (∀ j w (p : ℝ × ℝ) v, ‖w‖ < r → C.A.s0 j ≤ p.1 →
    (∀ l, |crd l (secAt c.fold (C.A.node j) (fun _ => v) (T.X.polar (C.A.hol j) p))| < r) →
    D.G (w, D.U (T.X.polar (C.A.hol j) p) +
        secAt c.fold (C.A.node j) (fun _ => v) (T.X.polar (C.A.hol j) p)) -
      D.U (T.X.polar (C.A.hol j) p) =
      secAt c.fold (C.A.node j) (fun y => Θ w y v) (T.X.polar (C.A.hol j) p)) ∧
  ∀ j w v, ‖w‖ < r → (∀ l, |crd l v| < r) → D.G (w, v) = Θ w (C.A.node j) v

variable (C) in
/-- **`η` has coordinates `< r`** in the charts of the discs, of the necks and at the nodal
points. -/
def MobSmall (r : ℝ) (η : Section E2 T.X) : Prop :=
  (∀ i q, q ∈ discD → ∀ l, |crd l (secAt c.fold (C.A.center i) η
    (T.X.discPt (C.A.center i) (C.A.ε i) q))| < r) ∧
  (∀ j (p : ℝ × ℝ), C.A.s0 j ≤ p.1 → ∀ l,
    |crd l (secAt c.fold (C.A.node j) η (T.X.polar (C.A.hol j) p))| < r) ∧
  ∀ j l, |crd l (η (C.A.node j))| < r

/-- **Target composition on the blocks**: for readings of a family `Θ_w`, `‖w‖ < r` and `η` with
coordinates `< r`, `mcPhi D (w, v)` holds the blocks of `y ↦ Θ_w(y, η(y))`. -/
theorem mcPhi_target {Θ : (Fin d → ℝ) → T.X.S → E2 → E2} {r : ℝ} (hR : D.Reads Θ r)
    {w : Fin d → ℝ} (hw : ‖w‖ < r) {η : Section E2 T.X} {x : (mcB C) 0}
    (hx : IsRep (A := C.ntAtlas) η x) (hs : MobSmall C r η) :
    IsRep (A := C.ntAtlas) (fun y => Θ w y (η y)) (mcPhi D (w, x)) :=
  mcPhi_rep D w hx
    (fun i q hμ => hR.1 i w q _ hw (mcMu_discD C hμ) (hs.1 i q (mcMu_discD C hμ)))
    (fun j p hp => hR.2.1 j w p _ hw (by linarith) (hs.2.1 j p (by linarith)))
    (fun j => hR.2.2 j w _ hw (hs.2.2 j))

/-- The image lies in `H^{3,δ₀}_c` when the new section is continuous and matching. -/
theorem mcPhi_mem_ntFu {ζ : Section E2 T.X} {w : Fin d → ℝ} {x : (mcB C) 0}
    (hr : IsRep (A := C.ntAtlas) ζ (mcPhi D (w, x))) (hc : IsContSection c.fold ζ)
    (hm : IsMatchingSection T.X ζ) : mcPhi D (w, x) ∈ ntFu C :=
  (mem_ntFu_iff C).2 ⟨ζ, hc, hm, hr⟩

/-- The image lies in `E_c` when moreover the new section vanishes at the stabilization
points. -/
theorem mcPhi_mem_ntEu {ζ : Section E2 T.X} {w : Fin d → ℝ} {x : (mcB C) 0}
    (hr : IsRep (A := C.ntAtlas) ζ (mcPhi D (w, x))) (hc : IsContSection c.fold ζ)
    (hm : IsMatchingSection T.X ζ) (hσ : ∀ l, ζ (C.σ l) = 0) : mcPhi D (w, x) ∈ ntEu C :=
  (mem_ntEu_iff C).2 ⟨ζ, hc, hm, hr, hσ⟩

end Reads

/-! ## 3. On `ℝᵈ × E_c` -/

section Eu

variable (C d) in
/-- The inclusion `ℝᵈ × E_c → ℝᵈ × H^{3,δ₀}_c`. -/
def mcEuIncl : ScOperator ((ScBanach.const (Fin d → ℝ)).prod (ntEuSc C)) (mcSp C d) :=
  (ScOperator.id _).prodMap (p1ncbIncl (nt_isScSubspace_Eu C))

/-- **Target composition is sc-smooth on `ℝᵈ × E_c`.** -/
theorem isScSmooth_mcPhi_Eu :
    IsScSmooth (E := (ScBanach.const (Fin d → ℝ)).prod (ntEuSc C)) (F := mcB C) univ
      (mcPhi D ∘ mcEuIncl C d 0) :=
  (isScSmooth_mcPhi D).comp (isScDomain_univ _) (isScDomain_univ _)
    ((mcEuIncl C d).isScSmooth (isScDomain_univ _)) (mapsTo_univ _ _)

end Eu

/-! ## 4. Witnesses -/

section Witness

variable (C d) in
/-- The identity family. -/
def mcIdN : MobN C d where
  F _ z := z.2.2
  F_smooth _ := contDiff_snd.comp contDiff_snd
  F_zero _ _ _ := rfl
  G z := z.2
  G_smooth := contDiff_snd
  G_zero _ := rfl
  U _ := 0
  U_smooth := contMDiff_const
  U_node _ := rfl

lemma mcIdN_reads (r : ℝ) : (mcIdN C d).Reads (fun _ _ v => v) r :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => by simp [mcIdN],
    fun _ _ _ _ _ => rfl⟩

/-- **The identity family gives the identity** on `H^{3,δ₀}_c`, for every `w`. -/
theorem mcPhi_mcIdN (w : Fin d → ℝ) {x : (mcB C) 0} (hx : x ∈ ntFu C) :
    mcPhi (mcIdN C d) (w, x) = x := by
  obtain ⟨η, -, -, hr⟩ := (mem_ntFu_iff C).1 hx
  have h : IsRep (A := C.ntAtlas) η (mcPhi (mcIdN C d) (w, x)) :=
    mcPhi_rep (mcIdN C d) w hr (fun _ _ _ => rfl) (fun _ _ _ => by simp [mcIdN]) (fun _ => rfl)
  exact secRep_unique (A := C.ntAtlas) h hr

variable (C) in
/-- The fibrewise scaling `Θ_w(y, v) = (1 + w₀) v`, `w ∈ ℝ¹`. -/
def mcSclN : MobN C 1 where
  F _ z := (1 + z.1 0) • z.2.2
  F_smooth _ := ((contDiff_const.add ((contDiff_apply ℝ ℝ 0).comp contDiff_fst)).smul
    (contDiff_snd.comp contDiff_snd))
  F_zero _ _ _ := by simp
  G z := (1 + z.1 0) • z.2
  G_smooth := (contDiff_const.add ((contDiff_apply ℝ ℝ 0).comp contDiff_fst)).smul contDiff_snd
  G_zero _ := by simp
  U _ := 0
  U_smooth := contMDiff_const
  U_node _ := rfl

lemma mcSclN_reads (r : ℝ) : (mcSclN C).Reads (fun w _ v => (1 + w 0) • v) r := by
  refine ⟨fun _ _ _ _ _ _ _ => ?_, fun _ _ _ _ _ _ _ => ?_, fun _ _ _ _ _ => rfl⟩
  · simp only [mcSclN, secAt, map_smul]
  · simp only [mcSclN, secAt, map_smul, zero_add, sub_zero]

/-- **The scaling family on representatives**: `mcPhi (mcSclN C) (w, v)` holds the blocks of
`(1 + w₀) η`, a map which is not the identity for `w₀ ≠ 0`. -/
theorem mcPhi_mcSclN_rep (w : Fin 1 → ℝ) {η : Section E2 T.X} {x : (mcB C) 0}
    (hx : IsRep (A := C.ntAtlas) η x) :
    IsRep (A := C.ntAtlas) (fun y => (1 + w 0) • η y) (mcPhi (mcSclN C) (w, x)) :=
  mcPhi_rep (mcSclN C) w hx (fun _ _ _ => by simp only [mcSclN, secAt, map_smul])
    (fun _ _ _ => by simp only [mcSclN, secAt, map_smul, zero_add, sub_zero])
    (fun _ => rfl)

/-- **The scaling family maps `E_c` to `E_c`**: the scaled section is continuous, matching, and
vanishes at the stabilization points. -/
theorem mcPhi_mcSclN_Eu (w : Fin 1 → ℝ) {x : (mcB C) 0} (hx : x ∈ ntEu C) :
    mcPhi (mcSclN C) (w, x) ∈ ntEu C := by
  obtain ⟨η, hc, hm, hr, hσ⟩ := (mem_ntEu_iff C).1 hx
  refine mcPhi_mem_ntEu (mcSclN C) (mcPhi_mcSclN_rep w hr) (fun y => ?_)
    (fun y y' hn => by simp only [hm y y' hn]) (fun l => by simp only [hσ l, smul_zero])
  simp only [map_smul]
  exact (hc y).const_smul (1 + w 0 : ℝ)

/-- **Witness on `sphTree2`** (the charts at a ghost bubble, centre `ntCentre2 = p1NFold`): a chart
with the local addition `p1NLoc` on which the scaling family gives an sc-smooth map, the identity at
`w = 0` on `H^{3,δ₀}_c`, mapping `E_c` to `E_c`, and multiplying the sections by `1 + w₀`. -/
theorem mcPhi_witness_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2, C.L = p1NLoc ∧
      IsScSmooth (E := mcSp C 1) (F := mcB C) univ (mcPhi (mcSclN C)) ∧
      (∀ x ∈ ntFu C, mcPhi (mcSclN C) (0, x) = x) ∧
      (∀ w, ∀ x ∈ ntEu C, mcPhi (mcSclN C) (w, x) ∈ ntEu C) ∧
      ∀ w (η : Section E2 sphTree2.X) x, IsRep (A := C.ntAtlas) η x →
        IsRep (A := C.ntAtlas) (fun y => (1 + w 0) • η y) (mcPhi (mcSclN C) (w, x)) := by
  obtain ⟨C, -, hL, -⟩ := nt_exists_chart_sphTree2
  exact ⟨C, hL, isScSmooth_mcPhi _, fun x hx => mcPhi_zero _ hx,
    fun w x hx => mcPhi_mcSclN_Eu w hx, fun w η x hr => mcPhi_mcSclN_rep w hr⟩

/-- **Witness on `chain3`** (the corner charts, centre `ntCentre3`): as `mcPhi_witness_sphTree2`. -/
theorem mcPhi_witness_chain3 :
    ∃ C : NTChart chain3 ntCentre3, C.L = p1NLoc ∧
      IsScSmooth (E := mcSp C 1) (F := mcB C) univ (mcPhi (mcSclN C)) ∧
      (∀ x ∈ ntFu C, mcPhi (mcSclN C) (0, x) = x) ∧
      (∀ w, ∀ x ∈ ntEu C, mcPhi (mcSclN C) (w, x) ∈ ntEu C) ∧
      ∀ w (η : Section E2 chain3.X) x, IsRep (A := C.ntAtlas) η x →
        IsRep (A := C.ntAtlas) (fun y => (1 + w 0) • η y) (mcPhi (mcSclN C) (w, x)) := by
  obtain ⟨C, -, hL, -⟩ := nt_exists_chart_chain3
  exact ⟨C, hL, isScSmooth_mcPhi _, fun x hx => mcPhi_zero _ hx,
    fun w x hx => mcPhi_mcSclN_Eu w hx, fun w η x hr => mcPhi_mcSclN_rep w hr⟩

end Witness

end GWMemoir
