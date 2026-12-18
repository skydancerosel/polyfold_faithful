import GWMemoir.P1MobCompNRep
import GWMemoir.P1MobComp
import GWMemoir.NTTreeSB
import GWMemoir.FormsDensity

/-!
# Target composition on a tree chart: the pieces and the map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (target
composition in the transitions), §3.1 (pp. 66–68), for a chart `C : NTChart T c` on a tree of
spheres, continuing `GWMemoir.P1MobCompNRep`.

The data `MobN C d` of a target composition read in the charts: on the disc `i` a smooth
`Fᵢ : ℝᵈ × ℝ² × ℝ² → ℝ²` (the new vector at the point `q` of the disc, from the old one), on the
caps a smooth `G : ℝᵈ × ℝ² → ℝ²` read in the chart at `e₂` with the background `U` (the centre in
that chart, `0` at the nodal points), as for one neck block in `GWMemoir.P1MobComp`.

* The pieces on level `n` (`mcPc C D n`): on the disc `i`, `μ · Fᵢ(w, q, κ v / β)` with `v` the disc
  block and the cut-offs `κ = 1` on `supp μ`, read through `sobCompN_compShift`; on the neck `j`
  the neck map `p1mcLvl` of `GWMemoir.P1MobComp` applied to the constant and to `λ` times the
  remainder and the background, and then cut by `m(s)`.
* **`mcPhi C D`**: `(w, v) ↦ mcT C 0 (mcPc C D 0 (w, v))`, and **`isScSmooth_mcPhi`**: it is
  sc-smooth on `ℝᵈ × H^{3,δ₀}_c(c*TS²)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **The data of a target composition read in the charts of a tree chart.** -/
structure MobN (d : ℕ) where
  /-- The reading on the disc `i`: `(w, q, v) ↦ v'`. -/
  F : Fin C.A.nd → (Fin d → ℝ) × (ℝ × ℝ) × E2 → E2
  F_smooth : ∀ i, ContDiff ℝ ∞ (F i)
  F_zero : ∀ i q X, F i (0, q, X) = X
  /-- The reading on the caps, in the chart at `e₂`. -/
  G : (Fin d → ℝ) × E2 → E2
  G_smooth : ContDiff ℝ ∞ G
  G_zero : ∀ X, G (0, X) = X
  /-- The centre in the chart at `e₂`, near the nodal points. -/
  U : T.X.S → E2
  U_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ U
  U_node : ∀ j, U (C.A.node j) = 0

variable {C} {d : ℕ} (D : MobN C d)

/-! ## 1. The disc pieces -/

section Disc

/-- The point coordinates of `y ∈ ℝ^{d+(2+2)}`. -/
def mcZ (y : Fin (d + (2 + p1mcN)) → ℝ) : ℝ × ℝ :=
  (y (Fin.natAdd d (Fin.castAdd p1mcN 0)), y (Fin.natAdd d (Fin.castAdd p1mcN 1)))

/-- The parameter coordinates. -/
def mcW (y : Fin (d + (2 + p1mcN)) → ℝ) : Fin d → ℝ := fun k => y (Fin.castAdd (2 + p1mcN) k)

/-- The vector coordinates. -/
def mcV (y : Fin (d + (2 + p1mcN)) → ℝ) : E2 :=
  ncAny_vec fun l => y (Fin.natAdd d (Fin.natAdd 2 l))

lemma contDiff_mcZ : ContDiff ℝ ∞ (mcZ (d := d)) :=
  (contDiff_apply ℝ ℝ _).prodMk (contDiff_apply ℝ ℝ _)

lemma contDiff_mcW : ContDiff ℝ ∞ (mcW (d := d)) := contDiff_pi.2 fun _ => contDiff_apply ℝ ℝ _

lemma contDiff_mcV : ContDiff ℝ ∞ (mcV (d := d)) :=
  contDiff_ncAny_vec.comp (contDiff_pi.2 fun _ => contDiff_apply ℝ ℝ _)

variable (C) in
/-- **The function composed on the disc `i`, coordinate `l`**: `κ(z) e_l*(Fᵢ(w, z, v))`. -/
def mcGd (i : Fin C.A.nd) (l : Fin p1mcN) (y : Fin (d + (2 + p1mcN)) → ℝ) : ℝ :=
  mcKap C (mcZ y) * crd l (D.F i (mcW y, mcZ y, mcV y))

lemma contDiff_mcGd (i : Fin C.A.nd) (l : Fin p1mcN) : ContDiff ℝ ∞ (mcGd C D i l) :=
  ((contDiff_mcKap C).comp contDiff_mcZ).mul ((crdL l).contDiff.comp
    ((D.F_smooth i).comp (contDiff_mcW.prodMk (contDiff_mcZ.prodMk contDiff_mcV))))

/-- The constant point `(w, 0)`. -/
def mcDc (w : Fin d → ℝ) : Fin (d + (2 + p1mcN)) → ℝ := Fin.append w 0

lemma mcGd_mcDc (i : Fin C.A.nd) (l : Fin p1mcN) (w : Fin d → ℝ) :
    mcGd C D i l (mcDc w) = 0 := by
  have : mcZ (mcDc w) = 0 := by
    simp [mcZ, mcDc]
  simp [mcGd, this, mcKap_zero]

variable (C) in
/-- The point coordinates `χ_P(q) q` on level `n`. -/
def mcAp (n : ℕ) (a : Fin 2) : H (3 + n) (mc_hδ C n) :=
  toHK (contDiff_mcPt a) (tsupport_mcPt a) (3 + n) (mc_hδ C n)

variable (C) in
/-- `κ / β` times the disc block. -/
def mcXv (n : ℕ) (o : Fin C.A.nd × Fin p1mcN) : (mcB C) n →L[ℝ] H (3 + n) (mc_hδ C n) :=
  (idCC.op (3 + n) (mc_hδ C n) (contDiff_mcKD C) (tsupport_mcKD C) (mc_hδ C n)).comp
    (mcPD C n o)

variable (C) in
/-- The shift `(0, χ_P q, κ v / β)`. -/
def mcDR (n : ℕ) (i : Fin C.A.nd) (x : (mcB C) n) : Fin (d + (2 + p1mcN)) → H (3 + n) (mc_hδ C n) :=
  Fin.append 0 (Fin.append (fun a => mcAp C n a) fun l' => mcXv C n (i, l') x)

/-- **The disc piece `(i, l)` on level `n`.** -/
def mcPcDL (n : ℕ) (i : Fin C.A.nd) (l : Fin p1mcN) (w : Fin d → ℝ) (x : (mcB C) n) :
    H (3 + n) (mc_hδ C n) :=
  idCC.op (3 + n) (mc_hδ C n) (contDiff_mcMu C) (tsupport_mcMu_KP C) (mc_hδ C n)
    (SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + n) (mc_hδ C n) (contDiff_mcGd D i l)
      (mcDc w) (mcDR C n i x))

lemma contDiff_mcDR (n : ℕ) (i : Fin C.A.nd) :
    ContDiff ℝ ∞ (mcDR (d := d) C n i) :=
  contDiff_finAppend contDiff_const
    (contDiff_finAppend contDiff_const (contDiff_pi.2 fun l' => (mcXv C n (i, l')).contDiff))

lemma contDiff_mcPcDL (n : ℕ) (i : Fin C.A.nd) (l : Fin p1mcN) :
    ContDiff ℝ ∞ fun q : (Fin d → ℝ) × (mcB C) n => mcPcDL D n i l q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : (Fin d → ℝ) × (mcB C) n =>
      SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + n) (mc_hδ C n) (contDiff_mcGd D i l)
        (mcDc q.1) (mcDR C n i q.2) :=
    ContDiff.comp (g := fun z : (Fin (d + (2 + p1mcN)) → ℝ) ×
        (Fin (d + (2 + p1mcN)) → H (3 + n) (mc_hδ C n)) =>
          SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + n) (mc_hδ C n)
            (contDiff_mcGd D i l) z.1 z.2)
      (f := fun q : (Fin d → ℝ) × (mcB C) n => (mcDc q.1, mcDR C n i q.2))
      (SobCompNC1.sobCompNCk_shift_contDiff (by omega : 3 ≤ 3 + n) (mc_hδ C n)
        (contDiff_mcGd D i l))
      ((contDiff_finAppend contDiff_fst contDiff_const).prodMk
        ((contDiff_mcDR n i).comp contDiff_snd))
  exact (ContinuousLinearMap.contDiff _).comp h1

end Disc

/-! ## 2. The neck pieces -/

section Neck

variable (C) in
lemma mc_neckSymm : NTNeckSymmSmooth C.A := SphTree.ntNeckSymmSmooth T C.hA

/-- The background `λ β e_l*(U ∘ σⱼ)` on level `n`. -/
def mcUb (n : ℕ) (j : Fin C.A.nn) (l : Fin p1mcN) : H (3 + n) (mc_hδ C n) :=
  Neck.mulHL mcLam (mult_mcLam (3 + n))
    (ntNeckHL (ξ := D.U) D.U_smooth (mc_neckSymm C) C.δ C.h0 C.hmono n (C.hδ n) j l)

variable (C) in
/-- `λ` times the remainder of a neck block. -/
def mcRv (n : ℕ) (o : Fin C.A.nn × Fin p1mcN) : (mcB C) n →L[ℝ] H (3 + n) (mc_hδ C n) :=
  (Neck.mulHL mcLam (mult_mcLam (3 + n))).comp (mcPN C n o)

/-- The argument of the neck map of `GWMemoir.P1MobComp` on the neck `j`. -/
def mcNq (n : ℕ) (j : Fin C.A.nn) (w : Fin d → ℝ) (x : (mcB C) n) :
    (p1mcDom d C.δ C.h0 C.hmono) n :=
  (w, (fun l' => ((mcPC C n (j, l') x, mcRv C n (j, l') x) : ℝ × H (3 + n) (mc_hδ C n)),
    fun l' => mcUb D n j l'))

/-- The neck map on the neck `j`. -/
def mcNo (n : ℕ) (j : Fin C.A.nn) (w : Fin d → ℝ) (x : (mcB C) n) :
    (p1mcNB C.δ C.h0 C.hmono) n :=
  p1mcLvl D.G_smooth C.δ C.h0 C.hmono n (mcNq D n j w x)

lemma contDiff_mcNq (n : ℕ) (j : Fin C.A.nn) :
    ContDiff ℝ ∞ fun q : (Fin d → ℝ) × (mcB C) n => mcNq D n j q.1 q.2 := by
  refine contDiff_fst.prodMk (ContDiff.prodMk ?_ contDiff_const)
  refine contDiff_pi.2 fun l' => ?_
  exact (((mcPC C n (j, l')).contDiff.comp contDiff_snd).prodMk
    ((mcRv C n (j, l')).contDiff.comp contDiff_snd))

lemma contDiff_mcNo (n : ℕ) (j : Fin C.A.nn) :
    ContDiff ℝ ∞ fun q : (Fin d → ℝ) × (mcB C) n => mcNo D n j q.1 q.2 :=
  (contDiff_p1mcLvl D.G_smooth C.δ C.h0 C.hmono n).comp (contDiff_mcNq D n j)

end Neck

/-! ## 3. The pieces and the map on each level -/

section Map

/-- The domain `ℝᵈ × H^{3,δ₀}_c(c*TS²)`. -/
abbrev mcSp (C : NTChart T c) (d : ℕ) : ScBanach := (ScBanach.const (Fin d → ℝ)).prod (mcB C)

/-- **The pieces on level `n`.** -/
def mcPc (n : ℕ) (q : (mcSp C d) n) : (mcB C) n :=
  (fun o => mcPcDL D n o.1 o.2 q.1 q.2, fun o =>
    (((mcNo D n o.1 q.1 q.2 o.2 : ℝ × H (3 + n) (mc_hδ C n)).1,
      Neck.mulHL mcM (mult_mcM (3 + n))
        (mcNo D n o.1 q.1 q.2 o.2 : ℝ × H (3 + n) (mc_hδ C n)).2) :
      ℝ × H (3 + n) (mc_hδ C n)))

lemma contDiff_mcPc (n : ℕ) : ContDiff ℝ ∞ (mcPc D n) := by
  refine ContDiff.prodMk (contDiff_pi.2 fun o => contDiff_mcPcDL D n o.1 o.2) ?_
  refine contDiff_pi.2 fun o => ?_
  have h := contDiff_pi.1 (contDiff_mcNo D n o.1) o.2
  exact (contDiff_fst.comp h).prodMk
    ((Neck.mulHL mcM (mult_mcM (3 + n))).contDiff.comp (contDiff_snd.comp h))

/-- **The map on level `n`**: the reassembly of the pieces. -/
def mcPhiL (n : ℕ) (q : (mcSp C d) n) : (mcB C) n := mcT C n (mcPc D n q)

lemma contDiff_mcPhiL (n : ℕ) : ContDiff ℝ ∞ (mcPhiL D n) :=
  (mcT C n).contDiff.comp (contDiff_mcPc D n)

/-- **The map** `(w, v) ↦ mcT C 0 (mcPc C D 0 (w, v))`. -/
abbrev mcPhi : (mcSp C d) 0 → (mcB C) 0 := mcPhiL D 0

end Map

/-! ## 4. The inclusions of the levels and sc-smoothness -/

section Sc

variable (C) in
lemma mc_val_tb (n : ℕ) (u : H (3 + n) (mc_hδ C n)) :
    H.val ((Neck.scCyl C.δ C.h0 C.hmono).toBase n u) = H.val u :=
  Neck.val_toBase C.δ C.h0 C.hmono n u

variable (C) in
lemma mc_toBase_op (n : ℕ) (Dc : ChartChange) {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (haK : tsupport a ⊆ Dc.K) (u : H (3 + n) (mc_hδ C n)) :
    (Neck.scCyl C.δ C.h0 C.hmono).toBase n (Dc.op (3 + n) (mc_hδ C n) ha haK (mc_hδ C n) u) =
      Dc.op (3 + 0) (mc_hδ C 0) ha haK (mc_hδ C 0) ((Neck.scCyl C.δ C.h0 C.hmono).toBase n u) := by
  apply valCLM_injective
  refine (mc_val_tb C n _).trans ((ChartChange.val_op ha haK (mc_hδ C n) u).trans
    (Eq.trans ?_ (ChartChange.val_op ha haK (mc_hδ C 0) _).symm))
  rw [mc_val_tb]

variable (C) in
lemma mc_toBase_mulHL (n : ℕ) {χ : ℝ → ℝ} (hχ : ∀ k, Mult k χ) (u : H (3 + n) (mc_hδ C n)) :
    (Neck.scCyl C.δ C.h0 C.hmono).toBase n (Neck.mulHL χ (hχ (3 + n)) u) =
      Neck.mulHL χ (hχ (3 + 0)) ((Neck.scCyl C.δ C.h0 C.hmono).toBase n u) := by
  apply valCLM_injective
  refine (mc_val_tb C n _).trans ?_
  apply Lp.ext
  filter_upwards [Neck.val_mulHL χ (hχ (3 + n)) u,
    Neck.val_mulHL χ (hχ (3 + 0)) ((Neck.scCyl C.δ C.h0 C.hmono).toBase n u)] with x h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  have e := mc_val_tb C n u
  change χ x.1 * H.val u x = χ x.1 * H.val ((Neck.scCyl C.δ C.h0 C.hmono).toBase n u) x
  rw [e]

lemma mc_toBase_mcAp (n : ℕ) (a : Fin 2) :
    (Neck.scCyl C.δ C.h0 C.hmono).toBase n (mcAp C n a) = mcAp C 0 a := by
  apply valCLM_injective
  exact (mc_val_tb C n _).trans rfl

lemma mc_toBase_mcDR (n : ℕ) (i : Fin C.A.nd) (x : (mcB C) n) (k : Fin (d + (2 + p1mcN))) :
    (Neck.scCyl C.δ C.h0 C.hmono).toBase n (mcDR C n i x k) =
      mcDR C 0 i ((mcB C).toBase n x) k := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [mcDR, Fin.append_left, Pi.zero_apply]
    exact ((Neck.scCyl C.δ C.h0 C.hmono).toBase n).map_zero
  · simp only [mcDR, Fin.append_right]
    refine Fin.addCases (fun a => ?_) (fun l' => ?_) k
    · simp only [Fin.append_left]
      exact mc_toBase_mcAp n a
    · simp only [Fin.append_right, mcXv, ContinuousLinearMap.comp_apply]
      refine (mc_toBase_op C n idCC _ _ _).trans ?_
      congr 1
      apply valCLM_injective
      exact (mc_val_tb C n _).trans (mc_val_toBase_D C n x (i, l')).symm

lemma mc_toBase_mcPcDL (n : ℕ) (i : Fin C.A.nd) (l : Fin p1mcN) (w : Fin d → ℝ)
    (x : (mcB C) n) :
    (Neck.scCyl C.δ C.h0 C.hmono).toBase n (mcPcDL D n i l w x) =
      mcPcDL D 0 i l w ((mcB C).toBase n x) := by
  refine (mc_toBase_op C n idCC (contDiff_mcMu C) (tsupport_mcMu_KP C) _).trans ?_
  refine congrArg _ ((p1mc_toBase_shift C.δ C.h0 C.hmono n _ _ _).trans ?_)
  exact congrArg _ (funext fun k => mc_toBase_mcDR n i x k)

lemma mc_toBase_mcUb (n : ℕ) (j : Fin C.A.nn) (l : Fin p1mcN) :
    (Neck.scCyl C.δ C.h0 C.hmono).toBase n (mcUb D n j l) = mcUb D 0 j l := by
  rw [mcUb, mc_toBase_mulHL C n mult_mcLam]
  congr 1
  apply valCLM_injective
  exact (mc_val_tb C n _).trans rfl

lemma mc_toBase_mcNq (n : ℕ) (j : Fin C.A.nn) (w : Fin d → ℝ) (x : (mcB C) n) :
    (p1mcDom d C.δ C.h0 C.hmono).toBase n (mcNq D n j w x) =
      mcNq D 0 j w ((mcB C).toBase n x) := by
  rw [p1mcDom_toBase]
  refine Prod.ext rfl (Prod.ext (funext fun l' => ?_) (funext fun l' => ?_))
  · change (p1mcNB C.δ C.h0 C.hmono).toBase n _ l' = _
    rw [p1mcNB_toBase_l, p1mc_scCylC_toBase]
    refine Prod.ext (mc_toBase_C C n x (j, l')).symm ?_
    change (Neck.scCyl C.δ C.h0 C.hmono).toBase n (Neck.mulHL mcLam (mult_mcLam (3 + n))
      (mcPN C n (j, l') x)) = Neck.mulHL mcLam (mult_mcLam (3 + 0)) (mcPN C 0 (j, l') _)
    rw [mc_toBase_mulHL C n mult_mcLam]
    congr 1
    apply valCLM_injective
    exact (mc_val_tb C n _).trans (mc_val_toBase_N C n x (j, l')).symm
  · change (p1mcNU C.δ C.h0 C.hmono).toBase n _ l' = _
    exact (congrFun (finPiScale_toBase (fun _ : Fin p1mcN =>
      (Neck.scCyl C.δ C.h0 C.hmono).toScScale) n _) l').trans (mc_toBase_mcUb D n j l')

lemma mc_toBase_mcNo (n : ℕ) (j : Fin C.A.nn) (w : Fin d → ℝ) (x : (mcB C) n) :
    (p1mcNB C.δ C.h0 C.hmono).toBase n (mcNo D n j w x) =
      mcNo D 0 j w ((mcB C).toBase n x) := by
  rw [mcNo, toBase_p1mcLvl, mc_toBase_mcNq]; rfl

lemma mcSp_toBase (n : ℕ) (q : (mcSp C d) n) :
    (mcSp C d).toBase n q = (q.1, (mcB C).toBase n q.2) := by
  rw [ScBanach.prod_toBase, ScBanach.const_toBase]

/-- **The pieces commute with the inclusions of the levels.** -/
theorem toBase_mcPc (n : ℕ) (q : (mcSp C d) n) :
    (mcB C).toBase n (mcPc D n q) = mcPc D 0 ((mcSp C d).toBase n q) := by
  rw [mcSp_toBase]
  have hN : ∀ o : Fin C.A.nn × Fin p1mcN,
      (Neck.scCylC C.δ C.h0 C.hmono).toBase n (mcNo D n o.1 q.1 q.2 o.2) =
        mcNo D 0 o.1 q.1 ((mcB C).toBase n q.2) o.2 := fun o => by
    rw [← mc_toBase_mcNo, p1mcNB_toBase_l]
  refine mc_ext0 C (fun o => ?_) (fun o => ?_) (fun o => ?_)
  · refine (mc_val_toBase_D C n _ o).trans ?_
    change H.val (mcPcDL D n o.1 o.2 q.1 q.2) = H.val (mcPcDL D 0 o.1 o.2 q.1 _)
    rw [← mc_toBase_mcPcDL, mc_val_tb]
  · refine (mc_toBase_C C n _ o).trans ?_
    have h := congrArg Prod.fst (hN o)
    rw [p1mc_scCylC_toBase] at h
    exact h
  · refine (mc_val_toBase_N C n _ o).trans ?_
    have h := congrArg Prod.snd (hN o)
    rw [p1mc_scCylC_toBase] at h
    change H.val (Neck.mulHL mcM (mult_mcM (3 + n)) _) =
      H.val (Neck.mulHL mcM (mult_mcM (3 + 0)) _)
    rw [← h]
    exact (mc_val_tb C n _).symm.trans (congrArg _ (mc_toBase_mulHL C n mult_mcM _))

/-- **The map commutes with the inclusions of the levels.** -/
theorem toBase_mcPhiL (n : ℕ) (q : (mcSp C d) n) :
    (mcB C).toBase n (mcPhiL D n q) = mcPhiL D 0 ((mcSp C d).toBase n q) := by
  rw [mcPhiL, toBase_mcT, toBase_mcPc]; rfl

lemma levelMap_mcPhi (n : ℕ) : levelMap (mcPhi D) n = mcPhiL D n :=
  funext fun q => levelMap_eq_of_toBase_eq (toBase_mcPhiL D n q)

/-- **Target composition on the section space of a tree chart is sc-smooth**: the map
`(w, v) ↦ mcT C 0 (mcPc C D 0 (w, v))` on `ℝᵈ × H^{3,δ₀}_c(c*TS²)`. -/
theorem isScSmooth_mcPhi :
    IsScSmooth (E := mcSp C d) (F := mcB C) univ (mcPhi D) :=
  IsScSmooth.of_contDiffOn_levels (isScDomain_univ _)
    (fun n q _ => ⟨mcPhiL D n q, toBase_mcPhiL D n q⟩)
    fun n => by
      rw [levelMap_mcPhi]
      exact (contDiff_mcPhiL D n).contDiffOn

end Sc

end GWMemoir
