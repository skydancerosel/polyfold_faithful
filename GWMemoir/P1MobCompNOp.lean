import GWMemoir.P1MobCompNCoef
import GWMemoir.P1NDensOp
import GWMemoir.LevelsNodesOp

/-!
# Target composition on a tree chart: the reassembly operator

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68), for a
chart `C : NTChart T c` on a tree of spheres, continuing `GWMemoir.P1MobCompNCoef`.

The reassembly `mcT C`: a linear sc-operator on the block space `H^{3,δ₀}_c(c*TS²)` of
`C.ntAtlas`, read on tuples of *pieces*: on the disc `i` a piece `μ · e_l*(Γᵢ ζ ∘ discPtᵢ)` with
the radial cut-off `μ = mcMu C`, equal to `1` on `discPtᵢ⁻¹(supp ρᵢ)`, and on the neck `j` the
constant `e_l*(ζ(xⱼ))` and the piece `m(s) (e_l*(Γⱼ ζ ∘ σⱼ(s + s₀, t)) − e_l*(ζ(xⱼ)))` with
`m = 1` on `s ≥ 1/2` (`McPcRep`).  On such a tuple `mcT C` gives the blocks of `ζ`
(`mcT_isRep`, in `GWMemoir.P1MobCompNRep`): the pieces are cut by the partition
`Σᵢ ρᵢ + Σⱼ χⱼ = 1` of `GWMemoir.P1MobCompNData` and moved by the changes of charts.

* `mcT C n`: the operator on level `n`, the sum of the change of atlas between the discs
  (`mcTDDb`) and of the transfers neck → disc (`mcTDNb`), disc → neck (`mcTNDb`) and on each
  neck (`mcTNNb`);
  `toBase_mcT`, `mcTSc` (the sc-operator), `mcTSc_zero`.
* `coeFn_mcT_disc`, `coeFn_mcT_neck`, `mcT_const`: its blocks pointwise.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- The block space of the chart. -/
abbrev mcB : ScBanach := blocks C.A C.δ C.h0 C.hmono

lemma mc_hδ (n : ℕ) : 0 ≤ C.δ n := Neck.δ_nonneg C.δ C.h0 C.hmono n

/-! ## 1. Projections -/

section Proj

/-- The disc block `o` on level `n`. -/
def mcPD (n : ℕ) (o : Fin C.A.nd × Fin (Module.finrank ℝ E2)) :
    (mcB C) n →L[ℝ] H (3 + n) (mc_hδ C n) :=
  (ContinuousLinearMap.proj o).comp (ContinuousLinearMap.fst ℝ _ _)

/-- The remainder of the neck block `o` on level `n`. -/
def mcPN (n : ℕ) (o : Fin C.A.nn × Fin (Module.finrank ℝ E2)) :
    (mcB C) n →L[ℝ] H (3 + n) (mc_hδ C n) :=
  (ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.proj o).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The constant of the neck block `o` on level `n`. -/
def mcPC (n : ℕ) (o : Fin C.A.nn × Fin (Module.finrank ℝ E2)) : (mcB C) n →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.proj o).comp (ContinuousLinearMap.snd ℝ _ _))

lemma mcPD_apply (n : ℕ) (o) (v : (mcB C) n) : mcPD C n o v = v.1 o := rfl

lemma mcPN_apply (n : ℕ) (o) (v : (mcB C) n) :
    mcPN C n o v = (v.2 o : ℝ × H (3 + n) (mc_hδ C n)).2 := rfl

lemma mcPC_apply (n : ℕ) (o) (v : (mcB C) n) :
    mcPC C n o v = (v.2 o : ℝ × H (3 + n) (mc_hδ C n)).1 := rfl

/-- Two level-`0` tuples with the same blocks are equal. -/
lemma mc_ext0 {y y' : (mcB C) 0} (h1 : ∀ o, H.val (y.1 o) = H.val (y'.1 o))
    (h2 : ∀ o, (y.2 o : ℝ × H (3 + 0) (mc_hδ C 0)).1 = (y'.2 o : ℝ × H (3 + 0) (mc_hδ C 0)).1)
    (h3 : ∀ o, H.val (y.2 o : ℝ × H (3 + 0) (mc_hδ C 0)).2 =
      H.val (y'.2 o : ℝ × H (3 + 0) (mc_hδ C 0)).2) : y = y' :=
  Prod.ext (funext fun o => valCLM_injective (h1 o))
    (funext fun o => Prod.ext (h2 o) (valCLM_injective (h3 o)))

lemma mc_val_toBase_D (n : ℕ) (v : (mcB C) n) (o) :
    H.val (mcPD C 0 o ((mcB C).toBase n v)) = H.val (mcPD C n o v) :=
  val_blocks_toBase n v o

lemma mc_val_toBase_N (n : ℕ) (v : (mcB C) n) (o) :
    H.val (mcPN C 0 o ((mcB C).toBase n v)) = H.val (mcPN C n o v) :=
  val_neck_toBase C.δ C.h0 C.hmono n v o

lemma mc_toBase_C (n : ℕ) (v : (mcB C) n) (o) :
    mcPC C 0 o ((mcB C).toBase n v) = mcPC C n o v :=
  const_neck_toBase C.δ C.h0 C.hmono n v o

end Proj

/-! ## 2. The operator on each level -/

section Op

/-- The disc block `(k, l)` of the change of atlas between the discs. -/
def mcTDDb (n : ℕ) (o : Fin C.A.nd × Fin (Module.finrank ℝ E2)) :
    (mcB C) n →L[ℝ] H (3 + n) (mc_hδ C n) :=
  ∑ i, ∑ l', ((mcD C o.1 i).op (3 + n) (mc_hδ C n) (contDiff_mcCDD C o.1 i o.2 l')
    (tsupport_mcCDD C o.1 i o.2 l') (mc_hδ C n)).comp (mcPD C n (i, l'))

/-- The disc block `(k, l)` of the transfer neck → disc. -/
def mcTDNb (n : ℕ) (o : Fin C.A.nd × Fin (Module.finrank ℝ E2)) :
    (mcB C) n →L[ℝ] H (3 + n) (mc_hδ C n) :=
  ∑ j, ∑ a : Fin 2, ∑ l', ((mcDn C o.1 j a).op (3 + n) (mc_hδ C n)
      (contDiff_mcCDN C o.1 j a o.2 l') (tsupport_mcCDN C o.1 j a o.2 l') (mc_hδ C n)).comp
        ((Neck.shH 0 (thetaN a)).comp (mcPN C n (j, l'))) +
    ∑ j, ∑ l', (mcPC C n (j, l')).smulRight
      (toHK (contDiff_mcCDN0 C o.1 j o.2 l') (tsupport_mcCDN0 C o.1 j o.2 l') (3 + n) (mc_hδ C n))

/-- The remainder of the neck block `(j, l)` of the transfer disc → neck. -/
def mcTNDb (n : ℕ) (o : Fin C.A.nn × Fin (Module.finrank ℝ E2)) :
    (mcB C) n →L[ℝ] H (3 + n) (mc_hδ C n) :=
  ∑ i, ∑ a : Fin 2, ∑ l', (Neck.shH (-C.A.s0 o.1) 0).comp ((Neck.shH 0 (thetaN a)).comp
    (((mcDd C o.1 i a).op (3 + n) (mc_hδ C n) (contDiff_mcCND C o.1 i a o.2 l')
      (tsupport_mcCND C o.1 i a o.2 l') (mc_hδ C n)).comp (mcPD C n (i, l'))))

/-- The remainder of the neck block `(j, l)` of the transfer on the neck `j`. -/
def mcTNNb (n : ℕ) (o : Fin C.A.nn × Fin (Module.finrank ℝ E2)) :
    (mcB C) n →L[ℝ] H (3 + n) (mc_hδ C n) :=
  (Neck.mulHL (mcBX (C.A.s0 o.1)) (mult_mcBX _ (3 + n))).comp (mcPN C n o) +
    (mcPC C n o).smulRight (toH (3 + n) (mc_hδ C n) (isTest_mcCst (C.A.s0 o.1)))

/-- **The reassembly operator on level `n`**: on the disc block `o` the change of atlas between
the discs plus the transfer neck → disc, on the neck block `o` the same constant and the transfers
disc → neck and on the neck. -/
def mcT (n : ℕ) : (mcB C) n →L[ℝ] (mcB C) n :=
  (ContinuousLinearMap.pi fun o => mcTDDb C n o + mcTDNb C n o).prod
    (ContinuousLinearMap.pi fun o => (mcPC C n o).prod (mcTNDb C n o + mcTNNb C n o))

lemma mcT_disc (n : ℕ) (v : (mcB C) n) (o) :
    H.val ((mcT C n v).1 o) = H.val (mcTDDb C n o v) + H.val (mcTDNb C n o v) := rfl

lemma mcT_const (n : ℕ) (v : (mcB C) n) (o) :
    ((mcT C n v).2 o : ℝ × H (3 + n) (mc_hδ C n)).1 = mcPC C n o v := rfl

lemma mcT_rem (n : ℕ) (v : (mcB C) n) (o) :
    ((mcT C n v).2 o : ℝ × H (3 + n) (mc_hδ C n)).2 = mcTNDb C n o v + mcTNNb C n o v := rfl

end Op

/-! ## 3. The blocks pointwise -/

section Pointwise

variable (n : ℕ) (v : (mcB C) n)

/-- The shift-rotation on representatives. -/
lemma mc_coeFn_shH {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (R ϑ : ℝ) (u : H k hd) :
    (H.val (Neck.shH R ϑ u) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => H.val u (Neck.shT R ϑ x) :=
  Neck.val_shH R ϑ u

/-- The value of a sum of operators, pointwise. -/
lemma mc_coeFn_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {d : ℝ}
    {hd : 0 ≤ d} {ι : Type*} [Fintype ι] (L : ι → V →L[ℝ] H k hd) (w : V)
    {g : ι → ℝ × ℝ → ℝ} (h : ∀ i, (H.val (L i w) : ℝ × ℝ → ℝ) =ᵐ[cyl] g i) :
    (H.val ((∑ i, L i) w) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => ∑ i, g i x := by
  rw [ContinuousLinearMap.sum_apply]
  filter_upwards [coeFn_sumH (k := k) (hd := hd) Finset.univ fun i => L i w,
    (Finset.eventually_all Finset.univ).2 fun i _ => h i] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun i hi => h2 i hi

/-- The value of a sum of two operators, pointwise. -/
lemma mc_coeFn_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {d : ℝ}
    {hd : 0 ≤ d} (L L' : V →L[ℝ] H k hd) (w : V) {g g' : ℝ × ℝ → ℝ}
    (h : (H.val (L w) : ℝ × ℝ → ℝ) =ᵐ[cyl] g) (h' : (H.val (L' w) : ℝ × ℝ → ℝ) =ᵐ[cyl] g') :
    (H.val ((L + L') w) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => g x + g' x := by
  rw [ContinuousLinearMap.add_apply]
  change ((H.val (L w) + H.val (L' w) : Lp ℝ 2 cyl) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
  filter_upwards [Lp.coeFn_add (H.val (L w)) (H.val (L' w)), h, h'] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]

/-- `c ↦ c · F` pointwise. -/
lemma mc_coeFn_smulRight {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {d : ℝ}
    {hd : 0 ≤ d} (f : V →L[ℝ] ℝ) (u : H k hd) (w : V) {g : ℝ × ℝ → ℝ}
    (h : (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] g) :
    (H.val (f.smulRight u w) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => f w * g x := by
  rw [ContinuousLinearMap.smulRight_apply]
  change ((f w • H.val u : Lp ℝ 2 cyl) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
  filter_upwards [Lp.coeFn_smul (f w) (H.val u), h] with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]

lemma coeFn_mcTDDb (o : Fin C.A.nd × Fin (Module.finrank ℝ E2)) :
    (H.val (mcTDDb C n o v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ∑ i, ∑ l', mcCDD C o.1 i o.2 l' x * H.val (mcPD C n (i, l') v) ((mcD C o.1 i).ψ x) :=
  mc_coeFn_sum _ v fun i => mc_coeFn_sum _ v fun l' =>
    ChartChange.coeFn_op (contDiff_mcCDD C o.1 i o.2 l') (tsupport_mcCDD C o.1 i o.2 l') _ _

lemma coeFn_mcTDNb (o : Fin C.A.nd × Fin (Module.finrank ℝ E2)) :
    (H.val (mcTDNb C n o v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ∑ j, ∑ a : Fin 2, ∑ l', mcCDN C o.1 j a o.2 l' x *
          H.val (mcPN C n (j, l') v)
            (Neck.shT 0 (thetaN a) ((mcDn C o.1 j a).ψ x)) +
        ∑ j, ∑ l', mcPC C n (j, l') v * mcCDN0 C o.1 j o.2 l' x := by
  refine mc_coeFn_add _ _ v
    (mc_coeFn_sum _ v fun j => mc_coeFn_sum _ v fun a => mc_coeFn_sum _ v fun l' => ?_)
    (mc_coeFn_sum _ v fun j => mc_coeFn_sum _ v fun l' =>
      mc_coeFn_smulRight _ _ v (val_toHK _ _ _ _))
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply]
  exact (ChartChange.coeFn_op (contDiff_mcCDN C o.1 j a o.2 l') (tsupport_mcCDN C o.1 j a o.2 l')
    _ _).trans
    ((mcDn C o.1 j a).comp_congr (tsupport_mcCDN C o.1 j a o.2 l')
      (mc_coeFn_shH 0 (thetaN a) _))

lemma coeFn_mcTNDb (o : Fin C.A.nn × Fin (Module.finrank ℝ E2)) :
    (H.val (mcTNDb C n o v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ∑ i, ∑ a : Fin 2, ∑ l', (fun y => mcCND C o.1 i a o.2 l' y *
        H.val (mcPD C n (i, l') v) ((mcDd C o.1 i a).ψ y))
          (Neck.shT 0 (thetaN a) (Neck.shT (-C.A.s0 o.1) 0 x)) := by
  refine mc_coeFn_sum _ v fun i => mc_coeFn_sum _ v fun a => mc_coeFn_sum _ v fun l' => ?_
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply]
  have h1 := (ChartChange.coeFn_op (contDiff_mcCND C o.1 i a o.2 l')
    (tsupport_mcCND C o.1 i a o.2 l') (mc_hδ C n) (v.1 (i, l')))
  have h2 := (mc_coeFn_shH 0 (thetaN a) _).trans
    ((Neck.measurePreserving_shT 0 (thetaN a)).quasiMeasurePreserving.ae_eq_comp h1)
  exact (mc_coeFn_shH (-C.A.s0 o.1) 0 _).trans
    ((Neck.measurePreserving_shT (-C.A.s0 o.1) 0).quasiMeasurePreserving.ae_eq_comp h2)

lemma coeFn_mcTNNb (o : Fin C.A.nn × Fin (Module.finrank ℝ E2)) :
    (H.val (mcTNNb C n o v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      mcBX (C.A.s0 o.1) x.1 * H.val (mcPN C n o v) x +
        mcPC C n o v * mcCst (C.A.s0 o.1) x :=
  mc_coeFn_add _ _ v (Neck.val_mulHL _ (mult_mcBX _ _) _)
    (mc_coeFn_smulRight _ _ v (MemLp.coeFn_toLp ((isTest_mcCst _).memLp 2)))

/-- **The disc blocks of `mcT` pointwise.** -/
lemma coeFn_mcT_disc (o : Fin C.A.nd × Fin (Module.finrank ℝ E2)) :
    (H.val ((mcT C n v).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ∑ i, ∑ l', mcCDD C o.1 i o.2 l' x * H.val (mcPD C n (i, l') v) ((mcD C o.1 i).ψ x) +
        (∑ j, ∑ a : Fin 2, ∑ l', mcCDN C o.1 j a o.2 l' x *
          H.val (mcPN C n (j, l') v)
            (Neck.shT 0 (thetaN a) ((mcDn C o.1 j a).ψ x)) +
        ∑ j, ∑ l', mcPC C n (j, l') v * mcCDN0 C o.1 j o.2 l' x) := by
  change ((H.val (mcTDDb C n o v) + H.val (mcTDNb C n o v) : Lp ℝ 2 cyl) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
  filter_upwards [Lp.coeFn_add (H.val (mcTDDb C n o v)) (H.val (mcTDNb C n o v)),
    coeFn_mcTDDb C n v o, coeFn_mcTDNb C n v o] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]

/-- **The remainders of the neck blocks of `mcT` pointwise.** -/
lemma coeFn_mcT_neck (o : Fin C.A.nn × Fin (Module.finrank ℝ E2)) :
    (H.val ((mcT C n v).2 o : ℝ × H (3 + n) (mc_hδ C n)).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ∑ i, ∑ a : Fin 2, ∑ l', (fun y => mcCND C o.1 i a o.2 l' y *
        H.val (mcPD C n (i, l') v) ((mcDd C o.1 i a).ψ y))
          (Neck.shT 0 (thetaN a) (Neck.shT (-C.A.s0 o.1) 0 x)) +
      (mcBX (C.A.s0 o.1) x.1 * H.val (mcPN C n o v) x +
        mcPC C n o v * mcCst (C.A.s0 o.1) x) := by
  change ((H.val (mcTNDb C n o v) + H.val (mcTNNb C n o v) : Lp ℝ 2 cyl) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
  filter_upwards [Lp.coeFn_add (H.val (mcTNDb C n o v)) (H.val (mcTNNb C n o v)),
    coeFn_mcTNDb C n v o, coeFn_mcTNNb C n v o] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]

end Pointwise

/-! ## 4. The sc-operator -/

section Sc

/-- **`mcT` commutes with the inclusions of the levels.** -/
theorem toBase_mcT (n : ℕ) (v : (mcB C) n) :
    (mcB C).toBase n (mcT C n v) = mcT C 0 ((mcB C).toBase n v) := by
  refine mc_ext0 C (fun o => ?_) (fun o => ?_) (fun o => ?_)
  · refine (mc_val_toBase_D C n (mcT C n v) o).trans ?_
    apply Lp.ext
    filter_upwards [coeFn_mcT_disc C n v o, coeFn_mcT_disc C 0 ((mcB C).toBase n v) o]
      with x h1 h2
    refine h1.trans (Eq.trans ?_ h2.symm)
    simp only [mc_val_toBase_D, mc_val_toBase_N, mc_toBase_C]
  · exact (mc_toBase_C C n (mcT C n v) o).trans
      ((mcT_const C n v o).trans ((mc_toBase_C C n v o).symm.trans (mcT_const C 0 _ o).symm))
  · refine (mc_val_toBase_N C n (mcT C n v) o).trans ?_
    apply Lp.ext
    filter_upwards [coeFn_mcT_neck C n v o, coeFn_mcT_neck C 0 ((mcB C).toBase n v) o]
      with x h1 h2
    refine h1.trans (Eq.trans ?_ h2.symm)
    simp only [mc_val_toBase_D, mc_val_toBase_N, mc_toBase_C]

/-- **The reassembly as an sc-operator.** -/
def mcTSc : ScOperator (mcB C) (mcB C) :=
  IsScOperator.toScOperator (T₀ := mcT C 0) fun n => ⟨mcT C n, toBase_mcT C n⟩

lemma mcTSc_zero : mcTSc C 0 = mcT C 0 := IsScOperator.toScOperator_zero _

end Sc


end GWMemoir
