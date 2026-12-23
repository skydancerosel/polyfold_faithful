import GWMemoir.P1Hq4
import GWMemoir.P1UnA8

/-!
# The inputs of Theorem 1.12 on the models

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* `P1hqGood e o w`: the zeros are solutions, the solution set of the data `e` is
  compact, the unperturbed section is in general position, and the family of solutions satisfies
  `P1hqSmall` for the orientation `o`;
* **`p1hq_good`**: this holds on every model `M : P1fbModel`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization Polyfold.EpGroupoid Polyfold.StrongRetr GWMemoir.Neck

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. The models -/

/-- The structure of the bundle of the data `e`. -/
abbrev p1hqStr (e : P1zbDat) := gwStructure (p1g2TF e.D) (p1g2LF e.D)
  (p1ordT.p1gbFb e.D e.In e.h322 e.T e.spec)
  (p1ordT.p1gb_proposition_3_39 e.D e.In e.h322 e.T e.spec)
  (p1ordT.p1gbCover e.D e.In e.h322 e.T e.spec)

/-- The functor `∂̄_J` on the model of the data `e`. -/
abbrev p1hqFun (e : P1zbDat) : (p1hqStr e).A.Obj → (p1hqStr e).A.W :=
  dbarFunctor (p1ordT.p1gbFb e.D e.In e.h322 e.T e.spec)
    (p1ordT.p1gb_proposition_3_39 e.D e.In e.h322 e.T e.spec)
    (p1ordT.p1gbFibRep e.D e.In e.h322 e.T e.spec (p1gbAll_chartCR e.nodal) 2 e.D.d)
    (p1ordT.p1gbFibRep_dbarInDom e.D e.In e.h322 e.T e.spec (p1gbAll_chartCR e.nodal) 2 e.D.d)
    (p1ordT.p1gbCover e.D e.In e.h322 e.T e.spec)

/-- The evaluation maps on the objects of the model of the data `e`. -/
abbrev p1hqEvF (e : P1zbDat) := p1EvF (p1g2TF e.D) (p1g2LF e.D)
  (p1ordT.p1gbFb e.D e.In e.h322 e.T e.spec)
  (p1ordT.p1gb_proposition_3_39 e.D e.In e.h322 e.T e.spec) (p1gbLabel e.D)
  (p1ordT.p1gbCover e.D e.In e.h322 e.T e.spec)

theorem p1hqEvF_smooth (e : P1zbDat) :
    (p1hqStr e).toPolyfoldStructure.X.X.PObj.IsScSmoothMap (powMPolyfold E2 S2 3) (p1hqEvF e) :=
  p1EvF_isScSmoothMap (p1g2TF e.D) (p1g2LF e.D) _ _ (p1gbLabel e.D) _
    (p1inp_evaluation e.D e.In e.h322)

/-- **The inputs of Theorem 1.12 on the data `e`** with the orientation `e.rep o w`: the zeros of
the section are solutions, the solution set is compact, `(∂̄_J, Λ₀)` is in general position, and
there is the family of solutions `P1hqSmall` over `Conf₃`. -/
structure P1hqGood (e : P1zbDat) (o : e.Or) (w : e.Wit o) : Prop where
  sol : ∀ x : (p1hqStr e).A.Obj, p1hqFun e x = fiberZero (p1hqStr e).A.P x →
    P1soSol ((p1g2Psi e.D x.1.down).obj x.2).1
  compact : e.dbar.1.HasCompactSolutionSet
  gp : IsInGeneralPosition (p1hqStr e).A (p1hqFun e) (zeroMultisection (p1hqStr e).A)
  small : ∃ obj, P1hqSmallFor e.D.hAs e.D.GS e.D.δs e.D.h0s e.D.hmonos e.D.rSm_pos e.D.rSm_le e.D.d
    e.D.hδs e.D.rSm_le_reg (p1hqStr e) (p1hqEvF_smooth e) (p1hqFun e) (e.rep o w).o obj

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The inputs of Theorem 1.12 hold on every model**, for every orientation with the conditions of
`P1OriModel`. -/
theorem p1hq_good (M : P1fbModel) (o : M.dat.Or) (w : M.dat.Wit o) : P1hqGood M.dat o w := by
  have hv := (p1na_inv M o w).2
  have htg := p1ordT.p1fin_nf_trGP M.F M.tr.trans M.tr.h322 M.T M.spec 2 M.F.D.d
  obtain ⟨D₀⟩ := p1DiscData_nonempty
  have hbump : M.Z.AdmitsBumpFunctions := (p1na_model_value M o w D₀).1
  have hbd : M.Z.boundary = ∅ := (p1na_model_value M o w D₀).2.1
  refine ⟨fun x hx => (p1ua_nf_iff le_rfl).2 (htg.1 x hx), hv.1, htg.2.2,
    p1ordT.p1inpObj M.F.D M.tr.trans M.tr.h322 M.tr.nodal M.T M.spec, ?_⟩
  p1ord_exact_app (@p1ordT.p1hq_small) M.F.nN M.F.nT M.F.nC M.F.D M.tr.trans M.tr.h322 M.tr.nodal
    M.T M.spec 2 M.F.D.d htg.1 htg.2 o w hbump hbd (p1na_index M o w) hv.2.2.1

end GWMemoir
