import GWMemoir.P1Na1
import GWMemoir.P1Zb26
import GWMemoir.P1Jc9
import GWMemoir.P1Fin12

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` for the natural orientation, on a model

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101) and Theorem 1.12 (p. 9); 2021 book, Definition 16.6.5 (p. 739).

For a model `M : P1fbModel` of `W → Z` the statements `P1fbModel.StdConcl` and `P1fbModel.JConcl`
are about the orientation `M.orient h`.  Here they are formulated for an orientation `r` of `∂̄_J`,
and proved for every `r` given by a family with the conditions of `P1OriModel`, in particular for
the natural orientation, which is complex at every smooth glued map (`P1zbDat.IsNatural`).

* `P1fbModel.AdmissibleO`, `P1fbModel.StdConclO`, `P1fbModel.JConclO`: the statements for `r`;
  for `r = M.orient h` they are those of `GWMemoir.P1Fin12` and `GWMemoir.P1Jc9` (by `rfl`);
* **`p1na_inv`**: the invariant of `(∂̄_J, r)` on every model;
* **`p1na_std_concl`**, **`p1na_j_concl`**: both conclusions for the natural orientation.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization

noncomputable section

namespace GWMemoir

/-! ## 1. The statements for an orientation `r` -/

namespace P1fbModel

variable (M : P1fbModel) (r : OrientationRep M.dbar)

/-- **An admissible perturbation of `(∂̄_J, r)` for the control pair `(n, U)`** (2021 p. 739), as
`P1fbModel.Admissible`, with the orientation inherited from `r`. -/
def AdmissibleO (n : M.WPt → ℝ) (U : Set M.ZPt) (P : OrientedPerturbation M.dbar.1 5) : Prop :=
  P.IsAdmissible n U ∧
    IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) r P

/-- **The conclusion of Theorem 1.12 for the standard structure and the orientation `r`**, as
`P1fbModel.StdConcl`: `∂Z = ∅`; the solution set of `∂̄_J` is compact and the index is `6`; control
pairs exist; for every control pair admissible perturbations exist, and for all of them and all
smooth `2`-forms `α₁, α₂, α₃` on `S²` the integral of `ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃` over the
perturbed solution set, oriented by `r`, is `∫α₁ · ∫α₂ · ∫α₃`; `ev` takes the class of a stable map
`u` to `(u(z₁), u(z₂), u(z₃))`; every holomorphic stable map of arithmetic genus `0` with three
marked points and class `[ℙ¹]` is isomorphic to an object of `Z`. -/
def StdConclO : Prop :=
  (M.Z.boundary = ∅ ∧ M.dbar.1.HasCompactSolutionSet ∧ Index_4_6 r 6 ∧
    (∃ (n : M.WPt → ℝ) (U : Set M.ZPt), M.dbar.1.ControlsCompactness n U) ∧
    ∀ (n : M.WPt → ℝ) (U : Set M.ZPt), M.dbar.1.ControlsCompactness n U →
      (∃ P, M.AdmissibleO r n U P) ∧ ∀ P, M.AdmissibleO r n U P →
        ∀ (α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2)
          (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)),
          P.integral (ScMap.pullback M.ev 6 (p1fmTau α hα)) = ∏ i, p1fmInt (α i)) ∧
  M.ev.toFun = evOrbit (p1gbLabel M.F.D) ∧
  ∀ α : StableMap omS2 3 3 M.F.D.d, P1soSol α →
    ∃ β : (p1g2Cat M.F.D).Obj, Nonempty (α.Iso β.1)

variable {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) (hJ : P1jcTame J)

/-- **The orientation of `∂̄_J` for `J` which corresponds to `r`** under
`∂̄_J (ψ ∘ α) = dψ ∘ ∂̄_{jStd} α`. -/
def orientJO : OrientationRep (M.dbarJ U hJ) := p1jcOr (M.dbarJ_eq U hJ) r

/-- **An admissible perturbation of `(∂̄_J, r)` for the control pair `(n, V)`**, for `J`. -/
def AdmissibleJO (n : M.WPt → ℝ) (V : Set M.ZPt)
    (P : OrientedPerturbation (M.dbarJ U hJ).1 5) : Prop :=
  P.IsAdmissible n V ∧
    IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) (M.orientJO r U hJ) P

/-- **The conclusion of Theorem 1.12 for `J` and the orientation which corresponds to `r`**, with
the five parts of `P1fbModel.JConcl`. -/
def JConclO : Prop :=
  (M.Z.boundary = ∅ ∧ (M.dbarJ U hJ).1.HasCompactSolutionSet ∧ Index_4_6 (M.orientJO r U hJ) 6 ∧
    (∃ (n : M.WPt → ℝ) (V : Set M.ZPt), (M.dbarJ U hJ).1.ControlsCompactness n V) ∧
    ∀ (n : M.WPt → ℝ) (V : Set M.ZPt), (M.dbarJ U hJ).1.ControlsCompactness n V →
      (∃ P, M.AdmissibleJO r U hJ n V P) ∧ ∀ P, M.AdmissibleJO r U hJ n V P →
        ∀ (α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2)
          (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)),
          P.integral (ScMap.pullback (M.evJ U) 6 (p1fmTau α hα)) = ∏ i, p1fmInt (α i)) ∧
  (∀ (a : (p1g2Cat M.F.D).Obj) (y : a.1.dom.S),
    ((M.jcLabel U hJ).obj a).u y = U.ψ (a.1.u y)) ∧
  (M.evJ U).toFun = evOrbit (M.jcLabel U hJ) ∧
  (∀ a : (p1g2Cat M.F.D).Obj,
    IsContForm ((M.jcLabel U hJ).obj a).u (((M.jcLabel U hJ).obj a).dbar J) →
      (M.jcVal U hJ a = 0 ↔ ((M.jcLabel U hJ).obj a).IsHolomorphic J)) ∧
  ∀ β : StableMap omS2 3 3 M.F.D.d, P1jcSol J β →
    ∃ a : (p1g2Cat M.F.D).Obj, Nonempty (β.Iso ((M.jcLabel U hJ).obj a))

theorem stdConclO_orient (h : M.Oriented) : M.StdConclO (M.orient h) ↔ M.StdConcl h := Iff.rfl

theorem jConclO_orient (h : M.Oriented) : M.JConclO (M.orient h) U hJ ↔ M.JConcl U hJ h := by
  p1ord_kernel_rfl

/-- The conclusion for `jStd` from the invariant. -/
theorem stdConclO_of_inv (hbd : M.Z.boundary = ∅) (h : P1jcInv M.dbar r M.ev) : M.StdConclO r := by
  refine ⟨?_, M.ev_toFun, p1fc_model_solutions M⟩
  p1ord_exact_app
    (fun (a : M.Z.boundary = ∅) (b : P1jcInv M.dbar r M.ev) => And.intro a b) hbd h

/-- The section `∂̄_{jStd}` with the evaluation of the maps `ψ ∘ α`. -/
theorem inv_evO (hJ : P1jcTame J) {r : OrientationRep M.dbar} (h : P1jcInv M.dbar r M.ev) :
    P1jcInv M.dbar r (M.evJ U) :=
  have h1 : P1jcInv M.dbar r (p1jcEv M.ev U) := h.cube U hJ
  h1

/-- The invariant of `∂̄_J` from that of `∂̄_{jStd}`. -/
theorem inv_JO (hJ : P1jcTame J) {r : OrientationRep M.dbar} (h : P1jcInv M.dbar r M.ev) :
    P1jcInv (M.dbarJ U hJ) (M.orientJO r U hJ) (M.evJ U) :=
  P1jcInv.transport (M.dbarJ_eq U hJ) (M.inv_evO U hJ h)

set_option maxHeartbeats 2000000 in -- the model bundle over all charts is large
/-- The conclusion for `J` from the invariant for `jStd`. -/
theorem jConclO_of_inv (hbd : M.Z.boundary = ∅) (h : P1jcInv M.dbar r M.ev) :
    M.JConclO r U hJ := by
  refine ⟨?_, M.jcLabel_u U hJ, M.evJ_toFun U hJ, M.jc_zero_iff U hJ, M.jc_solutions U hJ⟩
  exact ⟨hbd, M.inv_JO U hJ h⟩

end P1fbModel

/-! ## 2. The invariant -/

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- The value `1` for the forms of disc data on a model, for every orientation with the conditions
of `P1OriModel`. -/
theorem p1na_model_value (M : P1fbModel) (o : M.dat.Or) (w : M.dat.Wit o) (τD : P1DiscData) :
    M.bundle.polyfold.AdmitsBumpFunctions ∧ M.bundle.polyfold.boundary = ∅ ∧
      P1Value M.crProps (M.dat.rep o w) M.ev τD 1 ∧ (1 : ℝ) ≠ 0 := by
  p1ord_exact_app p1ordT.p1na_value_fam M.F M.tr.trans M.tr.h322 M.T M.spec 2 M.F.D.d τD o w
    (p1ijt_nodal M.F M.tr.NN M.tr.NC M.tr.TT M.tr.TC M.tr.CC
      (p1pq_nodZ_fin M.F M.tr.NN M.tr.NC M.tr.TT M.tr.TC M.tr.CC) M.T M.spec 2 M.F.D.d M.near)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The index is `6`** on every model, for every orientation with the conditions of
`P1OriModel`. -/
theorem p1na_index (M : P1fbModel) (o : M.dat.Or) (w : M.dat.Wit o) :
    ∀ x ∈ (M.dat.rep o w).a.S.A.X.PObj.smoothSet,
      (M.dat.rep o w).a.S.A.B.IsIndexAt (M.dat.rep o w).a.F x ((6 : ℕ) : ℤ) :=
  p1ordT.p1gb_index_4_6 M.F.D M.tr.trans M.tr.h322 M.T M.spec
    (p1gbAll_chartCR M.tr.nodal) 2 M.F.D.d (M.dat.rep o w)
    (p1ordT.p1na_rep_a M.F.D M.tr.trans M.tr.h322 M.tr.nodal M.T M.spec 2 M.F.D.d o w)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The invariant of `(∂̄_J, r)` on every model**, for every orientation `r` given by a family
with the conditions of `P1OriModel`, and `∂Z = ∅`. -/
theorem p1na_inv (M : P1fbModel) (o : M.dat.Or) (w : M.dat.Wit o) :
    M.Z.boundary = ∅ ∧ P1jcInv M.dbar (M.dat.rep o w) M.ev := by
  have ho := p1ordT.p1na_rep_a M.F.D M.tr.trans M.tr.h322 M.tr.nodal M.T M.spec 2 M.F.D.d o w
  have hidx := p1na_index M o w
  have htg := (p1ordT.p1fin_nf_trGP M.F M.tr.trans M.tr.h322 M.T M.spec 2 M.F.D.d).2
  obtain ⟨D₀⟩ := p1DiscData_nonempty
  have hbump : M.Z.AdmitsBumpFunctions := (p1na_model_value M o w D₀).1
  have hbd : M.Z.boundary = ∅ := (p1na_model_value M o w D₀).2.1
  have hv : ∀ D : P1DiscData, P1Value M.crProps (M.dat.rep o w) M.ev D 1 :=
    fun D => (p1na_model_value M o w D).2.2.1
  obtain ⟨h1, h2, h3⟩ := p1fb_value_all M.crProps hbump hbd (M.dat.rep o w) ho hidx M.ev htg.1
    htg.2 hv
  refine ⟨hbd, ?_⟩
  p1ord_exact_app (@P1jcInv.of_disc _ _ _ _ _ M.bundle M.dbar (M.dat.rep o w) M.ev) hbd h1 hidx h2
    h3

/-! ## 3. The conclusions for the natural orientation -/

/-- **Theorem 1.12 for `jStd` and the natural orientation**, on every model: `M` arbitrary, `r` the
orientation of `∂̄_J` which is complex at every smooth glued map. -/
theorem p1na_std_concl (M : P1fbModel) {r : OrientationRep M.dbar} (hr : M.dat.IsNatural r) :
    M.StdConclO r := by
  obtain ⟨o, w, -, rfl⟩ := hr
  exact M.stdConclO_of_inv _ (p1na_inv M o w).1 (p1na_inv M o w).2

/-- **Theorem 1.12 for `J` and the orientation of `∂̄_J` which corresponds to the natural one**, on
every model and for every biholomorphic map `ψ : (S², jStd) → (S², J)`. -/
theorem p1na_j_concl (M : P1fbModel) {r : OrientationRep M.dbar} (hr : M.dat.IsNatural r)
    {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) (hJ : P1jcTame J) :
    M.JConclO r U hJ := by
  obtain ⟨o, w, -, rfl⟩ := hr
  exact M.jConclO_of_inv _ U hJ (p1na_inv M o w).1 (p1na_inv M o w).2

end GWMemoir
