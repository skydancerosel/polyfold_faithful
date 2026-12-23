import GWMemoir.P1Zb13
import GWMemoir.P1WId1

/-!
# The models of `W → Z` as families on the chosen tree charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.8, 1.10, 1.11
(pp. 8–9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

A model `M : P1fbModel` and a family `X : P1zbFam` with transitions `τ : P1zbTr X H` both give a
family of charts with bundle data and bundle transitions; `P1zbDat` collects these.

* `P1zbDat`, `P1fbModel.dat`, `P1zbTr.dat`; `P1zbDat.bundle`, `P1zbDat.dbar`, `P1zbDat.ev`: the
  strong bundle `W → Z`, its section `∂̄_J` and the evaluation maps, which are those of `M`
  (`P1fbModel.dat_bundle`, …) and of `τ`, by definition;
* **`p1zb_dat_of_model`**: below a size, every model whose transitions are the pull-back of
  `(0,1)`-forms has the data of a family `X` with transitions `τ`, and `X` satisfies the conditions
  of the comparison and contains all solutions.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open GWMemoir.Neck

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. The data -/

/-- **A family of charts with bundle data and bundle transitions.** -/
structure P1zbDat where
  nN : ℕ
  nT : ℕ
  nC : ℕ
  D : P1GData2 nN nT nC
  NF : P1GBNFit D
  TF : P1GBTFit D
  CF : P1GBCFit D
  hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF
  hrT : ∀ j, D.rT j ≤ p1bwTRad TF
  hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D
  In : P1G2TransIn D
  h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)
  T : MBCocycle (p1gbΨ D In h322) (p1gbAllB (p1bw13Nodal CF In h322 hrN hrT hrC))
  spec : P1ordTrans D In h322 (p1gbAllB (p1bw13Nodal CF In h322 hrN hrT hrC))
    (p1gbAllG (p1bw13Nodal CF In h322 hrN hrT hrC)) T

namespace P1zbDat

variable (e : P1zbDat)

/-- The bundle data on the nodal charts. -/
abbrev nodal : P1GBNodal e.D e.In e.h322 := p1bw13Nodal e.CF e.In e.h322 e.hrN e.hrT e.hrC

/-- The strong bundle `W → Z`. -/
abbrev bundle := gwBundle (p1g2TF e.D) (p1g2LF e.D)
  (p1ordT.p1gbFb e.D e.In e.h322 e.T e.spec) (p1ordT.p1gb_proposition_3_39 e.D e.In e.h322 e.T e.spec)
  (p1ordT.p1gbCover e.D e.In e.h322 e.T e.spec)

/-- The points of `Z`. -/
abbrev ZPt : Type 1 := (p1g2GCT e.D e.In e.h322).toGroupoidStr.OrbitSpace

/-- The points of `W`. -/
abbrev WPt : Type 1 := (mbMu (p1gb_hcov e.D e.In e.h322) e.T).groupoid.OrbitSpace

/-- The projection `|W| → |Z|`. -/
def proj : e.WPt → e.ZPt := (mbMu (p1gb_hcov e.D e.In e.h322) e.T).proj.orbitMap

/-- The topology of `|Z|`. -/
@[reducible] def topZ : TopologicalSpace e.ZPt :=
  (basicOf _ (p1g2TD e.D e.In)).natTop (p1g2_hasClassUniformizers e.D)

/-- The topology of `|W|`. -/
@[reducible] def topW : TopologicalSpace e.WPt := mbTopE (p1gb_hcov e.D e.In e.h322) e.T

/-- **The sc-Fredholm section `∂̄_J`.** -/
abbrev dbar : FredholmSection e.bundle :=
  dbarSection (p1g2TF e.D) (p1g2LF e.D) _ _ _ _ _
    (p1ordT.p1gb_crProps e.D e.In e.h322 e.T e.spec (p1gbAll_chartCR e.nodal) 2 e.D.d)

/-- The map `|Z| → |W|` of the section `∂̄_J`. -/
abbrev sec := ScSection.toFun e.dbar.1

/-- **The evaluation maps `Z → (S²)³`.** -/
abbrev ev : ScMap e.bundle.polyfold (powClass E2 S2 3) := gwEv (p1inp_evaluation e.D e.In e.h322) _

/-- `∂̄_J` has the natural orientation. -/
abbrev Oriented : Prop := p1ordT.P1OriModel e.D e.In e.h322 e.nodal e.T e.spec 2 e.D.d

/-- **The natural orientation of `∂̄_J`.** -/
abbrev orient (h : e.Oriented) : OrientationRep e.dbar :=
  p1ordT.p1oriRep e.D e.In e.h322 e.nodal e.T e.spec 2 e.D.d h

end P1zbDat

/-- The data of a model. -/
def P1fbModel.dat (M : P1fbModel) : P1zbDat :=
  ⟨M.F.nN, M.F.nT, M.F.nC, M.F.D, M.F.NF, M.F.TF, M.F.CF, M.F.hrN, M.F.hrT, M.F.hrC, M.tr.trans,
    M.tr.h322, M.T, M.spec⟩

theorem P1fbModel.dat_bundle (M : P1fbModel) : M.dat.bundle = M.bundle := rfl

theorem P1fbModel.dat_dbar (M : P1fbModel) : M.dat.dbar = M.dbar := rfl

theorem P1fbModel.dat_ev (M : P1fbModel) : M.dat.ev = M.ev := rfl

theorem P1fbModel.dat_oriented (M : P1fbModel) : M.dat.Oriented = M.Oriented := rfl

theorem P1fbModel.dat_orient (M : P1fbModel) (h : M.Oriented) :
    M.dat.orient h = M.orient h := rfl

/-- The data of a family with transitions. -/
def P1zbTr.dat {X : P1zbFam} {H : P1zbIn X} (τ : P1zbTr X H) : P1zbDat :=
  ⟨X.nN, X.nT, X.nC, X.F, X.NF, X.TF, X.CF, X.hrN, X.hrT, X.hrC, H.choose, H.choose_spec, τ.T,
    τ.spec⟩

/-! ## 2. The models of small size -/

lemma P1zbFam.NF_eq (X : P1zbFam) (N : P1GBNFit X.F) (h : N.C = p1mob8CN) : N = X.NF := by
  obtain ⟨C, _, _, _, _, _, _, _⟩ := N
  dsimp only at h
  subst h
  rfl

/-- Data on the family `X` are those of transitions on `X`. -/
theorem p1zb_dat_aux (X : P1zbFam) (D : P1GData2 X.nN X.nT X.nC) (e : X.F = D) (NF : P1GBNFit D)
    (TF : P1GBTFit D) (CF : P1GBCFit D) (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF)
    (hrT : ∀ j, D.rT j ≤ p1bwTRad TF) (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D) (In : P1G2TransIn D)
    (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
    (T : MBCocycle (p1gbΨ D In h322) (p1gbAllB (p1bw13Nodal CF In h322 hrN hrT hrC)))
    (spec : P1ordTrans D In h322 (p1gbAllB (p1bw13Nodal CF In h322 hrN hrT hrC))
      (p1gbAllG (p1bw13Nodal CF In h322 hrN hrT hrC)) T)
    (geo : ∀ i j x y, (p1byReal CF In h322 hrN hrT hrC).Geo x y (T.T i j x y))
    (hC : NF.C = p1mob8CN) :
    ∃ (H : P1zbIn X) (τ : P1zbTr X H), τ.dat =
      ⟨X.nN, X.nT, X.nC, D, NF, TF, CF, hrN, hrT, hrC, In, h322, T, spec⟩ := by
  subst e
  obtain rfl := X.NF_eq NF hC
  exact ⟨⟨In, h322⟩, ⟨T, spec, geo⟩, rfl⟩

/-- **The models below a size are families on the chosen tree charts**: for every size `σ` of the
comparison there is a size `σ'` such that every model which fits `σ'` and whose transitions are the
pull-back of `(0,1)`-forms has the data of transitions `τ` on a family `X` which satisfies the
conditions of the comparison for `σ` and contains all solutions. -/
theorem p1zb_dat_of_model (σ : P1zbSz) : ∃ σ' : P1faSize, ∀ M : P1fbModel, P1faFit σ' M.F →
    P1WiForms M → ∃ (X : P1zbFam) (_ : P1zbAdm σ X) (H : P1zbIn X) (τ : P1zbTr X H),
      τ.dat = M.dat ∧ P1zfAll X.F := by
  let σ₁ : P1faSize :=
    { N := fun _ c => min (σ.N c) p1zbRN
      T := fun _ c => min (σ.T c) p1zbRT
      C := fun _ c => min (σ.C c) p1zbRC
      reg := fun _ => 1
      d := fun _ => 1
      hN := fun _ c => lt_min (σ.hN c) p1zbRN_pos
      hT := fun _ c _ _ => lt_min (σ.hT c) p1zbRT_pos
      hC := fun _ c => lt_min (σ.hC c) p1zbRC_pos
      hreg := fun _ _ _ => one_pos
      hd := fun _ => one_pos }
  obtain ⟨σ₂, h₂⟩ := p1ua_small_mem
  refine ⟨σ₁.inf σ₂, fun M hM hG => ?_⟩
  have h₁ := hM.left
  let X : P1zbFam := ⟨p1zfOf M.F hM, fun s j => (h₁.rN s j).trans (min_le_right _ _),
    fun j => (h₁.rT j).trans (min_le_right _ _), fun s j => (h₁.rC s j).trans (min_le_right _ _),
    fun j κ hκ => by
      have h := h₁.ΛT j hκ
      rwa [mem_ball, dist_eq_norm] at h⟩
  have e : X.F = M.F.D := p1zfOf_E M.F hM
  have hmid : P1zbMid X := by
    unfold P1zbMid
    rw [e]
    exact M.F.mid
  have hall : P1zfAll X.F := by
    rw [e]
    exact h₂ M.F hM.right
  obtain ⟨H, τ, h⟩ := p1zb_dat_aux X M.F.D e M.F.NF M.F.TF M.F.CF M.F.hrN M.F.hrT M.F.hrC
    M.tr.trans M.tr.h322 M.T M.spec hG hM.CN
  exact ⟨X, ⟨⟨fun s j => (h₁.rN s j).trans (min_le_left _ _),
    fun j => (h₁.rT j).trans (min_le_left _ _), fun s j => (h₁.rC s j).trans (min_le_left _ _)⟩,
    hmid⟩, H, τ, h, hall⟩

end GWMemoir
