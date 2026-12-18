import GWMemoir.P1Cls2
import GWMemoir.P1CptMain3

/-!
# Classification of the solutions of `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the field `uniq` of `P1CptFamilies`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) and
Remark 4.10, Lemma 17.1.15 of the 2021 book (fullness of the model functor): the field `uniq` of
`P1CptFamilies` (`GWMemoir.P1CptMain3`) from the uniqueness of the normal forms
(`p1cls_iso_of_nf`, `GWMemoir.P1Cls2`), in the generic setting of
`memoir_theorem_1_12_p1_of_smooth`.

## The bridge

The classes `π x` live in the orbit space of the model `X_Ψ`; two objects of the model have the
same class iff they are isomorphic in `X_Ψ`.  The model functor `X_Ψ → C` is full (2021
Lemma 17.1.15, `modelFunctor_full`), so an isomorphism in `C` between the underlying objects
gives equal classes.  The objects of `C` are labelled by stable maps (`L.obj`); the label of the
category of all stable maps (`gwLabel`) reflects isomorphisms: an isomorphism of stable maps is a
morphism of `C`.  In the generic setting this is the hypothesis `P1LabelReflIso L`.

## Main results

* `P1LabelReflIso L`: every isomorphism of stable maps `L(a) ≅ L(b)` comes from an isomorphism
  `a ≅ b` in `C`; **`p1cls_labelReflIso_gw`**: `gwLabel` has it;
* **`p1cls_pi_eq_of_iso`**: under `P1LabelReflIso L`, objects `x, y` of the model whose labels are
  isomorphic stable maps have `π x = π y`;
* `p1cls_ev_eq`: the marked values `p1cmEv x` are the marked values of the label;
* **`p1cls_uniq`**: under `P1LabelReflIso L`, if the label of every zero of `∂̄_J` in the model is
  in normal form (`P1ClsNF`, off the small diagonal), then two zeros with the same marked values
  off the small diagonal have the same class: the statement of the field `uniq` of
  `P1CptFamilies`;
* `p1cls_uniq_of_hol`: the same with the normal form asked only of the zeros off the small
  diagonal, in the form in which it is used.

## What the global model has to supply

`p1cls_uniq` asks that the label of every zero off `Δ` be in normal form.  For the objects of the
charts this is `p1cls_sm_chart` (the smooth chart), `p1cls_N0_nf` (the ghost-bubble charts over
`a = 0`, under the `C⁰` conditions of the chart); the objects of the charts over `a ≠ 0` (glued
domains `S_a`) are isomorphic to objects of the smooth chart when they are holomorphic Möbius maps
(`p1nst_iso_iff`), which needs the `C⁰` closeness of the glued map to a Möbius map on `S_a`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization

noncomputable section

namespace GWMemoir

/-! ## 1. Labels reflecting isomorphisms -/

section Label

variable {k : ℕ} {δ : ℝ} {C : GroupoidalCategory.{1}}

/-- **The labels reflect isomorphisms**: an isomorphism of the stable maps `L(a) ≅ L(b)` comes
from an isomorphism `a ≅ b` of `C`. -/
def P1LabelReflIso (L : StableMapLabel omS2 3 k δ C) : Prop :=
  ∀ a b : C.Obj, Nonempty ((L.obj a).Iso (L.obj b)) → C.toGroupoidStr.Isomorphic a b

/-- **The label of the category of all stable maps reflects isomorphisms.** -/
theorem p1cls_labelReflIso_gw (hfin : FiniteIsos' (om := omS2) 3 k δ) :
    P1LabelReflIso (gwLabel hfin) := fun a b h =>
  (gwGroupoid_isomorphic_iff omS2 3 k δ a b).2 h

end Label

/-! ## 2. The model -/

section GW

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {k : ℕ} {δ : ℝ} {k' : ℕ} {δ' : ℝ}
variable {C : GroupoidalCategory.{1}} {U : C.UniformizerConstruction} {CS : CSPred U}
  {h310 : U.HasClassUniformizers} {H : Theorem_3_13 U CS} {hCS : CSClosed U CS}
  {hPF : PointFinite U}
  {h322 : Theorem_3_22 U (gwTransitionData H hCS hPF)}
  {h16 : Theorem_1_6_sc U (gwTransitionData H hCS hPF) h310}
  {hTF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y}
  {hLF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, IsLocallyFaithful Ψ}
  {V : (gwGCT h310 H hCS hPF h322 h16).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (gwPolyfoldConstruction h310 H hCS hPF h322 h16)}
  {h339 : Proposition_3_39 Fb} {L : StableMapLabel omS2 3 k δ C}
  {ιV : FibreRepresentation omS2 3 k δ L V.toBanachFunctor jStd k' δ'} {hd : DbarInDom ιV}
  {c : (ofProposition_3_39 Fb h339).BundleCoveringFamily}

variable (L c) in
/-- **The label of an object of the model**: the stable map `L(Ψ(x))`. -/
abbrev p1clsLab (x : (gwStructure hTF hLF Fb h339 c).A.Obj) : StableMap omS2 3 k δ :=
  L.obj ((gwPolyfoldConstruction h310 H hCS hPF h322 h16).modelObjMap c.base.Ψ x)

/-- **Isomorphic labels give equal classes**: under `P1LabelReflIso L`, objects of the model
whose labels are isomorphic stable maps have the same class (fullness of the model functor,
2021 Lemma 17.1.15). -/
theorem p1cls_pi_eq_of_iso (hL : P1LabelReflIso L) {x y : (gwStructure hTF hLF Fb h339 c).A.Obj}
    (h : Nonempty ((p1clsLab L c x).Iso (p1clsLab L c y))) :
    (gwStructure hTF hLF Fb h339 c).A.X.π x = (gwStructure hTF hLF Fb h339 c).A.X.π y := by
  have hC := hL _ _ h
  have hX := GroupoidFunctor.isomorphic_of_full
    ((gwPolyfoldConstruction h310 H hCS hPF h322 h16).modelFunctor_full c.base.Ψ) hC
  exact (GroupoidStr.π_eq_π_iff _).2 hX

/-- **The marked values of an object of the model are those of its label.** -/
theorem p1cls_ev_eq (x : (gwStructure hTF hLF Fb h339 c).A.Obj) :
    p1cmEv hTF hLF Fb h339 L c x = p1cmObjEv (p1clsLab L c x) := rfl

/-- **The field `uniq` of `P1CptFamilies` from the normal forms**: under `P1LabelReflIso L`, if
the label of every zero of `∂̄_J` in the model whose marked values are off the small diagonal is
in normal form, then two zeros with the same marked values off the small diagonal have the same
class. -/
theorem p1cls_uniq_of_hol (hL : P1LabelReflIso L)
    (hnf : ∀ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c,
      ¬ P1cmDiag (p1cmEv hTF hLF Fb h339 L c x) → P1ClsNF (p1clsLab L c x)) :
    ∀ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c, ∀ y ∈ p1Zeros hTF hLF Fb h339 L ιV hd c,
      p1cmEv hTF hLF Fb h339 L c x = p1cmEv hTF hLF Fb h339 L c y →
        ¬ P1cmDiag (p1cmEv hTF hLF Fb h339 L c x) →
        (gwStructure hTF hLF Fb h339 c).A.X.π x = (gwStructure hTF hLF Fb h339 c).A.X.π y := by
  intro x hx y hy hev hnd
  have hnd' : ¬ P1cmDiag (p1cmEv hTF hLF Fb h339 L c y) := by rwa [← hev]
  exact p1cls_pi_eq_of_iso hL (p1cls_iso_of_nf (hnf x hx hnd) (hnf y hy hnd') hev)

/-- **The field `uniq` of `P1CptFamilies`**, when the label of every zero is in normal form or
over the small diagonal. -/
theorem p1cls_uniq (hL : P1LabelReflIso L)
    (hnf : ∀ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c,
      P1ClsNF (p1clsLab L c x) ∨ P1cmDiag (p1cmEv hTF hLF Fb h339 L c x)) :
    ∀ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c, ∀ y ∈ p1Zeros hTF hLF Fb h339 L ιV hd c,
      p1cmEv hTF hLF Fb h339 L c x = p1cmEv hTF hLF Fb h339 L c y →
        ¬ P1cmDiag (p1cmEv hTF hLF Fb h339 L c x) →
        (gwStructure hTF hLF Fb h339 c).A.X.π x = (gwStructure hTF hLF Fb h339 c).A.X.π y :=
  p1cls_uniq_of_hol hL fun x hx hnd => (hnf x hx).resolve_right hnd

/-- **`P1CptFamilies` with `uniq` from the normal forms**: the families, continuity, solutions
and `diag` fields as given, and `uniq` from `p1cls_uniq`. -/
def p1cls_families
    (Θs : S2 × S2 × S2 → (gwStructure hTF hLF Fb h339 c).A.X.OrbitSpace)
    (Θn : Fin 3 → Fin 3 → S2 × S2 × ℂ → (gwStructure hTF hLF Fb h339 c).A.X.OrbitSpace)
    (Θt : Fin 3 → Fin 3 → ℂ → S2 × ℂ × ℂ → (gwStructure hTF hLF Fb h339 c).A.X.OrbitSpace)
    (Θc : Fin 3 → Fin 3 → Fin 3 → S2 × ℂ × ℂ → (gwStructure hTF hLF Fb h339 c).A.X.OrbitSpace)
    (cont_s : ContinuousOn Θs (p1Conf3 : Set (S2 × S2 × S2)))
    (cont_n : ∀ s m, ContinuousOn (Θn s m) {z | P1cmNDom m z})
    (cont_t : ∀ i j l, ContinuousOn (Θt i j l) {z | P1cmTDom i j l z})
    (cont_c : ∀ m i j, ContinuousOn (Θc m i j) {z | P1cmCDom i j z})
    (sol_s : ∀ p ∈ (p1Conf3 : Set (S2 × S2 × S2)), ∃ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c,
      (gwStructure hTF hLF Fb h339 c).A.X.π x = Θs p ∧ p1cmEv hTF hLF Fb h339 L c x = p)
    (sol_n : ∀ s m z, P1cmNDom m z → ∃ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c,
      (gwStructure hTF hLF Fb h339 c).A.X.π x = Θn s m z ∧
        p1cptNP s (p1cmEv hTF hLF Fb h339 L c x) = p1cmNTrip m z)
    (sol_t : ∀ i j l z, P1cmTDom i j l z → ∃ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c,
      (gwStructure hTF hLF Fb h339 c).A.X.π x = Θt i j l z ∧
        p1cmEv hTF hLF Fb h339 L c x = p1cmTCfg i j l z)
    (sol_c : ∀ m i j z, P1cmCDom i j z → ∃ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c,
      (gwStructure hTF hLF Fb h339 c).A.X.π x = Θc m i j z ∧
        p1cptCP m (p1cmEv hTF hLF Fb h339 L c x) = p1cmCTrip i j z)
    (hL : P1LabelReflIso L)
    (hnf : ∀ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c,
      P1ClsNF (p1clsLab L c x) ∨ P1cmDiag (p1cmEv hTF hLF Fb h339 L c x))
    (diag : ∀ rC > (0 : ℝ), ∃ ρ₁ > (0 : ℝ), ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → ∀ (i j : Fin 3) (q : S2),
      (pt i, pt j, q) ∈ p1Conf3 → ∀ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c,
        p1cmEv hTF hLF Fb h339 L c x = (q, q, q) →
        (∃ κ, P1cptKRegion ρ κ ∧
            (gwStructure hTF hLF Fb h339 c).A.X.π x = Θt i j ((ρ : ℂ))⁻¹ (q, 0, κ)) ∨
          (∃ (m : Fin 3) (a₂ : ℂ), ‖a₂‖ < rC ∧
            (gwStructure hTF hLF Fb h339 c).A.X.π x = Θc m i j (q, 0, a₂))) :
    P1CptFamilies hTF hLF Fb h339 L ιV hd c where
  Θs := Θs
  Θn := Θn
  Θt := Θt
  Θc := Θc
  cont_s := cont_s
  cont_n := cont_n
  cont_t := cont_t
  cont_c := cont_c
  sol_s := sol_s
  sol_n := sol_n
  sol_t := sol_t
  sol_c := sol_c
  uniq := p1cls_uniq hL hnf
  diag := diag

end GW

end GWMemoir
