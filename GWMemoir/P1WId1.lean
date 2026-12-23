import GWMemoir.P1Fin11

/-!
# The transitions of `W → Z` are the pull-back of `(0,1)`-forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8: the elements
of `W` are the classes of pairs `(α, ξ)`, `ξ` a `(0,1)`-form along the map of `α`, and an
isomorphism `φ` carries `ξ` to `ξ ∘ Tφ⁻¹`) and Theorem 1.10, for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The fibre `L_i(x)` of the bundle over the chart `Ψ_i` is a space of `(0,1)`-forms along the map of
`Ψ_i(x)` through the relation `Rep i x v ξ`, "`v` represents `ξ`", of `p1byReal`.

* `P1WiGeo H T`: `T_{ij}(x, y)` carries the vector of `ξ` to the vector of `ξ ∘ Tf⁻¹` for every
  isomorphism `f : Ψ_i(x) ≅ Ψ_j(y)`;
* **`p1wi_small_geo`**: on families of small size complex linear bundle transitions with this
  property exist;
* **`p1wi_geo_unique`**: they are unique at the pairs of isomorphic points;
* `P1WiForms`, **`p1wi_exists_model`**: a model of `W → Z` with the natural orientation of
  `∂̄_J` whose transitions are the pull-back of forms.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

section Fam

variable {F : P1FinFam} (H : P1fbIn F)

/-- **The fibres of the charts as spaces of `(0,1)`-forms**: `(p1wiReal H).Rep i x v ξ` says that
the vector `v ∈ L_i(x)` represents the form `ξ` along the map of `Ψ_i(x)`. -/
abbrev p1wiReal : P1Bz7Real F.D H.trans H.h322 (p1gbAllB H.nodal) (p1gbAllG H.nodal) :=
  p1byReal F.CF H.trans H.h322 F.hrN F.hrT F.hrC

/-- **The bundle transitions `T` are the pull-back of forms**: whenever `v` represents `ξ` at
`(i, x)` and `f : Ψ_i(x) ≅ Ψ_j(y)`, the vector `T_{ij}(x, y) v` represents `ξ ∘ Tf⁻¹`. -/
def P1WiGeo (T : P1fbCoc H) : Prop :=
  ∀ i j (x : (p1gbΨ F.D H.trans H.h322 i).O) (y : (p1gbΨ F.D H.trans H.h322 j).O),
    (p1wiReal H).Geo x y (T.T i j x y)

/-- **Transitions which are the pull-back of forms agree at the pairs of isomorphic points.** -/
theorem p1wi_geo_unique {T T' : P1fbCoc H} (h : P1WiGeo H T) (h' : P1WiGeo H T') {i j}
    {x : (p1gbΨ F.D H.trans H.h322 i).O} {y : (p1gbΨ F.D H.trans H.h322 j).O}
    (hr : MBRel (p1gbΨ F.D H.trans H.h322) i x j y) : T.T i j x y = T'.T i j x y :=
  ContinuousLinearMap.ext fun v => P1Bz7Real.geo_unique hr (h i j x y) (h' i j x y) v

/-- **Bundle transitions which are the pull-back of forms**, from the local pull-backs of forms
between the nodal charts. -/
theorem p1wi_exists_geo (HL : P1Bz8LocW F.CF H.trans H.h322 F.hrN F.hrT F.hrC (p1wiReal H)) :
    ∃ T : P1fbCoc H, P1fbSpec H T ∧ P1fbCx H T ∧ P1WiGeo H T := by
  obtain ⟨H5, HG⟩ := p1bv_fin_data F H.trans H.h322
  obtain ⟨h1, h2⟩ := p1by_ordTrans' F.CF H.trans H.h322 F.hrN F.hrT F.hrC H5 HG HL
  refine ⟨_, h1, h2, fun i j x y f => ?_⟩
  exact p1bz7_T_geo (p1bt3_fib (p1bt5Charts (TF := F.TF) (CF := F.CF)
      (hzN := p1bz6_zeros H.trans H.h322 F.hrN) (hzT := p1bwT_zeros H.trans H.h322 F.hrT)
      (hzC := p1bw13_zeros F.CF H.trans H.h322 F.hrC) H5))
    (p1bz7_zero (p1bz8Coc HL)) HG (p1bz8_T_geo HL) ((p1bt_rel_iff x y).2 ⟨f⟩) f

end Fam

/-- **Complex linear bundle transitions which are the pull-back of forms exist over `F`.** -/
def P1WiTr (F : P1FinFam) : Prop :=
  ∀ H : P1fbIn F, ∃ T : P1fbCoc H, P1fbSpec H T ∧ P1fbCx H T ∧ P1WiGeo H T

/-- **They exist on all families of small size.** -/
theorem p1wi_small_geo : P1faSmall P1WiTr :=
  p1brc_small_locW.mono fun _ h H => p1wi_exists_geo H (h H.trans H.h322)

/-- **The bundle `W → Z` of the model is the bundle of `(0,1)`-forms**: its transitions are the
pull-back of forms along the isomorphisms of stable maps. -/
def P1WiForms (M : P1fbModel) : Prop := P1WiGeo M.tr M.T

/-- **A model of `W → Z` with the natural orientation of `∂̄_J` whose transitions are the pull-back
of `(0,1)`-forms**, on a family with any further property `P` which holds for small sizes. -/
theorem p1wi_exists_model_of {P : P1FinFam → Prop} (hP : P1faSmall P) (ρ : P1faSize) :
    ∃ M : P1fbModel, P1faFit ρ M.F ∧ M.Oriented ∧ P1WiForms M ∧ P M.F := by
  obtain ⟨F, hF, h1, h2, h3, h4, h5⟩ := (p1fa_small_near.and
    ((p1fb_small_in p1nc1_small_NC p1nc1_small_CC10).and
      (p1wi_small_geo.and (p1oll_ori.and hP)))).exists_fit ρ
  obtain ⟨T, hTr, hJ, hG⟩ := h3 h2
  exact ⟨⟨F, h1, h2, T, hTr, hJ⟩, hF, p1fb_orM_of h2 T hTr (k' := 2) (δ' := F.D.d)
    (p1fb_nodalOr_all h2 T hTr (h4 h2 T hTr hJ) _ _), hG, h5⟩

/-- **A naturally oriented model of `W → Z` whose transitions are the pull-back of
`(0,1)`-forms.** -/
theorem p1wi_exists_model (ρ : P1faSize) :
    ∃ M : P1fbModel, P1faFit ρ M.F ∧ M.Oriented ∧ P1WiForms M := by
  obtain ⟨M, h1, h2, h3, -⟩ := p1wi_exists_model_of (P := fun _ => True)
    (p1wi_small_geo.mono fun _ _ => trivial) ρ
  exact ⟨M, h1, h2, h3⟩

end GWMemoir
