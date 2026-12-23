import GWMemoir.P1Hp5

/-!
# The natural orientation of `∂̄_J` over the space `Z` of all stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: `∂̄_J` has a natural orientation), for the family of charts with bundle data of
`GWMemoir.P1hmZH` and a locally finite shrinking `S` of it.

* **`p1hp_restr_cmp`**: the inclusion of an open part of a chart is a comparison with forms;
* `p1hmZA_or`: `P1hpOr` for the charts gives it for the shrunk charts;
* `P1hpZOr`, **`P1hpZNat`**, **`p1hpZ_exists`**, **`p1hpZ_unique`**, **`p1hpZ_inv`**: the natural
  orientation on the model of `W → Z`, its existence, uniqueness and invariance;
* **`p1hpZ_rep`**: the orientation of the section `p1hmZDbar`; **`p1hpZ_exists_or`**: it exists;
* **`p1hpZ_rd_big`**: read over the shrunk chart `V_i ⊆ O_i` it is the restriction of the natural
  orientation over the whole chart `O_i`;
* **`p1hpZ_shr_agree`**: the natural orientations for two shrinkings agree under every comparison
  of their charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

variable {d : ℝ}

/-! ## 1. The inclusion of an open part -/

section Incl

variable {B : P1zbB d} (V : Set B.O) [Nonempty V] (hV : IsOpen V)

/-- The inclusion of the restriction as a local strong bundle isomorphism. -/
def p1hpInc : StrongBundle.LocalIso (p1hmBR B V hV).B B.B univ V :=
  have : ParacompactSpace V := B.P.paracompactSpace_subtype V
  have : ParacompactSpace (pullbackSpace B.p (Subtype.val : V → B.O)) :=
    paracompactSpace_pullbackSpace (B.P.restrictOpen hV) B.B
  B.B.restrictIso hV

theorem p1hpInc_ϕ (v : V) : (p1hpInc V hV).ϕ v = v.1 := rfl

/-- **The inclusion of an open part is a comparison with forms.** -/
theorem p1hp_restr_cmp (hB : B.Good) : P1hpCmp (A := p1hmBR B V hV) (A' := B) (p1hpInc V hV) where
  loc v _ := p1hmBR_locAt (A := B) V hV hB v
  rep := by
    rintro ⟨⟨⟨v, hv⟩, k⟩, hk⟩ -
    change B.p k = v at hk
    subst hk
    intro f ξ hξ
    obtain rfl := hB.rigid _ f
    exact (congrArg (B.Rep k) (p1hp_refl_pull ξ)).mpr hξ

end Incl

/-! ## 2. The natural orientation -/

section Shr

variable {ι κ : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {Φ : κ → (t4gCat Ob haut).Uniformizer} {A : ∀ i, P1hmBd (Φ i)} {n : ℕ}
  (h : P1hmZH Φ A n) (S : P1hmShr Φ)

theorem p1hmZA_toB (i : S.Idx) :
    (p1hmZA h S i).toB = p1hmBR (A i.1).toB (S.V i.1) (S.isOpen i.1) := rfl

/-- **The condition for the natural orientation passes to the shrunk charts.** -/
theorem p1hmZA_or (hO : ∀ i, P1hpOr (A i).toB) (i : S.Idx) : P1hpOr (p1hmZA h S i).toB :=
  P1hpOr.restr (B := (A i.1).toB) (S.V i.1) (S.isOpen i.1) (h.ok i.1).good (hO i.1)

/-- The families `x ↦ o_x ∈ Or_x` on the model of `W → Z`. -/
abbrev P1hpZOr (k' : ℕ) (δ' : ℝ) : Type 1 :=
  P1hpFOr (p1hmEP_obj (S.fam h.hG)) (S.hG' h.hG) (p1hmZ_ne h S) (p1hmEP_hB _)
    (p1hmZ_313 h S) (p1hmEP_pointFinite (S.pf h.hG)) (p1hmZ_322 h S _) (p1hmZ_16 h S _)
    (p1hmZA_ok h S) (p1hmZA_loc h S) k' δ'

variable {k' : ℕ} {δ' : ℝ}

/-- **`o` is an orientation of `∂̄_J` on the model of `W → Z` which is complex at every smooth
object with domain `S²`.** -/
def P1hpZNat (o : P1hpZOr h S k' δ') : Prop :=
  P1hpFNat (p1hmEP_obj (S.fam h.hG)) (S.hG' h.hG) (p1hmZ_ne h S) (p1hmEP_hB _)
    (p1hmZ_313 h S) (p1hmEP_pointFinite (S.pf h.hG)) (p1hmZ_322 h S _) (p1hmZ_16 h S _)
    (p1hmZA_ok h S) (p1hmZA_loc h S) k' δ' o

variable (k' δ') in
/-- **The natural orientation of `∂̄_J` exists.** -/
theorem p1hpZ_exists (hO : ∀ i, P1hpOr (A i).toB) : ∃ o : P1hpZOr h S k' δ', P1hpZNat h S o :=
  p1hpF_exists (p1hmEP_obj (S.fam h.hG)) (S.hG' h.hG) (p1hmZ_ne h S) (p1hmEP_hB _)
    (p1hmZ_313 h S) (p1hmEP_pointFinite (S.pf h.hG)) (p1hmZ_322 h S _) (p1hmZ_16 h S _)
    (p1hmZA_ok h S) (p1hmZA_loc h S) k' δ' (p1hmZA_or h S hO)

/-- **It is unique.** -/
theorem p1hpZ_unique (hO : ∀ i, P1hpOr (A i).toB) {o o' : P1hpZOr h S k' δ'}
    (ho : P1hpZNat h S o) (ho' : P1hpZNat h S o') : o = o' :=
  p1hpF_unique (p1hmEP_obj (S.fam h.hG)) (S.hG' h.hG) (p1hmZ_ne h S) (p1hmEP_hB _)
    (p1hmZ_313 h S) (p1hmEP_pointFinite (S.pf h.hG)) (p1hmZ_322 h S _) (p1hmZ_16 h S _)
    (p1hmZA_ok h S) (p1hmZA_loc h S) (p1hmZA_or h S hO) ho ho'

/-- The section functor `∂̄_J` on the model and its membership. -/
abbrev p1hpZ_mem (k' : ℕ) (δ' : ℝ) :=
  p1hpF_mem (p1hmEP_obj (S.fam h.hG)) (S.hG' h.hG) (p1hmZ_ne h S) (p1hmEP_hB _)
    (p1hmZ_313 h S) (p1hmEP_pointFinite (S.pf h.hG)) (p1hmZ_322 h S _) (p1hmZ_16 h S _)
    (p1hmZA_ok h S) (p1hmZA_loc h S) k' δ'

/-- The model has sc-smooth bump functions. -/
abbrev p1hpZ_bump :=
  p1hpF_bump (p1hmEP_obj (S.fam h.hG)) (S.hG' h.hG) (p1hmZ_ne h S) (p1hmEP_hB _)
    (p1hmZ_313 h S) (p1hmEP_pointFinite (S.pf h.hG)) (p1hmZ_322 h S _) (p1hmZ_16 h S _)
    (p1hmZA_ok h S) (p1hmZA_loc h S)

/-- The model of `W → Z`. -/
abbrev p1hpZM : SEP.{1} :=
  p1hpFM (p1hmEP_obj (S.fam h.hG)) (S.hG' h.hG) (p1hmZ_ne h S) (p1hmEP_hB _)
    (p1hmZ_313 h S) (p1hmEP_pointFinite (S.pf h.hG)) (p1hmZ_322 h S _) (p1hmZ_16 h S _)
    (p1hmZA_ok h S) (p1hmZA_loc h S)

/-- **It is invariant under all morphisms of the model** (2021 Definition 12.5.4). -/
theorem p1hpZ_inv (hO : ∀ i, P1hpOr (A i).toB) {o : P1hpZOr h S k' δ'} (ho : P1hpZNat h S o) :
    (p1hpZM h S).E.IsOrInvariant (p1hpZ_mem h S k' δ') (p1hpZ_bump h S).hasScPlusSectionsThrough
      o :=
  p1hpF_inv (p1hmEP_obj (S.fam h.hG)) (S.hG' h.hG) (p1hmZ_ne h S) (p1hmEP_hB _)
    (p1hmZ_313 h S) (p1hmEP_pointFinite (S.pf h.hG)) (p1hmZ_322 h S _) (p1hmZ_16 h S _)
    (p1hmZA_ok h S) (p1hmZA_loc h S) (p1hmZA_or h S hO) ho

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The natural orientation of the sc-Fredholm section `∂̄_J` of `W → Z`** (2021 Definition
16.6.5). -/
def p1hpZ_rep (hO : ∀ i, P1hpOr (A i).toB) (o : P1hpZOr h S k' δ') (ho : P1hpZNat h S o) :
    OrientationRep (p1hmZDbar h S k' δ') :=
  p1hpF_rep (p1hmEP_obj (S.fam h.hG)) (S.hG' h.hG) (p1hmZ_ne h S) (p1hmEP_hB _)
    (p1hmZ_313 h S) (p1hmEP_pointFinite (S.pf h.hG)) (p1hmZ_322 h S _) (p1hmZ_16 h S _)
    (p1hmZA_ok h S) (p1hmZA_loc h S) (p1hmZA_or h S hO) o ho

variable (k' δ') in
/-- **The section `∂̄_J` of `W → Z` has an orientation.** -/
theorem p1hpZ_exists_or (hO : ∀ i, P1hpOr (A i).toB) :
    Nonempty (OrientationRep (p1hmZDbar h S k' δ')) :=
  (p1hpZ_exists h S k' δ' hO).elim fun o ho => Nonempty.intro (p1hpZ_rep h S hO o ho)

/-! ## 3. The shrinking -/

/-- **The orientation read over the shrunk chart `i`.** -/
def p1hpZ_rd (i : S.Idx) (o : P1hpZOr h S k' δ') :
    P1hpFam (A := (p1hmZA h S i).toB) (p1hmZA_ok h S i).fr :=
  p1hpF_rd (p1hmEP_obj (S.fam h.hG)) (S.hG' h.hG) (p1hmZ_ne h S) (p1hmEP_hB _)
    (p1hmZ_313 h S) (p1hmEP_pointFinite (S.pf h.hG)) (p1hmZ_322 h S _) (p1hmZ_16 h S _)
    (p1hmZA_ok h S) (p1hmZA_loc h S) k' δ' i o

theorem p1hpZ_rd_nat (i : S.Idx) {o : P1hpZOr h S k' δ'} (ho : P1hpZNat h S o) :
    P1hpNat (A := (p1hmZA h S i).toB) (p1hmZA_ok h S i).fr (p1hpZ_rd h S i o) :=
  p1hpF_rd_nat (p1hmEP_obj (S.fam h.hG)) (S.hG' h.hG) (p1hmZ_ne h S) (p1hmEP_hB _)
    (p1hmZ_313 h S) (p1hmEP_pointFinite (S.pf h.hG)) (p1hmZ_322 h S _) (p1hmZ_16 h S _)
    (p1hmZA_ok h S) (p1hmZA_loc h S) i ho

/-- **The natural orientation of `W → Z` corresponds to the natural orientation of the whole chart
`O_i`** under every comparison `Λ` of the shrunk chart `V_i` with a chart `O_j`; for `i = j` one may
take the inclusion `V_i ⊆ O_i` (`GWMemoir.p1hpZInc`). -/
theorem p1hpZ_rd_cmp (hO : ∀ i, P1hpOr (A i).toB) (i : S.Idx) (j : κ) {o : P1hpZOr h S k' δ'}
    (ho : P1hpZNat h S o) {oj : P1hpFam (A := (A j).toB) (h.ok j).fr}
    (hoj : P1hpNat (A := (A j).toB) (h.ok j).fr oj) {W : Set (p1hmZA h S i).toB.O}
    {W' : Set (Φ j).O}
    {Λ : StrongBundle.LocalIso (p1hmZA h S i).toB.B (A j).toB.B W W'}
    (C : P1hpCmp (A := (p1hmZA h S i).toB) (A' := (A j).toB) Λ)
    {a : (p1hmZA h S i).toB.O} (ha : a ∈ W) (hs : a ∈ (p1hmZA h S i).toB.P.smoothSet) :
    p1hpZ_rd h S i o a hs =
      Λ.orxVia (p1hmZA_ok h S i).fr.toIsScFredholmSection (h.ok j).fr.toIsScFredholmSection
        (C.sec (h.ok j).good (p1hpBd_isSec _) (p1hpBd_isSec _) (p1hmZA_ok h S i).rep (h.ok j).rep)
        (p1hmZA_ok h S i).bump.hasScPlusSectionsThrough (h.ok j).bump.hasScPlusSectionsThrough
        ha hs (oj (Λ.ϕ a) ((Λ.mem_smoothSet_iff ha).1 hs)) :=
  p1hpBd_agree (p1hmZA_ok h S i) (h.ok j) (p1hmZA_or h S hO i) C (p1hpZ_rd_nat h S i ho) hoj ha hs

/-- The inclusion `V_i ⊆ O_i` of the shrunk chart. -/
def p1hpZInc (i : S.Idx) :
    StrongBundle.LocalIso (p1hmZA h S i).toB.B (A i.1).toB.B univ (S.V i.1) :=
  p1hpInc (B := (A i.1).toB) (S.V i.1) (S.isOpen i.1)

theorem p1hpZInc_ϕ (i : S.Idx) (a : S.V i.1) : (p1hpZInc h S i).ϕ a = a.1 := rfl

theorem p1hpZInc_cmp (i : S.Idx) :
    P1hpCmp (A := (p1hmZA h S i).toB) (A' := (A i.1).toB) (p1hpZInc h S i) :=
  p1hp_restr_cmp (B := (A i.1).toB) (S.V i.1) (S.isOpen i.1) (h.ok i.1).good

/-- **Read over the shrunk chart `V_i ⊆ O_i` the natural orientation is the restriction of the
natural orientation over the whole chart `O_i`.** -/
theorem p1hpZ_rd_big (hO : ∀ i, P1hpOr (A i).toB) (i : S.Idx) {o : P1hpZOr h S k' δ'}
    (ho : P1hpZNat h S o) {oi : P1hpFam (A := (A i.1).toB) (h.ok i.1).fr}
    (hoi : P1hpNat (A := (A i.1).toB) (h.ok i.1).fr oi) (a : (p1hmZA h S i).toB.O)
    (hs : a ∈ (p1hmZA h S i).toB.P.smoothSet) :
    p1hpZ_rd h S i o a hs =
      (p1hpZInc h S i).orxVia
        (p1hmZA_ok h S i).fr.toIsScFredholmSection (h.ok i.1).fr.toIsScFredholmSection
        ((p1hpZInc_cmp h S i).sec (h.ok i.1).good (p1hpBd_isSec _) (p1hpBd_isSec _)
          (p1hmZA_ok h S i).rep (h.ok i.1).rep)
        (p1hmZA_ok h S i).bump.hasScPlusSectionsThrough (h.ok i.1).bump.hasScPlusSectionsThrough
        (mem_univ a) hs (oi ((p1hpZInc h S i).ϕ a)
          (((p1hpZInc h S i).mem_smoothSet_iff (mem_univ a)).1 hs)) :=
  p1hpZ_rd_cmp h S hO i i.1 ho hoi (p1hpZInc_cmp h S i) (mem_univ a) hs

/-- **The natural orientations for two shrinkings correspond** under every comparison of their
charts. -/
theorem p1hpZ_shr_agree (hO : ∀ i, P1hpOr (A i).toB) (S' : P1hmShr Φ) (i : S.Idx) (j : S'.Idx)
    {o : P1hpZOr h S k' δ'} (ho : P1hpZNat h S o) {o' : P1hpZOr h S' k' δ'}
    (ho' : P1hpZNat h S' o') {W : Set (p1hmZA h S i).toB.O} {W' : Set (p1hmZA h S' j).toB.O}
    {Λ : StrongBundle.LocalIso (p1hmZA h S i).toB.B (p1hmZA h S' j).toB.B W W'}
    (C : P1hpCmp (A := (p1hmZA h S i).toB) (A' := (p1hmZA h S' j).toB) Λ)
    {a : (p1hmZA h S i).toB.O} (ha : a ∈ W) (hs : a ∈ (p1hmZA h S i).toB.P.smoothSet) :
    p1hpZ_rd h S i o a hs =
      Λ.orxVia (p1hmZA_ok h S i).fr.toIsScFredholmSection
        (p1hmZA_ok h S' j).fr.toIsScFredholmSection
        (C.sec (p1hmZA_ok h S' j).good (p1hpBd_isSec _) (p1hpBd_isSec _) (p1hmZA_ok h S i).rep
          (p1hmZA_ok h S' j).rep)
        (p1hmZA_ok h S i).bump.hasScPlusSectionsThrough
        (p1hmZA_ok h S' j).bump.hasScPlusSectionsThrough ha hs
        (p1hpZ_rd h S' j o' (Λ.ϕ a) ((Λ.mem_smoothSet_iff ha).1 hs)) :=
  p1hpBd_agree (p1hmZA_ok h S i) (p1hmZA_ok h S' j) (p1hmZA_or h S hO i) C
    (p1hpZ_rd_nat h S i ho) (p1hpZ_rd_nat h S' j ho') ha hs

end Shr

end GWMemoir
