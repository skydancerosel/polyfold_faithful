import GWMemoir.P1Kk15

/-!
# The natural orientation does not depend on the choices

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: `∂̄_J` has a natural orientation).  The natural orientation of the section `∂̄_J` of
`W → Z` is the one which is complex at every sc-smooth map with domain `S²` (`P1hpZNat`).  For two
families of charts with comparable bundle charts and locally finite shrinkings, the homeomorphism
`Θ : W → W'` of `GWMemoir.P1Kk14` carries the natural orientation to the natural orientation: in the
charts `Θ` is a local strong bundle isomorphism `Λ`, and the orientation at every sc-smooth point
`a`, also at the nodal ones, is the pull-back by `Λ` of the orientation at `Λ(a)`.

* `p1kk_or_cmp`: the orientations correspond under every comparison `Λ` of two shrunk charts;
* **`P1kkOrIso h T h' T' Θ o o'`**: `Θ` carries `o` to `o'`, in the charts;
* **`p1kk_or_iso`**: this holds for the natural orientations and every `Θ` with `P1kkIso`;
* **`p1kk_W_or_iso_all`**, `p1kk_W_or_iso_shr`: for two choices of the tree charts and of the
  shrinkings, and for two shrinkings of one family;
* **`p1kk_indep_or_weights`**: the independence of all choices, for every sequence of weights.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

/-! ## 1. Two families of charts -/

section Two

variable {d : ℝ} {ι κ κ' : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {Φ : κ → (t4gCat Ob haut).Uniformizer} {A : ∀ i, P1hmBd (Φ i)} {n : ℕ}
  (h : P1hmZH Φ A n) (T : P1hmShr Φ)
  {Φ' : κ' → (t4gCat Ob haut).Uniformizer} {A' : ∀ i, P1hmBd (Φ' i)} {n' : ℕ}
  (h' : P1hmZH Φ' A' n') (T' : P1hmShr Φ')
  {k₁ k₂ : ℕ} {δ₁ δ₂ : ℝ}

/-- **The orientation of `∂̄_J` in the chart `j` of `W'`, pulled back by a comparison `Λ`** to the
sc-smooth point `a` of the chart `i` of `W`. -/
def p1kkPullOr {i : T.Idx} {j : T'.Idx} {V : Set (p1hmZA h T i).toB.O}
    {V' : Set (p1hmZA h' T' j).toB.O}
    (Λ : StrongBundle.LocalIso (p1hmZA h T i).toB.B (p1hmZA h' T' j).toB.B V V')
    (C : P1hpCmp Λ) (o' : P1hpZOr h' T' k₂ δ₂) {a : (p1hmZA h T i).toB.O} (ha : a ∈ V)
    (hs : a ∈ (p1hmZA h T i).toB.P.smoothSet) :=
  Λ.orxVia (p1hmZA_ok h T i).fr.toIsScFredholmSection
    (p1hmZA_ok h' T' j).fr.toIsScFredholmSection
    (C.sec (p1hmZA_ok h' T' j).good (p1hpBd_isSec _) (p1hpBd_isSec _) (p1hmZA_ok h T i).rep
      (p1hmZA_ok h' T' j).rep)
    (p1hmZA_ok h T i).bump.hasScPlusSectionsThrough
    (p1hmZA_ok h' T' j).bump.hasScPlusSectionsThrough ha hs
    (p1hpZ_rd h' T' j o' (Λ.ϕ a) ((Λ.mem_smoothSet_iff ha).1 hs))

variable {h T h' T'}

/-- **The natural orientations of `∂̄_J` on `W` and `W'` correspond** under every comparison of
their charts, at all sc-smooth points. -/
theorem p1kk_or_cmp (hO : ∀ i, P1hpOr (A i).toB) {o : P1hpZOr h T k₁ δ₁} (ho : P1hpZNat h T o)
    {o' : P1hpZOr h' T' k₂ δ₂} (ho' : P1hpZNat h' T' o') {i : T.Idx} {j : T'.Idx}
    {V : Set (p1hmZA h T i).toB.O} {V' : Set (p1hmZA h' T' j).toB.O}
    {Λ : StrongBundle.LocalIso (p1hmZA h T i).toB.B (p1hmZA h' T' j).toB.B V V'}
    (C : P1hpCmp Λ) {a : (p1hmZA h T i).toB.O} (ha : a ∈ V)
    (hs : a ∈ (p1hmZA h T i).toB.P.smoothSet) :
    p1hpZ_rd h T i o a hs = p1kkPullOr h T h' T' Λ C o' ha hs :=
  p1hpBd_agree (p1hmZA_ok h T i) (p1hmZA_ok h' T' j) (p1hmZA_or h T hO i) C
    (p1hpZ_rd_nat h T i ho) (p1hpZ_rd_nat h' T' j ho') ha hs

variable (h T h' T') in
/-- **`Θ` carries the orientation `o` of `∂̄_J` on `W` to the orientation `o'` on `W'`**, in the
charts: if the stable maps at `x` in the chart `i` of `W` and at `y` in the chart `j` of `W'` are
isomorphic, there is a local strong bundle isomorphism `Λ` between the chart bundles over an
sc-diffeomorphism of an open neighbourhood `V` of `x`, with `Λ(x) = y`, such that

* `Λ` is the pull-back of forms, and `Θ` is `Λ` in the charts;
* `Λ` carries the section `∂̄_J` to the section `∂̄_J`;
* at every sc-smooth point `a` of `V` the orientation `o` is the pull-back by `Λ` of the orientation
  `o'` at `Λ(a)`. -/
def P1kkOrIso (Θ : P1khTot h T ≃ P1khTot h' T') (o : P1hpZOr h T k₁ δ₁)
    (o' : P1hpZOr h' T' k₂ δ₂) : Prop :=
  ∀ i j x y, Nonempty (((p1hmZA h T i).toB.ob x).Iso ((p1hmZA h' T' j).toB.ob y)) →
    ∃ (V : Set (p1hmZA h T i).toB.O) (V' : Set (p1hmZA h' T' j).toB.O)
      (Λ : StrongBundle.LocalIso (p1hmZA h T i).toB.B (p1hmZA h' T' j).toB.B V V')
      (C : P1hpCmp Λ), x ∈ V ∧ Λ.ϕ x = y ∧
      (∀ k, (p1hmZA h T i).toB.p k ∈ V → Θ (p1kkE h T i k) = p1kkE h' T' j (Λ.Φ k)) ∧
      (∀ a ∈ V, Λ.Φ (p1kkSec h T i a) = p1kkSec h' T' j (Λ.ϕ a)) ∧
      ∀ a (ha : a ∈ V) (hs : a ∈ (p1hmZA h T i).toB.P.smoothSet),
        p1hpZ_rd h T i o a hs = p1kkPullOr h T h' T' Λ C o' ha hs

/-- **Every identification `Θ` of the bundles with their sections carries the natural orientation to
the natural orientation.** -/
theorem p1kk_or_iso (hO : ∀ i, P1hpOr (A i).toB) {Θ : P1khTot h T ≃ P1khTot h' T'}
    (hΘ : P1kkIso h T h' T' Θ) {o : P1hpZOr h T k₁ δ₁} (ho : P1hpZNat h T o)
    {o' : P1hpZOr h' T' k₂ δ₂} (ho' : P1hpZNat h' T' o') : P1kkOrIso h T h' T' Θ o o' :=
  fun i j x y g => by
    obtain ⟨V, V', Λ, hx, hy, C, h1, h2⟩ := hΘ.loc i j x y g
    exact ⟨V, V', Λ, C, hx, hy, h1, h2, fun a ha hs => p1kk_or_cmp hO ho ho' C ha hs⟩

end Two

/-! ## 2. The space of all stable maps -/

/-- **The bundle, the section and its natural orientation do not depend on the choices** of the tree
charts and of the shrinkings, without hypotheses: one homeomorphism `Θ : W → W'` identifies the
bundles with their sections and carries the natural orientation to the natural orientation. -/
theorem p1kk_W_or_iso_all (B B' : P1hiBase) (T : P1hmShr (p1hiFam (B := B) (Q := p1kdAll B)))
    (T' : P1hmShr (p1hiFam (B := B') (Q := p1kdAll B'))) :
    ∃ Θ : P1khTot (p1kk_input B).zh T ≃ P1khTot (p1kk_input B').zh T',
      P1kkIso (p1kk_input B).zh T (p1kk_input B').zh T' Θ ∧
      ∀ (k₁ k₂ : ℕ) (δ₁ δ₂ : ℝ) (o : P1hpZOr (p1kk_input B).zh T k₁ δ₁)
        (o' : P1hpZOr (p1kk_input B').zh T' k₂ δ₂), P1hpZNat (p1kk_input B).zh T o →
        P1hpZNat (p1kk_input B').zh T' o' →
          P1kkOrIso (p1kk_input B).zh T (p1kk_input B').zh T' Θ o o' := by
  obtain ⟨Θ, hΘ⟩ := p1kk_W_iso_all B B' T T'
  exact ⟨Θ, hΘ, fun _ _ _ _ _ _ ho ho' => p1kk_or_iso (p1kk_input B).or hΘ ho ho'⟩

/-- **The same for two shrinkings of one family of charts.** -/
theorem p1kk_W_or_iso_shr {d : ℝ} {ι κ : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    {Φ : κ → (t4gCat Ob haut).Uniformizer} {A : ∀ i, P1hmBd (Φ i)} {n : ℕ} (h : P1hmZH Φ A n)
    (H : ∀ i, P1khCls (A i).toB) (hO : ∀ i, P1hpOr (A i).toB) (T T' : P1hmShr Φ) :
    ∃ Θ : P1khTot h T ≃ P1khTot h T', P1kkIso h T h T' Θ ∧
      ∀ (k₁ k₂ : ℕ) (δ₁ δ₂ : ℝ) (o : P1hpZOr h T k₁ δ₁) (o' : P1hpZOr h T' k₂ δ₂),
        P1hpZNat h T o → P1hpZNat h T' o' → P1kkOrIso h T h T' Θ o o' := by
  obtain ⟨Θ, hΘ⟩ := p1kk_W_iso_shr h H T T'
  exact ⟨Θ, hΘ, fun _ _ _ _ _ _ ho ho' => p1kk_or_iso hO hΘ ho ho'⟩

/-! ## 3. Every sequence of weights -/

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kk_W_or_iso_all

variable (δ : ℕ → ℝ) (hδ : 0 < δ 0 ∧ StrictMono δ ∧ ∀ m, δ m < 2 * Real.pi)

/-- **The independence of the choices, for every sequence of weights, with the orientation.**  Let
`B`, `B'` be two choices of the tree charts and `T`, `T'` locally finite shrinkings of the two
families of charts.

1. the identity of the set of all classes of stable maps identifies the two polyfolds `Z`
   (`P1kkZIso`): it is a homeomorphism, and an sc-diffeomorphism in the charts;
2. there is a homeomorphism `Θ : W → W'` over it, which is the identity on the forms, carries `∂̄_J`
   to `∂̄_J` and is a local strong bundle isomorphism in the charts (`P1kkIso`); it carries the
   orientation which is complex at every sc-smooth map with domain `S²` to the one with the same
   property (`P1kkOrIso`);
3. for these orientations the values of the invariant are the same (`P1khSame`). -/
theorem p1kk_indep_or_weights (B B' : p1wtT.P1hiBase δ hδ)
    (T : P1hmShr (p1wtT.p1hiFam δ hδ (B := B) (Q := p1wtT.p1kdAll δ hδ B)))
    (T' : P1hmShr (p1wtT.p1hiFam δ hδ (B := B') (Q := p1wtT.p1kdAll δ hδ B'))) :
    p1wtT.P1kkZIso δ hδ (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B)) T
      (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B')) T' ∧
    (∃ Θ, P1kkIso (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B)) T
        (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B')) T' Θ ∧
      ∀ (k₁ k₂ : ℕ) (δ₁ δ₂ : ℝ)
        (o : P1hpZOr (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B)) T k₁ δ₁)
        (o' : P1hpZOr (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B')) T' k₂ δ₂),
        P1hpZNat (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B)) T o →
        P1hpZNat (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B')) T' o' →
          P1kkOrIso (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B)) T
            (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B')) T' Θ o o') ∧
    ∀ {k₁ k₂ : ℕ} {δ₁ δ₂ : ℝ}
      {o : P1hpZOr (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B)) T k₁ δ₁}
      (ho : P1hpZNat (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B)) T o)
      {o' : P1hpZOr (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B')) T' k₂ δ₂}
      (ho' : P1hpZNat (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B')) T' o'),
      P1khSame (p1hmZDbar (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B)) T k₁ δ₁)
        (p1hpZ_rep _ T (p1wtT.P1khInput.or δ hδ (p1wtT.p1kk_input δ hδ B)) o ho)
        (p1wtT.p1hqZev δ hδ (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B)) T)
        (p1hmZDbar (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B')) T' k₂ δ₂)
        (p1hpZ_rep _ T' (p1wtT.P1khInput.or δ hδ (p1wtT.p1kk_input δ hδ B')) o' ho')
        (p1wtT.p1hqZev δ hδ (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B')) T') :=
  ⟨(p1kk_indep_weights δ hδ B B' T T').1, p1wtT.p1kk_W_or_iso_all δ hδ B B' T T',
    (p1kk_indep_weights δ hδ B B' T T').2.2⟩

end GWMemoir
