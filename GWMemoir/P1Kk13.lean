import GWMemoir.P1Kk12
import GWMemoir.P1Kr1

/-!
# Theorem 1.12 for every choice of the tree charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9).  For every
choice `B` of the tree charts the bundle charts of the family are comparable, at the solutions, to
the charts of all small finite families: a chart of the family of `B` is compared at the solution
with a chart of the family of `p1hiBase0` (`p1kk_bd_loc`), and the latter with the small families
(`p1kg_cmp`).  So the comparisons `P1khInput` hold for every `B`, and Theorem 1.12, the equality of
the values and the comparison of the points of `W` for two choices hold without hypotheses.

* **`p1kk_input`**: the comparisons `P1khInput B (p1kdAll B)`, for every `B`;
* **`p1kk_theorem_1_12`**: the theorem for every `B`;
* **`p1kk_value_indep`**: the same value for all choices of the tree charts and the shrinkings;
* **`p1kk_bundle_indep`**: the same points of `W`, the same fibres and the same section.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

/-- **The charts of the family of every choice of the tree charts are comparable, at the solutions,
to the charts of all small families.** -/
theorem p1kk_cmp {B : P1hiBase} {Q : P1hiExt B} (hQ : P1kdEx Q) :
    P1hqCmp (p1keBd (B := B) (Q := Q)) := by
  obtain ⟨σ, key⟩ := p1kg_cmp (p1kd18_loc_all p1hiBase0)
  refine ⟨σ, fun X hX HX i z j w hz hi => ?_⟩
  obtain ⟨i₀, z₀, ⟨f⟩⟩ := p1hi_cov p1hiBase0 (p1kdAll p1hiBase0) ((p1hiFam i).obj z)
  obtain ⟨g⟩ := hi
  have hz₀ : ((p1keBd i₀).toB.ob z₀).dbar jStd = 0 := p1hq_dbar_iso f hz
  exact (p1kk_bd_loc hQ (p1kdEx_all p1hiBase0) i i₀ z z₀ ⟨f⟩).trans
    (key X hX HX i₀ z₀ j w hz₀ ⟨f.symm.trans g⟩)

/-- **All comparisons of bundle charts hold for all conditions which contain the bounds of the
radii**, for every choice of the tree charts. -/
theorem p1kk_input_of {B : P1hiBase} {Q : P1hiExt B} (hQ : P1kdEx Q) : P1khInput B Q where
  nk := hQ.nk
  loc := p1kd18_loc hQ
  cmp := p1kk_cmp hQ

/-- **All comparisons of bundle charts hold for every choice of the tree charts**, with the bounds
`p1kdAll B` of the radii. -/
theorem p1kk_input (B : P1hiBase) : P1khInput B (p1kdAll B) := p1kk_input_of (p1kdEx_all B)

/-- **Theorem 1.12 on the space of all stable maps, for every choice of the tree charts**, for the
weights `p1mob8CT.δ`, without hypotheses.  The space, the bundle, the section, the orientation and
the invariant are described at `p1kh_theorem_1_12`. -/
theorem p1kk_theorem_1_12 (B : P1hiBase) :
    Nonempty (P1hmShr (p1hiFam (B := B) (Q := p1kdAll B))) ∧
    ∀ T : P1hmShr (p1hiFam (B := B) (Q := p1kdAll B)), P1khSpace (p1kk_input B).zh T ∧
      ∀ (k' : ℕ) (δ' : ℝ), P1khMemoir (p1kk_input B).zh T k' δ' ∧
        P1khWhole (p1kk_input B).zh T k' δ' ∧
        ∃ (o : P1hpZOr (p1kk_input B).zh T k' δ') (ho : P1hpZNat (p1kk_input B).zh T o),
          (∀ o', P1hpZNat (p1kk_input B).zh T o' → o' = o) ∧
          P1hqStd (p1kk_input B).zh T (p1hpZ_rep (p1kk_input B).zh T (p1kk_input B).or o ho) ∧
          ∀ (J : AlmostComplexStructure E2 S2) (hJ : IsCompatible omS2 J),
            Nonempty (P1jcUnif J) ∧ ∀ U : P1jcUnif J,
              P1hqJ (p1kk_input B).zh T (p1hpZ_rep (p1kk_input B).zh T (p1kk_input B).or o ho) U
                ((p1jc_tame_iff J).2 hJ) :=
  p1kh_theorem_1_12 (p1kk_input B)

/-- **The value of the invariant is the same for all choices** of the tree charts, of the
shrinkings, of the control pairs and of the admissible perturbations, without hypotheses. -/
theorem p1kk_value_indep (B B' : P1hiBase) (T : P1hmShr (p1hiFam (B := B) (Q := p1kdAll B)))
    (T' : P1hmShr (p1hiFam (B := B') (Q := p1kdAll B'))) {k₁ k₂ : ℕ} {δ₁ δ₂ : ℝ}
    {o : P1hpZOr (p1kk_input B).zh T k₁ δ₁} (ho : P1hpZNat (p1kk_input B).zh T o)
    {o' : P1hpZOr (p1kk_input B').zh T' k₂ δ₂} (ho' : P1hpZNat (p1kk_input B').zh T' o') :
    P1khSame (p1hmZDbar (p1kk_input B).zh T k₁ δ₁)
      (p1hpZ_rep (p1kk_input B).zh T (p1kk_input B).or o ho) (p1hqZev (p1kk_input B).zh T)
      (p1hmZDbar (p1kk_input B').zh T' k₂ δ₂)
      (p1hpZ_rep (p1kk_input B').zh T' (p1kk_input B').or o' ho')
      (p1hqZev (p1kk_input B').zh T') :=
  p1kh_value_indep (p1kk_input B) (p1kk_input B') T T' ho ho'

/-- **The points of `W` are the same for all choices** of the tree charts and the shrinkings,
without hypotheses: there is a bijection of the points of the two bundles over the identity of the
set of all classes of stable maps, which is the identity on the forms and carries `∂̄_J` to
`∂̄_J`. -/
theorem p1kk_bundle_indep (B B' : P1hiBase) (T : P1hmShr (p1hiFam (B := B) (Q := p1kdAll B)))
    (T' : P1hmShr (p1hiFam (B := B') (Q := p1kdAll B'))) (k₁ k₂ : ℕ) (δ₁ δ₂ : ℝ) :
    ∃ Θ : P1khTot (p1kk_input B).zh T ≃ P1khTot (p1kk_input B').zh T',
      (∀ z, p1khJ (p1kk_input B').zh T' (p1khProj (p1kk_input B').zh T' (Θ z)) =
        p1khJ (p1kk_input B).zh T (p1khProj (p1kk_input B).zh T z)) ∧
      (∀ α β (f : α.1.Iso β.1) v w (ξ : p1wiFib α.1), P1khRepr (p1kk_input B).zh T α v ξ.1 →
        P1khRepr (p1kk_input B').zh T' β w (f.symm.φ.pullbackForm ξ.1) →
          Θ (p1khTotPt (p1kk_input B).zh T α v) = p1khTotPt (p1kk_input B').zh T' β w) ∧
      ∀ α β, Nonempty (α.1.Iso β.1) →
        Θ (p1khTotPt (p1kk_input B).zh T α (p1khDbar (p1kk_input B).zh T k₁ δ₁ α)) =
          p1khTotPt (p1kk_input B').zh T' β (p1khDbar (p1kk_input B').zh T' k₂ δ₂ β) :=
  p1kh_bundle_indep (p1kk_input B) (p1kk_input B') T T' k₁ k₂ δ₁ δ₂

end GWMemoir
