import GWMemoir.P1NCQNode

/-!
# `D'` is regularizing

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118), for the operator `D' = p1ncoD` along the centre `u₀` of a ghost-bubble chart for
degree-1 maps into `S²` with three marked points.

The remainders `T₁ R₁ − Q₁ D'` (on the main sphere, `GWMemoir.p1ncq_raise1`) and
`T₂ R₂ − Q₂ D'` (at the node, `GWMemoir.p1ncq_raise2`) raise the level, so `D'` is
regularizing by `GWMemoir.p1ncr_isRegularizing`.

## Main results

* **`p1ncq_remainders`**: `P1NCRRemainders`;
* **`p1ncq_isRegularizing`**: `D'` is regularizing.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (N : P1NCLData A)
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono) (G : GlueDataN A) (hG : GlueCharts A)
  (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hs0 : ∀ j, 1 ≤ A.s0 j)

include hδ0 in
/-- **The remainders of the two models raise the level.** -/
theorem p1ncq_remainders : P1NCRRemainders N hA δ h0 hmono hD G hG hδ hδ0 hs0 :=
  ⟨p1ncq_raise1 N hA δ h0 hmono hD hG hδ hδ0 hs0,
    p1ncq_raise2 N hA δ h0 hmono hD G hG hδ hδ0 hs0⟩

include hδ0 G hs0 in
/-- **`D'` is regularizing** (Memoir Prop 4.23 (1), p. 118). -/
theorem p1ncq_isRegularizing : (p1ncoD N hA δ h0 hmono hD hG hδ hδ0).IsRegularizing :=
  p1ncr_isRegularizing N hA δ h0 hmono hD G hG hδ hδ0 hs0
    (p1ncq_remainders N hA δ h0 hmono hD G hG hδ hδ0 hs0)

end GWMemoir
