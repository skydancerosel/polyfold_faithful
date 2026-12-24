import GWMemoir.General.JFamilyComplexFill
import GWMemoir.General.JFamilyRegularity

/-!
# The filled section over a path of almost complex structures

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.2–4.5, Propositions 4.7, 4.23, 4.25, and Theorem 1.12 with the
paragraph after Remark 1.13.

Let `J_t` be the path of `CayleyPath`.  In the coordinates of a family for the path (`PathChart`) the sections `(1 + χ(t) S) ∘ ∂̄_{J_t}`
give one filled section `(a, (t, v), η) ↦ f̂_{J_0}(a, v, η) + χ(t) ĝ_S(a, v, η)` with the additional parameter `t ∈ ℝ`.

## Main definitions and results

* `PathChart.arcFill`: the filled section of the path; `PathChart.isScSmooth_arcFill`; `PathChart.arcFill_eq_pathFill`: for fixed `t`
  it is the principal part of the section for `J_t`;
* **`PathChart.prop_4_7_arcFill`**: Proposition 4.7 for it;
* **`PathChart.exists_nhds_arcFill`**: Propositions 4.23 (2) and 4.25 for it, near every point;
* `PathChart.FamilyEstimates`: the statements of Propositions 4.23 and 4.25 for it, near every point of `ℝ × O`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

open GoodData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {P : CayleyPath om}

namespace PathChart

variable (A : PathChart m δ P)

/-- **The filled section of the path**, `(a, (t, v), η) ↦ f̂_{J_0}(a, v, η) + χ(t) ĝ_S(a, v, η)`. -/
def arcFill : A.D.ParSpT 0 → A.D.Fu (P.J 0) 0 := familyFill A.hβ (A.short 0) P.antiS P.χ

/-- For fixed `t` it is the principal part of the section for `J_t`. -/
lemma arcFill_eq_pathFill (x : A.D.ParSpT 0) :
    A.arcFill x = A.pathFill (A.D.parLine.coord x) (A.D.parLine.proj 0 x) := rfl

/-- The domain of the retraction for the parameters `(a, (t, v), η)`. -/
def arcOpen : Set (A.D.ParSpT 0) := A.D.parLine.proj 0 ⁻¹' A.D.fillOpen (P.J 0) A.o A.hβ

lemma isOpen_arcOpen : IsOpen A.arcOpen :=
  (A.D.fillBase (P.J 0) A.o A.hβ).isOpen.preimage (A.D.parLine.proj 0).continuous

theorem isScSmooth_arcFill : IsScSmooth A.D.fillDomT A.arcFill :=
  isScSmooth_familyFill A.hβ (A.short 0) P.antiS P.smooth_χ

/-- **Proposition 4.7 for the filled section of the path**, on every open subset of the domain of the retraction. -/
theorem prop_4_7_arcFill {W : Set (A.D.ParSpT 0)} (hW : IsOpen W) : Prop_4_7 (A.arcOpen ∩ W) A.arcFill :=
  prop_4_7_familyFill A.hβ (A.short 0) P.antiS A.hT A.within P.smooth_χ hW fun x _ =>
    ⟨P.J (A.D.parLine.coord x), A.short _, P.iso _ 0, P.iso_map _⟩

/-- **Propositions 4.23 (2) and 4.25 for the filled section of the path**, near every point of the domain of the retraction and at all
smooth points of a neighbourhood which does not depend on the level. -/
theorem exists_nhds_arcFill {e₀ : A.D.ParSpT 0} (he₀ : e₀ ∈ A.arcOpen) :
    ∃ N₀ : Set (A.D.ParSpT 0), IsOpen N₀ ∧ e₀ ∈ N₀ ∧ N₀ ⊆ A.arcOpen ∧
      ∀ N : Set (A.D.ParSpT 0), IsOpen N → N ⊆ N₀ → ∀ (_ : IsScSmooth N A.arcFill) (e : A.D.ParSpT 0)
        (he : e ∈ A.D.ParSpT.smooth), e ∈ N →
        (∀ n : ℕ, ∃ r > 0, ∀ a : A.D.ParSpT n, A.D.ParSpT.toBase n a ∈ A.D.finSubT → ‖A.D.ParSpT.toBase n a‖ < r →
          ContDiffOn ℝ 1 (fun η : A.D.ParSpT.levelSub A.D.etaSubT n =>
            levelMap (F := A.D.Fu (P.J 0)) A.arcFill n (a + η + ncMap_lift he n))
            {η | a + (η : A.D.ParSpT n) + ncMap_lift he n ∈ A.D.ParSpT.lvlSet N n}) ∧
        ∀ n : ℕ, ∀ lam > 0, ∃ r > 0, ∀ a : A.D.ParSpT (n + 1), A.D.ParSpT.toBase (n + 1) a ∈ A.D.finSubT →
          ‖A.D.ParSpT.toBase (n + 1) a‖ < r → a + ncMap_lift he (n + 1) ∈ A.D.ParSpT.lvlSet N (n + 1) →
          ∀ η : A.D.ParSpT (n + 1), η ∈ A.D.ParSpT.levelSub A.D.etaSubT (n + 1) → ‖A.D.ParSpT.incl n η‖ < r →
          a + η + ncMap_lift he (n + 1) ∈ A.D.ParSpT.lvlSet N (n + 1) →
          ∀ h : A.D.ParSpT n, h ∈ A.D.ParSpT.levelSub A.D.etaSubT n →
            ‖levelDeriv (scDeriv N A.arcFill) n (a + ncMap_lift he (n + 1)) h -
              levelDeriv (scDeriv N A.arcFill) n (a + η + ncMap_lift he (n + 1)) h‖ ≤ lam * ‖h‖ :=
  exists_nhds_familyFill A.hβ (A.short 0) P.antiS P.smooth_χ he₀

/-- **Propositions 4.23 and 4.25 for the filled section of the path** near every point of `ℝ × O`, at all smooth points of a
neighbourhood, for the splitting `{(a, (t, v), 0)} ⊕ {(0, (0, 0), η)}`. -/
def FamilyEstimates : Prop :=
  ∀ e₀ : A.D.ParSpT 0, A.D.parLine.proj 0 e₀ ∈ A.D.fillOpen (P.J 0) A.o A.hβ → A.D.parLine.proj 0 e₀ ∈ A.V.W →
    ∃ N : Set (A.D.ParSpT 0), IsOpen N ∧ e₀ ∈ N ∧ N ⊆ A.D.parLine.proj 0 ⁻¹' A.D.fillOpen (P.J 0) A.o A.hβ ∧
      ∃ hF : IsScSmooth N (familyFill A.hβ (A.short 0) P.antiS P.χ), ∀ (e : A.D.ParSpT 0) (he : e ∈ A.D.ParSpT.smooth), e ∈ N →
        FilledEstimates N (familyFill A.hβ (A.short 0) P.antiS P.χ) A.D.finSubT A.D.etaSubT he hF

end PathChart

end GWMemoir.General
