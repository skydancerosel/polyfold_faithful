import GWMemoir.SaQFredJVC1N
import GWMemoir.SobolevCompNCk

/-!
# Prop 4.12 (2) for `P`: `L_a` and `η ↦ P(⊕_a η)` are `C^∞` for fixed `a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (2)
(p. 107) and its proof (pp. 168–169), for the correction term `P` of `GWMemoir.SaQFredJV`.

`SaQFredJVC1N.lean` shows that, for a fixed gluing parameter `a` and level `m`,
`L_a(v) = M(T_a v)` and `P_a(v) = L_a(v)(D_a v)` are `C¹`, with `T_a`, `D_a` bounded linear and
`M(c, r) = [(g_i) ↦ Σ_i ã_{k i}(c + r) g_i]`.  Since `(c, r) ↦ G(c + r) - G(c)` is `C^∞`
(`SobCompNC1.sobCompNCk_shift_contDiff`), so are:

* `M_a(c, r) = a(c) · id + mul(a(c + r) - a(c))` (`saQJVCk_contDiff_mul1`) and
  `M(c, r)` (`saQJVCk_contDiff_mulOp`);
* **`L_a`** (`saQJVCk_contDiff_L`) and **`η ↦ P(⊕_a η)`** (`saQJVCk_contDiff_P`), for any
  family of bounded linear cut-offs, in particular the `x` and `y` cut-off gluings on both
  halves (`saQJVCk_prop412_two_smooth`).

The joint dependence on the gluing parameter `a = (R, ϑ)` is not part of these statements.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.SobAlg GWMemoir.SobCompN GWMemoir.SobCompNC1

noncomputable section

namespace GWMemoir

variable {n : ℕ}

/-! ## 1. The multiplication operators -/

section Mul

variable {δ : ℝ} {k j : ℕ} (hk : 3 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k) (hδ : 0 ≤ δ)

/-- **`M_a(c, r) = [g ↦ a(c + r) g]` is `C^∞`** on `ℝⁿ × (H^{k,δ})ⁿ`. -/
theorem saQJVCk_contDiff_mul1 {a : (Fin n → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (saQJV_mul1 hk hj hjk hδ ha) := by
  have h1 : ContDiff ℝ ∞ (fun z : (Fin n → ℝ) × (Fin n → H k hδ) => a z.1) :=
    ha.comp contDiff_fst
  exact (h1.smul contDiff_const).add
    ((saQJV_mulM hk hj hjk hδ).contDiff.comp (sobCompNCk_shift_contDiff hk hδ ha))

/-- **`M(c, r) = [(g_i) ↦ Σ_i a_i(c + r) g_i]` is `C^∞`**. -/
theorem saQJVCk_contDiff_mulOp {ι : Type*} [Fintype ι] {a : ι → (Fin n → ℝ) → ℝ}
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) : ContDiff ℝ ∞ (saQJV_mulOp hk hj hjk hδ ha) := by
  have h : ContDiff ℝ ∞ fun z : (Fin n → ℝ) × (Fin n → H k hδ) =>
      ∑ i, saQJV_prj hδ i (saQJV_mul1 hk hj hjk hδ (ha i) z) :=
    ContDiff.sum fun i _ => (saQJV_prj hδ i).contDiff.comp
      (saQJVCk_contDiff_mul1 hk hj hjk hδ (ha i))
  exact h

end Mul

/-! ## 2. `L_a` and `P_a` -/

section Ops

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ) (k : Fin (Module.finrank ℝ E))
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
  (cut : Fin (Module.finrank ℝ E) → (blocks A δ h0 hmono) m →L[ℝ] saQJV_H δ h0 hmono m 3)

/-- **`L_a` is `C^∞`** on the level-`m` blocks, for fixed `a`. -/
theorem saQJVCk_contDiff_L : ContDiff ℝ ∞ (saQJV_L J q δ h0 hmono m k cut) :=
  (saQJVCk_contDiff_mulOp _ _ _ _ _).comp (saQJV_T δ h0 hmono m cut).contDiff

/-- **`η ↦ P(⊕_a η)` is `C^∞`** on the level-`m` blocks, for fixed `a`. -/
theorem saQJVCk_contDiff_P : ContDiff ℝ ∞ (saQJV_P J q δ h0 hmono m k cut) :=
  (saQJVCk_contDiff_L J q δ h0 hmono m k cut).clm_apply (saQJV_D δ h0 hmono m cut).contDiff

/-- **Prop 4.12 (2) for `P`, smoothness for fixed `a`, on both halves**: for every gluing
parameter `(R, ϑ)` and level `m`, `L_a` and `η ↦ P(⊕_a η)` are `C^∞` on the level-`m` blocks,
with the `x` and with the `y` cut-off gluing. -/
theorem saQJVCk_prop412_two_smooth
    (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (R ϑ : ℝ) :
    (ContDiff ℝ ∞ (saQJV_L J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ)) ∧
      ContDiff ℝ ∞ (saQJV_P J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ))) ∧
    (ContDiff ℝ ∞ (saQJV_L J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ)) ∧
      ContDiff ℝ ∞ (saQJV_P J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ))) :=
  ⟨⟨saQJVCk_contDiff_L J q δ h0 hmono m k _, saQJVCk_contDiff_P J q δ h0 hmono m k _⟩,
    ⟨saQJVCk_contDiff_L J q δ h0 hmono m k _, saQJVCk_contDiff_P J q δ h0 hmono m k _⟩⟩

end Ops

end GWMemoir
