import SFT.Filler.SectionGaugeRead

/-!
# The centre is a smooth point

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.11.

An sc-Fredholm germ is defined at a smooth point, with an sc⁺-section `s`, `s(0) = f(c)`. In the coordinates by sections along the building the centre is `r = 0`, `a = 0`, the parameters of the asymptotic
operators and the zero section, so it lies on all levels; no further regularity of the building enters here, it enters where the coordinates are constructed (`exists_secCoord_near`).

* **`kcen_mem_smooth`**: the centre `kcen` is a smooth point.
* `mem_smooth_kcen`: the value at the centre of an sc-smooth map is a smooth point.
* **`GaugeOps.isConjugateToBasicGerm_center`**: `GaugeOps.isConjugateToBasicGerm_kcen` without the hypothesis that the centre is a smooth point.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- Every point of a constant scale is smooth. -/
lemma mem_smooth_const {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (x : V) : (x : (ScBanach.const V) 0) ∈ (ScBanach.const V).smooth :=
  (ScBanach.const V).mem_smooth_iff.2 fun m => ⟨x, ScBanach.const_toBase V m x⟩

/-- A pair of smooth points is smooth. -/
lemma mem_smooth_pair {F G : ScBanach} {x : F 0} {y : G 0} (hx : x ∈ F.smooth) (hy : y ∈ G.smooth) : ((x, y) : (F.prod G) 0) ∈ (F.prod G).smooth :=
  (F.prod G).mem_smooth_iff.2 fun m => by
    obtain ⟨x', rfl⟩ := F.mem_smooth_iff.1 hx m
    obtain ⟨y', rfl⟩ := G.mem_smooth_iff.1 hy m
    exact ⟨(x', y'), ScBanach.prod_toBase F G m _⟩

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}
  {Fc : FibreChange C} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)}

/-- **The centre is a smooth point.** -/
theorem kcen_mem_smooth : kcen X 𝒜 h ∈ (KSrc X 𝒜 h).smooth := by
  have h2 : SecSp.cen 𝒜 h X.v₀ ∈ (SecSp 𝒜 h).smooth :=
    letI := X.hB.fintypeFree
    mem_smooth_pair (mem_smooth_const (V := NPar X.B) _) ((EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)).mem_smooth_iff.2 fun m => ⟨0, map_zero _⟩)
  have h1 : (cen X 𝒜 h : (PSrc X 𝒜 h) 0) ∈ (PSrc X 𝒜 h).smooth := mem_smooth_pair (mem_smooth_pair (mem_smooth_const _) (mem_smooth_pair (mem_smooth_const _) h2)) (mem_smooth_const _)
  exact (isScSmooth_projK 0).mem_smooth (mem_univ _) h1

lemma kcen_mem_kquad : kcen X 𝒜 h ∈ kquad X 𝒜 h := fun _ => le_rfl

/-- **The value at the centre** of a map which is sc-smooth near the centre is a smooth point. -/
theorem mem_smooth_kcen {F : ScBanach} {g : (KSrc X 𝒜 h) 0 → F 0} (hg : IsScSmooth (E := KSrc X 𝒜 h) (F := F) (W ∩ kquad X 𝒜 h) g) (hcW : kcen X 𝒜 h ∈ W) : g (kcen X 𝒜 h) ∈ F.smooth :=
  (hg 0).mem_smooth ⟨hcW, kcen_mem_kquad⟩ kcen_mem_smooth

namespace GaugeOps

variable (G : GaugeOps Fc) {S : ℝ}

/-- **At the centre**: if `v ↦ g(c + v) - g(c)`, `g = Θ' f`, is conjugate to a basic germ, then so is `v ↦ f(c + v) - Θ(c + v) f(c)`. -/
theorem isConjugateToBasicGerm_center (hW : IsOpen W) (hcW : kcen X 𝒜 h ∈ W) (hS : Fc.s₀ + 3 ≤ S) (hd : ∀ p ∈ W ∩ kquad X 𝒜 h, GaugeDom C S p)
    (hg : IsConjugateToBasicGerm (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W} ∩ kquad X 𝒜 h)
      fun v => G.tgtInv (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h + v)) - G.tgtInv (kcen X 𝒜 h) 0 (f (kcen X 𝒜 h))) :
    IsConjugateToBasicGerm (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W} ∩ kquad X 𝒜 h) fun v => f (kcen X 𝒜 h + v) - G.tgt (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h)) :=
  G.isConjugateToBasicGerm_kcen hW hcW hS hd kcen_mem_smooth hg

end GaugeOps

end SFT.Filler
