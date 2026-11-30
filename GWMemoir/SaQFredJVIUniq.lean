import GWMemoir.SaQFredJVHEq

/-!
# `Â(a, u, η)` is the unique solution of (5.61)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the definition of
`Â(a, u, η) = (ξ⁺, ξ⁻)` (p. 106) as the unique solution of

    ⊕̂_a(ξ) = A(⊕_a(u)) · ⊕̂_a(η),        ⊖̂_a(ξ) = 0                        (5.61)

with `⊕̂_a ξ = β_a ξ⁺ + (1 - β_a) ξ⁻(R - s, ϑ - t)` and
`⊖̂_a ξ = -(1 - β_a) ξ⁺ + β_a ξ⁻(R - s, ϑ - t)`.  Pointwise this is a linear system in
`(ξ⁺(s, t), ξ⁻(R - s, ϑ - t))` with determinant `γ_a = β_a² + (1 - β_a)² > 0` (p. 165).

* `saQJVI_gamma_pos`: `β² + (1 - β)² > 0` for every real `β`.
* `saQJVI_unique_of_eqs`: two pairs `ξ, ζ` of `H^{k,δ}` functions which satisfy, a.e. on
  `ℝ × S¹`, `B ξ⁺ + (1 - B) ξ⁻ ∘ r = F`, `-(1 - B) ξ⁺ + B ξ⁻ ∘ r = 0` with the same `F`, any
  real `B`, and `r = rfT R ϑ` the reflection `(s, t) ↦ (R - s, ϑ - t)`, are equal.
* **`saQJVI_eq561_unique`**: for `0 < |a| < 1/2`, every level `m`, row `k`, blocks `u` and
  `η ∈ F_m ⊕ F_m`, every pair `ξ ∈ F_m ⊕ F_m` that solves (5.61) a.e. is the level map of
  `saQJVH_Ahat` at `(a, u, η)`; with `saQJVH_eq561`, `Â(a, u, η)` is the unique solution.
  Its hypothesis `a ∈ omgA` is met (`saQJVH_eq561_witness`), and the level map of `Â` itself
  solves the system (`saQJVI_eq561_iff`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The determinant and the pointwise system -/

/-- **The determinant of (5.61) is positive**: `β² + (1 - β)² > 0`. -/
lemma saQJVI_gamma_pos (B : ℝ) : 0 < B ^ 2 + (1 - B) ^ 2 := by
  nlinarith [sq_nonneg (B - 1 / 2)]

/-- The pointwise system has only the trivial solution. -/
lemma saQJVI_alg_unique {B x y : ℝ} (h1 : B * x + (1 - B) * y = 0)
    (h2 : -(1 - B) * x + B * y = 0) : x = 0 ∧ y = 0 := by
  have hγ := saQJVI_gamma_pos B
  have hx : (B ^ 2 + (1 - B) ^ 2) * x = 0 := by linear_combination B * h1 - (1 - B) * h2
  have hy : (B ^ 2 + (1 - B) ^ 2) * y = 0 := by linear_combination (1 - B) * h1 + B * h2
  exact ⟨(mul_eq_zero.1 hx).resolve_left hγ.ne', (mul_eq_zero.1 hy).resolve_left hγ.ne'⟩

/-! ## 2. Uniqueness for pairs of cylinder functions -/

section Unique

variable {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- **Uniqueness of the solution of (5.61)**: two pairs `ξ, ζ` with, a.e. on `ℝ × S¹`,
`B ξ⁺ + (1 - B) ξ⁻(R - s, ϑ - t) = F`, `-(1 - B) ξ⁺ + B ξ⁻(R - s, ϑ - t) = 0` and the same for
`ζ`, are equal. -/
theorem saQJVI_unique_of_eqs (R ϑ : ℝ) (B F : ℝ × ℝ → ℝ) (ξ ζ : H k hd × H k hd)
    (hξ1 : ∀ᵐ p ∂cyl, B p * H.val ξ.1 p + (1 - B p) * H.val ξ.2 (rfT R ϑ p) = F p)
    (hξ2 : ∀ᵐ p ∂cyl, -(1 - B p) * H.val ξ.1 p + B p * H.val ξ.2 (rfT R ϑ p) = 0)
    (hζ1 : ∀ᵐ p ∂cyl, B p * H.val ζ.1 p + (1 - B p) * H.val ζ.2 (rfT R ϑ p) = F p)
    (hζ2 : ∀ᵐ p ∂cyl, -(1 - B p) * H.val ζ.1 p + B p * H.val ζ.2 (rfT R ϑ p) = 0) :
    ξ = ζ := by
  have hq := (measurePreserving_rfT R ϑ).quasiMeasurePreserving
  have hd0 : ∀ᵐ p ∂cyl, H.val ξ.1 p = H.val ζ.1 p ∧
      H.val ξ.2 (rfT R ϑ p) = H.val ζ.2 (rfT R ϑ p) := by
    filter_upwards [hξ1, hξ2, hζ1, hζ2] with p e1 e2 e3 e4
    obtain ⟨hx, hy⟩ := saQJVI_alg_unique (B := B p)
      (x := H.val ξ.1 p - H.val ζ.1 p) (y := H.val ξ.2 (rfT R ϑ p) - H.val ζ.2 (rfT R ϑ p))
      (by linear_combination e1 - e3) (by linear_combination e2 - e4)
    exact ⟨sub_eq_zero.1 hx, sub_eq_zero.1 hy⟩
  have h2 : ∀ᵐ p ∂cyl, H.val ξ.2 p = H.val ζ.2 p := by
    filter_upwards [hq.ae hd0, ae_snd_mem] with p hp hs
    have e := hp.2
    rwa [rfT_rfT hs] at e
  refine Prod.ext ?_ ?_
  · apply valCLM_injective
    apply Lp.ext
    filter_upwards [hd0] with p hp
    exact hp.1
  · apply valCLM_injective
    apply Lp.ext
    filter_upwards [h2] with p hp
    exact hp

end Unique

/-! ## 3. `Â(a, u, η)` is the unique solution -/

section Eq

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (k : Fin (Module.finrank ℝ E))
  (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E)))

/-- The row `k` of `A(⊕_a(u)) · ⊕̂_a(η)` at `p`, the right-hand side of (5.61). -/
def saQJVI_rhs (m : ℕ) (a : ℂ) (u : (blocks A δ h0 hmono) m)
    (η : ((saQJVB_GS δ h0 hmono E).prod (saQJVB_GS δ h0 hmono E)) m) (p : ℝ × ℝ) : ℝ :=
  ∑ i, saQJV_ent J q k i ((fun l => neckCL δ h0 hmono m (glNodeX A, l) u) +
      fun l => H.val (glGlueW δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a)
        (glNodeX A) (glNodeY A) m l u) p) *
    (βa stdCutoff (glLength a) p.1 * H.val (η.1 i) p +
      (1 - βa stdCutoff (glLength a) p.1) * H.val (η.2 i) (rfT (glLength a) (glTwist a) p))

/-- **`Â(a, u, η)` is the unique solution of (5.61)** for `0 < |a| < 1/2`: every pair
`ξ = (ξ⁺, ξ⁻) ∈ F_m ⊕ F_m` with, a.e. on `ℝ × S¹`,
`β_a ξ⁺ + (1 - β_a) ξ⁻(R - s, ϑ - t) = Σ_i ã_{ki}(c + ⊕_a(r)) (β_a η⁺_i + (1 - β_a) η⁻_i(R - s,
ϑ - t))` and `-(1 - β_a) ξ⁺ + β_a ξ⁻(R - s, ϑ - t) = 0` is the level-`m` map of `saQJVH_Ahat`
at `(a, u, η)`. -/
theorem saQJVI_eq561_unique (m : ℕ) {a : ℂ} (ha : a ∈ omgA) (u : (blocks A δ h0 hmono) m)
    (η : ((saQJVB_GS δ h0 hmono E).prod (saQJVB_GS δ h0 hmono E)) m)
    (ξ : ((Zs δ h0 hmono 2).prod (Zs δ h0 hmono 2)) m)
    (h1 : ∀ᵐ p ∂cyl, βa stdCutoff (glLength a) p.1 * H.val ξ.1 p +
        (1 - βa stdCutoff (glLength a) p.1) * H.val ξ.2 (rfT (glLength a) (glTwist a) p) =
      saQJVI_rhs J q δ h0 hmono k A m a u η p)
    (h2 : ∀ᵐ p ∂cyl, -(1 - βa stdCutoff (glLength a) p.1) * H.val ξ.1 p +
        βa stdCutoff (glLength a) p.1 * H.val ξ.2 (rfT (glLength a) (glTwist a) p) = 0) :
    ξ = levelMap (saQJVH_Ahat J q δ h0 hmono k A) m
      ((a, (u, η)) : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m) := by
  have e := saQJVH_eq561 J q δ h0 hmono k A m ha u η
  exact saQJVI_unique_of_eqs (glLength a) (glTwist a) (fun p => βa stdCutoff (glLength a) p.1)
    (saQJVI_rhs J q δ h0 hmono k A m a u η) ξ _ h1 h2
    (e.mono fun _ hp => hp.1) (e.mono fun _ hp => hp.2)

/-- **(5.61) characterises `Â(a, u, η)`** for `0 < |a| < 1/2`: a pair `ξ ∈ F_m ⊕ F_m` solves
(5.61) a.e. if and only if it is the level-`m` map of `saQJVH_Ahat` at `(a, u, η)`. -/
theorem saQJVI_eq561_iff (m : ℕ) {a : ℂ} (ha : a ∈ omgA) (u : (blocks A δ h0 hmono) m)
    (η : ((saQJVB_GS δ h0 hmono E).prod (saQJVB_GS δ h0 hmono E)) m)
    (ξ : ((Zs δ h0 hmono 2).prod (Zs δ h0 hmono 2)) m) :
    ((∀ᵐ p ∂cyl, βa stdCutoff (glLength a) p.1 * H.val ξ.1 p +
        (1 - βa stdCutoff (glLength a) p.1) * H.val ξ.2 (rfT (glLength a) (glTwist a) p) =
      saQJVI_rhs J q δ h0 hmono k A m a u η p) ∧
      ∀ᵐ p ∂cyl, -(1 - βa stdCutoff (glLength a) p.1) * H.val ξ.1 p +
        βa stdCutoff (glLength a) p.1 * H.val ξ.2 (rfT (glLength a) (glTwist a) p) = 0) ↔
    ξ = levelMap (saQJVH_Ahat J q δ h0 hmono k A) m
      ((a, (u, η)) : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m) := by
  refine ⟨fun h => saQJVI_eq561_unique J q δ h0 hmono k A m ha u η ξ h.1 h.2, fun h => ?_⟩
  subst h
  have e := saQJVH_eq561 J q δ h0 hmono k A m ha u η
  exact ⟨e.mono fun _ hp => hp.1, e.mono fun _ hp => hp.2⟩

end Eq

end GWMemoir
