import GWMemoir.P1Ho1
import GWMemoir.P1BunN4Fib
import GWMemoir.P1Hs6

/-!
# Superposition terms of order zero, and forms carried away from the middle of the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (pp. 49–52), Theorem 5.7
(p. 164) and §4 (pp. 101–121), for genus `0`, `Q = ℙ¹ = S²`.

If `A(y)` is a smooth family of holomorphic automorphisms of `ℙ¹`, then
`∂̄(A·w) = dA(∂̄w + s_A(w))`, where `s_A(w)(y)` is a smooth function of `y` and `w(y)`, without a
derivative of `w`, and vanishes where `A` is locally constant.  This file contains the two general
facts about such terms which `GWMemoir.p1ho_point_add` needs.

* `P1hoLvl U s`: on every level `s` is `C^∞` from `U_m` into the next level;
  `P1hoLvl.plus`: then `s` is of order zero; `P1hoLvl.comp_op`: composition with sc-operators on
  both sides; `P1hoLvl.add`: sums;
* **`p1ho_lvl_mul`**, **`p1ho_plus_mul`**: over `S²`, along any smooth map `u`, the map
  `ξ ↦ g(p, λ, ξ(p)) ζ` with smooth coefficients `g` and a smooth form `ζ` has this property;
* **`p1ho_rho_fixed_of_disc`**: a form whose readings at the nodes vanish is fixed by every
  projection `ρ_a` of a tree chart;
* **`p1ho_rho_fixed`**, **`p1ho_rho_fixed_small`**: a form whose readings at the nodes are carried
  by `s ≤ s₀ + s₁` on the necks is fixed by `ρ_a` as soon as `s₁ + 1 ≤ R(aⱼ)/2` at the nodes with
  `aⱼ ≠ 0`; this holds for all `‖a‖ < ε`, with `ε` depending only on `s₁`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (glLength glTwist isCutoff_stdCutoff Van)

/-! ## 1. Maps which are smooth into the next level -/

/-- On every level `s` is `C^∞` from `U_m` into `F_{m+1}`. -/
def P1hoLvl {E F : ScBanach} (U : Set (E 0)) (s : E 0 → F 0) : Prop :=
  ∀ m, ∃ S : E m → F (m + 1), ContDiffOn ℝ ∞ S (E.lvlSet U m) ∧
    ∀ x ∈ E.lvlSet U m, F.toBase (m + 1) (S x) = s (E.toBase m x)

section Lvl

variable {E F E' F' : ScBanach} {U : Set (E 0)} {s t : E 0 → F 0}

/-- Such a map is of order zero. -/
theorem P1hoLvl.plus (hU : IsOpen U) (h : P1hoLvl U s) : P1hoPlus U s :=
  (P1hoPlus.of_levels hU h).1

/-- Sums. -/
theorem P1hoLvl.add (hs : P1hoLvl U s) (ht : P1hoLvl U t) : P1hoLvl U fun x => s x + t x := by
  intro m
  obtain ⟨S, hS, hSb⟩ := hs m
  obtain ⟨R, hR, hRb⟩ := ht m
  exact ⟨fun x => S x + R x, hS.add hR, fun x hx => by rw [map_add, hSb x hx, hRb x hx]⟩

/-- **Composition with sc-operators on both sides.** -/
theorem P1hoLvl.comp_op (hs : P1hoLvl U s) (L : ScOperator E' E) (M : ScOperator F F') :
    P1hoLvl (L 0 ⁻¹' U) fun x => M 0 (s (L 0 x)) := by
  intro m
  obtain ⟨S, hS, hSb⟩ := hs m
  have hL : ∀ x : E' m, E.toBase m (L m x) = L 0 (E'.toBase m x) := fun x => L.toBase_comm m x
  have hm : ∀ x ∈ E'.lvlSet (L 0 ⁻¹' U) m, L m x ∈ E.lvlSet U m := fun x hx => by
    change E.toBase m (L m x) ∈ U
    rw [hL]; exact hx
  refine ⟨fun x => M (m + 1) (S (L m x)),
    (M (m + 1)).contDiff.comp_contDiffOn (hS.comp (L m).contDiff.contDiffOn hm), fun x hx => ?_⟩
  rw [M.toBase_comm, hSb _ (hm x hx), hL]

end Lvl

/-! ## 2. Superposition over the sphere -/

section Mul

variable {u : sphere3.S → S2} {E' E'' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [NormedAddCommGroup E''] [InnerProductSpace ℝ E'']
  [FiniteDimensional ℝ E''] {A : SectionAtlas (E := E2) sphere3 u} {d : ℕ}
  (g : P1hsCoef A d (Module.finrank ℝ E'') (Module.finrank ℝ E'))
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **`ξ ↦ g(p, λ, ξ) ζ` is `C^∞` from level `m` to level `m + 1`** when the form `ζ` is smooth. -/
theorem p1ho_lvl_mul (lam : Fin d → ℝ) {w : (fibreBlocks (p1nsCst E' A) δ h0 hmono) 0}
    (hw : w ∈ (fibreBlocks (p1nsCst E' A) δ h0 hmono).smooth) :
    P1hoLvl (E := blocks A δ h0 hmono) (F := fibreBlocks (p1nsCst E'' A) δ h0 hmono) univ
      fun v => p1hsC_L g hu hA G δ h0 hmono 0 0 (by omega) lam v w := by
  intro m
  obtain ⟨w', hw'⟩ := (ScScale.mem_smooth_iff _).1 hw (m + 1)
  refine ⟨fun v => p1hsC_L g hu hA G δ h0 hmono m (m + 1) le_rfl lam v w', ?_, fun v _ => ?_⟩
  · exact ((contDiff_p1hsC_L g hu hA G δ h0 hmono m (m + 1) le_rfl).comp
      ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).contDiffOn
  · rw [p1hsC_L_toBase]
    exact congrArg _ hw'

/-- **`ξ ↦ g(p, λ, ξ) ζ` is of order zero** when `ζ` is smooth. -/
theorem p1ho_plus_mul (lam : Fin d → ℝ) {w : (fibreBlocks (p1nsCst E' A) δ h0 hmono) 0}
    (hw : w ∈ (fibreBlocks (p1nsCst E' A) δ h0 hmono).smooth) :
    P1hoPlus (E := blocks A δ h0 hmono) (F := fibreBlocks (p1nsCst E'' A) δ h0 hmono) univ
      fun v => p1hsC_L g hu hA G δ h0 hmono 0 0 (by omega) lam v w :=
  (p1ho_lvl_mul g hu hA G δ h0 hmono lam hw).plus isOpen_univ

end Mul

/-! ## 3. Forms fixed by the projections of a tree chart -/

section Fixed

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

local notation "vl" => valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)

/-- **A form whose readings at the nodes vanish is fixed by every `ρ_a`.** -/
theorem p1ho_rho_fixed_of_disc (a : Fin T.k → ℂ) {ξ : (ntFib C) 0}
    (h : ∀ j, ntRegQ₂ C j 0 ξ = 0) : p1b3Rho C a 0 ξ = ξ :=
  p1b3Rho_eq_self_of C a ξ fun j _ => by rw [h j, map_zero]

/-- The readings of `ξ` at the nodes are carried by `s ≤ s₀ + s₁` on the two necks. -/
def P1hoNear (s₁ : ℝ) (ξ : (ntFib C) 0) : Prop :=
  ∀ j k, Van (Ioi (C.A.s0 (ntNodeX C.A j) + s₁)) (vl (((ntRegQ₂ C j 0 ξ).1).2 (ntNodeX C.A j, k))) ∧
    Van (Ioi (C.A.s0 (ntNodeY C.A j) + s₁)) (vl (((ntRegQ₂ C j 0 ξ).1).2 (ntNodeY C.A j, k)))

/-- **A form carried near the discs is fixed by `ρ_a`** when `s₁ + 1 ≤ R(aⱼ)/2` at the nodes with
`aⱼ ≠ 0`. -/
theorem p1ho_rho_fixed (a : Fin T.k → ℂ) {s₁ : ℝ} (hR : ∀ j, a j ≠ 0 → s₁ + 1 ≤ glLength (a j) / 2)
    {ξ : (ntFib C) 0} (h : P1hoNear C s₁ ξ) : p1b3Rho C a 0 ξ = ξ :=
  p1b3Rho_eq_self_of C a ξ fun j hj => p1b4_idxTh_eq_zero C j _ _ fun k =>
    (ntg1_hat_anti_of_near C.δ C.h0 C.hmono (glLength (a j)) (glTwist (a j)) (ntNodeX C.A j)
      (ntNodeY C.A j) (hR j hj) _ k (h j k).1 (h j k).2).2

/-- **The same for all small gluing parameters**, with a bound depending only on `s₁`. -/
theorem p1ho_rho_fixed_small (s₁ : ℝ) : ∃ ε > 0, ∀ a : Fin T.k → ℂ, ‖a‖ < ε →
    ∀ ξ : (ntFib C) 0, P1hoNear C s₁ ξ → p1b3Rho C a 0 ξ = ξ := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (Neck.eventually_le_glLength (2 * (s₁ + 1)))
  exact ⟨ε, hε, fun a ha ξ hξ => p1ho_rho_fixed C a
    (fun j hj => by linarith [h (y := a j) (by
      rw [dist_zero_right]; exact (norm_le_pi_norm a j).trans_lt ha) hj]) hξ⟩

end Fixed

end GWMemoir
