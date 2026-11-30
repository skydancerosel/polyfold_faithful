import GWMemoir.SaQFredJVHOp

/-!
# `Â(a, u, η)` solves the equations (5.61) for `0 < |a| < 1/2`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the definition of
`Â(a, u, η) = (ξ⁺, ξ⁻)` (p. 106) as the unique solution of

    ⊕̂_a(ξ) = A(⊕_a(u)) · ⊕̂_a(η),        ⊖̂_a(ξ) = 0                        (5.61)

on the cylinder `Z_a` (pp. 106, 165).  Here `⊕̂_a ξ = β_a ξ⁺ + (1 - β_a) ξ⁻(R - s, ϑ - t)` and
`⊖̂_a ξ = -(1 - β_a) ξ⁺ + β_a ξ⁻(R - s, ϑ - t)`, the `y` half read in the `y` coordinates
`(R - s, ϑ - t)`, and `⊕_a(u) = c + ⊕_a(r)` (p. 166) with `c` the asymptotic constant at the
node `x` and `⊕_a(r)` the gluing of the remainders (`glGlueW`).

**`saQJVH_eq561`**: for `0 < |a| < 1/2`, every level `m`, every row `k`, all level-`m` blocks `u`
and `η ∈ F_m ⊕ F_m`, the level-`m` map `(ξ⁺, ξ⁻)` of `saQJVH_Ahat` at `(a, u, η)` satisfies
both equations of (5.61) a.e. on `ℝ × S¹`, coordinate by coordinate.  The proof is the
computation on p. 166: `ξ⁺ = A(g(a, u)) f(a, η)`, `g(a, u) = ⊕_a(u)` where `f(a, η) ≠ 0`, and
`β φ + (1 - β) ψ(-·) = β`, `β ψ + (1 - β) φ(-·) = 1 - β`, `-(1 - β) φ + β ψ(-·) = 0`,
`-(1 - β) ψ + β φ(-·) = 0` (`saQJVH_glue_x`, `saQJVH_glue_y`, `saQJVH_anti_x`,
`saQJVH_anti_y`).  At `a = 0`, `Â(0, u, η) = (A(u⁺) η⁺, A(u⁻) η⁻)` (`saQJVH_Ahat_disk`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The values of the hat gluing -/

section Val

variable {β : ℝ → ℝ} (hβ : IsCutoff β)
include hβ

lemma saQJVH_φ_zero {x : ℝ} (hx : 1 ≤ x) : saQJVH_φ β x = 0 := by
  unfold saQJVH_φ saQJVH_F
  rw [hβ.zero_of_ge hx]; simp

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {ℓ : ℕ}

/-- **The values of the `x` hat gluing** for `0 < |a| < 1/2`:
`φ(s - R/2) η⁺(s, t) + ψ(s - R/2) η⁻(R - s, ϑ - t)` a.e. -/
theorem saQJVH_val_hatX {a : ℂ} (ha : a ∈ omgA) (m : ℕ)
    (x : ((Zs δ h0 hmono ℓ).prod (Zs δ h0 hmono ℓ)) m) :
    ∀ᵐ p ∂cyl, H.val (saQJVH_hatX δ h0 hmono hβ ℓ a m x) p =
      saQJVH_φ β (p.1 - glLength a / 2) * H.val x.1 p +
        saQJVH_ψ β (p.1 - glLength a / 2) * H.val x.2 (rfT (glLength a) (glTwist a) p) := by
  rw [saQJVH_hatX_of_mem ha]
  filter_upwards [val_mulHL_add (((saQJVA_cbdd_β (saQJVH_isCutoff_φ hβ)).shift
      (glLength a / 2)).mult (ℓ + m)) (((saQJVH_cbdd_ψ hβ).shift (glLength a / 2)).mult (ℓ + m))
      x.1 (reflH (glLength a) (glTwist a) x.2), val_reflH (glLength a) (glTwist a) x.2]
    with p e1 e2
  exact e1.trans (by rw [e2]; rfl)

/-- **The values of the `y` hat gluing** for `0 < |a| < 1/2`, in the `y` coordinates. -/
theorem saQJVH_val_hatY {a : ℂ} (ha : a ∈ omgA) (m : ℕ)
    (x : ((Zs δ h0 hmono ℓ).prod (Zs δ h0 hmono ℓ)) m) :
    ∀ᵐ p ∂cyl, H.val (saQJVH_hatY δ h0 hmono hβ ℓ a m x) p =
      saQJVH_φ β (p.1 - glLength a / 2) * H.val x.2 p +
        saQJVH_ψ β (p.1 - glLength a / 2) * H.val x.1 (rfT (glLength a) (glTwist a) p) := by
  rw [saQJVH_hatY_of_mem ha]
  filter_upwards [val_mulHL_add (((saQJVA_cbdd_β (saQJVH_isCutoff_φ hβ)).shift
      (glLength a / 2)).mult (ℓ + m)) (((saQJVH_cbdd_ψ hβ).shift (glLength a / 2)).mult (ℓ + m))
      x.2 (reflH (glLength a) (glTwist a) x.1), val_reflH (glLength a) (glTwist a) x.1]
    with p e1 e2
  exact e1.trans (by rw [e2]; rfl)

end Val

/-! ## 2. The pointwise algebra -/

section Alg

variable {ι : Type} [Fintype ι]

/-- The total gluing of the two halves, pointwise. -/
lemma saQJVH_alg_glue {B φ ψ φ' ψ' : ℝ} (e a b : ι → ℝ) (h1 : B * φ + (1 - B) * ψ' = B)
    (h2 : B * ψ + (1 - B) * φ' = 1 - B) :
    B * ∑ i, e i * (φ * a i + ψ * b i) + (1 - B) * ∑ i, e i * (φ' * b i + ψ' * a i) =
      ∑ i, e i * (B * a i + (1 - B) * b i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (e i * a i) * h1 + (e i * b i) * h2

/-- The anti-gluing of the two halves, pointwise. -/
lemma saQJVH_alg_anti {B φ ψ φ' ψ' : ℝ} (e a b : ι → ℝ) (h1 : -(1 - B) * φ + B * ψ' = 0)
    (h2 : -(1 - B) * ψ + B * φ' = 0) :
    -(1 - B) * ∑ i, e i * (φ * a i + ψ * b i) + B * ∑ i, e i * (φ' * b i + ψ' * a i) = 0 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  linear_combination (e i * a i) * h1 + (e i * b i) * h2

end Alg

/-! ## 3. The equations (5.61) -/

section Eq

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (k : Fin (Module.finrank ℝ E))
  (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E)))

/-- **`Â(a, u, η)` solves (5.61)** for `0 < |a| < 1/2`: with `(ξ⁺, ξ⁻)` the level-`m` map of
`saQJVH_Ahat` at `(a, u, η)`, `R = R(a)`, `ϑ = ϑ(a)`, `β_a(s) = β(s - R/2)`, a.e. on `ℝ × S¹`

* `β_a ξ⁺ + (1 - β_a) ξ⁻(R - s, ϑ - t) = Σ_i ã_{k i}(c + ⊕_a(r)) (β_a η⁺_i + (1 - β_a) η⁻_i(R - s,
  ϑ - t))`, the row `k` of `⊕̂_a(ξ) = A(⊕_a(u)) · ⊕̂_a(η)`;
* `-(1 - β_a) ξ⁺ + β_a ξ⁻(R - s, ϑ - t) = 0`, i.e. `⊖̂_a(ξ) = 0`.

Here `c` is the asymptotic constant at `x` and `⊕_a(r)` the coordinates `glGlueW`. -/
theorem saQJVH_eq561 (m : ℕ) {a : ℂ} (ha : a ∈ omgA) (u : (blocks A δ h0 hmono) m)
    (η : ((saQJVB_GS δ h0 hmono E).prod (saQJVB_GS δ h0 hmono E)) m) :
    ∀ᵐ p ∂cyl,
      βa stdCutoff (glLength a) p.1 * H.val (levelMap (saQJVH_Ahat J q δ h0 hmono k A) m
            ((a, (u, η)) : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m)).1 p +
          (1 - βa stdCutoff (glLength a) p.1) *
            H.val (levelMap (saQJVH_Ahat J q δ h0 hmono k A) m
              ((a, (u, η)) : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m)).2
              (rfT (glLength a) (glTwist a) p) =
        ∑ i, saQJV_ent J q k i ((fun l => neckCL δ h0 hmono m (glNodeX A, l) u) +
            fun l => H.val (glGlueW δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a)
              (glNodeX A) (glNodeY A) m l u) p) *
          (βa stdCutoff (glLength a) p.1 * H.val (η.1 i) p +
            (1 - βa stdCutoff (glLength a) p.1) *
              H.val (η.2 i) (rfT (glLength a) (glTwist a) p)) ∧
      -(1 - βa stdCutoff (glLength a) p.1) *
          H.val (levelMap (saQJVH_Ahat J q δ h0 hmono k A) m
            ((a, (u, η)) : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m)).1 p +
        βa stdCutoff (glLength a) p.1 *
          H.val (levelMap (saQJVH_Ahat J q δ h0 hmono k A) m
            ((a, (u, η)) : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m)).2
            (rfT (glLength a) (glTwist a) p) = 0 := by
  set R := glLength a
  set ϑ := glTwist a
  have hR4 : 4 < R := four_lt_glLength ha.1 ha.2
  have hq := (measurePreserving_rfT R ϑ).quasiMeasurePreserving
  have hβ := isCutoff_stdCutoff
  obtain ⟨-, hl, -⟩ := saQJVH_Ahat_disk J q δ h0 hmono k A
  rw [hl m _ ha.2]
  have hXa : (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) =
      saQJV_cutX δ h0 hmono m A R ϑ :=
    funext fun l => saQJVD_cutXF_lvl_of_mem δ h0 hmono m A ha l
  have hYa : (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) =
      saQJV_cutY δ h0 hmono m A R ϑ :=
    funext fun l => saQJVD_cutYF_lvl_of_mem δ h0 hmono m A ha l
  change (∀ᵐ p ∂cyl, _ * H.val (saQJV_L J q δ h0 hmono m k
      (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) u
        (saQJVH_fX δ h0 hmono isCutoff_stdCutoff a m η)) p + _ * H.val (saQJV_L J q δ h0 hmono m k
      (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) u
        (saQJVH_fY δ h0 hmono isCutoff_stdCutoff a m η)) (rfT R ϑ p) = _ ∧ _)
  rw [hXa, hYa]
  set gX := saQJVH_fX δ h0 hmono isCutoff_stdCutoff a m η
  set gY := saQJVH_fY δ h0 hmono isCutoff_stdCutoff a m η
  set c : Fin (Module.finrank ℝ E) → ℝ := fun l => neckCL δ h0 hmono m (glNodeX A, l) u
  set W := fun l => glGlueW δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l u
  -- the `x` half
  have hX := saQJV_val_L J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) u gX
  have hY := hq.ae (saQJV_val_L J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) u gY)
  have hgX : ∀ᵐ p ∂cyl, ∀ i, H.val (gX i) p =
      saQJVH_φ stdCutoff (p.1 - R / 2) * H.val (η.1 i) p +
        saQJVH_ψ stdCutoff (p.1 - R / 2) * H.val (η.2 i) (rfT R ϑ p) :=
    ae_all_iff.2 fun i => saQJVH_val_hatX hβ ha m ((η.1 i, η.2 i) : _)
  have hgY : ∀ᵐ p ∂cyl, ∀ i, H.val (gY i) (rfT R ϑ p) =
      saQJVH_φ stdCutoff ((rfT R ϑ p).1 - R / 2) * H.val (η.2 i) (rfT R ϑ p) +
        saQJVH_ψ stdCutoff ((rfT R ϑ p).1 - R / 2) * H.val (η.1 i) (rfT R ϑ (rfT R ϑ p)) :=
    hq.ae (ae_all_iff.2 fun i => saQJVH_val_hatY hβ ha m ((η.1 i, η.2 i) : _))
  have hcX : ∀ᵐ p ∂cyl, ∀ l, H.val (saQJV_cutX δ h0 hmono m A R ϑ l u) p =
      βa stdCutoff (R + 4) p.1 * H.val (W l) p :=
    ae_all_iff.2 fun l => val_mulHL _ (Neck.m1 hβ (R + 4) (3 + m)) (W l)
  have hcY : ∀ᵐ p ∂cyl, ∀ l, H.val (saQJV_cutY δ h0 hmono m A R ϑ l u) (rfT R ϑ p) =
      (1 - βa stdCutoff (R - 4) (rfT R ϑ (rfT R ϑ p)).1) *
        H.val (W l) (rfT R ϑ (rfT R ϑ p)) := by
    refine ae_all_iff.2 fun l => ?_
    filter_upwards [hq.ae (val_reflH R ϑ (mulHL _ (Neck.m2 hβ (R - 4) (3 + m)) (W l))),
      hq.ae (hq.ae (val_mulHL _ (Neck.m2 hβ (R - 4) (3 + m)) (W l)))] with p e1 e2
    exact e1.trans e2
  filter_upwards [hX, hY, hgX, hgY, hcX, hcY, ae_snd_mem] with p eX eY egX egY ecX ecY hp
  have hrr : rfT R ϑ (rfT R ϑ p) = p := rfT_rfT hp
  have h1r : (rfT R ϑ p).1 - R / 2 = -(p.1 - R / 2) := by
    change (R - p.1) - R / 2 = _; ring
  rw [hrr] at egY ecY
  rw [h1r] at egY
  set y := p.1 - R / 2
  set G : Fin (Module.finrank ℝ E) → ℝ := c + fun l => H.val (W l) p
  have hB : βa stdCutoff R p.1 = stdCutoff y := rfl
  -- `ξ⁺ = A(⊕_a u) f(a, η)` at `p`
  have hξX : H.val (saQJV_L J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) u gX) p =
      ∑ i, saQJV_ent J q k i G * (saQJVH_φ stdCutoff y * H.val (η.1 i) p +
        saQJVH_ψ stdCutoff y * H.val (η.2 i) (rfT R ϑ p)) := by
    rw [eX]
    rcases lt_or_ge y 1 with h | h
    · have hb : βa stdCutoff (R + 4) p.1 = 1 := βa_one hβ (by simp only [y] at h; linarith)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [egX i]
      congr 2
      funext l
      simp only [Pi.add_apply, ecX l, hb, one_mul, G, c]
    · have h1 : saQJVH_φ stdCutoff y = 0 := saQJVH_φ_zero hβ h
      have h2 : saQJVH_ψ stdCutoff y = 0 := saQJVH_ψ_zero hβ (h.trans (le_abs_self y))
      simp only [egX, h1, h2, zero_mul, add_zero, mul_zero, Finset.sum_const_zero]
  -- `ξ⁻ = A(⊕_a u) f^y(a, η)` at `(R - s, ϑ - t)`
  have hξY : H.val (saQJV_L J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) u gY)
      (rfT R ϑ p) =
      ∑ i, saQJV_ent J q k i G * (saQJVH_φ stdCutoff (-y) * H.val (η.2 i) (rfT R ϑ p) +
        saQJVH_ψ stdCutoff (-y) * H.val (η.1 i) p) := by
    rw [eY]
    rcases lt_or_ge (-1) y with h | h
    · have hb : βa stdCutoff (R - 4) p.1 = 0 := βa_zero hβ (by simp only [y] at h; linarith)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [egY i]
      congr 2
      funext l
      simp only [Pi.add_apply, ecY l, hb, sub_zero, one_mul, G, c]
    · have h1 : saQJVH_φ stdCutoff (-y) = 0 := saQJVH_φ_zero hβ (by linarith)
      have h2 : saQJVH_ψ stdCutoff (-y) = 0 :=
        saQJVH_ψ_zero hβ ((by linarith : (1 : ℝ) ≤ -y).trans (le_abs_self _))
      simp only [egY, h1, h2, zero_mul, add_zero, mul_zero, Finset.sum_const_zero]
  rw [hξX, hξY, hB]
  refine ⟨saQJVH_alg_glue _ _ _ (saQJVH_glue_x hβ y) (saQJVH_glue_y hβ y),
    saQJVH_alg_anti _ _ _ (saQJVH_anti_x hβ y) (saQJVH_anti_y hβ y)⟩

/-- The hypothesis `a ∈ omgA` of `saQJVH_eq561` is met, e.g. by `a = 1/4`. -/
lemma saQJVH_eq561_witness : ((1 / 4 : ℝ) : ℂ) ∈ omgA := by
  refine ⟨by norm_num, ?_⟩
  change ‖ContinuousLinearMap.id ℝ ℂ ((1 / 4 : ℝ) : ℂ)‖ < 1 / 2
  rw [ContinuousLinearMap.id_apply, Complex.norm_real, Real.norm_eq_abs]
  norm_num

end Eq

end GWMemoir
