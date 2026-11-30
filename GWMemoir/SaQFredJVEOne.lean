import GWMemoir.SaQFredJVDPair

/-!
# Prop 4.12 (1) on the disk `{|a| < 1/2}`, the unglued case `a = 0` included

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (1) (p. 107)
and its proof (pp. 165–168).

**What (1) asserts.**  Given a level `m`, a point `u₀ ∈ E_m` and `ε > 0`,
`‖Â(a, u, η) - Â(a, u₀, η)‖_{F_{m+i}} ≤ ε ‖η‖_{F_{m+i}}` for all `u ∈ E_m` close to `u₀` on
level `m`, all `η ∈ F_{m+i}`, all `a ∈ B_{1/2}` and `i = 0, 1`.  Here `Â(a, u, η) = L_a(u) η`,
and at `a = 0` it is the unglued pair `(A(u⁺) η⁺, A(u⁻) η⁻)` (p. 106).  For `i = 1` the point
`u` is only on level `m` while `η` is on level `m + 1`; the product stays on level `m + 1` by
Thm 5.7 (2) (p. 164).  The proof (pp. 167–168) gets one `ρ` for all `a` from the sc⁰-continuity
of `(a, u) ↦ A(g(a, u))` and compactness of the closed disk.

**How it is proved here.**  On a half of the neck, `L_a(v) g = Σ_i ã_{k i}(c(v) + r(v)) g_i`
(`saQJV_L`), with `T_a(v) = (c(v), r(v))` built from the extended gluings of
`SaQFredJVCZero.lean`: the cut-off gluings at `(R(a), ϑ(a))` for `0 < |a| < 1/2` and the neck
blocks otherwise, `a = 0` in particular.  `T_a` is bounded uniformly in `a ∈ ℂ` and in the atlas
(`saQJVD_norm_TD_unif`), and the operator family `(c, r) ↦ [g ↦ Σ_i ã_{k i}(c + r) g_i]` is
Lipschitz on bounded sets, so `L_a` is Lipschitz on bounded sets uniformly in `a`.

* `i = 0`: the family is `saQJV_M`, which is `C¹` with derivative Lipschitz on bounded sets.
* `i = 1`: the factor `ã(c + r) - ã(c)` lies in `H^{3+m,δ_m}` and `g_i` in `H^{3+m,δ_{m+1}}`.
  Section 1 builds the product `H^{k,σ} × H^{j,δ} → H^{j,δ}` with two weights
  (`saQJVE_mulMix`), the multiplication operators `saQJVE_mul1`, `saQJVE_mulOp`, and shows they
  are Lipschitz on bounded sets (`saQJVE_Phi_lip`, `saQJVE_mul1_lip`, `saQJVE_mulOp_lip`).  The
  operator `L¹_a(v)` on `F_{m+1}` with `v` on level `m` (`saQJVE_L1`) agrees with `L_a(v)` on
  `F_m` through the inclusion `F_{m+1} → F_m` (`saQJVE_incl_L1`).

No compactness in `a` is used, and `ρ` depends only on `m`, `ε` and a bound `ρ₀ ≥ ‖u₀‖`.

## Main results

* `saQJVE_L_lip`: `L_a` on `F_m` and `L¹_a` on `F_{m+1}` are Lipschitz on bounded sets of
  level-`m` blocks, with a constant independent of `a ∈ ℂ` and of the atlas, both halves.
* **`saQJVE_prop412_one_disk`**: (1) in the memoir's form for every `a ∈ ℂ`, so for every
  `a ∈ B_{1/2}`, `i = 0, 1`, both halves; for `i = 1` the difference
  `(L_a(u) - L_a(u₀)) η` is the image of an element of `F_{m+1}` of norm `≤ ε ‖η‖_{F_{m+1}}`.
* `saQJVE_prop412_one_zero`: the case `a = 0` alone, with the neck blocks.
* **`saQJVE_prop412_one_disk_lvl`**: the same for the level maps of the sc-smooth maps
  `(a, u, η) ↦ L_a(u) η` of `saQJVCZ_prop412_LP_disk` (the sc-smoothness asserted in (1)).
* **`saQJVE_prop412_one_disk_sec`**: the same on the section scale `H^{3,δ₀}_c`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold NNReal
open Polyfold Polyfold.CylinderSobolev GWMemoir.SobAlg GWMemoir.SobCompN
open GWMemoir.Neck (glLength glTwist)

noncomputable section

namespace GWMemoir

/-! ## 1. Multiplication with two weights -/

section Mix

variable {n : ℕ} {σ δ : ℝ} {k j : ℕ} (hk : 3 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k) (hσ : 0 ≤ σ)
  (hδ : 0 ≤ δ)

/-- **The product of Thm 5.7 with two weights** as a bounded bilinear map
`H^{k,σ} × H^{j,δ} → H^{j,δ}` (the product lies in `H^{j,σ+δ}`). -/
def saQJVE_mulMix : H k hσ →L[ℝ] H j hδ →L[ℝ] H j hδ :=
  (ContinuousLinearMap.compL ℝ (H j hδ) (H j (add_nonneg hσ hδ)) (H j hδ)
    (inclH hδ (add_nonneg hσ hδ) le_rfl (le_add_of_nonneg_left hσ))).comp
    (mulL hk hj hjk hσ hδ)

lemma saQJVE_val_mulMix (u : H k hσ) (g : H j hδ) :
    (H.val (saQJVE_mulMix hk hj hjk hσ hδ u g) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => H.val u x * H.val g x :=
  val_mulH hk hj hjk hσ hδ u g

variable {a : (Fin n → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a)

/-- **Multiplication by `a(c + r)`** on `H^{j,δ}`, `r ∈ (H^{k,σ})ⁿ`:
`a(c) · id + mul(a(c + r) - a(c))`. -/
def saQJVE_mul1 (z : (Fin n → ℝ) × (Fin n → H k hσ)) : H j hδ →L[ℝ] H j hδ :=
  a z.1 • ContinuousLinearMap.id ℝ (H j hδ) +
    saQJVE_mulMix hk hj hjk hσ hδ (sobCompN_compShift hk hσ ha z.1 z.2)

/-- `saQJVE_mul1 z g` represents `a(c + r) g`. -/
lemma saQJVE_val_mul1 (z : (Fin n → ℝ) × (Fin n → H k hσ)) (g : H j hδ) :
    (H.val (saQJVE_mul1 hk hj hjk hσ hδ ha z g) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => a (z.1 + fun l => H.val (z.2 l) x) * H.val g x := by
  filter_upwards [val_add_ae (a z.1 • g)
      (saQJVE_mulMix hk hj hjk hσ hδ (sobCompN_compShift hk hσ ha z.1 z.2) g),
    val_smul_ae (a z.1) g,
    saQJVE_val_mulMix hk hj hjk hσ hδ (sobCompN_compShift hk hσ ha z.1 z.2) g,
    sobCompN_val_compShift hk hσ ha z.1 z.2] with x h1 h2 h3 h4
  change H.val (a z.1 • g + saQJVE_mulMix hk hj hjk hσ hδ _ g) x = _
  rw [h1, h2, h3, h4, smul_eq_mul]
  ring

/-- **`(c, r) ↦ a(c + r) - a(c)` is Lipschitz on bounded sets** in `ℝⁿ × (H^{k,σ})ⁿ`: its
derivative is Lipschitz on bounded sets (`saQJV_dPhi_lip`), hence bounded on balls. -/
lemma saQJVE_Phi_lip (R : ℝ) : ∃ L, 0 ≤ L ∧ ∀ z z' : (Fin n → ℝ) × (Fin n → H k hσ),
    ‖z‖ ≤ R → ‖z'‖ ≤ R →
      ‖sobCompN_compShift hk hσ ha z.1 z.2 - sobCompN_compShift hk hσ ha z'.1 z'.2‖ ≤
        L * ‖z - z'‖ := by
  obtain ⟨LΦ, hLΦ0, hLΦ⟩ := saQJV_dPhi_lip hk hσ ha (max R 0)
  have hR0 : 0 ≤ max R 0 := le_max_right _ _
  refine ⟨‖saQJV_dPhi hk hσ ha 0‖ + LΦ * max R 0, by positivity, fun z z' hz hz' => ?_⟩
  have hb : ∀ y ∈ closedBall (0 : (Fin n → ℝ) × (Fin n → H k hσ)) (max R 0),
      ‖saQJV_dPhi hk hσ ha y‖ ≤ ‖saQJV_dPhi hk hσ ha 0‖ + LΦ * max R 0 := fun y hy => by
    have hy' : ‖y‖ ≤ max R 0 := by simpa using hy
    have h := hLΦ y 0 hy' (by rw [norm_zero]; exact hR0)
    rw [sub_zero] at h
    have h2 := norm_le_insert' (saQJV_dPhi hk hσ ha y) (saQJV_dPhi hk hσ ha 0)
    have h3 : LΦ * ‖y‖ ≤ LΦ * max R 0 := mul_le_mul_of_nonneg_left hy' hLΦ0
    linarith
  have hzm : z ∈ closedBall (0 : (Fin n → ℝ) × (Fin n → H k hσ)) (max R 0) := by
    rw [mem_closedBall, dist_zero_right]; exact hz.trans (le_max_left _ _)
  have hzm' : z' ∈ closedBall (0 : (Fin n → ℝ) × (Fin n → H k hσ)) (max R 0) := by
    rw [mem_closedBall, dist_zero_right]; exact hz'.trans (le_max_left _ _)
  exact (convex_closedBall (0 : (Fin n → ℝ) × (Fin n → H k hσ))
      (max R 0)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z : (Fin n → ℝ) × (Fin n → H k hσ) => sobCompN_compShift hk hσ ha z.1 z.2)
    (fun y _ => (saQJV_hasFDerivAt_Phi hk hσ ha y).hasFDerivWithinAt) hb hzm' hzm

/-- **`saQJVE_mul1` is Lipschitz on bounded sets.** -/
lemma saQJVE_mul1_lip (R : ℝ) : ∃ L, 0 ≤ L ∧ ∀ z z' : (Fin n → ℝ) × (Fin n → H k hσ),
    ‖z‖ ≤ R → ‖z'‖ ≤ R →
      ‖saQJVE_mul1 hk hj hjk hσ hδ ha z - saQJVE_mul1 hk hj hjk hσ hδ ha z'‖ ≤
        L * ‖z - z'‖ := by
  obtain ⟨LΦ, hLΦ0, hLΦ⟩ := saQJVE_Phi_lip hk hσ ha R
  have hlip : ∃ K : ℝ≥0, LipschitzOnWith K a (closedBall (0 : Fin n → ℝ) (max R 0)) :=
    ha.contDiffOn.exists_lipschitzOnWith (by simp) (convex_closedBall _ _)
      (isCompact_closedBall _ _)
  obtain ⟨Ka, hKa⟩ := hlip
  set M := ‖saQJVE_mulMix hk hj hjk hσ hδ‖
  set I := ‖ContinuousLinearMap.id ℝ (H j hδ)‖
  refine ⟨(Ka : ℝ) * I + M * LΦ, by positivity, fun z z' hz hz' => ?_⟩
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have hz1 : ‖z.1‖ ≤ R := (norm_fst_le z).trans hz
  have hz1' : ‖z'.1‖ ≤ R := (norm_fst_le z').trans hz'
  have hA : |a z.1 - a z'.1| ≤ Ka * ‖z - z'‖ := by
    have h := hKa.dist_le_mul z.1 (by simp [hz1, max_eq_left hR])
      z'.1 (by simp [hz1', max_eq_left hR])
    rw [Real.dist_eq, dist_eq_norm] at h
    exact h.trans (by gcongr; exact norm_fst_le (z - z'))
  have e : saQJVE_mul1 hk hj hjk hσ hδ ha z - saQJVE_mul1 hk hj hjk hσ hδ ha z' =
      (a z.1 - a z'.1) • ContinuousLinearMap.id ℝ (H j hδ) +
        saQJVE_mulMix hk hj hjk hσ hδ (sobCompN_compShift hk hσ ha z.1 z.2 -
          sobCompN_compShift hk hσ ha z'.1 z'.2) := by
    simp only [saQJVE_mul1, map_sub, sub_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have t1 : |a z.1 - a z'.1| * I ≤ Ka * ‖z - z'‖ * I :=
    mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  have t2 : ‖saQJVE_mulMix hk hj hjk hσ hδ (sobCompN_compShift hk hσ ha z.1 z.2 -
      sobCompN_compShift hk hσ ha z'.1 z'.2)‖ ≤ M * (LΦ * ‖z - z'‖) :=
    ((saQJVE_mulMix hk hj hjk hσ hδ).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hLΦ z z' hz hz') (norm_nonneg _))
  nlinarith

end Mix

section MixOp

variable {n : ℕ} {σ δ : ℝ} {k j : ℕ} (hk : 3 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k) (hσ : 0 ≤ σ)
  (hδ : 0 ≤ δ)
variable {ι : Type*} [Fintype ι] {a : ι → (Fin n → ℝ) → ℝ} (ha : ∀ i, ContDiff ℝ ∞ (a i))

/-- **`(g_i) ↦ Σ_i a_i(c + r) g_i`** on `(H^{j,δ})^ι`, with `r ∈ (H^{k,σ})ⁿ`. -/
def saQJVE_mulOp (z : (Fin n → ℝ) × (Fin n → H k hσ)) : (ι → H j hδ) →L[ℝ] H j hδ :=
  ∑ i, saQJV_prj hδ i (saQJVE_mul1 hk hj hjk hσ hδ (ha i) z)

lemma saQJVE_mulOp_apply (z : (Fin n → ℝ) × (Fin n → H k hσ)) (g : ι → H j hδ) :
    saQJVE_mulOp hk hj hjk hσ hδ ha z g = ∑ i, saQJVE_mul1 hk hj hjk hσ hδ (ha i) z (g i) := by
  simp [saQJVE_mulOp]

/-- `saQJVE_mulOp` represents `Σ_i a_i(c + r) g_i`. -/
lemma saQJVE_val_mulOp (z : (Fin n → ℝ) × (Fin n → H k hσ)) (g : ι → H j hδ) :
    (H.val (saQJVE_mulOp hk hj hjk hσ hδ ha z g) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ i, a i (z.1 + fun l => H.val (z.2 l) x) * H.val (g i) x := by
  rw [saQJVE_mulOp_apply]
  exact saQJV_val_sum _ _ fun i => saQJVE_val_mul1 hk hj hjk hσ hδ (ha i) z (g i)

/-- **`saQJVE_mulOp` is Lipschitz on bounded sets.** -/
lemma saQJVE_mulOp_lip (R : ℝ) : ∃ L, 0 ≤ L ∧ ∀ z z' : (Fin n → ℝ) × (Fin n → H k hσ),
    ‖z‖ ≤ R → ‖z'‖ ≤ R →
      ‖saQJVE_mulOp hk hj hjk hσ hδ ha z - saQJVE_mulOp hk hj hjk hσ hδ ha z'‖ ≤
        L * ‖z - z'‖ := by
  choose L hL0 hL using fun i => saQJVE_mul1_lip hk hj hjk hσ hδ (ha i) R
  refine ⟨∑ i, ‖saQJV_prj (j := j) hδ (ι := ι) i‖ * L i, Finset.sum_nonneg fun i _ => by
    have := hL0 i; positivity, fun z z' hz hz' => ?_⟩
  rw [saQJVE_mulOp, saQJVE_mulOp, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← map_sub]
  refine ((saQJV_prj hδ i).le_opNorm _).trans ?_
  rw [mul_assoc]
  gcongr
  exact hL i z z' hz hz'

end MixOp

/-! ## 2. `L_a` on `F_m` and `L¹_a` on `F_{m+1}`, with `v` on level `m` -/

section Ops

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ) (k : Fin (Module.finrank ℝ E))

/-- The inclusion `F_{m+1} → F_m` on one coordinate, `H^{2+(m+1),δ_{m+1}} → H^{2+m,δ_m}`. -/
abbrev saQJVE_incl : saQJV_H δ h0 hmono (m + 1) 2 →L[ℝ] saQJV_H δ h0 hmono m 2 :=
  inclH (δ_nonneg δ h0 hmono m) (δ_nonneg δ h0 hmono (m + 1)) (by omega)
    (hmono.monotone (Nat.le_succ m))

/-- The operator family `(c, r) ↦ [(g_i) ↦ Σ_i ã_{k i}(c + r) g_i]` with `r` in
`H^{3+m,δ_m}` and `g_i` in `H^{2+(m+1),δ_{m+1}}`. -/
abbrev saQJVE_M1 :
    (Fin (Module.finrank ℝ E) → ℝ) × (Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono m 3) →
    ((Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono (m + 1) 2) →L[ℝ]
      saQJV_H δ h0 hmono (m + 1) 2) :=
  saQJVE_mulOp (by omega : 3 ≤ 3 + m) (by omega : 2 ≤ 2 + (m + 1))
    (by omega : 2 + (m + 1) ≤ 3 + m) (δ_nonneg δ h0 hmono m) (δ_nonneg δ h0 hmono (m + 1))
    (saQJV_contDiff_ent J q k)

variable {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
  (cut : Fin (Module.finrank ℝ E) → (blocks A δ h0 hmono) m →L[ℝ] saQJV_H δ h0 hmono m 3)

/-- **`L¹_a(v)`**: `L_a(v)` on `F_{m+1}` for `v` on level `m`. -/
def saQJVE_L1 (v : (blocks A δ h0 hmono) m) :
    (Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono (m + 1) 2) →L[ℝ]
      saQJV_H δ h0 hmono (m + 1) 2 :=
  saQJVE_M1 J q δ h0 hmono m k (saQJV_T δ h0 hmono m cut v)

/-- `L¹_a(v) g` represents `Σ_i ã_{k i}(c(v) + r(v)) g_i`, as `L_a(v) g` does. -/
lemma saQJVE_val_L1 (v : (blocks A δ h0 hmono) m)
    (g : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono (m + 1) 2) :
    (H.val (saQJVE_L1 J q δ h0 hmono m k cut v g) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ i, saQJV_ent J q k i ((fun l => neckCL δ h0 hmono m (glNodeX A, l) v) +
        fun l => H.val (cut l v) x) * H.val (g i) x :=
  saQJVE_val_mulOp _ _ _ _ _ _ _ g

/-- **`L¹_a(v)` is `L_a(v)` on `F_{m+1}`**: through the inclusion `F_{m+1} → F_m`,
`ι (L¹_a(v) g) = L_a(v) (ι g)`. -/
theorem saQJVE_incl_L1 (v : (blocks A δ h0 hmono) m)
    (g : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono (m + 1) 2) :
    saQJVE_incl δ h0 hmono m (saQJVE_L1 J q δ h0 hmono m k cut v g) =
      saQJV_L J q δ h0 hmono m k cut v (fun i => saQJVE_incl δ h0 hmono m (g i)) := by
  refine valCLM_injective (Lp.ext ?_)
  rw [valCLM_inclH]
  filter_upwards [saQJVE_val_L1 J q δ h0 hmono m k cut v g,
    saQJV_val_L J q δ h0 hmono m k cut v (fun i => saQJVE_incl δ h0 hmono m (g i))]
    with x e1 e2
  change H.val (saQJVE_L1 J q δ h0 hmono m k cut v g) x =
    H.val (saQJV_L J q δ h0 hmono m k cut v (fun i => saQJVE_incl δ h0 hmono m (g i))) x
  rw [e1, e2]
  rfl

end Ops

/-! ## 3. Lipschitz bounds uniformly in `a ∈ ℂ` -/

/-- If `F` is `C`-Lipschitz on the ball of radius `ρ₀ + 1`, then
`‖(F u - F u₀) g‖ ≤ ε ‖g‖` for `‖u₀‖ ≤ ρ₀` and `‖u - u₀‖ < min 1 (ε / (C + 1))`. -/
lemma saQJVE_eps_of_lip {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {C ρ₀ ε : ℝ} (hC0 : 0 ≤ C) (hε : 0 < ε) (F : X → Y →L[ℝ] Z)
    (hF : ∀ v v' : X, ‖v‖ ≤ ρ₀ + 1 → ‖v'‖ ≤ ρ₀ + 1 → ‖F v - F v'‖ ≤ C * ‖v - v'‖)
    {u₀ u : X} (hu₀ : ‖u₀‖ ≤ ρ₀) (hu : ‖u - u₀‖ < min 1 (ε / (C + 1))) (g : Y) :
    ‖(F u - F u₀) g‖ ≤ ε * ‖g‖ := by
  have hu1 : ‖u - u₀‖ < 1 := hu.trans_le (min_le_left _ _)
  have hu2 : ‖u - u₀‖ ≤ ε / (C + 1) := hu.le.trans (min_le_right _ _)
  have hun : ‖u‖ ≤ ρ₀ + 1 := by
    have := norm_le_insert' u u₀
    linarith
  have hεC : C * ‖u - u₀‖ ≤ ε := by
    calc C * ‖u - u₀‖ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hu2 hC0
      _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
  have h1 := hF u u₀ hun (by linarith)
  exact ((F u - F u₀).le_opNorm g).trans (by gcongr; exact h1.trans hεC)

/-- `F ∘ T` is Lipschitz on the ball of radius `ρ` when `F` is `L`-Lipschitz on the ball of
radius `max K 0 * max ρ 0` and `‖T‖ ≤ K`. -/
lemma saQJVE_comp_lip {X P W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W] {F : P → W} {L K ρ : ℝ}
    (hL0 : 0 ≤ L) (hF : ∀ p p' : P, ‖p‖ ≤ max K 0 * max ρ 0 → ‖p'‖ ≤ max K 0 * max ρ 0 →
      ‖F p - F p'‖ ≤ L * ‖p - p'‖) (T : X →L[ℝ] P) (hT : ‖T‖ ≤ K) (x x' : X) (hx : ‖x‖ ≤ ρ)
    (hx' : ‖x'‖ ≤ ρ) : ‖F (T x) - F (T x')‖ ≤ (L * max K 0) * ‖x - x'‖ := by
  have hK : ‖T‖ ≤ max K 0 := hT.trans (le_max_left _ _)
  have hTx : ∀ y : X, ‖y‖ ≤ ρ → ‖T y‖ ≤ max K 0 * max ρ 0 := fun y hy =>
    (T.le_opNorm y).trans (mul_le_mul hK (hy.trans (le_max_left _ _)) (norm_nonneg _)
      (le_max_right _ _))
  refine (hF _ _ (hTx x hx) (hTx x' hx')).trans ?_
  rw [← map_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hK (norm_nonneg _))) hL0

section Unif

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ) (k : Fin (Module.finrank ℝ E))

/-- **`L_a` and `L¹_a` are Lipschitz on bounded sets uniformly in `a ∈ ℂ`, `a = 0` included**,
and in the atlas, on both halves, with the extended gluings: for every bound `ρ` there is `C`
with `‖L_a(v) - L_a(v')‖ ≤ C ‖v - v'‖` on `F_m` and `‖L¹_a(v) - L¹_a(v')‖ ≤ C ‖v - v'‖` on
`F_{m+1}`, for all level-`m` blocks with `‖v‖, ‖v'‖ ≤ ρ`. -/
theorem saQJVE_L_lip (ρ : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (a : ℂ),
      ∀ v v' : (blocks A δ h0 hmono) m, ‖v‖ ≤ ρ → ‖v'‖ ≤ ρ →
        ‖saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) v -
            saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) v'‖ ≤
          C * ‖v - v'‖ ∧
        ‖saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) v -
            saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) v'‖ ≤
          C * ‖v - v'‖ ∧
        ‖saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) v -
            saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) v'‖ ≤
          C * ‖v - v'‖ ∧
        ‖saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) v -
            saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) v'‖ ≤
          C * ‖v - v'‖ := by
  obtain ⟨K, -, hK⟩ := saQJVD_norm_TD_unif (E := E) δ h0 hmono m
  obtain ⟨B0, hB00, hB0⟩ := saQJV_comp_F_lip (saQJV_hasFDerivAt_M J q δ h0 hmono m k)
    (saQJV_lipB_dM J q δ h0 hmono m k) K ρ
  obtain ⟨L1, hL10, hL1⟩ := saQJVE_mulOp_lip (by omega : 3 ≤ 3 + m)
    (by omega : 2 ≤ 2 + (m + 1)) (by omega : 2 + (m + 1) ≤ 3 + m) (δ_nonneg δ h0 hmono m)
    (δ_nonneg δ h0 hmono (m + 1)) (saQJV_contDiff_ent J q k) (max K 0 * max ρ 0)
  have hC1 : 0 ≤ L1 * max K 0 := by positivity
  refine ⟨max B0 (L1 * max K 0), le_max_of_le_left hB00, fun A a v v' hv hv' => ?_⟩
  have hd := norm_nonneg (v - v')
  have m0 : ∀ {x : ℝ}, x ≤ B0 * ‖v - v'‖ → x ≤ max B0 (L1 * max K 0) * ‖v - v'‖ := fun h =>
    h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)
  have m1 : ∀ {x : ℝ}, x ≤ (L1 * max K 0) * ‖v - v'‖ →
      x ≤ max B0 (L1 * max K 0) * ‖v - v'‖ := fun h =>
    h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hd)
  refine ⟨m0 (hB0 _ (hK A a).1 v v' hv hv'), m0 (hB0 _ (hK A a).2.2.1 v v' hv hv'),
    m1 ?_, m1 ?_⟩
  · exact saQJVE_comp_lip hL10 hL1 _ (hK A a).1 v v' hv hv'
  · exact saQJVE_comp_lip hL10 hL1 _ (hK A a).2.2.1 v v' hv hv'

/-! ## 4. Prop 4.12 (1) for every `a ∈ ℂ` -/

/-- **Prop 4.12 (1) on the disk, `a = 0` included, `i = 0, 1`, both halves, through `L¹_a`**:
given a level `m`, a bound `ρ₀` and `ε > 0`, there is `ρ > 0` such that for every section
atlas, every `a ∈ ℂ`, all level-`m` blocks `u₀, u` with `‖u₀‖ ≤ ρ₀` and `‖u - u₀‖ < ρ`,
`‖(L_a(u) - L_a(u₀)) g‖ ≤ ε ‖g‖` for `g ∈ F_m` and `‖(L¹_a(u) - L¹_a(u₀)) g‖ ≤ ε ‖g‖` for
`g ∈ F_{m+1}`, with the extended gluings on the `x` and the `y` half. -/
theorem saQJVE_prop412_one_disk_L1 (ρ₀ ε : ℝ) (hε : 0 < ε) : ∃ ρ > 0,
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (a : ℂ),
      ∀ u₀ u : (blocks A δ h0 hmono) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      (∀ g : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono m 2,
        ‖(saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) u -
            saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) u₀) g‖ ≤
          ε * ‖g‖ ∧
        ‖(saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) u -
            saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) u₀) g‖ ≤
          ε * ‖g‖) ∧
      (∀ g : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) →
          saQJV_H δ h0 hmono (m + 1) 2,
        ‖(saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) u -
            saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) u₀) g‖ ≤
          ε * ‖g‖ ∧
        ‖(saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) u -
            saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) u₀) g‖ ≤
          ε * ‖g‖) := by
  obtain ⟨C, hC0, hC⟩ := saQJVE_L_lip J q δ h0 hmono m k (ρ₀ + 1)
  refine ⟨min 1 (ε / (C + 1)), lt_min one_pos (by positivity),
    fun A a u₀ u hu₀ hu => ⟨fun g => ⟨?_, ?_⟩, fun g => ⟨?_, ?_⟩⟩⟩
  · exact saQJVE_eps_of_lip hC0 hε _ (fun v v' hv hv' => (hC A a v v' hv hv').1) hu₀ hu g
  · exact saQJVE_eps_of_lip hC0 hε _ (fun v v' hv hv' => (hC A a v v' hv hv').2.1) hu₀ hu g
  · exact saQJVE_eps_of_lip hC0 hε _ (fun v v' hv hv' => (hC A a v v' hv hv').2.2.1) hu₀ hu g
  · exact saQJVE_eps_of_lip hC0 hε _ (fun v v' hv hv' => (hC A a v v' hv hv').2.2.2) hu₀ hu g

/-- **Prop 4.12 (1) on the disk, `a = 0` included, in the memoir's form**: given a level `m`, a
bound `ρ₀` and `ε > 0`, there is `ρ > 0` such that for every section atlas, every `a ∈ ℂ` (so
every `a ∈ B_{1/2}`), all level-`m` blocks `u₀, u` with `‖u₀‖ ≤ ρ₀` and `‖u - u₀‖ < ρ`, on the
`x` and on the `y` half:
* `i = 0`: `‖(L_a(u) - L_a(u₀)) η‖_{F_m} ≤ ε ‖η‖_{F_m}` for every `η ∈ F_m`;
* `i = 1`: for every `η ∈ F_{m+1}`, `(L_a(u) - L_a(u₀)) (ι η)` is `ι w` for some
  `w ∈ F_{m+1}` with `‖w‖_{F_{m+1}} ≤ ε ‖η‖_{F_{m+1}}`, `ι : F_{m+1} → F_m` the inclusion. -/
theorem saQJVE_prop412_one_disk (ρ₀ ε : ℝ) (hε : 0 < ε) : ∃ ρ > 0,
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (a : ℂ),
      ∀ u₀ u : (blocks A δ h0 hmono) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      (∀ g : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono m 2,
        ‖(saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) u -
            saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) u₀) g‖ ≤
          ε * ‖g‖ ∧
        ‖(saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) u -
            saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) u₀) g‖ ≤
          ε * ‖g‖) ∧
      (∀ g : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) →
          saQJV_H δ h0 hmono (m + 1) 2,
        (∃ w : saQJV_H δ h0 hmono (m + 1) 2,
          saQJVE_incl δ h0 hmono m w =
            (saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) u -
              saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) u₀)
              (fun i => saQJVE_incl δ h0 hmono m (g i)) ∧ ‖w‖ ≤ ε * ‖g‖) ∧
        (∃ w : saQJV_H δ h0 hmono (m + 1) 2,
          saQJVE_incl δ h0 hmono m w =
            (saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) u -
              saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) u₀)
              (fun i => saQJVE_incl δ h0 hmono m (g i)) ∧ ‖w‖ ≤ ε * ‖g‖)) := by
  obtain ⟨ρ, hρ, h⟩ := saQJVE_prop412_one_disk_L1 J q δ h0 hmono m k ρ₀ ε hε
  refine ⟨ρ, hρ, fun A a u₀ u hu₀ hu => ⟨(h A a u₀ u hu₀ hu).1, fun g => ⟨?_, ?_⟩⟩⟩
  · refine ⟨_, ?_, ((h A a u₀ u hu₀ hu).2 g).1⟩
    rw [sub_apply, map_sub, sub_apply]
    exact congrArg₂ (· - ·) (saQJVE_incl_L1 J q δ h0 hmono m k _ u g)
      (saQJVE_incl_L1 J q δ h0 hmono m k _ u₀ g)
  · refine ⟨_, ?_, ((h A a u₀ u hu₀ hu).2 g).2⟩
    rw [sub_apply, map_sub, sub_apply]
    exact congrArg₂ (· - ·) (saQJVE_incl_L1 J q δ h0 hmono m k _ u g)
      (saQJVE_incl_L1 J q δ h0 hmono m k _ u₀ g)

/-- **Prop 4.12 (1) at `a = 0`, both halves, `i = 0, 1`**: the estimates of
`saQJVE_prop412_one_disk_L1` for the unglued maps, built from the neck blocks `w_{jx,l}` and
`w_{jy,l}`, with the same `ρ` as for every `a ≠ 0`. -/
theorem saQJVE_prop412_one_zero (ρ₀ ε : ℝ) (hε : 0 < ε) : ∃ ρ > 0,
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))),
      ∀ u₀ u : (blocks A δ h0 hmono) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      (∀ g : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono m 2,
        ‖(saQJV_L J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l)) u -
            saQJV_L J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l)) u₀) g‖ ≤
          ε * ‖g‖ ∧
        ‖(saQJV_L J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l)) u -
            saQJV_L J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l)) u₀) g‖ ≤
          ε * ‖g‖) ∧
      (∀ g : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) →
          saQJV_H δ h0 hmono (m + 1) 2,
        ‖(saQJVE_L1 J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l)) u -
            saQJVE_L1 J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l)) u₀)
            g‖ ≤ ε * ‖g‖ ∧
        ‖(saQJVE_L1 J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l)) u -
            saQJVE_L1 J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l)) u₀)
            g‖ ≤ ε * ‖g‖) := by
  obtain ⟨ρ, hρ, h⟩ := saQJVE_prop412_one_disk_L1 J q δ h0 hmono m k ρ₀ ε hε
  refine ⟨ρ, hρ, fun A u₀ u hu₀ hu => ?_⟩
  have hX : (fun l => saQJVCZ_cutXF δ h0 hmono A 0 l m) =
      fun l => neckWL δ h0 hmono m (glNodeX A, l) :=
    funext fun l => saQJVD_cutXF_lvl_of_not δ h0 hmono m A saQJVD_zero_not_mem l
  have hY : (fun l => saQJVCZ_cutYF δ h0 hmono A 0 l m) =
      fun l => neckWL δ h0 hmono m (glNodeY A, l) :=
    funext fun l => saQJVD_cutYF_lvl_of_not δ h0 hmono m A saQJVD_zero_not_mem l
  have := h A 0 u₀ u hu₀ hu
  rw [hX, hY] at this
  exact this

/-- **Prop 4.12 (1) for the level maps of the sc-smooth maps, on the disk, both halves**: the
level-`m` maps of the sc-smooth maps `(a, u, η) ↦ L_a(u) η` of `saQJVCZ_prop412_LP_disk` (the
sc-smoothness asserted in (1)) satisfy the estimates of `saQJVE_prop412_one_disk` for all
`a ∈ ℂ`, `a = 0` included: `i = 0` with `η ∈ F_m`, and `i = 1` with `ι η`, `η ∈ F_{m+1}`,
where the difference is `ι w`, `‖w‖_{F_{m+1}} ≤ ε ‖η‖_{F_{m+1}}`. -/
theorem saQJVE_prop412_one_disk_lvl (ρ₀ ε : ℝ) (hε : 0 < ε) : ∃ ρ > 0,
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (a : ℂ),
      ∀ u₀ u : (blocks A δ h0 hmono) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      (∀ g : (saQJVB_GS δ h0 hmono E) m,
        ‖levelMap (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m
              ((a, (u, g)) : (saQJVB_DL δ h0 hmono (A := A) ℂ) m) -
            levelMap (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m
              ((a, (u₀, g)) : (saQJVB_DL δ h0 hmono (A := A) ℂ) m)‖ ≤ ε * ‖g‖ ∧
        ‖levelMap (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m
              ((a, (u, g)) : (saQJVB_DL δ h0 hmono (A := A) ℂ) m) -
            levelMap (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m
              ((a, (u₀, g)) : (saQJVB_DL δ h0 hmono (A := A) ℂ) m)‖ ≤ ε * ‖g‖) ∧
      (∀ g : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) →
          saQJV_H δ h0 hmono (m + 1) 2,
        (∃ w : saQJV_H δ h0 hmono (m + 1) 2,
          saQJVE_incl δ h0 hmono m w =
            levelMap (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m
                ((a, (u, fun i => saQJVE_incl δ h0 hmono m (g i))) :
                  (saQJVB_DL δ h0 hmono (A := A) ℂ) m) -
              levelMap (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m
                ((a, (u₀, fun i => saQJVE_incl δ h0 hmono m (g i))) :
                  (saQJVB_DL δ h0 hmono (A := A) ℂ) m) ∧ ‖w‖ ≤ ε * ‖g‖) ∧
        (∃ w : saQJV_H δ h0 hmono (m + 1) 2,
          saQJVE_incl δ h0 hmono m w =
            levelMap (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m
                ((a, (u, fun i => saQJVE_incl δ h0 hmono m (g i))) :
                  (saQJVB_DL δ h0 hmono (A := A) ℂ) m) -
              levelMap (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m
                ((a, (u₀, fun i => saQJVE_incl δ h0 hmono m (g i))) :
                  (saQJVB_DL δ h0 hmono (A := A) ℂ) m) ∧ ‖w‖ ≤ ε * ‖g‖)) := by
  obtain ⟨ρ, hρ, h⟩ := saQJVE_prop412_one_disk J q δ h0 hmono m k ρ₀ ε hε
  refine ⟨ρ, hρ, fun A a u₀ u hu₀ hu => ?_⟩
  obtain ⟨⟨-, -, hXl⟩, ⟨-, -, hYl⟩, -, -⟩ := saQJVCZ_prop412_LP_disk J q δ h0 hmono k A
  obtain ⟨h1, h2⟩ := h A a u₀ u hu₀ hu
  refine ⟨fun g => ?_, fun g => ?_⟩
  · rw [hXl, hXl, hYl, hYl]
    exact h1 g
  · rw [hXl, hXl, hYl, hYl]
    exact h2 g

/-- **Prop 4.12 (1) on the section scale, on the disk, both halves, `i = 0, 1`**: the estimates
of `saQJVE_prop412_one_disk_L1` for `u₀, u ∈ H^{3+m,δ_m}_c`, read through the inclusion
`saQJVC_secIncl` of the section scale, for every density proof and every `a ∈ ℂ`. -/
theorem saQJVE_prop412_one_disk_sec (ρ₀ ε : ℝ) (hε : 0 < ε) : ∃ ρ > 0,
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (hS : SectionsDense A δ h0 hmono)
      (a : ℂ), ∀ u₀ u : (sectionSc A δ h0 hmono hS) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      (∀ g : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono m 2,
        ‖(saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m)
              (saQJVC_secIncl δ h0 hmono hS m u) -
            saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m)
              (saQJVC_secIncl δ h0 hmono hS m u₀)) g‖ ≤ ε * ‖g‖ ∧
        ‖(saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m)
              (saQJVC_secIncl δ h0 hmono hS m u) -
            saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m)
              (saQJVC_secIncl δ h0 hmono hS m u₀)) g‖ ≤ ε * ‖g‖) ∧
      (∀ g : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) →
          saQJV_H δ h0 hmono (m + 1) 2,
        ‖(saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m)
              (saQJVC_secIncl δ h0 hmono hS m u) -
            saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m)
              (saQJVC_secIncl δ h0 hmono hS m u₀)) g‖ ≤ ε * ‖g‖ ∧
        ‖(saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m)
              (saQJVC_secIncl δ h0 hmono hS m u) -
            saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m)
              (saQJVC_secIncl δ h0 hmono hS m u₀)) g‖ ≤ ε * ‖g‖) := by
  obtain ⟨ρ, hρ, h⟩ := saQJVE_prop412_one_disk_L1 J q δ h0 hmono m k ρ₀ ε hε
  refine ⟨ρ, hρ, fun A hS a u₀ u hu₀ hu => ?_⟩
  have hn : ∀ x : (sectionSc A δ h0 hmono hS) m, ‖saQJVC_secIncl δ h0 hmono hS m x‖ = ‖x‖ :=
    fun _ => rfl
  have hd : ‖saQJVC_secIncl δ h0 hmono hS m u - saQJVC_secIncl δ h0 hmono hS m u₀‖ < ρ := by
    rw [← map_sub, hn]; exact hu
  exact h A a _ _ (by rw [hn]; exact hu₀) hd

end Unif

end GWMemoir
