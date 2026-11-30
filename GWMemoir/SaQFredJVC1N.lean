import GWMemoir.SaQFredJVC1
import GWMemoir.SaQFredJVLev

/-!
# Prop 4.12 (2), (3) for `P` on the two halves of the neck, on every level, uniformly in `a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (2), (3)
(p. 107) and their proof (pp. 168–169), for the correction term `P` of `GWMemoir.SaQFredJV`.

## The memoir's statements

For a fixed gluing parameter `a` and level `m`, `L_a(u) = Â(a, u, ·) ∈ L(F_m, F_m)`, with
`Â(a, u, η)` the solution of `⊕_a ξ = A(⊕_a u) ⊕̂_a η`, `⊖_a ξ = 0`.
* (2) `L_a : E_m → L(F_m, F_m)` is `C¹`, with `DL_a(u) û · η = B̂(a, u, û, η)`, `B(p, q) = DA(p) q`,
  and `(a, u, û, η) ↦ DL_a(u) û · η` is sc-smooth;
* (3) given `u₀ ∈ E_m` and `ε > 0`, `‖[DL_a(u) û - DL_a(u₀) û] η‖ ≤ ε ‖û‖ ‖η‖` for all `a`,
  all `u` close to `u₀` on level `m`, all `û` and `η`.

## Reading

On the `x` half `(1, R/2 + 1) × S¹` the memoir writes `ξ⁺ = A(g(a, u)) f(a, η)` with
`g(a, u) = c + β_a(s - 2) ⊕_a(r)` (5.63).  For `P`, with blocks `v` on level `m`:
* `c(v)_l = neckCL (x, l) v` is the asymptotic constant and `r(v)_l = glCutG … l v` the cut-off
  gluing; `T_a(v) = (c(v), r(v))` is linear with `‖T_a‖ ≤ K` uniformly in the atlas and in `a`
  (`saQJV_T`, `saQJV_norm_TD_le`, from `norm_glCutG_le`; on the `y` half `norm_glCutY_le`);
* `L_a(v) g = (g_i) ↦ Σ_i ã_{k i}(c(v) + r(v)) g_i` is `saQJV_mulOp` at `T_a(v)` (`saQJV_L`),
  with `ã_{k i}` the entries `ã^t_{kl}`, `ã^s_{kl}` of `GWMemoir.SaQFredJVSc2` (`saQJV_ent`);
* the derivative blocks `D_a(v) = (∂_t r(v), ∂_s r(v))` are linear, bounded uniformly in `a`
  (`saQJV_D`), and `P_a(v) = L_a(v)(D_a(v))` (`saQJV_P`) represents the coordinate `k` of
  `P(⊕_a η)` on the half (`saQJV_P_read`).

## Results

1. **Prop 4.12 (2), the `C¹` part** (`saQJV_prop412_two_partial`, both halves): for fixed `a`
   and level `m`, `L_a` is `C¹` on the level-`m` blocks with derivative
   `DL_a(v) = DM(T_a v) ∘ T_a` (`saQJV_hasFDerivAt_L`, `saQJV_contDiff_L`), and `DL_a(v) v̂ · g`
   represents `Σ_i (Σ_l ∂_l ã_{k i}(c(v) + r(v)) (c(v̂)_l + r(v̂)_l)) g_i`, the memoir's (5.65)
   (`saQJV_val_dL`).
2. **Prop 4.12 (3), uniformly in `a`**: `DL_a` is Lipschitz on bounded sets with a constant
   independent of the atlas and of `a`, on both halves (`saQJV_dL_lip`), which gives the
   memoir's (3) at every `u₀` (`saQJV_prop412_three`).
3. **`η ↦ P(⊕_a η)` is `C¹`** (`saQJV_hasFDerivAt_P`, `saQJV_contDiff_P`) with derivative
   Lipschitz on bounded sets uniformly in `a`, and `‖DP_a(v)‖ ≤ C ‖v‖` (`saQJV_dP_lip`,
   `saQJV_norm_dP_le`); `P_a(v)` is the coordinate `k` of `P(⊕_a η)` on each half for small `v`
   (`saQJV_P_read`).
4. **Witness** (`saQJV_C1_witness`): a nonzero section meets all hypotheses of the readings on
   every level.

## What this file leaves open

The second half of (2), sc-smoothness of `(a, u, û, η) ↦ DL_a(u) û · η` jointly in the gluing
parameter and with all higher derivatives, needs the several-variable composition in `C^k` for
every `k` and the dependence of the cut-off gluing on `a`; neither is formalized.  The gluing
parameters here are `R ≥ 0` (`R ≥ 4` for the readings), every `ϑ`; the memoir's `a = 0` is the
unglued case and is not part of these statements.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. `x ↦ F(T x)(D x)` for a `C¹` operator family `F` -/

section Abstract

variable {P Y Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {F : P → (Y →L[ℝ] Z)} {F' : P → (P →L[ℝ] (Y →L[ℝ] Z))}

/-- The hypothesis that `F'` is Lipschitz on bounded sets. -/
def SaQJVLipB (F' : P → (P →L[ℝ] (Y →L[ℝ] Z))) : Prop :=
  ∀ ρ : ℝ, ∃ L, 0 ≤ L ∧ ∀ p p' : P, ‖p‖ ≤ ρ → ‖p'‖ ≤ ρ → ‖F' p - F' p'‖ ≤ L * ‖p - p'‖

lemma saQJV_comp_hasFDerivAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hF : ∀ p, HasFDerivAt F (F' p) p) (T : X →L[ℝ] P) (x : X) :
    HasFDerivAt (fun x => F (T x)) ((F' (T x)).comp T) x :=
  (hF (T x)).comp x T.hasFDerivAt

/-- `(F' ∘ T) ∘ T` is Lipschitz on bounded sets, uniformly for `‖T‖ ≤ K`. -/
lemma saQJV_comp_lip (hL : SaQJVLipB F') (K ρ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : X →L[ℝ] P),
      ‖T‖ ≤ K → ∀ x x' : X, ‖x‖ ≤ ρ → ‖x'‖ ≤ ρ →
        ‖(F' (T x)).comp T - (F' (T x')).comp T‖ ≤ C * ‖x - x'‖ := by
  obtain ⟨L, hL0, hL⟩ := hL (max K 0 * max ρ 0)
  refine ⟨L * max K 0 * max K 0, by positivity, fun {X} _ _ T hT x x' hx hx' => ?_⟩
  have hK : ‖T‖ ≤ max K 0 := hT.trans (le_max_left _ _)
  have hTx : ∀ y : X, ‖y‖ ≤ ρ → ‖T y‖ ≤ max K 0 * max ρ 0 := fun y hy =>
    (T.le_opNorm y).trans (mul_le_mul hK (hy.trans (le_max_left _ _)) (norm_nonneg _)
      (le_max_right _ _))
  rw [← ContinuousLinearMap.sub_comp]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 := hL (T x) (T x') (hTx x hx) (hTx x' hx')
  rw [← map_sub] at h1
  have h3 : ‖F' (T x) - F' (T x')‖ ≤ L * (max K 0 * ‖x - x'‖) :=
    h1.trans (mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hK (norm_nonneg _))) hL0)
  calc _ ≤ L * (max K 0 * ‖x - x'‖) * max K 0 :=
        mul_le_mul h3 hK (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- `(F' ∘ T) ∘ T` is bounded on bounded sets, uniformly for `‖T‖ ≤ K`. -/
lemma saQJV_comp_bound (hL : SaQJVLipB F') (K ρ : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : X →L[ℝ] P),
      ‖T‖ ≤ K → ∀ x : X, ‖x‖ ≤ ρ → ‖(F' (T x)).comp T‖ ≤ B := by
  obtain ⟨L, hL0, hL⟩ := hL (max K 0 * max ρ 0)
  refine ⟨(‖F' 0‖ + L * (max K 0 * max ρ 0)) * max K 0, by positivity,
    fun {X} _ _ T hT x hx => ?_⟩
  have hK : ‖T‖ ≤ max K 0 := hT.trans (le_max_left _ _)
  have hTx : ‖T x‖ ≤ max K 0 * max ρ 0 :=
    (T.le_opNorm x).trans (mul_le_mul hK (hx.trans (le_max_left _ _)) (norm_nonneg _)
      (le_max_right _ _))
  have h0 : ‖(0 : P)‖ ≤ max K 0 * max ρ 0 := by rw [norm_zero]; positivity
  have h1 := hL (T x) 0 hTx h0
  rw [sub_zero] at h1
  have h2 : ‖F' (T x)‖ ≤ ‖F' 0‖ + L * (max K 0 * max ρ 0) := by
    have := norm_le_insert' (F' (T x)) (F' 0)
    nlinarith
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul h2 hK (norm_nonneg _) (by positivity))

/-- `F ∘ T` is Lipschitz on bounded sets, uniformly for `‖T‖ ≤ K`. -/
lemma saQJV_comp_F_lip (hF : ∀ p, HasFDerivAt F (F' p) p) (hL : SaQJVLipB F') (K ρ : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : X →L[ℝ] P),
      ‖T‖ ≤ K → ∀ x x' : X, ‖x‖ ≤ ρ → ‖x'‖ ≤ ρ → ‖F (T x) - F (T x')‖ ≤ B * ‖x - x'‖ := by
  obtain ⟨B, hB0, hB⟩ := saQJV_comp_bound hL K ρ
  refine ⟨B, hB0, fun {X} _ _ T hT x x' hx hx' => ?_⟩
  exact (convex_closedBall (0 : X) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun x => F (T x)) (fun y _ => (saQJV_comp_hasFDerivAt hF T y).hasFDerivWithinAt)
    (fun y hy => hB T hT y (by simpa using hy)) (by simpa using hx') (by simpa using hx)

/-- The derivative of `x ↦ F(T x)(D x)`. -/
def saQJV_dApp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : P → (Y →L[ℝ] Z)) (F' : P → (P →L[ℝ] (Y →L[ℝ] Z))) (T : X →L[ℝ] P) (D : X →L[ℝ] Y)
    (x : X) : X →L[ℝ] Z :=
  (F (T x)).comp D + ((F' (T x)).comp T).flip (D x)

lemma saQJV_app_hasFDerivAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hF : ∀ p, HasFDerivAt F (F' p) p) (T : X →L[ℝ] P) (D : X →L[ℝ] Y) (x : X) :
    HasFDerivAt (fun x => F (T x) (D x)) (saQJV_dApp F F' T D x) x :=
  (saQJV_comp_hasFDerivAt hF T x).clm_apply D.hasFDerivAt

/-- **The derivative of `x ↦ F(T x)(D x)` is Lipschitz on bounded sets**, uniformly for
`‖T‖, ‖D‖ ≤ K`. -/
theorem saQJV_dApp_lip (hF : ∀ p, HasFDerivAt F (F' p) p) (hL : SaQJVLipB F') (K ρ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : X →L[ℝ] P)
      (D : X →L[ℝ] Y), ‖T‖ ≤ K → ‖D‖ ≤ K → ∀ x x' : X, ‖x‖ ≤ ρ → ‖x'‖ ≤ ρ →
        ‖saQJV_dApp F F' T D x - saQJV_dApp F F' T D x'‖ ≤ C * ‖x - x'‖ := by
  obtain ⟨B1, hB10, hB1⟩ := saQJV_comp_F_lip hF hL K ρ
  obtain ⟨C2, hC20, hC2⟩ := saQJV_comp_lip hL K ρ
  obtain ⟨B2, hB20, hB2⟩ := saQJV_comp_bound hL K ρ
  set K' := max K 0
  set ρ' := max ρ 0
  refine ⟨B1 * K' + C2 * (K' * ρ') + B2 * K', by positivity,
    fun {X} _ _ T D hT hD x x' hx hx' => ?_⟩
  have hDK : ‖D‖ ≤ K' := hD.trans (le_max_left _ _)
  have hxρ : ‖x‖ ≤ ρ' := hx.trans (le_max_left _ _)
  set dd := ‖x - x'‖
  have hdd : 0 ≤ dd := norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have e : (saQJV_dApp F F' T D x - saQJV_dApp F F' T D x') w =
      (F (T x) - F (T x')) (D w) + ((F' (T x)).comp T - (F' (T x')).comp T) w (D x) +
        (F' (T x')).comp T w (D (x - x')) := by
    simp only [saQJV_dApp, sub_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_sub]
    abel
  rw [e]
  have t1 : ‖(F (T x) - F (T x')) (D w)‖ ≤ B1 * dd * (K' * ‖w‖) :=
    ((F (T x) - F (T x')).le_opNorm _).trans (mul_le_mul (hB1 T hT x x' hx hx')
      ((D.le_opNorm w).trans (mul_le_mul_of_nonneg_right hDK (norm_nonneg _)))
      (norm_nonneg _) (by positivity))
  have t2 : ‖((F' (T x)).comp T - (F' (T x')).comp T) w (D x)‖ ≤
      C2 * dd * ‖w‖ * (K' * ρ') := by
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    have hDx : ‖D x‖ ≤ K' * ρ' :=
      (D.le_opNorm x).trans (mul_le_mul hDK hxρ (norm_nonneg _) (le_max_right _ _))
    have := hC2 T hT x x' hx hx'
    gcongr
  have t3 : ‖(F' (T x')).comp T w (D (x - x'))‖ ≤ B2 * ‖w‖ * (K' * dd) := by
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    have hDd : ‖D (x - x')‖ ≤ K' * dd :=
      (D.le_opNorm _).trans (mul_le_mul_of_nonneg_right hDK hdd)
    have := hB2 T hT x' hx'
    gcongr
  have hw := norm_nonneg w
  calc _ ≤ ‖(F (T x) - F (T x')) (D w)‖ +
        ‖((F' (T x)).comp T - (F' (T x')).comp T) w (D x)‖ +
        ‖(F' (T x')).comp T w (D (x - x'))‖ := norm_add₃_le
    _ ≤ B1 * dd * (K' * ‖w‖) + C2 * dd * ‖w‖ * (K' * ρ') + B2 * ‖w‖ * (K' * dd) := by
        gcongr
    _ = _ := by ring

/-- At `0`, when `F 0 = 0`, the derivative of `x ↦ F(T x)(D x)` vanishes. -/
lemma saQJV_dApp_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (h0 : F 0 = 0)
    (T : X →L[ℝ] P) (D : X →L[ℝ] Y) : saQJV_dApp F F' T D 0 = 0 := by
  simp [saQJV_dApp, h0]

end Abstract

/-! ## 2. The entries and the linear maps `T_a`, `D_a` -/

/-- `H^{j+m,δ_m}(ℝ × S¹)`, the cylinder space on level `m`. -/
abbrev saQJV_H (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (m j : ℕ) : Type :=
  H (j + m) (Neck.δ_nonneg δ h0 hmono m)

section Maps

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- The entries `ã^t_{kl}`, `ã^s_{kl}` of row `k`, indexed by `Fin n ⊕ Fin n`. -/
def saQJV_ent (J : AlmostComplexStructure E Q) (q : Q) (k : Fin (Module.finrank ℝ E)) :
    Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → (Fin (Module.finrank ℝ E) → ℝ) → ℝ :=
  Sum.elim (saQJV_entT J q k) (saQJV_entS J q k)

lemma saQJV_contDiff_ent (J : AlmostComplexStructure E Q) (q : Q) (k : Fin (Module.finrank ℝ E)) :
    ∀ i, ContDiff ℝ ∞ (saQJV_ent J q k i)
  | .inl l => saQJV_contDiff_entT J q k l
  | .inr l => saQJV_contDiff_entS J q k l

lemma saQJV_ent_zero (J : AlmostComplexStructure E Q) (q : Q) (k : Fin (Module.finrank ℝ E)) :
    ∀ i, saQJV_ent J q k i 0 = 0
  | .inl l => saQJV_entT_zero J q k l
  | .inr l => saQJV_entS_zero J q k l

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (m : ℕ)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}

/-- **`T_a(v) = (c(v), r(v))`**: the asymptotic constant at the `x` node and a cut-off gluing
`cut` (the `x` or the `y` one) of the level-`m` blocks. -/
def saQJV_T
    (cut : Fin (Module.finrank ℝ E) → (blocks A δ h0 hmono) m →L[ℝ] saQJV_H δ h0 hmono m 3) :
    (blocks A δ h0 hmono) m →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) ×
      (Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono m 3) :=
  (ContinuousLinearMap.pi fun l => neckCL δ h0 hmono m (glNodeX A, l)).prod
    (ContinuousLinearMap.pi cut)

/-- **`D_a(v) = (∂_t r(v), ∂_s r(v))`**. -/
def saQJV_D
    (cut : Fin (Module.finrank ℝ E) → (blocks A δ h0 hmono) m →L[ℝ] saQJV_H δ h0 hmono m 3) :
    (blocks A δ h0 hmono) m →L[ℝ]
      (Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono m 2) :=
  ContinuousLinearMap.pi (Sum.elim (fun l => (dHL δ h0 hmono m 1).comp (cut l))
    (fun l => (dHL δ h0 hmono m 0).comp (cut l)))

/-- The uniform bound for `T_a` and `D_a`. -/
def saQJV_KTD (Cg : ℝ) : ℝ :=
  (1 + Cg) * (1 + ‖dHL δ h0 hmono m 1‖ + ‖dHL δ h0 hmono m 0‖)

lemma saQJV_abs_neckCL_le (jk : Fin A.nn × Fin (Module.finrank ℝ E))
    (v : (blocks A δ h0 hmono) m) : ‖neckCL δ h0 hmono m jk v‖ ≤ ‖v‖ := by
  have : neckCL δ h0 hmono m jk v = (v.2 jk).1 := rfl
  rw [this]
  exact (norm_fst_le _).trans ((norm_le_pi_norm _ jk).trans (norm_snd_le _))

/-- **`T_a` and `D_a` are bounded by `saQJV_KTD Cg`** when each cut-off gluing is bounded by
`Cg`. -/
lemma saQJV_norm_TD_le {Cg : ℝ} (hCg : 0 ≤ Cg)
    {cut : Fin (Module.finrank ℝ E) → (blocks A δ h0 hmono) m →L[ℝ] saQJV_H δ h0 hmono m 3}
    (hcut : ∀ l v, ‖cut l v‖ ≤ Cg * ‖v‖) :
    ‖saQJV_T δ h0 hmono m cut‖ ≤ saQJV_KTD δ h0 hmono m Cg ∧
      ‖saQJV_D δ h0 hmono m cut‖ ≤ saQJV_KTD δ h0 hmono m Cg := by
  have hK1 : 1 + Cg ≤ saQJV_KTD δ h0 hmono m Cg := by
    unfold saQJV_KTD
    nlinarith [norm_nonneg (dHL δ h0 hmono m 1), norm_nonneg (dHL δ h0 hmono m 0)]
  have hK0 : 0 ≤ saQJV_KTD δ h0 hmono m Cg := by unfold saQJV_KTD; positivity
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ hK0 fun v => ?_,
    ContinuousLinearMap.opNorm_le_bound _ hK0 fun v => ?_⟩
  · have hv := norm_nonneg v
    refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_,
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_⟩
    · refine (saQJV_abs_neckCL_le δ h0 hmono m _ v).trans ?_
      nlinarith
    · refine (hcut l v).trans ?_
      nlinarith
  · have hv := norm_nonneg v
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have hb : ∀ (d : Fin 2) l, ‖dHL δ h0 hmono m d (cut l v)‖ ≤
        saQJV_KTD δ h0 hmono m Cg * ‖v‖ := fun d l => by
      have h1 := norm_nonneg (dHL δ h0 hmono m 1)
      have h2 := norm_nonneg (dHL δ h0 hmono m 0)
      have hd' : ‖dHL δ h0 hmono m d‖ ≤ 1 + ‖dHL δ h0 hmono m 1‖ + ‖dHL δ h0 hmono m 0‖ := by
        fin_cases d <;> simp <;> linarith
      have hm : ‖dHL δ h0 hmono m d‖ * Cg ≤
          (1 + Cg) * (1 + ‖dHL δ h0 hmono m 1‖ + ‖dHL δ h0 hmono m 0‖) := by
        nlinarith [norm_nonneg (dHL δ h0 hmono m d)]
      refine ((dHL δ h0 hmono m d).le_opNorm _).trans ?_
      calc ‖dHL δ h0 hmono m d‖ * ‖cut l v‖ ≤ ‖dHL δ h0 hmono m d‖ * (Cg * ‖v‖) := by
            gcongr; exact hcut l v
        _ = (‖dHL δ h0 hmono m d‖ * Cg) * ‖v‖ := by ring
        _ ≤ saQJV_KTD δ h0 hmono m Cg * ‖v‖ := by unfold saQJV_KTD; gcongr
    rcases i with l | l
    · exact hb 1 l
    · exact hb 0 l

end Maps

/-! ## 3. `L_a`, its derivative, and `P_a` -/

section Ops

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ) (k : Fin (Module.finrank ℝ E))

/-- The operator family `(c, r) ↦ [(g_i) ↦ Σ_i ã_{k i}(c + r) g_i]` on level `m`. -/
abbrev saQJV_M :
    (Fin (Module.finrank ℝ E) → ℝ) × (Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono m 3) →
    ((Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono m 2) →L[ℝ]
      saQJV_H δ h0 hmono m 2) :=
  saQJV_mulOp (by omega : 3 ≤ 3 + m) (by omega : 2 ≤ 2 + m) (by omega : 2 + m ≤ 3 + m)
    (δ_nonneg δ h0 hmono m) (saQJV_contDiff_ent J q k)

/-- Its derivative. -/
abbrev saQJV_dM :
    (Fin (Module.finrank ℝ E) → ℝ) × (Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono m 3) →
    ((Fin (Module.finrank ℝ E) → ℝ) × (Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono m 3)) →L[ℝ]
      ((Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono m 2) →L[ℝ]
        saQJV_H δ h0 hmono m 2) :=
  saQJV_dmulOp (by omega : 3 ≤ 3 + m) (by omega : 2 ≤ 2 + m) (by omega : 2 + m ≤ 3 + m)
    (δ_nonneg δ h0 hmono m) (saQJV_contDiff_ent J q k)

lemma saQJV_hasFDerivAt_M (z) :
    HasFDerivAt (saQJV_M J q δ h0 hmono m k) (saQJV_dM J q δ h0 hmono m k z) z :=
  saQJV_hasFDerivAt_mulOp _ _ _ _ _ z

lemma saQJV_lipB_dM : SaQJVLipB (saQJV_dM J q δ h0 hmono m k) := fun ρ =>
  saQJV_dmulOp_lip _ _ _ _ _ ρ

lemma saQJV_M_zero : saQJV_M J q δ h0 hmono m k 0 = 0 :=
  saQJV_mulOp_zero _ _ _ _ _ (saQJV_ent_zero J q k)

variable {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
  (cut : Fin (Module.finrank ℝ E) → (blocks A δ h0 hmono) m →L[ℝ] saQJV_H δ h0 hmono m 3)

/-- **`L_a(v) = [(g_i) ↦ Σ_i ã_{k i}(c(v) + r(v)) g_i]`** (the memoir's `L_a`, row `k`). -/
def saQJV_L (v : (blocks A δ h0 hmono) m) :
    (Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono m 2) →L[ℝ]
      saQJV_H δ h0 hmono m 2 :=
  saQJV_M J q δ h0 hmono m k (saQJV_T δ h0 hmono m cut v)

/-- **`DL_a(v) = DM(T_a v) ∘ T_a`**. -/
def saQJV_dL (v : (blocks A δ h0 hmono) m) :
    (blocks A δ h0 hmono) m →L[ℝ]
      ((Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono m 2) →L[ℝ]
        saQJV_H δ h0 hmono m 2) :=
  (saQJV_dM J q δ h0 hmono m k (saQJV_T δ h0 hmono m cut v)).comp (saQJV_T δ h0 hmono m cut)

/-- **`P_a(v) = L_a(v)(D_a v)`**, the coordinate `k` of `P(⊕_a η)` on the half. -/
def saQJV_P (v : (blocks A δ h0 hmono) m) : saQJV_H δ h0 hmono m 2 :=
  saQJV_L J q δ h0 hmono m k cut v (saQJV_D δ h0 hmono m cut v)

/-- The derivative of `P_a`. -/
def saQJV_dP (v : (blocks A δ h0 hmono) m) : (blocks A δ h0 hmono) m →L[ℝ] saQJV_H δ h0 hmono m 2 :=
  saQJV_dApp (saQJV_M J q δ h0 hmono m k) (saQJV_dM J q δ h0 hmono m k)
    (saQJV_T δ h0 hmono m cut) (saQJV_D δ h0 hmono m cut) v

theorem saQJV_hasFDerivAt_L (v : (blocks A δ h0 hmono) m) :
    HasFDerivAt (saQJV_L J q δ h0 hmono m k cut) (saQJV_dL J q δ h0 hmono m k cut v) v :=
  saQJV_comp_hasFDerivAt (saQJV_hasFDerivAt_M J q δ h0 hmono m k) _ v

/-- **`L_a` is `C¹`** for fixed `a` and level `m`. -/
theorem saQJV_contDiff_L : ContDiff ℝ 1 (saQJV_L J q δ h0 hmono m k cut) :=
  (saQJV_contDiff_mulOp _ _ _ _ _).comp (saQJV_T δ h0 hmono m cut).contDiff

theorem saQJV_hasFDerivAt_P (v : (blocks A δ h0 hmono) m) :
    HasFDerivAt (saQJV_P J q δ h0 hmono m k cut) (saQJV_dP J q δ h0 hmono m k cut v) v :=
  saQJV_app_hasFDerivAt (saQJV_hasFDerivAt_M J q δ h0 hmono m k) _ _ v

/-- **`η ↦ P(⊕_a η)` is `C¹`** on the level-`m` blocks, for fixed `a`. -/
theorem saQJV_contDiff_P : ContDiff ℝ 1 (saQJV_P J q δ h0 hmono m k cut) :=
  (saQJV_contDiff_L J q δ h0 hmono m k cut).clm_apply (saQJV_D δ h0 hmono m cut).contDiff

/-- `L_a(v) g` represents `Σ_i ã_{k i}(c(v) + r(v)) g_i`. -/
lemma saQJV_val_L (v : (blocks A δ h0 hmono) m)
    (g : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono m 2) :
    (H.val (saQJV_L J q δ h0 hmono m k cut v g) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ i, saQJV_ent J q k i ((fun l => neckCL δ h0 hmono m (glNodeX A, l) v) +
        fun l => H.val (cut l v) x) * H.val (g i) x :=
  saQJV_val_mulOp _ _ _ _ _ _ g

/-- **The derivative formula (5.65)**: `DL_a(v) v̂ · g` represents
`Σ_i (Σ_l ∂_l ã_{k i}(c(v) + r(v)) (c(v̂)_l + r(v̂)_l)) g_i`, i.e. `B(⊕_a u, ⊕_a û) · η` with
`B(p, q) = DA(p) q`, on the half. -/
lemma saQJV_val_dL (v w : (blocks A δ h0 hmono) m)
    (g : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono m 2) :
    (H.val (saQJV_dL J q δ h0 hmono m k cut v w g) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ i, (∑ l, SobCompNC1.sobCompNC1_pd (saQJV_ent J q k i) l
        ((fun l' => neckCL δ h0 hmono m (glNodeX A, l') v) + fun l' => H.val (cut l' v) x) *
          (neckCL δ h0 hmono m (glNodeX A, l) w + H.val (cut l w) x)) * H.val (g i) x :=
  saQJV_val_dmulOp _ _ _ _ _ _ _ g

end Ops

/-! ## 4. Prop 4.12 (2), (3) on each half, uniformly in `a` -/

section Unif

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ) (k : Fin (Module.finrank ℝ E))

/-- The `x` cut-off gluing, as the family of its coordinates. -/
abbrev saQJV_cutX (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (R ϑ : ℝ) :
    Fin (Module.finrank ℝ E) → (blocks A δ h0 hmono) m →L[ℝ]
      saQJV_H δ h0 hmono m 3 :=
  fun l => glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l

/-- The `y` cut-off gluing, as the family of its coordinates. -/
abbrev saQJV_cutY (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (R ϑ : ℝ) :
    Fin (Module.finrank ℝ E) → (blocks A δ h0 hmono) m →L[ℝ]
      saQJV_H δ h0 hmono m 3 :=
  fun l => glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l

/-- `T_a`, `D_a` are bounded uniformly in the atlas and in `a`, on both halves. -/
lemma saQJV_norm_TD_unif : ∃ K, 0 ≤ K ∧
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (R : ℝ), 0 ≤ R → ∀ ϑ : ℝ,
      ‖saQJV_T δ h0 hmono m (saQJV_cutX δ h0 hmono m A R ϑ)‖ ≤ K ∧
      ‖saQJV_D δ h0 hmono m (saQJV_cutX δ h0 hmono m A R ϑ)‖ ≤ K ∧
      ‖saQJV_T δ h0 hmono m (saQJV_cutY δ h0 hmono m A R ϑ)‖ ≤ K ∧
      ‖saQJV_D δ h0 hmono m (saQJV_cutY δ h0 hmono m A R ϑ)‖ ≤ K := by
  obtain ⟨Cg, hCg0, hCg⟩ := norm_glCutG_le (E := E) (Q := E) (q := (0 : E)) δ h0 hmono
    isCutoff_stdCutoff m
  obtain ⟨Cy, hCy0, hCy⟩ := norm_glCutY_le (E := E) (Q := E) (q := (0 : E)) δ h0 hmono
    isCutoff_stdCutoff m
  refine ⟨saQJV_KTD δ h0 hmono m (max Cg Cy), by unfold saQJV_KTD; positivity,
    fun A R hR ϑ => ?_⟩
  have hx := saQJV_norm_TD_le δ h0 hmono m (le_max_of_le_left hCg0 : 0 ≤ max Cg Cy)
    (cut := saQJV_cutX δ h0 hmono m A R ϑ) fun l v =>
      (hCg (glNodeX A) (glNodeY A) l R hR ϑ v).trans
        (mul_le_mul_of_nonneg_right (le_max_left Cg Cy) (norm_nonneg _))
  have hy := saQJV_norm_TD_le δ h0 hmono m (le_max_of_le_left hCg0 : 0 ≤ max Cg Cy)
    (cut := saQJV_cutY δ h0 hmono m A R ϑ) fun l v =>
      (hCy (glNodeX A) (glNodeY A) l R hR ϑ v).trans
        (mul_le_mul_of_nonneg_right (le_max_right Cg Cy) (norm_nonneg _))
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

/-- **Prop 4.12 (3) for `P`, Lipschitz form, on both halves, uniformly in `a`**: for every
bound `ρ` there is `C` such that for every section atlas, every gluing parameter with `R ≥ 0`
and all level-`m` blocks `v, v'` with `‖v‖, ‖v'‖ ≤ ρ`,
`‖DL_a(v) - DL_a(v')‖ ≤ C ‖v - v'‖` on the `x` half and on the `y` half. -/
theorem saQJV_dL_lip (ρ : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (R : ℝ), 0 ≤ R → ∀ ϑ : ℝ,
      ∀ v v' : (blocks A δ h0 hmono) m, ‖v‖ ≤ ρ → ‖v'‖ ≤ ρ →
        ‖saQJV_dL J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v -
            saQJV_dL J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v'‖ ≤ C * ‖v - v'‖ ∧
        ‖saQJV_dL J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v -
            saQJV_dL J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v'‖ ≤ C * ‖v - v'‖ := by
  obtain ⟨K, -, hK⟩ := saQJV_norm_TD_unif (E := E) δ h0 hmono m
  obtain ⟨C, hC0, hC⟩ := saQJV_comp_lip (saQJV_lipB_dM J q δ h0 hmono m k) K ρ
  refine ⟨C, hC0, fun A R hR ϑ v v' hv hv' => ⟨?_, ?_⟩⟩
  · exact hC _ (hK A R hR ϑ).1 v v' hv hv'
  · exact hC _ (hK A R hR ϑ).2.2.1 v v' hv hv'

/-- **Prop 4.12 (3) for `P`, in the memoir's form, on both halves, uniformly in `a`**: given a
level `m`, a bound `ρ₀` and `ε > 0`, there is `ρ > 0` such that for every section atlas, every
gluing parameter with `R ≥ 0`, every `u₀` with `‖u₀‖ ≤ ρ₀`, every `u` with `‖u - u₀‖ < ρ` on
level `m`, every `û` and every `η = g`,
`‖[DL_a(u) û - DL_a(u₀) û] g‖ ≤ ε ‖û‖ ‖g‖` on the `x` half and on the `y` half. -/
theorem saQJV_prop412_three (ρ₀ ε : ℝ) (hε : 0 < ε) : ∃ ρ > 0,
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (R : ℝ), 0 ≤ R → ∀ ϑ : ℝ,
      ∀ u₀ u : (blocks A δ h0 hmono) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      ∀ (û : (blocks A δ h0 hmono) m)
        (g : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) →
          saQJV_H δ h0 hmono m 2),
        ‖(saQJV_dL J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) u û -
            saQJV_dL J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) u₀ û) g‖ ≤
          ε * ‖û‖ * ‖g‖ ∧
        ‖(saQJV_dL J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) u û -
            saQJV_dL J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) u₀ û) g‖ ≤
          ε * ‖û‖ * ‖g‖ := by
  obtain ⟨C, hC0, hC⟩ := saQJV_dL_lip J q δ h0 hmono m k (ρ₀ + 1)
  refine ⟨min 1 (ε / (C + 1)), lt_min one_pos (by positivity),
    fun A R hR ϑ u₀ u hu₀ hu û g => ?_⟩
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
  have hu₀' : ‖u₀‖ ≤ ρ₀ + 1 := by linarith
  obtain ⟨h1, h2⟩ := hC A R hR ϑ u u₀ hun hu₀'
  have key : ∀ Dl : (blocks A δ h0 hmono) m →L[ℝ]
      ((Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) →
        saQJV_H δ h0 hmono m 2) →L[ℝ] saQJV_H δ h0 hmono m 2),
      ‖Dl‖ ≤ C * ‖u - u₀‖ → ‖Dl û g‖ ≤ ε * ‖û‖ * ‖g‖ := fun Dl hDl =>
    (Dl.le_opNorm₂ û g).trans (by gcongr; exact hDl.trans hεC)
  refine ⟨?_, ?_⟩
  · rw [← sub_apply]
    exact key _ h1
  · rw [← sub_apply]
    exact key _ h2

/-- **The derivative of `η ↦ P(⊕_a η)` is Lipschitz on bounded sets, uniformly in `a`**, on
both halves. -/
theorem saQJV_dP_lip (ρ : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (R : ℝ), 0 ≤ R → ∀ ϑ : ℝ,
      ∀ v v' : (blocks A δ h0 hmono) m, ‖v‖ ≤ ρ → ‖v'‖ ≤ ρ →
        ‖saQJV_dP J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v -
            saQJV_dP J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v'‖ ≤ C * ‖v - v'‖ ∧
        ‖saQJV_dP J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v -
            saQJV_dP J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v'‖ ≤ C * ‖v - v'‖ := by
  obtain ⟨K, -, hK⟩ := saQJV_norm_TD_unif (E := E) δ h0 hmono m
  obtain ⟨C, hC0, hC⟩ := saQJV_dApp_lip (saQJV_hasFDerivAt_M J q δ h0 hmono m k)
    (saQJV_lipB_dM J q δ h0 hmono m k) K ρ
  refine ⟨C, hC0, fun A R hR ϑ v v' hv hv' => ⟨?_, ?_⟩⟩
  · exact hC _ _ (hK A R hR ϑ).1 (hK A R hR ϑ).2.1 v v' hv hv'
  · exact hC _ _ (hK A R hR ϑ).2.2.1 (hK A R hR ϑ).2.2.2 v v' hv hv'

/-- **`‖DP_a(v)‖ ≤ C ‖v‖` for `‖v‖ ≤ ρ`, uniformly in `a`**, on both halves: the derivative of
`η ↦ P(⊕_a η)` vanishes at `0` (`ã(0) = 0`). -/
theorem saQJV_norm_dP_le (ρ : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (R : ℝ), 0 ≤ R → ∀ ϑ : ℝ,
      ∀ v : (blocks A δ h0 hmono) m, ‖v‖ ≤ ρ →
        ‖saQJV_dP J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v‖ ≤ C * ‖v‖ ∧
        ‖saQJV_dP J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v‖ ≤ C * ‖v‖ := by
  obtain ⟨C, hC0, hC⟩ := saQJV_dP_lip J q δ h0 hmono m k ρ
  refine ⟨C, hC0, fun A R hR ϑ v hv => ?_⟩
  have hρ : ‖(0 : (blocks A δ h0 hmono) m)‖ ≤ ρ := by
    rw [norm_zero]; exact (norm_nonneg v).trans hv
  obtain ⟨h1, h2⟩ := hC A R hR ϑ v 0 hv hρ
  have z : ∀ cut, saQJV_dP J q δ h0 hmono m k (A := A) cut 0 = 0 := fun cut =>
    saQJV_dApp_zero (saQJV_M_zero J q δ h0 hmono m k) _ _
  rw [z, sub_zero, sub_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- **Prop 4.12 (2) for `P`, the `C¹` part, on both halves**: for a fixed gluing parameter and
level `m`, `L_a` is `C¹` on the level-`m` blocks with derivative `DL_a(v) = DM(T_a v) ∘ T_a`,
and `η ↦ P(⊕_a η)` is `C¹` with derivative `saQJV_dP`.  The memoir's (2) also asserts that
`(a, u, û, η) ↦ DL_a(u) û · η` is sc-smooth; that part is not formalized here. -/
theorem saQJV_prop412_two_partial
    (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (R ϑ : ℝ) :
    (ContDiff ℝ 1 (saQJV_L J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ)) ∧
      (∀ v, HasFDerivAt (saQJV_L J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ))
        (saQJV_dL J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v) v) ∧
      ContDiff ℝ 1 (saQJV_P J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ)) ∧
      ∀ v, HasFDerivAt (saQJV_P J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ))
        (saQJV_dP J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v) v) ∧
    (ContDiff ℝ 1 (saQJV_L J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ)) ∧
      (∀ v, HasFDerivAt (saQJV_L J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ))
        (saQJV_dL J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v) v) ∧
      ContDiff ℝ 1 (saQJV_P J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ)) ∧
      ∀ v, HasFDerivAt (saQJV_P J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ))
        (saQJV_dP J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v) v) :=
  ⟨⟨saQJV_contDiff_L J q δ h0 hmono m k _, saQJV_hasFDerivAt_L J q δ h0 hmono m k _,
      saQJV_contDiff_P J q δ h0 hmono m k _, saQJV_hasFDerivAt_P J q δ h0 hmono m k _⟩,
    ⟨saQJV_contDiff_L J q δ h0 hmono m k _, saQJV_hasFDerivAt_L J q δ h0 hmono m k _,
      saQJV_contDiff_P J q δ h0 hmono m k _, saQJV_hasFDerivAt_P J q δ h0 hmono m k _⟩⟩

end Unif

/-! ## 5. `P_a(v)` is the coordinate `k` of `P(⊕_a η)` on each half -/

section Read

open Neck

local notation "PX" => twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
local notation "PY" => twoSpheres.polar (nodeChart (Sum.inr (pt 2)))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- The pointwise identity: `Σ_i ã_{k i}(c + r) g_i` is the coordinate `k` of `P(G)` at `y`
when `c + r` are the coordinates of `G(y)` and `g` those of `∂_t G(y)`, `∂_s G(y)`. -/
lemma saQJV_sum_ent_eq (J : AlmostComplexStructure E Q) (q : Q) (k : Fin (Module.finrank ℝ E))
    {c : Fin (Module.finrank ℝ E) → ℝ} {g : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → ℝ}
    {G : ℝ × ℝ → E} {y : ℝ × ℝ} (hG : ‖G y‖ < saQExtRad J q) (hc : c = saQJV_cv E (G y))
    (ht : ∀ l, g (.inl l) = crd l (fderiv ℝ G y (0, 1)))
    (hs : ∀ l, g (.inr l) = crd l (fderiv ℝ G y (1, 0))) :
    ∑ i, saQJV_ent J q k i c * g i = crd k (saQJV_corr (qJMat J q q) (saQJq J q) G y) := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, saQJV_corr_crd J q hG k, hc]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [saQJV_ent, Sum.elim_inl, Sum.elim_inr, ht, hs]

variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ) (k : Fin (Module.finrank ℝ E))

/-- The constant block at the `x` node is the asymptotic constant `η(x)`. -/
lemma saQJV_neckCL_eq {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}
    (hrep : IsRep η ((blocks A δ h0 hmono).toBase m v)) :
    (fun l => neckCL δ h0 hmono m (glNodeX A, l) v) = saQJV_cv E (η nodeU_x) := by
  funext l
  rw [saQJV_cv_apply]
  have e1 : neckCL δ h0 hmono m (glNodeX A, l) v =
      (((blocks A δ h0 hmono).toBase m v).2 (glNodeX A, l)).1 :=
    (const_neck_toBase δ h0 hmono m v (glNodeX A, l)).symm
  have hn : A.node (glNodeX A) = nodeU_x := A.exists_node_inl.choose_spec
  rw [e1]
  exact (hrep.2 (glNodeX A) l).1.trans (by rw [neckConst, hn])

/-- **`P_a(v)` represents `P(⊕_a η)` on both halves, on level `m`**: there is `r > 0` such that
for every section atlas with the standard neck charts, every continuous section `η` with
matching values, smooth near the nodes and represented by level-`m` blocks `v` with `‖v‖ < r`,
and every gluing parameter with `R ≥ 4`, `P_a(v)` built with the `x` cut-off gluing is the
coordinate `k` of `P(⊕_a η)` on `(1, R/2 + 1) × S¹`, and `-P_a(v)` built with the `y` cut-off
gluing is that coordinate at `(R, ϑ) - x` for `x` in the same strip. -/
theorem saQJV_P_read : ∃ r > 0, ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < r →
    ∀ {R : ℝ} (ϑ : ℝ), 4 ≤ R →
      (∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R / 2 + 1) →
        H.val (saQJV_P J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQW_gv stdCutoff R ϑ η) x)) ∧
      (∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R / 2 + 1) →
        H.val (-saQJV_P J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQW_gv stdCutoff R ϑ η)
            ((R, ϑ) - x))) := by
  set K := saQK E
  have hK : 0 ≤ K := saQK_nonneg
  set ρE := saQExtRad J q
  have hρE := saQExtRad_pos J q
  refine ⟨ρE / (K + 1), by positivity, ?_⟩
  intro A η v hA h1 hc hrep hm hX hY hv R ϑ hR
  have hv' : ‖v‖ * (K + 1) < ρE := (lt_div_iff₀ (by linarith)).1 hv
  have hKv : K * ‖v‖ < ρE := by nlinarith [norm_nonneg v]
  have hη : ∀ y, ‖η y‖ ≤ K * ‖v‖ := fun y => (saQ_sup_bound hc hrep y).trans
    (mul_le_mul_of_nonneg_left (saQJV_norm_blocks_toBase m v) hK)
  have hcv := saQJV_neckCL_eq δ h0 hmono m hrep
  refine ⟨?_, ?_⟩
  · filter_upwards [saQJV_val_L J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v
        (saQJV_D δ h0 hmono m (saQJV_cutX δ h0 hmono m A R ϑ) v),
      ae_all_iff.2 fun l => saQJV_glCutG_read_level m hA h1 hrep hm hX hY hR ϑ l]
      with x e1 e2 hx
    change H.val (saQJV_L J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v
      (saQJV_D δ h0 hmono m (saQJV_cutX δ h0 hmono m A R ϑ) v)) x = _
    rw [e1]
    refine saQJV_sum_ent_eq J q k ((saQJV_gv_norm_le isCutoff_stdCutoff R ϑ hη x).trans_lt hKv)
      ?_ (fun l => (e2 l hx).2.1) (fun l => (e2 l hx).2.2)
    rw [hcv]
    funext l
    simp only [Pi.add_apply, saQJV_cv_apply]
    change crd l (η nodeU_x) + valCLM (3 + m) (δ_nonneg δ h0 hmono m)
      (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v) x = _
    rw [(e2 l hx).1]; ring
  · have hgv := saQW_gv_contDiffOn isCutoff_stdCutoff R ϑ hX hY
    filter_upwards [saQJV_val_L J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v
        (saQJV_D δ h0 hmono m (saQJV_cutY δ h0 hmono m A R ϑ) v),
      ae_all_iff.2 fun l => saQJV_glCutY_read_level m hA h1 hrep hm hX hY hR ϑ l,
      Lp.coeFn_neg (valCLM (2 + m) (δ_nonneg δ h0 hmono m)
        (saQJV_P J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v))]
      with x e1 e2 e3 hx
    have hT : ((R, ϑ) - x : ℝ × ℝ) ∈ {y : ℝ × ℝ | y.1 ∈ Ioo 0 R} := by
      simp only [Set.mem_ofPred_eq, Prod.fst_sub, mem_Ioo]
      constructor <;> linarith [hx.1, hx.2]
    have hd : DifferentiableAt ℝ (saQW_gv stdCutoff R ϑ η) ((R, ϑ) - x) :=
      (hgv.contDiffAt (((isOpen_Ioo).preimage continuous_fst).mem_nhds hT)).differentiableAt
        (by simp)
    change valCLM (2 + m) (δ_nonneg δ h0 hmono m)
      (-saQJV_P J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v) x = _
    rw [map_neg, e3, Pi.neg_apply]
    change -H.val (saQJV_L J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v
      (saQJV_D δ h0 hmono m (saQJV_cutY δ h0 hmono m A R ϑ) v)) x = _
    rw [e1]
    rw [saQJV_sum_ent_eq (G := saQJV_gvY stdCutoff R ϑ η) J q k
      ((saQJV_gv_norm_le isCutoff_stdCutoff R ϑ hη _).trans_lt hKv)
      ?_ (fun l => (e2 l hx).2.1) (fun l => (e2 l hx).2.2)]
    · rw [saQJV_corr_gvY J q R ϑ η hd, map_neg, neg_neg]
    · rw [hcv]
      funext l
      simp only [Pi.add_apply, saQJV_cv_apply]
      change crd l (η nodeU_x) + valCLM (3 + m) (δ_nonneg δ h0 hmono m)
        (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v) x = _
      rw [(e2 l hx).1]; ring

end Read

/-! ## 6. The hypotheses are met by a nonzero section on every level -/

section Witness

open Neck

local notation "PX" => twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
local notation "PY" => twoSpheres.polar (nodeChart (Sum.inr (pt 2)))

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace NcJR2 Q] [IsManifold 𝓘(ℝ, NcJR2) ∞ Q]

/-- **Witness**: for every almost complex structure `J` on a manifold modelled on `ℝ²`, every
point `q`, level `m` and coordinate `k`, there are a section atlas with the standard neck charts,
a nonzero continuous section `η` with matching values, smooth near the nodes, and level-`m`
blocks `v` representing it, which meet all hypotheses of `saQJV_P_read`; so for every gluing
parameter with `R ≥ 4` the `C¹` map `P_a` of `saQJV_prop412_two_partial` represents
`P(⊕_a η)` on both halves. -/
theorem saQJV_C1_witness (J : AlmostComplexStructure NcJR2 Q) (q : Q) (m : ℕ)
    (k : Fin (Module.finrank ℝ NcJR2)) :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2)))
      (v : (blocks A nodeWeights saQX_wd saQX_wm) m) (η : Section NcJR2 twoSpheres),
      IsStdNeck A ∧ (∀ j, A.s0 j = 1) ∧ IsContSection (fun _ => (0 : NcJR2)) η ∧
      IsRep η ((blocks A nodeWeights saQX_wd saQX_wm).toBase m v) ∧
      IsMatchingSection twoSpheres η ∧ ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} ∧
      ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} ∧ η ≠ 0 ∧
      ∀ {R : ℝ} (ϑ : ℝ), 4 ≤ R →
        (∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R / 2 + 1) →
          H.val (saQJV_P J q nodeWeights saQX_wd saQX_wm m k
            (saQJV_cutX nodeWeights saQX_wd saQX_wm m A R ϑ) v) x =
            crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQW_gv stdCutoff R ϑ η) x)) ∧
        (∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R / 2 + 1) →
          H.val (-saQJV_P J q nodeWeights saQX_wd saQX_wm m k
            (saQJV_cutY nodeWeights saQX_wd saQX_wm m A R ϑ) v) x =
            crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQW_gv stdCutoff R ϑ η)
              ((R, ϑ) - x))) := by
  obtain ⟨r, hr, hread⟩ := saQJV_P_read J q nodeWeights saQX_wd saQX_wm m k
  obtain ⟨A, v, η, hA, h1, hcs, hrep, hm, hX, hY, hne, hv⟩ := saQJV_halves_witness_level m hr
  exact ⟨A, v, η, hA, h1, hcs, hrep, hm, hX, hY, hne,
    fun ϑ hR => hread hA h1 hcs hrep hm hX hY hv ϑ hR⟩

end Witness

end GWMemoir
