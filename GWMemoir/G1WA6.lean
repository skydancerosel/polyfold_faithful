import GWMemoir.G1WA5
import GWMemoir.G1WB1

/-!
# The ep-groupoid of `P(4,6)`: the auxiliary norm, compactness and the index

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 5.1.1,
8.3.5, 15.3.1 and 6.2.1.

## What is formalized (namespace `GWMemoir`)

* `g1wN`: the auxiliary norm `N(p, v) = ρ(p) |v|`, `ρ(p) = (|x|⁶ + |y|⁴)^(-1/24)` at the slice
  point `(x, y)` of `p` (`g1wbRho`) and `|v| = max(|v₁|, |v₂|)`; `isAuxNorm_g1wN`: since
  `ρ(λ · p) = ρ(p)/|λ|`, it is invariant under the morphisms.
* `g1w_exists_isomorphic_le_one`: every orbit has a point with `|z| ≤ 1`.
* **`controlsCompactness_g1wF`**: `(N, everything)` controls the compactness of `f = (0, w)`.
* `isIndexAt_g1wF`: the Fredholm index of `f` is `0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Polyfold Polyfold.MPolyfold Filter

open scoped ContDiff ComplexConjugate

noncomputable section

namespace GWMemoir

open Polyfold.TrivialBundle Polyfold.StrongBundle Polyfold.SBLocalization

/-! ### The space `W[1]` -/

section One

variable {n k : ℕ}

theorem mem_oneSet_bundle (w : (Fin n → ℝ) × (Fin k → ℝ)) : w ∈ (bundle n k).oneSet := by
  rw [oneSet_eq]; exact mem_univ _

/-- `ℝⁿ × ℝᵏ → (ℝⁿ × ℝᵏ)[1]` is continuous. -/
theorem continuous_oneMk_bundle :
    Continuous fun w : (Fin n → ℝ) × (Fin k → ℝ) =>
      (bundle n k).oneMk w (mem_oneSet_bundle w) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro s ⟨c, ⟨a, rfl⟩, W, hW, rfl⟩
  have hlift : ∀ y : (Fin n → ℝ) × (Fin k → ℝ), (chart (k := k) a).liftOne y = (y.1 - a, y.2) :=
    fun y => Prod.ext rfl (invFun_toBase_one _)
  have h1 : Continuous fun y : (Fin n → ℝ) × (Fin k → ℝ) => (y.1 - a, y.2) :=
    (continuous_fst.sub continuous_const).prodMk continuous_snd
  convert hW.preimage h1 using 1
  ext y
  constructor
  · rintro ⟨-, hy⟩
    change (chart (k := k) a).liftOne y ∈ W at hy
    rwa [hlift] at hy
  · intro hy
    refine ⟨mem_univ _, ?_⟩
    change (chart (k := k) a).liftOne y ∈ W
    rw [hlift]; exact hy

end One

theorem mem_oneSet_g1wB (e : G1wTot) : e ∈ g1wB.oneSet := by
  obtain ⟨i, w⟩ := e
  exact (StrongBundle.mem_oneSet_sigma_iff (X := fun _ : Fin 2 => Fin 4 → ℝ)
    (B := fun _ : Fin 2 => bundle 4 4) (i := i) w).2 (mem_oneSet_bundle w)

/-- A point of the total space as a point of `W[1]`. -/
def g1wOneMk (e : G1wTot) : g1wB.One := g1wB.oneMk e (mem_oneSet_g1wB e)

@[simp] theorem oneVal_g1wOneMk (e : G1wTot) : g1wB.oneVal (g1wOneMk e) = e := rfl

theorem g1wOneMk_oneVal (w : g1wB.One) : g1wOneMk (g1wB.oneVal w) = w := g1wB.oneVal_injective rfl

theorem continuous_g1wOneMk : Continuous g1wOneMk := by
  have h1 : Continuous (sigmaOneEquiv fun _ : Fin 2 => bundle 4 4).symm :=
    continuousOn_univ.1 (isScSmoothMap_sigmaOneEquiv_symm fun _ : Fin 2 => bundle 4 4).continuousOn
  refine continuous_sigma fun i => ?_
  have h2 : Continuous fun w : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      (⟨i, (bundle 4 4).oneMk w (mem_oneSet_bundle w)⟩ : Σ _ : Fin 2, (bundle 4 4).One) :=
    (continuous_sigmaMk (σ := fun _ : Fin 2 => (bundle 4 4).One)).comp continuous_oneMk_bundle
  exact h1.comp h2

/-! ### The norm -/

/-- `ρ` at the slice point of `p`. -/
def g1wRhoP (p : G1wObj) : ℝ := g1wbRho (g1wSl p 0) (g1wSl p 1)

theorem g1wSl_pair_ne_zero (p : G1wObj) : (g1wSl p 0, g1wSl p 1) ≠ 0 := by
  obtain ⟨i, x⟩ := p
  intro h
  have h0 : g1wSl ⟨i, x⟩ 0 = 0 := congrArg Prod.fst h
  have h1 : g1wSl ⟨i, x⟩ 1 = 0 := congrArg Prod.snd h
  have hs := g1wSl_self (⟨i, x⟩ : G1wObj)
  fin_cases i
  · exact one_ne_zero (hs.symm.trans h0)
  · exact one_ne_zero (hs.symm.trans h1)

theorem g1wRhoP_pos (p : G1wObj) : 0 < g1wRhoP p := g1wbRho_pos (g1wSl_pair_ne_zero p)

theorem continuous_g1wRhoP : Continuous g1wRhoP := by
  have h : Continuous fun p : G1wObj => (g1wSl p 0, g1wSl p 1) :=
    (continuous_g1wSl 0).prodMk (continuous_g1wSl 1)
  have h2 : ContinuousOn (fun q : ℂ × ℂ => g1wbRho q.1 q.2) {0}ᶜ := contDiffOn_g1wbRho.continuousOn
  have h3 := h2.comp_continuous h fun p => g1wSl_pair_ne_zero p
  exact h3

/-- `ρ(λ · p) = |λ|⁻¹ ρ(p)`. -/
theorem g1wRhoP_tgt (q : G1wMor) : g1wRhoP (g1wTgt q) = ‖g1wL q‖⁻¹ * g1wRhoP (g1wSrc q) := by
  unfold g1wRhoP
  rw [g1wSl_tgt, g1wSl_tgt]
  exact (g1wbRho_smul _ _ _).trans (div_eq_inv_mul _ _)

/-- **`N(p, v) = ρ(p) max(|v₁|, |v₂|)`**, on the total space. -/
def g1wNv (e : G1wTot) : ℝ := g1wRhoP (g1wP e) * ‖g1wCE (g1wV e)‖

/-- **The auxiliary norm** `N = ρ |v|`. -/
def g1wN (w : g1wB.One) : ℝ := g1wNv (g1wB.oneVal w)

theorem continuous_g1wP : Continuous g1wP := g1wB.continuous

theorem continuous_g1wV : Continuous g1wV := continuous_sigma fun _ => continuous_snd

theorem continuous_g1wNv : Continuous g1wNv :=
  (continuous_g1wRhoP.comp continuous_g1wP).mul
    (continuous_norm.comp (g1wCE.continuous.comp continuous_g1wV))

/-- The fibre over `p` is `ℝ⁴`, by `v`. -/
def g1wFibV (p : G1wObj) : (g1wP ⁻¹' {p}) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  ((sigmaFiberEquiv (fun _ : Fin 2 => proj 4 4) p).linearEquiv ℝ).trans
    ((fibEquiv (n := 4) (k := 4) p.2).linearEquiv ℝ)

theorem g1wFibV_apply (p : G1wObj) (v : g1wP ⁻¹' {p}) : g1wFibV p v = g1wV v := by
  obtain ⟨⟨i, w⟩, rfl⟩ := v
  rfl

theorem g1wFibV_symm (p : G1wObj) (a : Fin 4 → ℝ) :
    (((g1wFibV p).symm a : g1wP ⁻¹' {p}) : G1wTot) = g1wTM p a := rfl

theorem g1wN_toOne {p : G1wObj} (v : g1wB.oneFiber p) :
    g1wN (g1wB.toOne v) = g1wRhoP p * ‖g1wCE (g1wFibV p v)‖ := by
  rw [g1wFibV_apply]
  change g1wRhoP (g1wP ((v : g1wP ⁻¹' {p}) : G1wTot)) * _ = _
  rw [show g1wP ((v : g1wP ⁻¹' {p}) : G1wTot) = p from (v : g1wP ⁻¹' {p}).2]
  rfl

theorem isCompleteFiberNorm_g1wN (p : G1wObj) : g1wB.IsCompleteFiberNorm g1wN p where
  eq_zero v hv := by
    rw [g1wN_toOne] at hv
    have h1 := (mul_eq_zero.1 hv).resolve_left (g1wRhoP_pos p).ne'
    have h2 := g1wCE.map_eq_zero_iff.1 (norm_eq_zero.1 h1)
    exact Subtype.ext ((g1wFibV p).map_eq_zero_iff.1 h2)
  smul t v := by
    rw [g1wN_toOne, g1wN_toOne, Submodule.coe_smul, map_smul, map_smul, norm_smul,
      Real.norm_eq_abs]
    ring
  add_le v w := by
    rw [g1wN_toOne, g1wN_toOne, g1wN_toOne, Submodule.coe_add, map_add, map_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (g1wRhoP_pos p).le
  complete u hu := by
    set a : ℕ → ℂ × ℂ := fun j => g1wCE (g1wFibV p (u j)) with ha
    have hsub : ∀ i j, g1wN (g1wB.toOne (u i - u j)) = g1wRhoP p * ‖a i - a j‖ := fun i j => by
      rw [g1wN_toOne, Submodule.coe_sub, map_sub, map_sub]
    have hρ := g1wRhoP_pos p
    have hc : CauchySeq a := by
      refine Metric.cauchySeq_iff.2 fun ε hε => ?_
      obtain ⟨N₀, hN₀⟩ := hu (g1wRhoP p * ε) (mul_pos hρ hε)
      refine ⟨N₀, fun i hi j hj => ?_⟩
      have h := hN₀ i hi j hj
      rw [hsub] at h
      rw [dist_eq_norm]
      exact lt_of_mul_lt_mul_left h hρ.le
    obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hc
    let v₀ : g1wP ⁻¹' {p} := (g1wFibV p).symm (g1wCE.symm b)
    refine ⟨⟨v₀, mem_oneSet_g1wB _⟩, ?_⟩
    have e : ∀ j, g1wN (g1wB.toOne (u j - ⟨v₀, mem_oneSet_g1wB _⟩)) =
        g1wRhoP p * ‖a j - b‖ := fun j => by
      rw [g1wN_toOne, Submodule.coe_sub, map_sub, map_sub]
      change g1wRhoP p * ‖_ - g1wCE (g1wFibV p ((g1wFibV p).symm (g1wCE.symm b)))‖ = _
      rw [LinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    simp only [e]
    have h := (tendsto_iff_norm_sub_tendsto_zero.1 hb).const_mul (g1wRhoP p)
    rwa [mul_zero] at h

/-- **`N` is an auxiliary norm of the strong bundle** (Definition 5.1.1). -/
theorem isAuxNorm_g1wN_bundle : g1wB.IsAuxNorm g1wN where
  continuous := continuous_g1wNv.comp g1wB.continuous_oneVal
  fiber := isCompleteFiberNorm_g1wN
  tendsto_zeroOne w p hP hN := by
    have hρ : Tendsto (fun j => (g1wRhoP (g1wP (g1wB.oneVal (w j))))⁻¹) atTop
        (𝓝 (g1wRhoP p)⁻¹) :=
      ((continuous_g1wRhoP.tendsto p).comp hP).inv₀ (g1wRhoP_pos p).ne'
    have h1 : Tendsto (fun j => ‖g1wCE (g1wV (g1wB.oneVal (w j)))‖) atTop (𝓝 0) := by
      have h := hρ.mul hN
      rw [mul_zero] at h
      refine h.congr fun j => ?_
      exact inv_mul_cancel_left₀ (g1wRhoP_pos _).ne' _
    have h2 : Tendsto (fun j => g1wV (g1wB.oneVal (w j))) atTop (𝓝 0) := by
      have h := (g1wCE.symm.continuous.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.2 h1)
      rw [map_zero] at h
      exact h.congr fun j => g1wCE.symm_apply_apply _
    have hTM : Continuous fun x : G1wObj × (Fin 4 → ℝ) => g1wTM x.1 x.2 := by
      exact (Homeomorph.sigmaProdDistrib (X := fun _ : Fin 2 => Fin 4 → ℝ)
        (Y := Fin 4 → ℝ)).continuous
    have h3 := ((continuous_g1wOneMk.comp hTM).tendsto (p, 0)).comp (hP.prodMk_nhds h2)
    have e0 : g1wOneMk (g1wTM p 0) = g1wB.zeroOne p := by
      refine g1wB.oneVal_injective ?_
      have h := g1wFibV_symm p 0
      rw [map_zero] at h
      exact h.symm
    rw [show (g1wOneMk ∘ fun x : G1wObj × (Fin 4 → ℝ) => g1wTM x.1 x.2) (p, 0) =
      g1wB.zeroOne p from e0] at h3
    exact h3.congr fun j => g1wOneMk_oneVal _

/-- **`N` is an auxiliary norm of the bundle over the ep-groupoid** (Definition 8.3.5). -/
theorem isAuxNorm_g1wN : g1wE.IsAuxNorm g1wN :=
  ⟨isAuxNorm_g1wN_bundle, fun h k φ hk e => by
    have hk' : g1wP (g1wB.oneVal k) = g1wSrc φ := hk
    have e1 : g1wP (g1wB.oneVal h) = g1wTgt φ := (congrArg g1wP e).trans (g1wP_mu _)
    have e2 : g1wV (g1wB.oneVal h) =
        g1wDg (conj (g1wL φ)) (conj (g1wL φ)) (g1wV (g1wB.oneVal k)) := congrArg g1wV e
    change g1wRhoP (g1wP (g1wB.oneVal h)) * ‖g1wCE (g1wV (g1wB.oneVal h))‖ =
      g1wRhoP (g1wP (g1wB.oneVal k)) * ‖g1wCE (g1wV (g1wB.oneVal k))‖
    have e3 : g1wCE (g1wDg (conj (g1wL φ)) (conj (g1wL φ)) (g1wV (g1wB.oneVal k))) =
        conj (g1wL φ) • g1wCE (g1wV (g1wB.oneVal k)) := by
      rw [g1wCE_apply, g1wFst_dg, g1wSnd_dg]
      rfl
    have hl : ‖g1wL φ‖ ≠ 0 := norm_ne_zero_iff.2 (g1wL_ne_zero φ)
    rw [e1, e2, e3, hk', g1wRhoP_tgt, norm_smul, Complex.norm_conj]
    field_simp⟩

/-! ### Compactness -/

/-- **Every orbit has a point with `|z| ≤ 1`.** -/
theorem g1w_exists_isomorphic_le_one (p : G1wObj) :
    ∃ q : G1wMor, g1wSrc q = p ∧ ‖g1wZ (g1wTgt q)‖ ≤ 1 := by
  by_cases h : ‖g1wZ p‖ ≤ 1
  · exact ⟨g1wUnit p, rfl, by rw [g1wTgt_unit]; exact h⟩
  · have h1 : 1 < ‖g1wZ p‖ := lt_of_not_ge h
    have hz : g1wZ p ≠ 0 := fun h0 => by rw [h0, norm_zero] at h1; linarith
    set j : Fin 2 := 1 - p.1 with hj
    have hjp : j ≠ p.1 := g1w_one_sub_ne _
    obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (g1wZ p)⁻¹
      (Nat.pos_of_ne_zero (g1wd_ne_zero j))
    have hr : G1wRel p j l := by
      rw [G1wRel, g1wSl_of_ne hjp, hl, inv_mul_cancel₀ hz]
    refine ⟨⟨(p, j, l), hr⟩, rfl, ?_⟩
    have hp1 : p.1 = 1 - j := g1w_eq_one_sub hjp.symm
    have e : g1wZ (g1wTgt ⟨(p, j, l), hr⟩) = l ^ g1wd (1 - j) := by
      change g1wZ (g1wAct p j l) = _
      have h2 : g1wZ (g1wAct p j l) = l ^ g1wd (1 - j) * g1wSl p (1 - j) := rfl
      rw [h2, ← hp1, g1wSl_self, mul_one]
    rw [e, norm_pow]
    refine pow_le_one₀ (norm_nonneg _) ?_
    by_contra hlt
    have h3 : 1 ≤ ‖l‖ ^ g1wd j := one_le_pow₀ (lt_of_not_ge hlt).le
    rw [← norm_pow, hl, norm_inv] at h3
    exact absurd (inv_lt_one_of_one_lt₀ h1) (not_lt.2 h3)

/-- `ρ ≥ 1/2` where `|z| ≤ 1`. -/
theorem half_le_g1wRhoP {p : G1wObj} (h : ‖g1wZ p‖ ≤ 1) : 1 / 2 ≤ g1wRhoP p := by
  have hD0 := g1wbD_pos (g1wSl_pair_ne_zero p)
  have hs : ∀ k, ‖g1wSl p k‖ ≤ 1 := fun k => by
    by_cases hk : k = p.1
    · rw [hk, g1wSl_self, norm_one]
    · rw [g1wSl_of_ne hk]; exact h
  have hD : g1wbD (g1wSl p 0) (g1wSl p 1) ≤ 2 := by
    unfold g1wbD
    have h1 := pow_le_one₀ (n := 6) (norm_nonneg _) (hs 0)
    have h2 := pow_le_one₀ (n := 4) (norm_nonneg _) (hs 1)
    linarith
  have h3 : (2 : ℝ) ^ (-(1 / 24) : ℝ) ≤ g1wRhoP p :=
    Real.rpow_le_rpow_of_nonpos hD0 hD (by norm_num)
  have h4 : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 24) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h5 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  linarith

theorem g1wNv_g1wF (p : G1wObj) : g1wNv (g1wF p) = g1wRhoP p * ‖g1wW p‖ := by
  rw [g1wF_apply]
  change g1wRhoP p * ‖((0 : ℂ), g1wW p)‖ = _
  rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]

theorem auxLe_g1wF_iff {p : G1wObj} {r : ℝ} :
    g1wB.AuxLe g1wN (g1wF p) r ↔ g1wRhoP p * ‖g1wW p‖ ≤ r := by
  rw [← g1wNv_g1wF]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨mem_oneSet_g1wB _, h⟩⟩

/-- `ρ |w|` is constant on orbits. -/
theorem g1wRhoP_mul_norm_tgt (q : G1wMor) :
    g1wRhoP (g1wTgt q) * ‖g1wW (g1wTgt q)‖ = g1wRhoP (g1wSrc q) * ‖g1wW (g1wSrc q)‖ := by
  have hl : ‖g1wL q‖ ≠ 0 := norm_ne_zero_iff.2 (g1wL_ne_zero q)
  rw [g1wRhoP_tgt, g1wW_tgt, norm_mul, Complex.norm_conj]
  field_simp

/-- The compact set `|z| ≤ 1`, `|w| ≤ R`. -/
def g1wK (R : ℝ) : Set G1wObj :=
  ⋃ i : Fin 2, (fun x : Fin 4 → ℝ => (⟨i, x⟩ : G1wObj)) ''
    (g1wCE.symm '' (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 R))

theorem isCompact_g1wK (R : ℝ) : IsCompact (g1wK R) :=
  isCompact_iUnion fun _ => (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
    g1wCE.symm.continuous).image (continuous_sigmaMk (σ := fun _ : Fin 2 => Fin 4 → ℝ))

theorem mem_g1wK {p : G1wObj} {R : ℝ} (h1 : ‖g1wZ p‖ ≤ 1) (h2 : ‖g1wW p‖ ≤ R) : p ∈ g1wK R := by
  obtain ⟨i, x⟩ := p
  refine mem_iUnion.2 ⟨i, x, ⟨g1wCE x, ⟨?_, ?_⟩, g1wCE.symm_apply_apply x⟩, rfl⟩
  · rw [Metric.mem_closedBall, dist_zero_right]; exact h1
  · rw [Metric.mem_closedBall, dist_zero_right]; exact h2

/-- **`(N, everything)` controls the compactness of `f`** (Definition 15.3.1): on the orbit
representatives with `|z| ≤ 1`, `ρ |w| ≤ 1` gives `|w| ≤ 2`. -/
theorem controlsCompactness_g1wF : ControlsCompactness g1wA g1wF g1wN univ := by
  refine ⟨isAuxNorm_g1wN, isOpen_univ, GroupoidStr.isSaturated_univ _, subset_univ _, ?_⟩
  have hsub : g1wX.π '' {x ∈ (univ : Set G1wObj) | g1wB.AuxLe g1wN (g1wF x) 1} ⊆
      g1wX.π '' g1wK 2 := by
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    have hp' := auxLe_g1wF_iff.1 hp
    obtain ⟨q, rfl, hz⟩ := g1w_exists_isomorphic_le_one p
    rw [← g1wRhoP_mul_norm_tgt] at hp'
    refine ⟨g1wTgt q, mem_g1wK hz ?_, (g1wX.π_eq_π_iff.2 ⟨q, rfl, rfl⟩).symm⟩
    have h1 := half_le_g1wRhoP hz
    have h2 := norm_nonneg (g1wW (g1wTgt q))
    nlinarith
  exact ((isCompact_g1wK 2).image g1wX.continuous_π).closure_of_subset hsub

/-! ### Bump functions and the index -/

theorem hasBumpAt_rn {n : ℕ} (x : Fin n → ℝ) : (rnPolyfold n).HasBumpAt x :=
  StrongBundleLocalizationExamples.admitsBumpFunctions_rn n x

/-- An M-polyfold locally sc-diffeomorphic to `ℝⁿ` admits sc-smooth bump functions. -/
theorem IsLocallyRn.admitsBumpFunctions {M : Type*} [TopologicalSpace M] [T2Space M]
    [ParacompactSpace M] {PM : MPolyfold M} {n : ℕ} (hM : IsLocallyRn PM n) :
    PM.AdmitsBumpFunctions := fun m => by
  obtain ⟨U, V, φ, ψ, hm, hd⟩ := hM m
  exact hd.hasBumpAt hm (hasBumpAt_rn _)

theorem admitsBumpFunctions_g1wPObj : g1wPObj.AdmitsBumpFunctions := by
  rintro ⟨i, x⟩
  obtain ⟨U, V, φ, hx, hd⟩ := isLocalScDiffeo_sigmaMk (fun _ : Fin 2 => rnPolyfold 4) i x
  have h := hd.symm.hasBumpAt (hd.mapsTo hx)
    (by rw [hd.left_inv x hx]; exact hasBumpAt_rn x)
  exact h

theorem smoothSet_g1wPObj : g1wPObj.smoothSet = univ := by
  refine eq_univ_of_forall ?_
  rintro ⟨i, x⟩
  refine mem_iInter.2 fun m => ?_
  have h1 : x ∈ (rnPolyfold 4).smoothSet := by rw [rnPolyfold_smoothSet]; exact mem_univ _
  exact ((isLocalScDiffeo_sigmaMk (fun _ : Fin 2 => rnPolyfold 4) i).mem_levelSet_iff x m).2
    (mem_iInter.1 h1 m)

/-- The bundle has flat charts of dimensions `4` and `4`. -/
theorem hasFlatChart_g1wB (p : G1wObj) : HasFlatChart g1wB p 4 4 := by
  obtain ⟨i, x⟩ := p
  let L := (sigmaMkLocalIso (fun _ : Fin 2 => bundle 4 4) i x).symm
  refine HasFlatChart.of_localIso L ⟨x, rfl⟩ ?_
  exact hasFlatChart_bundle _

/-- **The Fredholm index of `f` is `0`** (Definition 6.2.1). -/
theorem isIndexAt_g1wF (p : G1wObj) : g1wB.IsIndexAt g1wF p 0 := by
  have h := isIndexAt_of_hasFlatChart (hasFlatChart_g1wB p)
    isScFredholmSectionTame_g1wF.toIsScFredholmSection
    (by rw [smoothSet_g1wPObj]; exact mem_univ p)
    (MPolyfold.AdmitsBumpFunctions.hasScPlusSectionsThrough admitsBumpFunctions_g1wPObj)
  rwa [sub_self] at h

end GWMemoir
