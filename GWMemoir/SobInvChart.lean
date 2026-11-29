import GWMemoir.NodeSecSmooth
import GWMemoir.Cor255Base

/-!
# Invariance of local `H^k` under smooth changes of coordinates, in charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1, 1.4
(pp. 3–4) and §3.1 (p. 66): local `H³` of a map near a point which is not nodal is read in a disc
chart, and the class does not depend on the chart because `H³` is invariant under smooth changes
of coordinates.  This file proves that invariance for the local class of the library
(`NodalSurface.IsHlocNear`), read in a chart `V` of the surface (`V = ℝ²` or `ℂ`).

* `sobInv_pl L z ε`: the placement `p ↦ z + ε L(s, t - 1/2)` of the strip `ℝ × (0, 1)` in `V`, for
  a linear isomorphism `L : ℝ² ≃ V` (for `V = E2` this is `NodalSurface.place`).
* `sobInv_cut L g ℓ z ε`: the cut-off `χ(p) ℓ(g(z + ε L(s, t - 1/2)))` of `IsHlocNear`, with
  `χ(p) = χ_∞(2 - 16 (s² + (t - 1/2)²))`.
* `SobInvGood k F`: `F` is (a representative of) an element of `H^{k,0}(ℝ × S¹)`.
* `SobInvAt k L g z`: `g` is continuous at `z`, and for all small scales `ε > 0` the cut-offs
  `sobInv_cut L g ℓ z ε` lie in `H^{k,0}(ℝ × S¹)` for every linear form `ℓ`.
* **`sobInv_good_op`**: for `F ∈ H^{k,0}`, a map `Θ` smooth near the disc
  `K = {s² + (t - 1/2)² ≤ 1/8}`, injective on `K` with injective derivative there and with
  `Θ(K)` in the open strip, and a coefficient `a` smooth near `K`, `χ · a · (F ∘ Θ) ∈ H^{k,0}`.
  This is the change of disc charts of `GWMemoir.ChartChange` (the operator of Theorem 2.55 and
  of `memoir_corollary_2_55`), after cutting `Θ` and `a` off near `K`.
* **`sobInv_comp`**: **`SobInvAt` is invariant under smooth local diffeomorphisms and stable under
  multiplication by smooth functions**: if `f` is of class `SobInvAt` at `ψ(w)`, `ψ` and `h` are
  smooth near `w`, and `ψ` has a left inverse `φ` near `w` which is differentiable at the points
  `ψ(y)`, then `y ↦ h(y) f(ψ(y))` is of class `SobInvAt` at `w`.  No compact support and no global
  diffeomorphism is asked for.
* `SobInvAt.congr` (locality), `SobInvAt.add`, `sobInvAt_const`, `SobInvAt.smul`: the class is
  local and closed under sums, constants and smooth multipliers.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The cut-off and the disc `K` -/

section Cut

/-- The cut-off of `IsHlocNear`: `χ_∞(2 - 16 (s² + (t - 1/2)²))`, `1` for `r² ≤ 1/16`, `0` for
`r² ≥ 1/8`. -/
def sobInv_χ (p : ℝ × ℝ) : ℝ := Real.smoothTransition (2 - 16 * (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2))

/-- The closed disc `s² + (t - 1/2)² ≤ 1/8` of the strip. -/
def sobInv_K : Set (ℝ × ℝ) := {p | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8}

lemma sobInv_contDiff_χ : ContDiff ℝ ∞ sobInv_χ :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

lemma sobInv_χ_eq_zero {p : ℝ × ℝ} (hp : p ∉ sobInv_K) : sobInv_χ p = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  simp only [sobInv_K, Set.mem_ofPred_eq, not_le] at hp
  linarith

lemma sobInv_mem_K_of_ne {p : ℝ × ℝ} (hp : sobInv_χ p ≠ 0) : p ∈ sobInv_K := by
  by_contra h; exact hp (sobInv_χ_eq_zero h)

lemma sobInv_χ_eq_one {p : ℝ × ℝ} (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16) :
    sobInv_χ p = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma sobInv_isClosed_K : IsClosed sobInv_K :=
  isClosed_le (by fun_prop) continuous_const

lemma sobInv_K_bdd {p : ℝ × ℝ} (hp : p ∈ sobInv_K) : |p.1| ≤ 1 ∧ |p.2 - 1 / 2| ≤ 1 := by
  simp only [sobInv_K, Set.mem_ofPred_eq] at hp
  have h1 : p.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p.2 - 1 / 2)]
  have h2 : (p.2 - 1 / 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.1]
  exact ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩

lemma sobInv_isCompact_K : IsCompact sobInv_K := by
  refine Metric.isCompact_of_isClosed_isBounded sobInv_isClosed_K ?_
  refine (Metric.isBounded_closedBall (x := ((0 : ℝ), (1 / 2 : ℝ))) (r := 1)).subset ?_
  intro p hp
  obtain ⟨h1, h2⟩ := sobInv_K_bdd hp
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨by simpa using h1, h2⟩

lemma sobInv_K_sub : sobInv_K ⊆ openStrip := by
  intro p hp
  simp only [sobInv_K, Set.mem_ofPred_eq] at hp
  have h2 : (p.2 - 1 / 2) ^ 2 < 1 / 4 := by nlinarith [sq_nonneg p.1]
  refine ⟨mem_univ _, ?_, ?_⟩ <;> nlinarith

lemma sobInv_tsupport_χ : tsupport sobInv_χ ⊆ sobInv_K :=
  closure_minimal (fun _ hp => sobInv_mem_K_of_ne hp) sobInv_isClosed_K

/-- The norm of the centred strip point `(s, t - 1/2)` on `K`. -/
lemma sobInv_norm_le_one {p : ℝ × ℝ} (hp : p ∈ sobInv_K) :
    ‖((p.1, p.2 - 1 / 2) : ℝ × ℝ)‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := sobInv_K_bdd hp
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨h1, h2⟩

end Cut

/-! ## 2. Elements of `H^{k,0}(ℝ × S¹)` -/

section Good

/-- `F` represents an element of `H^{k,0}(ℝ × S¹)`. -/
def SobInvGood (k : ℕ) (F : ℝ × ℝ → ℝ) : Prop :=
  ∃ u : H k (le_refl (0 : ℝ)), (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] F

variable {k : ℕ}

lemma SobInvGood.congr_ae {F G : ℝ × ℝ → ℝ} (hF : SobInvGood k F) (h : F =ᵐ[cyl] G) :
    SobInvGood k G :=
  let ⟨u, hu⟩ := hF; ⟨u, hu.trans h⟩

lemma SobInvGood.memH {F : ℝ × ℝ → ℝ} (hF : SobInvGood k F) : MemH k 0 F :=
  let ⟨u, hu⟩ := hF; memH_congr (H.toSub u).2 hu

lemma SobInvGood.memLp {F : ℝ × ℝ → ℝ} (hF : SobInvGood k F) : MemLp F 2 cyl :=
  let ⟨u, hu⟩ := hF; (Lp.memLp (H.val u)).ae_eq hu

lemma sobInvGood_of {F : ℝ × ℝ → ℝ} (hL : MemLp F 2 cyl) (hH : MemH k 0 F) : SobInvGood k F :=
  ⟨(⟨hL.toLp F, memH_congr hH hL.coeFn_toLp.symm⟩ : Hsub k (le_refl (0 : ℝ))), hL.coeFn_toLp⟩

lemma sobInvGood_iff {F : ℝ × ℝ → ℝ} : SobInvGood k F ↔ MemLp F 2 cyl ∧ MemH k 0 F :=
  ⟨fun h => ⟨h.memLp, h.memH⟩, fun h => sobInvGood_of h.1 h.2⟩

lemma SobInvGood.add {F G : ℝ × ℝ → ℝ} (hF : SobInvGood k F) (hG : SobInvGood k G) :
    SobInvGood k (F + G) := by
  obtain ⟨u, hu⟩ := hF
  obtain ⟨v, hv⟩ := hG
  refine ⟨u + v, ?_⟩
  have e : H.val (u + v) = H.val u + H.val v := rfl
  rw [e]
  filter_upwards [Lp.coeFn_add (H.val u) (H.val v), hu, hv] with p h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, Pi.add_apply]

lemma SobInvGood.const_mul {F : ℝ × ℝ → ℝ} (hF : SobInvGood k F) (c : ℝ) :
    SobInvGood k fun p => c * F p := by
  obtain ⟨u, hu⟩ := hF
  refine ⟨c • u, ?_⟩
  have e : H.val (c • u) = c • H.val u := rfl
  rw [e]
  filter_upwards [Lp.coeFn_smul c (H.val u), hu] with p h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]

/-- **The cut-off times a smooth function lies in `H^{k,0}`.** -/
lemma sobInvGood_smooth {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    SobInvGood k fun p => sobInv_χ p * g p :=
  ⟨mkH k (le_refl (0 : ℝ)) ((nodeSec_isTest_per hg).smoothW 0),
    (val_mkH _).trans (nodeSec_per_ae_eq g)⟩

lemma det_ne_zero_of_injective' (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (h : Function.Injective A) :
    A.det ≠ 0 := by
  have hu : IsUnit (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :=
    (LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 h)
  exact ((LinearMap.isUnit_iff_isUnit_det _).1 hu).ne_zero

/-- **The change of disc charts on `H^{k,0}`, local form.**  For `F ∈ H^{k,0}`, `Θ` and `a` smooth
on an open `O ⊇ K`, `Θ` injective on `K` with injective derivative there and `Θ(K)` in the open
strip, `χ · a · (F ∘ Θ) ∈ H^{k,0}`. -/
theorem sobInv_good_op {F : ℝ × ℝ → ℝ} (hF : SobInvGood k F) {Θ : ℝ × ℝ → ℝ × ℝ}
    {a : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hKO : sobInv_K ⊆ O)
    (hΘ : ContDiffOn ℝ ∞ Θ O) (ha : ContDiffOn ℝ ∞ a O) (hinj : InjOn Θ sobInv_K)
    (hd : ∀ p ∈ sobInv_K, Function.Injective (fderiv ℝ Θ p))
    (hmaps : MapsTo Θ sobInv_K openStrip) :
    SobInvGood k fun p => sobInv_χ p * a p * F (Θ p) := by
  obtain ⟨K₁, c, -, hK₁O, -, hc, hcK₁, hc1⟩ := Cor255.c255_exists_cutoff hO sobInv_isCompact_K hKO
  have hΘ' : ContDiff ℝ ∞ fun p => c p • Θ p := Cor255.c255_contDiff_smul hO hc hΘ (hcK₁.trans hK₁O)
  have hEq : ∀ p ∈ sobInv_K, (fun p => c p • Θ p) =ᶠ[𝓝 p] Θ := fun p hp => by
    filter_upwards [hc1.filter_mono (nhds_le_nhdsSet hp)] with q hq
    rw [hq, one_smul]
  have hΘK : ∀ p ∈ sobInv_K, c p • Θ p = Θ p := fun p hp => (hEq p hp).self_of_nhds
  let D : ChartChange :=
    { K := sobInv_K
      ψ := fun p => c p • Θ p
      isCompact := sobInv_isCompact_K
      sub := sobInv_K_sub
      smooth := hΘ'
      injOn := fun p hp q hq h => hinj hp hq (by
        simp only at h; rwa [hΘK p hp, hΘK q hq] at h)
      det_ne := fun p hp => by
        rw [(hEq p hp).fderiv_eq]; exact det_ne_zero_of_injective' _ (hd p hp)
      mapsTo := fun p hp => by simp only; rw [hΘK p hp]; exact hmaps hp }
  have ha' : ContDiff ℝ ∞ fun p => sobInv_χ p • a p :=
    Cor255.c255_contDiff_smul hO sobInv_contDiff_χ ha (sobInv_tsupport_χ.trans hKO)
  have haK : tsupport (fun p => sobInv_χ p • a p) ⊆ D.K :=
    (tsupport_smul_subset_left _ _).trans sobInv_tsupport_χ
  obtain ⟨u, hu⟩ := hF
  refine ⟨ChartChange.op D k (le_refl (0 : ℝ)) ha' haK (le_refl (0 : ℝ)) u, ?_⟩
  have h1 := ChartChange.coeFn_op (D := D) ha' haK (le_refl (0 : ℝ)) u
  have h2 := ChartChange.comp_congr (D := D) haK hu
  refine (h1.trans h2).trans (Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ sobInv_K
  · change sobInv_χ p • a p * F (c p • Θ p) = _
    rw [hΘK p hp, smul_eq_mul]
  · change sobInv_χ p • a p * F (c p • Θ p) = _
    rw [sobInv_χ_eq_zero hp]; simp [sobInv_χ_eq_zero hp]

end Good

/-! ## 3. Placements and the class `SobInvAt` -/

section Place

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The placement `p ↦ z + ε L(s, t - 1/2)` of the strip in the chart `V`. -/
def sobInv_pl (L : (ℝ × ℝ) ≃L[ℝ] V) (z : V) (ε : ℝ) (p : ℝ × ℝ) : V :=
  z + ε • L (p.1, p.2 - 1 / 2)

/-- Its inverse `v ↦ L⁻¹(ε⁻¹ (v - z)) + (0, 1/2)`. -/
def sobInv_plInv (L : (ℝ × ℝ) ≃L[ℝ] V) (z : V) (ε : ℝ) (v : V) : ℝ × ℝ :=
  L.symm (ε⁻¹ • (v - z)) + (0, 1 / 2)

variable (L : (ℝ × ℝ) ≃L[ℝ] V) (z : V) {ε : ℝ}

lemma sobInv_plInv_pl (hε : ε ≠ 0) (p : ℝ × ℝ) : sobInv_plInv L z ε (sobInv_pl L z ε p) = p := by
  simp only [sobInv_plInv, sobInv_pl, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε,
    one_smul, ContinuousLinearEquiv.symm_apply_apply]
  ext <;> simp

lemma sobInv_pl_plInv (hε : ε ≠ 0) (v : V) : sobInv_pl L z ε (sobInv_plInv L z ε v) = v := by
  have e : ((sobInv_plInv L z ε v).1, (sobInv_plInv L z ε v).2 - 1 / 2) =
      L.symm (ε⁻¹ • (v - z)) := by
    ext <;> simp [sobInv_plInv]
  simp only [sobInv_pl, e, ContinuousLinearEquiv.apply_symm_apply, smul_smul,
    mul_inv_cancel₀ hε, one_smul, add_sub_cancel]

lemma sobInv_contDiff_pl (ε : ℝ) : ContDiff ℝ ∞ (sobInv_pl L z ε) := by
  unfold sobInv_pl
  exact contDiff_const.add ((L.contDiff.comp (by fun_prop)).const_smul ε)

lemma sobInv_contDiff_plInv (ε : ℝ) : ContDiff ℝ ∞ (sobInv_plInv L z ε) := by
  unfold sobInv_plInv
  exact (L.symm.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)).add contDiff_const

lemma sobInv_norm_pl_sub {p : ℝ × ℝ} (hp : p ∈ sobInv_K) (hε : 0 ≤ ε) :
    ‖sobInv_pl L z ε p - z‖ ≤ ε * ‖(L : (ℝ × ℝ) →L[ℝ] V)‖ := by
  rw [sobInv_pl, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε]
  refine mul_le_mul_of_nonneg_left ?_ hε
  calc ‖L (p.1, p.2 - 1 / 2)‖ ≤ ‖(L : (ℝ × ℝ) →L[ℝ] V)‖ * ‖((p.1, p.2 - 1 / 2) : ℝ × ℝ)‖ :=
        (L : (ℝ × ℝ) →L[ℝ] V).le_opNorm _
    _ ≤ ‖(L : (ℝ × ℝ) →L[ℝ] V)‖ * 1 := by gcongr; exact sobInv_norm_le_one hp
    _ = _ := mul_one _

/-- The cut-off representative of `g` at `z`, scale `ε`, read through the linear form `ℓ`. -/
def sobInv_cut (g : V → E) (ℓ : E →L[ℝ] ℝ) (z : V) (ε : ℝ) : ℝ × ℝ → ℝ :=
  fun p => sobInv_χ p * ℓ (g (sobInv_pl L z ε p))

/-- **The local class `H^k` at `z`, read in the chart `V`**: `g` is continuous at `z`, and for every
small scale `ε > 0` the cut-offs of all coordinates `ℓ ∘ g` lie in `H^{k,0}(ℝ × S¹)`. -/
def SobInvAt (k : ℕ) (g : V → E) (z : V) : Prop :=
  ContinuousAt g z ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ℓ : E →L[ℝ] ℝ, SobInvGood k (sobInv_cut L g ℓ z ε)

end Place

/-! ## 4. Invariance -/

section Invariance

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k : ℕ}

/-- A map with a differentiable left inverse near `p` has an injective derivative at `p`. -/
lemma sobInv_injective_fderiv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {g : Y → X} {p : X}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g (f p))
    (h : ∀ᶠ q in 𝓝 p, g (f q) = q) : Function.Injective (fderiv ℝ f p) := by
  have h1 := hg.hasFDerivAt.comp p hf.hasFDerivAt
  have h2 : HasFDerivAt (g ∘ f) (ContinuousLinearMap.id ℝ X) p :=
    (hasFDerivAt_id p).congr_of_eventuallyEq (h.mono fun q hq => hq)
  have e := h1.unique h2
  intro v₁ v₂ hv
  have := congrArg (fun T : X →L[ℝ] X => T v₁) e
  have h' := congrArg (fun T : X →L[ℝ] X => T v₂) e
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this h'
  rw [← this, ← h', hv]

/-- **The invariance, from one scale.**  If the cut-offs of `f` at `z = ψ(w)` (in the chart `W`)
lie in `H^{k,0}` at one scale `ε > 0` and `f` is continuous at `z`, and near `w` the maps `ψ`, `h`
are smooth and `ψ` has the left inverse `φ`, differentiable at the points `ψ(y)`, then
`y ↦ h(y) f(ψ(y))` is of class `SobInvAt` at `w` (in the chart `V`). -/
theorem sobInv_comp_of_good {L₁ : (ℝ × ℝ) ≃L[ℝ] V} {L₂ : (ℝ × ℝ) ≃L[ℝ] W} {f : W → E}
    {z : W} (hf1 : ContinuousAt f z) {ε : ℝ} (hε0 : 0 < ε)
    (hgood : ∀ ℓ : E →L[ℝ] ℝ, SobInvGood k (sobInv_cut L₂ f ℓ z ε))
    {ψ : V → W} {φ : W → V} {h : V → ℝ} {w : V} (hψw : ψ w = z)
    (hev : ∀ᶠ y in 𝓝 w, ContDiffAt ℝ ∞ ψ y ∧ ContDiffAt ℝ ∞ h y ∧ φ (ψ y) = y ∧
      DifferentiableAt ℝ φ (ψ y)) :
    SobInvAt L₁ k (fun y => h y • f (ψ y)) w := by
  have hw := hev.self_of_nhds
  refine ⟨hw.2.1.continuousAt.smul (hf1.comp_of_eq hw.1.continuousAt hψw), ?_⟩
  obtain ⟨r, hr, hrP⟩ := Metric.eventually_nhds_iff.1 hev
  set N₂ := ‖(L₂.symm : W →L[ℝ] (ℝ × ℝ))‖
  set N₁ := ‖(L₁ : (ℝ × ℝ) →L[ℝ] V)‖
  have hN₂ : 0 ≤ N₂ := norm_nonneg _
  have hN₁ : 0 ≤ N₁ := norm_nonneg _
  have hδ : 0 < ε / (8 * (N₂ + 1)) := by positivity
  obtain ⟨r', hr', hr'P⟩ := Metric.continuousAt_iff.1 hw.1.continuousAt _ hδ
  set ρ := min r r' / (N₁ + 1)
  have hρ : 0 < ρ := by positivity
  filter_upwards [Ioo_mem_nhdsGT hρ] with ε' hε'
  obtain ⟨hε'0, hε'ρ⟩ := hε'
  intro ℓ
  set A := sobInv_pl L₁ w ε'
  set O := A ⁻¹' Metric.ball w (min r r')
  have hO : IsOpen O := Metric.isOpen_ball.preimage (sobInv_contDiff_pl L₁ w ε').continuous
  have hKO : sobInv_K ⊆ O := fun p hp => by
    rw [mem_preimage, Metric.mem_ball, dist_eq_norm]
    calc ‖A p - w‖ ≤ ε' * N₁ := sobInv_norm_pl_sub L₁ w hp hε'0.le
      _ ≤ ε' * (N₁ + 1) := by gcongr; linarith
      _ < ρ * (N₁ + 1) := by gcongr
      _ = min r r' := div_mul_cancel₀ _ (by positivity)
  have hOr : ∀ p ∈ O, dist (A p) w < r := fun p hp =>
    lt_of_lt_of_le (Metric.mem_ball.1 hp) (min_le_left _ _)
  have hOr' : ∀ p ∈ O, dist (A p) w < r' := fun p hp =>
    lt_of_lt_of_le (Metric.mem_ball.1 hp) (min_le_right _ _)
  set Θ := fun p => sobInv_plInv L₂ z ε (ψ (A p))
  set a := fun p => h (A p)
  have hAd : ∀ p, ContDiffAt ℝ ∞ A p := fun p => (sobInv_contDiff_pl L₁ w ε').contDiffAt
  have hΘ : ContDiffOn ℝ ∞ Θ O := fun p hp =>
    ((sobInv_contDiff_plInv L₂ z ε).contDiffAt.comp p
      ((hrP (hOr p hp)).1.comp p (hAd p))).contDiffWithinAt
  have ha : ContDiffOn ℝ ∞ a O := fun p hp =>
    ((hrP (hOr p hp)).2.1.comp p (hAd p)).contDiffWithinAt
  have hplΘ : ∀ p, sobInv_pl L₂ z ε (Θ p) = ψ (A p) := fun p =>
    sobInv_pl_plInv L₂ z hε0.ne' _
  have hleft : ∀ p ∈ O, sobInv_plInv L₁ w ε' (φ (sobInv_pl L₂ z ε (Θ p))) = p := fun p hp => by
    rw [hplΘ, (hrP (hOr p hp)).2.2.1, sobInv_plInv_pl L₁ w hε'0.ne']
  have hinj : InjOn Θ sobInv_K := fun p hp q hq hpq => by
    rw [← hleft p (hKO hp), ← hleft q (hKO hq), hpq]
  have hd : ∀ p ∈ sobInv_K, Function.Injective (fderiv ℝ Θ p) := fun p hp => by
    refine sobInv_injective_fderiv (g := fun v => sobInv_plInv L₁ w ε'
      (φ (sobInv_pl L₂ z ε v))) ((hΘ.contDiffAt (hO.mem_nhds (hKO hp))).differentiableAt
        (by simp)) ?_ ?_
    · refine ((sobInv_contDiff_plInv L₁ w ε').differentiable (by simp) _).comp _ ?_
      refine DifferentiableAt.comp _ ?_ ((sobInv_contDiff_pl L₂ z ε).differentiable (by simp) _)
      rw [hplΘ]; exact (hrP (hOr p (hKO hp))).2.2.2
    · filter_upwards [hO.mem_nhds (hKO hp)] with q hq using hleft q hq
  -- the image of `O` lies where the old cut-off is `1`
  have hsmall : ∀ p ∈ O, (Θ p).1 ^ 2 + ((Θ p).2 - 1 / 2) ^ 2 ≤ 1 / 16 := fun p hp => by
    set q := L₂.symm (ε⁻¹ • (ψ (A p) - z))
    have hq : ‖q‖ ≤ 1 / 8 := by
      have h1 : ‖ψ (A p) - z‖ < ε / (8 * (N₂ + 1)) := by
        rw [← dist_eq_norm, ← hψw]; exact hr'P (hOr' p hp)
      calc ‖q‖ ≤ N₂ * ‖ε⁻¹ • (ψ (A p) - z)‖ := (L₂.symm : W →L[ℝ] (ℝ × ℝ)).le_opNorm _
        _ = N₂ * (ε⁻¹ * ‖ψ (A p) - z‖) := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε0.le)]
        _ ≤ (N₂ + 1) * (ε⁻¹ * (ε / (8 * (N₂ + 1)))) := by
          gcongr
          · linarith
        _ = 1 / 8 := by field_simp
    have e1 : (Θ p).1 = q.1 := by simp [Θ, sobInv_plInv, q]
    have e2 : (Θ p).2 - 1 / 2 = q.2 := by simp [Θ, sobInv_plInv, q]
    have hq1 : |q.1| ≤ 1 / 8 := by rw [← Real.norm_eq_abs]; exact (norm_fst_le q).trans hq
    have hq2 : |q.2| ≤ 1 / 8 := by rw [← Real.norm_eq_abs]; exact (norm_snd_le q).trans hq
    rw [e1, e2]
    nlinarith [abs_nonneg q.1, abs_nonneg q.2, sq_abs q.1, sq_abs q.2]
  have hmaps : MapsTo Θ sobInv_K openStrip := fun p hp => by
    refine sobInv_K_sub ?_
    have := hsmall p (hKO hp)
    simp only [sobInv_K, Set.mem_ofPred_eq]; linarith
  have hop := sobInv_good_op (hgood ℓ) hO hKO hΘ ha hinj hd hmaps
  convert hop using 1
  funext p
  by_cases hp : p ∈ sobInv_K
  · simp only [sobInv_cut, Θ, a]
    rw [hplΘ, sobInv_χ_eq_one (hsmall p (hKO hp)), map_smul, smul_eq_mul]
    ring
  · simp only [sobInv_cut, sobInv_χ_eq_zero hp, zero_mul]

/-- **`SobInvAt` is invariant under smooth local diffeomorphisms and smooth multipliers.** -/
theorem sobInv_comp {L₁ : (ℝ × ℝ) ≃L[ℝ] V} {L₂ : (ℝ × ℝ) ≃L[ℝ] W} {f : W → E} {z : W}
    (hf : SobInvAt L₂ k f z) {ψ : V → W} {φ : W → V} {h : V → ℝ} {w : V} (hψw : ψ w = z)
    (hev : ∀ᶠ y in 𝓝 w, ContDiffAt ℝ ∞ ψ y ∧ ContDiffAt ℝ ∞ h y ∧ φ (ψ y) = y ∧
      DifferentiableAt ℝ φ (ψ y)) :
    SobInvAt L₁ k (fun y => h y • f (ψ y)) w := by
  obtain ⟨ε, hgood, hε⟩ := (hf.2.and self_mem_nhdsWithin).exists
  exact sobInv_comp_of_good hf.1 hε hgood hψw hev

/-- **Locality**: the class `SobInvAt` depends only on the germ at the point. -/
theorem SobInvAt.congr {L : (ℝ × ℝ) ≃L[ℝ] V} {g₁ g₂ : V → E} {w : V} (hg : SobInvAt L k g₁ w)
    (he : g₁ =ᶠ[𝓝 w] g₂) : SobInvAt L k g₂ w := by
  refine ⟨hg.1.congr he, ?_⟩
  obtain ⟨r, hr, hrP⟩ := Metric.eventually_nhds_iff.1 he
  set N := ‖(L : (ℝ × ℝ) →L[ℝ] V)‖
  have hρ : 0 < r / (N + 1) := by positivity
  filter_upwards [hg.2, Ioo_mem_nhdsGT hρ] with ε hε hε' ℓ
  convert hε ℓ using 1
  symm
  funext p
  by_cases hp : p ∈ sobInv_K
  · simp only [sobInv_cut]
    rw [hrP (y := sobInv_pl L w ε p) ?_]
    rw [dist_eq_norm]
    calc ‖sobInv_pl L w ε p - w‖ ≤ ε * N := sobInv_norm_pl_sub L w hp hε'.1.le
      _ ≤ ε * (N + 1) := mul_le_mul_of_nonneg_left (by linarith) hε'.1.le
      _ < r / (N + 1) * (N + 1) := mul_lt_mul_of_pos_right hε'.2 (by positivity)
      _ = r := div_mul_cancel₀ _ (by positivity)
  · simp only [sobInv_cut, sobInv_χ_eq_zero hp, zero_mul]

theorem SobInvAt.add {L : (ℝ × ℝ) ≃L[ℝ] V} {g₁ g₂ : V → E} {w : V} (h₁ : SobInvAt L k g₁ w)
    (h₂ : SobInvAt L k g₂ w) : SobInvAt L k (g₁ + g₂) w := by
  refine ⟨h₁.1.add h₂.1, ?_⟩
  filter_upwards [h₁.2, h₂.2] with ε e₁ e₂ ℓ
  have e : sobInv_cut L (g₁ + g₂) ℓ w ε = sobInv_cut L g₁ ℓ w ε + sobInv_cut L g₂ ℓ w ε := by
    funext p; simp only [sobInv_cut, Pi.add_apply, map_add, mul_add]
  rw [e]; exact (e₁ ℓ).add (e₂ ℓ)

theorem sobInvAt_const (L : (ℝ × ℝ) ≃L[ℝ] V) (c : E) (w : V) :
    SobInvAt L k (fun _ => c) w :=
  ⟨continuousAt_const, Eventually.of_forall fun _ _ => sobInvGood_smooth contDiff_const⟩

/-- Smooth multipliers. -/
theorem SobInvAt.smul {L : (ℝ × ℝ) ≃L[ℝ] V} {g : V → E} {w : V} (hg : SobInvAt L k g w)
    {h : V → ℝ} (hh : ∀ᶠ y in 𝓝 w, ContDiffAt ℝ ∞ h y) :
    SobInvAt L k (fun y => h y • g y) w :=
  sobInv_comp (L₁ := L) (ψ := id) (φ := id) hg rfl
    (hh.mono fun _ hy => ⟨contDiffAt_id, hy, rfl, differentiableAt_id⟩)

/-- Composition with a smooth local diffeomorphism. -/
theorem SobInvAt.comp {L₁ : (ℝ × ℝ) ≃L[ℝ] V} {L₂ : (ℝ × ℝ) ≃L[ℝ] W} {f : W → E} {z : W}
    (hf : SobInvAt L₂ k f z) {ψ : V → W} {φ : W → V} {w : V} (hψw : ψ w = z)
    (hev : ∀ᶠ y in 𝓝 w, ContDiffAt ℝ ∞ ψ y ∧ φ (ψ y) = y ∧ DifferentiableAt ℝ φ (ψ y)) :
    SobInvAt L₁ k (f ∘ ψ) w := by
  have := sobInv_comp (L₁ := L₁) (h := fun _ => (1 : ℝ)) hf hψw
    (hev.mono fun y hy => ⟨hy.1, contDiffAt_const, hy.2⟩)
  have e : (f ∘ ψ) = fun y => (1 : ℝ) • f (ψ y) := by funext y; simp
  rw [e]; exact this

end Invariance

end GWMemoir
