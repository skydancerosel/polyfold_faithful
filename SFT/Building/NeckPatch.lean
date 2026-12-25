import SFT.Building.EndTrivialization

/-!
# The operator of the surface and the operator of a neck

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 to 11.3 and 18; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4 and §4.5.

`D` is the Cauchy–Riemann operator `cr A` on the sections of a bundle `B` over a surface with cylindrical ends, and `L₀` is the linearized operator of a neck without gluing, on pairs of maps on the half
cylinders. In a trivialization of `B` at the two ends (`EndTriv`) they agree up to a term of order zero with exponential decay.

* **`exists_commForm`**: for a function `f` on the surface which is constant near the points of `W`, `f D - D f` gains one level.
* `NeckTriv`: trivializations at the two ends of a neck; `NeckTriv.IsLocal`: the operator `L₀` is given by `linAt`.
* `NeckMaps`: the restrictions `ρ`, `ρ'` and the extensions `η`, `η'` of the neck; `nonempty_neckMaps`.
* **`NeckMaps.read`**: `ρ' D - L₀ ρ` gains one level. **`NeckMaps.ext`**: `D η - η' L₀` gains one level.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Filler (IsRep IsMulOp sgn)
open SFT.Fredholm (Raises raises_of_forall)

noncomputable section

namespace SFT

/-! ## 1. Functions on the surface -/

section Comm

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} (hB : B.IsMatched)
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {f : X.S → ℝ} (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f) (hn : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, f y = f x) {ℓ m : ℕ}

include hf hn in
/-- **The commutator term is of the next level.** -/
theorem exists_commForm {hℓ : 2 ≤ ℓ} {h : X.S → F} (hh : h ∈ W.maps F (ℓ + 1) (by omega) m) : ∃ w : (B.sp ℓ hℓ) (m + 1), ∀ y ∉ W.pts, B.ev hℓ (m + 1) y w = B.comm f y (h y) := by
  classical
  have hA := B.isZeroOrder_comm hf hn
  have e : ℓ + 1 + m = ℓ + (m + 1) := by omega
  obtain ⟨w, hw⟩ := EndSystem.EndBundle.exists_form (hℓ := hℓ) (B := B) (m := m + 1) (ξ := fun y => if y ∈ W.pts then 0 else B.comm f y (h y)) (by
    refine EndSystem.EndBundle.mem_forms.2 ⟨⟨fun y hy w => ?_, fun y hy => if_pos hy⟩, fun x hx => ?_, fun y hy => ?_⟩
    · simp only [if_neg hy]; exact hA.anti y hy _ _
    · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
      obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (eventually_eventually_nhds.2 (hn x hx))
      have h1 := EndClass.const (F := F) (k := ℓ + (m + 1)) (W.w_pos (m + 1) x).le 0
      rw [EndClass] at h1
      refine ⟨φ, hφ, h1.congr (s₁ := s) fun p hp => ?_⟩
      have h1 : f =ᶠ[𝓝 (X.polar φ p)] fun _ => f x := (hs p hp).2
      have h2 : X.d f (X.polar φ p) = 0 := by rw [NodedSurface.d, h1.mfderiv_eq]; exact mfderiv_const
      rw [sub_zero]
      split_ifs
      · rfl
      · rw [EndSystem.EndBundle.comm_apply, h2]; simp
    · obtain ⟨φ, hφ, h1⟩ := hA.smooth y hy
      have : Nonempty X.S := ⟨y⟩
      have h2 : SobInvHloc (ℓ + (m + 1)) h y := e ▸ EndSystem.hloc_of_mem hh hy
      refine ⟨φ, hφ, NodedSurface.hloc_congr (sobInvHloc_mul (X := X.conn) h1 h2) ?_⟩
      filter_upwards [EndSystem.eventually_notMem hy] with z hz
      rw [if_neg hz]; rfl)
  exact ⟨w, fun y hy => by rw [hw, if_neg hy]⟩

/-- **The Leibniz rule for the operator `cr A`.** -/
theorem cr_smul {h : X.S → F} {y : X.S} (hy : y ∉ W.pts) (hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) f y) (hh : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) h y) :
    B.cr A (fun z => f z • h z) y = f y • B.cr A h y + B.comm f y (h y) := by
  rw [EndSystem.EndBundle.cr_off _ _ hy, EndSystem.EndBundle.cr_off _ _ hy, EndSystem.EndBundle.dbar_smul B hy hf hh, map_smul, smul_add]; abel

include hf in
/-- **The multiplication of the sections** with a function. -/
theorem exists_fnSec (hΓ : ∀ x ∈ W.pts, x ∈ W.Γ) (hℓ : 2 ≤ ℓ) : ∃ χ : ScOperator (EndSystem.EndBundle.sec hB ℓ hℓ) (EndSystem.EndBundle.sec hB ℓ hℓ),
    ∀ m v y, EndSystem.EndBundle.sev hB hℓ m y (χ m v) = f y • EndSystem.EndBundle.sev hB hℓ m y v := by
  obtain ⟨T, hT⟩ := EndSystem.EndBundle.exists_opToSec hB (hℓ := hℓ) (fun y => f y • EndSystem.EndBundle.sev hB hℓ 0 y) fun m v => by
    simp only [_root_.smul_apply, EndSystem.EndBundle.sev_base]
    have hv := EndSystem.EndBundle.sev_mem hB v
    exact ⟨EndSystem.maps_of_free (((EndSystem.IsCoeff.of_smooth hf).clm ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ F))).mul_mem (EndSystem.free_of_maps hΓ hv.1)),
      fun y hy => by rw [map_smul, hv.2 y hy]⟩
  exact ⟨T, fun m v y => by rw [hT, _root_.smul_apply, EndSystem.EndBundle.sev_base]⟩

include hf in
/-- **The multiplication of the forms** with a function. -/
theorem exists_fnForm (hℓ : 2 ≤ ℓ) : ∃ χ : ScOperator (B.sp ℓ hℓ) (B.sp ℓ hℓ), ∀ m v y, B.ev hℓ m y (χ m v) = f y • B.ev hℓ m y v := by
  obtain ⟨T, hT⟩ := B.exists_mapOp B (C := fun y => f y • ContinuousLinearMap.id ℝ F)
    ((EndSystem.IsCoeff.of_smooth hf).clm ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ F))) (fun y _ v => by simp) hℓ
  exact ⟨T, fun m v y => by rw [hT]; ext1 w; rfl⟩

variable {hℓ : 2 ≤ ℓ} {D : ScOperator (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
  (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => EndSystem.EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)

lemma mdiff_sev (h2 : 2 ≤ ℓ) (hℓ : 2 ≤ ℓ + 1) (m : ℕ) (v : (EndSystem.EndBundle.sec hB (ℓ + 1) hℓ) m) {y : X.S} (hy : y ∉ W.pts) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) (fun z => EndSystem.EndBundle.sev hB hℓ m z v) y :=
  NodedSurface.mdiff_of_hloc (k := ℓ + 1 + m) (by omega) ((EndSystem.eventually_notMem hy).mono fun _ hz => EndSystem.hloc_of_mem (EndSystem.EndBundle.sev_mem hB v).1 hz)

lemma ev_of_pt {v : (B.sp ℓ hℓ) m} {y : X.S} (hy : y ∈ W.pts) : B.ev hℓ m y v = 0 := (B.ev_mem_forms v).1.zero y hy

lemma ev_incl_form (w : (B.sp ℓ hℓ) (m + 1)) (y : X.S) : B.ev hℓ m y ((B.sp ℓ hℓ).incl m w) = B.ev hℓ (m + 1) y w :=
  (EndSystem.EndBundle.ev_base (B := B) ((B.sp ℓ hℓ).incl m w) y).symm.trans (EndSystem.EndBundle.ev_base (B := B) w y)

include hf hn hD in
/-- **`f D - D f` gains one level.** -/
theorem raises_comm {χ : ScOperator (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))} {χ' : ScOperator (B.sp ℓ hℓ) (B.sp ℓ hℓ)}
    (hχ : ∀ m v y, EndSystem.EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (χ m v) = f y • EndSystem.EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m y v)
    (hχ' : ∀ m v y, B.ev hℓ m y (χ' m v) = f y • B.ev hℓ m y v) (m : ℕ) : Raises (B.sp ℓ hℓ) m ((χ' m).comp (D m) - (D m).comp (χ m)) := by
  refine raises_of_forall fun v => ?_
  obtain ⟨w, hw⟩ := exists_commForm (B := B) hf hn (hℓ := hℓ) (EndSystem.EndBundle.sev_mem hB v).1
  refine ⟨-w, EndSystem.EndBundle.ev_inj (B := B) fun y => ?_⟩
  by_cases hy : y ∈ W.pts
  · exact (ev_of_pt hy).trans (ev_of_pt hy).symm
  · rw [ev_incl_form, map_neg, hw y hy, _root_.sub_apply, map_sub, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hχ', hD, hD]
    simp only [hχ]
    rw [cr_smul hy ((hf y).mdifferentiableAt (by simp)) (mdiff_sev hB hℓ _ m v hy)]; abel

end Comm

/-! ## 2. The neck -/

section Neck

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **A trivialization of the bundle at the two ends of a neck.** -/
structure NeckTriv (B : W.EndBundle F) (A : X.S → F →L[ℝ] E2 →L[ℝ] F) {δ : ℕ → ℝ} (𝓔 : PairEnds W δ) (ι : Type) [Fintype ι] where
  J₀ : Bool → (ι → ℝ) → Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι
  V : Bool → ℝ × ℝ → Orbit.Tgt ι
  T : ∀ b, EndTriv B A (𝓔.x b) (𝓔.φ b) (J₀ b) (V b)

variable {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {δ : ℕ → ℝ} {𝓔 : PairEnds W δ} {ι : Type} [Fintype ι]

namespace NeckTriv

variable (𝒯 : NeckTriv B A 𝓔 ι)

/-- The trivializations are used for `s > s₀`. -/
def s₀ : ℝ := max 1 (max (𝒯.T true).s₀ (𝒯.T false).s₀)

lemma one_le : 1 ≤ 𝒯.s₀ := le_max_left _ _

lemma le_s₀ (b : Bool) : (𝒯.T b).s₀ ≤ 𝒯.s₀ := by
  cases b
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)

/-- The cut-off function of the restrictions and extensions, `0` for `s ≤ s₀ + 1` and `1` for `s ≥ s₀ + 2`. -/
def κ : ℝ → ℝ := cutAt (𝒯.s₀ + 1)

/-- A cut-off function which is `1` where `κ` does not vanish. -/
def κ₀ : ℝ → ℝ := cutAt 𝒯.s₀

lemma κ_zero {s : ℝ} (h : s ≤ 𝒯.s₀ + 1) : 𝒯.κ s = 0 := cutAt_zero h
lemma κ_one {s : ℝ} (h : 𝒯.s₀ + 2 ≤ s) : 𝒯.κ s = 1 := cutAt_one (by linarith)
lemma κ₀_zero {s : ℝ} (h : s ≤ 𝒯.s₀) : 𝒯.κ₀ s = 0 := cutAt_zero h
lemma κ₀_one {s : ℝ} (h : 𝒯.s₀ + 1 ≤ s) : 𝒯.κ₀ s = 1 := cutAt_one h
lemma isRamp_κ : IsRamp 𝒯.κ (𝒯.s₀ + 1 + 1) := isRamp_cutAt (by linarith [𝒯.one_le])
lemma isRamp_κ₀ : IsRamp 𝒯.κ₀ (𝒯.s₀ + 1) := isRamp_cutAt (by linarith [𝒯.one_le])

lemma κ_near {s : ℝ} (h : s < 𝒯.s₀ + 1) : ∀ᶠ r in 𝓝 s, 𝒯.κ r = 0 := by
  filter_upwards [gt_mem_nhds h] with r hr using 𝒯.κ_zero (le_of_lt hr)

lemma dκ_zero {s : ℝ} (h : s ≤ 𝒯.s₀ + 1) : deriv 𝒯.κ s = 0 := by
  have h1 : IsLocalMin 𝒯.κ s := Eventually.of_forall fun r => by rw [𝒯.κ_zero h]; exact Real.smoothTransition.nonneg _
  exact h1.deriv_eq_zero

lemma dκ_one {s : ℝ} (h : 𝒯.s₀ + 2 ≤ s) : deriv 𝒯.κ s = 0 := by
  have h1 : IsLocalMax 𝒯.κ s := Eventually.of_forall fun r => by rw [𝒯.κ_one h]; exact Real.smoothTransition.le_one _
  exact h1.deriv_eq_zero

/-- **The operator `L₀` of the neck is given by `linAt`** for `s > s₀`, and it is local. -/
def IsLocal {ℓ : ℕ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (L₀ : ScOperator (pairSc (ℓ + 1) δ h0 hmono (Option ι)) (pairSc ℓ δ h0 hmono (Option ι))) : Prop :=
  ∀ m (hk : 2 ≤ ℓ + 1 + m) (hk' : 2 ≤ ℓ + m) k f g, IsRep hk k f → IsRep hk' (L₀ m k) g → ∀ b (y : ℝ × ℝ), 0 < y.1 →
    (f b =ᶠ[𝓝 y] (fun _ => 0) → g b y = 0) ∧ (𝒯.s₀ < y.1 → g b y = sgn b • SFT.Orbit.linAt (𝒯.J₀ b) (𝒯.V b) (f b) y)

end NeckTriv

/-- `linAt` and a cut-off function of `s`. -/
lemma linAt_cut (J : (ι → ℝ) → Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι) (V : ℝ × ℝ → Orbit.Tgt ι) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) {z : ℝ × ℝ → Orbit.Tgt ι} {y : ℝ × ℝ} (hz : DifferentiableAt ℝ z y) :
    SFT.Orbit.linAt J V (fun q => κ q.1 • z q) y = κ y.1 • SFT.Orbit.linAt J V z y + (1 / 2 * deriv κ y.1) • z y := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => κ q.1) (deriv κ y.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) y := by
    have := (hκ.differentiable (by simp) y.1).hasDerivAt.hasFDerivAt.comp y (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [mul_comm]
  have h2 : ∀ v, fderiv ℝ (fun q => κ q.1 • z q) y v = κ y.1 • fderiv ℝ z y v + (deriv κ y.1 * v.1) • z y := fun v => by
    rw [(h1.fun_smul hz.hasFDerivAt).fderiv]; simp [mul_comm]
  simp only [SFT.Orbit.linAt, h2, Prod.smul_snd, map_smul, mul_one, mul_zero, zero_smul, add_zero, _root_.smul_apply]
  module

variable (hB : B.IsMatched) (𝒯 : NeckTriv B A 𝓔 ι) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The restrictions to the neck and the extensions by zero**, on the sections and on the forms. -/
structure NeckMaps where
  ρ : ScOperator (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (pairSc (ℓ + 1) δ h0 hmono (Option ι))
  ρ' : ScOperator (B.sp ℓ hℓ) (pairSc ℓ δ h0 hmono (Option ι))
  η : ScOperator (pairSc (ℓ + 1) δ h0 hmono (Option ι)) (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))
  η' : ScOperator (pairSc ℓ δ h0 hmono (Option ι)) (B.sp ℓ hℓ)
  η₀ : ScOperator (pairSc ℓ δ h0 hmono (Option ι)) (B.sp ℓ hℓ)
  ρ_spec : ∀ m (hk : 2 ≤ ℓ + 1 + m) v, ∃ f, IsRep hk (ρ m v) f ∧ ∀ b (y : ℝ × ℝ), 0 < y.1 →
    f b y = 𝒯.κ y.1 • (𝒯.T b).L (X.polar (𝓔.φ b) y) (EndSystem.EndBundle.sev hB _ m (X.polar (𝓔.φ b) y) v)
  ρ'_spec : ∀ m (hk : 2 ≤ ℓ + m) v, ∃ f, IsRep hk (ρ' m v) f ∧ ∀ b (y : ℝ × ℝ), 0 < y.1 →
    f b y = (sgn b * 𝒯.κ y.1) • (𝒯.T b).L (X.polar (𝓔.φ b) y) (B.ev hℓ m (X.polar (𝓔.φ b) y) v (X.ds (𝓔.φ b) (X.polar (𝓔.φ b) y)))
  η_spec : ∀ m (hk : 2 ≤ ℓ + 1 + m) x f, IsRep hk x f →
    (∀ b (y : ℝ × ℝ), 0 < y.1 → EndSystem.EndBundle.sev hB _ m (X.polar (𝓔.φ b) y) (η m x) = 𝒯.κ y.1 • (𝒯.T b).L' (X.polar (𝓔.φ b) y) (f b y)) ∧
      ∀ y ∉ W.pts, 𝓔.Off y → EndSystem.EndBundle.sev hB _ m y (η m x) = 0
  η'_spec : ∀ m (hk : 2 ≤ ℓ + m) x f, IsRep hk x f →
    (∀ b (y : ℝ × ℝ), 0 < y.1 → B.ev hℓ m (X.polar (𝓔.φ b) y) (η' m x) (X.ds (𝓔.φ b) (X.polar (𝓔.φ b) y)) = (sgn b * 𝒯.κ y.1) • (𝒯.T b).L' (X.polar (𝓔.φ b) y) (f b y)) ∧
      ∀ y ∉ W.pts, 𝓔.Off y → B.ev hℓ m y (η' m x) = 0
  η₀_spec : ∀ m (hk : 2 ≤ ℓ + m) x f, IsRep hk x f →
    (∀ b (y : ℝ × ℝ), 0 < y.1 → B.ev hℓ m (X.polar (𝓔.φ b) y) (η₀ m x) (X.ds (𝓔.φ b) (X.polar (𝓔.φ b) y)) = (sgn b * 𝒯.κ₀ y.1) • (𝒯.T b).L' (X.polar (𝓔.φ b) y) (f b y)) ∧
      ∀ y ∉ W.pts, 𝓔.Off y → B.ev hℓ m y (η₀ m x) = 0

theorem nonempty_neckMaps (hΓ : ∀ x ∈ W.pts, x ∈ W.Γ) : Nonempty (NeckMaps hB 𝒯 hℓ h0 hmono) := by
  have hP₀ : ∀ b (p : ℝ × ℝ), 0 < p.1 → 𝒯.κ₀ p.1 ≠ 0 → ∀ u, B.P (X.polar (𝓔.φ b) p) ((𝒯.T b).L' (X.polar (𝓔.φ b) p) u) = (𝒯.T b).L' (X.polar (𝓔.φ b) p) u := fun b p _ hk u =>
    (𝒯.T b).P_L' (𝓔.disk b) ((𝒯.le_s₀ b).trans_lt (not_le.1 fun h => hk (𝒯.κ₀_zero h))) u
  have hP : ∀ b (p : ℝ × ℝ), 0 < p.1 → 𝒯.κ p.1 ≠ 0 → ∀ u, B.P (X.polar (𝓔.φ b) p) ((𝒯.T b).L' (X.polar (𝓔.φ b) p) u) = (𝒯.T b).L' (X.polar (𝓔.φ b) p) u := fun b p _ hk u =>
    (𝒯.T b).P_L' (𝓔.disk b) ((𝒯.le_s₀ b).trans_lt ((lt_add_one _).trans (not_le.1 fun h => hk (𝒯.κ_zero h)))) u
  have hc : ∀ b, W.IsCoeff (𝒯.T b).L := fun b => (𝒯.T b).coeff_L
  have hc' : ∀ b, W.IsCoeff (𝒯.T b).L' := fun b => (𝒯.T b).coeff_L'
  have h1 : ∀ s ≤ 1, 𝒯.κ s = 0 := fun s hs => 𝒯.κ_zero (by linarith [𝒯.one_le])
  have h1' : ∀ s ≤ 1, 𝒯.κ₀ s = 0 := fun s hs => 𝒯.κ₀_zero (by linarith [𝒯.one_le])
  obtain ⟨ρ, a1⟩ := exists_secRho hB hΓ 𝓔 (hℓ.trans (Nat.le_succ ℓ)) h0 hmono 𝒯.isRamp_κ hc
  obtain ⟨ρ', a2⟩ := exists_formRho (B := B) 𝓔 hℓ h0 hmono 𝒯.isRamp_κ hc
  obtain ⟨η, a3⟩ := exists_secEta hB 𝓔 (hℓ.trans (Nat.le_succ ℓ)) h0 hmono 𝒯.isRamp_κ hc' hP h1
  obtain ⟨η', a4⟩ := exists_formEta (B := B) 𝓔 hℓ h0 hmono 𝒯.isRamp_κ hc' hP h1
  obtain ⟨η₀, a5⟩ := exists_formEta (B := B) 𝓔 hℓ h0 hmono 𝒯.isRamp_κ₀ hc' hP₀ h1'
  exact ⟨⟨ρ, ρ', η, η', η₀, a1, a2, a3, a4, a5⟩⟩

end Neck

end SFT
