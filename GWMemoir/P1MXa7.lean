import GWMemoir.P1MXa6
import GWMemoir.P1CCa4

/-!
# The neck data and the parameters at a point where one neck of a corner chart is glued

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, Lemmas 3.14–3.17
(transitions between the charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal objects).

Over a point with `a₁ ≠ 0`, `a₂ = 0` the first two spheres of the chain `A – B – C` are glued to
one sphere with the coordinate `y` of `A`; the marked point `z_k` lies at `y = c₁`, `c₁ = c(a₁)`, and the
nodal point of `C` at `y = 0`.  A one-node chart with the ghost sphere `C` has the same form with
`c₁ = 1`.  So the changes of coordinates between two such charts, of either kind, are the maps
`D_A`, `D_B`, `D_C` of `GWMemoir.P1CCa2` near `(c₁, c₂) = (c₁°, 0)` with the number `c₁` as a free
parameter:

* source or target a corner chart: `c₁ = c(a₁)`;
* source or target a one-node chart: `c₁ = 1`.

## Main results

* **`p1mx_nk`**: the neck data at the node `B ∼ C` near `a₂ = 0`, `c₁ = c₁°`, `A₀ ≠ 0`,
  `A₀ + B₀c₁° ≠ 0`; **`p1mx_nk_coef`**: the coefficients `P1mxCoef` with these values;
* **`p1mx_domB`**, **`p1mx_domC`**: the domain maps of the coefficients are `D_B` and `D_C`;
* **`p1mx_param`**: the parameter map near `(c₁°, 0, w₀°, w₁°)`: `D_A(1) = 1/w₀`, `D_A(i) = 1/w₁`;
  smooth, with the conditions `p1mxSol`.
-/

open Set Filter Topology Polyfold Metric
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The data of the neck -/

section Data

variable (m k : ℂ)

/-- The open set of parameters `(a₂, (c₁, A, B))`. -/
def p1mxU : Set (ℂ × p1ccPar) := {q | p1ccOk m k q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2}

/-- `κ₁ = c₁c₂S`. -/
def p1mxK1 (q : ℂ × p1ccPar) : ℂ :=
  q.2.1 * sdnl_cZ q.1 * p1ccS m k q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2

/-- `κ₂ = Bc₁/A`. -/
def p1mxK2 (q : ℂ × p1ccPar) : ℂ := q.2.2.2 * q.2.1 / q.2.2.1

/-- `Q₊ = (A + Bc₁)/(AU)`. -/
def p1mxQp (q : ℂ × p1ccPar) : ℂ :=
  (q.2.2.1 + q.2.2.2 * q.2.1) / (q.2.2.1 * p1ccU m k q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2)

/-- `Q₋ = A/E`. -/
def p1mxQm (q : ℂ × p1ccPar) : ℂ := q.2.2.1 / p1ccE k q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2

variable {m k}

/-- `Q₊Q₋c₂ = c₂^{new}`. -/
lemma p1mx_Q {q : ℂ × p1ccPar} (h : q ∈ p1mxU m k) :
    p1mxQp m k q * p1mxQm k q * sdnl_cZ q.1 =
      p1ccC2 m k q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2 := by
  have := p1ccOk.A_ne h; have := p1ccOk.F_ne h; have := p1ccOk.E_ne h; have := p1ccOk.U_ne h
  rw [p1mxQp, p1mxQm, p1ccC2]; field_simp

/-- The coordinate functions are smooth. -/
lemma p1mx_coord_smooth :
    ContDiff ℝ ∞ (fun q : ℂ × p1ccPar => q.2.1) ∧
      ContDiff ℝ ∞ (fun q : ℂ × p1ccPar => sdnl_cZ q.1) ∧
      ContDiff ℝ ∞ (fun q : ℂ × p1ccPar => q.2.2.1) ∧
      ContDiff ℝ ∞ (fun q : ℂ × p1ccPar => q.2.2.2) :=
  ⟨contDiff_fst.comp contDiff_snd, sdnl_contDiff_cZ.comp contDiff_fst,
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd),
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)⟩

variable (m k)

lemma p1mx_E_smooth : ContDiff ℝ ∞ (fun q : ℂ × p1ccPar =>
    p1ccE k q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := p1mx_coord_smooth
  exact h3.add ((contDiff_const.mul h4).mul (h1.mul h2))

lemma p1mx_S_smoothAt {q : ℂ × p1ccPar} (h : p1ccE k q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℂ × p1ccPar =>
      p1ccS m k q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2) q := by
  obtain ⟨h1, h2, h3, h4⟩ := p1mx_coord_smooth
  exact p1cc_div (contDiffAt_const.mul h4.contDiffAt) (p1mx_E_smooth k).contDiffAt h

lemma p1mx_U_smoothAt {q : ℂ × p1ccPar} (h : p1ccE k q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℂ × p1ccPar =>
      p1ccU m k q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2) q := by
  obtain ⟨h1, h2, h3, h4⟩ := p1mx_coord_smooth
  exact contDiffAt_const.add (((h1.mul (h2.pow 2)).contDiffAt).mul (p1mx_S_smoothAt m k h))

/-- **The set of parameters is open.** -/
theorem p1mx_isOpen_U : IsOpen (p1mxU m k) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  obtain ⟨h1, h2, h3, h4⟩ := p1mx_coord_smooth
  have hU := (p1mx_U_smoothAt m k (p1ccOk.E_ne hq)).continuousAt
  have hE := (p1mx_E_smooth k).continuous.continuousAt (x := q)
  have hF : ContinuousAt (fun q : ℂ × p1ccPar => q.2.2.1 + q.2.2.2 * q.2.1) q :=
    (h3.add (h4.mul h1)).continuous.continuousAt
  have hX : ContinuousAt (fun q : ℂ × p1ccPar => q.2.2.1 -
      (p1ccU m k q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2 - 1) * (q.2.2.2 * q.2.1)) q :=
    h3.continuous.continuousAt.sub ((hU.sub continuousAt_const).mul
      (h4.mul h1).continuous.continuousAt)
  filter_upwards [h3.continuous.continuousAt.eventually_ne (p1ccOk.A_ne hq),
    hE.eventually_ne (p1ccOk.E_ne hq), hU.eventually_ne (p1ccOk.U_ne hq),
    hF.eventually_ne (p1ccOk.F_ne hq), hX.eventually_ne (p1ccOk.X_ne hq)] with x a b c d e
  exact ⟨a, b, c, d, e⟩

/-- Over `c₂ = 0` the conditions are `A ≠ 0`, `A + Bc₁ ≠ 0`. -/
lemma p1mxOk_zero {c1 A B : ℂ} (hA : A ≠ 0) (hF : A + B * c1 ≠ 0) : p1ccOk m k c1 0 A B :=
  ⟨hA, by rw [p1ccE_zero (by simp)]; exact hA, by rw [p1ccU_zero (by simp)]; exact one_ne_zero,
    hF, by rw [p1ccU_zero (by simp)]; simpa using hA⟩

lemma p1mx_mem_U_zero {c1 A B : ℂ} (hA : A ≠ 0) (hF : A + B * c1 ≠ 0) :
    ((0 : ℂ), (c1, A, B)) ∈ p1mxU m k := by
  change p1ccOk m k c1 (sdnl_cZ 0) A B
  rw [sdnl_cZ_zero]; exact p1mxOk_zero m k hA hF

/-- **The data of the neck at `B ∼ C`** near `a₂ = 0`, `(c₁, A, B) = (c₁°, A₀, B₀)`. -/
theorem p1mx_nk {c1 A B : ℂ} (hA : A ≠ 0) (hF : A + B * c1 ≠ 0) :
    p1ccNk (p1mxU m k) (c1, A, B) (p1mxK1 m k) p1mxK2 (p1mxQp m k) (p1mxQm k) := by
  obtain ⟨h1, h2, h3, h4⟩ := p1mx_coord_smooth
  refine ⟨p1mx_isOpen_U m k, p1mx_mem_U_zero m k hA hF, fun q hq => ?_, fun q hq => ?_,
    fun q hq => ?_, fun q hq => ?_, ?_, fun v _ => ?_, fun v hv => ?_⟩
  · exact ((h1.mul h2).contDiffAt.mul (p1mx_S_smoothAt m k (p1ccOk.E_ne hq))).contDiffWithinAt
  · exact (p1cc_div (h4.mul h1).contDiffAt h3.contDiffAt (p1ccOk.A_ne hq)).contDiffWithinAt
  · exact (p1cc_div (h3.add (h4.mul h1)).contDiffAt
      (h3.contDiffAt.mul (p1mx_U_smoothAt m k (p1ccOk.E_ne hq)))
      (mul_ne_zero (p1ccOk.A_ne hq) (p1ccOk.U_ne hq))).contDiffWithinAt
  · exact (p1cc_div h3.contDiffAt (p1mx_E_smooth k).contDiffAt (p1ccOk.E_ne hq)).contDiffWithinAt
  · have hq := p1mx_mem_U_zero m k hA hF
    exact div_ne_zero (p1ccOk.F_ne hq) (mul_ne_zero (p1ccOk.A_ne hq) (p1ccOk.U_ne hq))
  · simp [p1mxK1, sdnl_cZ_zero]
  · have hA' := p1ccOk.A_ne hv
    simp only at hA'
    simp only [p1mxQm, sdnl_cZ_zero]
    rw [p1ccE_zero (by simp), div_self hA']

/-- **The coefficients of the neck theorem from neck data**: near the base point they have the
given values. -/
theorem p1mx_coef_of_nk {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {U : Set (ℂ × W)} {v₀ : W} {k1 k2 Qp Qm : ℂ × W → ℂ}
    (N : p1ccNk U v₀ k1 k2 Qp Qm) :
    ∃ (K1 K2 Dp Dm : ℂ × W → ℂ) (M r : ℝ), 0 < r ∧ ball ((0 : ℂ), v₀) r ⊆ U ∧
      P1mxCoef v₀ (p1ccB Qp Qm) K1 K2 Dp Dm M (ball v₀ r) ∧
      ∀ p ∈ ball ((0 : ℂ), v₀) r, K1 p = k1 p ∧ K2 p = k2 p ∧
        Complex.exp (-2 * Real.pi * Dp p) = Qp p ∧ Complex.exp (2 * Real.pi * Dm p) = Qm p ∧
        (Qp p * Qm p, p.1) ∈ p1pmW := by
  obtain ⟨K1, K2, Dp, Dm, hK1, hK2, hDp, hDm, M, hM, r, hr, hrU, hval, hall⟩ := p1cc_hyp N
  refine ⟨K1, K2, Dp, Dm, M, r, hr, hrU, ⟨hK1, hK2, hDp, hDm, hM,
    ⟨closedBall v₀ r, isCompact_closedBall v₀ r, ball_subset_closedBall⟩, mem_ball_self hr,
    fun h hh => ?_⟩, hval⟩
  obtain ⟨ε, hε, -, H⟩ := hall (ball v₀ r) isOpen_ball Subset.rfl h hh
  exact ⟨ε, hε, p1ttHyp.of_p1ncLfHyp H⟩

variable {m k}

/-- **The domain map of the first sphere is `D_B`.** -/
theorem p1mx_domB {q : ℂ × p1ccPar} (h : q ∈ p1mxU m k) {K1 K2 Dp : ℂ × p1ccPar → ℂ}
    (e1 : K1 q = p1mxK1 m k q) (e2 : K2 q = p1mxK2 q)
    (e3 : Complex.exp (-2 * Real.pi * Dp q) = p1mxQp m k q) (hq : q ∈ p1ttLa K1 K2) {w : ℂ}
    (hw : q.2.2.1 + q.2.2.2 * q.2.1 * w ≠ 0) :
    p1Mob (p1ttCf K1 K2 Dp q) (nodeU_chart.symm w) =
      nodeU_chart.symm (p1ccDB m k q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2 w) := by
  have hA := p1ccOk.A_ne h
  have hU := p1ccOk.U_ne h
  have e : 1 + K2 q * w = (q.2.2.1 + q.2.2.2 * q.2.1 * w) / q.2.2.1 := by
    rw [e2, p1mxK2]; field_simp
  rw [p1tt_cf_chi hq (by rw [e]; exact div_ne_zero hw hA), e, e3, e1]
  congr 1
  rw [p1mxQp, p1mxK1, p1ccDB]
  generalize p1ccU m k q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2 = Y at hU ⊢
  generalize p1ccS m k q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2 = Z
  generalize q.2.2.1 + q.2.2.2 * q.2.1 * w = X at hw ⊢
  field_simp

/-- **The domain map of the ghost sphere is `D_C`.** -/
theorem p1mx_domC {q : ℂ × p1ccPar} (h : q ∈ p1mxU m k) {K1 K2 Dm : ℂ × p1ccPar → ℂ}
    (e1 : K1 q = p1mxK1 m k q) (e2 : K2 q = p1mxK2 q)
    (e3 : Complex.exp (2 * Real.pi * Dm q) = p1mxQm k q) (hq : q ∈ p1ttLa K1 K2) {t : ℂ}
    (ht : 1 + q.2.1 * sdnl_cZ q.1 * p1ccS m k q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2 * t ≠ 0) :
    p1Mob (p1ttCg K1 K2 Dm q) (nodeU_chart.symm t) =
      nodeU_chart.symm (p1ccDC m k q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2 t) := by
  have hA := p1ccOk.A_ne h
  have hE := p1ccOk.E_ne h
  have e : 1 + K1 q * t = 1 + q.2.1 * sdnl_cZ q.1 *
      p1ccS m k q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2 * t := by rw [e1, p1mxK1]
  rw [p1tt_cg_chi hq (by rw [e]; exact ht), e, e3, e2]
  congr 1
  rw [p1mxQm, p1mxK2, p1ccDC]
  generalize 1 + q.2.1 * sdnl_cZ q.1 *
      p1ccS m k q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2 * t = X at ht ⊢
  generalize p1ccE k q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2 = Y at hE ⊢
  field_simp

end Data

/-! ## 2. The parameters -/

section Par

local notation "mI" => Complex.I
local notation "kI" => (1 - Complex.I)

/-- `p = c₁c₂` at `(c₁, a₂, w₀, w₁)`. -/
def p1mxP (z : ℂ × ℂ × ℂ × ℂ) : ℂ := z.1 * sdnl_cZ z.2.1

lemma p1mxP_contDiff : ContDiff ℝ ∞ p1mxP :=
  contDiff_fst.mul (sdnl_contDiff_cZ.comp (contDiff_fst.comp contDiff_snd))

/-- `(A₀′, B₀′)`, the parameters of the inverse map over `c₂ = 0`. -/
def p1mxAB' (w₀ w₁ : ℂ) : ℂ × ℂ :=
  ((1 - mI) / (mI * (w₁ - w₀)), 1 - w₀ * ((1 - mI) / (mI * (w₁ - w₀))))

/-- **The parameters `A′, B′` of the inverse map**, near `(c₁°, 0, w₀°, w₁°)` with `w₀° ≠ w₁°`. -/
theorem p1mx_inv_par (c₁ : ℂ) {w₀ w₁ : ℂ} (hw : w₀ ≠ w₁) :
    ∃ A' B' : ℂ × ℂ × ℂ × ℂ → ℂ, p1ccSm A' (c₁, 0, w₀, w₁) ∧
      p1ccSm B' (c₁, 0, w₀, w₁) ∧ A' (c₁, 0, w₀, w₁) = (p1mxAB' w₀ w₁).1 ∧
      B' (c₁, 0, w₀, w₁) = (p1mxAB' w₀ w₁).2 ∧
      ∀ᶠ z in 𝓝 (c₁, (0 : ℂ), w₀, w₁),
        z.2.2.1 * (A' z - p1mxP z ^ 2 * p1ccS mI kI (z.1) (sdnl_cZ z.2.1) (A' z) (B' z)) =
            1 - B' z ∧
          z.2.2.2 * (mI * A' z -
            p1mxP z ^ 2 * p1ccS mI kI (z.1) (sdnl_cZ z.2.1) (A' z) (B' z)) =
            1 - mI * B' z := by
  set x : ℂ × ℂ × ℂ × ℂ := (c₁, 0, w₀, w₁) with hx
  have hI := Complex.I_ne_zero
  have hk : (1 - mI : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
  have s0 : p1ccSm (fun z : ℂ × ℂ × ℂ × ℂ => z.2.2.1) x :=
    .of_contDiff (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have s1 : p1ccSm (fun z : ℂ × ℂ × ℂ × ℂ => z.2.2.2) x :=
    .of_contDiff (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have sp : p1ccSm p1mxP x := .of_contDiff p1mxP_contDiff
  have cI : p1ccSm (fun _ : ℂ × ℂ × ℂ × ℂ => mI) x := .const _
  have ck : p1ccSm (fun _ : ℂ × ℂ × ℂ × ℂ => (1 - mI : ℂ)) x := .const _
  have hp0 : p1mxP x = 0 := by simp [p1mxP, hx, sdnl_cZ_zero]
  have sD : p1ccSm (fun z : ℂ × ℂ × ℂ × ℂ => mI * (z.2.2.2 - z.2.2.1)) x :=
    cI.mul (s1.sub s0)
  have hD : mI * (w₁ - w₀) ≠ 0 := mul_ne_zero hI (sub_ne_zero.2 hw.symm)
  let A0 : ℂ × ℂ × ℂ × ℂ → ℂ := fun z => (1 - mI) / (mI * (z.2.2.2 - z.2.2.1))
  let A1 : ℂ × ℂ × ℂ × ℂ → ℂ := fun z => (z.2.2.2 - mI * z.2.2.1) / (mI * (z.2.2.2 - z.2.2.1))
  let B0 : ℂ × ℂ × ℂ × ℂ → ℂ := fun z => 1 - z.2.2.1 * A0 z
  let B1 : ℂ × ℂ × ℂ × ℂ → ℂ := fun z => z.2.2.1 - z.2.2.1 * A1 z
  have hA0 : p1ccSm A0 x := ck.div sD hD
  have hA1 : p1ccSm A1 x := (s1.sub (cI.mul s0)).div sD hD
  have hB0 : p1ccSm B0 x := (p1ccSm.const 1).sub (s0.mul hA0)
  have hB1 : p1ccSm B1 x := s0.sub (s0.mul hA1)
  have hA0x : A0 x ≠ 0 := div_ne_zero hk hD
  obtain ⟨e, he, hex, hq⟩ := p1cc_quad_root
    (qa := fun z => A1 z + kI * p1mxP z * B1 z)
    (qb := fun z => A0 z + kI * p1mxP z * B0 z - mI * p1mxP z ^ 2 * B1 z)
    (qc := fun z => -(mI * p1mxP z ^ 2 * B0 z)) (x := x)
    (hA1.add ((ck.mul sp).mul hB1))
    ((hA0.add ((ck.mul sp).mul hB0)).sub ((cI.mul sp.sq).mul hB1))
    ((cI.mul sp.sq).mul hB0).neg
    (by simpa [hp0] using hA0x) (by simp [hp0])
  have hA' : p1ccSm (fun z => A0 z + A1 z * e z) x := hA0.add (hA1.mul he)
  have hB' : p1ccSm (fun z => B0 z + B1 z * e z) x := hB0.add (hB1.mul he)
  have hE : p1ccSm (fun z => p1ccE kI (z.1) (sdnl_cZ z.2.1)
      (A0 z + A1 z * e z) (B0 z + B1 z * e z)) x :=
    hA'.add ((ck.mul hB').mul sp)
  have hEx : p1ccE kI (x.1) (sdnl_cZ x.2.1) (A0 x + A1 x * e x)
      (B0 x + B1 x * e x) ≠ 0 := by
    rw [p1ccE_zero hp0, hex]; simpa using hA0x
  refine ⟨_, _, hA', hB',
    by change A0 x + A1 x * e x = A0 x; rw [hex, mul_zero, add_zero],
    by change B0 x + B1 x * e x = B0 x; rw [hex, mul_zero, add_zero], ?_⟩
  filter_upwards [hq, hE.cont.eventually_ne hEx, sD.cont.eventually_ne hD]
    with z hz hEz hDz
  have hS : p1mxP z ^ 2 * p1ccS mI kI (z.1) (sdnl_cZ z.2.1) (A0 z + A1 z * e z)
      (B0 z + B1 z * e z) = e z := by
    rw [p1ccS, ← mul_div_assoc, div_eq_iff hEz, p1ccE,
      show z.1 * sdnl_cZ z.2.1 = p1mxP z from rfl]
    linear_combination -hz
  have h0 : A0 z * (mI * (z.2.2.2 - z.2.2.1)) = 1 - mI := div_mul_cancel₀ _ hDz
  have h1 : A1 z * (mI * (z.2.2.2 - z.2.2.1)) = z.2.2.2 - mI * z.2.2.1 := div_mul_cancel₀ _ hDz
  rw [hS]
  constructor
  · change z.2.2.1 * (A0 z + A1 z * e z - e z) = 1 - (1 - z.2.2.1 * A0 z +
      (z.2.2.1 - z.2.2.1 * A1 z) * e z)
    ring
  · change z.2.2.2 * (mI * (A0 z + A1 z * e z) - e z) = 1 - mI * (1 - z.2.2.1 * A0 z +
      (z.2.2.1 - z.2.2.1 * A1 z) * e z)
    linear_combination h0 + e z * h1

/-- **The conditions on the parameters** `q = (a₂^{new}, (c₁^{new}, A, B))` over the source point
`z = (c₁, a₂, w₀, w₁)`: the maps with the parameters `q` go from the target sphere to the source
sphere, the source has the parameters `c₁`, `c(a₂)`, and `D_A` has the values `1/w₀`, `1/w₁` at
`1`, `i`. -/
structure p1mxSol (z : ℂ × ℂ × ℂ × ℂ) (q : ℂ × p1ccPar) : Prop where
  mem : q ∈ p1mxU mI kI
  b2 : p1ccB (p1mxQp mI kI) (p1mxQm kI) q = z.2.1
  c1 : p1ccC1 mI kI q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2 = z.1
  c2 : p1ccC2 mI kI q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2 = sdnl_cZ z.2.1
  zero2 : z.2.1 = 0 ↔ q.1 = 0
  pt0 : q.2.2.1 + q.2.2.2 = z.2.2.1 * (1 + (q.2.1 * sdnl_cZ q.1) ^ 2 *
    p1ccS mI kI q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2)
  pt1 : q.2.2.1 + mI * q.2.2.2 = z.2.2.2 * (mI + (q.2.1 * sdnl_cZ q.1) ^ 2 *
    p1ccS mI kI q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2)

/-- `(A₀, B₀)` is the inverse of `(A₀′, B₀′)`. -/
lemma p1mxAB'_inv {w₀ w₁ : ℂ} (hw : w₀ ≠ w₁) :
    (1 / (p1mxAB' w₀ w₁).1, -(p1mxAB' w₀ w₁).2 / (p1mxAB' w₀ w₁).1) = p1ccAB w₀ w₁ := by
  have hk := p1cc_kI_ne
  have hI := Complex.I_ne_zero
  have hs : w₁ - w₀ ≠ 0 := sub_ne_zero.2 hw.symm
  refine p1ccAB_unique ?_ ?_ <;> simp only [p1mxAB'] <;> field_simp <;>
    linear_combination (0 : ℂ) * Complex.I_sq

/-- The new `c₁` over `c₂ = 0`. -/
def p1mxC1 (c₁ w₀ w₁ : ℂ) : ℂ := c₁ / ((p1mxAB' w₀ w₁).1 + (p1mxAB' w₀ w₁).2 * c₁)

/-- **The parameter map of the transition** near `(c₁°, 0, w₀°, w₁°)`, `w₀° ≠ w₁°`, when the point
`y = c₁°` of the source sphere does not go to `∞`. -/
theorem p1mx_param {c₁ w₀ w₁ : ℂ} (hw : w₀ ≠ w₁)
    (hF : (p1mxAB' w₀ w₁).1 + (p1mxAB' w₀ w₁).2 * c₁ ≠ 0) :
    ∃ P : ℂ × ℂ × ℂ × ℂ → ℂ × p1ccPar,
      P (c₁, 0, w₀, w₁) = (0, p1mxC1 c₁ w₀ w₁, p1ccAB w₀ w₁) ∧
      ∃ N : Set (ℂ × ℂ × ℂ × ℂ), IsOpen N ∧ (c₁, 0, w₀, w₁) ∈ N ∧ ContDiffOn ℝ ∞ P N ∧
        ∀ z ∈ N, p1mxSol z (P z) := by
  obtain ⟨A', B', hA', hB', hAx, hBx, hev⟩ := p1mx_inv_par c₁ hw
  set x : ℂ × ℂ × ℂ × ℂ := (c₁, 0, w₀, w₁) with hx
  have hA0 : A' x ≠ 0 := by
    rw [hAx]
    exact div_ne_zero p1cc_kI_ne (mul_ne_zero Complex.I_ne_zero (sub_ne_zero.2 hw.symm))
  rw [← hAx, ← hBx] at hF
  -- the source parameters with `A′`, `B′`
  let j : ℂ × ℂ × ℂ × ℂ → ℂ × p1ccPar := fun z => (z.2.1, z.1, A' z, B' z)
  have hj : p1ccSm j x := (p1ccSm.of_contDiff (contDiff_fst.comp contDiff_snd)).prodMk
    ((p1ccSm.of_contDiff contDiff_fst).prodMk (hA'.prodMk hB'))
  have N2 := p1mx_nk mI kI hA0 hF
  let b2 : ℂ × ℂ × ℂ × ℂ → ℂ := fun z => p1ccB (p1mxQp mI kI) (p1mxQm kI) (j z)
  have hW2 := N2.eventually_W
  have hb2 : p1ccSm b2 x := p1ccSm.comp (f := j) hW2.self_of_nhds.2.2 hj
  have hokx : p1ccOk mI kI c₁ (sdnl_cZ 0) (A' x) (B' x) := hW2.self_of_nhds.1
  let d1 : ℂ × ℂ × ℂ × ℂ → ℂ := fun z => p1ccC1 mI kI z.1 (sdnl_cZ z.2.1) (A' z) (B' z)
  have hd1 : p1ccSm d1 x := by
    have hG : p1ccSm (fun q : ℂ × p1ccPar =>
        p1ccC1 mI kI q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2) (j x) := by
      obtain ⟨h1, h2, h3, h4⟩ := p1mx_coord_smooth
      filter_upwards [(p1mx_isOpen_U mI kI).mem_nhds (show j x ∈ p1mxU mI kI from hokx)] with q hq
      exact (p1cc_div (p1mx_U_smoothAt mI kI (p1ccOk.E_ne hq)) (h3.add (h4.mul h1)).contDiffAt
        (p1ccOk.F_ne hq)).mul h1.contDiffAt
    exact p1ccSm.comp (f := j) hG hj
  have hinv : p1ccSm (fun z => 1 / A' z) x := (p1ccSm.const 1).div hA' hA0
  have hBA : p1ccSm (fun z => -B' z / A' z) x := hB'.neg.div hA' hA0
  let P : ℂ × ℂ × ℂ × ℂ → ℂ × p1ccPar := fun z => (b2 z, d1 z, 1 / A' z, -B' z / A' z)
  have hP : p1ccSm P x := hb2.prodMk (hd1.prodMk (hinv.prodMk hBA))
  have hb2x : b2 x = 0 := p1ccB_zero _ _ _
  have hPx0 : P x = (0, d1 x, 1 / A' x, -B' x / A' x) := by
    change (b2 x, _, _, _) = _
    rw [hb2x]
  -- the new data near the new centre
  have hoki := hokx.inv
  have N2' := p1mx_nk mI kI (c1 := d1 x) (one_div_ne_zero hA0) (B := -B' x / A' x) hoki.F_ne
  have hP2 : ∀ᶠ z in 𝓝 x, P z ∈ p1mxU mI kI ∧
      (p1mxQp mI kI (P z) * p1mxQm kI (P z), (P z).1) ∈ p1pmW := by
    have h := N2'.eventually_W
    rw [← hPx0] at h
    exact (hP.cont.eventually h).mono fun z hz => ⟨hz.1, hz.2.1⟩
  have hsol : ∀ᶠ z in 𝓝 x, p1mxSol z (P z) := by
    filter_upwards [hev, hP2, hj.cont.eventually hW2] with z hz h2 h4
    have hok : p1ccOk mI kI z.1 (sdnl_cZ z.2.1) (A' z) (B' z) := h4.1
    have hA := hok.A_ne
    have e2 : sdnl_cZ (b2 z) = p1ccC2 mI kI z.1 (sdnl_cZ z.2.1) (A' z) (B' z) := by
      change sdnl_cZ (p1pm _ _) = _
      rw [p1pm_cZ h4.2.1.1]; exact p1mx_Q h4.1
    obtain ⟨i1, i2⟩ := p1cc_invol hok
    have hE := p1cc_e_new hok
    have hc1 : p1ccC1 mI kI (d1 z) (sdnl_cZ (b2 z)) (1 / A' z) (-B' z / A' z) = z.1 := by
      rw [e2]; exact i1
    have hc2 : p1ccC2 mI kI (d1 z) (sdnl_cZ (b2 z)) (1 / A' z) (-B' z / A' z) =
        sdnl_cZ z.2.1 := by rw [e2]; exact i2
    have hz2 : sdnl_cZ (b2 z) =
        (p1mxQp mI kI (j z) * p1mxQm kI (j z)) * sdnl_cZ z.2.1 := p1pm_cZ h4.2.1.1
    refine ⟨h2.1, ?_, hc1, hc2, ?_, ?_, ?_⟩
    · exact (p1pm_eq_iff h2.2.1).2 ((p1mx_Q h2.1).trans hc2).symm
    · change z.2.1 = 0 ↔ b2 z = 0
      rw [← p1pm_cZ_eq_zero (a := b2 z), hz2, mul_eq_zero, or_iff_right h4.2.1.1.1,
        p1pm_cZ_eq_zero]
    · change 1 / A' z + -B' z / A' z = z.2.2.1 * (1 + (d1 z * sdnl_cZ (b2 z)) ^ 2 *
        p1ccS mI kI (d1 z) (sdnl_cZ (b2 z)) (1 / A' z) (-B' z / A' z))
      rw [e2, hE]
      have h := hz.1
      rw [p1mxP] at h
      field_simp
      linear_combination -h
    · change 1 / A' z + mI * (-B' z / A' z) = z.2.2.2 * (mI + (d1 z * sdnl_cZ (b2 z)) ^ 2 *
        p1ccS mI kI (d1 z) (sdnl_cZ (b2 z)) (1 / A' z) (-B' z / A' z))
      rw [e2, hE]
      have h := hz.2
      rw [p1mxP] at h
      field_simp
      linear_combination -h
  obtain ⟨N, hN, hNo, hxN⟩ := _root_.eventually_nhds_iff.1 (hP.and hsol)
  refine ⟨P, ?_, N, hNo, hxN, fun z hz => (hN z hz).1.contDiffWithinAt, fun z hz => (hN z hz).2⟩
  rw [hPx0]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change p1ccC1 mI kI c₁ (sdnl_cZ 0) (A' x) (B' x) = _
    rw [p1ccC1, p1ccU_zero (by rw [sdnl_cZ_zero, mul_zero]), p1mxC1, ← hAx, ← hBx]; ring
  · change (1 / A' x, -B' x / A' x) = _
    rw [hAx, hBx]; exact p1mxAB'_inv hw

/-- **The hypotheses are satisfiable**: `c₁ = 1`, `w₀ = 1`, `w₁ = −i`; the point `1` stays fixed. -/
theorem p1mx_param_witness : (1 : ℂ) ≠ -mI ∧
    (p1mxAB' 1 (-mI)).1 + (p1mxAB' 1 (-mI)).2 * 1 ≠ 0 ∧ p1mxC1 1 1 (-mI) = 1 := by
  have h : (1 : ℂ) ≠ -mI := p1cc_param_witness.1
  have e : (p1mxAB' 1 (-mI)).1 + (p1mxAB' 1 (-mI)).2 * 1 = 1 := by simp only [p1mxAB']; ring
  exact ⟨h, by rw [e]; exact one_ne_zero, by rw [p1mxC1, e]; norm_num⟩

end Par

end GWMemoir
