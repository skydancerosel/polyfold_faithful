import GWMemoir.P1CCa2

/-!
# The parameters of the transition between two corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, Lemmas 3.14–3.17, for
the transitions between the corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near the points `a₁ = a₂ = 0`.

The map `D_A(y) = (y + e)/(A + By)`, `e = p²S`, of `GWMemoir.P1CCa2` goes from the main sphere of
the target chart to that of the source chart.  Its values at the two stabilizing points `1`, `i`
are prescribed: with `w₀ = 1/D_A(1)`, `w₁ = 1/D_A(i)`,

  `A + B = w₀(1 + e)`,  `A + iB = w₁(i + e)`.

The parameters `(a₁^{new}, a₂^{new}, A, B)` are a smooth function of the source parameters
`(a₁, a₂)` and of `(w₀, w₁)` near `(0, 0, w₀°, w₁°)` when `w₀° ≠ w₁°`.  The parameters `A′ = 1/A`,
`B′ = −B/A` of the inverse map are affine in the number `e′` of the inverse map, which solves a
quadratic equation with coefficients in `(p, w₀, w₁)`; its small root is explicit
(`p1cc_quad_root`), so no implicit function theorem is needed.

## Main results

* **`p1cc_quad_root`**: the small root of `q_a e² + q_b e + q_c = 0` is smooth where `q_c = 0`,
  `q_b ≠ 0`.
* **`p1cc_inv_par`**: the parameters `A′`, `B′` of the inverse map.
* **`p1cc_param`**: the parameter map, with `b₁ = a₁`, `b₂ = a₂` for the two neck data
  (`p1ccB`), and the equations at the two points.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 0. Functions that are smooth near a point -/

section Sm

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- `f` is smooth on a neighbourhood of `x`. -/
def p1ccSm (f : E → F) (x : E) : Prop := ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

namespace p1ccSm

variable {x : E}

lemma at_ {f : E → F} (h : p1ccSm f x) : ContDiffAt ℝ ∞ f x := h.self_of_nhds

lemma cont {f : E → F} (h : p1ccSm f x) : ContinuousAt f x := h.at_.continuousAt

lemma of_contDiff {f : E → F} (h : ContDiff ℝ ∞ f) : p1ccSm f x :=
  Eventually.of_forall fun _ => h.contDiffAt

lemma const (c : F) : p1ccSm (fun _ : E => c) x := of_contDiff contDiff_const

lemma prodMk {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F} {g : E → G}
    (hf : p1ccSm f x) (hg : p1ccSm g x) : p1ccSm (fun y => (f y, g y)) x := by
  filter_upwards [hf, hg] with y h1 h2 using h1.prodMk h2

lemma comp {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G} {f : E → F}
    (hg : p1ccSm g (f x)) (hf : p1ccSm f x) : p1ccSm (fun y => g (f y)) x := by
  filter_upwards [hf, hf.cont.eventually hg] with y h1 h2 using
    ContDiffAt.comp (g := g) (f := f) y h2 h1

variable {f g : E → ℂ}

lemma add (hf : p1ccSm f x) (hg : p1ccSm g x) : p1ccSm (fun y => f y + g y) x := by
  filter_upwards [hf, hg] with y h1 h2 using h1.add h2

lemma sub (hf : p1ccSm f x) (hg : p1ccSm g x) : p1ccSm (fun y => f y - g y) x := by
  filter_upwards [hf, hg] with y h1 h2 using h1.sub h2

lemma mul (hf : p1ccSm f x) (hg : p1ccSm g x) : p1ccSm (fun y => f y * g y) x := by
  filter_upwards [hf, hg] with y h1 h2 using h1.mul h2

lemma neg (hf : p1ccSm f x) : p1ccSm (fun y => -f y) x := by
  filter_upwards [hf] with y h1 using h1.neg

lemma sq (hf : p1ccSm f x) : p1ccSm (fun y => f y ^ 2) x := by
  filter_upwards [hf] with y h1 using h1.pow 2

lemma div (hf : p1ccSm f x) (hg : p1ccSm g x) (h : g x ≠ 0) : p1ccSm (fun y => f y / g y) x := by
  filter_upwards [hf, hg, hg.cont.eventually_ne h] with y h1 h2 h3 using p1cc_div h1 h2 h3

lemma expC (hf : p1ccSm f x) : p1ccSm (fun y => Complex.exp (f y)) x :=
  comp (g := Complex.exp) (of_contDiff (Complex.contDiff_exp (𝕜 := ℝ))) hf

lemma logC (hf : p1ccSm f x) (h : f x ∈ Complex.slitPlane) :
    p1ccSm (fun y => Complex.log (f y)) x := by
  refine comp (g := Complex.log) ?_ hf
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds h] with z hz
  exact (Complex.contDiffAt_log hz).restrict_scalars ℝ

end p1ccSm

end Sm

/-! ## 1. The small root of a quadratic equation -/

/-- **The small root** of `q_a e² + q_b e + q_c = 0` near a point where `q_c = 0`, `q_b ≠ 0`. -/
theorem p1cc_quad_root {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {qa qb qc : E → ℂ}
    {x : E} (ha : p1ccSm qa x) (hb : p1ccSm qb x) (hc : p1ccSm qc x)
    (hb0 : qb x ≠ 0) (hc0 : qc x = 0) :
    ∃ e : E → ℂ, p1ccSm e x ∧ e x = 0 ∧
      ∀ᶠ y in 𝓝 x, qa y * e y ^ 2 + qb y * e y + qc y = 0 := by
  set Δ : E → ℂ := fun y => 1 - 4 * qa y * qc y / qb y ^ 2 with hΔ
  have hΔs : p1ccSm Δ x :=
    (p1ccSm.const 1).sub ((((p1ccSm.const 4).mul ha).mul hc).div hb.sq (pow_ne_zero 2 hb0))
  have hΔx : Δ x = 1 := by simp [hΔ, hc0]
  set σ : E → ℂ := fun y => Complex.exp (Complex.log (Δ y) / 2) with hσ
  have hsl : Δ x ∈ Complex.slitPlane := by rw [hΔx]; exact Complex.one_mem_slitPlane
  have hσs : p1ccSm σ x := ((hΔs.logC hsl).div (p1ccSm.const 2) two_ne_zero).expC
  have hσx : σ x = 1 := by simp [hσ, hΔx]
  have hd : qb x * (1 + σ x) ≠ 0 := mul_ne_zero hb0 (by rw [hσx]; norm_num)
  have hds : p1ccSm (fun y => qb y * (1 + σ y)) x := hb.mul ((p1ccSm.const 1).add hσs)
  refine ⟨fun y => -2 * qc y / (qb y * (1 + σ y)),
    ((p1ccSm.const (-2)).mul hc).div hds hd, by simp [hc0], ?_⟩
  filter_upwards [hb.cont.eventually_ne hb0, hds.cont.eventually_ne hd,
    hΔs.cont.eventually_ne (Complex.slitPlane_ne_zero hsl)] with y h1 h2 h3
  have h2' : 1 + σ y ≠ 0 := right_ne_zero_of_mul h2
  have hsq : σ y ^ 2 = 1 - 4 * qa y * qc y / qb y ^ 2 := by
    rw [hσ]
    simp only
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [mul_div_cancel₀ _ (two_ne_zero), Complex.exp_log h3]
  have hsq' : 4 * qa y * qc y = (1 - σ y ^ 2) * qb y ^ 2 := by
    rw [hsq]; field_simp; ring
  field_simp
  linear_combination qc y * hsq'

/-! ## 2. The parameters of the inverse map -/

section Inv

/-- `p = c₁c₂` at `(a₁, a₂, w₀, w₁)`. -/
def p1ccP (z : ℂ × ℂ × ℂ × ℂ) : ℂ := sdnl_cZ z.1 * sdnl_cZ z.2.1

lemma p1ccP_contDiff : ContDiff ℝ ∞ p1ccP :=
  (sdnl_contDiff_cZ.comp contDiff_fst).mul (sdnl_contDiff_cZ.comp (contDiff_fst.comp contDiff_snd))

local notation "mI" => Complex.I
local notation "kI" => (1 - Complex.I)

/-- **The parameters `A′, B′` of the inverse map**, near `(0, 0, w₀°, w₁°)` with `w₀° ≠ w₁°`. -/
theorem p1cc_inv_par {w₀ w₁ : ℂ} (hw : w₀ ≠ w₁) :
    ∃ A' B' : ℂ × ℂ × ℂ × ℂ → ℂ, p1ccSm A' (0, 0, w₀, w₁) ∧
      p1ccSm B' (0, 0, w₀, w₁) ∧ A' (0, 0, w₀, w₁) ≠ 0 ∧
      ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : ℂ), w₀, w₁),
        z.2.2.1 * (A' z - p1ccP z ^ 2 * p1ccS mI kI (sdnl_cZ z.1) (sdnl_cZ z.2.1) (A' z) (B' z)) =
            1 - B' z ∧
          z.2.2.2 * (mI * A' z -
            p1ccP z ^ 2 * p1ccS mI kI (sdnl_cZ z.1) (sdnl_cZ z.2.1) (A' z) (B' z)) =
            1 - mI * B' z := by
  set x : ℂ × ℂ × ℂ × ℂ := (0, 0, w₀, w₁) with hx
  have hI := Complex.I_ne_zero
  have hk : (1 - mI : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
  have s0 : p1ccSm (fun z : ℂ × ℂ × ℂ × ℂ => z.2.2.1) x :=
    .of_contDiff (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have s1 : p1ccSm (fun z : ℂ × ℂ × ℂ × ℂ => z.2.2.2) x :=
    .of_contDiff (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have sp : p1ccSm p1ccP x := .of_contDiff p1ccP_contDiff
  have cI : p1ccSm (fun _ : ℂ × ℂ × ℂ × ℂ => mI) x := .const _
  have ck : p1ccSm (fun _ : ℂ × ℂ × ℂ × ℂ => (1 - mI : ℂ)) x := .const _
  have hp0 : p1ccP x = 0 := by simp [p1ccP, hx, sdnl_cZ_zero]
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
    (qa := fun z => A1 z + kI * p1ccP z * B1 z)
    (qb := fun z => A0 z + kI * p1ccP z * B0 z - mI * p1ccP z ^ 2 * B1 z)
    (qc := fun z => -(mI * p1ccP z ^ 2 * B0 z)) (x := x)
    (hA1.add ((ck.mul sp).mul hB1))
    ((hA0.add ((ck.mul sp).mul hB0)).sub ((cI.mul sp.sq).mul hB1))
    ((cI.mul sp.sq).mul hB0).neg
    (by simpa [hp0] using hA0x) (by simp [hp0])
  have hA' : p1ccSm (fun z => A0 z + A1 z * e z) x := hA0.add (hA1.mul he)
  have hB' : p1ccSm (fun z => B0 z + B1 z * e z) x := hB0.add (hB1.mul he)
  have hE : p1ccSm (fun z => p1ccE kI (sdnl_cZ z.1) (sdnl_cZ z.2.1)
      (A0 z + A1 z * e z) (B0 z + B1 z * e z)) x :=
    hA'.add ((ck.mul hB').mul sp)
  have hEx : p1ccE kI (sdnl_cZ x.1) (sdnl_cZ x.2.1) (A0 x + A1 x * e x)
      (B0 x + B1 x * e x) ≠ 0 := by
    rw [p1ccE_zero hp0, hex]; simpa using hA0x
  refine ⟨_, _, hA', hB', by simpa [hex] using hA0x, ?_⟩
  filter_upwards [hq, hE.cont.eventually_ne hEx, sD.cont.eventually_ne hD]
    with z hz hEz hDz
  have hS : p1ccP z ^ 2 * p1ccS mI kI (sdnl_cZ z.1) (sdnl_cZ z.2.1) (A0 z + A1 z * e z)
      (B0 z + B1 z * e z) = e z := by
    rw [p1ccS, ← mul_div_assoc, div_eq_iff hEz, p1ccE,
      show sdnl_cZ z.1 * sdnl_cZ z.2.1 = p1ccP z from rfl]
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

/-! ## 3. The parameter map -/

/-- **The conditions on the parameters** `q = (a₁^{new}, (a₂^{new}, A, B))` over the source point
`z = (a₁, a₂, w₀, w₁)`: the two new gluing parameters of the neck data are `a₁`, `a₂`, and the
map `D_A` has the values `1/w₀`, `1/w₁` at `1`, `i`. -/
structure p1ccSol (z : ℂ × ℂ × ℂ × ℂ) (q : ℂ × p1ccPar) : Prop where
  mem : q ∈ p1ccU1 mI kI
  b1 : p1ccB p1ccQp1 (p1ccQm1 mI kI) q = z.1
  b2 : p1ccB (p1ccQp2 mI kI) (p1ccQm2 kI) (p1ccSw q) = z.2.1
  c1 : p1ccC1 mI kI (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2 = sdnl_cZ z.1
  c2 : p1ccC2 mI kI (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2 = sdnl_cZ z.2.1
  zero1 : q.1 = 0 ↔ z.1 = 0
  zero2 : q.2.1 = 0 ↔ z.2.1 = 0
  pt0 : q.2.2.1 + q.2.2.2 = z.2.2.1 * (1 + (sdnl_cZ q.1 * sdnl_cZ q.2.1) ^ 2 *
    p1ccS mI kI (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2)
  pt1 : q.2.2.1 + mI * q.2.2.2 = z.2.2.2 * (mI + (sdnl_cZ q.1 * sdnl_cZ q.2.1) ^ 2 *
    p1ccS mI kI (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2)

/-- The coefficient domain `p1pmW` near a centre of neck data. -/
lemma p1ccNk.eventually_W {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {U : Set (ℂ × W)} {v₀ : W} {k1 k2 Qp Qm : ℂ × W → ℂ}
    (N : p1ccNk U v₀ k1 k2 Qp Qm) :
    ∀ᶠ p in 𝓝 ((0 : ℂ), v₀), p ∈ U ∧ (Qp p * Qm p, p.1) ∈ p1pmW ∧
      p1ccSm (p1ccB Qp Qm) p := by
  obtain ⟨R, hR, hsub, hne, -⟩ := N.exists_ball
  filter_upwards [ball_mem_nhds _ hR] with p hp
  refine ⟨hsub hp, (hne p hp).2.2, ?_⟩
  filter_upwards [isOpen_ball.mem_nhds hp] with p hp
  have hU := N.isOpen.mem_nhds (hsub hp)
  have hW := (hne p hp).2.2
  have hpm : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => p1pm q.1 q.2) (Qp p * Qm p, p.1) :=
    p1pm_contDiffOn.contDiffAt (p1pm_isOpen_dom.mem_nhds hW.1)
  exact hpm.comp p (((N.Qp_smooth.contDiffAt hU).mul (N.Qm_smooth.contDiffAt hU)).prodMk
    contDiffAt_fst)

/-- `(A₀, B₀)` over `a₁ = a₂ = 0`. -/
def p1ccAB (w₀ w₁ : ℂ) : ℂ × ℂ := (mI * (w₁ - w₀) / (1 - mI), (w₀ - mI * w₁) / (1 - mI))

lemma p1cc_kI_ne : (1 - mI : ℂ) ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp at this

lemma p1ccAB_ne {w₀ w₁ : ℂ} (hw : w₀ ≠ w₁) : (p1ccAB w₀ w₁).1 ≠ 0 :=
  div_ne_zero (mul_ne_zero Complex.I_ne_zero (sub_ne_zero.2 hw.symm)) p1cc_kI_ne

lemma p1ccAB_unique {w₀ w₁ A B : ℂ} (h0 : A + B = w₀) (h1 : A + mI * B = w₁ * mI) :
    (A, B) = p1ccAB w₀ w₁ := by
  have hk := p1cc_kI_ne
  have hB : B * (1 - mI) = w₀ - mI * w₁ := by linear_combination h0 - h1
  have hA : A * (1 - mI) = mI * (w₁ - w₀) := by linear_combination -mI * h0 + h1
  refine Prod.ext ?_ ?_
  · exact (eq_div_iff hk).2 hA
  · exact (eq_div_iff hk).2 hB

/-- **The parameter map of the transition** near `(0, 0, w₀°, w₁°)`, `w₀° ≠ w₁°`: smooth, with
value `(0, (0, A₀, B₀))` at the centre, and with the conditions `p1ccSol`. -/
theorem p1cc_param {w₀ w₁ : ℂ} (hw : w₀ ≠ w₁) :
    ∃ P : ℂ × ℂ × ℂ × ℂ → ℂ × p1ccPar, P (0, 0, w₀, w₁) = (0, 0, p1ccAB w₀ w₁) ∧
      ∃ N : Set (ℂ × ℂ × ℂ × ℂ), IsOpen N ∧ (0, 0, w₀, w₁) ∈ N ∧ ContDiffOn ℝ ∞ P N ∧
        ∀ z ∈ N, p1ccSol z (P z) := by
  obtain ⟨A', B', hA', hB', hA0, hev⟩ := p1cc_inv_par hw
  set x : ℂ × ℂ × ℂ × ℂ := (0, 0, w₀, w₁) with hx
  -- the source parameters with `A′`, `B′`
  let j : ℂ × ℂ × ℂ × ℂ → ℂ × p1ccPar := fun z => (z.1, z.2.1, A' z, B' z)
  have hj : p1ccSm j x := (p1ccSm.of_contDiff contDiff_fst).prodMk
    ((p1ccSm.of_contDiff (contDiff_fst.comp contDiff_snd)).prodMk (hA'.prodMk hB'))
  have hjs : p1ccSm (fun z => p1ccSw (j z)) x := (p1ccSm.of_contDiff p1ccSw_contDiff).comp hj
  have N1 := p1cc_nk1 mI kI hA0 (B' x)
  have N2 := p1cc_nk2 mI kI hA0 (B' x)
  let b1 : ℂ × ℂ × ℂ × ℂ → ℂ := fun z => p1ccB p1ccQp1 (p1ccQm1 mI kI) (j z)
  let b2 : ℂ × ℂ × ℂ × ℂ → ℂ := fun z => p1ccB (p1ccQp2 mI kI) (p1ccQm2 kI) (p1ccSw (j z))
  have hW1 := N1.eventually_W
  have hW2 := N2.eventually_W
  have hb1 : p1ccSm b1 x := p1ccSm.comp (f := j) hW1.self_of_nhds.2.2 hj
  have hb2 : p1ccSm b2 x := p1ccSm.comp (f := fun z => p1ccSw (j z)) hW2.self_of_nhds.2.2 hjs
  have hinv : p1ccSm (fun z => 1 / A' z) x := (p1ccSm.const 1).div hA' hA0
  have hBA : p1ccSm (fun z => -B' z / A' z) x := hB'.neg.div hA' hA0
  let P : ℂ × ℂ × ℂ × ℂ → ℂ × p1ccPar := fun z => (b1 z, b2 z, 1 / A' z, -B' z / A' z)
  have hP : p1ccSm P x := hb1.prodMk (hb2.prodMk (hinv.prodMk hBA))
  have hb1x : b1 x = 0 := p1ccB_zero _ _ _
  have hb2x : b2 x = 0 := p1ccB_zero _ _ _
  have hPx0 : P x = (0, 0, 1 / A' x, -B' x / A' x) := by
    change (b1 x, b2 x, _, _) = _
    rw [hb1x, hb2x]
  -- the new data near the new centre
  have N1' := p1cc_nk1 mI kI (one_div_ne_zero hA0) (-B' x / A' x)
  have N2' := p1cc_nk2 mI kI (one_div_ne_zero hA0) (-B' x / A' x)
  have hP1 : ∀ᶠ z in 𝓝 x, P z ∈ p1ccU1 mI kI ∧
      (p1ccQp1 (P z) * p1ccQm1 mI kI (P z), (P z).1) ∈ p1pmW := by
    have h := N1'.eventually_W
    rw [← hPx0] at h
    exact (hP.cont.eventually h).mono fun z hz => ⟨hz.1, hz.2.1⟩
  have hP2 : ∀ᶠ z in 𝓝 x,
      (p1ccQp2 mI kI (p1ccSw (P z)) * p1ccQm2 kI (p1ccSw (P z)), (p1ccSw (P z)).1) ∈ p1pmW := by
    have h := N2'.eventually_W
    have e : ((0 : ℂ), (0 : ℂ), 1 / A' x, -B' x / A' x) = p1ccSw (P x) := by rw [hPx0]; rfl
    rw [e] at h
    exact (((p1ccSm.of_contDiff p1ccSw_contDiff).comp hP).cont.eventually h).mono fun z hz =>
      hz.2.1
  have hsol : ∀ᶠ z in 𝓝 x, p1ccSol z (P z) := by
    filter_upwards [hev, hP1, hP2, hj.cont.eventually hW1, hjs.cont.eventually hW2]
      with z hz h1 h2 h3 h4
    have hok : p1ccOk mI kI (sdnl_cZ z.1) (sdnl_cZ z.2.1) (A' z) (B' z) := h3.1
    have hA := hok.A_ne
    have e1 : sdnl_cZ (b1 z) = p1ccC1 mI kI (sdnl_cZ z.1) (sdnl_cZ z.2.1) (A' z) (B' z) := by
      change sdnl_cZ (p1pm _ _) = _
      rw [p1pm_cZ h3.2.1.1]; exact p1cc_Q1 mI kI h3.1
    have e2 : sdnl_cZ (b2 z) = p1ccC2 mI kI (sdnl_cZ z.1) (sdnl_cZ z.2.1) (A' z) (B' z) := by
      change sdnl_cZ (p1pm _ _) = _
      rw [p1pm_cZ h4.2.1.1]; exact p1cc_Q2 mI kI h4.1
    obtain ⟨i1, i2⟩ := p1cc_invol hok
    have hE := p1cc_e_new hok
    have hU2 : p1ccSw (P z) ∈ p1ccU2 mI kI := h1.1
    have hc1 : p1ccC1 mI kI (sdnl_cZ (b1 z)) (sdnl_cZ (b2 z)) (1 / A' z) (-B' z / A' z) =
        sdnl_cZ z.1 := by rw [e1, e2, i1]
    have hc2 : p1ccC2 mI kI (sdnl_cZ (b1 z)) (sdnl_cZ (b2 z)) (1 / A' z) (-B' z / A' z) =
        sdnl_cZ z.2.1 := by rw [e1, e2, i2]
    have hz1 : sdnl_cZ (b1 z) = (p1ccQp1 (j z) * p1ccQm1 mI kI (j z)) * sdnl_cZ z.1 :=
      p1pm_cZ h3.2.1.1
    have hz2 : sdnl_cZ (b2 z) =
        (p1ccQp2 mI kI (p1ccSw (j z)) * p1ccQm2 kI (p1ccSw (j z))) * sdnl_cZ z.2.1 :=
      p1pm_cZ h4.2.1.1
    refine ⟨h1.1, ?_, ?_, hc1, hc2, ?_, ?_, ?_, ?_⟩
    · exact (p1pm_eq_iff h1.2.1).2 ((p1cc_Q1 mI kI h1.1).trans hc1).symm
    · exact (p1pm_eq_iff h2.1).2 ((p1cc_Q2 mI kI hU2).trans hc2).symm
    · change b1 z = 0 ↔ z.1 = 0
      rw [← p1pm_cZ_eq_zero, hz1, mul_eq_zero, or_iff_right h3.2.1.1.1, p1pm_cZ_eq_zero]
    · change b2 z = 0 ↔ z.2.1 = 0
      rw [← p1pm_cZ_eq_zero, hz2, mul_eq_zero, or_iff_right h4.2.1.1.1, p1pm_cZ_eq_zero]
    · change 1 / A' z + -B' z / A' z = z.2.2.1 * (1 + (sdnl_cZ (b1 z) * sdnl_cZ (b2 z)) ^ 2 *
        p1ccS mI kI (sdnl_cZ (b1 z)) (sdnl_cZ (b2 z)) (1 / A' z) (-B' z / A' z))
      rw [e1, e2, hE]
      have h := hz.1
      rw [p1ccP] at h
      field_simp
      linear_combination -h
    · change 1 / A' z + mI * (-B' z / A' z) = z.2.2.2 *
        (mI + (sdnl_cZ (b1 z) * sdnl_cZ (b2 z)) ^ 2 *
          p1ccS mI kI (sdnl_cZ (b1 z)) (sdnl_cZ (b2 z)) (1 / A' z) (-B' z / A' z))
      rw [e1, e2, hE]
      have h := hz.2
      rw [p1ccP] at h
      field_simp
      linear_combination -h
  -- the value at the centre and an open set
  obtain ⟨N, hN, hNo, hxN⟩ := _root_.eventually_nhds_iff.1 (hP.and hsol)
  refine ⟨P, ?_, N, hNo, hxN, fun z hz => (hN z hz).1.contDiffWithinAt, fun z hz => (hN z hz).2⟩
  have hs := hsol.self_of_nhds
  have h0 := hs.pt0
  have h1 := hs.pt1
  rw [hPx0] at h0 h1
  simp only [sdnl_cZ_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, add_zero, mul_one] at h0 h1
  rw [hPx0, ← p1ccAB_unique h0 h1]

/-- **The hypothesis is satisfiable**: `w₀ = 1`, `w₁ = −i` (the points `1`, `i` do not move), and
then `(A₀, B₀) = (1, 0)`. -/
theorem p1cc_param_witness : (1 : ℂ) ≠ -mI ∧ p1ccAB 1 (-mI) = (1, 0) := by
  refine ⟨fun h => ?_, (p1ccAB_unique (by ring) ?_).symm⟩
  · have := congrArg Complex.re h
    simp at this
  · linear_combination Complex.I_sq

end Inv

end GWMemoir
