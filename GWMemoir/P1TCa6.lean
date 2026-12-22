import GWMemoir.P1TCa5
import GWMemoir.P1CCa14

/-!
# The parameters of the transitions at the neck between the main sphere and a ghost sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73) and
Lemmas 3.14–3.17, for the transitions of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near an object with one node, a main
sphere and a ghost sphere with three marked points.

On the ghost spheres the coordinate `u = 1/χ` is used (the node at `u = ∞`), on the glued sphere
`y = χ = c u`.  The source has gluing parameter `a`, `c = c(a)`, and ghost marks `w`; the points
`1/W₀`, `1/W₁` of its main sphere go to the values at `e₀`, `e₁`.  The domain maps are, for
`P = e^{−2πd₊}`, `Q = e^{2πd₋}`, `c = PQc′`, `κ₁ = Qq`,

  `D(e₀) = 1/W₀`, `D(e₁) = 1/W₁`  iff  `1 + κ₂ = W₀(P + cq)`, `1 + iκ₂ = W₁(iP + cq)`;
  `C(u) = w`  iff  `u(1 − κ₂c w/P) = Q(w − q)`.

* `P1tcEq`, `p1tcPt`: these equations and the parameter `(a′, (κ₁, κ₂, d₊, d₋))`;
* **`P1tcEq.pt0`**, **`P1tcEq.pt1`**, **`P1tcEq.mark`**: the values of the domain maps;
* **`p1tc1_germ`**: the parameter as a `C^∞` function of the data near `a = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Manifold
open Set Function Filter Metric Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. The equations at one point -/

/-- **The equations of the domain maps.** -/
structure P1tcEq (W₀ W₁ c P Q k q : ℂ) : Prop where
  P_ne : P ≠ 0
  Q_ne : Q ≠ 0
  ne0 : P + c * q ≠ 0
  ne1 : Complex.I * P + c * q ≠ 0
  det : 1 - q * (k * c / P) ≠ 0
  eq0 : 1 + k = W₀ * (P + c * q)
  eq1 : 1 + Complex.I * k = W₁ * (Complex.I * P + c * q)

/-- **The parameter** `(a′, (κ₁, κ₂, d₊, d₋))` with `c(a′) = c(a)/(PQ)`, `κ₁ = Qq`. -/
def p1tcPt (a P Q k q dp dm : ℂ) : ℂ × P1tcW := (p1pm (1 / (P * Q)) a, (Q * q, k, dp, dm))

section Pt

variable (a P Q k q dp dm : ℂ)

lemma p1tcPt_K1 : p1tcK1 (p1tcPt a P Q k q dp dm) = Q * q := rfl
lemma p1tcPt_K2 : p1tcK2 (p1tcPt a P Q k q dp dm) = k := rfl
lemma p1tcPt_Dp : p1tcDp (p1tcPt a P Q k q dp dm) = dp := rfl
lemma p1tcPt_Dm : p1tcDm (p1tcPt a P Q k q dp dm) = dm := rfl

end Pt

section Point

variable {W₀ W₁ a P Q k q dp dm : ℂ}

/-- The gluing parameters. -/
theorem P1tcEq.par (H : P1tcEq W₀ W₁ (sdnl_cZ a) P Q k q)
    (hp : Complex.exp (-2 * Real.pi * dp) = P) (hm : Complex.exp (2 * Real.pi * dm) = Q)
    (hW : (1 / (P * Q), a) ∈ p1pmW) :
    p1tcB (p1tcPt a P Q k q dp dm) = a ∧ (a = 0 ↔ (p1tcPt a P Q k q dp dm).1 = 0) ∧
      P * Q * sdnl_cZ (p1tcPt a P Q k q dp dm).1 = sdnl_cZ a := by
  have hPQ := mul_ne_zero H.P_ne H.Q_ne
  have e : Complex.exp (2 * Real.pi * (dm - dp)) = (1 / (P * Q))⁻¹ := by
    rw [one_div, inv_inv, ← hp, ← hm, ← Complex.exp_add]; congr 1; ring
  have h3 : P * Q * sdnl_cZ (p1pm (1 / (P * Q)) a) = sdnl_cZ a := by
    rw [p1pm_cZ hW.1, ← mul_assoc, mul_one_div_cancel hPQ, one_mul]
  refine ⟨?_, ⟨fun h => ?_, fun h => ?_⟩, h3⟩
  · change p1pm (Complex.exp (2 * Real.pi * (dm - dp))) (p1pm (1 / (P * Q)) a) = a
    rw [e]; exact (p1pm_inv hW).2
  · change p1pm (1 / (P * Q)) a = 0
    rw [h, p1pm_zero]
  · change p1pm (1 / (P * Q)) a = 0 at h
    rw [h, sdnl_cZ_zero, mul_zero] at h3
    exact p1pm_cZ_eq_zero.1 h3.symm

variable (H : P1tcEq W₀ W₁ (sdnl_cZ a) P Q k q)
  (hp : Complex.exp (-2 * Real.pi * dp) = P) (hm : Complex.exp (2 * Real.pi * dm) = Q)
  (hW : (1 / (P * Q), a) ∈ p1pmW)

include H hp hm hW

lemma P1tcEq.k2c : k * sdnl_cZ (p1tcPt a P Q k q dp dm).1 = k * sdnl_cZ a / P / Q := by
  have h3 := (H.par hp hm hW).2.2
  have h1 := H.P_ne
  have h2 := H.Q_ne
  rw [← h3]; field_simp

lemma P1tcEq.mem_La : p1tcPt a P Q k q dp dm ∈ p1ttLa p1tcK1 p1tcK2 := by
  have h2 := H.Q_ne
  change 1 - Q * q * k * sdnl_cZ (p1tcPt a P Q k q dp dm).1 ≠ 0
  have e := H.k2c hp hm hW
  have : Q * q * k * sdnl_cZ (p1tcPt a P Q k q dp dm).1 = q * (k * sdnl_cZ a / P) := by
    rw [mul_assoc, e]; field_simp
  rw [this]
  exact H.det

lemma P1tcEq.k1c : P * (Q * q * sdnl_cZ (p1tcPt a P Q k q dp dm).1) = sdnl_cZ a * q := by
  rw [← (H.par hp hm hW).2.2]; ring

lemma P1tcEq.val {y w : ℂ} (hy : P * y + sdnl_cZ a * q ≠ 0)
    (he : 1 + k * y = w * (P * y + sdnl_cZ a * q)) :
    p1tcD (p1tcPt a P Q k q dp dm) (nodeU_chart.symm y) = p1ttU w := by
  have hLa := H.mem_La hp hm hW
  have hk := H.k1c hp hm hW
  have hP := H.P_ne
  have hd := p1ttLa_f hLa
  rw [p1tcPt_K1, p1tcPt_K2] at hd
  rw [p1tcD, p1ttCf, p1tcPt_K1, p1tcPt_K2, p1tcPt_Dp, hp]
  generalize sdnl_cZ (p1tcPt a P Q k q dp dm).1 = c' at hk hd ⊢
  have hy' : y + Q * q * c' ≠ 0 := fun e => hy (by rw [← hk, ← mul_add, e, mul_zero])
  rw [p1cc_ghT_U hP hd hy']
  congr 1
  rw [mul_add, hk, he, mul_div_assoc, div_self hy, mul_one]

/-- **`D(e₀) = 1/W₀`.** -/
theorem P1tcEq.pt0 : p1tcD (p1tcPt a P Q k q dp dm) (pt 0) = p1ttU W₀ := by
  rw [← nodeSa_chi_symm_one]
  exact H.val hp hm hW (by rw [mul_one]; exact H.ne0) (by rw [mul_one, mul_one]; exact H.eq0)

/-- **`D(e₁) = 1/W₁`.** -/
theorem P1tcEq.pt1 : p1tcD (p1tcPt a P Q k q dp dm) (pt 1) = p1ttU W₁ := by
  rw [← nodeSa_chi_symm_I]
  exact H.val hp hm hW (by rw [mul_comm]; exact H.ne1)
    (by rw [mul_comm k, mul_comm P]; exact H.eq1)

/-- **`C(u) = w`** in the coordinate `1/χ`. -/
theorem P1tcEq.mark {u w : ℂ} (he : u * (1 - k * sdnl_cZ a / P * w) = Q * (w - q)) :
    p1tcC (p1tcPt a P Q k q dp dm) (p1ttU u) = p1ttU w := by
  have hLa := H.mem_La hp hm hW
  have h2 := H.Q_ne
  have hdet := H.det
  have hm' : Complex.exp (-2 * Real.pi * dm) = Q⁻¹ := by
    rw [← hm, ← Complex.exp_neg]; congr 1; ring
  have e := H.k2c hp hm hW
  set μ := k * sdnl_cZ a / P with hμ
  have hw : 1 - μ * w ≠ 0 := fun h => by
    rw [h, mul_zero, eq_comm, mul_eq_zero] at he
    have hwq : w = q := sub_eq_zero.1 (he.resolve_left h2)
    exact hdet (by rw [mul_comm, ← hwq]; exact h)
  have hu : (1 + μ / Q * u) * (1 - μ * w) = 1 - q * μ := by
    have : μ / Q * (u * (1 - μ * w)) = μ * (w - q) := by rw [he]; field_simp
    linear_combination this
  have hu' : 1 + μ / Q * u ≠ 0 := fun h => hdet (by rw [← hu, h, zero_mul])
  rw [p1tcC_u hLa (by
    change 1 + k * sdnl_cZ (p1tcPt a P Q k q dp dm).1 * u ≠ 0
    rw [e]; exact hu')]
  change p1ttU (Complex.exp (-2 * Real.pi * dm) * ((u + Q * q) /
    (1 + k * sdnl_cZ (p1tcPt a P Q k q dp dm).1 * u))) = _
  rw [e, hm']
  congr 1
  rw [← mul_div_assoc, div_eq_iff hu']
  have : u + Q * q = Q * w + μ * w * u := by linear_combination he
  rw [this]
  field_simp

end Point

/-! ## 2. The parameter near `a = 0` -/

/-- **The parameter as a `C^∞` function of the data**: `P`, `Q`, `κ₂`, `q` smooth near `z₀` with the
equations, `a(z₀) = 0`. -/
theorem p1tc1_germ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {z₀ : Z}
    {a W₀ W₁ P Q k q : Z → ℂ} (ha : p1ccSm a z₀) (hP : p1ccSm P z₀) (hQ : p1ccSm Q z₀)
    (hk : p1ccSm k z₀) (hq : p1ccSm q z₀) (ha0 : a z₀ = 0)
    (H : ∀ᶠ z in 𝓝 z₀, P1tcEq (W₀ z) (W₁ z) (sdnl_cZ (a z)) (P z) (Q z) (k z) (q z)) :
    ∃ (N : Set Z) (F : Z → ℂ × P1tcW), IsOpen N ∧ z₀ ∈ N ∧ ContDiffOn ℝ ∞ F N ∧
      F z₀ = ((0 : ℂ), (F z₀).2) ∧ ∀ z ∈ N,
        p1tcB (F z) = a z ∧ (a z = 0 ↔ (F z).1 = 0) ∧ F z ∈ p1ttLa p1tcK1 p1tcK2 ∧
        p1tcD (F z) (pt 0) = p1ttU (W₀ z) ∧ p1tcD (F z) (pt 1) = p1ttU (W₁ z) ∧
        ∀ u w, u * (1 - k z * sdnl_cZ (a z) / P z * w) = Q z * (w - q z) →
          p1tcC (F z) (p1ttU u) = p1ttU w := by
  have H₀ := H.self_of_nhds
  have hP0 := H₀.P_ne
  have hQ0 := H₀.Q_ne
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  set dp : Z → ℂ := fun z =>
    -((Complex.log (P z₀) + Complex.log (P z / P z₀)) / (2 * Real.pi)) with hdp
  set dm : Z → ℂ := fun z =>
    (Complex.log (Q z₀) + Complex.log (Q z / Q z₀)) / (2 * Real.pi) with hdm
  have hs1 : ∀ {f : Z → ℂ}, p1ccSm f z₀ → f z₀ ≠ 0 →
      p1ccSm (fun z => (Complex.log (f z₀) + Complex.log (f z / f z₀)) / (2 * Real.pi)) z₀ :=
    fun {f} hf h0 => ((p1ccSm.const _).add ((hf.div (p1ccSm.const _) h0).logC (by
      rw [div_self h0]; exact Complex.one_mem_slitPlane))).div (p1ccSm.const _) hpi
  have hdps : p1ccSm dp z₀ := (hs1 hP hP0).neg
  have hdms : p1ccSm dm z₀ := hs1 hQ hQ0
  have hl0 : (1 : ℂ) / (P z₀ * Q z₀) ≠ 0 := one_div_ne_zero (mul_ne_zero hP0 hQ0)
  have hls : p1ccSm (fun z => 1 / (P z * Q z)) z₀ :=
    (p1ccSm.const 1).div (hP.mul hQ) (mul_ne_zero hP0 hQ0)
  have hla : p1ccSm (fun z => (1 / (P z * Q z), a z)) z₀ := hls.prodMk ha
  have hW₀ : (1 / (P z₀ * Q z₀), a z₀) ∈ p1pmW := by rw [ha0]; exact p1pm_mem_W_zero hl0
  have hWe : ∀ᶠ z in 𝓝 z₀, (1 / (P z * Q z), a z) ∈ p1pmW :=
    hla.cont.preimage_mem_nhds (p1pm_isOpen_W.mem_nhds hW₀)
  have hpm : p1ccSm (fun z => p1pm (1 / (P z * Q z)) (a z)) z₀ := by
    filter_upwards [hla, hWe] with z h1 h2
    exact ContDiffAt.comp (g := fun p : ℂ × ℂ => p1pm p.1 p.2) z
      (p1pm_contDiffOn.contDiffAt (p1pm_isOpen_dom.mem_nhds h2.1)) h1
  set F : Z → ℂ × P1tcW := fun z => p1tcPt (a z) (P z) (Q z) (k z) (q z) (dp z) (dm z) with hF
  have hFs : p1ccSm F z₀ := hpm.prodMk ((hQ.mul hq).prodMk (hk.prodMk (hdps.prodMk hdms)))
  obtain ⟨N, hN, hNo, hzN⟩ := _root_.eventually_nhds_iff.1 (hFs.and (H.and (hWe)))
  refine ⟨N, F, hNo, hzN, fun z hz => (hN z hz).1.contDiffWithinAt, ?_, fun z hz => ?_⟩
  · refine Prod.ext ?_ rfl
    change p1pm (1 / (P z₀ * Q z₀)) (a z₀) = 0
    rw [ha0, p1pm_zero]
  obtain ⟨-, h2, h3⟩ := hN z hz
  have hexp : ∀ {f : Z → ℂ}, f z₀ ≠ 0 → f z ≠ 0 → Complex.exp (2 * Real.pi *
      ((Complex.log (f z₀) + Complex.log (f z / f z₀)) / (2 * Real.pi))) = f z :=
    fun {f} h0 h1 => by
    rw [mul_div_cancel₀ _ hpi, Complex.exp_add, Complex.exp_log h0,
      Complex.exp_log (div_ne_zero h1 h0), mul_div_cancel₀ _ h0]
  have hp : Complex.exp (-2 * Real.pi * dp z) = P z := by
    rw [← hexp hP0 h2.P_ne]; congr 1; rw [hdp]; ring
  have hm : Complex.exp (2 * Real.pi * dm z) = Q z := hexp hQ0 h2.Q_ne
  obtain ⟨p1, p2, -⟩ := h2.par hp hm h3
  exact ⟨p1, p2, h2.mem_La hp hm h3, h2.pt0 hp hm h3, h2.pt1 hp hm h3,
    fun u w h => h2.mark hp hm h3 h⟩

end GWMemoir
