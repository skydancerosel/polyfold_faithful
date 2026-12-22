import GWMemoir.P1NCa13

/-!
# The domain maps of the transitions near one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73) and
Lemmas 3.14–3.17, for the transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a nodal map with
one node, whose ghost sphere carries two marked points.

* `P1ncDom`: sc-smooth domain maps `D_A`, `D_B`, `D_C` with given values: `D_A(e₀) = 1/w₀`,
  `D_A(e₁) = 1/w₁`, `D_B(e₀) = e₀`, `D_C(e₀) = f(e₀)`, `D_C(e₁) = f(e₁)`;
* **`p1nc1_dom_id`**: such maps for `f = id`;
* **`p1nc1_dom_swap`**: such maps for the map `f` which exchanges `e₀` and `e₁` and fixes the node.
  With `p₀ = cw₀`, `p₁ = cw₁`, `κ = c(a)`, the number `δ` is the root near `(ip₁ − p₀)/(1 − i)` of
  `(1 + βp₁)(p₀ + δ) = i(1 + βp₀)(p₁ + δ)`, `β = −κ(1 − i − iκδ)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

local notation "mI" => Complex.I
local notation "kI" => (1 - Complex.I)

/-- **The domain maps of a transition near one node** along sc-smooth data `a`, `c`, `w`. -/
structure P1ncDom {S : ScBanach} (U : Set (S 0)) (s₀ : S 0) (a c : S 0 → ℂ) (w : S 0 → ℂ × ℂ)
    (e f : p1Conf3) (c₀' : ℂ) (P : S 0 → ℂ × P1tcW) (c' : S 0 → ℂ) : Prop where
  isOpen : IsOpen U
  mem : s₀ ∈ U
  P_smooth : IsScSmooth (F := ScBanach.const (ℂ × P1tcW)) U P
  c_smooth : IsScSmooth (F := ScBanach.const ℂ) U c
  c'_smooth : IsScSmooth (F := ScBanach.const ℂ) U c'
  c_ne : ∀ s ∈ U, c s ≠ 0
  c'_ne : ∀ s ∈ U, c' s ≠ 0
  P_zero : (P s₀).1 = 0
  P_la : ∀ s ∈ U, P s ∈ p1ttLa p1tcK1 p1tcK2
  P_B : ∀ s ∈ U, p1tcB (P s) = a s
  zero : ∀ s ∈ U, a s = 0 ↔ (P s).1 = 0
  c'_base : c' s₀ = c₀'
  DA_base : ∀ y, p1Mob (p1ncDA (P s₀) (c s₀) (c' s₀)) y = p1Mob e y
  DC_base : ∀ y, p1tcC (P s₀) y = p1Mob f y
  A0 : ∀ s ∈ U, p1Mob (p1ncDA (P s) (c s) (c' s)) (pt 0) = p1ttU (w s).1
  A1 : ∀ s ∈ U, p1Mob (p1ncDA (P s) (c s) (c' s)) (pt 1) = p1ttU (w s).2
  B0 : ∀ s ∈ U, p1tcD (P s) (pt 0) = pt 0
  C0 : ∀ s ∈ U, p1tcC (P s) (pt 0) = p1Mob f (pt 0)
  C1 : ∀ s ∈ U, p1tcC (P s) (pt 1) = p1Mob f (pt 1)

lemma P1ncDom.mono {S : ScBanach} {U U' : Set (S 0)} {s₀ : S 0} {a c : S 0 → ℂ}
    {w : S 0 → ℂ × ℂ} {e f : p1Conf3} {c₀' : ℂ} {P : S 0 → ℂ × P1tcW} {c' : S 0 → ℂ}
    (H : P1ncDom U s₀ a c w e f c₀' P c') (hU' : IsOpen U') (hs : s₀ ∈ U') (hsub : U' ⊆ U) :
    P1ncDom U' s₀ a c w e f c₀' P c' where
  isOpen := hU'
  mem := hs
  P_smooth := H.P_smooth.of_subset (p1nsi_isScDomain hU') hsub
  c_smooth := H.c_smooth.of_subset (p1nsi_isScDomain hU') hsub
  c'_smooth := H.c'_smooth.of_subset (p1nsi_isScDomain hU') hsub
  c_ne s h := H.c_ne s (hsub h)
  c'_ne s h := H.c'_ne s (hsub h)
  P_zero := H.P_zero
  P_la s h := H.P_la s (hsub h)
  P_B s h := H.P_B s (hsub h)
  zero s h := H.zero s (hsub h)
  c'_base := H.c'_base
  DA_base := H.DA_base
  DC_base := H.DC_base
  A0 s h := H.A0 s (hsub h)
  A1 s h := H.A1 s (hsub h)
  B0 s h := H.B0 s (hsub h)
  C0 s h := H.C0 s (hsub h)
  C1 s h := H.C1 s (hsub h)

/-- **The parameters of the lift.** -/
theorem P1ncDom.par {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {a c : S 0 → ℂ}
    {w : S 0 → ℂ × ℂ} {e f : p1Conf3} {c₀' : ℂ} {P : S 0 → ℂ × P1tcW} {c' : S 0 → ℂ}
    (H : P1ncDom U s₀ a c w e f c₀' P c') :
    P1ncPar U s₀ a c c' (fun s => ((P s).1, ((P s).2, (c' s, c s)))) (fun q => p1tcB (p1ncJ q))
      (fun q => p1tcK1 (p1ncJ q)) (fun q => p1tcK2 (p1ncJ q)) (fun q => p1tcDp (p1ncJ q))
      (fun q => p1tcDm (p1ncJ q)) (‖(P s₀).2‖ + 1)
      (Metric.ball (P s₀).2 1 ×ˢ Metric.ball (c' s₀, c s₀) 1) p1ncL p1ncCA :=
  p1nc1_pack H.isOpen H.mem H.P_smooth H.c_smooth H.c'_smooth H.c_ne H.c'_ne H.P_zero H.P_la H.P_B
    H.zero

/-! ## 1. The identity of the ghost sphere -/

/-- **The domain maps for `f = id`.** -/
theorem p1nc1_dom_id {S : ScBanach} {U : Set (S 0)} (hU : IsOpen U) {s₀ : S 0} (hs₀ : s₀ ∈ U)
    {a c : S 0 → ℂ} {w : S 0 → ℂ × ℂ} (has : IsScSmooth (F := ScBanach.const ℂ) U a)
    (hcs : IsScSmooth (F := ScBanach.const ℂ) U c)
    (hws : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) U w) (hc : ∀ s ∈ U, c s ≠ 0)
    (ha₀ : a s₀ = 0) (hw : (w s₀).1 ≠ (w s₀).2) {e f : p1Conf3} {c₀' : ℂ} (hc₀' : c₀' ≠ 0)
    (he2 : p1Mob e (pt 2) = pt 2) (h0 : p1Mob e (pt 0) = p1ttU (w s₀).1)
    (h1 : p1Mob e (pt 1) = p1ttU (w s₀).2)
    (hcc : p1Mob e (nodeU_chart.symm c₀') = nodeU_chart.symm (c s₀))
    (hf : ∀ y, p1Mob f y = y) :
    ∃ (V : Set (S 0)) (P : S 0 → ℂ × P1tcW) (c' : S 0 → ℂ), V ⊆ U ∧
      P1ncDom V s₀ a c w e f c₀' P c' := by
  obtain ⟨V, P, K1, K2, Dp, Dm, M, Vw, hVU, H, k1, k2, k3, k4⟩ :=
    p1nc1_par hU hs₀ has hcs hws hc ha₀ hw hc₀' he2 h0 h1 hcc
  have hP := H.coef
  have hJ : ContDiff ℝ ∞ fun q : ℂ × p1ccPar => ((q.1, (K1 q, K2 q, Dp q, Dm q)) : ℂ × P1tcW) :=
    contDiff_fst.prodMk (hP.k1_smooth.prodMk (hP.k2_smooth.prodMk
      (hP.dp_smooth.prodMk hP.dm_smooth)))
  have hcV : ∀ s ∈ V, c s ≠ 0 := fun s hs => hc s (hVU hs)
  have hDA : ∀ s ∈ V, ∀ y, p1Mob (p1ncDA (((P s).1, (K1 (P s), K2 (P s), Dp (P s), Dm (P s))))
      (c s) (P s).2.1) y = p1Mob (p1mxCA mI kI (P s)) y := fun s hs =>
    p1ncDA_unique (H.P_la s hs) (hcV s hs) (H.c'_ne s hs) (H.scale s hs)
  refine ⟨V, fun s => ((P s).1, (K1 (P s), K2 (P s), Dp (P s), Dm (P s))), fun s => (P s).2.1, hVU,
    { isOpen := H.isOpen
      mem := H.mem
      P_smooth := p1cc_sm_comp hJ H.isOpen H.P_smooth
      c_smooth := hcs.of_subset (p1nsi_isScDomain H.isOpen) hVU
      c'_smooth := H.c'_smooth
      c_ne := hcV
      c'_ne := H.c'_ne
      P_zero := H.P_zero
      P_la := H.P_la
      P_B := fun s hs => (k4 s hs).2.2.2.2.2
      zero := H.zero
      c'_base := k1
      DA_base := fun y => (hDA s₀ H.mem y).trans (k2 y)
      DC_base := fun y => (k3 y).trans (hf y).symm
      A0 := fun s hs => (hDA s hs _).trans (k4 s hs).1
      A1 := fun s hs => (hDA s hs _).trans (k4 s hs).2.1
      B0 := fun s hs => (k4 s hs).2.2.1
      C0 := fun s hs => ((k4 s hs).2.2.2.1).trans (hf _).symm
      C1 := fun s hs => ((k4 s hs).2.2.2.2.1).trans (hf _).symm }⟩

/-! ## 2. The exchange of the two marked points of the ghost sphere -/

/-- **The neck coefficients as `C^∞` functions of the data**: `P`, `Q`, `κ₂`, `q` smooth near `z₀`
with the equations `P1tcEq`, `a(z₀) = 0`. -/
theorem p1nc1_germ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {z₀ : Z}
    {a W₀ W₁ P Q k q : Z → ℂ} (ha : p1ccSm a z₀) (hP : p1ccSm P z₀) (hQ : p1ccSm Q z₀)
    (hk : p1ccSm k z₀) (hq : p1ccSm q z₀) (ha0 : a z₀ = 0)
    (H : ∀ᶠ z in 𝓝 z₀, P1tcEq (W₀ z) (W₁ z) (sdnl_cZ (a z)) (P z) (Q z) (k z) (q z)) :
    ∃ (N : Set Z) (dp dm : Z → ℂ), IsOpen N ∧ z₀ ∈ N ∧
      ContDiffOn ℝ ∞ (fun z => p1tcPt (a z) (P z) (Q z) (k z) (q z) (dp z) (dm z)) N ∧
      ∀ z ∈ N, P1tcEq (W₀ z) (W₁ z) (sdnl_cZ (a z)) (P z) (Q z) (k z) (q z) ∧
        Complex.exp (-2 * Real.pi * dp z) = P z ∧ Complex.exp (2 * Real.pi * dm z) = Q z ∧
        (1 / (P z * Q z), a z) ∈ p1pmW := by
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
  have hFs : p1ccSm (fun z => p1tcPt (a z) (P z) (Q z) (k z) (q z) (dp z) (dm z)) z₀ :=
    hpm.prodMk ((hQ.mul hq).prodMk (hk.prodMk (hdps.prodMk hdms)))
  obtain ⟨N, hN, hNo, hzN⟩ := _root_.eventually_nhds_iff.1 (hFs.and (H.and (hWe)))
  refine ⟨N, dp, dm, hNo, hzN, fun z hz => (hN z hz).1.contDiffWithinAt, fun z hz => ?_⟩
  obtain ⟨-, h2, h3⟩ := hN z hz
  have hexp : ∀ {f : Z → ℂ}, f z₀ ≠ 0 → f z ≠ 0 → Complex.exp (2 * Real.pi *
      ((Complex.log (f z₀) + Complex.log (f z / f z₀)) / (2 * Real.pi))) = f z :=
    fun {f} h0 h1 => by
    rw [mul_div_cancel₀ _ hpi, Complex.exp_add, Complex.exp_log h0,
      Complex.exp_log (div_ne_zero h1 h0), mul_div_cancel₀ _ h0]
  refine ⟨h2, ?_, hexp hQ0 h2.Q_ne, h3⟩
  rw [← hexp hP0 h2.P_ne]; congr 1; rw [hdp]; ring

/-- The scaling in the coordinate `1/χ`. -/
lemma p1nc1Sc_U {c : ℂ} (hc : c ≠ 0) (w : ℂ) : p1nc1Sc c (p1ttU (c * w)) = p1ttU w := by
  by_cases hw : w = 0
  · rw [hw, mul_zero, p1ttU_zero, p1nc1Sc_neg]
  · rw [p1ttU_of (mul_ne_zero hc hw), p1ttU_of hw, p1nc1Sc_chi hc]
    congr 1; field_simp

section Alg

variable {p₀ p₁ κ δ β l : ℂ}

/-- The equations of the domain maps for the exchange of the two marked points. -/
lemma p1nc1_swap_eq (hβ : β = -κ * (kI - mI * κ * δ)) (hl : l * (1 + β) = 1 + δ)
    (h2 : 1 + δ ≠ 0) (h3 : 1 / l - β ≠ 0) (h4 : mI * (1 / l) - β ≠ 0)
    (h5 : 1 - β * δ ≠ 0) :
    P1tcEq 1 ((1 + mI * (-δ / l)) / (mI * (1 / l) - β)) κ (1 / l) (-1) (-δ / l)
      (kI - mI * κ * δ) := by
  have hl0 : l ≠ 0 := fun h => h2 (by rw [← hl, h, zero_mul])
  have e : κ * (kI - mI * κ * δ) = -β := by rw [hβ]; ring
  refine ⟨one_div_ne_zero hl0, by norm_num, by rwa [e, ← sub_eq_add_neg],
    by rwa [e, ← sub_eq_add_neg], ?_, ?_, ?_⟩
  · have : (kI - mI * κ * δ) * (-δ / l * κ / (1 / l)) = β * δ := by
      rw [show -δ / l * κ / (1 / l) = -δ * κ by field_simp]
      linear_combination -δ * e
    rwa [this]
  · rw [e, one_mul]
    field_simp
    linear_combination hl
  · rw [e, ← sub_eq_add_neg, div_mul_cancel₀ _ h4]

/-- The value of `D_B` at `1/c′`, `i/c′`. -/
lemma p1nc1_swap_val (hl0 : l ≠ 0) {c' : ℂ}
    (hd : p₀ + δ ≠ 0) (hb : 1 + β * p₀ ≠ 0) (h5 : 1 - β * δ ≠ 0)
    (hc' : c' = (p₀ + δ) / (l * (1 + β * p₀))) :
    1 / l * (1 / c') - β ≠ 0 ∧ 1 + -δ / l * (1 / c') = p₀ * (1 / l * (1 / c') - β) := by
  have e : 1 / l * (1 / c') - β = (1 - β * δ) / (p₀ + δ) := by
    rw [hc']; field_simp; ring
  refine ⟨by rw [e]; exact div_ne_zero h5 hd, ?_⟩
  rw [e, hc']; field_simp; ring

end Alg

/-- **The germ of the domain maps** for the exchange of the two marked points, at
`z = (c, a, w₀, w₁)`. -/
theorem p1nc1_swap_germ {c₀ w₀ w₁ : ℂ} (hc : c₀ ≠ 0) (hw : w₀ ≠ w₁)
    (hF : kI + c₀ * (mI * w₁ - w₀) ≠ 0) :
    ∃ (N : Set (ℂ × ℂ × ℂ × ℂ)) (F : ℂ × ℂ × ℂ × ℂ → ℂ × P1tcW) (C : ℂ × ℂ × ℂ × ℂ → ℂ),
      IsOpen N ∧ (c₀, (0 : ℂ), w₀, w₁) ∈ N ∧ ContDiffOn ℝ ∞ F N ∧ ContDiffOn ℝ ∞ C N ∧
      (F (c₀, (0 : ℂ), w₀, w₁)).1 = 0 ∧
      C (c₀, (0 : ℂ), w₀, w₁) = mI * c₀ * (w₁ - w₀) / (kI + c₀ * (mI * w₁ - w₀)) ∧
      ∀ z ∈ N, F z ∈ p1ttLa p1tcK1 p1tcK2 ∧ p1tcB (F z) = z.2.1 ∧ (z.2.1 = 0 ↔ (F z).1 = 0) ∧
        z.1 ≠ 0 ∧ C z ≠ 0 ∧ p1tcD (F z) (pt 0) = pt 0 ∧
        p1tcD (F z) (nodeU_chart.symm (1 / C z)) = p1ttU (z.1 * z.2.2.1) ∧
        p1tcD (F z) (nodeU_chart.symm (mI / C z)) = p1ttU (z.1 * z.2.2.2) ∧
        p1tcC (F z) (pt 0) = pt 1 ∧ p1tcC (F z) (pt 1) = pt 0 := by
  set z₀ : ℂ × ℂ × ℂ × ℂ := (c₀, (0 : ℂ), w₀, w₁) with hz₀
  have hk := p1cc_kI_ne
  have hI := Complex.I_ne_zero
  have scl : ∀ {f : ℂ × ℂ × ℂ × ℂ → ℂ}, ContDiff ℝ ∞ f → p1ccSm f z₀ := p1ccSm.of_contDiff
  have hcs : p1ccSm (fun z : ℂ × ℂ × ℂ × ℂ => z.1) z₀ := scl (by fun_prop)
  have has : p1ccSm (fun z : ℂ × ℂ × ℂ × ℂ => z.2.1) z₀ := scl (by fun_prop)
  have hκs : p1ccSm (fun z : ℂ × ℂ × ℂ × ℂ => sdnl_cZ z.2.1) z₀ := p1tc_cs has
  have hp0 : p1ccSm (fun z : ℂ × ℂ × ℂ × ℂ => z.1 * z.2.2.1) z₀ := scl (by fun_prop)
  have hp1 : p1ccSm (fun z : ℂ × ℂ × ℂ × ℂ => z.1 * z.2.2.2) z₀ := scl (by fun_prop)
  have cst := fun x : ℂ => p1ccSm.const (E := ℂ × ℂ × ℂ × ℂ) (x := z₀) x
  have hκ0 : sdnl_cZ z₀.2.1 = 0 := sdnl_cZ_zero
  -- the quadratic equation for `δ`
  set κ : ℂ × ℂ × ℂ × ℂ → ℂ := fun z => sdnl_cZ z.2.1 with hκ
  set p : ℂ × ℂ × ℂ × ℂ → ℂ := fun z => z.1 * z.2.2.1 with hp
  set r : ℂ × ℂ × ℂ × ℂ → ℂ := fun z => z.1 * z.2.2.2 with hr
  set A : ℂ × ℂ × ℂ × ℂ → ℂ := fun z => κ z ^ 2 * (mI * r z + p z) with hA
  set b : ℂ × ℂ × ℂ × ℂ → ℂ := fun z =>
    kI - κ z * kI * (r z - mI * p z) + κ z ^ 2 * (kI * 0 + (1 + mI) * (p z * r z)) with hb
  set g : ℂ × ℂ × ℂ × ℂ → ℂ := fun z =>
    p z - mI * r z - κ z * kI * (kI * (p z * r z)) with hg
  have hAs : p1ccSm A z₀ := hκs.sq.mul (((cst mI).mul hp1).add hp0)
  have hbs : p1ccSm b z₀ := ((cst kI).sub ((hκs.mul (cst kI)).mul
    (hp1.sub ((cst mI).mul hp0)))).add (hκs.sq.mul ((cst (kI * 0)).add
      ((cst (1 + mI)).mul (hp0.mul hp1))))
  have hgs : p1ccSm g z₀ := (hp0.sub ((cst mI).mul hp1)).sub
    ((hκs.mul (cst kI)).mul ((cst kI).mul (hp0.mul hp1)))
  have hκz : κ z₀ = 0 := hκ0
  have hA0 : A z₀ = 0 := by simp only [hA, hκz]; ring
  have hb0 : b z₀ = kI := by simp only [hb, hκz]; ring
  have hg0 : g z₀ = p z₀ - mI * r z₀ := by simp only [hg, hκz, zero_mul, sub_zero]
  set d₀ : ℂ := (mI * r z₀ - p z₀) / kI with hd₀
  obtain ⟨ε, hεs, hε0, hεq⟩ := p1cc_quad_root (qa := A) (qb := fun z => 2 * (A z * d₀) + b z)
    (qc := fun z => A z * d₀ ^ 2 + b z * d₀ + g z) hAs
    (((cst 2).mul (hAs.mul (cst d₀))).add hbs)
    (((hAs.mul (cst (d₀ ^ 2))).add (hbs.mul (cst d₀))).add hgs)
    (by simp only [hA0, hb0]; rw [zero_mul, mul_zero, zero_add]; exact hk)
    (by simp only [hA0, hb0, hg0]; rw [hd₀, mul_div_cancel₀ _ hk]; ring)
  set δ : ℂ × ℂ × ℂ × ℂ → ℂ := fun z => d₀ + ε z with hδ
  have hδs : p1ccSm δ z₀ := (cst d₀).add hεs
  have hδ0 : δ z₀ = d₀ := by simp only [hδ, hε0, add_zero]
  set q : ℂ × ℂ × ℂ × ℂ → ℂ := fun z => kI - mI * κ z * δ z with hq
  have hqs : p1ccSm q z₀ := (cst kI).sub (((cst mI).mul hκs).mul hδs)
  set β : ℂ × ℂ × ℂ × ℂ → ℂ := fun z => -κ z * q z with hβ
  have hβs : p1ccSm β z₀ := hκs.neg.mul hqs
  have hβ0 : β z₀ = 0 := by simp only [hβ, hκz]; ring
  have hpz : p z₀ = c₀ * w₀ := rfl
  have hrz : r z₀ = c₀ * w₁ := rfl
  have hd1 : 1 + d₀ = (kI + c₀ * (mI * w₁ - w₀)) / kI := by
    rw [hd₀, hpz, hrz]; field_simp
  have hd1' : 1 + d₀ ≠ 0 := by rw [hd1]; exact div_ne_zero hF hk
  have h1b : (fun z => 1 + β z) z₀ ≠ 0 := by simp only [hβ0, add_zero]; exact one_ne_zero
  set l : ℂ × ℂ × ℂ × ℂ → ℂ := fun z => (1 + δ z) / (1 + β z) with hl
  have hls : p1ccSm l z₀ := ((cst 1).add hδs).div ((cst 1).add hβs) h1b
  have hl0 : l z₀ = 1 + d₀ := by simp only [hl, hδ0, hβ0, add_zero, div_one]
  have hl0' : l z₀ ≠ 0 := by rw [hl0]; exact hd1'
  have hPs : p1ccSm (fun z => 1 / l z) z₀ := (cst 1).div hls hl0'
  have hks : p1ccSm (fun z => -δ z / l z) z₀ := hδs.neg.div hls hl0'
  have e1 : p z₀ + d₀ = mI * c₀ * (w₁ - w₀) / kI := by
    rw [hd₀, hpz, hrz]; field_simp; ring
  have e1' : p z₀ + d₀ ≠ 0 := by
    rw [e1]; exact div_ne_zero (mul_ne_zero (mul_ne_zero hI hc) (sub_ne_zero.2 hw.symm)) hk
  have e2 : r z₀ + d₀ = c₀ * (w₁ - w₀) / kI := by
    rw [hd₀, hpz, hrz]; field_simp; ring
  have e2' : r z₀ + d₀ ≠ 0 := by
    rw [e2]; exact div_ne_zero (mul_ne_zero hc (sub_ne_zero.2 hw.symm)) hk
  have hev : ∀ᶠ z in 𝓝 z₀, z.1 ≠ 0 ∧ 1 + β z ≠ 0 ∧ 1 + δ z ≠ 0 ∧ 1 / l z - β z ≠ 0 ∧
      mI * (1 / l z) - β z ≠ 0 ∧ 1 - β z * δ z ≠ 0 ∧ p z + δ z ≠ 0 ∧ r z + δ z ≠ 0 ∧
      1 + β z * p z ≠ 0 ∧ 1 + β z * r z ≠ 0 := by
    have ne : ∀ {f : ℂ × ℂ × ℂ × ℂ → ℂ}, p1ccSm f z₀ → f z₀ ≠ 0 → ∀ᶠ z in 𝓝 z₀, f z ≠ 0 :=
      fun hf h => hf.cont.eventually_ne h
    have hn := one_div_ne_zero hl0'
    refine (ne hcs hc).and ((ne ((cst 1).add hβs) h1b).and ((ne ((cst 1).add hδs) ?_).and
      ((ne (hPs.sub hβs) ?_).and ((ne (((cst mI).mul hPs).sub hβs) ?_).and
      ((ne ((cst 1).sub (hβs.mul hδs)) ?_).and ((ne (hp0.add hδs) ?_).and
      ((ne (hp1.add hδs) ?_).and ((ne ((cst 1).add (hβs.mul hp0)) ?_).and
      (ne ((cst 1).add (hβs.mul hp1)) ?_)))))))))
    · simp only [hδ0]; exact hd1'
    · simp only [hβ0, sub_zero]; exact hn
    · simp only [hβ0, sub_zero]; exact mul_ne_zero hI hn
    · simp only [hβ0, zero_mul, sub_zero]; exact one_ne_zero
    · simp only [hδ0]; exact e1'
    · simp only [hδ0]; exact e2'
    · simp only [hβ0, zero_mul, add_zero]; exact one_ne_zero
    · simp only [hβ0, zero_mul, add_zero]; exact one_ne_zero
  have hEq : ∀ᶠ z in 𝓝 z₀, P1tcEq ((fun _ => 1) z)
      ((fun z => (1 + mI * (-δ z / l z)) / (mI * (1 / l z) - β z)) z) (sdnl_cZ z.2.1)
      ((fun z => 1 / l z) z) ((fun _ => -1) z) ((fun z => -δ z / l z) z) (q z) := by
    filter_upwards [hev] with z hz
    obtain ⟨-, h1, h2, h3, h4, h5, -⟩ := hz
    exact p1nc1_swap_eq rfl (div_mul_cancel₀ _ h1) h2 h3 h4 h5
  obtain ⟨N, dp, dm, hNo, hzN, hFs, hN⟩ := p1nc1_germ has hPs (cst (-1)) hks hqs rfl hEq
  set C : ℂ × ℂ × ℂ × ℂ → ℂ := fun z => (p z + δ z) / (l z * (1 + β z * p z)) with hC
  have hCs : p1ccSm C z₀ := (hp0.add hδs).div (hls.mul ((cst 1).add (hβs.mul hp0)))
    (mul_ne_zero hl0' (by simp only [hβ0, zero_mul, add_zero]; exact one_ne_zero))
  obtain ⟨N', hN', hNo', hzN'⟩ := _root_.eventually_nhds_iff.1 (hCs.and (hev.and hεq))
  refine ⟨N ∩ N', fun z => p1tcPt z.2.1 (1 / l z) (-1) (-δ z / l z) (q z) (dp z) (dm z), C,
    hNo.inter hNo', ⟨hzN, hzN'⟩, hFs.mono inter_subset_left,
    fun z hz => (hN' z hz.2).1.contDiffWithinAt, p1pm_zero _, ?_, fun z hz => ?_⟩
  · change (p z₀ + δ z₀) / (l z₀ * (1 + β z₀ * p z₀)) = _
    rw [hδ0, hβ0, hl0, zero_mul, add_zero, mul_one, e1, hd1]
    field_simp
  · obtain ⟨h, x1, x2, x3⟩ := hN z hz.1
    obtain ⟨-, ⟨hz1, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hquad⟩ := hN' z hz.2
    obtain ⟨y1, y2, -⟩ := h.par x1 x2 x3
    have hlz : l z ≠ 0 := div_ne_zero h2 h1
    have hκβ : sdnl_cZ z.2.1 * q z = -β z := by
      change κ z * q z = -(-κ z * q z); ring
    -- the equation of `δ`
    have hδq : (1 + β z * r z) * (p z + δ z) = mI * ((1 + β z * p z) * (r z + δ z)) := by
      have hβz : β z = -κ z * (kI - mI * κ z * δ z) := rfl
      have hq' : A z * δ z ^ 2 + b z * δ z + g z = 0 := by
        have : δ z = d₀ + ε z := rfl
        rw [this]; linear_combination hquad
      rw [hβz]
      simp only [hA, hb, hg] at hq'
      linear_combination hq' - (κ z ^ 2 * δ z * (p z * r z) +
        κ z ^ 2 * δ z ^ 2 * p z) * Complex.I_sq
    obtain ⟨v1, v2⟩ := p1nc1_swap_val (p₀ := p z) (δ := δ z) (β := β z) (l := l z) hlz h6 h8 h5
      (c' := C z) rfl
    have hC2 : C z = mI * ((r z + δ z) / (l z * (1 + β z * r z))) := by
      change (p z + δ z) / (l z * (1 + β z * p z)) = _
      rw [← mul_div_assoc, div_eq_div_iff (mul_ne_zero hlz h8) (mul_ne_zero hlz h9)]
      linear_combination l z * hδq
    obtain ⟨v3, v4⟩ := p1nc1_swap_val (p₀ := r z) (δ := δ z) (β := β z) (l := l z) hlz h7 h9 h5
      (c' := (r z + δ z) / (l z * (1 + β z * r z))) rfl
    have hC3 : 1 / ((r z + δ z) / (l z * (1 + β z * r z))) = mI / C z := by
      have h := mul_div_mul_left 1 ((r z + δ z) / (l z * (1 + β z * r z))) hI
      rw [mul_one] at h
      rw [hC2, h]
    rw [hC3] at v3 v4
    refine ⟨h.mem_La x1 x2 x3, y1, y2, hz1, div_ne_zero h6 (mul_ne_zero hlz h8), ?_, ?_, ?_, ?_, ?_⟩
    · exact (h.pt0 x1 x2 x3).trans p1ttU_one
    · exact h.val x1 x2 x3 (by rw [hκβ, ← sub_eq_add_neg]; exact v1)
        (by rw [hκβ, ← sub_eq_add_neg]; exact v2)
    · exact h.val x1 x2 x3 (by rw [hκβ, ← sub_eq_add_neg]; exact v3)
        (by rw [hκβ, ← sub_eq_add_neg]; exact v4)
    · have hm := h.mark x1 x2 x3 (u := 1) (w := -mI) (by
        have e : -δ z / l z * sdnl_cZ z.2.1 / (1 / l z) = -δ z * κ z := by
          simp only [hκ]; field_simp
        rw [e]; simp only [hq]; ring)
      rwa [p1ttU_one, p1ttU_negI] at hm
    · have hm := h.mark x1 x2 x3 (u := -mI) (w := 1) (by
        have e : -δ z / l z * sdnl_cZ z.2.1 / (1 / l z) = -δ z * κ z := by
          simp only [hκ]; field_simp
        rw [e]; simp only [hq]; ring)
      rwa [p1ttU_one, p1ttU_negI] at hm

/-- **The domain maps for the exchange of the two marked points.** -/
theorem p1nc1_dom_swap {S : ScBanach} {U : Set (S 0)} (hU : IsOpen U) {s₀ : S 0} (hs₀ : s₀ ∈ U)
    {a c : S 0 → ℂ} {w : S 0 → ℂ × ℂ} (has : IsScSmooth (F := ScBanach.const ℂ) U a)
    (hcs : IsScSmooth (F := ScBanach.const ℂ) U c)
    (hws : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) U w) (hc : ∀ s ∈ U, c s ≠ 0)
    (ha₀ : a s₀ = 0) (hw : (w s₀).1 ≠ (w s₀).2) {e f : p1Conf3} {c₀' : ℂ} (hc₀' : c₀' ≠ 0)
    (he2 : p1Mob e (pt 2) = pt 2) (h0 : p1Mob e (pt 0) = p1ttU (w s₀).1)
    (h1 : p1Mob e (pt 1) = p1ttU (w s₀).2)
    (hcc : p1Mob e (nodeU_chart.symm c₀') = nodeU_chart.symm (c s₀))
    (hf2 : p1Mob f (pt 2) = pt 2) (hf0 : p1Mob f (pt 0) = pt 1) (hf1 : p1Mob f (pt 1) = pt 0) :
    ∃ (V : Set (S 0)) (P : S 0 → ℂ × P1tcW) (c' : S 0 → ℂ), V ⊆ U ∧
      P1ncDom V s₀ a c w e f c₀' P c' := by
  have hI := Complex.I_ne_zero
  have hUd := p1nsi_isScDomain hU
  obtain ⟨b1, b2, -⟩ := p1nc1_base hw he2 h0 h1 (hc s₀ hs₀) hc₀' hcc
  have hd : (w s₀).2 - (w s₀).1 ≠ 0 := sub_ne_zero.2 hw.symm
  have hX : (p1mxAB' (w s₀).1 (w s₀).2).1 + (p1mxAB' (w s₀).1 (w s₀).2).2 * c s₀ =
      (kI + c s₀ * (mI * (w s₀).2 - (w s₀).1)) / (mI * ((w s₀).2 - (w s₀).1)) := by
    rw [p1mxAB']
    field_simp
    ring
  have hF : kI + c s₀ * (mI * (w s₀).2 - (w s₀).1) ≠ 0 := fun h => b1 (by rw [hX, h, zero_div])
  obtain ⟨N, F, C, hNo, hN₀, hFs, hCs, hF0, hC0, hN⟩ := p1nc1_swap_germ (hc s₀ hs₀) hw hF
  have hz₀ : (c s₀, a s₀, (w s₀).1, (w s₀).2) = (c s₀, (0 : ℂ), (w s₀).1, (w s₀).2) := by rw [ha₀]
  have hzs : IsScSmooth (F := ScBanach.const (ℂ × ℂ × ℂ × ℂ)) U
      fun s => (c s, a s, (w s).1, (w s).2) := by
    have e1 := p1cc_sm_comp (f := fun v : ℂ => (v, (0 : ℂ), (0 : ℂ), (0 : ℂ)))
      (by fun_prop) hU hcs
    have e2 := p1cc_sm_comp (f := fun v : ℂ => ((0 : ℂ), v, (0 : ℂ), (0 : ℂ)))
      (by fun_prop) hU has
    have e3 := p1cc_sm_comp (f := fun v : ℂ × ℂ => ((0 : ℂ), (0 : ℂ), v.1, v.2))
      (by fun_prop) hU hws
    refine IsScSmooth.congr hUd (fun s _ => ?_) ((e1.add hUd e2).add hUd e3)
    change (c s + 0 + 0, 0 + a s + 0, 0 + 0 + (w s).1, 0 + 0 + (w s).2) = _
    simp only [add_zero, zero_add]
  have hzc : ContinuousOn (fun s => (c s, a s, (w s).1, (w s).2)) U :=
    hzs.isSc1.isSc0.continuousOn_base
  set V := U ∩ (fun s => (c s, a s, (w s).1, (w s).2)) ⁻¹' N with hV
  have hVo : IsOpen V := hzc.isOpen_inter_preimage hU hNo
  have hVd := p1nsi_isScDomain hVo
  have hsV : s₀ ∈ V := ⟨hs₀, (congrArg (· ∈ N) hz₀).mpr hN₀⟩
  have hzV := hzs.of_subset hVd inter_subset_left
  have hPz : (F (c s₀, a s₀, (w s₀).1, (w s₀).2)).1 = 0 := by rw [hz₀]; exact hF0
  have hCb : C (c s₀, a s₀, (w s₀).1, (w s₀).2) = c₀' := by
    rw [hz₀, hC0, ← b2, p1mxC1, hX, div_div_eq_mul_div]
    congr 1; ring
  -- the values of `D_A`
  have hA : ∀ s ∈ V, ∀ t v : ℂ, p1tcD (F (c s, a s, (w s).1, (w s).2))
      (nodeU_chart.symm (t / C (c s, a s, (w s).1, (w s).2))) = p1ttU (c s * v) →
      p1Mob (p1ncDA (F (c s, a s, (w s).1, (w s).2)) (c s) (C (c s, a s, (w s).1, (w s).2)))
        (nodeU_chart.symm t) = p1ttU v := fun s hs t v h => by
    obtain ⟨h1, -, -, h4, h5, -⟩ := hN _ hs.2
    have e := p1ncDA_scale h1 h4 h5 (nodeU_chart.symm (t / C (c s, a s, (w s).1, (w s).2)))
    rw [p1nc1Sc_chi h5, mul_div_cancel₀ _ h5, h, p1nc1Sc_U h4] at e
    exact e
  have hA0 : ∀ s ∈ V, p1Mob (p1ncDA (F (c s, a s, (w s).1, (w s).2)) (c s)
      (C (c s, a s, (w s).1, (w s).2))) (pt 0) = p1ttU (w s).1 := fun s hs => by
    rw [← nodeSa_chi_symm_one]; exact hA s hs 1 _ (hN _ hs.2).2.2.2.2.2.2.1
  have hA1 : ∀ s ∈ V, p1Mob (p1ncDA (F (c s, a s, (w s).1, (w s).2)) (c s)
      (C (c s, a s, (w s).1, (w s).2))) (pt 1) = p1ttU (w s).2 := fun s hs => by
    rw [← nodeSa_chi_symm_I]; exact hA s hs mI _ (hN _ hs.2).2.2.2.2.2.2.2.1
  obtain ⟨n1, -, -, n4, n5, -, -, -, n9, n10⟩ := hN _ hsV.2
  refine ⟨V, fun s => F (c s, a s, (w s).1, (w s).2), fun s => C (c s, a s, (w s).1, (w s).2),
    inter_subset_left,
    { isOpen := hVo
      mem := hsV
      P_smooth := p1nex_isScSmooth_contDiffOn_comp hVd hzV hNo (fun s hs => hs.2) hFs
      c_smooth := hcs.of_subset hVd inter_subset_left
      c'_smooth := p1nex_isScSmooth_contDiffOn_comp hVd hzV hNo (fun s hs => hs.2) hCs
      c_ne := fun s hs => hc s hs.1
      c'_ne := fun s hs => (hN _ hs.2).2.2.2.2.1
      P_zero := hPz
      P_la := fun s hs => (hN _ hs.2).1
      P_B := fun s hs => (hN _ hs.2).2.1
      zero := fun s hs => (hN _ hs.2).2.2.1
      c'_base := hCb
      DA_base := congrFun (p1tt_mob_ext fun i => ?_)
      DC_base := congrFun (p1tt_mob_ext fun i => ?_)
      A0 := hA0
      A1 := hA1
      B0 := fun s hs => (hN _ hs.2).2.2.2.2.2.1
      C0 := fun s hs => ((hN _ hs.2).2.2.2.2.2.2.2.2.1).trans hf0.symm
      C1 := fun s hs => ((hN _ hs.2).2.2.2.2.2.2.2.2.2).trans hf1.symm }⟩
  · fin_cases i
    · exact (hA0 s₀ hsV).trans h0.symm
    · exact (hA1 s₀ hsV).trans h1.symm
    · have h := p1ncDA_scale n1 n4 n5 (pt 2)
      rw [p1nc1Sc_pt2, p1tcD, p1tt_cf_zero_at hPz, p1nc1Sc_pt2] at h
      exact h.trans he2.symm
  · fin_cases i
    · exact n9.trans hf0.symm
    · exact n10.trans hf1.symm
    · refine Eq.trans ?_ hf2.symm
      change p1tcC _ (pt 2) = pt 2
      rw [← nodeSa_chi_symm_zero, p1tcC, p1tt_cg_chi n1
        (by rw [mul_zero, add_zero]; exact one_ne_zero),
        hPz, sdnl_cZ_zero]
      congr 1; ring

/-- **The domain maps of a transition near one node**, for `f = id` and for the exchange `f` of the
two marked points of the ghost sphere. -/
theorem p1nc1_dom {S : ScBanach} {U : Set (S 0)} (hU : IsOpen U) {s₀ : S 0} (hs₀ : s₀ ∈ U)
    {a c : S 0 → ℂ} {w : S 0 → ℂ × ℂ} (has : IsScSmooth (F := ScBanach.const ℂ) U a)
    (hcs : IsScSmooth (F := ScBanach.const ℂ) U c)
    (hws : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) U w) (hc : ∀ s ∈ U, c s ≠ 0)
    (ha₀ : a s₀ = 0) (hw : (w s₀).1 ≠ (w s₀).2) {e f : p1Conf3} {c₀' : ℂ} (hc₀' : c₀' ≠ 0)
    (he2 : p1Mob e (pt 2) = pt 2) (h0 : p1Mob e (pt 0) = p1ttU (w s₀).1)
    (h1 : p1Mob e (pt 1) = p1ttU (w s₀).2)
    (hcc : p1Mob e (nodeU_chart.symm c₀') = nodeU_chart.symm (c s₀))
    (hf2 : p1Mob f (pt 2) = pt 2) (hf : (p1Mob f (pt 0) = pt 0 ∧ p1Mob f (pt 1) = pt 1) ∨
      (p1Mob f (pt 0) = pt 1 ∧ p1Mob f (pt 1) = pt 0)) :
    ∃ (V : Set (S 0)) (P : S 0 → ℂ × P1tcW) (c' : S 0 → ℂ), V ⊆ U ∧
      P1ncDom V s₀ a c w e f c₀' P c' := by
  rcases hf with ⟨f0, f1⟩ | ⟨f0, f1⟩
  · refine p1nc1_dom_id hU hs₀ has hcs hws hc ha₀ hw hc₀' he2 h0 h1 hcc fun y => ?_
    have h : p1Mob f = p1Mob p1Std := p1tt_mob_ext fun i => by
      rw [p1Mob_std]; fin_cases i <;> assumption
    rw [h, p1Mob_std]
  · exact p1nc1_dom_swap hU hs₀ has hcs hws hc ha₀ hw hc₀' he2 h0 h1 hcc hf2 f0 f1

end GWMemoir
