import GWMemoir.NTBundleG5Id
import GWMemoir.P1CptNeckCont
import GWMemoir.Torus4GlobM3

/-!
# The weights of a section with the identity as glued map and vanishing anti-gluing part

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the gluing and
anti-gluing (2.2)–(2.5), pp. 45–51), (4.18) and Propositions 4.7, 4.23 (the zeros of the filled
section of a chart on a tree of spheres).

On the neck of the ghost-bubble chart, with `b = β_a(s)` and `D(b) = b² + (1 - b)²` (the
determinant `γ_a` of (2.5)), the weights

* `Q(b) = b (1 - b) / D(b)` on the main sphere,
* `P(b) = (1 - b)² / D(b)` on the ghost sphere

satisfy `b + b Q(b) + (1 - b) P(b) = 1` (`g6_glue_id`: the glued reading of the identity is the
identity) and `(b - 1) Q(b) + b P(b) = 0` (`g6_anti_id`: the anti-glued part vanishes).

* `g6F β u = β(u)² / D(β(u))`; **`isCutoff_g6F`**: it is a cut-off of (2.1); the ghost weight
  read in the coordinate of the ghost neck is `g6F β (s - R/2)` (`g6P_βa_sub`);
* `g6g w = φ(χ⁻¹ w)`, the reading of the identity of `S²` in the chart `φ` at `e₂`; it is
  `ℝ`-homogeneous (`g6g_smul`), in particular odd (`g6g_neg`): `φ ∘ χ⁻¹` is the real-linear
  map `w ↦ 2 (Re w, Im w)` in the stereographic coordinates;
* `contDiff_nodeSec_b`: the cut-off `b` of the glued map is smooth on `ℂ`;
* `g6HQ`, `g6HP`: the weighted readings `Q(b(w)) φ(χ⁻¹ w)`, `P(b(w)) φ(χ⁻¹ w)`, smooth on `ℂ`,
  of norm `≤ 2|w|`, and `0` where `|w| ≥ e^{-πR}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The weights `Q` and `P` -/

/-- `D(x) = x² + (1 - x)²`. -/
def g6D (x : ℝ) : ℝ := x ^ 2 + (1 - x) ^ 2

lemma g6D_ge (x : ℝ) : 1 / 2 ≤ g6D x := by unfold g6D; nlinarith [sq_nonneg (2 * x - 1)]

lemma g6D_pos (x : ℝ) : 0 < g6D x := lt_of_lt_of_le (by norm_num) (g6D_ge x)

lemma g6D_one_sub (x : ℝ) : g6D (1 - x) = g6D x := by unfold g6D; ring

lemma contDiff_g6D : ContDiff ℝ ∞ g6D := by unfold g6D; fun_prop

/-- The main weight `Q(x) = x (1 - x) / D(x)`. -/
def g6Q (x : ℝ) : ℝ := x * (1 - x) / g6D x

/-- The ghost weight `P(x) = (1 - x)² / D(x)`. -/
def g6P (x : ℝ) : ℝ := (1 - x) ^ 2 / g6D x

lemma g6Q_zero : g6Q 0 = 0 := by simp [g6Q]

lemma g6Q_one : g6Q 1 = 0 := by simp [g6Q]

lemma g6P_zero : g6P 0 = 1 := by simp [g6P, g6D]

lemma g6P_one : g6P 1 = 0 := by simp [g6P]

lemma contDiff_g6Q : ContDiff ℝ ∞ g6Q :=
  (by fun_prop : ContDiff ℝ ∞ fun x : ℝ => x * (1 - x)).div contDiff_g6D
    fun x => (g6D_pos x).ne'

lemma contDiff_g6P : ContDiff ℝ ∞ g6P :=
  (by fun_prop : ContDiff ℝ ∞ fun x : ℝ => (1 - x) ^ 2).div contDiff_g6D
    fun x => (g6D_pos x).ne'

/-- **The glued reading of the weights**: `x + x Q(x) + (1 - x) P(x) = 1`. -/
lemma g6_glue_id (x : ℝ) : x + x * g6Q x + (1 - x) * g6P x = 1 := by
  have h := (g6D_pos x).ne'
  unfold g6Q g6P
  field_simp
  unfold g6D
  ring

/-- **The anti-glued reading of the weights**: `(x - 1) Q(x) + x P(x) = 0`. -/
lemma g6_anti_id (x : ℝ) : (x - 1) * g6Q x + x * g6P x = 0 := by
  have h := (g6D_pos x).ne'
  unfold g6Q g6P
  field_simp
  ring

lemma abs_g6Q_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |g6Q x| ≤ 1 := by
  have hD := g6D_pos x
  have h0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (by linarith [hx.2])
  rw [g6Q, abs_of_nonneg (div_nonneg h0 hD.le), div_le_one hD]
  unfold g6D; nlinarith [sq_nonneg (2 * x - 1)]

lemma abs_g6P_le (x : ℝ) : |g6P x| ≤ 1 := by
  have hD := g6D_pos x
  rw [g6P, abs_of_nonneg (div_nonneg (sq_nonneg _) hD.le), div_le_one hD]
  unfold g6D; nlinarith [sq_nonneg x]

/-! ## 2. The cut-off `g6F β` -/

/-- **The cut-off of the ghost weight**: `β(u)² / D(β(u))`. -/
def g6F (β : ℝ → ℝ) (u : ℝ) : ℝ := β u ^ 2 / g6D (β u)

lemma g6h_hasDerivAt (x : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 / g6D x) (2 * x * (1 - x) / g6D x ^ 2) x := by
  have hD : HasDerivAt g6D (2 * x - 2 * (1 - x)) x := by
    have h1 := hasDerivAt_pow 2 x
    have h2 := ((hasDerivAt_id x).const_sub 1).pow 2
    have := h1.add h2
    refine this.congr_deriv ?_
    simp; ring
  have h := (hasDerivAt_pow 2 x).div hD (g6D_pos x).ne'
  refine h.congr_deriv ?_
  have hx := (g6D_pos x).ne'
  field_simp
  unfold g6D
  ring

variable {β : ℝ → ℝ}

lemma g6_cutoff_mem_Ioo (hβ : IsCutoff β) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    β s ∈ Ioo (0 : ℝ) 1 := by
  have hanti : StrictAntiOn β (Icc (-1 : ℝ) 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc (-1) 1) hβ.continuous.continuousOn fun x hx => by
      rw [interior_Icc] at hx; exact hβ.deriv_neg x hx
  have hsI : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h1 : β s < β (-1) := hanti ⟨le_rfl, by norm_num⟩ hsI hs.1
  have h2 : β 1 < β s := hanti hsI ⟨by norm_num, le_rfl⟩ hs.2
  rw [hβ.one_of_le (-1) le_rfl] at h1
  rw [hβ.zero_of_ge le_rfl] at h2
  exact ⟨h2, h1⟩

/-- **`g6F β` is a cut-off of (2.1).** -/
theorem isCutoff_g6F (hβ : IsCutoff β) : IsCutoff (g6F β) where
  smooth := (hβ.smooth.pow 2).div (contDiff_g6D.comp hβ.smooth) fun s => (g6D_pos _).ne'
  mem s := by
    have hD := g6D_pos (β s)
    refine ⟨div_nonneg (sq_nonneg _) hD.le, (div_le_one hD).2 ?_⟩
    unfold g6D; nlinarith [sq_nonneg (1 - β s)]
  symm s := by
    have h1 : β (-s) = 1 - β s := by linarith [hβ.symm s]
    simp only [g6F, h1, g6D_one_sub]
    have hD := (g6D_pos (β s)).ne'
    field_simp
    unfold g6D
    ring
  one_of_le s hs := by
    simp only [g6F, hβ.one_of_le s hs, g6D]
    norm_num
  deriv_neg s hs := by
    have hd : HasDerivAt (g6F β) (2 * β s * (1 - β s) / g6D (β s) ^ 2 * deriv β s) s :=
      (g6h_hasDerivAt (β s)).comp s
        ((hβ.smooth.differentiable (by simp)) s).hasDerivAt
    rw [hd.deriv]
    have hb := g6_cutoff_mem_Ioo hβ hs
    have hpos : 0 < 2 * β s * (1 - β s) / g6D (β s) ^ 2 :=
      div_pos (by nlinarith [hb.1, hb.2]) (pow_pos (g6D_pos _) 2)
    exact mul_neg_of_pos_of_neg hpos (hβ.deriv_neg s hs)

/-- **The ghost weight in the coordinate of the ghost neck**:
`P(β_a(R - s)) = g6F β (s - R/2)`. -/
lemma g6P_βa_sub (hβ : IsCutoff β) (R s : ℝ) :
    g6P (Neck.βa β R (R - s)) = g6F β (s - R / 2) := by
  have h1 : Neck.βa β R (R - s) = 1 - β (s - R / 2) := by
    have := hβ.symm (s - R / 2)
    simp only [Neck.βa]
    rw [show R - s - R / 2 = -(s - R / 2) by ring]
    linarith
  rw [h1, g6P, g6F, g6D_one_sub, sub_sub_cancel]

/-! ## 3. The reading of the identity at `e₂` -/

/-- **The reading `φ(χ⁻¹ w)` of the identity** of `S²` in the chart `φ` at `e₂`. -/
def g6g (w : ℂ) : E2 := φp (nodeU_chart.symm w)

lemma contDiff_g6g : ContDiff ℝ ∞ g6g := p1ce_contDiff_phi

lemma g6g_zero : g6g 0 = 0 := by
  rw [g6g, nodeSa_chi_symm_zero, p1ng_phi_pt2]

lemma norm_g6g (w : ℂ) : ‖g6g w‖ = 2 * ‖w‖ := p1np_norm_phi_symm w

lemma g6_stereo (w : ℂ) :
    ((stereographic (norm_eq_of_mem_sphere (-(pt 2 : S2))) (nodeU_chart.symm w) :
      (ℝ ∙ ((-(pt 2 : S2) : S2) : E3))ᗮ) : E3) = WithLp.toLp 2 ![2 * w.re, 2 * w.im, 0] := by
  set v : E3 := ((-(pt 2 : S2) : S2) : E3) with hvdef
  set y : S2 := nodeU_chart.symm w with hydef
  have hv : ‖v‖ = 1 := norm_eq_of_mem_sphere _
  have hy : (y : E3) = stereoCInv (-1) w := rfl
  obtain ⟨h0, h1, h2⟩ := stereoCInv_apply (-1) w
  have hin : inner ℝ v (y : E3) = -(y : E3) 2 := by
    rw [hvdef]; simp [pt, inner_E3]
  have hP : (((ℝ ∙ v)ᗮ.orthogonalProjectionOnto (y : E3) : (ℝ ∙ v)ᗮ) : E3) =
      (y : E3) - inner ℝ v (y : E3) • v := by
    have h := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ v) (y : E3)
    rw [Submodule.starProjection_unit_singleton ℝ hv] at h
    rw [← Submodule.starProjection_apply]
    exact eq_sub_of_add_eq' h
  rw [stereographic_apply, Submodule.coe_smul, hP, hin]
  have hn : 0 < Complex.normSq w + 1 := by linarith [Complex.normSq_nonneg w]
  have hv2 : v = WithLp.toLp 2 ![0, 0, -1] := by
    rw [hvdef]; ext i; fin_cases i <;> simp [pt]
  rw [hv2]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [hy, h0, h2]
    simp
    field_simp
    ring
  · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [hy, h1, h2]
    simp
    field_simp
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [hy, h2]
    simp

/-- **`φ ∘ χ⁻¹` is `ℝ`-homogeneous**: `φ(χ⁻¹(r w)) = r φ(χ⁻¹ w)`. -/
lemma g6g_smul (r : ℝ) (w : ℂ) : g6g ((r : ℂ) * w) = r • g6g w := by
  have hv : ‖((-(pt 2 : S2) : S2) : E3)‖ = 1 := norm_eq_of_mem_sphere _
  have e : ∀ z : ℂ, g6g z = (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
      (ne_zero_of_mem_unit_sphere (-(pt 2 : S2)))).repr (stereographic hv (nodeU_chart.symm z)) :=
    fun z => by rw [g6g, extChartAt_coe]; rfl
  rw [e, e, ← map_smul]
  congr 1
  apply Subtype.ext
  rw [Submodule.coe_smul, g6_stereo, g6_stereo]
  ext i
  fin_cases i <;> simp <;> ring

/-- **`φ ∘ χ⁻¹` is additive.** -/
lemma g6g_add (w w' : ℂ) : g6g (w + w') = g6g w + g6g w' := by
  have hv : ‖((-(pt 2 : S2) : S2) : E3)‖ = 1 := norm_eq_of_mem_sphere _
  have e : ∀ z : ℂ, g6g z = (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
      (ne_zero_of_mem_unit_sphere (-(pt 2 : S2)))).repr (stereographic hv (nodeU_chart.symm z)) :=
    fun z => by rw [g6g, extChartAt_coe]; rfl
  rw [e, e, e, ← map_add]
  congr 1
  apply Subtype.ext
  rw [Submodule.coe_add, g6_stereo, g6_stereo, g6_stereo]
  ext i
  fin_cases i <;> simp <;> ring

/-- **`φ ∘ χ⁻¹` as an `ℝ`-linear map.** -/
def g6L : ℂ →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := g6g
      map_add' := g6g_add
      map_smul' := fun r w => by
        rw [RingHom.id_apply, Complex.real_smul]
        exact g6g_smul r w }

lemma g6L_apply (w : ℂ) : g6L w = g6g w := rfl

lemma g6g_mul (u w : ℂ) : g6g (u * w) = u.re • g6g w + u.im • g6g (Complex.I * w) := by
  have h : u * w = ((u.re : ℝ) : ℂ) * w + ((u.im : ℝ) : ℂ) * (Complex.I * w) := by
    conv_lhs => rw [← Complex.re_add_im u]
    ring
  rw [h, g6g_add, g6g_smul, g6g_smul]

/-- **`φ ∘ χ⁻¹` is odd.** -/
lemma g6g_neg (w : ℂ) : g6g (-w) = -g6g w := by
  have h := g6g_smul (-1) w
  rw [show ((-1 : ℝ) : ℂ) * w = -w by push_cast; ring, neg_one_smul] at h
  exact h

/-! ## 4. The cut-off `b` of the glued map, and the weighted readings -/

/-- **The cut-off `b` of the glued map is smooth on `ℂ`** (it vanishes near `0`). -/
theorem contDiff_nodeSec_b (hβ : IsCutoff β) (R : ℝ) : ContDiff ℝ ∞ (nodeSec_b β R) := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  by_cases hw : w = 0
  · subst hw
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ)
      (Real.exp_pos (-2 * Real.pi * (R / 2 + 2)))] with w hw
    rw [nodeSec_b_eq_zero hβ (by simpa using hw)]
  · exact nodeSec_contDiffAt_b hβ hw

lemma nodeSec_b_mem (hβ : IsCutoff β) (R : ℝ) (w : ℂ) : nodeSec_b β R w ∈ Icc (0 : ℝ) 1 := by
  rw [nodeSec_b]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact hβ.mem _

lemma nodeSec_b_neg (R : ℝ) (w : ℂ) : nodeSec_b β R (-w) = nodeSec_b β R w := by
  simp [nodeSec_b, norm_neg]

variable (β) in
/-- **The main reading** `Q(b(w)) φ(χ⁻¹ w)`. -/
def g6HQ (R : ℝ) (w : ℂ) : E2 := g6Q (nodeSec_b β R w) • g6g w

variable (β) in
/-- **The ghost reading** `P(b(w)) φ(χ⁻¹ w)`. -/
def g6HP (R : ℝ) (w : ℂ) : E2 := g6P (nodeSec_b β R w) • g6g w

lemma contDiff_g6HQ (hβ : IsCutoff β) (R : ℝ) : ContDiff ℝ ∞ (g6HQ β R) :=
  (contDiff_g6Q.comp (contDiff_nodeSec_b hβ R)).smul contDiff_g6g

lemma contDiff_g6HP (hβ : IsCutoff β) (R : ℝ) : ContDiff ℝ ∞ (g6HP β R) :=
  (contDiff_g6P.comp (contDiff_nodeSec_b hβ R)).smul contDiff_g6g

lemma g6HQ_zero (R : ℝ) : g6HQ β R 0 = 0 := by rw [g6HQ, g6g_zero, smul_zero]

lemma g6HP_zero (R : ℝ) : g6HP β R 0 = 0 := by rw [g6HP, g6g_zero, smul_zero]

lemma g6HQ_neg (R : ℝ) (w : ℂ) : g6HQ β R (-w) = -g6HQ β R w := by
  rw [g6HQ, g6HQ, nodeSec_b_neg, g6g_neg, smul_neg]

lemma g6HP_neg (R : ℝ) (w : ℂ) : g6HP β R (-w) = -g6HP β R w := by
  rw [g6HP, g6HP, nodeSec_b_neg, g6g_neg, smul_neg]

lemma g6HQ_far (hβ : IsCutoff β) {R : ℝ} {w : ℂ} (hw : Real.exp (-Real.pi * R) ≤ ‖w‖) :
    g6HQ β R w = 0 := by
  have hw0 : w ≠ 0 := fun h => by
    rw [h, norm_zero] at hw; linarith [Real.exp_pos (-Real.pi * R)]
  rw [g6HQ, nodeSec_b_eq_one hβ hw0 hw, g6Q_one, zero_smul]

lemma g6HP_far (hβ : IsCutoff β) {R : ℝ} {w : ℂ} (hw : Real.exp (-Real.pi * R) ≤ ‖w‖) :
    g6HP β R w = 0 := by
  have hw0 : w ≠ 0 := fun h => by
    rw [h, norm_zero] at hw; linarith [Real.exp_pos (-Real.pi * R)]
  rw [g6HP, nodeSec_b_eq_one hβ hw0 hw, g6P_one, zero_smul]

lemma norm_g6HQ_le (hβ : IsCutoff β) (R : ℝ) (w : ℂ) : ‖g6HQ β R w‖ ≤ 2 * ‖w‖ := by
  rw [g6HQ, norm_smul, Real.norm_eq_abs, norm_g6g]
  have h := abs_g6Q_le (nodeSec_b_mem hβ R w)
  nlinarith [norm_nonneg w]

lemma norm_g6HP_le (R : ℝ) (w : ℂ) : ‖g6HP β R w‖ ≤ 2 * ‖w‖ := by
  rw [g6HP, norm_smul, Real.norm_eq_abs, norm_g6g]
  have h := abs_g6P_le (nodeSec_b β R w)
  nlinarith [norm_nonneg w]

end GWMemoir
