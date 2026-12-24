import GWMemoir.General.ContractionFormNeckRep
import GWMemoir.General.GoodDataWithinRadius
import GWMemoir.General.RegularityExponential

/-!
# Short vectors and the part of first order of the Cauchy–Riemann operator

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.6 (5), p. 82, and Proposition 4.23, pp. 119–121.

For a vector `x = (q, w)` let `M_x = Γ(exp_q w, q)⁻¹ ∘ T exp_q(w)`.  The derivative of the Cauchy–Riemann section at a section with
the value `w` has the part of first order `½ M_x (∂_s + 𝒥 ∂_t)`, `𝒥 = M_x⁻¹ J(q) M_x`.

* **`ExpRadius.isUnit_dex`**: the derivative of `exp` along the fibre is invertible at the vectors shorter than the radius.
* `IsTightVec`: `Γ` and `M_x` are invertible and `𝒥` is close to `J(q)` in the metric.
* **`exists_tightRadius`**: on a closed manifold there is a radius, depending on `J`, `exp` and the metric only, such that this
  holds for all shorter vectors.
* `IsTightVec.mem_leadDom`, **`IsTightVec.norm_crStr_lt`**: the consequences in the charts in which the metric is flat.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold
open Polyfold

noncomputable section

namespace GWMemoir.General

open HolAtlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The derivative of `exp` along the fibre -/

section Radius

variable {L : LocalAddition E Q} {g : RiemMetric E Q}

/-- Multiples `t x`, `0 ≤ t ≤ 1`, are not longer than `x`. -/
lemma metricNorm_smul_le (g : RiemMetric E Q) (q : Q) (w : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    metricNorm g (⟨q, t • w⟩ : TangentBundle 𝓘(ℝ, E) Q) ≤ metricNorm g (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
  have h : metricNorm g (⟨q, t • w⟩ : TangentBundle 𝓘(ℝ, E) Q) =
      |t| * metricNorm g (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
    let B : E →L[ℝ] E →L[ℝ] ℝ := g.inner q
    have h1 : B (t • w) (t • w) = t ^ 2 * B w w := by
      rw [map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    change √(B (t • w) (t • w)) = |t| * √(B w w)
    rw [h1, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
  rw [h, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (metricNorm_nonneg g _) ht.2

/-- **The derivative of `exp_q` is invertible** at the vectors shorter than the radius of the exponential map. -/
theorem ExpRadius.isUnit_dex (ρ : ExpRadius L g) {q : Q} {w : E}
    (hw : metricNorm g (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) < ρ.ε) : IsUnit (L.dex q w) := by
  let ψ := chartAt E q
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := chartAt_mem q
  have hq : q ∈ ψ.source := mem_chart_source E q
  let F : E → Q := fun v => L.ex ⟨q, v⟩
  let G : Q → E := fun q' => vecCoord ψ (ρ.log (q, q'))
  have hfib : Continuous fun v : E => (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) :=
    FiberBundle.continuous_totalSpaceMk E (TangentSpace 𝓘(ℝ, E)) q
  have hG : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) G (F w) := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (fun q' : Q => (q, q')) (F w) :=
      contMDiffAt_const.prodMk contMDiffAt_id
    have h2 := ContMDiffAt.comp (g := ρ.log) (F w) (ρ.contMDiffAt_log (ρ.mem_target hw)) h1
    have h3 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ (fun x => vecCoord ψ x) (ρ.log (q, F w)) :=
      (contMDiffOn_vecCoord hψ).contMDiffAt ((isOpen_over ψ).mem_nhds (by
        change (ρ.log (q, F w)).proj ∈ ψ.source
        rw [show ρ.log (q, F w) = ⟨q, w⟩ from ρ.log_ex hw]; exact hq))
    exact (ContMDiffAt.comp (g := fun x => vecCoord ψ x) (F w) h3 h2).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) F w := by
    have e : F = fun v => L.ex (tvec ψ (ψ q, rd ψ q v)) := funext fun v =>
      congrArg L.ex (tvec_read hψ hq v).symm
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E × E) ∞ (fun v : E => (ψ q, rd ψ q v)) w :=
      (contDiff_const.prodMk (rd ψ q).contDiff).contMDiff.contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (fun p => L.ex (tvec ψ p)) (ψ q, rd ψ q w) :=
      ContMDiffAt.comp (g := L.ex) (ψ q, rd ψ q w) (contMDiffAt_ex_of_mem L (by
        change tvec ψ (ψ q, rd ψ q w) ∈ L.O; rw [tvec_read hψ hq]; exact ρ.subset _ hw))
        (contMDiffAt_tvec hψ (ψ.map_source hq))
    rw [e]
    exact (ContMDiffAt.comp (g := fun p => L.ex (tvec ψ p)) w h2 h1).mdifferentiableAt (by simp)
  have hev : (fun v => G (F v)) =ᶠ[𝓝 w] fun v => rd ψ q v := by
    filter_upwards [((continuous_metricNorm g).comp hfib).continuousAt.eventually_lt continuousAt_const hw]
      with v hv
    exact congrArg (vecCoord ψ) (ρ.log_ex (x := ⟨q, v⟩) hv)
  have h1 := dAt_comp (g := G) (f := F) hG hF
  have h2 : (dAt (fun v : E => rd ψ q v) w : E →L[ℝ] E) = rd ψ q := by
    rw [dAt_eq_fderiv]; exact (rd ψ q).fderiv
  rw [dAt_congr hev, h2] at h1
  have hinj : Injective (L.dex q w) := fun a b hab => by
    have h3 : rd ψ q a = rd ψ q b := by
      have h4 := congrArg (dAt G (F w) : E →L[ℝ] E) hab
      exact (congrArg (fun T : E →L[ℝ] E => T a) h1).trans
        (h4.trans (congrArg (fun T : E →L[ℝ] E => T b) h1).symm)
    exact (dchartEquiv hψ hq).injective h3
  let e : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo (L.dex q w : E →ₗ[ℝ] E) hinj).toContinuousLinearEquiv
  have he : (e : E →L[ℝ] E) = L.dex q w := ContinuousLinearMap.ext fun _ => rfl
  rw [← he]
  exact ⟨⟨(e : E →L[ℝ] E), (e.symm : E →L[ℝ] E), ContinuousLinearMap.ext e.apply_symm_apply,
    ContinuousLinearMap.ext e.symm_apply_apply⟩, rfl⟩

end Radius

/-! ## 2. The matrices of the part of first order -/

section Tight

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q)

/-- The map `M_x = Γ⁻¹ ∘ T exp`. -/
def fibreMat (q : Q) (w : E) : E →L[ℝ] E := (Ring.inverse (L.transport J q w)).comp (L.dex q w)

/-- The complex structure `𝒥 = M_x⁻¹ J(q) M_x`. -/
def fibreStr (q : Q) (w : E) : E →L[ℝ] E :=
  (Ring.inverse (fibreMat J L q w)).comp ((J.J q : E →L[ℝ] E).comp (fibreMat J L q w))

/-- **The condition on the vector `(q, w)`**: `Γ` and `T exp_q(w)` are invertible, and `|(𝒥 - J) J v| ≤ ½ |v|` for `v ∈ T_q Q`. -/
structure IsTightVec (g : RiemMetric E Q) (q : Q) (w : E) : Prop where
  units : (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ transportUnits L J
  dex : IsUnit (L.dex q w)
  close : ∀ v : E, metricNorm g (⟨q, (fibreStr J L q w - J.J q) (J.J q v)⟩ : TangentBundle 𝓘(ℝ, E) Q) ≤
    1 / 2 * metricNorm g (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q)

variable {J L} {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)

lemma isUnit_fibreMat {q : Q} {w : E} (h1 : IsUnit (L.transport J q w)) (h2 : IsUnit (L.dex q w)) :
    IsUnit (fibreMat J L q w) := h1.ringInverse.mul h2

include hψ

private lemma inv_transport_congr (t : TangentBundle 𝓘(ℝ, E) Q) {q : Q} {w : TangentSpace 𝓘(ℝ, E) q}
    (h : t = ⟨q, w⟩) (b : E) : Ring.inverse (L.transport J t.proj t.2) b =
      Ring.inverse (L.transport J q w) b := by subst h; rfl

/-- `M` in a chart. -/
lemma leadMat_read {q : Q} (hq : q ∈ ψ.source) {w : E} (hO : (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ L.O) (b : E) :
    leadMat J L ψ (ψ q, rd ψ q w) (rd ψ q b) = rd ψ q (fibreMat J L q w b) := by
  have h1 : leadMat J L ψ (ψ q, rd ψ q w) (rd ψ q b) = (2 : ℝ) • ((1 / 2 : ℝ) • rd ψ (ψ.symm (ψ q))
      (Ring.inverse (L.transport J (tvec ψ (ψ q, rd ψ q w)).proj (tvec ψ (ψ q, rd ψ q w)).2)
        (dexAt L ψ (ψ q, rd ψ q w) (0, rd ψ q b)))) := rfl
  rw [h1, inv_transport_congr hψ _ (tvec_read hψ hq w), dexAt_inr hψ hq hO, ψ.left_inv hq, smul_smul]
  norm_num; rfl

/-- `𝒥` in a chart. -/
lemma crStr_read {q : Q} (hq : q ∈ ψ.source) {w : E} (hO : (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ L.O)
    (hu : IsUnit (fibreMat J L q w)) (hU : IsUnit (leadMat J L ψ (ψ q, rd ψ q w))) (b : E) :
    crStr J L ψ (ψ q, rd ψ q w) (rd ψ q b) = rd ψ q (fibreStr J L q w b) := by
  set N := leadMat J L ψ (ψ q, rd ψ q w)
  have h1 : N (rd ψ q (fibreStr J L q w b)) = readJ J ψ (ψ q) (N (rd ψ q b)) := by
    rw [leadMat_read hψ hq hO, leadMat_read hψ hq hO, readJ_apply hq, rdInv_rd hψ hq]
    exact congrArg (rd ψ q) (congrArg (fun T : E →L[ℝ] E => T (J.J q (fibreMat J L q w b)))
      (Ring.mul_inverse_cancel _ hu))
  change Ring.inverse N (readJ J ψ (ψ q) (N (rd ψ q b))) = _
  rw [← h1]
  exact congrArg (fun T : E →L[ℝ] E => T (rd ψ q (fibreStr J L q w b))) (Ring.inverse_mul_cancel _ hU)

/-- `M` is invertible in the chart if it is. -/
lemma isUnit_leadMat {q : Q} (hq : q ∈ ψ.source) {w : E} (hO : (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ L.O)
    (hu : IsUnit (fibreMat J L q w)) : IsUnit (leadMat J L ψ (ψ q, rd ψ q w)) := by
  set M := fibreMat J L q w
  let T : E →L[ℝ] E := (rd ψ q).comp ((Ring.inverse M).comp (rdInv ψ q))
  have h0 : ∀ b, leadMat J L ψ (ψ q, rd ψ q w) b = rd ψ q (M (rdInv ψ q b)) := fun b => by
    have := leadMat_read hψ hq hO (J := J) (rdInv ψ q b)
    rwa [rd_rdInv hψ hq] at this
  have h1 : ∀ b, M (Ring.inverse M b) = b := fun b =>
    congrArg (fun T : E →L[ℝ] E => T b) (Ring.mul_inverse_cancel _ hu)
  have h2 : ∀ b, Ring.inverse M (M b) = b := fun b =>
    congrArg (fun T : E →L[ℝ] E => T b) (Ring.inverse_mul_cancel _ hu)
  refine ⟨⟨leadMat J L ψ (ψ q, rd ψ q w), T, ContinuousLinearMap.ext fun b => ?_, ContinuousLinearMap.ext fun b => ?_⟩, rfl⟩
  · change leadMat J L ψ (ψ q, rd ψ q w) (rd ψ q (Ring.inverse M (rdInv ψ q b))) = b
    rw [h0, rdInv_rd hψ hq, h1, rd_rdInv hψ hq]
  · change rd ψ q (Ring.inverse M (rdInv ψ q (leadMat J L ψ (ψ q, rd ψ q w) b))) = b
    rw [h0, rdInv_rd hψ hq, h2, rd_rdInv hψ hq]

variable {g : RiemMetric E Q}

/-- The pairs of such vectors are in the domain of the coefficients. -/
theorem IsTightVec.mem_leadDom {q : Q} {w : E} (h : IsTightVec J L g q w) (hq : q ∈ ψ.source) :
    (ψ q, rd ψ q w) ∈ leadDom J L ψ := by
  refine ⟨⟨ψ.map_source hq, ?_⟩, isUnit_leadMat hψ hq h.units.1 (isUnit_fibreMat h.units.2 h.dex)⟩
  change tvec ψ (ψ q, rd ψ q w) ∈ _
  rw [tvec_read hψ hq]; exact h.units

/-- The difference of the structures in a chart. -/
lemma strDiff_read {q : Q} (hq : q ∈ ψ.source) {w : E} (hO : (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ L.O)
    (hu : IsUnit (fibreMat J L q w)) (b : E) :
    (crStr J L ψ (ψ q, rd ψ q w) - readJ J ψ (ψ q)).comp (readJ J ψ (ψ q)) (rd ψ q b) =
      rd ψ q ((fibreStr J L q w - J.J q) (J.J q b)) := by
  have h1 : readJ J ψ (ψ q) (rd ψ q b) = rd ψ q (J.J q b) := by rw [readJ_apply hq, rdInv_rd hψ hq]
  have h2 : readJ J ψ (ψ q) (rd ψ q (J.J q b)) = rd ψ q (J.J q (J.J q b)) := by rw [readJ_apply hq, rdInv_rd hψ hq]
  have h3 := crStr_read hψ hq hO hu (isUnit_leadMat hψ hq hO hu) (J.J q b)
  change crStr J L ψ (ψ q, rd ψ q w) (readJ J ψ (ψ q) (rd ψ q b)) - readJ J ψ (ψ q) (readJ J ψ (ψ q) (rd ψ q b)) = _
  rw [h1, h2]
  exact (congrArg (· - rd ψ q (J.J q (J.J q b))) h3).trans (map_sub (rd ψ q) _ _).symm

/-- **In a chart in which the metric is flat the norm is at most `½`.** -/
theorem IsTightVec.norm_crStr_le {q : Q} {w : E} (h : IsTightVec J L g q w) (hq : q ∈ ψ.source) {r : ℝ}
    (hf : IsFlatOver g ψ r) (hr : ‖ψ q‖ < r) :
    ‖(crStr J L ψ (ψ q, rd ψ q w) - readJ J ψ (ψ q)).comp (readJ J ψ (ψ q))‖ ≤ 1 / 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun b => ?_
  have h1 := h.close (rdInv ψ q b)
  rw [metricNorm_of_isFlatOver hf hq hr, metricNorm_of_isFlatOver hf hq hr] at h1
  have h2 := strDiff_read hψ hq h.units.1 (isUnit_fibreMat h.units.2 h.dex) (rdInv ψ q b)
  rw [rd_rdInv hψ hq] at h2
  rw [h2]
  refine h1.trans (le_of_eq ?_)
  change 1 / 2 * ‖rd ψ q (rdInv ψ q b)‖ = _
  rw [rd_rdInv hψ hq]

end Tight

/-! ## 3. The radius -/

section TightRadius

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) (g : RiemMetric E Q)

/-- `|c v| = |c| |v|`. -/
lemma metricNorm_smul_eq (q : Q) (w : E) (t : ℝ) : metricNorm g (⟨q, t • w⟩ : TangentBundle 𝓘(ℝ, E) Q) =
    |t| * metricNorm g (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := g.inner q
  have h1 : B (t • w) (t • w) = t ^ 2 * B w w := by
    rw [map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  change √(B (t • w) (t • w)) = |t| * √(B w w)
  rw [h1, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

/-- The condition holds near the vector `0`. -/
lemma eventually_close_fibreStr (q₀ : Q) : ∀ᶠ x in 𝓝 (⟨q₀, 0⟩ : TangentBundle 𝓘(ℝ, E) Q),
    x ∈ transportUnits L J → IsUnit (L.dex x.proj x.2) → ∀ v : E,
      metricNorm g (⟨x.proj, (fibreStr J L x.proj x.2 - J.J x.proj) (J.J x.proj v)⟩ : TangentBundle 𝓘(ℝ, E) Q) ≤
        1 / 2 * metricNorm g (⟨x.proj, v⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
  let ψ := chartAt E q₀
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := chartAt_mem q₀
  have hq₀ : q₀ ∈ ψ.source := mem_chart_source E q₀
  have ht : ψ q₀ ∈ ψ.target := ψ.map_source hq₀
  let F : E × E → E →L[ℝ] E := fun p => (crStr J L ψ p - readJ J ψ p.1).comp (readJ J ψ p.1)
  let p₀ : E × E := (ψ q₀, 0)
  have hL : p₀ ∈ leadDom J L ψ := by
    refine ⟨⟨ht, ?_⟩, by rw [leadMat_zero hψ ht]; exact isUnit_one⟩
    have h := tvec_read hψ hq₀ (0 : E)
    rw [map_zero] at h
    rw [h]
    exact ⟨L.zero_mem q₀, by
      change IsUnit (L.transport J q₀ (0 : E)); rw [show L.transport J q₀ (0 : E) = 1 from L.transport_zero J q₀]
      exact isUnit_one⟩
  have hF0 : F p₀ = 0 := by
    have h : crStr J L ψ p₀ = readJ J ψ (ψ q₀) := by
      rw [crStr, leadMat_zero hψ ht, Ring.inverse_one]; rfl
    change (crStr J L ψ p₀ - readJ J ψ (ψ q₀)).comp _ = 0
    rw [h, sub_self, ContinuousLinearMap.zero_comp]
  have hJc : ContinuousAt (fun p : E × E => readJ J ψ p.1) p₀ :=
    ContinuousAt.comp (g := readJ J ψ) (f := Prod.fst) (x := p₀) (contDiffAt_readJ J hψ ht).continuousAt continuousAt_fst
  have hFc : ContinuousAt F p₀ :=
    (((contDiffOn_crStr hψ).continuousOn.continuousAt ((isOpen_leadDom hψ).mem_nhds hL)).sub hJc).clm_comp hJc
  have htv : ∀ p : E × E, p.1 ∈ ψ.target → ContinuousAt (tvec ψ) p := fun p hp => (contMDiffAt_tvec hψ hp).continuousAt
  have key : ∀ᶠ p in 𝓝 p₀, ∀ b ∈ sphere (0 : E) 1,
      metricNorm g (tvec ψ (p.1, F p b)) < 1 / 2 * metricNorm g (tvec ψ (p.1, b)) := by
    refine (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually fun b hb => ?_
    have a1 : ContinuousAt (fun r : (E × E) × E => tvec ψ (r.1.1, F r.1 r.2)) (p₀, b) := by
      refine ContinuousAt.comp (g := tvec ψ) (f := fun r : (E × E) × E => (r.1.1, F r.1 r.2)) (x := (p₀, b)) (htv _ ht) ?_
      exact (continuousAt_fst.fst).prodMk
        ((ContinuousAt.comp (g := F) (f := Prod.fst) (x := (p₀, b)) hFc continuousAt_fst).clm_apply continuousAt_snd)
    have a2 : ContinuousAt (fun r : (E × E) × E => tvec ψ (r.1.1, r.2)) (p₀, b) :=
      ContinuousAt.comp (g := tvec ψ) (f := fun r : (E × E) × E => (r.1.1, r.2)) (x := (p₀, b)) (htv _ ht)
        ((continuousAt_fst.fst).prodMk continuousAt_snd)
    refine ((continuous_metricNorm g).continuousAt.comp a1).eventually_lt
      (continuousAt_const.mul ((continuous_metricNorm g).continuousAt.comp a2)) ?_
    change metricNorm g (tvec ψ (ψ q₀, F p₀ b)) < 1 / 2 * metricNorm g (tvec ψ (ψ q₀, b))
    have e1 : tvec ψ (ψ q₀, F p₀ b) = (⟨q₀, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
      have h := tvec_read hψ hq₀ (0 : E)
      rw [map_zero] at h
      rw [hF0]; exact h
    have e2 : tvec ψ (ψ q₀, b) = (⟨q₀, rdInv ψ q₀ b⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
      have h := tvec_read hψ hq₀ (rdInv ψ q₀ b)
      rwa [rd_rdInv hψ hq₀] at h
    have hb0 : rdInv ψ q₀ b ≠ 0 := fun h => by
      have h1 := rd_rdInv hψ hq₀ b
      rw [h, map_zero] at h1
      rw [mem_sphere_zero_iff_norm, ← h1, norm_zero] at hb
      exact zero_ne_one hb
    rw [e1, e2, metricNorm_zero]
    exact mul_pos (by norm_num) (Real.sqrt_pos.2 (g.pos q₀ _ hb0))
  have hx : ContinuousAt (fun x : TangentBundle 𝓘(ℝ, E) Q => (ψ x.proj, rd ψ x.proj x.2)) (⟨q₀, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) :=
    ((ψ.continuousAt hq₀).comp (f := fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) (x := ⟨q₀, 0⟩)
      continuous_proj'.continuousAt).prodMk
      ((contMDiffOn_vecCoord hψ).contMDiffAt ((isOpen_over ψ).mem_nhds hq₀)).continuousAt
  have hx0 : (fun x : TangentBundle 𝓘(ℝ, E) Q => (ψ x.proj, rd ψ x.proj x.2)) ⟨q₀, 0⟩ = p₀ :=
    Prod.ext rfl (map_zero (rd ψ q₀))
  filter_upwards [hx.eventually (by rw [hx0]; exact key), (isOpen_over ψ).mem_nhds (x := ⟨q₀, 0⟩) hq₀] with x h1 hq hu hd v
  obtain ⟨q, w⟩ := x
  change q ∈ ψ.source at hq
  have hM := isUnit_fibreMat hu.2 hd
  by_cases hv : v = 0
  · subst hv
    have : (fibreStr J L q w - J.J q) (J.J q (0 : E)) = (0 : E) := by
      rw [show J.J q (0 : E) = (0 : E) from map_zero (J.J q : E →L[ℝ] E)]; exact map_zero (fibreStr J L q w - J.J q)
    refine le_of_eq ((congrArg (fun z : E => metricNorm g (⟨q, z⟩ : TangentBundle 𝓘(ℝ, E) Q)) this).trans ?_)
    change metricNorm g (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) = 1 / 2 * metricNorm g (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q)
    rw [metricNorm_zero, mul_zero]
  · set c := rd ψ q v with hc
    have hc0 : ‖c‖ ≠ 0 := fun h => hv (rd_injective hψ hq (by rw [← hc, norm_eq_zero.1 h, map_zero]))
    have h2 := h1 (‖c‖⁻¹ • c) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc0])
    have e1 : tvec ψ (ψ q, ‖c‖⁻¹ • c) = (⟨q, ‖c‖⁻¹ • v⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
      have h := tvec_read hψ hq (‖c‖⁻¹ • v)
      rwa [map_smul] at h
    have e2 : tvec ψ (ψ q, F (ψ q, rd ψ q w) (‖c‖⁻¹ • c)) =
        (⟨q, ‖c‖⁻¹ • (fibreStr J L q w - J.J q) (J.J q v)⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
      have h := tvec_read hψ hq (‖c‖⁻¹ • (fibreStr J L q w - J.J q) (J.J q v))
      rw [map_smul, ← strDiff_read hψ hq hu.1 hM v] at h
      rw [map_smul]; exact h
    change metricNorm g (tvec ψ (ψ q, F (ψ q, rd ψ q w) (‖c‖⁻¹ • c))) < 1 / 2 * metricNorm g (tvec ψ (ψ q, ‖c‖⁻¹ • c)) at h2
    rw [e1, e2, metricNorm_smul_eq, metricNorm_smul_eq] at h2
    have h3 : 0 < |‖c‖⁻¹| := abs_pos.2 (inv_ne_zero hc0)
    have h4 : |‖c‖⁻¹| * metricNorm g (⟨q, (fibreStr J L q w - J.J q) (J.J q v)⟩ : TangentBundle 𝓘(ℝ, E) Q) <
        |‖c‖⁻¹| * (1 / 2 * metricNorm g (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q)) := h2.trans_eq (by ring)
    exact (lt_of_mul_lt_mul_left h4 h3.le).le

/-- **There is a radius for which all shorter vectors satisfy the conditions.**  It depends only on the closed manifold `Q`, on `J`,
the exponential map and the metric. -/
theorem exists_tightRadius [CompactSpace Q] [T2Space Q] :
    ∃ ρ : ExpRadius L g, ∀ (q : Q) (w : E), metricNorm g (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) < ρ.ε → IsTightVec J L g q w := by
  obtain ⟨ρ₁, h1⟩ := exists_radius_transportUnits J L g
  obtain ⟨ε₀, hε₀, h2⟩ := exists_expRadius L g
  obtain ⟨ε₁, hε₁, h3⟩ := exists_radius g (eventually_close_fibreStr J L g)
  have hpos : 0 < min (min ρ₁.ε ε₀) ε₁ := lt_min (lt_min ρ₁.pos hε₀) hε₁
  obtain ⟨ρ, hρ⟩ := h2 _ hpos ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨ρ, fun q w hw => ?_⟩
  have hu := h1 ⟨q, w⟩ (hw.trans_le (hρ.le.trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hd := ρ.isUnit_dex hw
  exact ⟨hu, hd, h3 ⟨q, w⟩ (hw.trans_le (hρ.le.trans (min_le_right _ _))) hu hd⟩

end TightRadius

end GWMemoir.General
