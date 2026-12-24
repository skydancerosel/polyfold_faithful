import GWMemoir.General.ContractionFormNeckValue
import GWMemoir.General.ContractionFormReadings
import GWMemoir.General.ContractionFormGauge

/-!
# The maps on the necks of a smooth section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.4, pp. 113–117.  For a smooth section `k` along `u` the
pairs `(ψ ∘ u, Tψ k)` on the necks are the nodal values plus remainders, all of whose derivatives decay.  From some `s₁` on,
uniformly for bounded `k`, they are close to the nodal values.

* **`IsCentre.exists_neckShift`**: the number `s₁` for the sections with `‖k‖ ≤ b`.
* `nodeMapsOf`: the data `NodeMaps` of the necks which begin at `s₁`; `nodeMapsOf_glued`, `nodeMapsOf_free`: the maps are the
  glued pairs.
* `NodeCoeff.IsContractible`: `M(a, t w)` is invertible for `0 ≤ t ≤ 1`, and `M(a, 0) = 1`; `ChartCoeff.isContractible`.
* **`NodeMaps.gauge`**: the matrices `M(a, χ(s) w)` along the maps `(a, w)`, `χ = 0` for `s ≤ 3`, `χ = 1` for `s ≥ 6`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff βa glLength glTwist βa_zero βa_one)
open HolAtlas

/-! ## 1. The matrices contracted to the identity -/

section Gauge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The matrices `M(a, t w)`**, `0 ≤ t ≤ 1`, are invertible and join `M(a, w)` with the identity. -/
structure NodeCoeff.IsContractible (C : NodeCoeff E) : Prop where
  M_M' : ∀ w ∈ ball C.z C.ε, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, C.M (w.1, t • w.2) (C.M' (w.1, t • w.2) v) = v
  M'_M : ∀ w ∈ ball C.z C.ε, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, C.M' (w.1, t • w.2) (C.M (w.1, t • w.2) v) = v
  zero : ∀ w ∈ ball C.z C.ε, C.M (w.1, 0) = 1

/-- The cut-off function: `0` for `s ≤ 3`, `1` for `s ≥ 6`. -/
def gaugeCut (s : ℝ) : ℝ := Real.smoothTransition (s / 3 - 1)

lemma gaugeCut_zero {s : ℝ} (hs : s ≤ 3) : gaugeCut s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma gaugeCut_one {s : ℝ} (hs : 6 ≤ s) : gaugeCut s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma gaugeCut_mem (s : ℝ) : gaugeCut s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma contDiff_gaugeCut : ContDiff ℝ ∞ gaugeCut :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const _).sub contDiff_const)

variable {m : ℕ} {X : NodalSurface m} {C : X.nodes → NodeCoeff E} {B : Type*} (Y : NodeMaps X C B)

namespace NodeMaps

/-- The pair `(a, χ(s) w)`. -/
def cutMap (b : B) (x : nodalPts X) (p : ℝ × ℝ) : E × E :=
  ((Y.map b x p).1, gaugeCut p.1 • (Y.map b x p).2)

lemma cutMap_one {b : B} {x : nodalPts X} {p : ℝ × ℝ} (hp : 6 ≤ p.1) : Y.cutMap b x p = Y.map b x p := by
  rw [cutMap, gaugeCut_one hp, one_smul]

theorem uniSmooth_mapAll : UniSmooth (fun (_ : B × nodalPts X) _ => 1) fun q p => Y.map q.1 q.2 p := by
  classical
  refine UniSmooth.of_cover (fun _ _ => zero_le_one) (fun q => (decide (Y.gl q.1 (nodeOf q.2)) : Bool)) fun k => ?_
  cases k
  · exact (uniSmooth_map (Y := Y) (q := fun q : Y.Fr => q.1) (fun _ _ => (wt_pos _ _).le) (fun _ x => wt_le_two x)
      smooth_free).reindex fun i : {i : B × nodalPts X // decide (Y.gl i.1 (nodeOf i.2)) = false} => (⟨i.1, by simpa using i.2⟩ : Y.Fr)
  · exact (uniSmooth_map (Y := Y) (q := fun q : Y.Gl => q.1) (fun _ _ => neckWt_nonneg _ _)
      (fun q x => neckWt_le Y.ρ_pos.le q.1 x) smooth_glued).reindex
        fun i : {i : B × nodalPts X // decide (Y.gl i.1 (nodeOf i.2)) = true} => (⟨i.1, by simpa using i.2⟩ : Y.Gl)

theorem uniSmooth_cutMap : UniSmooth (fun (_ : B × nodalPts X) _ => 1) fun q p => Y.cutMap q.1 q.2 p := by
  have h1 := Y.uniSmooth_mapAll
  have h2 : UniSmooth (fun (_ : B × nodalPts X) _ => 1) fun _ (p : ℝ × ℝ) => gaugeCut p.1 := by
    have := uniSmooth_cut (ι := B × nodalPts X) contDiff_gaugeCut isClosed_univ (fun s hs => absurd (mem_univ s) hs)
      (a₁ := 3) (a₂ := 6) (c₁ := 0) (c₂ := 1) (fun s hs => gaugeCut_zero hs) (fun s hs => gaugeCut_one hs) fun _ => 0
    simp only [sub_zero] at this
    exact this.mono (fun _ _ => indicator_one_nonneg _ _) (K := 1) fun i x => by simp
  have h3 := h2.bilin (h1.clm (ContinuousLinearMap.snd ℝ E E)) (fun _ _ => zero_le_one) (fun _ _ => zero_le_one)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
  simp only [one_mul] at h3
  have h4 := ((h1.clm (ContinuousLinearMap.fst ℝ E E)).clm (ContinuousLinearMap.inl ℝ E E)).add
    (h3.clm (ContinuousLinearMap.inr ℝ E E))
  have e : (fun (q : B × nodalPts X) p => Y.cutMap q.1 q.2 p) = fun q p =>
      ContinuousLinearMap.inl ℝ E E (ContinuousLinearMap.fst ℝ E E (Y.map q.1 q.2 p)) +
        ContinuousLinearMap.inr ℝ E E ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) (gaugeCut p.1)
          (ContinuousLinearMap.snd ℝ E E (Y.map q.1 q.2 p))) := by
    funext q p; simp [cutMap]
  rw [e]; exact h4

private lemma uniSmooth_matrix {F : X.nodes → E × E → E →L[ℝ] E} (hF : ∀ n, ContDiff ℝ ∞ (F n)) :
    UniSmooth (fun (_ : B × nodalPts X) _ => 1) fun q p => F (nodeOf q.2) (Y.cutMap q.1 q.2 p) := by
  refine UniSmooth.of_cover (fun _ _ => zero_le_one) (fun q => nodeOf q.2) fun n => ?_
  have h := (Y.uniSmooth_cutMap.reindex fun i : {i : B × nodalPts X // nodeOf i.2 = n} => i.1).comp (hF n)
  have e : (fun (i : {i : B × nodalPts X // nodeOf i.2 = n}) p => F (nodeOf i.1.2) (Y.cutMap i.1.1 i.1.2 p)) =
      fun i p => F n (Y.cutMap i.1.1 i.1.2 p) := by funext i p; rw [i.2]
  rw [e]; exact h

/-- **The matrices `M(a, χ(s) w)`** along the maps `(a, w)`. -/
def gauge (hC : ∀ n, (C n).IsContractible) : GaugeData X E B where
  β := Y.β
  isCutoff := Y.isCutoff
  gl := Y.gl
  R := Y.R
  ϑ := Y.ϑ
  R_ge := Y.R_ge
  P b x p := (C (nodeOf x)).M (Y.cutMap b x p)
  P' b x p := (C (nodeOf x)).M' (Y.cutMap b x p)
  P_P' b x p v := (hC _).M_M' _ (map_mem b x p) _ (gaugeCut_mem _) v
  P'_P b x p v := (hC _).M'_M _ (map_mem b x p) _ (gaugeCut_mem _) v
  P_one b x p hp := by
    rw [cutMap, gaugeCut_zero hp, zero_smul]; exact (hC _).zero _ (map_mem b x p)
  smooth := Y.uniSmooth_matrix fun n => (C n).smooth_M
  smooth' := Y.uniSmooth_matrix fun n => (C n).smooth_M'
  P_refl b x hx p hp := by
    have hR := Y.R_ge b _ hx
    obtain ⟨h1, h2⟩ := abs_le.1 hp
    rw [cutMap_one Y (by simp only [Prod.fst_sub]; linarith), cutMap_one Y (by linarith), nodeOf_partner,
      map_partner hx]

end NodeMaps

end Gauge

/-! ## 2. The maps of a smooth section -/

section Maps

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ}

/-- **From some `s₁` on the pairs are close to the nodal values**, uniformly for bounded sections. -/
theorem IsCentre.exists_neckShift (h : IsCentre A δ) (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₁ : ℝ, 0 ≤ s₁ ∧ ∀ k : h.sections 0, ‖k‖ ≤ b → ∀ (x : nodalPts X) (p : ℝ × ℝ), s₁ - 1 ≤ p.1 →
      ‖A.neckPairRem (h.sec k) x p‖ < ε := by
  obtain ⟨C₁, hC₁⟩ := (IsCentre.uniCyl_secReads (h := h) (n := 0)
    (w := fun i : {k : h.sections 0 // ‖k‖ ≤ b} => i.1) (fun i => i.2)).exists_sup (by omega) (h.nonneg 0)
  obtain ⟨C₂, hC₂⟩ := (h.uniSmooth_neckPairRem (k := 0) (h.sections.smooth.zero_mem) 0).bound 0
  have hlim : Tendsto (fun s : ℝ => Real.exp (-(δ 0) * s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos h.pos))
  have h1 : ∀ᶠ s : ℝ in atTop, |C₁| * Real.exp (-(δ 0) * s) < ε := by
    have := hlim.const_mul |C₁|; rw [mul_zero] at this; exact this.eventually_lt_const hε
  have h2 : ∀ᶠ s : ℝ in atTop, |C₂| * Real.exp (-(δ 0) * s) < ε := by
    have := hlim.const_mul |C₂|; rw [mul_zero] at this; exact this.eventually_lt_const hε
  obtain ⟨s, hs⟩ := (h1.and (h2.and (eventually_ge_atTop 3))).exists_forall_of_atTop
  refine ⟨max s 3 + 1, by positivity, fun k hk x p hp => ?_⟩
  have hp3 : 3 ≤ p.1 := (le_max_right s 3).trans (by linarith)
  obtain ⟨k1, k2, -⟩ := hs p.1 ((le_max_left s 3).trans (by linarith))
  have hw : wt (-(δ 0)) p = Real.exp (-(δ 0) * p.1) := by rw [wt, abs_of_nonneg (by linarith)]
  have hw' : wt (δ 0) p * Real.exp (-(δ 0) * p.1) = 1 := by
    rw [wt, abs_of_nonneg (by linarith), ← Real.exp_add]; simp
  have e : A.neckPairRem (h.sec k) x p = ((A.neckPairRem (h.sec 0) x p).1,
      A.nv (h.sec k) x p - h.nodeVal 0 k x) := by
    rw [neckPairRem, neckPairRem, A.edgeCut_one x (by linarith), one_smul, one_smul]; rfl
  rw [e, Prod.norm_def, max_lt_iff]
  constructor
  · have t : ‖(A.neckPairRem (h.sec 0) x p).1‖ ≤ ‖A.neckPairRem (h.sec 0) x p‖ := norm_fst_le _
    refine (t.trans ?_).trans_lt k2
    have := hC₂ x p
    rw [norm_iteratedFDeriv_zero, hw] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  · have := hC₁ (⟨k, hk⟩, x) p
    rw [capCut_one hp3, one_smul] at this
    refine lt_of_le_of_lt ?_ k1
    calc ‖A.nv (h.sec k) x p - h.nodeVal 0 k x‖
        = ‖A.nv (h.sec k) x p - h.nodeVal 0 k x‖ * wt (δ 0) p * Real.exp (-(δ 0) * p.1) := by
          rw [mul_assoc, hw', mul_one]
      _ ≤ |C₁| * Real.exp (-(δ 0) * p.1) :=
          mul_le_mul_of_nonneg_right (this.trans (le_abs_self _)) (Real.exp_pos _).le

/-- The cut-off function: `0` for `s ≤ -1`, `1` for `s ≥ 0`. -/
def startCut (s : ℝ) : ℝ := Real.smoothTransition (s + 1)

lemma startCut_zero {s : ℝ} (hs : s ≤ -1) : startCut s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma startCut_one {s : ℝ} (hs : 0 ≤ s) : startCut s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The remainders on the necks which begin at `s₁`. -/
def startRem (η : Section E X) (s₁ : ℝ) (x : nodalPts X) (p : ℝ × ℝ) : E × E :=
  startCut p.1 • A.neckPairRem η x (shiftPt s₁ p)

lemma uniSmooth_startRem {η : Section E X} {ρ : ℝ} (hρ : 0 < ρ)
    (hr : UniSmooth (fun (_ : nodalPts X) x => wt (-ρ) x) fun x => A.neckPairRem η x) (s₁ : ℝ) :
    UniSmooth (fun (_ : nodalPts X) x => wt (-ρ) x) fun x => startRem (A := A) η s₁ x := by
  have h1 : UniSmooth (fun (_ : nodalPts X) _ => 1) fun _ (p : ℝ × ℝ) => startCut p.1 := by
    have := uniSmooth_cut (ι := nodalPts X) (b := startCut)
      (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)) isClosed_univ
      (fun s hs => absurd (mem_univ s) hs) (a₁ := -1) (a₂ := 0) (c₁ := 0) (c₂ := 1) (fun s hs => startCut_zero hs)
      (fun s hs => startCut_one hs) fun _ => 0
    simp only [sub_zero] at this
    exact this.mono (fun _ _ => indicator_one_nonneg _ _) (K := 1) fun i x => by simp
  have h2 := (hr.comp_affine (ε := 1) (Or.inl rfl) fun _ => ((s₁, 0) : ℝ × ℝ)).mono
    (fun _ x => (wt_pos _ _).le) (K := Real.exp (ρ * |s₁|)) (w' := fun _ x => wt (-ρ) x) fun i x => by
      rw [wt, wt, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : |x.1| ≤ |((s₁, (0 : ℝ)) + (1 : ℝ) • x : ℝ × ℝ).1| + |s₁| := by
        have := abs_sub_abs_le_abs_sub (x.1) (-s₁)
        simp only [Prod.fst_add, one_smul, abs_neg, sub_neg_eq_add] at this ⊢
        rw [add_comm s₁]; linarith
      nlinarith
  have h3 := h1.bilin h2 (fun _ _ => zero_le_one) (fun _ x => (wt_pos _ x).le)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (E × E) →L[ℝ] (E × E))
  simp only [one_mul] at h3
  have e : (fun x => startRem (A := A) η s₁ x) = fun (x : nodalPts X) p =>
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (E × E) →L[ℝ] (E × E)) (startCut p.1)
        (A.neckPairRem η x ((s₁, 0) + (1 : ℝ) • p)) := by
    funext x p
    have : shiftPt s₁ p = (s₁, 0) + (1 : ℝ) • p := Prod.ext (by simp [shiftPt, add_comm]) (by simp [shiftPt])
    rw [startRem, this]; rfl
  rw [e]; exact h3

variable {C : X.nodes → NodeCoeff E} {B : Type*}

/-- **The maps `(ψ ∘ u, Tψ η)` on the necks which begin at `s₁`**, for the gluing parameters `a(b)`; the node `n` is glued if
`a_n ≠ 0` and the neck is long. -/
def nodeMapsOf (β : ℝ → ℝ) (hβ : IsCutoff β) {ρ : ℝ} (hρ : 0 < ρ) (η : Section E X) (s₁ : ℝ)
    (hr : UniSmooth (fun (_ : nodalPts X) x => wt (-ρ) x) fun x => A.neckPairRem η x)
    (hp : ∀ x, A.neckPairConst η (partner x) = A.neckPairConst η x)
    (hz : ∀ x, (C (nodeOf x)).z = A.neckPairConst η x)
    (hs : ∀ x (p : ℝ × ℝ), s₁ - 1 ≤ p.1 → ‖A.neckPairRem η x p‖ < (C (nodeOf x)).ε)
    (a : B → X.nodes → ℂ) : NodeMaps X C B where
  β := β
  isCutoff := hβ
  ρ := ρ
  ρ_pos := hρ
  c := A.neckPairConst η
  r := startRem (A := A) η s₁
  c_partner := hp
  smooth_r := uniSmooth_startRem hρ hr s₁
  c_mem x := by
    rw [hz x]
    exact mem_ball_self ((norm_nonneg _).trans_lt (hs x (s₁, 0) (by simp)))
  mem x p := by
    rw [hz x, mem_ball, dist_eq_norm, add_sub_cancel_left]
    have h0 : 0 < (C (nodeOf x)).ε := (norm_nonneg _).trans_lt (hs x (s₁, 0) (by simp))
    rcases le_or_gt p.1 (-1) with h | h
    · rw [startRem, startCut_zero h, zero_smul, norm_zero]; exact h0
    · rw [startRem, norm_smul, startCut, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans_lt
        (hs x _ (by simp only [shiftPt]; linarith))
  gl b n := a b n ≠ 0 ∧ 14 ≤ glLength (a b n) - 2 * s₁
  R b n := glLength (a b n) - 2 * s₁
  ϑ b n := glTwist (a b n)
  R_ge _ _ h := h.2

section Values

variable {β : ℝ → ℝ} {hβ : IsCutoff β} {ρ : ℝ} {hρ : 0 < ρ} {η : Section E X} {s₁ : ℝ}
  {hr : UniSmooth (fun (_ : nodalPts X) x => wt (-ρ) x) fun x => A.neckPairRem η x}
  {hp : ∀ x, A.neckPairConst η (partner x) = A.neckPairConst η x}
  {hz : ∀ x, (C (nodeOf x)).z = A.neckPairConst η x}
  {hs : ∀ x (p : ℝ × ℝ), s₁ - 1 ≤ p.1 → ‖A.neckPairRem η x p‖ < (C (nodeOf x)).ε}
  {a : B → X.nodes → ℂ}

lemma startRem_eq (hs₁ : 0 ≤ s₁) {x : nodalPts X} {p : ℝ × ℝ} (h0 : 0 ≤ p.1) :
    A.neckPairConst η x + startRem (A := A) η s₁ x p = A.neckPair η x (shiftPt s₁ p) := by
  rw [startRem, startCut_one h0, one_smul, neckPair_eq x (by simp only [shiftPt]; linarith)]

/-- **At a glued node the map is the glued pair.** -/
theorem nodeMapsOf_glued (hs₁ : 0 ≤ s₁) {b : B} {x : nodalPts X}
    (hx : a b (nodeOf x) ≠ 0 ∧ 14 ≤ glLength (a b (nodeOf x)) - 2 * s₁) {p : ℝ × ℝ} (h0 : 0 ≤ p.1)
    (h1 : p.1 ≤ glLength (a b (nodeOf x)) - 2 * s₁) :
    (nodeMapsOf β hβ hρ η s₁ hr hp hz hs a).map b x p =
      glueVal β (glLength (a b (nodeOf x)) - 2 * s₁) (glTwist (a b (nodeOf x)))
        (fun q => A.neckPair η x (shiftPt s₁ q)) (fun q => A.neckPair η (partner x) (shiftPt s₁ q)) p := by
  rw [NodeMaps.map_glued (Y := nodeMapsOf β hβ hρ η s₁ hr hp hz hs a) hx, glueVal, ← startRem_eq hs₁ h0,
    ← startRem_eq hs₁ (x := partner x) (sub_nonneg.2 h1), hp x]
  change A.neckPairConst η x + (β (p.1 - (glLength (a b (nodeOf x)) - 2 * s₁) / 2) • startRem (A := A) η s₁ x p +
    (1 - β (p.1 - (glLength (a b (nodeOf x)) - 2 * s₁) / 2)) • startRem (A := A) η s₁ (partner x)
      (glLength (a b (nodeOf x)) - 2 * s₁ - p.1, glTwist (a b (nodeOf x)) - p.2)) = _
  unfold Neck.βa
  module

/-- **At the other nodes the map is the pair itself.** -/
theorem nodeMapsOf_free (hs₁ : 0 ≤ s₁) {b : B} {x : nodalPts X}
    (hx : ¬(a b (nodeOf x) ≠ 0 ∧ 14 ≤ glLength (a b (nodeOf x)) - 2 * s₁)) {p : ℝ × ℝ} (h0 : 0 ≤ p.1) :
    (nodeMapsOf β hβ hρ η s₁ hr hp hz hs a).map b x p = A.neckPair η x (shiftPt s₁ p) := by
  rw [NodeMaps.map_free (Y := nodeMapsOf β hβ hρ η s₁ hr hp hz hs a) hx, ← startRem_eq hs₁ h0]; rfl

end Values

end Maps

/-! ## 3. The coefficients in a chart are contractible -/

section Contract

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {J : AlmostComplexStructure E Q} {L : LocalAddition E Q} {ψ : OpenPartialHomeomorph Q E}

/-- If `K` contains `(a, t w)` with `(a, w)`, `0 ≤ t ≤ 1`, the matrices are contractible. -/
theorem ChartCoeff.isContractible {K : Set (E × E)} (C : ChartCoeff J L ψ K)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (hK : ∀ w ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, (w.1, t • w.2) ∈ K) {z : E × E} (hz : z ∈ K) :
    (C.node hψ hz).IsContractible := by
  have key : ∀ w ∈ ball z C.ε, ∀ t ∈ Icc (0 : ℝ) 1, ((w.1, t • w.2) : E × E) ∈ thickening C.ε K :=
    fun w hw t ht => by
      refine mem_thickening_iff.2 ⟨_, hK z hz t ht, lt_of_le_of_lt ?_ hw⟩
      rw [Prod.dist_eq, Prod.dist_eq]
      refine max_le_max le_rfl ?_
      change dist (t • w.2) (t • z.2) ≤ _
      rw [dist_smul₀, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left dist_nonneg ht.2
  refine ⟨fun w hw t ht v => C.M_M' (key w hw t ht) v, fun w hw t ht v => C.M'_M (key w hw t ht) v, fun w hw => ?_⟩
  have := key w hw 0 ⟨le_rfl, zero_le_one⟩
  rw [zero_smul] at this
  exact C.M_zero this hψ

end Contract

end GWMemoir.General
