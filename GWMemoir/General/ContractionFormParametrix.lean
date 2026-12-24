import GWMemoir.General.ContractionFormNeckRep

/-!
# The derivative of the filled section on the necks, in the gauge

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.4 and Proposition 4.23, pp. 113–121.

* `HolAtlas.IsShift.of_comp`: shifts of an atlas compose.
* `GaugeData.formAct_cut`: the transformations of the forms commute with the cut-off function `σ`.
* **`NodeMaps.gauge_op`**: the action of the inverse matrices on the readings of the derivative gives the operator of a
  `NeckFamily`.
* **`FillData.gauge_neck`**: the readings of `M̂⁻¹ D₃ f̂(a, v, k₀) ζ` on the necks.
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

open Neck (IsCutoff βa F3 glLength glTwist βa_zero βa_one)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A A₁ A' : HolAtlas (E := E) X u} {δ : ℕ → ℝ}

open HolAtlas

/-! ## 1. Shifts -/

lemma shiftPt_shiftPt (s t : ℝ) (p : ℝ × ℝ) : shiftPt s (shiftPt t p) = shiftPt (s + t) p :=
  Prod.ext (by simp only [shiftPt]; ring) rfl

lemma HolAtlas.IsShift.of_comp {s t : ℝ} (ht : 0 ≤ t) (h1 : A.IsShift A₁ s) (h2 : A.IsShift A' (s + t)) :
    A₁.IsShift A' t where
  nonneg := ht
  neckQ := h2.neckQ.trans h1.neckQ.symm
  neckPt x p := by rw [h2.neckPt, h1.neckPt, shiftPt_shiftPt]
  formVal ξ x p hp := by
    rw [h2.formVal ξ x p hp, h1.formVal ξ x _ (by simp only [shiftPt]; linarith), shiftPt_shiftPt]
  sep := h2.sep
  disjoint := h2.disjoint
  offNecks y := by
    rw [h2.offNecks]
    refine and_congr_right fun _ => forall_congr' fun x => ⟨fun H p hp => ?_, fun H p hp => ?_⟩
    · rw [h1.neckPt]; exact H _ (by simp only [shiftPt]; linarith)
    · have := H (p.1 - s, p.2) (by simp only; linarith)
      rw [h1.neckPt] at this
      convert this using 2
      exact Prod.ext (by simp [shiftPt]) rfl

private lemma fst_eq_of_neckPt' {x : nodalPts X} {p q : ℝ × ℝ} (hp : 0 ≤ p.1) (hq : 0 ≤ q.1)
    (h : A.neckPt x p = A.neckPt x q) : p.1 = q.1 := by
  have h1 := congrArg (A.neck x) h
  rw [HolAtlas.neckPt, HolAtlas.neckPt, (A.neck x).right_inv (A.mem_neck_target hp),
    (A.neck x).right_inv (A.mem_neck_target hq)] at h1
  have h2 := congrArg norm h1
  rw [norm_expPolar, norm_expPolar] at h2
  have := Real.exp_injective h2
  nlinarith [Real.pi_pos]

/-! ## 2. The transformations and the cut-off function -/

lemma neckSum_shift (hS : A₁.IsSeparated) (hD : A₁.DisjointNecks) (hs : A₁.IsShift A' 6) (x : nodalPts X) {q : ℝ × ℝ} (hq : 0 < q.1) :
    A'.neckSum (cutAt 4) (A₁.neckPt x q) = cutAt 4 (q.1 - 6) := by
  rcases lt_or_ge 6 q.1 with h | h
  · have e : A₁.neckPt x q = A'.neckPt x (q.1 - 6, q.2) := by
      rw [hs.neckPt]; congr 1; exact Prod.ext (by simp [shiftPt]) rfl
    rw [e, neckSum_pt hs.disjoint theta4 (by simp only; linarith)]
  · have hoff : A'.OffNecks (A₁.neckPt x q) := (hs.offNecks _).2 ⟨fun hn => ?_, fun x' p hp he => ?_⟩
    · rw [neckSum_off theta4 fun x => hoff.not_mem_farDisc, cutAt_zero (by linarith)]
    · exact neckPt_off (A := A₁) hS hq.le hn
    · have hx' : x = x' := hD.eq_of_mem (z := A₁.neckPt x q) ((neckPt_mem_deep hq.le).2 hq.le)
        (he ▸ (neckPt_mem_deep (by linarith)).2 (by linarith))
      subst hx'
      have := fst_eq_of_neckPt' hq.le (by linarith) he
      linarith

/-- **The transformations of the forms commute with `σ`** if the necks are long. -/
theorem GaugeData.formAct_cut {P : Type*} {h : IsCentre A₁ δ} {JJ : ComplexAlong (E := E) u} {D : GaugeData X E P}
    (hs : A₁.IsShift A' 6) (hD : A₁.DisjointNecks) {b : P} (hR : ∀ n, D.gl b n → 26 ≤ D.R b n)
    (ξ : Form E X) (x : nodalPts X) {q : ℝ × ℝ} (hq : 0 < q.1) :
    (A₁.neckPatch h.sep x).formFun (D.formAct JJ h b fun y => A'.neckSum (cutAt 4) y • ξ y) (A₁.neckPt x q) =
      cutAt 4 (q.1 - 6) • (A₁.neckPatch h.sep x).formFun (D.formAct JJ h b ξ) (A₁.neckPt x q) := by
  have e : ∀ x (p : ℝ × ℝ), 0 < p.1 → (A₁.neckPatch h.sep x).formFun (fun y => A'.neckSum (cutAt 4) y • ξ y)
      (A₁.neckPt x p) = cutAt 4 (p.1 - 6) • (A₁.neckPatch h.sep x).formFun ξ (A₁.neckPt x p) := fun x p hp => by
    rw [Patch.formFun, Patch.formFun, neckSum_shift h.sep hD hs x hp, smul_apply, map_smul]
  rw [formFun_formAct (hD := hD) b _ x hq, formFun_formAct (hD := hD) b _ x hq, e x q hq, smul_add]
  congr 1
  rcases le_or_gt q.1 3 with h3 | h3
  · rw [act_zero h3, act_zero h3, smul_zero]
  by_cases hx : D.gl b (nodeOf x)
  · have hR := hR _ hx
    rw [act_glued hx, act_glued hx, e x q hq]
    by_cases h0 : D.ba b x q = 0
    · rw [h0, Neck.F3_zero, zero_smul, zero_smul, smul_zero]
    have hl : q.1 < D.R b (nodeOf x) / 2 + 1 := not_le.1 fun h => h0 (ba_zero h)
    rw [e _ _ (by simp only [Prod.fst_sub]; linarith)]
    by_cases h1 : D.ba b x q = 1
    · rw [h1, sub_self, zero_smul, zero_smul, sub_zero, sub_zero, smul_comm _ (cutAt 4 _), map_smul,
        smul_comm _ (cutAt 4 _)]
    have hr : D.R b (nodeOf x) / 2 - 1 < q.1 := not_le.1 fun h => h1 (ba_one h)
    rw [cutAt_one (by linarith), cutAt_one (by simp only [Prod.fst_sub]; linarith), one_smul, one_smul, one_smul]
  · rw [act_free hx, act_free hx, e x q hq, map_smul]

/-! ## 3. The anti-glued part at the two ends -/

/-- `(∂_s + J₀ ∂_t) ⊖ζ`. -/
def antiGlDer (J₀ : E →L[ℝ] E) (β : ℝ → ℝ) (R ϑ : ℝ) (gx gy : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  fderiv ℝ (antiVal β R ϑ (midMean R gx gy) gx gy) p (1, 0) +
    J₀ (fderiv ℝ (antiVal β R ϑ (midMean R gx gy) gx gy) p (0, 1))

private lemma fderiv_reflect' {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ × ℝ → V) (c q v : ℝ × ℝ) :
    fderiv ℝ (fun q => -f (c - q)) q v = fderiv ℝ f (c - q) v := by
  have e : (fun q => -f (c - q)) = (fun r => -f (c + r)) ∘
      (ContinuousLinearEquiv.neg ℝ (M := ℝ × ℝ)) := funext fun q => by simp [sub_eq_add_neg]
  rw [e, ContinuousLinearEquiv.comp_right_fderiv]
  have h2 : fderiv ℝ (fun r => -f (c + r)) = fun r => -fderiv ℝ f (c + r) := funext fun r => by
    rw [show (fun r => -f (c + r)) = -(fun r => f (c + r)) from rfl, fderiv_neg, fderiv_comp_add_left]
  rw [h2]; simp [sub_eq_add_neg]

lemma antiGlDer_partner {β : ℝ → ℝ} (hβ : IsCutoff β) (J₀ : E →L[ℝ] E) (R ϑ : ℝ) (gx gy : ℝ × ℝ → E) (p : ℝ × ℝ) :
    antiGlDer J₀ β R ϑ gy gx ((R, ϑ) - p) = antiGlDer J₀ β R ϑ gx gy p := by
  have em : midMean R gy gx = midMean R gx gy := by rw [midMean, midMean, add_comm]
  have e : antiVal β R ϑ (midMean R gy gx) gy gx =
      fun q => -antiVal β R ϑ (midMean R gx gy) gx gy ((R, ϑ) - q) := funext fun q => by
    have := antiVal_symm (Gx := gx) (Gy := gy) (M := midMean R gx gy) (R := R) (ϑ := ϑ) hβ ((R, ϑ) - q)
    simp only [Prod.fst_sub, Prod.snd_sub, sub_sub_cancel] at this
    rw [em]; exact this
  rw [antiGlDer, antiGlDer, e, fderiv_reflect', fderiv_reflect', sub_sub_cancel]

/-- **The gauge on the necks**, for two families of maps on the necks which differ by a shift by `6`: if `S x q` are the readings
with the glued parts `M(w) (½ (∂_s + 𝒥 ∂_t) + N) ⊕ζ` and the anti-glued parts `(∂_s + J₀ ∂_t) ⊖ζ`, then the action of the inverse
matrices gives the operator of the family. -/
theorem NodeMaps.gauge_op {C : X.nodes → NodeCoeff E} {P U : Type*} {Y₁ : NodeMaps X C P} {Y : NodeMaps X C U}
    (hC : ∀ n, (C n).IsContractible) {a : P} {b : U} {g S S₁ : nodalPts X → ℝ × ℝ → E}
    (hgr : ∀ x, NeckReg (g x)) (hgp : ∀ x s t, g x (s, t + 1) = g x (s, t)) (hS₁ : ∀ x q, S₁ x (shiftPt 6 q) = S x q)
    (hβ : Y₁.β = Y.β) (hgl : ∀ n, Y₁.gl a n ↔ Y.gl b n) (hR : ∀ n, Y₁.R a n = Y.R b n + 12)
    (hϑ : ∀ n, Y₁.ϑ a n = Y.ϑ b n)
    (hmap : ∀ x (q : ℝ × ℝ), 0 ≤ q.1 → (Y.gl b (nodeOf x) → q.1 ≤ Y.R b (nodeOf x)) →
      Y₁.map a x (shiftPt 6 q) = Y.map b x q)
    (hfree : ∀ x, ¬Y.gl b (nodeOf x) → ∀ q : ℝ × ℝ, 0 < q.1 →
      S x q = (C (nodeOf x)).M (Y.map b x q) ((C (nodeOf x)).val (Y.map b x) (g x) q))
    (hglue : ∀ x, Y.gl b (nodeOf x) → ∀ q : ℝ × ℝ, 0 < q.1 → S x q =
      F3 (βa Y.β (Y.R b (nodeOf x)) q.1) • (C (nodeOf x)).M (Y.map b x q) ((C (nodeOf x)).val (Y.map b x)
          (glueVal Y.β (Y.R b (nodeOf x)) (Y.ϑ b (nodeOf x)) (g x) (g (partner x))) q) -
        Neck.F4 (βa Y.β (Y.R b (nodeOf x)) q.1) • antiGlDer (C (nodeOf x)).J₀ Y.β (Y.R b (nodeOf x))
          (Y.ϑ b (nodeOf x)) (g x) (g (partner x)) q)
    (x : nodalPts X) {q : ℝ × ℝ} (hq : 0 < q.1) :
    S₁ x (shiftPt 6 q) + (Y₁.gauge hC).symm.act a S₁ x (shiftPt 6 q) = Y.family.op b g x q := by
  have hP : ∀ x (q : ℝ × ℝ), 0 ≤ q.1 → (Y.gl b (nodeOf x) → q.1 ≤ Y.R b (nodeOf x)) →
      (Y₁.gauge hC).P a x (shiftPt 6 q) = (C (nodeOf x)).M (Y.map b x q) := fun x q h0 h1 => by
    change (C (nodeOf x)).M (Y₁.cutMap a x (shiftPt 6 q)) = _
    rw [Y₁.cutMap_one (by simp only [shiftPt]; linarith), hmap x q h0 h1]
  by_cases hx : Y.gl b (nodeOf x)
  swap
  · rw [Y.op_free_eq hx]
    refine GaugeData.symm_solve_free (D := Y₁.gauge hC) (fun h => hx ((hgl _).1 h)) ?_
    rw [hP x q hq.le fun h => absurd h hx, hS₁]
    exact hfree x hx q hq
  have hRx := Y.R_ge b _ hx
  set R := Y.R b (nodeOf x) with hRd
  set ϑ := Y.ϑ b (nodeOf x) with hϑd
  have key' := hglue (partner x) (by rwa [nodeOf_partner])
  rw [nodeOf_partner, partner_partner, ← hRd, ← hϑd] at key'
  have hba : (Y₁.gauge hC).ba a x (shiftPt 6 q) = βa Y.β R q.1 := by
    change Y₁.β (q.1 + 6 - Y₁.R a (nodeOf x) / 2) = Y.β (q.1 - R / 2)
    rw [hβ, hR]; congr 1; rw [hRd]; ring
  have hc : (((Y₁.gauge hC).R a (nodeOf x), (Y₁.gauge hC).ϑ a (nodeOf x)) : ℝ × ℝ) - shiftPt 6 q =
      shiftPt 6 ((R, ϑ) - q) := by
    change ((Y₁.R a (nodeOf x), Y₁.ϑ a (nodeOf x)) : ℝ × ℝ) - (q.1 + 6, q.2) = _
    rw [hR, hϑ]
    refine Prod.ext ?_ rfl
    simp only [shiftPt, Prod.fst_sub, hRd]; ring
  have hop := Y.op_glued_eq hgr hgp hx hq.le
  refine Eq.trans ?_ hop.symm
  change _ = F3 (βa Y.β R q.1) • (C (nodeOf x)).val (Y.map b x) (glueVal Y.β R ϑ (g x) (g (partner x))) q -
    Neck.F4 (βa Y.β R q.1) • antiGlDer (C (nodeOf x)).J₀ Y.β R ϑ (g x) (g (partner x)) q
  rw [← hba]
  refine GaugeData.symm_solve_glued (D := Y₁.gauge hC) (g := S₁) (p := shiftPt 6 q) (b := a) (x := x)
    ((hgl _).2 hx) ?_ fun hl => ?_
  · rw [hS₁, hglue x hx q hq, hba]
    refine congrArg₂ (· - ·) ?_ rfl
    rcases le_or_gt (R / 2 + 1) q.1 with h | h
    · rw [βa_zero Y.isCutoff h, Neck.F3_zero, zero_smul, zero_smul]
    · rw [hP x q hq.le fun _ => by linarith]
  · have hl' : |q.1 - R / 2| < 1 := by
      change |q.1 + 6 - Y₁.R a (nodeOf x) / 2| < 1 at hl
      rw [hR] at hl
      convert hl using 2; rw [hRd]; ring
    obtain ⟨l1, l2⟩ := abs_lt.1 hl'
    have hm : Y.map b (partner x) = fun r => Y.map b x ((R, ϑ) - r) := funext fun r => by
      have := NodeMaps.map_partner (Y := Y) (b := b) (x := x) hx ((R, ϑ) - r)
      rw [← this, ← hRd, ← hϑd, sub_sub_cancel]
    have hgl' : glueVal Y.β R ϑ (g (partner x)) (g x) = fun r => glueVal Y.β R ϑ (g x) (g (partner x)) ((R, ϑ) - r) :=
      funext fun r => by
        have := glueVal_symm (Gx := g x) (Gy := g (partner x)) (R := R) (ϑ := ϑ) Y.isCutoff ((R, ϑ) - r)
        simp only [Prod.fst_sub, Prod.snd_sub, sub_sub_cancel] at this
        exact this
    have hb' : βa Y.β R ((R, ϑ) - q : ℝ × ℝ).1 = 1 - βa Y.β R q.1 := βa_refl Y.isCutoff R q.1
    rw [hc, hS₁, key' _ (by simp only [Prod.fst_sub]; linarith), hb', antiGlDer_partner Y.isCutoff, hba,
      hP x q hq.le fun _ => by linarith, hm, hgl', NodeCoeff.val_reflect, map_neg]
    simp only [sub_sub_cancel]

namespace FillData

variable {h : IsCentre A δ} {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {D : FillData h J L W}

/-! ## 4. The operators in the gauge -/

section Rep

variable (CC : ∀ n : X.nodes, ChartCoeff J L (A.neckQ (repOf n)) (D.K (repOf n))) {k₀ : h.sections 0} (hk : k₀ ∈ D.G)
  {ρ : ℝ} {hρ : 0 < ρ} {s₁ : ℝ}
  {hr : UniSmooth (fun (_ : nodalPts X) x => wt (-ρ) x) fun x => A.neckPairRem (h.sec k₀) x}
  {hp' : ∀ x, A.neckPairConst (h.sec k₀) (partner x) = A.neckPairConst (h.sec k₀) x}
  {hz : ∀ x, (nodeCoeff CC hk (nodeOf x)).z = A.neckPairConst (h.sec k₀) x}
  {hs : ∀ x (p : ℝ × ℝ), s₁ - 1 ≤ p.1 → ‖A.neckPairRem (h.sec k₀) x p‖ < (nodeCoeff CC hk (nodeOf x)).ε}
  {hs' : ∀ x (p : ℝ × ℝ), s₁ + 6 - 1 ≤ p.1 → ‖A.neckPairRem (h.sec k₀) x p‖ < (nodeCoeff CC hk (nodeOf x)).ε}
  (hC : ∀ n, (nodeCoeff CC hk n).IsContractible)

private lemma map_shift {P : Type*} {a : P → X.nodes → ℂ} (hs₁ : 0 ≤ s₁) {b : P}
    (hR : ∀ n, a b n ≠ 0 → 14 ≤ glLength (a b n) - 2 * (s₁ + 6)) (x : nodalPts X) {q : ℝ × ℝ} (h0 : 0 ≤ q.1)
    (h1 : a b (nodeOf x) ≠ 0 → q.1 ≤ glLength (a b (nodeOf x)) - 2 * (s₁ + 6)) :
    (nodeMapsOf D.β D.isCutoff hρ (h.sec k₀) s₁ hr hp' hz hs a).map b x (shiftPt 6 q) =
      (nodeMapsOf D.β D.isCutoff hρ (h.sec k₀) (s₁ + 6) hr hp' hz hs' a).map b x q := by
  by_cases ha : a b (nodeOf x) = 0
  · rw [nodeMapsOf_free hs₁ (fun h => h.1 ha) (by simp only [shiftPt]; linarith),
      nodeMapsOf_free (by linarith) (fun h => h.1 ha) h0, shiftPt_shiftPt]
  · have hR := hR _ ha
    have h1 := h1 ha
    rw [nodeMapsOf_glued hs₁ ⟨ha, by linarith⟩ (by simp only [shiftPt]; linarith)
      (by simp only [shiftPt]; linarith), nodeMapsOf_glued (by linarith) ⟨ha, hR⟩ h0 h1]
    have e1 : βa D.β (glLength (a b (nodeOf x)) - 2 * s₁) (q.1 + 6) =
        βa D.β (glLength (a b (nodeOf x)) - 2 * (s₁ + 6)) q.1 := by unfold Neck.βa; congr 1; ring
    have e2 : shiftPt s₁ (glLength (a b (nodeOf x)) - 2 * s₁ - (q.1 + 6), glTwist (a b (nodeOf x)) - q.2) =
        shiftPt (s₁ + 6) (glLength (a b (nodeOf x)) - 2 * (s₁ + 6) - q.1, glTwist (a b (nodeOf x)) - q.2) :=
      Prod.ext (by simp only [shiftPt]; ring) rfl
    simp only [glueVal]
    rw [show (shiftPt 6 q).1 = q.1 + 6 from rfl, show (shiftPt 6 q).2 = q.2 from rfl, e1, e2, shiftPt_shiftPt]

include hC in
/-- **The readings of `M̂⁻¹ D₃ f̂(a, v, k₀) ζ`** are the filled operator of the coefficients along `k₀`. -/
theorem gauge_neck {P U : Type*} {a : P → X.nodes → ℂ} {i : U → P} (hs₁ : 0 ≤ s₁) {b : U}
    (hR : ∀ n, a (i b) n ≠ 0 → 14 ≤ glLength (a (i b) n) - 2 * (s₁ + 6))
    {p : D.par 0} (hp : p ∈ D.dom) (hk₀ : D.kOf p = k₀) (ha : D.aOf p = a (i b)) (ζ : h.sections 0)
    (x : nodalPts X) {q : ℝ × ℝ} (hq : 0 < q.1) :
    A.formVal (D.lin p ζ) x (shiftPt (s₁ + 6) q) +
        ((nodeMapsOf D.β D.isCutoff hρ (h.sec k₀) s₁ hr hp' hz hs a).gauge hC).symm.act (i b)
          (fun x r => A.formVal (D.lin p ζ) x (shiftPt s₁ r)) x (shiftPt 6 q) =
      (nodeMapsOf D.β D.isCutoff hρ (h.sec k₀) (s₁ + 6) hr hp' hz hs' fun b => a (i b)).family.op b
        (fun x q => A.nv (h.sec ζ) x (shiftPt (s₁ + 6) q)) x q := by
  have hs₀ : 0 ≤ s₁ + 6 := by linarith
  have hsh : ∀ q, shiftPt s₁ (shiftPt 6 q) = shiftPt (s₁ + 6) q := fun q => shiftPt_shiftPt _ _ _
  rw [← hsh q]
  refine NodeMaps.gauge_op (Y₁ := nodeMapsOf D.β D.isCutoff hρ (h.sec k₀) s₁ hr hp' hz hs a)
    (Y := nodeMapsOf D.β D.isCutoff hρ (h.sec k₀) (s₁ + 6) hr hp' hz hs' fun b => a (i b)) (a := i b) (b := b)
    (g := fun x q => A.nv (h.sec ζ) x (shiftPt (s₁ + 6) q)) (S₁ := fun x r => A.formVal (D.lin p ζ) x (shiftPt s₁ r))
    (S := fun x q => A.formVal (D.lin p ζ) x (shiftPt (s₁ + 6) q)) hC (fun x => ?_)
    (fun x s t => nv_periodic (A := A) (h.sec ζ) x _ _) (fun x q => ?_) rfl (fun n => ?_) (fun n => ?_) (fun n => rfl)
    (fun x q h0 h1 => ?_) (fun x hx q hq => ?_) (fun x hx q hq => ?_) x hq
  · exact (((neckReg_two h ζ 0 x).clm (ContinuousLinearMap.fst ℝ (E × E) (E × E))).clm
      (ContinuousLinearMap.snd ℝ E E)).shift hs₀
  · simp only [hsh]
  · exact ⟨fun h => ⟨h.1, hR n h.1⟩, fun h => ⟨h.1, by linarith [hR n h.1]⟩⟩
  · change glLength (a (i b) n) - 2 * s₁ = glLength (a (i b) n) - 2 * (s₁ + 6) + 12; ring
  · exact map_shift (a := a) CC hk (hs' := hs') hs₁ hR x h0 fun h => h1 ⟨h, hR _ h⟩
  · exact lin_free CC hk hs₀ hp hk₀ (b := b) ha ζ (by by_contra h; exact hx ⟨h, hR _ h⟩) hq
  · exact lin_glued CC hk (hρ := hρ) (hr := hr) (hp' := hp') (hz := hz) (hs := hs') (a := fun b => a (i b)) hs₀ hp hk₀
      (b := b) ha ζ (x := x) hx hq

end Rep

end FillData

end GWMemoir.General
