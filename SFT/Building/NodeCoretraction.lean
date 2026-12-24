import SFT.Building.ExponentialTerms
import SFT.Orbit.AverageEstimate
import SFT.Orbit.GluedBundle
import GWMemoir.ScSmoothGlue249

/-!
# The coretraction at a nodal pair

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.3, and
*Notes II* (arXiv 1808.04939), Theorem 2.8; blueprint for the stable buildings, 8.1.  Notation: `a = |a| e^{-2πiϑ}` the gluing parameter, `R = φ(|a|)` the length of the neck,
`Z_a = [0,R] × S¹`, `β` the cut-off.  Everything is for all orders `ℓ ≥ 2`, all strictly increasing
weights with `δ₀ > 0`, and values in `ℝ^ι`, `ι` finite.  The parameters are those with `|a| < stepRad 3`;
this contains `|a| < 1/4` (`quarter_le_three`).

At a node the two maps `u^x = b + h^x`, `u^y = b + h^y` have a common asymptotic constant `b` which is
not fixed, so the coretraction subtracts the mean `[w] = ∮ w(R/2, t) dt` over the middle loop:

`f(a, w) = (β_{-2}(w - [w]) + [w], β_{-2}(w - [w]) + [w])`.

* `nodSc`: the triples `(b, h^x, h^y)`; `endX`, `endY`: the maps `u^x`, `u^y`; `nod_ext`.
* `nodGlue a`: the glued map `⊕_a`; **`fnZ_nodGlue`**: its values are the ones of the memoir's `glue`.
* **`nodCut a`**: the coretraction; `endX_nodCut`, `endY_nodCut`: its values, `finMean_eq`: the mean;
  **`endX_nodCut_eq`**, **`endY_nodCut_eq`**: `u^x = w` where `β(s - R/2) ≠ 0`, `u^y = w` where
  `β(s - R/2) ≠ 1`; **`nodGlue_nodCut`**: `⊕_a ∘ f(a, ·) = id`; **`glue_comp_nodCut`** (functoriality):
  `⊕_a(G ∘ u^x, G ∘ u^y) = G ∘ w` for every map `G`.
* `nodProj a`: the projection `τ_a`; **`nodCut_nodGlue`**: `τ_a = f(a, ·) ∘ ⊕_a`; `nodProj_zero`,
  `nodProj_idem`, `nodProj_eq_iff`; **`isScSmooth_nodProj`**: it is sc-smooth in `(a, u)`, `a = 0` included.
* `nodPush Φ`: `(u^x, u^y) ↦ (Φ ∘ u^x, Φ ∘ u^y)` for `Φ` smooth on an open set `O`;
  **`isScSmooth_nodPush`**, on the open set `nodDom O` of the pairs with values in `O`.
* **`nodRetraction`**: for `Φ ∘ Φ = Φ` the map `P = τ ∘ Φ_* ∘ τ` is an sc-smooth retraction;
  **`fnZ_nodRet`**: `⊕(P(p)) = Φ ∘ ⊕(p)`; **`nodRet_eq_self_iff`**, `nodRet_zero_eq_self_iff`: its image
  consists of the `p = τ(p)` for which `⊕(p)` has values in `{z | Φ(z) = z}`.  The domain is the open set
  of the `p` for which the values of `τ(p)` at both ends lie in `O`; for `a ≠ 0` these are `[w] + r(w - [w])`,
  `0 ≤ r ≤ 1`, `w = ⊕_a(p)`, so that `w` has values in `O` as well (`fnZ_mem`).
  `exists_nodRetraction_sphere`: an example, `Φ(z) = z/|z|`.
* **`compare_nodPi_nodProj`**: comparison with the splicing `π_a` of the memoir (Theorem 2.49, order 3):
  `π_a ∘ τ_a = π_a` and `τ_a ∘ π_a = τ_a`, so `π` and `τ` are inverse sc-smooth bijections between the
  image of `τ` and the splicing core of the memoir.

**Proof.** `τ_a(b, h) = (b + ½([h^x] + [h^y]), β_{-2} ⊕_a(h) - β_{-2} · ½([h^x] + [h^y]))`: the terms are
the ones of (M2)–(M5).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.Neck.Glue249

noncomputable section

namespace SFT

open SFT.Orbit (SobModel)

/-! ## 1. Pairs of maps with a common asymptotic constant -/

section Space

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (ι : Type) [Fintype ι]

/-- **The space at a nodal pair `{x, y}`**: the triples `(b, h^x, h^y)`, `b ∈ ℝ^ι` the common value at the
node; the maps are `u^x = b + h^x` and `u^y = b + h^y`. -/
abbrev nodSc : ScBanach := (ScBanach.const (ι → ℝ)).prod (pairSc ℓ δ h0 hmono ι)

variable {ℓ δ h0 hmono ι} (hℓ : 2 ≤ ℓ)

/-- The value at the node. -/
def nodVal {m : ℕ} (x : (nodSc ℓ δ h0 hmono ι) m) : ι → ℝ := x.1

/-- `u^x = b + h^x` on `ℝ⁺ × S¹`. -/
def endX {m : ℕ} (x : (nodSc ℓ δ h0 hmono ι) m) : HalfP → ι → ℝ := fun p i =>
  nodVal x i + fnP hℓ δ h0 hmono (x.2.1 i) p

/-- `u^y = b + h^y` on `ℝ⁻ × S¹`. -/
def endY {m : ℕ} (x : (nodSc ℓ δ h0 hmono ι) m) : HalfN → ι → ℝ := fun p i =>
  nodVal x i + fnN hℓ δ h0 hmono (x.2.2 i) p

lemma fnP_injective (m : ℕ) : Injective (fnP hℓ δ h0 hmono (m := m)) :=
  SFT.fnC_injective (mPos δ h0 hmono ℓ) halfPos (fun m => hℓ.trans (Nat.le_add_right ℓ m)) m

lemma fnN_injective (m : ℕ) : Injective (fnN hℓ δ h0 hmono (m := m)) :=
  SFT.fnC_injective (mNeg δ h0 hmono ℓ) halfNeg (fun m => hℓ.trans (Nat.le_add_right ℓ m)) m

variable (ℓ δ h0 hmono ι) in
/-- The point with the value `b` at the node and the classes of `u`, `v` on the two half-cylinders. -/
def nodMk (m : ℕ) (b : ι → ℝ) (u v : ι → H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    (nodSc ℓ δ h0 hmono ι) m := (b, pairMk m u v)

lemma nodMk_surjective (m : ℕ) (x : (nodSc ℓ δ h0 hmono ι) m) :
    ∃ b u v, x = nodMk ℓ δ h0 hmono ι m b u v := by
  obtain ⟨u, v, h⟩ := pairMk_surjective m x.2
  exact ⟨x.1, u, v, Prod.ext rfl h⟩

lemma endX_nodMk (m : ℕ) (b : ι → ℝ) (u v : ι → H (ℓ + m) (δ_nonneg δ h0 hmono m)) (p : HalfP)
    (i : ι) : endX hℓ (nodMk ℓ δ h0 hmono ι m b u v) p i =
      b i + repC (hℓ.trans (Nat.le_add_right ℓ m)) (u i) (p.1, p.2) :=
  congrArg (b i + ·) (fnP_mk hℓ (u i) p)

lemma endY_nodMk (m : ℕ) (b : ι → ℝ) (u v : ι → H (ℓ + m) (δ_nonneg δ h0 hmono m)) (p : HalfN)
    (i : ι) : endY hℓ (nodMk ℓ δ h0 hmono ι m b u v) p i =
      b i + repC (hℓ.trans (Nat.le_add_right ℓ m)) (v i) (p.1, p.2) :=
  congrArg (b i + ·) (fnN_mk hℓ (v i) p)

/-- A point is determined by its value at the node and the two maps. -/
theorem nod_ext {m : ℕ} {x y : (nodSc ℓ δ h0 hmono ι) m} (hb : nodVal x = nodVal y)
    (hX : endX hℓ x = endX hℓ y) (hY : endY hℓ x = endY hℓ y) : x = y := by
  refine Prod.ext hb (Prod.ext (funext fun i => fnP_injective hℓ m (funext fun p => ?_))
    (funext fun i => fnN_injective hℓ m (funext fun p => ?_)))
  · have h1 := congrFun (congrFun hX p) i
    simp only [endX, hb] at h1
    exact add_left_cancel h1
  · have h1 := congrFun (congrFun hY p) i
    simp only [endY, hb] at h1
    exact add_left_cancel h1

end Space

/-! ## 2. The circle averages -/

section Mean

variable {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The circle average as an integral of the continuous representative. -/
theorem trH_eq_integral {m : ℕ} (σ : ℝ) (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    trH (by omega : 1 ≤ ℓ + m) σ u =
      ∫ t in (0 : ℝ)..1, repC (hℓ.trans (Nat.le_add_right ℓ m)) u (σ, (t : S1)) := by
  have hk := hℓ.trans (Nat.le_add_right ℓ m)
  have h1 : Continuous fun x : ℝ × ℝ => repC hk (shH (-σ) 0 u) (x.1, (x.2 : S1)) :=
    (continuous_repC hk _).comp (continuous_fst.prodMk (continuous_coeCircle.comp continuous_snd))
  have h2 : ∀ s t : ℝ, repC hk (shH (-σ) 0 u) (s, ((t + 1 : ℝ) : S1)) =
      repC hk (shH (-σ) 0 u) (s, (t : S1)) := fun s t => by rw [coeCircle_add_one]
  have h3 := repC_ae hk (shH (-σ) 0 u)
  refine (trH_eq_shift _ σ u).trans
    ((loopAvg_rest0 (h0 := h0) (hmono := hmono) (hk := hℓ) m _).symm.trans ((loopAvg_apply m _).trans ?_))
  refine intervalIntegral.integral_congr fun t _ => ?_
  refine (rest0_coe (h0 := h0) (hmono := hmono) (hk := hℓ) m (shH (-σ) 0 u) h1 h2 h3 t).trans ?_
  simp only [repC_shH', zero_sub, neg_neg, AddCircle.coe_zero, sub_zero]

/-- The average on `ℝ⁺ × S¹` is `∮ h(R/2, t) dt`. -/
theorem avX_eq {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) {m : ℕ} (w : (scHalfPosOff ℓ δ h0 hmono) m) :
    (show ℝ from avX ℓ δ h0 hmono hℓ a m w) = ∫ t in (0 : ℝ)..1,
      fnP hℓ δ h0 hmono w (⟨glLength a / 2, (glLength_half_pos ha ha').le⟩, (t : S1)) := by
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ w
  refine (avX_mk ha ha' m u).trans ((trH_eq_integral hℓ (h0 := h0) (hmono := hmono) _ u).trans ?_)
  exact intervalIntegral.integral_congr fun t _ => (fnP_mk hℓ u (⟨glLength a / 2, _⟩, (t : S1))).symm

end Mean

/-! ## 3. Functions on `Z_a` -/

section Fin

variable {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ}
  (hβ : IsCutoff β) {ι : Type} [Fintype ι]

lemma qPo_eq_iff {m : ℕ} (u v : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    qPo ℓ δ h0 hmono m u = qPo ℓ δ h0 hmono m v ↔ ∀ (s : ℝ) (t : S1), 0 ≤ s →
      repC (hℓ.trans (Nat.le_add_right ℓ m)) u (s, t) = repC (hℓ.trans (Nat.le_add_right ℓ m)) v (s, t) := by
  constructor
  · intro h s t hs
    have := congrArg (fun w => fnP hℓ δ h0 hmono w (⟨s, hs⟩, t)) h
    simpa only [fnP_mk] using this
  · intro h
    refine fnP_injective hℓ m (funext fun p => ?_)
    rw [fnP_mk, fnP_mk]; exact h _ _ p.1.2

lemma qNo_eq_iff {m : ℕ} (u v : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    qNo ℓ δ h0 hmono m u = qNo ℓ δ h0 hmono m v ↔ ∀ (s : ℝ) (t : S1), s ≤ 0 →
      repC (hℓ.trans (Nat.le_add_right ℓ m)) u (s, t) = repC (hℓ.trans (Nat.le_add_right ℓ m)) v (s, t) := by
  constructor
  · intro h s t hs
    have := congrArg (fun w => fnN hℓ δ h0 hmono w (⟨s, hs⟩, t)) h
    simpa only [fnN_mk] using this
  · intro h
    refine fnN_injective hℓ m (funext fun p => ?_)
    rw [fnN_mk, fnN_mk]; exact h _ _ p.1.2

/-- Two functions on `ℝ × S¹` define the same class on `Z_a` if they agree on `[0,R] × S¹`. -/
lemma qZo_eq_of {R : ℝ} {m : ℕ} (u v : H (ℓ + m) (δ_nonneg δ h0 hmono m))
    (h : ∀ (s : ℝ) (t : S1), s ∈ Icc 0 R →
      repC (hℓ.trans (Nat.le_add_right ℓ m)) u (s, t) = repC (hℓ.trans (Nat.le_add_right ℓ m)) v (s, t)) :
    qZo ℓ δ h0 hmono (R := R) m u = qZo ℓ δ h0 hmono (R := R) m v := by
  rw [← sub_eq_zero, ← map_sub]
  refine (resQ_eq_zero (ℓ := ℓ) (δ := δ) (h0 := h0) (hmono := hmono) (I := Ioo 0 R)
    (hI := measurableSet_Ioo) (m := m) (u := u - v)).2 ?_
  have e := map_sub (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m)) u v
  unfold Van
  rw [e]
  filter_upwards [Lp.coeFn_sub (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) u)
    (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) v), repC_ae (hℓ.trans (Nat.le_add_right ℓ m)) u,
    repC_ae (hℓ.trans (Nat.le_add_right ℓ m)) v] with y h1 h2 h3 hy
  rw [h1, Pi.sub_apply, sub_eq_zero]
  exact h2.trans ((h _ _ ⟨hy.1.le, hy.2.le⟩).trans h3.symm)

end Fin

/-! ## 4. The gluing, the coretraction and the projection as operators -/

section Ops

/-- `r ↦ (r)_i`: `ℝ^ι` as the `ι`-fold product. -/
def constVec (ι : Type) [Fintype ι] : ScOperator (ScBanach.const (ι → ℝ)) (vecSc ι (ScBanach.const ℝ)) where
  lvl _ := ContinuousLinearMap.id ℝ (ι → ℝ)
  incl_comm _ _ := rfl

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ}
  (hβ : IsCutoff β) (ι : Type) [Fintype ι]

/-- An element of `H^{ℓ+m,δ_m}(ℝ × S¹)` which is `1` on `[0,R] × S¹`. -/
def oneH (R : ℝ) (m : ℕ) : H (ℓ + m) (δ_nonneg δ h0 hmono m) :=
  toH (ℓ + m) (δ_nonneg δ h0 hmono m) (isTest_chiZ R)

/-- The constant functions on `[0,R] × S¹`. -/
def cstZ (R : ℝ) : ScOperator (ScBanach.const ℝ) (scFinOff ℓ δ h0 hmono R) where
  lvl m := (ContinuousLinearMap.id ℝ ℝ).smulRight (qZo ℓ δ h0 hmono (R := R) m (oneH ℓ δ h0 hmono R m))
  incl_comm m (r : ℝ) := by
    have key : (scFinOff ℓ δ h0 hmono R).incl m (qZo ℓ δ h0 hmono (R := R) (m + 1)
        (oneH ℓ δ h0 hmono R (m + 1))) = qZo ℓ δ h0 hmono (R := R) m (oneH ℓ δ h0 hmono R m) :=
      ((resQ ℓ δ h0 hmono (Ioo 0 R) measurableSet_Ioo).incl_comm m _).trans
        (congrArg (qZo ℓ δ h0 hmono (R := R) m) (valCLM_injective (val_toH_eq _)))
    change (scFinOff ℓ δ h0 hmono R).incl m (r • qZo ℓ δ h0 hmono (R := R) (m + 1) _) =
      r • qZo ℓ δ h0 hmono (R := R) m _
    rw [map_smul, key]

/-- The constant maps `Z_a → ℝ^ι`. -/
def finCst (a : ℂ) : ScOperator (ScBanach.const (ι → ℝ)) (finSc ℓ δ h0 hmono ι a) :=
  (vecOp (cstZ ℓ δ h0 hmono (glLength a))).comp (constVec ι)

/-- **The mean over the middle loop** `[w] = ∮ w(R/2, t) dt` of a map on `Z_a`. -/
def finMean (a : ℂ) : ScOperator (finSc ℓ δ h0 hmono ι a) (ScBanach.const (ι → ℝ)) :=
  (vecConst ι).comp (vecOp ((avX ℓ δ h0 hmono hℓ a).comp (extP ℓ δ h0 hmono hβ a)))

/-- **The glued map** `⊕_a(u^x, u^y)` for `a ≠ 0`. -/
def nodGlue (a : ℂ) : ScOperator (nodSc ℓ δ h0 hmono ι) (finSc ℓ δ h0 hmono ι a) :=
  (finPlus ℓ δ h0 hmono hβ ι a).comp (sndSc _ _) + (finCst ℓ δ h0 hmono ι a).comp (fstSc _ _)

/-- **The coretraction at a node**, for `a ≠ 0`:
`f(a, w) = (β_{-2}(w - [w]) + [w], β_{-2}(w - [w]) + [w])`, `[w]` the mean over the middle loop. -/
def nodCut (a : ℂ) : ScOperator (finSc ℓ δ h0 hmono ι a) (nodSc ℓ δ h0 hmono ι) :=
  pairOp (finMean ℓ δ h0 hmono hℓ hβ ι a) (finCo ℓ δ h0 hmono hβ ι a +
    smulSc (-1) ((finCo ℓ δ h0 hmono hβ ι a).comp
      ((finCst ℓ δ h0 hmono ι a).comp (finMean ℓ δ h0 hmono hℓ hβ ι a))))

/-- `½ (∮ h^x(R/2, t) dt + ∮ h^y(-R/2, t) dt)`, and `0` for `a = 0`. -/
def nodAvg (a : ℂ) : ScOperator (pairSc ℓ δ h0 hmono ι) (ScBanach.const (ι → ℝ)) :=
  smulSc (1 / 2) (((vecConst ι).comp (vecOp (avX ℓ δ h0 hmono hℓ a))).comp (fstSc _ _) +
    ((vecConst ι).comp (vecOp (avY ℓ δ h0 hmono hℓ a))).comp (sndSc _ _))

/-- `β_{-2} · ½ (∮ h^x(R/2, t) dt + ∮ h^y(-R/2, t) dt)` at both ends, and `0` for `a = 0`. -/
def nodStep (a : ℂ) : ScOperator (pairSc ℓ δ h0 hmono ι) (pairSc ℓ δ h0 hmono ι) :=
  smulSc (1 / 2) (blockOp (vecOp (rkPP (isStep_β2 hβ) ℓ ℓ δ h0 hmono hℓ a))
    (vecOp (rkPN (isStep_β2 hβ) ℓ ℓ δ h0 hmono hℓ a)) (vecOp (rkNN (isStep_β2 hβ) ℓ ℓ δ h0 hmono hℓ a))
    (vecOp (rkNP (isStep_β2 hβ) ℓ ℓ δ h0 hmono hℓ a)))

/-- **The projection** `τ_a = f(a, ·) ∘ ⊕_a`, written with the terms (M2)–(M5), for all `a`. -/
def nodProj (a : ℂ) : ScOperator (nodSc ℓ δ h0 hmono ι) (nodSc ℓ δ h0 hmono ι) :=
  pairOp (fstSc _ _ + (nodAvg ℓ δ h0 hmono hℓ ι a).comp (sndSc _ _))
    ((gluCut ℓ δ h0 hmono hβ ι a).comp (sndSc _ _) +
      smulSc (-1) ((nodStep ℓ δ h0 hmono hℓ hβ ι a).comp (sndSc _ _)))

/-- **`a ↦ τ_a` is in the class `IsScFam n`** for every `n`. -/
theorem isScFam_nodProj (hδ : 0 < δ 0) (n : ℕ) :
    IsScFam n ℂ (nodSc ℓ δ h0 hmono ι) (nodSc ℓ δ h0 hmono ι) (Metric.ball 0 (stepRad 3))
      (nodProj ℓ δ h0 hmono hℓ hβ ι) := by
  have hs : Metric.ball (0 : ℂ) (stepRad 3) ⊆ Metric.ball 0 (1 / 2) :=
    Metric.ball_subset_ball (stepRad_le 3)
  have hA : IsScFam n ℂ (pairSc ℓ δ h0 hmono ι) (ScBanach.const (ι → ℝ)) (Metric.ball 0 (stepRad 3))
      (nodAvg ℓ δ h0 hmono hℓ ι) :=
    (isScFam_smul (1 / 2) ((((isScFam_vec (isScFam_avX (hℓ := hℓ) n)).sandwich (vecConst ι)
      (ScOperator.id _)).sandwich (ScOperator.id _) (fstSc _ _)).add
      (((isScFam_vec (isScFam_avY (hℓ := hℓ) n)).sandwich (vecConst ι) (ScOperator.id _)).sandwich
        (ScOperator.id _) (sndSc _ _)))).mono hs
  have hS : IsScFam n ℂ (pairSc ℓ δ h0 hmono ι) (pairSc ℓ δ h0 hmono ι) (Metric.ball 0 (stepRad 3))
      (nodStep ℓ δ h0 hmono hℓ hβ ι) :=
    (isScFam_smul (1 / 2) (isScFam_block (isScFam_vec (isScFam_rkPP (isStep_β2 hβ) hδ n))
      (isScFam_vec (isScFam_rkPN (isStep_β2 hβ) hδ n)) (isScFam_vec (isScFam_rkNN (isStep_β2 hβ) hδ n))
      (isScFam_vec (isScFam_rkNP (isStep_β2 hβ) hδ n)))).mono hs
  exact isScFam_pair ((isScFam_const n _ (fstSc _ _)).add (hA.sandwich (ScOperator.id _) (sndSc _ _)))
    (((isScFam_gluCut hβ n).sandwich (ScOperator.id _) (sndSc _ _)).add
      (isScFam_smul (-1) (hS.sandwich (ScOperator.id _) (sndSc _ _))))

variable {ℓ δ h0 hmono ι}

lemma repC_oneH (R : ℝ) (m : ℕ) {s : ℝ} (hs : s ∈ Icc 0 R) (t : S1) :
    repC (hℓ.trans (Nat.le_add_right ℓ m)) (oneH ℓ δ h0 hmono R m) (s, t) = 1 := by
  obtain ⟨t, rfl⟩ := coeCircle_surj t
  rw [oneH, repC_toH, chiZ_one hs]

lemma finCst_apply (a : ℂ) (m : ℕ) (b : ι → ℝ) : finCst ℓ δ h0 hmono ι a m b =
    finMk ℓ δ h0 hmono ι a m fun i => b i • oneH ℓ δ h0 hmono (glLength a) m :=
  funext fun i => (map_smul (qZo ℓ δ h0 hmono (R := glLength a) m) (b i) _).symm

/-- The glued map on representatives. -/
lemma nodGlue_mk (a : ℂ) (m : ℕ) (b : ι → ℝ) (u v : ι → H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    nodGlue ℓ δ h0 hmono hβ ι a m (nodMk ℓ δ h0 hmono ι m b u v) = finMk ℓ δ h0 hmono ι a m fun i =>
      plusRep hβ (glLength a) (glTwist a) (u i) (v i) + b i • oneH ℓ δ h0 hmono (glLength a) m := by
  refine (congrArg₂ (· + ·) (finPlus_mk hβ a m u v) (finCst_apply a m b)).trans ?_
  exact funext fun i => (map_add (qZo ℓ δ h0 hmono (R := glLength a) m) _ _).symm

lemma finMean_mk {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) (m : ℕ)
    (w : ι → H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    finMean ℓ δ h0 hmono hℓ hβ ι a m (finMk ℓ δ h0 hmono ι a m w) =
      fun i => trH (by omega : 1 ≤ ℓ + m) (glLength a / 2) (w i) := by
  funext i
  refine (congrArg (avX ℓ δ h0 hmono hℓ a m) (extP_mk hβ ha ha' m (w i))).trans ?_
  refine (avX_mk ha (ha'.trans_le (stepRad_le 3)) m _).trans ?_
  rw [trH_mulHL, sub_self, hβ.one_of_le _ (by norm_num), one_mul]

lemma trH_oneH {R : ℝ} (hR : 0 ≤ R) (m : ℕ) :
    trH (by omega : 1 ≤ ℓ + m) (R / 2) (oneH ℓ δ h0 hmono R m) = 1 := by
  rw [oneH, trH_toH_s]
  exact chiZ_one ⟨by linarith, by linarith⟩

include hβ in
lemma beta_zero : β 0 = 1 / 2 := by have := hβ.symm 0; rw [neg_zero] at this; linarith

lemma trH_plusRep {R ϑ : ℝ} (m : ℕ) (u v : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    trH (by omega : 1 ≤ ℓ + m) (R / 2) (plusRep hβ R ϑ u v) =
      1 / 2 * (trH (by omega : 1 ≤ ℓ + m) (R / 2) u + trH (by omega : 1 ≤ ℓ + m) (-(R / 2)) v) := by
  rw [plusRep, map_add, trH_mulHL, trH_mulHL, trH_shH, show R / 2 - R = -(R / 2) by ring]
  simp only [βa, sub_self, beta_zero hβ]
  ring

/-- `[b] = b`. -/
theorem finMean_finCst {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) (m : ℕ) (b : ι → ℝ) :
    finMean ℓ δ h0 hmono hℓ hβ ι a m (finCst ℓ δ h0 hmono ι a m b) = b := by
  have hR := glLength_half_pos ha (ha'.trans_le (stepRad_le 3))
  rw [finCst_apply, finMean_mk hℓ hβ ha ha']
  funext i
  rw [map_smul, trH_oneH (by omega) (by linarith), smul_eq_mul, mul_one]

/-- The mean of the glued map. -/
theorem finMean_finPlus {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) (m : ℕ)
    (h : (pairSc ℓ δ h0 hmono ι) m) :
    finMean ℓ δ h0 hmono hℓ hβ ι a m (finPlus ℓ δ h0 hmono hβ ι a m h) =
      nodAvg ℓ δ h0 hmono hℓ ι a m h := by
  obtain ⟨u, v, rfl⟩ := pairMk_surjective m h
  have h2 := ha'.trans_le (stepRad_le 3)
  rw [finPlus_mk, finMean_mk hℓ hβ ha ha']
  funext i
  rw [trH_plusRep (h0 := h0) (hmono := hmono) hℓ hβ m]
  exact (congrArg₂ (fun p q : ℝ => 1 / 2 * (p + q)) (avX_mk (hℓ := hℓ) ha h2 m (u i))
    (avY_mk (hℓ := hℓ) ha h2 m (v i))).symm

include hℓ in
/-- `β_{-2} · r`, `r` a constant map, is the step function at both ends. -/
theorem finCo_finCst {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) (m : ℕ) (r : ι → ℝ) :
    finCo ℓ δ h0 hmono hβ ι a m (finCst ℓ δ h0 hmono ι a m r) =
      (fun i => stepP (isStep_β2 hβ) ℓ δ h0 hmono (glLength a / 2) m (r i),
        fun i => stepN (isStep_β2 hβ) ℓ δ h0 hmono (glLength a / 2) m (r i)) := by
  have hR : 3 < glLength a / 2 := lt_half_glLength ha ha'
  rw [finCst_apply, finCo_mk hβ ha ha']
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · refine Eq.trans ?_ (map_smul (qPo ℓ δ h0 hmono m) (r i) _)
    refine (qPo_eq_iff hℓ _ _).2 fun s t hs => ?_
    obtain ⟨t, rfl⟩ := coeCircle_surj t
    simp only [repC_mulHL, repC_smul, Pi.smul_apply, smul_eq_mul, stepVec, repC_toH]
    rw [trCut_eq_one (by linarith), one_mul, one_mul]
    rcases le_total s (glLength a) with h | h
    · rw [repC_oneH hℓ _ _ ⟨hs, h⟩]; ring
    · rw [hβ.zero_of_ge (by linarith : 1 ≤ s - glLength a / 2 - 2)]; ring
  · refine Eq.trans ?_ (map_smul (qNo ℓ δ h0 hmono m) (r i) _)
    refine (qNo_eq_iff hℓ _ _).2 fun s t hs => ?_
    obtain ⟨t, rfl⟩ := coeCircle_surj t
    simp only [repC_mulHL, repC_smul, Pi.smul_apply, smul_eq_mul, stepVec, repC_toH, repC_shH']
    rw [trCut_eq_one (by linarith), one_mul, neg_one_mul]
    rcases le_total (-glLength a) s with h | h
    · rw [repC_oneH hℓ _ _ ⟨by linarith, by linarith⟩]; ring
    · rw [hβ.zero_of_ge (by linarith : 1 ≤ -s - glLength a / 2 - 2)]; ring

lemma nodGlue_apply (a : ℂ) (m : ℕ) (x : (nodSc ℓ δ h0 hmono ι) m) :
    nodGlue ℓ δ h0 hmono hβ ι a m x =
      finPlus ℓ δ h0 hmono hβ ι a m x.2 + finCst ℓ δ h0 hmono ι a m x.1 := rfl

lemma nodCut_apply (a : ℂ) (m : ℕ) (w : (finSc ℓ δ h0 hmono ι a) m) :
    nodCut ℓ δ h0 hmono hℓ hβ ι a m w = (finMean ℓ δ h0 hmono hℓ hβ ι a m w,
      finCo ℓ δ h0 hmono hβ ι a m w + (-1 : ℝ) • finCo ℓ δ h0 hmono hβ ι a m
        (finCst ℓ δ h0 hmono ι a m (finMean ℓ δ h0 hmono hℓ hβ ι a m w))) := rfl

/-- **`⊕_a ∘ f(a, ·) = id`.** -/
theorem nodGlue_nodCut {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) (m : ℕ)
    (w : (finSc ℓ δ h0 hmono ι a) m) :
    nodGlue ℓ δ h0 hmono hβ ι a m (nodCut ℓ δ h0 hmono hℓ hβ ι a m w) = w := by
  rw [nodCut_apply, nodGlue_apply, map_add, map_smul, finPlus_finCo hβ ha ha',
    finPlus_finCo hβ ha ha', neg_one_smul, add_assoc, neg_add_cancel, add_zero]

/-- The step terms are `β_{-2}` times the mean. -/
theorem nodStep_eq {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) (m : ℕ) (h : (pairSc ℓ δ h0 hmono ι) m) :
    nodStep ℓ δ h0 hmono hℓ hβ ι a m h =
      finCo ℓ δ h0 hmono hβ ι a m (finCst ℓ δ h0 hmono ι a m (nodAvg ℓ δ h0 hmono hℓ ι a m h)) := by
  rw [finCo_finCst hℓ hβ ha ha']
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have key : ∀ (p q : ℝ) (v : (scHalfPosOff ℓ δ h0 hmono) m),
        (1 / 2 : ℝ) • (p • v + q • v) = ((1 / 2 : ℝ) * (p + q)) • v := fun p q v => by
      rw [← add_smul, smul_smul]
    exact key (avX ℓ δ h0 hmono hℓ a m (h.1 i)) (avY ℓ δ h0 hmono hℓ a m (h.2 i))
      (qPo ℓ δ h0 hmono m (stepVec (isStep_β2 hβ) (ℓ + m) (δ_nonneg δ h0 hmono m) (Or.inl rfl) (glLength a / 2)))
  · have key : ∀ (p q : ℝ) (v : (scHalfNegOff ℓ δ h0 hmono) m),
        (1 / 2 : ℝ) • (q • v + p • v) = ((1 / 2 : ℝ) * (p + q)) • v := fun p q v => by
      rw [← add_smul, smul_smul, add_comm]
    exact key (avX ℓ δ h0 hmono hℓ a m (h.1 i)) (avY ℓ δ h0 hmono hℓ a m (h.2 i))
      (qNo ℓ δ h0 hmono m (stepVec (isStep_β2 hβ) (ℓ + m) (δ_nonneg δ h0 hmono m) (Or.inr rfl) (glLength a / 2)))

/-- **`f(a, ·) ∘ ⊕_a = τ_a`**, `0 < |a| < stepRad 3`. -/
theorem nodCut_nodGlue {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) (m : ℕ)
    (x : (nodSc ℓ δ h0 hmono ι) m) :
    nodCut ℓ δ h0 hmono hℓ hβ ι a m (nodGlue ℓ δ h0 hmono hβ ι a m x) =
      nodProj ℓ δ h0 hmono hℓ hβ ι a m x := by
  have e1 : finMean ℓ δ h0 hmono hℓ hβ ι a m (nodGlue ℓ δ h0 hmono hβ ι a m x) =
      nodAvg ℓ δ h0 hmono hℓ ι a m x.2 + x.1 := by
    rw [nodGlue_apply, map_add, finMean_finPlus hℓ hβ ha ha', finMean_finCst hℓ hβ ha ha']
  rw [nodCut_apply, e1, nodGlue_apply, map_add, map_add, map_add, finCo_finPlus hβ ha ha',
    ← nodStep_eq hℓ hβ ha ha']
  refine Prod.ext (add_comm _ _) ?_
  change _ = gluCut ℓ δ h0 hmono hβ ι a m x.2 + (-1 : ℝ) • nodStep ℓ δ h0 hmono hℓ hβ ι a m x.2
  simp only [neg_one_smul]
  abel

/-- **`τ₀ = id`.** -/
theorem nodProj_zero (m : ℕ) (x : (nodSc ℓ δ h0 hmono ι) m) : nodProj ℓ δ h0 hmono hℓ hβ ι 0 m x = x := by
  have h1 : nodAvg ℓ δ h0 hmono hℓ ι 0 m x.2 = 0 := by
    funext i
    refine (congrArg₂ (fun p q : ℝ => (1 / 2 : ℝ) • (p + q)) (avX_zero (hℓ := hℓ) m (x.2.1 i))
      (avY_zero (hℓ := hℓ) m (x.2.2 i))).trans ?_
    change (1 / 2 : ℝ) • ((0 : ℝ) + 0) = 0
    simp
  have h2 : nodStep ℓ δ h0 hmono hℓ hβ ι 0 m x.2 = 0 := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · refine (congrArg₂ (fun p q => (1 / 2 : ℝ) • (p + q)) (rkPP_zero (hℓ := hℓ) (isStep_β2 hβ) m (x.2.1 i))
        (rkPN_zero (hℓ := hℓ) (isStep_β2 hβ) m (x.2.2 i))).trans ?_
      rw [add_zero, smul_zero]; rfl
    · refine (congrArg₂ (fun p q => (1 / 2 : ℝ) • (p + q)) (rkNN_zero (hℓ := hℓ) (isStep_β2 hβ) m (x.2.2 i))
        (rkNP_zero (hℓ := hℓ) (isStep_β2 hβ) m (x.2.1 i))).trans ?_
      rw [add_zero, smul_zero]; rfl
  refine Prod.ext ?_ ?_
  · change x.1 + nodAvg ℓ δ h0 hmono hℓ ι 0 m x.2 = x.1
    rw [h1, add_zero]
  · change gluCut ℓ δ h0 hmono hβ ι 0 m x.2 + (-1 : ℝ) • nodStep ℓ δ h0 hmono hℓ hβ ι 0 m x.2 = x.2
    rw [h2, gluCut_zero, smul_zero, add_zero]

/-- `⊕_a ∘ τ_a = ⊕_a`. -/
theorem nodGlue_nodProj {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) (m : ℕ)
    (x : (nodSc ℓ δ h0 hmono ι) m) :
    nodGlue ℓ δ h0 hmono hβ ι a m (nodProj ℓ δ h0 hmono hℓ hβ ι a m x) =
      nodGlue ℓ δ h0 hmono hβ ι a m x := by
  rw [← nodCut_nodGlue hℓ hβ ha ha', nodGlue_nodCut hℓ hβ ha ha']

/-- **`τ_a ∘ τ_a = τ_a`**, `|a| < stepRad 3`. -/
theorem nodProj_idem {a : ℂ} (ha' : ‖a‖ < stepRad 3) (m : ℕ) (x : (nodSc ℓ δ h0 hmono ι) m) :
    nodProj ℓ δ h0 hmono hℓ hβ ι a m (nodProj ℓ δ h0 hmono hℓ hβ ι a m x) =
      nodProj ℓ δ h0 hmono hℓ hβ ι a m x := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact nodProj_zero hℓ hβ m _
  · rw [← nodCut_nodGlue hℓ hβ ha ha', nodGlue_nodProj hℓ hβ ha ha', nodCut_nodGlue hℓ hβ ha ha']

/-- `τ_a(x) = τ_a(y)` if and only if the glued maps agree: `ker τ_a = ker ⊕_a`. -/
theorem nodProj_eq_iff {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) (m : ℕ)
    (x y : (nodSc ℓ δ h0 hmono ι) m) :
    nodProj ℓ δ h0 hmono hℓ hβ ι a m x = nodProj ℓ δ h0 hmono hℓ hβ ι a m y ↔
      nodGlue ℓ δ h0 hmono hβ ι a m x = nodGlue ℓ δ h0 hmono hβ ι a m y := by
  constructor
  · intro h
    rw [← nodGlue_nodProj hℓ hβ ha ha', h, nodGlue_nodProj hℓ hβ ha ha']
  · intro h
    rw [← nodCut_nodGlue hℓ hβ ha ha', h, nodCut_nodGlue hℓ hβ ha ha']

/-- `x = τ_a(x)` if and only if `x` is a value of the coretraction. -/
theorem nodProj_eq_self_iff {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) (m : ℕ)
    (x : (nodSc ℓ δ h0 hmono ι) m) :
    nodProj ℓ δ h0 hmono hℓ hβ ι a m x = x ↔ ∃ w, x = nodCut ℓ δ h0 hmono hℓ hβ ι a m w := by
  rw [← nodCut_nodGlue hℓ hβ ha ha']
  refine ⟨fun h => ⟨_, h.symm⟩, ?_⟩
  rintro ⟨w, rfl⟩
  rw [nodGlue_nodCut hℓ hβ ha ha']

/-- **`(a, x) ↦ τ_a(x)` is sc-smooth**, `a = 0` included. -/
theorem isScSmooth_nodProj (hδ : 0 < δ 0) :
    IsScSmooth (famDom (nodSc ℓ δ h0 hmono ι) (Metric.ball (0 : ℂ) (stepRad 3)))
      (famMap (nodProj ℓ δ h0 hmono hℓ hβ ι)) :=
  isScSmooth_famMap Metric.isOpen_ball fun n => isScFam_nodProj ℓ δ h0 hmono hℓ hβ ι hδ n

end Ops

/-! ## 5. The values -/

section Values

variable {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ}
  (hβ : IsCutoff β) {ι : Type} [Fintype ι]

/-- The continuous representative on `Z_a = [0,R] × S¹` of an element of `H^{ℓ+m}(Z_a, ℝ^ι)`. -/
def fnZ {a : ℂ} {m : ℕ} (w : (finSc ℓ δ h0 hmono ι a) m) : Zcyl (glLength a) → ι → ℝ := fun z i =>
  repC (hℓ.trans (Nat.le_add_right ℓ m)) ((finMk_surjective a m w).choose i) (z.1.1, z.2)

/-- Classes on `Z_a` which agree have representatives which agree on `[0,R] × S¹`. -/
lemma repC_eq_of_qZo {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) {m : ℕ}
    {u v : H (ℓ + m) (δ_nonneg δ h0 hmono m)}
    (h : qZo ℓ δ h0 hmono (R := glLength a) m u = qZo ℓ δ h0 hmono (R := glLength a) m v)
    {s : ℝ} (hs : s ∈ Icc 0 (glLength a)) (t : S1) :
    repC (hℓ.trans (Nat.le_add_right ℓ m)) u (s, t) = repC (hℓ.trans (Nat.le_add_right ℓ m)) v (s, t) := by
  have hR := lt_half_glLength ha ha'
  rcases le_total (s - glLength a / 2) 0 with h1 | h1
  · have e := congrArg (extP ℓ δ h0 hmono isCutoff_stdCutoff a m) h
    rw [extP_mk _ ha ha', extP_mk _ ha ha', qPo_eq_iff hℓ] at e
    have := e s t hs.1
    rwa [repC_mulHL, repC_mulHL, isCutoff_stdCutoff.one_of_le _ (by simp only; linarith), one_mul, one_mul] at this
  · have e := congrArg (extN ℓ δ h0 hmono isCutoff_stdCutoff a m) h
    rw [extN_mk _ ha ha', extN_mk _ ha ha', qNo_eq_iff hℓ] at e
    have := e (s - glLength a) (t - (glTwist a : S1)) (by linarith [hs.2])
    rw [repC_mulHL, repC_mulHL, isCutoff_stdCutoff.one_of_le _ (by simp only; linarith), one_mul, one_mul,
      repC_shH', repC_shH'] at this
    simpa using this

/-- The values on representatives. -/
lemma fnZ_mk {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) {m : ℕ}
    (w : ι → H (ℓ + m) (δ_nonneg δ h0 hmono m)) (z : Zcyl (glLength a)) (i : ι) :
    fnZ hℓ (finMk ℓ δ h0 hmono ι a m w) z i = repC (hℓ.trans (Nat.le_add_right ℓ m)) (w i) (z.1.1, z.2) :=
  repC_eq_of_qZo hℓ ha ha'
    (congrFun (finMk_surjective a m (finMk ℓ δ h0 hmono ι a m w)).choose_spec i).symm z.1.2 z.2

/-- An element of `H^{ℓ+m}(Z_a, ℝ^ι)` is determined by its values. -/
theorem fnZ_injective {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) (m : ℕ) :
    Injective (fnZ hℓ : (finSc ℓ δ h0 hmono ι a) m → _) := by
  intro w w' h
  obtain ⟨u, rfl⟩ := finMk_surjective a m w
  obtain ⟨v, rfl⟩ := finMk_surjective a m w'
  refine funext fun i => qZo_eq_of hℓ _ _ fun s t hs => ?_
  have := congrFun (congrFun h (⟨s, hs⟩, t)) i
  rwa [fnZ_mk hℓ ha ha', fnZ_mk hℓ ha ha'] at this

/-- **The values of the glued map** are the ones of the memoir's `⊕_a(u^x, u^y)`. -/
theorem fnZ_nodGlue {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) {m : ℕ} (x : (nodSc ℓ δ h0 hmono ι) m) :
    fnZ hℓ (nodGlue ℓ δ h0 hmono hβ ι a m x) =
      glue β (glLength a) (glTwist a) (endX hℓ x, endY hℓ x) := by
  obtain ⟨b, u, v, rfl⟩ := nodMk_surjective m x
  funext z i
  rw [nodGlue_mk, fnZ_mk hℓ ha ha', repC_add, Pi.add_apply, repC_plusRep, repC_smul, Pi.smul_apply,
    repC_oneH hℓ _ _ z.1.2]
  simp only [glue, Neck.extP, Neck.extN, Pi.add_apply, Pi.smul_apply, endX_nodMk, endY_nodMk,
    smul_eq_mul, sh, βa, max_eq_left z.1.2.1, min_eq_left (sub_nonpos.2 z.1.2.2)]
  ring

/-- The mean `[w]` over the middle loop, as a vector. -/
def midMean {a : ℂ} {m : ℕ} (w : (finSc ℓ δ h0 hmono ι a) m) : ι → ℝ :=
  finMean ℓ δ h0 hmono hℓ hβ ι a m w

lemma repC_sub_oneH {R : ℝ} {m : ℕ} (W : H (ℓ + m) (δ_nonneg δ h0 hmono m)) (r : ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 R) (t : S1) :
    repC (hℓ.trans (Nat.le_add_right ℓ m)) (W - r • oneH ℓ δ h0 hmono R m) (s, t) =
      repC (hℓ.trans (Nat.le_add_right ℓ m)) W (s, t) - r := by
  rw [sub_eq_add_neg, ← neg_smul, repC_add, Pi.add_apply, repC_smul, Pi.smul_apply, repC_oneH hℓ _ _ hs,
    smul_eq_mul, mul_one, ← sub_eq_add_neg]

/-- **The values of the mean**: `[w] = ∮ w(R/2, t) dt`. -/
theorem finMean_eq {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) {m : ℕ} (w : (finSc ℓ δ h0 hmono ι a) m)
    (i : ι) : midMean hℓ hβ w i = ∫ t in (0 : ℝ)..1,
      fnZ hℓ w (⟨glLength a / 2, by
        have := glLength_half_pos ha (ha'.trans_le (stepRad_le 3)); constructor <;> linarith⟩, (t : S1)) i := by
  obtain ⟨u, rfl⟩ := finMk_surjective a m w
  rw [midMean, finMean_mk hℓ hβ ha ha']
  refine (trH_eq_integral hℓ (h0 := h0) (hmono := hmono) (glLength a / 2) (u i)).trans ?_
  exact intervalIntegral.integral_congr fun t _ => (fnZ_mk hℓ ha ha' u (⟨glLength a / 2, _⟩, (t : S1)) i).symm

/-- The coretraction on representatives, `W` a function with the class `w` on `Z_a`. -/
lemma nodCut_mk {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) (m : ℕ)
    (W : ι → H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    nodCut ℓ δ h0 hmono hℓ hβ ι a m (finMk ℓ δ h0 hmono ι a m W) =
      nodMk ℓ δ h0 hmono ι m (finMean ℓ δ h0 hmono hℓ hβ ι a m (finMk ℓ δ h0 hmono ι a m W))
        (fun i => mulHL _ ((isStep_β2 hβ).mult_shift (glLength a / 2) (ℓ + m))
          (W i - midMean hℓ hβ (finMk ℓ δ h0 hmono ι a m W) i •
            oneH ℓ δ h0 hmono (glLength a) m))
        (fun i => mulHL _ ((isStep_β2 hβ).mult_refl (glLength a / 2) (ℓ + m))
          (shH (-glLength a) (-glTwist a) (W i -
            midMean hℓ hβ (finMk ℓ δ h0 hmono ι a m W) i •
              oneH ℓ δ h0 hmono (glLength a) m))) := by
  rw [nodCut_apply]
  refine Prod.ext rfl ?_
  change finCo ℓ δ h0 hmono hβ ι a m (finMk ℓ δ h0 hmono ι a m W) + _ = pairMk m _ _
  rw [neg_one_smul, ← sub_eq_add_neg, ← map_sub, ← finCo_mk hβ ha ha', finCst_apply]
  refine congrArg _ (funext fun i => ?_)
  exact (map_sub (qZo ℓ δ h0 hmono (R := glLength a) m) _ _).symm

/-- **The values of the coretraction on `ℝ⁺ × S¹`**: `u^x = [w] + β(s - R/2 - 2)(w - [w])`; the factor
vanishes for `s ≥ R`. -/
theorem endX_nodCut {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) {m : ℕ} (w : (finSc ℓ δ h0 hmono ι a) m)
    (p : HalfP) (i : ι) : endX hℓ (nodCut ℓ δ h0 hmono hℓ hβ ι a m w) p i =
      midMean hℓ hβ w i + β (p.1 - glLength a / 2 - 2) *
        (extZ (R := glLength a) (by linarith [lt_half_glLength ha ha']) (fnZ hℓ w) (p.1, p.2) i -
          midMean hℓ hβ w i) := by
  have hR := lt_half_glLength ha ha'
  obtain ⟨W, rfl⟩ := finMk_surjective a m w
  rw [nodCut_mk hℓ hβ ha ha', endX_nodMk, repC_mulHL]
  congr 1
  rcases le_total p.1.1 (glLength a) with h | h
  · have h1 : p.1.1 ∈ Icc 0 (glLength a) := ⟨p.1.2, h⟩
    rw [extZ_of_mem _ _ h1, fnZ_mk hℓ ha ha', repC_sub_oneH hℓ _ _ h1]
  · rw [hβ.zero_of_ge (by linarith : 1 ≤ p.1.1 - glLength a / 2 - 2), zero_mul, zero_mul]

/-- **The values of the coretraction on `ℝ⁻ × S¹`**:
`u^y = [w] + β(-s' - R/2 - 2)(w(s' + R, t' + ϑ) - [w])`; the factor vanishes for `s' ≤ -R`. -/
theorem endY_nodCut {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) {m : ℕ} (w : (finSc ℓ δ h0 hmono ι a) m)
    (p : HalfN) (i : ι) : endY hℓ (nodCut ℓ δ h0 hmono hℓ hβ ι a m w) p i =
      midMean hℓ hβ w i + β (-p.1 - glLength a / 2 - 2) *
        (extZ (R := glLength a) (by linarith [lt_half_glLength ha ha']) (fnZ hℓ w)
          (ush (glLength a) (glTwist a) (p.1, p.2)) i -
          midMean hℓ hβ w i) := by
  have hR := lt_half_glLength ha ha'
  have hp : p.1.1 ≤ 0 := p.1.2
  obtain ⟨W, rfl⟩ := finMk_surjective a m w
  rw [nodCut_mk hℓ hβ ha ha', endY_nodMk, repC_mulHL, repC_shH']
  congr 1
  rcases le_total (-glLength a) p.1.1 with h | h
  · have h1 : p.1.1 + glLength a ∈ Icc 0 (glLength a) := ⟨by linarith, by linarith⟩
    simp only [ush, sub_neg_eq_add, AddCircle.coe_neg]
    rw [extZ_of_mem _ _ h1, fnZ_mk hℓ ha ha', repC_sub_oneH hℓ _ _ h1]
  · rw [hβ.zero_of_ge (by linarith : 1 ≤ -p.1.1 - glLength a / 2 - 2), zero_mul, zero_mul]

/-- **`u^x = w` where `β(s - R/2) ≠ 0`**, i.e. for `s ≤ R/2 + 1`. -/
theorem endX_nodCut_eq {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) {m : ℕ}
    (w : (finSc ℓ δ h0 hmono ι a) m) (z : Zcyl (glLength a)) (h : z.1.1 ≤ glLength a / 2 + 1) :
    endX hℓ (nodCut ℓ δ h0 hmono hℓ hβ ι a m w) (⟨z.1, z.1.2.1⟩, z.2) = fnZ hℓ w z := by
  funext i
  rw [endX_nodCut hℓ hβ ha ha', hβ.one_of_le _ (by simp only; linarith), one_mul, extZ_mk]
  ring

/-- **`u^y = w` where `1 - β(s - R/2) ≠ 0`**, i.e. for `s ≥ R/2 - 1`. -/
theorem endY_nodCut_eq {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) {m : ℕ}
    (w : (finSc ℓ δ h0 hmono ι a) m) (z : Zcyl (glLength a)) (h : glLength a / 2 - 1 ≤ z.1.1) :
    endY hℓ (nodCut ℓ δ h0 hmono hℓ hβ ι a m w)
      (⟨z.1 - glLength a, sub_nonpos.2 z.1.2.2⟩, z.2 - (glTwist a : S1)) = fnZ hℓ w z := by
  funext i
  have e : ush (glLength a) (glTwist a) (z.1.1 - glLength a, z.2 - (glTwist a : S1)) = (z.1.1, z.2) :=
    ush_sh (R := glLength a) (ϑ := glTwist a) (z.1.1, z.2)
  rw [endY_nodCut hℓ hβ ha ha', hβ.one_of_le _ (by simp only; linarith), one_mul]
  simp only [e]
  rw [extZ_mk]
  ring

/-- **Gluing commutes with every map of the target**: for `(u^x, u^y) = f(a, w)` and any map `G`,
`⊕_a(G ∘ u^x, G ∘ u^y) = G ∘ w`.  Here only `u^x = w` where `β(s - R/2) ≠ 0` and `u^y = w` where
`β(s - R/2) ≠ 1` are used. -/
theorem glue_comp_nodCut {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (G : (ι → ℝ) → V) {a : ℂ}
    (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) {m : ℕ} (w : (finSc ℓ δ h0 hmono ι a) m) :
    glue β (glLength a) (glTwist a) (G ∘ endX hℓ (nodCut ℓ δ h0 hmono hℓ hβ ι a m w),
      G ∘ endY hℓ (nodCut ℓ δ h0 hmono hℓ hβ ι a m w)) = G ∘ fnZ hℓ w := by
  funext z
  simp only [glue, Neck.extP, Neck.extN, sh, max_eq_left z.1.2.1, min_eq_left (sub_nonpos.2 z.1.2.2), comp_apply]
  have hx : βa β (glLength a) z.1.1 • G (endX hℓ (nodCut ℓ δ h0 hmono hℓ hβ ι a m w) (⟨z.1, z.1.2.1⟩, z.2)) =
      βa β (glLength a) z.1.1 • G (fnZ hℓ w z) := by
    rcases le_total z.1.1 (glLength a / 2 + 1) with h | h
    · rw [endX_nodCut_eq hℓ hβ ha ha' w z h]
    · rw [βa, hβ.zero_of_ge (by linarith), zero_smul, zero_smul]
  have hy : (1 - βa β (glLength a) z.1.1) • G (endY hℓ (nodCut ℓ δ h0 hmono hℓ hβ ι a m w)
      (⟨z.1 - glLength a, sub_nonpos.2 z.1.2.2⟩, z.2 - (glTwist a : S1))) =
      (1 - βa β (glLength a) z.1.1) • G (fnZ hℓ w z) := by
    rcases le_total (glLength a / 2 - 1) z.1.1 with h | h
    · rw [endY_nodCut_eq hℓ hβ ha ha' w z h]
    · rw [βa, hβ.one_of_le _ (by linarith), sub_self, zero_smul, zero_smul]
  refine (congrArg₂ (· + ·) hx hy).trans ?_
  rw [← add_smul, add_sub_cancel, one_smul]

end Values

/-! ## 6. Composition with maps of the target -/

section PushHalf

variable {I J : Set ℝ} (hI : HalfSet I J) (hJ : IsClosed J) {E : ScBanach} (M : SobModel I E)
  (hk : ∀ m, 2 ≤ M.k m) (hd : 0 < M.δ 0) {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The points `(b, z)` with `b ∈ O` and `b + z ∈ O`, for all `t`. -/
def pushSymDom (O : Set (ι → ℝ)) : Set ((ι → ℝ) × ℝ × (ι → ℝ)) := {q | q.1 ∈ O ∧ q.1 + q.2.2 ∈ O}

/-- `Ψ(b, t, z) = Φ(b + z) - Φ(b)`. -/
def pushSym (Φ : (ι → ℝ) → κ → ℝ) (j : κ) (q : (ι → ℝ) × ℝ × (ι → ℝ)) : ℝ :=
  Φ (q.1 + q.2.2) j - Φ q.1 j

lemma nemOn_pushSym {O : Set (ι → ℝ)} (hO : IsOpen O) {Φ : (ι → ℝ) → κ → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ O)
    (j : κ) : Orbit.NemOn (pushSymDom O) (pushSym Φ j) where
  isOpen := (hO.preimage continuous_fst).inter
    (hO.preimage (continuous_fst.add (continuous_snd.comp continuous_snd)))
  periodic_dom _ _ _ := Iff.rfl
  smooth := by
    have h := contDiffOn_pi.1 hΦ j
    refine ContDiffOn.sub (h.comp (contDiff_fst.add (contDiff_snd.comp contDiff_snd)).contDiffOn
      fun q hq => hq.2) (h.comp contDiff_fst.contDiffOn fun q hq => hq.1)
  periodic _ _ _ _ := rfl
  zero p t _ := by simp only [pushSym, add_zero, sub_self]

/-- The pairs `(b, h)`, `b ∈ O`, for which all values of `b + h` lie in `O`. -/
def valDom (O : Set (ι → ℝ)) : Set (((ScBanach.const (ι → ℝ)).prod (vecSc ι E)) 0) :=
  {x | x.1 ∈ O ∧ ∀ p : J × S1, (fun i => (show ι → ℝ from x.1) i + fnC J M (hk 0) (x.2 i) p) ∈ O}

include hI hJ hd in
/-- **A uniform radius**: the closure of the values of `b + h` is compact, since `h → 0` at the end. -/
lemma exists_radius {O : Set (ι → ℝ)} (hO : IsOpen O) {b : ι → ℝ} (hb : b ∈ O) (h : ι → E 0)
    (hv : ∀ p : J × S1, (fun i => b i + fnC J M (hk 0) (h i) p) ∈ O) :
    ∃ ε > 0, ball b ε ⊆ O ∧ ∀ p : J × S1, ball (fun i => b i + fnC J M (hk 0) (h i) p) ε ⊆ O := by
  obtain ⟨η, hη, hηO⟩ := Metric.isOpen_iff.1 hO b hb
  choose S hS using fun i => exists_lt_of_mem (hk := hk 0) hd (fnEquiv M hI 0 (hk 0) (h i)).2 (half_pos hη)
  set F : J × S1 → ι → ℝ := fun p i => b i + fnC J M (hk 0) (h i) p with hF
  have hFc : Continuous F := continuous_pi fun i =>
    continuous_const.add (continuous_restrC (J := J) (M.δ_nonneg 0) (hk 0) (M.lift (h i)))
  set S₀ := ∑ i, |S i| with hS₀
  have hSle : ∀ i, S i ≤ S₀ := fun i => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |S i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hK : IsCompact ((((↑) : J → ℝ) ⁻¹' Icc (-S₀) S₀) ×ˢ (univ : Set S1)) :=
    (hJ.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc).prod isCompact_univ
  obtain ⟨δ₁, hδ₁, h1⟩ := (hK.image hFc).exists_thickening_subset_open hO
    (by rintro _ ⟨p, -, rfl⟩; exact hv p)
  refine ⟨min (η / 2) δ₁, lt_min (half_pos hη) hδ₁, fun z hz => hηO (ball_subset_ball
    ((min_le_left _ _).trans (by linarith)) hz), fun p z hz => ?_⟩
  by_cases hp : p.1.1 ∈ Icc (-S₀) S₀
  · refine h1 (Metric.mem_thickening_iff.2 ⟨F p, mem_image_of_mem F ⟨hp, mem_univ _⟩, ?_⟩)
    exact (mem_ball.1 hz).trans_le (min_le_right _ _)
  · have hp' : S₀ ≤ |(p.1 : ℝ)| := by
      by_contra hc
      exact hp (abs_le.1 (not_le.1 hc).le)
    have h2 : dist (F p) b < η / 2 := by
      rw [dist_pi_lt_iff (half_pos hη)]
      intro i
      rw [Real.dist_eq, hF]
      simp only [add_sub_cancel_left]
      exact hS i p ((hSle i).trans hp')
    refine hηO (mem_ball.2 ?_)
    have h3 := (mem_ball.1 hz).trans_le (min_le_left _ _)
    linarith [dist_triangle z (F p) b]

include hI hJ hd in
/-- The domain in terms of the admissible pairs of the theorem on composition. -/
theorem valDom_eq {O : Set (ι → ℝ)} (hO : IsOpen O) :
    valDom (J := J) M hk O = M.adm (pushSymDom O) 0 := by
  ext ⟨b, h⟩
  constructor
  · rintro ⟨hb, hv⟩
    obtain ⟨ε, hε, h1, h2⟩ := exists_radius hI hJ M hk hd hO hb h hv
    have key : ∀ (t : ℝ) (z : ι → ℝ), ball (b + z) ε ⊆ O → ball ((b, t, z) : (ι → ℝ) × ℝ × (ι → ℝ)) (ε / 2) ⊆
        pushSymDom O := by
      rintro t z hz ⟨b', t', z'⟩ hq
      rw [mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at hq
      refine ⟨h1 (mem_ball.2 (by linarith [hq.1])), hz (mem_ball.2 ?_)⟩
      exact (dist_add_add_le _ _ _ _).trans_lt (by linarith [hq.1, hq.2.2])
    refine ⟨ε / 2, half_pos hε, fun t => key t 0 (by rwa [add_zero]), ?_⟩
    filter_upwards [ae_all_iff.2 fun i => repC_ae (hk 0) (M.lift (m := 0) (h i))] with y e hy
    refine key y.2 _ ?_
    have := h2 (⟨y.1, hI.sub hy⟩, (y.2 : S1))
    have e2 : (b + fun i => M.fn (m := 0) (h i) y) =
        fun i => b i + fnC J M (hk 0) (h i) (⟨y.1, hI.sub hy⟩, (y.2 : S1)) :=
      funext fun i => congrArg (b i + ·) (e i)
    rw [← e2] at this
    exact this
  · rintro ⟨ε, hε, h1, h2⟩
    refine ⟨(h1 0 (mem_ball_self hε)).1, fun p => ?_⟩
    set F : J × S1 → ι → ℝ := fun p i => b i + fnC J M (hk 0) (h i) p with hF
    have hFc : Continuous F := continuous_pi fun i =>
      continuous_const.add (continuous_restrC (J := J) (M.δ_nonneg 0) (hk 0) (M.lift (h i)))
    have hC : IsClosed {z : ι → ℝ | ball z ε ⊆ O} := by
      rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro z hz
      obtain ⟨w, hw, hwO⟩ := Set.not_subset.1 hz
      refine ⟨ε - dist w z, by linarith [mem_ball.1 hw], fun z' hz' hc => hwO (hc (mem_ball.2 ?_))⟩
      have h3 := dist_triangle w z z'
      rw [dist_comm z z'] at h3
      linarith [mem_ball.1 hz']
    refine (hI.mem_of_ae (hC.preimage hFc) ?_ p : ball (F p) ε ⊆ O) (mem_ball_self hε)
    filter_upwards [h2, ae_all_iff.2 fun i => repC_ae (hk 0) (M.lift (m := 0) (h i))] with y e1 e2 hy
    intro z hz
    have e3 : F (⟨y.1, hI.sub hy⟩, (y.2 : S1)) = b + fun i => M.fn (m := 0) (h i) y :=
      funext fun i => congrArg (b i + ·) (e2 i).symm
    rw [e3] at hz
    have h4 : ((b, y.2, z - b) : (ι → ℝ) × ℝ × (ι → ℝ)) ∈ pushSymDom O := e1 hy (by
      rw [mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
      refine ⟨by rw [dist_self]; exact hε, by rw [dist_self]; exact hε, ?_⟩
      rw [mem_ball, dist_eq_norm] at hz
      rw [dist_eq_norm]
      refine lt_of_eq_of_lt (congrArg norm ?_) hz
      simp only
      abel)
    have := h4.2
    simpa using this

include hI hJ hd in
theorem isOpen_valDom {O : Set (ι → ℝ)} (hO : IsOpen O) : IsOpen (valDom (J := J) M hk O) := by
  rw [valDom_eq hI hJ M hk hd hO]; exact M.isOpen_adm _ (hk 0)

/-- `(b, h) ↦ Φ(b + h) - Φ(b)`. -/
def pushHalf (Φ : (ι → ℝ) → κ → ℝ) :
    ((ScBanach.const (ι → ℝ)).prod (vecSc ι E)) 0 → (vecSc κ E) 0 := M.compOnSc (pushSym Φ)

include hI hJ hd in
/-- **`(b, h) ↦ Φ(b + h) - Φ(b)` is sc-smooth** on the open set of the pairs with values in `O`. -/
theorem isScSmooth_pushHalf {O : Set (ι → ℝ)} (hO : IsOpen O) {Φ : (ι → ℝ) → κ → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ O) :
    IsScSmooth (E := (ScBanach.const (ι → ℝ)).prod (vecSc ι E)) (F := vecSc κ E) (valDom (J := J) M hk O)
      (pushHalf M Φ) := by
  have hd1 := Orbit.isScDomain_of_isOpen (isOpen_valDom hI hJ M hk hd hO)
  have hd2 := Orbit.isScDomain_of_isOpen (M.isOpen_admSc (fun _ : κ => pushSymDom O) hk)
  refine IsScSmooth.comp hd1 hd2 (M.isScSmooth_compOnSc (nemOn_pushSym hO hΦ) hk)
    ((ScOperator.id _).isScSmooth hd1) fun x hx j => ?_
  rw [valDom_eq hI hJ M hk hd hO] at hx
  exact hx

include hI hJ hd in
/-- The values: `Φ(b + h(s,t)) - Φ(b)` at every point. -/
theorem fnC_pushHalf {O : Set (ι → ℝ)} (hO : IsOpen O) {Φ : (ι → ℝ) → κ → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ O)
    {x : ((ScBanach.const (ι → ℝ)).prod (vecSc ι E)) 0} (hx : x ∈ valDom (J := J) M hk O) (p : J × S1)
    (j : κ) : fnC J M (hk 0) (pushHalf M Φ x j) p =
      Φ (fun i => (show ι → ℝ from x.1) i + fnC J M (hk 0) (x.2 i) p) j - Φ x.1 j := by
  have hx' := hx
  rw [valDom_eq hI hJ M hk hd hO] at hx'
  have hFc : Continuous fun p : J × S1 => fun i => (show ι → ℝ from x.1) i + fnC J M (hk 0) (x.2 i) p :=
    continuous_pi fun i =>
      continuous_const.add (continuous_restrC (J := J) (M.δ_nonneg 0) (hk 0) (M.lift (x.2 i)))
  have hG : Continuous fun p : J × S1 =>
      Φ (fun i => (show ι → ℝ from x.1) i + fnC J M (hk 0) (x.2 i) p) j - Φ x.1 j :=
    ((continuous_apply j).comp (hΦ.continuousOn.comp_continuous hFc hx.2)).sub continuous_const
  refine congrFun (hI.eq_of_ae (continuous_restrC (J := J) (M.δ_nonneg 0) (hk 0) (M.lift (pushHalf M Φ x j))) hG ?_) p
  filter_upwards [M.fn_compOn (nemOn_pushSym hO hΦ j) (hk 0) hx',
    repC_ae (hk 0) (M.lift (m := 0) (pushHalf M Φ x j)),
    ae_all_iff.2 fun i => repC_ae (hk 0) (M.lift (m := 0) (x.2 i))] with y h1 h2 h3 hy
  refine h2.symm.trans ((h1 hy).trans ?_)
  exact congrArg (fun z : ι → ℝ => Φ z j - Φ x.1 j) (funext fun i => congrArg ((show ι → ℝ from x.1) i + ·) (h3 i))

end PushHalf

/-- Restriction to a smaller domain. -/
lemma isScSmooth_subset {E F : ScBanach} {U V : Set (E 0)} {f : E 0 → F 0} (hU : IsScDomain E U)
    (hV : IsScDomain E V) (hf : IsScSmooth V f) (h : U ⊆ V) : IsScSmooth U f :=
  IsScSmooth.comp hU hV hf (isScSmooth_id hU) h

/-! ## 7. The retraction `P = τ ∘ Φ_* ∘ τ` -/

section Retraction

variable {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hδ : 0 < δ 0)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The pairs `(u^x, u^y)` with values in `O`, the value at the node included. -/
def nodDom (O : Set (ι → ℝ)) : Set ((nodSc ℓ δ h0 hmono ι) 0) :=
  {x | nodVal x ∈ O ∧ (∀ p, endX hℓ x p ∈ O) ∧ ∀ p, endY hℓ x p ∈ O}

/-- `(b, h^x, h^y) ↦ (b, h^x)`. -/
def nodFstOp : ScOperator (nodSc ℓ δ h0 hmono ι)
    ((ScBanach.const (ι → ℝ)).prod (vecSc ι (scHalfPosOff ℓ δ h0 hmono))) :=
  pairOp (fstSc _ _) ((fstSc _ _).comp (sndSc _ _))

/-- `(b, h^x, h^y) ↦ (b, h^y)`. -/
def nodSndOp : ScOperator (nodSc ℓ δ h0 hmono ι)
    ((ScBanach.const (ι → ℝ)).prod (vecSc ι (scHalfNegOff ℓ δ h0 hmono))) :=
  pairOp (fstSc _ _) ((sndSc _ _).comp (sndSc _ _))

private lemma hkP (hℓ : 2 ≤ ℓ) : ∀ m, 2 ≤ (mPos δ h0 hmono ℓ).k m := fun m => hℓ.trans (Nat.le_add_right ℓ m)
private lemma hkN (hℓ : 2 ≤ ℓ) : ∀ m, 2 ≤ (mNeg δ h0 hmono ℓ).k m := fun m => hℓ.trans (Nat.le_add_right ℓ m)

lemma mem_nodDom_iff {O : Set (ι → ℝ)} {x : (nodSc ℓ δ h0 hmono ι) 0} : x ∈ nodDom hℓ O ↔
    nodFstOp 0 x ∈ valDom (J := Ici 0) (mPos δ h0 hmono ℓ) (hkP hℓ) O ∧
      nodSndOp 0 x ∈ valDom (J := Iic 0) (mNeg δ h0 hmono ℓ) (hkN hℓ) O :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩

include hδ in
/-- The set of the pairs with values in an open set is open. -/
theorem isOpen_nodDom {O : Set (ι → ℝ)} (hO : IsOpen O) :
    IsOpen (nodDom hℓ O : Set ((nodSc ℓ δ h0 hmono ι) 0)) := by
  have h1 := (isOpen_valDom halfPos isClosed_Ici (mPos δ h0 hmono ℓ) (hkP hℓ) hδ hO).preimage
    (nodFstOp (ℓ := ℓ) (δ := δ) (h0 := h0) (hmono := hmono) (ι := ι) 0).continuous
  have h2 := (isOpen_valDom halfNeg isClosed_Iic (mNeg δ h0 hmono ℓ) (hkN hℓ) hδ hO).preimage
    (nodSndOp (ℓ := ℓ) (δ := δ) (h0 := h0) (hmono := hmono) (ι := ι) 0).continuous
  have e : (nodDom hℓ O : Set ((nodSc ℓ δ h0 hmono ι) 0)) = _ := Set.ext fun x => mem_nodDom_iff hℓ
  rw [e]; exact h1.inter h2

/-- **The composition** `Φ_*(u^x, u^y) = (Φ ∘ u^x, Φ ∘ u^y)`. -/
def nodPush (Φ : (ι → ℝ) → κ → ℝ) (x : (nodSc ℓ δ h0 hmono ι) 0) : (nodSc ℓ δ h0 hmono κ) 0 :=
  (Φ (nodVal x), pushHalf (mPos δ h0 hmono ℓ) Φ (nodFstOp 0 x), pushHalf (mNeg δ h0 hmono ℓ) Φ (nodSndOp 0 x))

section Push

variable {O : Set (ι → ℝ)} (hO : IsOpen O) {Φ : (ι → ℝ) → κ → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ O)
include hδ hO hΦ

/-- `Φ_*(x)^x = Φ ∘ u^x`. -/
theorem endX_nodPush {x : (nodSc ℓ δ h0 hmono ι) 0} (hx : x ∈ nodDom hℓ O) (p : HalfP) :
    endX hℓ (nodPush Φ x) p = Φ (endX hℓ x p) := by
  funext j
  have h := fnC_pushHalf halfPos isClosed_Ici (mPos δ h0 hmono ℓ) (hkP hℓ) hδ hO hΦ
    ((mem_nodDom_iff hℓ).1 hx).1 p j
  exact (congrArg (Φ (nodVal x) j + ·) h).trans (add_sub_cancel _ _)

/-- `Φ_*(x)^y = Φ ∘ u^y`. -/
theorem endY_nodPush {x : (nodSc ℓ δ h0 hmono ι) 0} (hx : x ∈ nodDom hℓ O) (p : HalfN) :
    endY hℓ (nodPush Φ x) p = Φ (endY hℓ x p) := by
  funext j
  have h := fnC_pushHalf halfNeg isClosed_Iic (mNeg δ h0 hmono ℓ) (hkN hℓ) hδ hO hΦ
    ((mem_nodDom_iff hℓ).1 hx).2 p j
  exact (congrArg (Φ (nodVal x) j + ·) h).trans (add_sub_cancel _ _)

/-- **`Φ_*` is sc-smooth** on the open set of the pairs with values in `O`. -/
theorem isScSmooth_nodPush : IsScSmooth (E := nodSc ℓ δ h0 hmono ι) (F := nodSc ℓ δ h0 hmono κ)
    (nodDom hℓ O) (nodPush Φ) := by
  have hd := Orbit.isScDomain_of_isOpen (isOpen_nodDom (h0 := h0) (hmono := hmono) hℓ hδ hO)
  have h1 : IsScSmooth (E := nodSc ℓ δ h0 hmono ι) (F := ScBanach.const (κ → ℝ)) (nodDom hℓ O)
      (fun x => Φ (nodVal x)) :=
    IsScSmooth.of_contDiffOn_finiteDimensional hd
      (hΦ.comp (contDiff_fst.contDiffOn) fun x hx => hx.1)
  have h2 := IsScSmooth.comp hd
    (Orbit.isScDomain_of_isOpen (isOpen_valDom halfPos isClosed_Ici (mPos δ h0 hmono ℓ) (hkP hℓ) hδ hO))
    (isScSmooth_pushHalf halfPos isClosed_Ici (mPos δ h0 hmono ℓ) (hkP hℓ) hδ hO hΦ)
    ((nodFstOp (ℓ := ℓ) (δ := δ) (h0 := h0) (hmono := hmono) (ι := ι)).isScSmooth hd)
    fun x hx => ((mem_nodDom_iff hℓ).1 hx).1
  have h3 := IsScSmooth.comp hd
    (Orbit.isScDomain_of_isOpen (isOpen_valDom halfNeg isClosed_Iic (mNeg δ h0 hmono ℓ) (hkN hℓ) hδ hO))
    (isScSmooth_pushHalf halfNeg isClosed_Iic (mNeg δ h0 hmono ℓ) (hkN hℓ) hδ hO hΦ)
    ((nodSndOp (ℓ := ℓ) (δ := δ) (h0 := h0) (hmono := hmono) (ι := ι)).isScSmooth hd)
    fun x hx => ((mem_nodDom_iff hℓ).1 hx).2
  exact h1.scPair hd (h2.scPair hd h3)

end Push

variable (ℓ δ h0 hmono ι) in
/-- The scale of the triples `(a, u^x, u^y)`. -/
abbrev parNod : ScBanach := (ScBanach.const ℂ).prod (nodSc ℓ δ h0 hmono ι)

/-- **The domain**: `|a| < stepRad 3`, and the values of `τ_a(u^x, u^y)` lie in `O`. -/
def retDom (O : Set (ι → ℝ)) : Set ((parNod ℓ δ h0 hmono ι) 0) :=
  {q | q ∈ famDom (nodSc ℓ δ h0 hmono ι) (Metric.ball (0 : ℂ) (stepRad 3)) ∧
    nodProj ℓ δ h0 hmono hℓ hβ ι q.1 0 q.2 ∈ nodDom hℓ O}

/-- `P_a(u) = τ_a(Φ_*(τ_a(u)))`. -/
def nodRetAt (Φ : (ι → ℝ) → ι → ℝ) (a : ℂ) (x : (nodSc ℓ δ h0 hmono ι) 0) : (nodSc ℓ δ h0 hmono ι) 0 :=
  nodProj ℓ δ h0 hmono hℓ hβ ι a 0 (nodPush Φ (nodProj ℓ δ h0 hmono hℓ hβ ι a 0 x))

/-- **`P(a, u) = (a, τ_a(Φ_*(τ_a(u))))`.** -/
def nodRet (Φ : (ι → ℝ) → ι → ℝ) (q : (parNod ℓ δ h0 hmono ι) 0) : (parNod ℓ δ h0 hmono ι) 0 :=
  (q.1, nodRetAt hℓ hβ Φ q.1 q.2)

lemma nodRet_eq_iff (Φ : (ι → ℝ) → ι → ℝ) (a : ℂ) (x y : (nodSc ℓ δ h0 hmono ι) 0) :
    nodRet hℓ hβ Φ (a, x) = (a, y) ↔ nodRetAt hℓ hβ Φ a x = y :=
  ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩

lemma norm_lt_of_mem_retDom {O : Set (ι → ℝ)} {q : (parNod ℓ δ h0 hmono ι) 0}
    (hq : q ∈ retDom hℓ hβ O) : ‖(show ℂ from q.1)‖ < stepRad 3 := by
  have h : (show ℂ from q.1) ∈ Metric.ball (0 : ℂ) (stepRad 3) := hq.1
  simpa using h

include hδ in
theorem isOpen_retDom {O : Set (ι → ℝ)} (hO : IsOpen O) :
    IsOpen (retDom hℓ hβ O : Set ((parNod ℓ δ h0 hmono ι) 0)) := by
  have hc : ContinuousOn (fun p : ℂ × (nodSc ℓ δ h0 hmono ι) 0 => nodProj ℓ δ h0 hmono hℓ hβ ι p.1 0 p.2)
      (Metric.ball (0 : ℂ) (stepRad 3) ×ˢ univ) := isScFam_nodProj ℓ δ h0 hmono hℓ hβ ι hδ 0 0
  have h := hc.isOpen_inter_preimage (Metric.isOpen_ball.prod isOpen_univ)
    (isOpen_nodDom (h0 := h0) (hmono := hmono) hℓ hδ hO)
  refine (congrArg IsOpen (Set.ext fun q => ?_)).mpr h
  exact ⟨fun hq => ⟨⟨hq.1, mem_univ _⟩, hq.2⟩, fun hq => ⟨hq.1.1, hq.2⟩⟩

variable {O : Set (ι → ℝ)} (hO : IsOpen O) {Φ : (ι → ℝ) → ι → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ O)

include hδ hO hΦ in
/-- **`P` is sc-smooth**, `a = 0` included. -/
theorem isScSmooth_nodRet : IsScSmooth (E := parNod ℓ δ h0 hmono ι) (F := parNod ℓ δ h0 hmono ι)
    (retDom hℓ hβ O) (nodRet hℓ hβ Φ) := by
  have hd := Orbit.isScDomain_of_isOpen (isOpen_retDom (h0 := h0) (hmono := hmono) hℓ hδ hβ hO)
  have hF := fun n => isScFam_nodProj ℓ δ h0 hmono hℓ hβ ι hδ n
  have h1 : IsScSmooth (E := parNod ℓ δ h0 hmono ι) (F := ScBanach.const ℂ) (retDom hℓ hβ O) (fun q => q.1) :=
    (fstSc _ _).isScSmooth hd
  have h2 : IsScSmooth (E := parNod ℓ δ h0 hmono ι) (F := nodSc ℓ δ h0 hmono ι) (retDom hℓ hβ O) (fun q => q.2) :=
    (sndSc _ _).isScSmooth hd
  have h3 := isScSmooth_family_comp hd Metric.isOpen_ball hF h1 h2 fun q hq => hq.1
  have h4 := IsScSmooth.comp hd
    (Orbit.isScDomain_of_isOpen (isOpen_nodDom (h0 := h0) (hmono := hmono) hℓ hδ hO))
    (isScSmooth_nodPush hℓ hδ hO hΦ) h3 fun q hq => hq.2
  exact h1.scPair hd (isScSmooth_family_comp hd Metric.isOpen_ball hF h1 h4 fun q hq => hq.1)

/-- **At `a = 0`**: `P(0, u^x, u^y) = (0, Φ ∘ u^x, Φ ∘ u^y)`. -/
theorem nodRet_zero (x : (nodSc ℓ δ h0 hmono ι) 0) : nodRet hℓ hβ Φ ((0 : ℂ), x) = ((0 : ℂ), nodPush Φ x) := by
  refine Prod.ext rfl ?_
  change nodProj ℓ δ h0 hmono hℓ hβ ι 0 0 (nodPush Φ (nodProj ℓ δ h0 hmono hℓ hβ ι 0 0 x)) = _
  rw [nodProj_zero, nodProj_zero]

/-- The values of the glued map lie in `O`, for a point of the domain. -/
theorem fnZ_mem {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) {x : (nodSc ℓ δ h0 hmono ι) 0}
    (hx : nodProj ℓ δ h0 hmono hℓ hβ ι a 0 x ∈ nodDom hℓ O) (z : Zcyl (glLength a)) :
    fnZ hℓ (nodGlue ℓ δ h0 hmono hβ ι a 0 x) z ∈ O := by
  rw [← nodCut_nodGlue hℓ hβ ha ha'] at hx
  rcases le_total z.1.1 (glLength a / 2) with h | h
  · rw [← endX_nodCut_eq hℓ hβ ha ha' _ z (by linarith)]; exact hx.2.1 _
  · rw [← endY_nodCut_eq hℓ hβ ha ha' _ z (by linarith)]; exact hx.2.2 _

include hδ hO hΦ in
/-- **`⊕(P(p)) = Φ ∘ ⊕(p)`**, for `a ≠ 0`. -/
theorem fnZ_nodRet {a : ℂ} (ha : a ≠ 0) {x : (nodSc ℓ δ h0 hmono ι) 0}
    (hx : ((a, x) : (parNod ℓ δ h0 hmono ι) 0) ∈ retDom hℓ hβ O) :
    fnZ hℓ (nodGlue ℓ δ h0 hmono hβ ι a 0 (nodRetAt hℓ hβ Φ a x)) =
      Φ ∘ fnZ hℓ (nodGlue ℓ δ h0 hmono hβ ι a 0 x) := by
  have ha' : ‖a‖ < stepRad 3 := norm_lt_of_mem_retDom hℓ hβ hx
  have hx2 : nodProj ℓ δ h0 hmono hℓ hβ ι a 0 x ∈ nodDom hℓ O := hx.2
  change fnZ hℓ (nodGlue ℓ δ h0 hmono hβ ι a 0 (nodProj ℓ δ h0 hmono hℓ hβ ι a 0
    (nodPush Φ (nodProj ℓ δ h0 hmono hℓ hβ ι a 0 x)))) = _
  rw [nodGlue_nodProj hℓ hβ ha ha', fnZ_nodGlue hℓ hβ ha ha',
    show endX hℓ (nodPush Φ (nodProj ℓ δ h0 hmono hℓ hβ ι a 0 x)) = _ from
      funext (endX_nodPush hℓ hδ hO hΦ hx2),
    show endY hℓ (nodPush Φ (nodProj ℓ δ h0 hmono hℓ hβ ι a 0 x)) = _ from
      funext (endY_nodPush hℓ hδ hO hΦ hx2), ← nodCut_nodGlue hℓ hβ ha ha']
  exact glue_comp_nodCut hℓ hβ Φ ha ha' _

/-- `τ_a ∘ P = P`. -/
theorem nodProj_nodRetAt {a : ℂ} (ha' : ‖a‖ < stepRad 3) (x : (nodSc ℓ δ h0 hmono ι) 0) :
    nodProj ℓ δ h0 hmono hℓ hβ ι a 0 (nodRetAt hℓ hβ Φ a x) = nodRetAt hℓ hβ Φ a x :=
  nodProj_idem hℓ hβ ha' 0 _

include hδ hO hΦ in
/-- **`P ∘ P = P`**, where defined, if `Φ ∘ Φ = Φ` where defined. -/
theorem nodRet_nodRet (hid : ∀ z ∈ O, Φ z ∈ O → Φ (Φ z) = Φ z) {q : (parNod ℓ δ h0 hmono ι) 0}
    (hq : q ∈ retDom hℓ hβ O) (hq' : nodRet hℓ hβ Φ q ∈ retDom hℓ hβ O) :
    nodRet hℓ hβ Φ (nodRet hℓ hβ Φ q) = nodRet hℓ hβ Φ q := by
  obtain ⟨a, x⟩ := q
  have ha' : ‖(a : ℂ)‖ < stepRad 3 := norm_lt_of_mem_retDom hℓ hβ hq
  rcases eq_or_ne (a : ℂ) 0 with ha | ha
  · subst ha
    have hx : x ∈ nodDom hℓ O := by
      have h := hq.2
      change nodProj ℓ δ h0 hmono hℓ hβ ι 0 0 x ∈ _ at h
      rwa [nodProj_zero] at h
    rw [nodRet_zero] at hq' ⊢
    have hx' : nodPush Φ x ∈ nodDom hℓ O := by
      have h := hq'.2
      change nodProj ℓ δ h0 hmono hℓ hβ ι 0 0 (nodPush Φ x) ∈ _ at h
      rwa [nodProj_zero] at h
    rw [nodRet_zero]
    refine Prod.ext rfl (nod_ext hℓ (hid _ hx.1 hx'.1) (funext fun p => ?_) (funext fun p => ?_))
    · have h1 := hx'.2.1 p
      rw [endX_nodPush hℓ hδ hO hΦ hx] at h1
      rw [endX_nodPush hℓ hδ hO hΦ hx', endX_nodPush hℓ hδ hO hΦ hx, hid _ (hx.2.1 p) h1]
    · have h1 := hx'.2.2 p
      rw [endY_nodPush hℓ hδ hO hΦ hx] at h1
      rw [endY_nodPush hℓ hδ hO hΦ hx', endY_nodPush hℓ hδ hO hΦ hx, hid _ (hx.2.2 p) h1]
  · refine (nodRet_eq_iff hℓ hβ Φ a (nodRetAt hℓ hβ Φ a x) (nodRetAt hℓ hβ Φ a x)).2 ?_
    rw [← nodProj_nodRetAt hℓ hβ (Φ := Φ) ha' (nodRetAt hℓ hβ Φ a x),
      ← nodProj_nodRetAt hℓ hβ (Φ := Φ) ha' x]
    simp only [nodProj_nodRetAt hℓ hβ ha']
    rw [← nodProj_nodRetAt hℓ hβ (Φ := Φ) ha' (nodRetAt hℓ hβ Φ a x)]
    refine Eq.trans ?_ (nodProj_nodRetAt hℓ hβ (Φ := Φ) ha' x)
    refine (nodProj_eq_iff hℓ hβ ha ha' 0 _ _).2 (fnZ_injective hℓ ha ha' 0 ?_)
    have e1 := fnZ_nodRet hℓ hδ hβ hO hΦ ha hq
    have e2 := fnZ_nodRet hℓ hδ hβ hO hΦ ha hq'
    refine e2.trans (funext fun z => ?_)
    have h1 := fnZ_mem hℓ hβ ha ha' hq'.2 z
    have h2 := congrFun e1 z
    refine (congrArg Φ h2).trans (Eq.trans ?_ h2.symm)
    exact hid _ (fnZ_mem hℓ hβ ha ha' hq.2 z) (show (Φ ∘ _) z ∈ O from h2.symm ▸ h1)

include hδ hO hΦ in
/-- The set of the points `p` of the domain with `P(p)` in the domain is open. -/
theorem isOpen_nodRet_dom :
    IsOpen ((retDom hℓ hβ O ∩ nodRet hℓ hβ Φ ⁻¹' retDom hℓ hβ O : Set ((parNod ℓ δ h0 hmono ι) 0))) := by
  have h1 := (isScSmooth_nodRet (h0 := h0) (hmono := hmono) hℓ hδ hβ hO hΦ 0).continuousOn 0
  have h2 : (parNod ℓ δ h0 hmono ι).lvlSet (retDom hℓ hβ O) 0 = retDom hℓ hβ O := rfl
  rw [h2] at h1
  exact (h1.congr fun x _ => (levelMap_zero _ x).symm).isOpen_inter_preimage
    (isOpen_retDom hℓ hδ hβ hO) (isOpen_retDom hℓ hδ hβ hO)

include hδ hO hΦ in
theorem mapsTo_nodRet_dom (hid : ∀ z ∈ O, Φ z ∈ O → Φ (Φ z) = Φ z) :
    MapsTo (nodRet hℓ hβ Φ) (retDom hℓ hβ O ∩ nodRet hℓ hβ Φ ⁻¹' retDom hℓ hβ O : Set ((parNod ℓ δ h0 hmono ι) 0))
      (retDom hℓ hβ O ∩ nodRet hℓ hβ Φ ⁻¹' retDom hℓ hβ O) := by
  intro q hq
  have h1 := hq.1
  have h2 := mem_preimage.1 hq.2
  refine mem_inter h2 (mem_preimage.2 ?_)
  rw [nodRet_nodRet hℓ hδ hβ hO hΦ hid h1 h2]
  exact h2

/-- **The sc-smooth retraction `P`** on the open set of the points `p` of the domain with `P(p)` in the
domain. -/
def nodRetraction (hid : ∀ z ∈ O, Φ z ∈ O → Φ (Φ z) = Φ z) :
    ScRetraction (parNod ℓ δ h0 hmono ι) univ where
  U := retDom hℓ hβ O ∩ nodRet hℓ hβ Φ ⁻¹' retDom hℓ hβ O
  toFun := nodRet hℓ hβ Φ
  relOpen := ⟨isPartialQuadrant_univ _, _, isOpen_nodRet_dom hℓ hδ hβ hO hΦ, (inter_univ _).symm⟩
  mapsTo := mapsTo_nodRet_dom hℓ hδ hβ hO hΦ hid
  isScSmooth := by
    exact isScSmooth_subset (Orbit.isScDomain_of_isOpen (isOpen_nodRet_dom hℓ hδ hβ hO hΦ))
      (Orbit.isScDomain_of_isOpen (isOpen_retDom hℓ hδ hβ hO)) (isScSmooth_nodRet hℓ hδ hβ hO hΦ)
      inter_subset_left
  idem q hq := nodRet_nodRet hℓ hδ hβ hO hΦ hid hq.1 hq.2

include hδ hO hΦ in
/-- **The image of `P` over `a ≠ 0`**: the points `x = τ_a(x)` for which the glued map has values in
`{z | Φ(z) = z}`. -/
theorem nodRet_eq_self_iff {a : ℂ} (ha : a ≠ 0) {x : (nodSc ℓ δ h0 hmono ι) 0}
    (hx : ((a, x) : (parNod ℓ δ h0 hmono ι) 0) ∈ retDom hℓ hβ O) :
    nodRet hℓ hβ Φ (a, x) = (a, x) ↔ nodProj ℓ δ h0 hmono hℓ hβ ι a 0 x = x ∧
      ∀ z, Φ (fnZ hℓ (nodGlue ℓ δ h0 hmono hβ ι a 0 x) z) = fnZ hℓ (nodGlue ℓ δ h0 hmono hβ ι a 0 x) z := by
  have ha' : ‖a‖ < stepRad 3 := norm_lt_of_mem_retDom hℓ hβ hx
  have e := fnZ_nodRet hℓ hδ hβ hO hΦ ha hx
  have e2 := nodProj_nodRetAt hℓ hβ (Φ := Φ) ha' x
  rw [nodRet_eq_iff]
  constructor
  · intro h2
    rw [h2] at e e2
    exact ⟨e2, fun z => (congrFun e z).symm⟩
  · rintro ⟨h1, h2⟩
    refine e2.symm.trans (Eq.trans ?_ h1)
    exact (nodProj_eq_iff hℓ hβ ha ha' 0 _ _).2 (fnZ_injective hℓ ha ha' 0 (e.trans (funext h2)))

include hδ hO hΦ in
/-- **The image of `P` over `a = 0`**: the pairs with values in `{z | Φ(z) = z}`. -/
theorem nodRet_zero_eq_self_iff {x : (nodSc ℓ δ h0 hmono ι) 0} (hx : x ∈ nodDom hℓ O) :
    nodRet hℓ hβ Φ ((0 : ℂ), x) = ((0 : ℂ), x) ↔ Φ (nodVal x) = nodVal x ∧
      (∀ p, Φ (endX hℓ x p) = endX hℓ x p) ∧ ∀ p, Φ (endY hℓ x p) = endY hℓ x p := by
  rw [nodRet_zero]
  constructor
  · intro h
    have h2 : nodPush Φ x = x := congrArg Prod.snd h
    refine ⟨congrArg nodVal h2, fun p => ?_, fun p => ?_⟩
    · rw [← endX_nodPush hℓ hδ hO hΦ hx, h2]
    · rw [← endY_nodPush hℓ hδ hO hΦ hx, h2]
  · rintro ⟨h1, h2, h3⟩
    refine Prod.ext rfl (nod_ext hℓ h1 (funext fun p => ?_) (funext fun p => ?_))
    · rw [endX_nodPush hℓ hδ hO hΦ hx, h2]
    · rw [endY_nodPush hℓ hδ hO hΦ hx, h3]

/-! ### An example -/

/-- `z ↦ z/|z|`, for the Euclidean norm. -/
def radial (z : ι → ℝ) : ι → ℝ := (Real.sqrt (∑ i, z i ^ 2))⁻¹ • z

lemma sum_sq_pos {z : ι → ℝ} (hz : z ≠ 0) : 0 < ∑ i, z i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by
    have : z i ≠ 0 := hi
    positivity⟩

lemma contDiffOn_radial : ContDiffOn ℝ ∞ (radial : (ι → ℝ) → ι → ℝ) {0}ᶜ := by
  have h1 : ContDiff ℝ ∞ fun z : ι → ℝ => ∑ i, z i ^ 2 :=
    ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2
  exact ((h1.contDiffOn.sqrt fun z hz => (sum_sq_pos hz).ne').inv
    fun z hz => (Real.sqrt_pos.2 (sum_sq_pos hz)).ne').smul contDiffOn_id

lemma sum_radial {z : ι → ℝ} (hz : z ≠ 0) : ∑ i, radial z i ^ 2 = 1 := by
  have h := sum_sq_pos hz
  simp only [radial, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow, Real.sq_sqrt h.le]
  exact inv_mul_cancel₀ h.ne'

lemma radial_radial {z : ι → ℝ} (hz : z ≠ 0) : radial (radial z) = radial z := by
  conv_lhs => rw [radial, sum_radial hz, Real.sqrt_one, inv_one, one_smul]

/-- `τ_a` maps a pair of constant maps to itself. -/
lemma nodProj_const (a : ℂ) (b : ι → ℝ) :
    nodProj ℓ δ h0 hmono hℓ hβ ι a 0 ((b, 0) : (nodSc ℓ δ h0 hmono ι) 0) = ((b, 0) : (nodSc ℓ δ h0 hmono ι) 0) := by
  refine Prod.ext ?_ ?_
  · change b + nodAvg ℓ δ h0 hmono hℓ ι a 0 0 = b
    rw [map_zero, add_zero]
  · change gluCut ℓ δ h0 hmono hβ ι a 0 0 + (-1 : ℝ) • nodStep ℓ δ h0 hmono hℓ hβ ι a 0 0 = 0
    rw [map_zero, map_zero, smul_zero, add_zero]

lemma endX_const (b : ι → ℝ) (p : HalfP) : endX hℓ ((b, 0) : (nodSc ℓ δ h0 hmono ι) 0) p = b :=
  funext fun i => (congrArg (b i + ·) (fnP_zero hℓ p)).trans (add_zero _)

lemma endY_const (b : ι → ℝ) (p : HalfN) : endY hℓ ((b, 0) : (nodSc ℓ δ h0 hmono ι) 0) p = b :=
  funext fun i => (congrArg (b i + ·) (fnN_zero hℓ p)).trans (add_zero _)

lemma mem_nodDom_const {b : ι → ℝ} (hb : b ∈ O) : ((b, 0) : (nodSc ℓ δ h0 hmono ι) 0) ∈ nodDom hℓ O :=
  ⟨hb, fun p => by rwa [endX_const], fun p => by rwa [endY_const]⟩

/-- **An example**: `Φ(z) = z/|z|` on `O = ℝ^ι ∖ {0}`.  The hypotheses of `nodRetraction` hold, and the domain
contains, for every `a` with `|a| < stepRad 3` and every `b ≠ 0`, the pair of constant maps `b`. -/
theorem exists_nodRetraction_sphere : ∃ (hO : IsOpen ({0}ᶜ : Set (ι → ℝ)))
    (hΦ : ContDiffOn ℝ ∞ (radial : (ι → ℝ) → ι → ℝ) {0}ᶜ)
    (hid : ∀ z ∈ ({0}ᶜ : Set (ι → ℝ)), radial z ∈ ({0}ᶜ : Set (ι → ℝ)) → radial (radial z) = radial z),
    ∀ (a : ℂ) (b : ι → ℝ), ‖a‖ < stepRad 3 → b ≠ 0 →
      ((a, (b, 0)) : (parNod ℓ δ h0 hmono ι) 0) ∈ (nodRetraction (h0 := h0) (hmono := hmono) hℓ hδ hβ hO hΦ hid).U := by
  have hO : IsOpen ({0}ᶜ : Set (ι → ℝ)) := isClosed_singleton.isOpen_compl
  refine ⟨hO, contDiffOn_radial, fun z hz _ => radial_radial hz, fun a b ha hb => ?_⟩
  have hr : radial b ≠ 0 := fun h => by
    have := sum_radial hb
    simp [h] at this
  have h1 : ∀ c : ι → ℝ, c ≠ 0 → ((a, (c, 0)) : (parNod ℓ δ h0 hmono ι) 0) ∈ retDom hℓ hβ ({0}ᶜ : Set (ι → ℝ)) := by
    refine fun c hc => ⟨show a ∈ Metric.ball (0 : ℂ) (stepRad 3) by simpa using ha, ?_⟩
    change nodProj ℓ δ h0 hmono hℓ hβ ι a 0 ((c, 0) : (nodSc ℓ δ h0 hmono ι) 0) ∈ _
    rw [nodProj_const]
    exact mem_nodDom_const hℓ hc
  refine ⟨h1 b hb, ?_⟩
  have e : nodPush radial ((b, 0) : (nodSc ℓ δ h0 hmono ι) 0) = ((radial b, 0) : (nodSc ℓ δ h0 hmono ι) 0) := by
    refine nod_ext hℓ rfl (funext fun p => ?_) (funext fun p => ?_)
    · rw [endX_nodPush hℓ hδ hO contDiffOn_radial (mem_nodDom_const hℓ hb), endX_const, endX_const]
    · rw [endY_nodPush hℓ hδ hO contDiffOn_radial (mem_nodDom_const hℓ hb), endY_const, endY_const]
  have e2 : nodRet hℓ hβ radial ((a, (b, 0)) : (parNod ℓ δ h0 hmono ι) 0) = (a, (radial b, 0)) := by
    rw [nodRet_eq_iff, nodRetAt, nodProj_const, e, nodProj_const]
  refine mem_preimage.2 ?_
  refine (congrArg (· ∈ (retDom hℓ hβ ({0}ᶜ : Set (ι → ℝ)) : Set ((parNod ℓ δ h0 hmono ι) 0))) e2).mpr ?_
  exact h1 _ hr

end Retraction

/-! ## 8. Comparison with the splicing of the memoir -/

section Compare

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (ι : Type) [Fintype ι]

/-- The `i`-th component `(b_i, h^x_i, h^y_i)`, in the space `E` of the memoir. -/
def nodComp (i : ι) : ScOperator (nodSc 3 δ h0 hmono ι) (scPair δ h0 hmono) :=
  pairOp ((projOp _ i).comp ((constVec ι).comp (fstSc _ _)))
    (pairOp ((projOp _ i).comp ((fstSc _ _).comp (sndSc _ _)))
      ((projOp _ i).comp ((sndSc _ _).comp (sndSc _ _))))

/-- **The projection `π_a` of the memoir**, for maps with values in `ℝ^ι`. -/
def nodPi (a : ℂ) : ScOperator (nodSc 3 δ h0 hmono ι) (nodSc 3 δ h0 hmono ι) :=
  let S : ι → ScOperator (nodSc 3 δ h0 hmono ι) (scPair δ h0 hmono) := fun i =>
    (Glue249.piOp δ h0 hmono hβ a).comp (nodComp δ h0 hmono ι i)
  pairOp ((vecConst ι).comp (piOp fun i => (fstSc _ _).comp (S i)))
    (pairOp (piOp fun i => (fstSc _ _).comp ((sndSc _ _).comp (S i)))
      (piOp fun i => (sndSc _ _).comp ((sndSc _ _).comp (S i))))

theorem isScFam_nodPi (hδ : 0 < δ 0) (n : ℕ) :
    IsScFam n ℂ (nodSc 3 δ h0 hmono ι) (nodSc 3 δ h0 hmono ι) (Metric.ball 0 (1 / 2))
      (nodPi δ h0 hmono hβ ι) := by
  have h : IsScFam n ℂ (scPair δ h0 hmono) (scPair δ h0 hmono) (Metric.ball 0 (1 / 2))
      (Glue249.piOp δ h0 hmono hβ) := by
    have := isScFam_piOp δ h0 hmono hβ hδ n
    rwa [ballπ_id] at this
  have hS := fun i => h.sandwich (ScOperator.id _) (nodComp δ h0 hmono ι i)
  exact isScFam_pair ((isScFam_pi fun i => (hS i).sandwich (fstSc _ _) (ScOperator.id _)).sandwich
      (vecConst ι) (ScOperator.id _))
    (isScFam_pair (isScFam_pi fun i => (hS i).sandwich ((fstSc _ _).comp (sndSc _ _)) (ScOperator.id _))
      (isScFam_pi fun i => (hS i).sandwich ((sndSc _ _).comp (sndSc _ _)) (ScOperator.id _)))

variable {δ h0 hmono ι}

lemma nodComp_nodPi (a : ℂ) (m : ℕ) (x : (nodSc 3 δ h0 hmono ι) m) (i : ι) :
    nodComp δ h0 hmono ι i m (nodPi δ h0 hmono hβ ι a m x) =
      Glue249.piOp δ h0 hmono hβ a m (nodComp δ h0 hmono ι i m x) := rfl

lemma nodComp_ext {m : ℕ} {x y : (nodSc 3 δ h0 hmono ι) m}
    (h : ∀ i, nodComp δ h0 hmono ι i m x = nodComp δ h0 hmono ι i m y) : x = y :=
  Prod.ext (funext fun i => congrArg Prod.fst (h i))
    (Prod.ext (funext fun i => congrArg (fun z => z.2.1) (h i))
      (funext fun i => congrArg (fun z => z.2.2) (h i)))

/-- The gluing of the memoir is the gluing `⊕_a` of this file. -/
theorem phi_nodComp {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (m : ℕ) (x : (nodSc 3 δ h0 hmono ι) m) (i : ι) :
    (Phi δ h0 hmono hβ (two_le_glLength ha ha') (glTwist a) m (nodComp δ h0 hmono ι i m x)).1 =
      nodGlue 3 δ h0 hmono hβ ι a m x i := by
  obtain ⟨b, u, v, rfl⟩ := nodMk_surjective m x
  rw [nodGlue_mk]
  change qZo 3 δ h0 hmono (R := glLength a) m (b i • oneH 3 δ h0 hmono (glLength a) m) +
      qZo 3 δ h0 hmono (R := glLength a) m (mulHL _ (m1 hβ (glLength a) (3 + m)) (u i)) +
      qZo 3 δ h0 hmono (R := glLength a) m (mulHL _ (m2 hβ (glLength a) (3 + m))
        (shH (glLength a) (glTwist a) (v i))) = qZo 3 δ h0 hmono (R := glLength a) m
      (mulHL _ (m1 hβ (glLength a) (3 + m)) (u i) + mulHL _ (m2 hβ (glLength a) (3 + m))
        (shH (glLength a) (glTwist a) (v i)) + b i • oneH 3 δ h0 hmono (glLength a) m)
  rw [← map_add, ← map_add]
  refine congrArg _ ?_
  abel

/-- `π_a` depends on the glued map only. -/
theorem nodPi_eq_of {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (m : ℕ) {x y : (nodSc 3 δ h0 hmono ι) m}
    (h : nodGlue 3 δ h0 hmono hβ ι a m x = nodGlue 3 δ h0 hmono hβ ι a m y) :
    nodPi δ h0 hmono hβ ι a m x = nodPi δ h0 hmono hβ ι a m y := by
  refine nodComp_ext fun i => ?_
  rw [nodComp_nodPi, nodComp_nodPi, piOp_of_mem _ _ _ _ ⟨ha, ha'⟩, piOp_of_mem _ _ _ _ ⟨ha, ha'⟩]
  have e := congrFun h i
  rw [← phi_nodComp hβ ha ha', ← phi_nodComp hβ ha ha'] at e
  exact congrArg (fun v => Psi δ h0 hmono hβ (two_le_glLength ha ha') (glTwist a) m
    (gIn δ h0 hmono (R := glLength a) m v)) e

/-- `⊕_a ∘ π_a = ⊕_a`. -/
theorem nodGlue_nodPi {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (m : ℕ) (x : (nodSc 3 δ h0 hmono ι) m) :
    nodGlue 3 δ h0 hmono hβ ι a m (nodPi δ h0 hmono hβ ι a m x) = nodGlue 3 δ h0 hmono hβ ι a m x := by
  funext i
  rw [← phi_nodComp hβ ha ha', ← phi_nodComp hβ ha ha', nodComp_nodPi, piOp_of_mem _ _ _ _ ⟨ha, ha'⟩]
  exact glue_piLvl δ h0 hmono hβ (two_le_glLength ha ha') (glTwist a) m _

lemma nodPi_zero (m : ℕ) (x : (nodSc 3 δ h0 hmono ι) m) : nodPi δ h0 hmono hβ ι 0 m x = x :=
  nodComp_ext fun i => by
    rw [nodComp_nodPi, piOp_of_not _ _ _ _ fun h => h.1 rfl]

/-- **`π_a ∘ τ_a = π_a`.** -/
theorem nodPi_nodProj {a : ℂ} (ha' : ‖a‖ < stepRad 3) (m : ℕ) (x : (nodSc 3 δ h0 hmono ι) m) :
    nodPi δ h0 hmono hβ ι a m (nodProj 3 δ h0 hmono (by norm_num) hβ ι a m x) =
      nodPi δ h0 hmono hβ ι a m x := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [nodProj_zero]
  · exact nodPi_eq_of hβ ha (ha'.trans_le (stepRad_le 3)) m (nodGlue_nodProj _ hβ ha ha' m x)

/-- **`τ_a ∘ π_a = τ_a`.** -/
theorem nodProj_nodPi {a : ℂ} (ha' : ‖a‖ < stepRad 3) (m : ℕ) (x : (nodSc 3 δ h0 hmono ι) m) :
    nodProj 3 δ h0 hmono (by norm_num) hβ ι a m (nodPi δ h0 hmono hβ ι a m x) =
      nodProj 3 δ h0 hmono (by norm_num) hβ ι a m x := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [nodPi_zero]
  · exact (nodProj_eq_iff _ hβ ha ha' m _ _).2 (nodGlue_nodPi hβ ha (ha'.trans_le (stepRad_le 3)) m x)

/-- `π_a ∘ π_a = π_a`. -/
theorem nodPi_idem {a : ℂ} (ha' : ‖a‖ < stepRad 3) (m : ℕ) (x : (nodSc 3 δ h0 hmono ι) m) :
    nodPi δ h0 hmono hβ ι a m (nodPi δ h0 hmono hβ ι a m x) = nodPi δ h0 hmono hβ ι a m x := by
  rw [← nodPi_nodProj hβ ha' m (nodPi δ h0 hmono hβ ι a m x), nodProj_nodPi hβ ha', nodPi_nodProj hβ ha']

variable (δ h0 hmono ι) in
/-- The set `{(a, x) : |a| < stepRad 3, τ_a(x) = x}`. -/
def imTau : Set ((parNod 3 δ h0 hmono ι) 0) := {q | ‖(show ℂ from q.1)‖ < stepRad 3 ∧
  nodProj 3 δ h0 hmono (by norm_num) hβ ι q.1 0 q.2 = q.2}

variable (δ h0 hmono ι) in
/-- The set `{(a, x) : |a| < stepRad 3, π_a(x) = x}`: the splicing core of the memoir. -/
def imPi : Set ((parNod 3 δ h0 hmono ι) 0) := {q | ‖(show ℂ from q.1)‖ < stepRad 3 ∧
  nodPi δ h0 hmono hβ ι q.1 0 q.2 = q.2}

/-- **Comparison with the splicing of the memoir.**  The maps `(a, x) ↦ (a, π_a(x))` and
`(a, x) ↦ (a, τ_a(x))` are sc-smooth, `a = 0` included, and they are inverse bijections between the image
of `τ` and the splicing core of the memoir: the two local models are sc-diffeomorphic. -/
theorem compare_nodPi_nodProj (hδ : 0 < δ 0) :
    IsScSmooth (famDom (nodSc 3 δ h0 hmono ι) (Metric.ball (0 : ℂ) (stepRad 3)))
        (famMap (nodPi δ h0 hmono hβ ι)) ∧
      IsScSmooth (famDom (nodSc 3 δ h0 hmono ι) (Metric.ball (0 : ℂ) (stepRad 3)))
        (famMap (nodProj 3 δ h0 hmono (by norm_num) hβ ι)) ∧
      MapsTo (fun q => (q.1, nodPi δ h0 hmono hβ ι q.1 0 q.2)) (imTau δ h0 hmono hβ ι) (imPi δ h0 hmono hβ ι) ∧
      MapsTo (fun q => (q.1, nodProj 3 δ h0 hmono (by norm_num) hβ ι q.1 0 q.2)) (imPi δ h0 hmono hβ ι)
        (imTau δ h0 hmono hβ ι) ∧
      (∀ q ∈ imTau δ h0 hmono hβ ι, nodProj 3 δ h0 hmono (by norm_num) hβ ι q.1 0
        (nodPi δ h0 hmono hβ ι q.1 0 q.2) = q.2) ∧
      ∀ q ∈ imPi δ h0 hmono hβ ι, nodPi δ h0 hmono hβ ι q.1 0
        (nodProj 3 δ h0 hmono (by norm_num) hβ ι q.1 0 q.2) = q.2 := by
  refine ⟨isScSmooth_famMap Metric.isOpen_ball fun n => (isScFam_nodPi δ h0 hmono hβ ι hδ n).mono
      (Metric.ball_subset_ball (stepRad_le 3)), isScSmooth_nodProj _ hβ hδ, ?_, ?_, ?_, ?_⟩
  · exact fun q hq => ⟨hq.1, nodPi_idem hβ hq.1 0 q.2⟩
  · exact fun q hq => ⟨hq.1, nodProj_idem _ hβ hq.1 0 q.2⟩
  · exact fun q hq => (nodProj_nodPi hβ hq.1 0 q.2).trans hq.2
  · exact fun q hq => (nodPi_nodProj hβ hq.1 0 q.2).trans hq.2

end Compare

end SFT
