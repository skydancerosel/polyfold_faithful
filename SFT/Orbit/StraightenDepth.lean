import SFT.Orbit.StraightenSpace
import SFT.Orbit.AveragingMap

/-!
# The straightening of a map on the punctured disk at the depth `L`

Let `v ∈ EndX`, `v ∘ σ⁺ = (b, μ)`, and let `A` be an averaging coordinate near the orbit (Fish–Hofer, *Polyfold and SFT Notes II*,
arXiv 1808.04939, Definitions 3.37, 3.38).  For a depth `L`

  `c_L = ∮ b(L, t) dt - T L`,  `m_L = d(μ(L, ·))`,  `Q_L(s,t) = (Ts + c_L, γ₀(kt + m_L))`,
  `ρ_L(v) = Q_L + β(s - L - 2) (v - Q_L)`.

So `ρ_L(v) = v` for `s ≤ L + 1`, and `ρ_L(v)` is the orbit cylinder `Q_L` for `s ≥ L + 3`; it depends on `v` for `s ≤ L + 3` only.  This is
the averaging of Notes II, (3.27), at the depth `L` in place of the middle of a neck, and on one side only.

* `depthPar L`: the real gluing parameter with `R = φ(|a|) = 2L`; `glLength_depthPar`, `norm_depthPar_lt` (`L ≥ 26`), `tendsto_depthPar`.
* `keepCut a`: `(h^x, h^y) ↦ (β(s - R/2 - 2) h^x, 0)`, with `(h^x, 0)` at `a = 0`; `isScFam_keepCut`.
* `loopAt`, `meanAt`: `μ(L, ·)` and `∮ b(L, t) dt`; **`domX`**: the set of `v` such that `μ(L, ·)` has values in the domain of `A` and
  degree `k`; `isOpen_domX`.
* **`rhoX`**: the map `ρ_L : EndX → EndX`; `rhoX_apply`, `rhoX_of_le`, `rhoX_of_ge`, **`rhoX_congr`**, **`rhoX_rhoX`** (`ρ_L ∘ ρ_{L'} = ρ_L`
  for `L' ≥ L + 2`), `rhoX_change` (the decoration does not matter on `domX`).
* **`isScSmoothOn_rhoX`**: `ρ_L` is sc-smooth on `domX`, for `L ≥ 26`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N}

/-! ## 1. The depth as a gluing parameter -/

section Depth

/-- The real gluing parameter with `φ(|a|) = 2L`. -/
def depthPar (L : ℝ) : ℂ := (((Real.log (2 * L + Real.exp 1))⁻¹ : ℝ) : ℂ)

lemma one_lt_log_depth {L : ℝ} (hL : 0 < L) : 1 < Real.log (2 * L + Real.exp 1) := by
  rw [Real.lt_log_iff_exp_lt (by have := Real.exp_pos 1; linarith)]
  linarith

lemma norm_depthPar {L : ℝ} (hL : 0 < L) : ‖depthPar L‖ = (Real.log (2 * L + Real.exp 1))⁻¹ := by
  rw [depthPar, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (zero_le_one.trans (one_lt_log_depth hL).le))]

lemma depthPar_ne {L : ℝ} (hL : 0 < L) : depthPar L ≠ 0 := by
  rw [← norm_pos_iff, norm_depthPar hL]
  exact inv_pos.2 (zero_lt_one.trans (one_lt_log_depth hL))

lemma glLength_depthPar {L : ℝ} (hL : 0 < L) : glLength (depthPar L) = 2 * L := by
  rw [glLength, norm_depthPar hL, expProfile, inv_inv, Real.exp_log (by have := Real.exp_pos 1; linarith)]
  ring

lemma norm_depthPar_lt {L : ℝ} (hL : 26 ≤ L) : ‖depthPar L‖ < 1 / 4 := by
  rw [norm_depthPar (by linarith), one_div]
  refine inv_strictAnti₀ (by norm_num) ?_
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have h3 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : Real.exp 1 ^ 4 < 2.7182818286 ^ 4 := by gcongr
  rw [h3]
  norm_num at h1 h4 ⊢
  linarith

lemma tendsto_depthPar : Tendsto depthPar atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℝ => 2 * L + Real.exp 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop two_pos)
  have h2 := (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp h1))
  exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp h2

/-- The point `max(L, 0)` of `[0, ∞)`. -/
def posL (L : ℝ) : Ici (0 : ℝ) := ⟨max L 0, mem_Ici.2 (le_max_right _ _)⟩

lemma coe_posL {L : ℝ} (hL : 0 ≤ L) : (posL L : ℝ) = L := max_eq_left hL

end Depth

/-! ## 2. The operators -/

section Operators

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

lemma valP_sub (w w' : (WeightedOrbit.sc o) 0) (p : HalfP) : valP (w - w') p = valP w p - valP w' p := by
  rw [eq_sub_iff_add_eq, ← valP_add, sub_add_cancel]

variable (o) in
/-- `(h^x, h^y) ↦ (β(s - R/2 - 2) h^x, 0)`, `R = φ(|a|)`, and `(h^x, 0)` at `a = 0`. -/
def keepCut (a : ℂ) : ScOperator (WeightedOrbit.sc o) (WeightedOrbit.sc o) :=
  (piOp fun i => pairOp (projOp (fun _ : Option (Fin N) => scHalfPosOff 3 o.δ o.δ_pos.le o.δ_mono) i) (ScOperator.zeroOp _ _)).comp
    ((vecOp (cutPP 3 o.δ o.δ_pos.le o.δ_mono (isStep_β2 hβ) a)).comp (piOp fun i => (fstSc _ _).comp (projOp _ i)))

theorem isScFam_keepCut (n : ℕ) : IsScFam n ℂ (WeightedOrbit.sc o) (WeightedOrbit.sc o) (Metric.ball 0 (1 / 2)) (keepCut o hβ) :=
  (isScFam_vec (ι := Option (Fin N)) (isScFam_cutPP (ℓ := 3) (h0 := o.δ_pos.le) (hmono := o.δ_mono) (isStep_β2 hβ) n)).sandwich _ _

lemma keepCut_zero (w : (WeightedOrbit.sc o) 0) : keepCut o hβ 0 0 w = keepX o 0 w := funext fun i => by
  refine Prod.ext ?_ rfl
  exact (cutPP_zero (isStep_β2 hβ) 0 (w i).1).trans (one_smul _ _)

lemma valP_keepCut {a : ℂ} (ha : a ≠ 0) (w : (WeightedOrbit.sc o) 0) (p : HalfP) :
    valP (keepCut o hβ a 0 w) p = β (p.1.1 - glLength a / 2 - 2) • valP w p := by
  obtain ⟨u, v, rfl⟩ := exists_reps w
  refine crd_ext fun i => ?_
  rw [crd_smul, valP_mk, valP, crd_ofCrd]
  have h : (keepCut o hβ a 0 (swapSc N o.δ o.δ_pos.le o.δ_mono 0 (pairMk 0 u v)) i).1 =
      qPo 3 o.δ o.δ_pos.le o.δ_mono 0 (mulHL _ ((isStep_β2 hβ).mult_shift (glLength a / 2) (3 + 0)) (u i)) :=
    cutPP_mk (isStep_β2 hβ) ha 0 (u i)
  rw [h]
  exact (congrFun (fnC_π (modP o.δ o.δ_pos.le o.δ_mono) halfPos (m := 0) (two_le_three_add 0) _) p).trans
    (repC_mulHL (two_le_three_add 0) _ (u i) (p.1.1, p.2))

@[simp] lemma valN_keepCut (a : ℂ) (w : (WeightedOrbit.sc o) 0) (p : HalfN) : valN (keepCut o hβ a 0 w) p = 0 :=
  crd_ext fun i => by
    rw [valN, crd_ofCrd, crd_zero]
    exact fnC_zeroN p

variable (o) in
/-- `(h^x, h^y) ↦ (2 h^x, 0)`; the middle value of the image is the value of `h^x` at `(R/2, t)`. -/
def dblX : ScOperator (WeightedOrbit.sc o) (WeightedOrbit.sc o) := (keepX o).add (keepX o)

lemma dblX_apply (w : (WeightedOrbit.sc o) 0) : dblX o 0 w = keepX o 0 w + keepX o 0 w := rfl

lemma midVal_dblX {L : ℝ} (hL : 26 ≤ L) (w : (WeightedOrbit.sc o) 0) (t : S1) :
    midVal (depthPar_ne (by linarith)) (norm_depthPar_lt hL) (dblX o 0 w) t = valP w (posL L, t) := by
  have e : midP (glLength_nonneg' (depthPar_ne (by linarith)) (norm_depthPar_lt hL)) t = (posL L, t) :=
    Prod.ext (Subtype.ext (by rw [coe_posL (by linarith)]; change glLength _ / 2 = L; rw [glLength_depthPar (by linarith)]; ring)) rfl
  rw [midVal, dblX_apply, valP_add, valN_add, valN_keepX, valP_keepX, e, add_zero, add_zero, ← two_smul ℝ, smul_smul]
  norm_num

end Operators

/-! ## 3. The slice of a map at the depth `L` -/

section Slice

variable {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (A : AveragingCoordinate (orbitLoop hγ₀)) (x₀ x₁ : D.X.Dec) (y₀ : D.Y.Dec) (L : ℝ)

include hγ₀ in
lemma continuous_orbQ (c : ℝ) (m : S1) : Continuous fun p : HalfP => orbQ o γ₀ c m p.1.1 p.2 := by
  have h : Continuous γ₀ := (orbitLoop hγ₀).continuous
  have h1 : Continuous fun p : HalfP => (p.1.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun p : HalfP => o.k • p.2 + m := by fun_prop
  exact ((continuous_const.mul h1).add continuous_const).prodMk (h.comp h2)

/-- The elements of `EndX` are continuous. -/
lemma continuous_endX (v : EndX D o) : Continuous fun p : HalfP => v.1 (sigmaP x₀ p) := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  obtain ⟨p, rfl⟩ := exists_endX_eq hγ₀ x₀ (Classical.arbitrary _) v
  simp only [resX_zdLift]
  exact (continuous_orbQ hγ₀ _ _).add (continuous_valP _)

/-- The loop `μ(L, ·)`. -/
def loopAt (v : EndX D o) : C(S1, RN N) :=
  ⟨fun t => (v.1 (sigmaP x₀ (posL L, t))).2, continuous_snd.comp ((continuous_endX x₀ v).comp (continuous_const.prodMk continuous_id))⟩

/-- The mean `∮ b(L, t) dt`. -/
def meanAt (v : EndX D o) : ℝ := ∫ t in (0 : ℝ)..1, (v.1 (sigmaP x₀ (posL L, (t : S1)))).1

/-- **The domain of `ρ_L`**: `μ(L, ·)` has values in the domain of `A`, and degree `k`. -/
def domX : Set (EndX D o) := {v | loopAt x₀ L v ∈ degreeLoops A.toFun A.domain o.k}

lemma sigmaP_change (p : HalfP) : sigmaP x₁ p = sigmaP x₀ (p.1, p.2 - (x₁ -ᵥ x₀)) := by
  conv_lhs => rw [← vsub_vadd x₁ x₀, sigmaP_vadd]
  rw [turnP, sub_eq_add_neg]

lemma loopAt_change (v : EndX D o) : loopAt x₁ L v = rotateLoop (x₁ -ᵥ x₀) (loopAt x₀ L v) := by
  ext1 t
  exact congrArg (fun z => (v.1 z).2) (sigmaP_change x₀ x₁ (posL L, t))

lemma meanAt_change (v : EndX D o) : meanAt x₁ L v = meanAt x₀ L v := by
  obtain ⟨τ, hτ⟩ := coeCircle_surj (x₁ -ᵥ x₀)
  have h1 : ∀ t : ℝ, (v.1 (sigmaP x₁ (posL L, (t : S1)))).1 = (v.1 (sigmaP x₀ (posL L, ((t - τ : ℝ) : S1)))).1 := fun t => by
    rw [AddCircle.coe_sub, hτ, sigmaP_change x₀ x₁]
  have hp : Periodic (fun t : ℝ => (v.1 (sigmaP x₀ (posL L, (t : S1)))).1) 1 := fun t => by simp only [coeCircle_add_one]
  rw [meanAt, meanAt]
  simp only [h1]
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => (v.1 (sigmaP x₀ (posL L, (t : S1)))).1)]
  have h2 := hp.intervalIntegral_add_eq (0 - τ) 0
  rw [zero_add] at h2
  rw [← h2]
  congr 1; ring

/-- The domain does not depend on the decoration. -/
lemma domX_change : domX (D := D) hγ₀ A x₁ L = domX hγ₀ A x₀ L := by
  have key : ∀ x₀ x₁ : D.X.Dec, domX (D := D) hγ₀ A x₀ L ⊆ domX hγ₀ A x₁ L := fun x₀ x₁ v hv => by
    change loopAt x₁ L v ∈ degreeLoops A.toFun A.domain o.k
    rw [loopAt_change x₀ x₁]; exact rotateLoop_mem hv _
  exact (key _ _).antisymm (key _ _)

lemma loopAt_congr {L : ℝ} (hL : 0 ≤ L) {v v' : EndX D o} (h : ∀ p : HalfP, p.1.1 = L → v.1 (sigmaP x₀ p) = v'.1 (sigmaP x₀ p)) :
    loopAt x₀ L v = loopAt x₀ L v' ∧ meanAt x₀ L v = meanAt x₀ L v' :=
  ⟨ContinuousMap.ext fun t => congrArg Prod.snd (h (posL L, t) (coe_posL hL)),
    intervalIntegral.integral_congr fun t _ => congrArg Prod.fst (h (posL L, (t : S1)) (coe_posL hL))⟩

end Slice

/-! ## 4. The straightening -/

section Rho

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (A : AveragingCoordinate (orbitLoop hγ₀)) (x₀ x₁ : D.X.Dec)
  (y₀ : D.Y.Dec) (L : ℝ)

/-- The parameters of `Q' + β(s - L - 2)(v - Q')` for `Q' = (Ts + c', γ₀(kt + m'))` and `v` with the parameters `p`. -/
def cutPar (c' m' : ℝ) (p : (zdSc o) 0) : (zdSc o) 0 :=
  ((c', 0, m', 0), keepCut o hβ (depthPar L) 0 p.2 + cutQ hβ hγ₀ (2 * L, p.1.1, p.1.2.2.1, 0) - cutQ hβ hγ₀ (2 * L, c', m', 0))

variable {L}

lemma resX_cutPar (hL : 0 < L) (c' m' : ℝ) (p : (zdSc o) 0) (q : HalfP) :
    (resX (zdLift hγ₀ x₀ y₀ (cutPar hβ hγ₀ L c' m' p))).1 (sigmaP x₀ q) = orbQ o γ₀ c' (m' : S1) q.1.1 q.2 +
      β (q.1.1 - L - 2) • ((resX (zdLift hγ₀ x₀ y₀ p)).1 (sigmaP x₀ q) - orbQ o γ₀ c' (m' : S1) q.1.1 q.2) := by
  rw [resX_zdLift, resX_zdLift]
  simp only [cutPar]
  rw [valP_sub, valP_add, valP_keepCut hβ (depthPar_ne hL), valP_cutQ, valP_cutQ, glLength_depthPar hL]
  simp only [mul_div_cancel_left₀ L (two_ne_zero' ℝ)]
  rw [smul_sub, smul_add]
  abel

include hβ in
/-- The map `Q_L + β(s - L - 2)(v - Q_L)` belongs to `EndX`. -/
lemma exists_rhoX (hL : 0 < L) (v : EndX D o) : ∃ v' : EndX D o, ∀ q : HalfP, v'.1 (sigmaP x₀ q) =
    orbQ o γ₀ (meanAt x₀ L v - o.T * L) (loopAverage A.toFun o.k (loopAt x₀ L v)) q.1.1 q.2 + β (q.1.1 - L - 2) • (v.1 (sigmaP x₀ q) -
      orbQ o γ₀ (meanAt x₀ L v - o.T * L) (loopAverage A.toFun o.k (loopAt x₀ L v)) q.1.1 q.2) := by
  obtain ⟨m, hm⟩ := coeCircle_surj (loopAverage A.toFun o.k (loopAt x₀ L v))
  obtain ⟨p, hp⟩ := exists_endX_eq hγ₀ x₀ (Classical.arbitrary _) v
  refine ⟨resX (zdLift hγ₀ x₀ (Classical.arbitrary _) (cutPar hβ hγ₀ L (meanAt x₀ L v - o.T * L) m p)), fun q => ?_⟩
  rw [resX_cutPar hβ hγ₀ x₀ _ hL, hp, hm]

variable (L) in
/-- **The straightening `ρ_L`** (for `L > 0`): `ρ_L(v) = Q_L + β(s - L - 2)(v - Q_L)`. -/
def rhoX (v : EndX D o) : EndX D o := if hL : 0 < L then (exists_rhoX hβ hγ₀ A x₀ hL v).choose else v

theorem rhoX_apply (hL : 0 < L) (v : EndX D o) (q : HalfP) : (rhoX hβ hγ₀ A x₀ L v).1 (sigmaP x₀ q) =
    orbQ o γ₀ (meanAt x₀ L v - o.T * L) (loopAverage A.toFun o.k (loopAt x₀ L v)) q.1.1 q.2 + β (q.1.1 - L - 2) • (v.1 (sigmaP x₀ q) -
      orbQ o γ₀ (meanAt x₀ L v - o.T * L) (loopAverage A.toFun o.k (loopAt x₀ L v)) q.1.1 q.2) := by
  rw [rhoX, dif_pos hL]; exact (exists_rhoX hβ hγ₀ A x₀ hL v).choose_spec q

/-- `ρ_L(v) = v` for `s ≤ L + 1`. -/
theorem rhoX_of_le (hL : 0 < L) (v : EndX D o) {q : HalfP} (hq : q.1.1 ≤ L + 1) :
    (rhoX hβ hγ₀ A x₀ L v).1 (sigmaP x₀ q) = v.1 (sigmaP x₀ q) := by
  rw [rhoX_apply hβ hγ₀ A x₀ hL, hβ.one_of_le _ (by linarith), one_smul, add_sub_cancel]

/-- **`ρ_L(v)` is the orbit cylinder `Q_L`** for `s ≥ L + 3`. -/
theorem rhoX_of_ge (hL : 0 < L) (v : EndX D o) {q : HalfP} (hq : L + 3 ≤ q.1.1) : (rhoX hβ hγ₀ A x₀ L v).1 (sigmaP x₀ q) =
    orbQ o γ₀ (meanAt x₀ L v - o.T * L) (loopAverage A.toFun o.k (loopAt x₀ L v)) q.1.1 q.2 := by
  rw [rhoX_apply hβ hγ₀ A x₀ hL, hβ.zero_of_ge (by linarith), zero_smul, add_zero]

/-- **`ρ_L(v)` depends on `v` for `s ≤ L + 3` only.** -/
theorem rhoX_congr (hL : 0 < L) {v v' : EndX D o} (h : ∀ q : HalfP, q.1.1 ≤ L + 3 → v.1 (sigmaP x₀ q) = v'.1 (sigmaP x₀ q)) :
    rhoX hβ hγ₀ A x₀ L v = rhoX hβ hγ₀ A x₀ L v' := by
  obtain ⟨h1, h2⟩ := loopAt_congr x₀ hL.le (v := v) (v' := v') fun q hq => h q (by linarith)
  refine endX_ext x₀ fun q => ?_
  rw [rhoX_apply hβ hγ₀ A x₀ hL, rhoX_apply hβ hγ₀ A x₀ hL, h1, h2]
  rcases le_total q.1.1 (L + 3) with h3 | h3
  · rw [h q h3]
  · rw [hβ.zero_of_ge (by linarith), zero_smul, zero_smul]

/-- **Nested straightenings**: `ρ_L ∘ ρ_{L'} = ρ_L` for `L' ≥ L + 2`. -/
theorem rhoX_rhoX (hL : 0 < L) {L' : ℝ} (hL' : L + 2 ≤ L') (v : EndX D o) :
    rhoX hβ hγ₀ A x₀ L (rhoX hβ hγ₀ A x₀ L' v) = rhoX hβ hγ₀ A x₀ L v :=
  rhoX_congr hβ hγ₀ A x₀ hL fun _ hq => rhoX_of_le hβ hγ₀ A x₀ (by linarith) v (by linarith)

/-- The domains of nested straightenings. -/
theorem rhoX_mem_domX_iff (hL : 0 < L) {L' : ℝ} (hL' : L ≤ L') (v : EndX D o) :
    rhoX hβ hγ₀ A x₀ L' v ∈ domX hγ₀ A x₀ L ↔ v ∈ domX hγ₀ A x₀ L := by
  have h := (loopAt_congr x₀ hL.le (v := rhoX hβ hγ₀ A x₀ L' v) (v' := v) fun q hq =>
    rhoX_of_le hβ hγ₀ A x₀ (by linarith) v (by linarith)).1
  change loopAt x₀ L _ ∈ degreeLoops A.toFun A.domain o.k ↔ loopAt x₀ L _ ∈ degreeLoops A.toFun A.domain o.k
  rw [h]

/-- **On the domain the decoration does not matter.** -/
theorem rhoX_change (hL : 0 < L) {v : EndX D o} (hv : v ∈ domX hγ₀ A x₀ L) : rhoX hβ hγ₀ A x₁ L v = rhoX hβ hγ₀ A x₀ L v := by
  refine endX_ext x₁ fun q => ?_
  have e : ∀ c : ℝ, orbQ o γ₀ c (loopAverage A.toFun o.k (loopAt x₁ L v)) q.1.1 q.2 =
      orbQ o γ₀ c (loopAverage A.toFun o.k (loopAt x₀ L v)) q.1.1 (q.2 - (x₁ -ᵥ x₀)) := fun c => by
    rw [orbQ, orbQ, loopAt_change x₀ x₁, loopAverage_rotate hv, natCast_zsmul, smul_sub]
    congr 2; abel
  rw [rhoX_apply hβ hγ₀ A x₁ hL, meanAt_change x₀ x₁, e]
  simp only [sigmaP_change x₀ x₁ q]
  exact (rhoX_apply hβ hγ₀ A x₀ hL v (q.1, q.2 - (x₁ -ᵥ x₀))).symm

end Rho

/-! ## 5. Sc-smoothness -/

section Smooth

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (A : AveragingCoordinate (orbitLoop hγ₀)) (x₀ : D.X.Dec)
  (y₀ : D.Y.Dec) (L : ℝ)

/-- An element of `H^{3,δ}` with the middle value `v ∘ σ⁺(L, t)`, for the gluing parameter of length `2L`. -/
def sliceElt (p : (zdSc o) 0) : (WeightedOrbit.sc o) 0 :=
  dblX o 0 (p.2 + cutQ hβ hγ₀ (2 * L, p.1.1, p.1.2.2.1, 0))

lemma isScSmoothMap_cutQ_par : (scPolyfold (zdSc o)).IsScSmoothMap (scPolyfold (WeightedOrbit.sc o))
    (fun p => cutQ hβ hγ₀ (2 * L, p.1.1, p.1.2.2.1, 0)) := by
  have h : ContDiffOn ℝ ∞ (fun p : W4 => ((2 * L, p.1, p.2.2.1, 0) : W4)) univ :=
    (contDiff_const.prodMk (contDiff_fst.prodMk ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk contDiff_const))).contDiffOn
  exact IsScSmoothOn.comp (isScSmoothMap_cutQ hβ hγ₀) (IsScSmoothOn.comp (f := fun p : (zdSc o) 0 => p.1)
    (g := fun p : W4 => ((2 * L, p.1, p.2.2.1, 0) : W4)) (isScSmoothOn_const_const isOpen_univ h) isScSmoothMap_sc_fst
    (mapsTo_univ _ _)) (mapsTo_univ _ _)

lemma isScSmoothMap_sliceElt : (scPolyfold (zdSc o)).IsScSmoothMap (scPolyfold (WeightedOrbit.sc o)) (sliceElt hβ hγ₀ L) :=
  IsScSmoothOn.comp (isScSmoothMap_op (dblX o)) (isScSmoothOn_sc_add isScSmoothMap_sc_snd (isScSmoothMap_cutQ_par hβ hγ₀ L)) (mapsTo_univ _ _)

variable {L} (hL : 26 ≤ L)

include hL in
lemma midVal_sliceElt (p : (zdSc o) 0) (t : S1) : midVal (depthPar_ne (by linarith)) (norm_depthPar_lt hL) (sliceElt hβ hγ₀ L p) t =
    (resX (zdLift hγ₀ x₀ y₀ p)).1 (sigmaP x₀ (posL L, t)) := by
  rw [sliceElt, midVal_dblX hL, valP_add, valP_cutQ, resX_zdLift, hβ.one_of_le _ (by rw [coe_posL (by linarith)]; linarith), one_smul, add_comm]

include hL in
lemma loopAt_eq (p : (zdSc o) 0) : loopAt x₀ L (resX (zdLift hγ₀ x₀ y₀ p)) =
    avgCurve o.δ o.δ_pos.le o.δ_mono (depthPar L) (sliceElt hβ hγ₀ L p) := by
  ext1 t
  rw [avgCurve_apply (depthPar_ne (by linarith)) (norm_depthPar_lt hL), midVal_sliceElt hβ hγ₀ x₀ y₀ hL]
  rfl

include hL in
lemma meanAt_eq (p : (zdSc o) 0) : meanAt x₀ L (resX (zdLift hγ₀ x₀ y₀ p)) =
    avgShift o.δ o.δ_pos.le o.δ_mono (depthPar L) (sliceElt hβ hγ₀ L p) := by
  rw [avgShift_eq (depthPar_ne (by linarith)) (norm_depthPar_lt hL), meanAt]
  exact intervalIntegral.integral_congr fun t _ => congrArg Prod.fst (midVal_sliceElt hβ hγ₀ x₀ y₀ hL p t).symm

lemma continuous_avgCurve_const {a : ℂ} (ha : ‖a‖ < 1 / 4) : Continuous (avgCurve (N := N) o.δ o.δ_pos.le o.δ_mono a) :=
  continuousOn_univ.1 (continuousOn_avgCurve_comp (S := univ) (f := fun _ : (WeightedOrbit.sc o) 0 => a) (g := fun w => w)
    continuousOn_const continuousOn_id fun _ _ => ha)

include hL in
/-- `v ↦ μ(L, ·)` is continuous. -/
theorem continuous_loopAt : Continuous (loopAt (D := D) (o := o) x₀ L) := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  have hβ := isCutoff_stdCutoff
  refine isQuotientMap_resX.continuous_iff.2 (continuous_iff_continuousAt.2 fun u => ?_)
  obtain ⟨U, κ, hu, hκ, h⟩ := exists_zdLift_section hγ₀ x₀ (Classical.arbitrary _) u
  have h1 : ContinuousOn (fun z => avgCurve o.δ o.δ_pos.le o.δ_mono (depthPar L) (sliceElt hβ hγ₀ L (κ z))) U :=
    ((continuous_avgCurve_const (norm_depthPar_lt hL)).comp (continuousOn_univ.1 (isScSmoothMap_sliceElt hβ hγ₀ L).continuousOn)).comp_continuousOn
      hκ.continuousOn
  refine (h1.congr fun z hz => ?_).continuousAt (hκ.isOpen.mem_nhds hu)
  rw [comp_apply, ← loopAt_eq hβ hγ₀ x₀ (Classical.arbitrary _) hL, h z hz]

include hL in
theorem isOpen_domX : IsOpen (domX (D := D) hγ₀ A x₀ L) :=
  (isOpen_degreeLoops A.isOpen_domain A.continuousOn o.k).preimage (continuous_loopAt x₀ hL)

include hL in
/-- The mean is an sc-smooth function of the parameters. -/
lemma isScSmoothMap_meanAt : (scPolyfold (zdSc o)).IsScSmoothMap (scPolyfold (ScBanach.const ℝ))
    (fun p => meanAt x₀ L (resX (zdLift hγ₀ x₀ y₀ p))) := by
  have hβ := isCutoff_stdCutoff
  have h1 : IsScSmooth (E := WeightedOrbit.sc o) (F := ScBanach.const ℝ) univ
      fun w => avgShift o.δ o.δ_pos.le o.δ_mono (depthPar L) w :=
    isScSmooth_avgShift (isScDomain_univ _) (IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) contDiffOn_const)
      (fun _ _ => norm_depthPar_lt hL) (isScSmooth_id (isScDomain_univ _))
  exact (IsScSmoothOn.comp (isScSmoothOn_sc isOpen_univ h1) (isScSmoothMap_sliceElt hβ hγ₀ L) (mapsTo_univ _ _)).congr
    fun p _ => (meanAt_eq hβ hγ₀ x₀ y₀ hL p).symm

include hL in
/-- **The phase `m_L` has an sc-smooth real representative** near every element of the domain. -/
theorem exists_phase_lift_at {p₀ : (zdSc o) 0} (h₀ : resX (zdLift hγ₀ x₀ y₀ p₀) ∈ domX hγ₀ A x₀ L) :
    ∃ (U : Set ((zdSc o) 0)) (m : (zdSc o) 0 → ℝ), p₀ ∈ U ∧ (scPolyfold (zdSc o)).IsScSmoothOn (scPolyfold (ScBanach.const ℝ)) m U ∧
      ∀ p ∈ U, (m p : S1) = loopAverage A.toFun o.k (loopAt x₀ L (resX (zdLift hγ₀ x₀ y₀ p))) := by
  have hβ := isCutoff_stdCutoff
  set w₀ := loopAt x₀ L (resX (zdLift hγ₀ x₀ y₀ p₀))
  set c := chartAt ℝ (loopAverage A.toFun o.k w₀)
  have hd := isOpen_degreeLoops A.isOpen_domain A.continuousOn o.k
  have hLa := contMDiffOn_loopAverage A.isOpen_domain A.contMDiffOn o.k
  set O₁ : Set C(S1, RN N) := degreeLoops A.toFun A.domain o.k ∩ loopAverage A.toFun o.k ⁻¹' c.source
  have hO₁ : IsOpen O₁ := hLa.continuousOn.isOpen_inter_preimage hd c.open_source
  have hf : ContDiffOn ℝ ∞ (fun w => c (loopAverage A.toFun o.k w)) O₁ := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact contMDiffOn_chart.comp (hLa.mono inter_subset_left) fun w hw => hw.2
  let S : C(S1, Option (Fin N) → ℝ) →L[ℝ] C(S1, RN N) := (tgtMap N).compLeftContinuous ℝ S1
  set O₂ : Set (ℂ × C(S1, Option (Fin N) → ℝ)) := (fun x => S x.2) ⁻¹' O₁
  have hO₂ : IsOpen O₂ := hO₁.preimage (S.continuous.comp continuous_snd)
  have hG : ContDiffOn ℝ ∞ (fun x : ℂ × C(S1, Option (Fin N) → ℝ) => c (loopAverage A.toFun o.k (S x.2))) O₂ :=
    hf.comp (S.contDiff.comp contDiff_snd).contDiffOn fun _ hx => hx
  let V : Set ((WeightedOrbit.sc o) 0) := avgCurve o.δ o.δ_pos.le o.δ_mono (depthPar L) ⁻¹' O₁
  have hV : IsOpen V := hO₁.preimage (continuous_avgCurve_const (norm_depthPar_lt hL))
  have hVd : IsScDomain (WeightedOrbit.sc o) V := Orbit.isScDomain_of_isOpen hV
  have g1 : IsScSmooth (E := WeightedOrbit.sc o) (F := ScBanach.const ℂ) V fun _ => depthPar L :=
    IsScSmooth.of_contDiffOn_finiteDimensional hVd contDiffOn_const
  have g2 : IsScSmooth (E := WeightedOrbit.sc o) (F := pairSc 3 o.δ o.δ_pos.le o.δ_mono (Option (Fin N))) V
      fun w => unswapSc N o.δ o.δ_pos.le o.δ_mono 0 w := (unswapSc N o.δ o.δ_pos.le o.δ_mono).isScSmooth hVd
  have g3 : IsScSmooth (E := WeightedOrbit.sc o) (F := vecSc (Option (Fin N)) loopSc) V fun w =>
      midLoop 3 o.δ o.δ_pos.le o.δ_mono (by norm_num) (Option (Fin N)) (depthPar L) 0 (unswapSc N o.δ o.δ_pos.le o.δ_mono 0 w) :=
    isScSmooth_family_comp hVd Metric.isOpen_ball (fun n => isScFam_midLoop _ n) g1 g2 fun v hv => by
      simpa using (norm_depthPar_lt hL).trans (by norm_num)
  have g4 := isScSmooth_loop_functional hO₂ hG hVd g1 g3 fun v hv => hv
  have hs := isScSmoothMap_sliceElt (o := o) hβ hγ₀ L
  have hU : IsOpen (sliceElt hβ hγ₀ L ⁻¹' V) := hV.preimage (continuousOn_univ.1 hs.continuousOn)
  refine ⟨_, fun p => c (loopAverage A.toFun o.k (loopAt x₀ L (resX (zdLift hγ₀ x₀ y₀ p)))), ?_,
    (IsScSmoothOn.comp (isScSmoothOn_sc hV g4) (hs.mono hU (subset_univ _)) fun z hz => hz).congr fun z _ => ?_, fun p hp => ?_⟩
  · change avgCurve _ _ _ _ _ ∈ O₁
    rw [← loopAt_eq hβ hγ₀ x₀ y₀ hL]
    exact ⟨h₀, mem_chart_source ℝ (loopAverage A.toFun o.k w₀)⟩
  · simp only [comp_apply]
    rw [loopAt_eq hβ hγ₀ x₀ y₀ hL]
    rfl
  · have h1 : loopAt x₀ L (resX (zdLift hγ₀ x₀ y₀ p)) ∈ O₁ := by rw [loopAt_eq hβ hγ₀ x₀ y₀ hL]; exact hp
    exact coe_chart_apply (chart_mem_atlas ℝ _) h1.2

/-- `ρ_L` in the parameters. -/
lemma rhoX_eq_cutPar {L : ℝ} (hL : 0 < L) (p : (zdSc o) 0) {m : ℝ}
    (hm : (m : S1) = loopAverage A.toFun o.k (loopAt x₀ L (resX (zdLift hγ₀ x₀ y₀ p)))) :
    rhoX hβ hγ₀ A x₀ L (resX (zdLift hγ₀ x₀ y₀ p)) =
      resX (zdLift hγ₀ x₀ y₀ (cutPar hβ hγ₀ L (meanAt x₀ L (resX (zdLift hγ₀ x₀ y₀ p)) - o.T * L) m p)) :=
  endX_ext x₀ fun q => by rw [rhoX_apply hβ hγ₀ A x₀ hL, resX_cutPar hβ hγ₀ x₀ y₀ hL, hm]

include hL in
/-- **The straightening `ρ_L` is sc-smooth** on its domain, as a map `EndX → EndX`. -/
theorem isScSmoothOn_rhoX : (endXPolyfold D o).IsScSmoothOn (endXPolyfold D o) (rhoX hβ hγ₀ A x₀ L) (domX hγ₀ A x₀ L) := by
  have hL0 : 0 < L := by linarith
  refine (isScSmoothOn_endX_iff (isOpen_domX hγ₀ A x₀ hL)).2 (IsScSmoothOn.of_locally
    ((isOpen_domX hγ₀ A x₀ hL).preimage continuous_resX) fun u hu => ?_)
  let y₀ : D.Y.Dec := Classical.arbitrary _
  obtain ⟨U, κ, hu', hκ, h⟩ := exists_zdLift_section hγ₀ x₀ y₀ u
  obtain ⟨V, m, hV, hm, hm'⟩ := exists_phase_lift_at hγ₀ A x₀ y₀ hL (p₀ := κ u) (by rw [h u hu']; exact hu)
  have h1 : (scPolyfold (zdSc o)).IsScSmoothOn (scPolyfold (ScBanach.const ℝ))
      (fun p => meanAt x₀ L (resX (zdLift hγ₀ x₀ y₀ p))) V := (isScSmoothMap_meanAt hγ₀ x₀ y₀ hL).mono hm.isOpen (subset_univ _)
  have h2 := isScSmoothOn_sc_pair h1 hm
  have h3 : (scPolyfold (zdSc o)).IsScSmoothOn (scPolyfold (ScBanach.const (ℝ × ℝ)))
      (fun p => ((meanAt x₀ L (resX (zdLift hγ₀ x₀ y₀ p)), m p) : ℝ × ℝ)) V :=
    IsScSmoothOn.comp (isScSmoothMap_op (constProdOp ℝ ℝ)) h2 (mapsTo_univ _ _)
  have f1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => ((q.1 - o.T * L, 0, q.2, 0) : W4)) univ :=
    ((contDiff_fst.sub contDiff_const).prodMk (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_const))).contDiffOn
  have f2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => ((2 * L, q.1 - o.T * L, q.2, 0) : W4)) univ :=
    (contDiff_const.prodMk ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.prodMk contDiff_const))).contDiffOn
  have g1 := IsScSmoothOn.comp (isScSmoothOn_const_const isOpen_univ f1) h3 (mapsTo_univ _ _)
  have g2 := IsScSmoothOn.comp (isScSmoothMap_cutQ (o := o) hβ hγ₀)
    (IsScSmoothOn.comp (isScSmoothOn_const_const isOpen_univ f2) h3 (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have g3 := (IsScSmoothOn.comp (isScSmoothMap_op (keepCut o hβ (depthPar L))) (isScSmoothMap_sc_snd (E := ScBanach.const W4)
    (F := WeightedOrbit.sc o)) (mapsTo_univ _ _)).mono hm.isOpen (subset_univ _)
  have g4 := isScSmoothOn_sc_pair g1 (isScSmoothOn_sc_sub (isScSmoothOn_sc_add g3
    ((isScSmoothMap_cutQ_par (o := o) hβ hγ₀ L).mono hm.isOpen (subset_univ _))) g2)
  have hO : IsOpen (U ∩ κ ⁻¹' V) := hκ.continuousOn.isOpen_inter_preimage hκ.isOpen hm.isOpen
  have hO' : IsOpen (U ∩ κ ⁻¹' V ∩ resX ⁻¹' domX hγ₀ A x₀ L) := hO.inter ((isOpen_domX hγ₀ A x₀ hL).preimage continuous_resX)
  refine ⟨_, hO', ⟨⟨hu', hV⟩, hu⟩, inter_subset_right, (IsScSmoothOn.comp isScSmoothMap_resX (IsScSmoothOn.comp
    (isScSmoothMap_zdLift hγ₀ x₀ y₀) (IsScSmoothOn.comp g4 (hκ.mono hO' fun z hz => hz.1.1) fun z hz => hz.1.2) (mapsTo_univ _ _))
      (mapsTo_univ _ _)).congr fun z hz => ?_⟩
  have e := rhoX_eq_cutPar hβ hγ₀ A x₀ y₀ hL0 (κ z) (hm' _ hz.1.2)
  rw [h z hz.1.1] at e
  refine Eq.trans ?_ e.symm
  simp only [comp_apply, cutPar, h z hz.1.1]

end Smooth

end SFT
