import GWMemoir.General.DeformationHolder
import GWMemoir.General.DeformationLieForm
import GWMemoir.General.DeformationComplexFamily

/-!
# The Kodaira differential of `j(v) = (1 + a) j (1 + a)⁻¹` is an isomorphism for small `v`

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Definition 2.6 and Proposition 2.7, p. 16.

Let `s : E → Ω^{0,1}(S, j)` be complex linear and such that `e ↦ [s(e)]` is an isomorphism onto `H¹(S, j)`, and let
`j(v)` be the family with `Dj(0) = s`.  Let `∂̄_v` be the operator of `j(v)` and `π(B) = ½ (B + jBj)`, the
projection of the fields of endomorphisms to the forms which are antilinear for `j`.

* `|π(∂̄_v V + Dj(v)e) - (∂̄V + s(e))| ≤ ε (|V| + |DV| + |e|)` in Hölder norms, for `v` near `0`; with the a
  priori estimate and the Hölder estimate the right-hand side is at most `½ |∂̄V + s(e)|`
  (**`eventually_step`**).
* So `[Dj(v)]` is injective.  Its image is dense for the uniform norm, by iteration, and closed as `H¹(S, j(v))`
  is finite-dimensional.

## Main results

* **`eventually_bijective_ks`**: the Kodaira differential `E → H¹(S, j(v))` is bijective for `v` near `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Complex Metric

noncomputable section

namespace GWMemoir.General

/-! ## 1. Smooth families which vanish at `v = 0` -/

section Small

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- **A smooth family of functions which is zero for `v = 0` is small** in the Hölder norm of the disc, for
small `v`. -/
theorem eventually_holOn_small {H : E × ℂ → W}
    (h : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ ∞ H (0, z)) {O : Set ℂ} (hO : IsOpen O)
    (hK : closedBall 0 1 ⊆ O) (h0 : ∀ z ∈ O, H (0, z) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 (0 : E), HolOn (closedBall 0 1) (fun z => H (v, z)) ε := by
  let R : (E × ℂ →L[ℝ] W) →L[ℝ] (ℂ →L[ℝ] W) :=
    (ContinuousLinearMap.compL ℝ ℂ (E × ℂ) W).flip (ContinuousLinearMap.inr ℝ E ℂ)
  have hpt : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ᶠ p : E × ℂ in 𝓝 (0, z),
      DifferentiableAt ℝ H p ∧ ‖H p‖ ≤ ε / 2 ∧ ‖R (fderiv ℝ H p)‖ ≤ ε / 2 := by
    intro z hz
    have h1 := (h z hz).of_le (m := 1) (by simp)
    have hd : ∀ᶠ p : E × ℂ in 𝓝 (0, z), DifferentiableAt ℝ H p :=
      (h1.eventually (by simp)).mono fun p hp => hp.differentiableAt (by simp)
    have h2 : ∀ᶠ p : E × ℂ in 𝓝 (0, z), ‖H p‖ < ε / 2 := by
      refine h1.continuousAt.norm.eventually (gt_mem_nhds ?_)
      change ‖H (0, z)‖ < ε / 2
      rw [h0 z (hK hz), norm_zero]; positivity
    have h3 : ∀ᶠ p : E × ℂ in 𝓝 (0, z), ‖R (fderiv ℝ H p)‖ < ε / 2 := by
      have hc : ContinuousAt (fun p => ‖R (fderiv ℝ H p)‖) (0, z) :=
        (R.continuous.continuousAt.comp ((h1.fderiv_right (m := 0) (by simp)).continuousAt)).norm
      refine hc.eventually (gt_mem_nhds ?_)
      have h4 : R (fderiv ℝ H (0, z)) = 0 := by
        have a := (h1.differentiableAt (by simp)).hasFDerivAt.comp z (f := fun z : ℂ => ((0 : E), z))
          (hasFDerivAt_prodMk_right (0 : E) z)
        have b : HasFDerivAt (H ∘ fun z : ℂ => ((0 : E), z)) (0 : ℂ →L[ℝ] W) z :=
          (hasFDerivAt_const (0 : W) z).congr_of_eventuallyEq (by
            filter_upwards [hO.mem_nhds (hK hz)] with w hw using h0 w hw)
        exact a.unique b
      change ‖R (fderiv ℝ H (0, z))‖ < ε / 2
      rw [h4, norm_zero]; positivity
    filter_upwards [hd, h2, h3] with p a b c using ⟨a, b.le, c.le⟩
  have hall : ∀ᶠ v in 𝓝 (0 : E), ∀ z ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℝ H (v, z) ∧
      ‖H (v, z)‖ ≤ ε / 2 ∧ ‖R (fderiv ℝ H (v, z))‖ ≤ ε / 2 :=
    (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually fun z hz => hpt z hz
  filter_upwards [hall] with v hv
  have h1 : HolOn (closedBall 0 1) (fun z => H (v, z)) (2 * (ε / 2)) := by
    refine holOn_of_lipschitz (by positivity)
      (fun z hz => (mem_closedBall_zero_iff.1 hz).trans one_le_two) (fun z hz => (hv z hz).2.1) ?_
    intro z hz w hw
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (f := fun z => H (v, z)) (f' := fun z => R (fderiv ℝ H (v, z)))
      (fun x hx => ?_) (fun x hx => (hv x hx).2.2) (convex_closedBall 0 1) hw hz
    exact ((hv x hx).1.hasFDerivAt.comp x (f := fun z : ℂ => (v, z))
      (hasFDerivAt_prodMk_right v x)).hasFDerivWithinAt
  exact h1.mono (by linarith)

end Small

lemma HolOn.smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Set ℂ} {f : ℂ → W} {a : ℝ}
    (hf : HolOn S f a) (r : ℝ) : HolOn S (fun z => r • f z) (|r| * a) :=
  ⟨fun z hz => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hf.1 z hz) (abs_nonneg _),
    fun z hz w hw => by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hf.2 z hz w hw) (abs_nonneg _)⟩

lemma HolOn.mulEnd {S : Set ℂ} {f g : ℂ → ℂ →L[ℝ] ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : HolOn S f a) (hg : HolOn S g b) : HolOn S (fun z => f z * g z) (2 * (a * b)) :=
  hf.bilin (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ) (fun u v => u.opNorm_comp_le v) ha hb hg

lemma holOn_const {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Set ℂ} {c : W} {a : ℝ}
    (h : ‖c‖ ≤ a) : HolOn S (fun _ => c) a :=
  ⟨fun _ _ => h, fun z _ w _ => by
    rw [sub_self, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans h) (Real.sqrt_nonneg _)⟩

/-! ## 2. The remainder, in a disc -/

/-- Multiplication by `i`. -/
def mulI : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ I

lemma mulI_apply (w : ℂ) : mulI w = I * w := rfl

lemma mulI_sq : mulI * mulI = -1 := by
  ext1 w
  change I * (I * w) = -w
  rw [← mul_assoc, I_mul_I, neg_one_mul]

lemma norm_mulI_le : ‖mulI‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [mulI_apply, norm_mul, norm_I]

/-- `π(B) = ½ (B + iBi)`. -/
def piI (B : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ := (2⁻¹ : ℝ) • (B + mulI * (B * mulI))

lemma piI_sub (B C : ℂ →L[ℝ] ℂ) : piI (B - C) = piI B - piI C := by
  simp only [piI, mul_sub, sub_mul, ← smul_sub]
  congr 1; abel

lemma HolOn.piI {S : Set ℂ} {f : ℂ → ℂ →L[ℝ] ℂ} {a : ℝ} (ha : 0 ≤ a) (hf : HolOn S f a) :
    HolOn S (fun z => piI (f z)) (5 * a) := by
  have h1 : HolOn S (fun _ => mulI) 1 := holOn_const norm_mulI_le
  have h2 := (hf.add (h1.mulEnd zero_le_one (by positivity) (hf.mulEnd ha zero_le_one h1))).smul 2⁻¹
  refine h2.mono ?_
  rw [abs_of_pos (by norm_num)]
  linarith

/-- The difference of the readings of `∂̄_v V + Dj(v)e` and `∂̄V + s(e)`: `K` is the reading of `j(v)`, `K' ` its
derivative, `f` the reading of `V` and `G` the difference of the readings of `Dj(v)e` and `s(e)`. -/
def remTerm (K : ℂ → ℂ →L[ℝ] ℂ) (K' : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (f : ℂ → ℂ) (f' : ℂ → ℂ →L[ℝ] ℂ)
    (G : ℂ → ℂ →L[ℝ] ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (2⁻¹ : ℝ) • ((K z - mulI) * (f' z * K z) + mulI * (f' z * (K z - mulI)) - K z * K' z (f z)) + G z

lemma holOn_remTerm {S : Set ℂ} {K : ℂ → ℂ →L[ℝ] ℂ} {K' : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ} {f : ℂ → ℂ}
    {f' : ℂ → ℂ →L[ℝ] ℂ} {G : ℂ → ℂ →L[ℝ] ℂ} {ε b : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hb : 0 ≤ b)
    (hK : HolOn S (fun z => K z - mulI) ε) (hK' : HolOn S K' ε) (hf : HolOn S f b)
    (hf' : HolOn S f' b) (hG : HolOn S G (ε * b)) : HolOn S (remTerm K K' f f' G) (11 * (ε * b)) := by
  have h1 : HolOn S (fun _ => mulI) 1 := holOn_const norm_mulI_le
  have hK2 : HolOn S K 2 := ((hK.add h1).congr fun z _ => by simp).mono (by linarith)
  have a1 := hK.mulEnd hε (by positivity) (hf'.mulEnd hb zero_le_two hK2)
  have a2 := h1.mulEnd zero_le_one (by positivity) (hf'.mulEnd hb hε hK)
  have a3 := hK2.mulEnd zero_le_two (by positivity)
    (hK'.bilin (ContinuousLinearMap.id ℝ _) (fun u v => u.le_opNorm v) hε hb hf)
  refine ((((a1.add a2).sub a3).smul 2⁻¹).add hG).mono ?_
  rw [abs_of_pos (by norm_num)]
  nlinarith [mul_nonneg hε hb]

/-! ## 3. The projection to the antilinear forms -/

variable {m : ℕ} {X : NodalSurface m}

/-- **The projection `π(B) = ½ (B + jBj)`** to the forms which are antilinear for `j`. -/
def projForm (B : X.S → E2 →L[ℝ] E2) (hB : SmoothField B) : Omega01 X.j :=
  Omega01.mk (fun x => (2⁻¹ : ℝ) • (B x + (X.j.J x).comp ((B x).comp (X.j.J x))))
    ((hB.add ((smoothField_J X.j).comp (hB.comp (smoothField_J X.j)))).smul _) fun x v => by
      change (2⁻¹ : ℝ) • (B x (X.j.J x v) + X.j.J x (B x (X.j.J x (X.j.J x v)))) =
        -X.j.J x ((2⁻¹ : ℝ) • (B x v + X.j.J x (B x (X.j.J x v))))
      rw [J_J, map_smul, map_add, J_J, map_neg, map_neg, ← smul_neg]
      congr 1; abel

lemma readE_j {k : AlmostComplexStructure E2 X.S} {φ : OpenPartialHomeomorph X.S ℂ}
    (hφ : HolChart k φ) {z : ℂ} (hz : z ∈ φ.target) : readE φ k.J z = mulI := by
  ext1 w
  have hx := φ.map_target hz
  rw [readE]
  simp only [ContinuousLinearMap.comp_apply]
  refine (hφ.holo _ hx _).trans ?_
  exact congrArg (fun w => I * w) (hφ.smoothChart.dc_dci hx w)

lemma readE_projForm {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart X.j φ)
    {B : X.S → E2 →L[ℝ] E2} (hB : SmoothField B) {z : ℂ} (hz : z ∈ φ.target) :
    readE φ (projForm B hB).val z = piI (readE φ B z) := by
  have hx := φ.map_target hz
  have h1 := hφ.smoothChart.dci_comp_dc hx
  rw [piI, ← readE_j hφ hz, readE, readE, readE, ← conj_mul h1, ← conj_mul h1, ← conj_add]
  ext1 w
  exact map_smul (dc φ (φ.symm z)) _ _

lemma projForm_anti (A : Omega01 X.j) : projForm A.val A.smooth = A := Omega01.ext fun x v => by
  change (2⁻¹ : ℝ) • (A.val x v + X.j.J x (A.val x (X.j.J x v))) = A.val x v
  rw [A.anti, map_neg, J_J, neg_neg, ← two_smul ℝ, smul_smul]; norm_num

lemma piI_of_anti {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart X.j φ) (A : Omega01 X.j) {z : ℂ}
    (hz : z ∈ φ.target) : piI (readE φ A.val z) = readE φ A.val z := by
  rw [← readE_projForm hφ A.smooth hz, projForm_anti]

/-! ## 4. The family -/

section Family

variable {Z : Set X.S} (𝒜 : DiscAtlas X.j Z)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (s : E →ₗ[ℂ] Omega01 X.j)

/-- The linear map `t = ½ i s`: the family `(1 + t(v)) j (1 + t(v))⁻¹` has the derivative `s` at `0`. -/
def halfI : E →ₗ[ℂ] Omega01 X.j := (I / 2) • s

lemma halfI_smul (e : E) : (-(2 * I) : ℂ) • halfI s e = s e := by
  rw [halfI, LinearMap.smul_apply, smul_smul]
  rw [show (-(2 * I) : ℂ) * (I / 2) = 1 by linear_combination (-1 : ℂ) * I_mul_I, one_smul]

variable (t : E →ₗ[ℂ] Omega01 X.j)

include 𝒜 in
/-- `1 + t(v)` is invertible for small `v`. -/
theorem eventually_good : ∀ᶠ v in 𝓝 (0 : E), Good t v := by
  have h1 : ∀ i, ∀ᶠ v in 𝓝 (0 : E),
      HolOn (closedBall 0 1) (fun z => readL t (𝒜.ψ i) z v) (1 / 2) := fun i =>
    eventually_holOn_small (H := fun p : E × ℂ => readL t (𝒜.ψ i) p.2 p.1)
      (fun z hz => contDiffAt_readL t (𝒜.smooth i)
        (𝒜.mem_target ((mem_closedBall_zero_iff.1 hz).trans one_le_two)) 0) isOpen_univ
      (subset_univ _) (fun z _ => map_zero _) (by norm_num)
  filter_upwards [eventually_all.2 h1] with v hv x
  obtain ⟨i, hi, hx⟩ := 𝒜.cover x
  have h2 := (hv i).1 _ (mem_closedBall_zero_iff.2 hx.le)
  have h3 : IsUnit (1 + readL t (𝒜.ψ i) (𝒜.ψ i x) v) := by
    have := isUnit_one_sub_of_norm_lt_one (x := -readL t (𝒜.ψ i) (𝒜.ψ i x) v)
      (by rw [norm_neg]; linarith)
    rwa [sub_neg_eq_add] at this
  have hP := (𝒜.smooth i).dc_comp_dci hi
  have hQ := (𝒜.smooth i).dci_comp_dc hi
  have h4 := isUnit_conj hQ hP h3
  have h5 : (dci (𝒜.ψ i) x).comp ((1 + readL t (𝒜.ψ i) (𝒜.ψ i x) v).comp (dc (𝒜.ψ i) x)) =
      1 + (t v).val x := by
    rw [conj_one_add hQ, readL_apply, readE, (𝒜.ψ i).left_inv hi]
    congr 1
    ext1 w
    simp only [ContinuousLinearMap.comp_apply]
    rw [(𝒜.smooth i).dci_dc hi, (𝒜.smooth i).dci_dc hi]
  rwa [h5] at h4

/-- The form of the family at `v = 0`. -/
lemma famK_zero {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart X.j φ) {z : ℂ}
    (hz : z ∈ φ.target) : famK t φ ((0 : E), z) = mulI := by
  have h : readL t φ z (0 : E) = 0 := (readL t φ z).map_zero
  rw [famK, h, cay_zero]; exact readE_j hφ hz

/-- The difference of the parameter derivatives at `v` and at `0`. -/
def famG (φ : OpenPartialHomeomorph X.S ℂ) (p : E × ℂ) : E →L[ℝ] ℂ →L[ℝ] ℂ :=
  (fderiv ℝ (famK t φ) p).comp (ContinuousLinearMap.inl ℝ E ℂ) -
    (fderiv ℝ (famK t φ) (0, p.2)).comp (ContinuousLinearMap.inl ℝ E ℂ)

/-- The derivative of the reading of `j(v)`. -/
def famK' (φ : OpenPartialHomeomorph X.S ℂ) (p : E × ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (fderiv ℝ (famK t φ) p).comp (ContinuousLinearMap.inr ℝ E ℂ)

/-- **The family is close to `j`** in the discs of the atlas, for small `v`. -/
theorem eventually_close {ε : ℝ} (hε : 0 < ε) : ∀ᶠ v in 𝓝 (0 : E), ∀ i,
    HolOn (closedBall 0 1) (fun z => famK t (𝒜.ψ i) (v, z) - mulI) ε ∧
      HolOn (closedBall 0 1) (fun z => famK' t (𝒜.ψ i) (v, z)) ε ∧
        HolOn (closedBall 0 1) (fun z => famG t (𝒜.ψ i) (v, z)) ε := by
  refine eventually_all.2 fun i => ?_
  have hK : closedBall 0 1 ⊆ (𝒜.ψ i).target :=
    (closedBall_subset_closedBall one_le_two).trans (𝒜.target i)
  have hO := (𝒜.ψ i).open_target
  have hs : ∀ z ∈ (𝒜.ψ i).target, ContDiffAt ℝ ∞ (famK t (𝒜.ψ i)) ((0 : E), z) := fun z hz =>
    contDiffAt_famK (𝒜.smooth i) (good_zero t) hz
  have hs' : ∀ z ∈ (𝒜.ψ i).target,
      ContDiffAt ℝ ∞ (fderiv ℝ (famK t (𝒜.ψ i))) ((0 : E), z) := fun z hz =>
    (hs z hz).fderiv_right (by simp)
  have hinr : ContDiff ℝ ∞ fun L : E × ℂ →L[ℝ] ℂ →L[ℝ] ℂ =>
      L.comp (ContinuousLinearMap.inr ℝ E ℂ) :=
    ((ContinuousLinearMap.compL ℝ ℂ (E × ℂ) (ℂ →L[ℝ] ℂ)).flip
      (ContinuousLinearMap.inr ℝ E ℂ)).contDiff
  have hinl : ContDiff ℝ ∞ fun L : E × ℂ →L[ℝ] ℂ →L[ℝ] ℂ =>
      L.comp (ContinuousLinearMap.inl ℝ E ℂ) :=
    ((ContinuousLinearMap.compL ℝ E (E × ℂ) (ℂ →L[ℝ] ℂ)).flip
      (ContinuousLinearMap.inl ℝ E ℂ)).contDiff
  refine (eventually_holOn_small (H := fun p => famK t (𝒜.ψ i) p - mulI)
    (fun z hz => (hs z (hK hz)).sub contDiffAt_const) hO hK
    (fun z hz => by rw [famK_zero t (𝒜.hol i) hz, sub_self]) hε).and
    ((eventually_holOn_small (H := famK' t (𝒜.ψ i))
      (fun z hz => hinr.contDiffAt.comp _ (hs' z (hK hz))) hO hK (fun z hz => ?_) hε).and
    (eventually_holOn_small (H := famG t (𝒜.ψ i))
      (fun z hz => (hinl.contDiffAt.comp _ (hs' z (hK hz))).sub ?_) hO hK
      (fun z hz => sub_self _) hε))
  · have a := ((hs z hz).differentiableAt (by simp)).hasFDerivAt.comp z
      (f := fun z : ℂ => ((0 : E), z)) (hasFDerivAt_prodMk_right (0 : E) z)
    have b : HasFDerivAt (famK t (𝒜.ψ i) ∘ fun z : ℂ => ((0 : E), z)) 0 z :=
      (hasFDerivAt_const (𝕜 := ℝ) mulI z).congr_of_eventuallyEq (by
        filter_upwards [hO.mem_nhds hz] with w hw using famK_zero t (𝒜.hol i) hw)
    exact a.unique b
  · refine hinl.contDiffAt.comp _ (ContDiffAt.fun_comp (g := fderiv ℝ (famK t (𝒜.ψ i)))
      (f := fun p : E × ℂ => ((0 : E), p.2)) _ (hs' z (hK hz)) ?_)
    exact contDiffAt_const.prodMk contDiffAt_snd

/-- The forms `s(e)` in the Hölder norm. -/
theorem exists_hol_linear : ∃ C, 0 ≤ C ∧ ∀ e : E, 𝒜.HolE (s e).val (C * ‖e‖) := by
  have h1 : ∀ᶠ v in 𝓝 (0 : E), ∀ i,
      HolOn (closedBall 0 1) (fun z => readL s (𝒜.ψ i) z v) 1 := eventually_all.2 fun i =>
    eventually_holOn_small (H := fun p : E × ℂ => readL s (𝒜.ψ i) p.2 p.1)
      (fun z hz => contDiffAt_readL s (𝒜.smooth i)
        (𝒜.mem_target ((mem_closedBall_zero_iff.1 hz).trans one_le_two)) 0) isOpen_univ
      (subset_univ _) (fun z _ => map_zero _) one_pos
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨2 / r, by positivity, fun e i => ?_⟩
  by_cases he : e = 0
  · subst he
    refine (holOn_const (S := closedBall 0 1) (c := (0 : ℂ →L[ℝ] ℂ)) (a := 2 / r * ‖(0 : E)‖)
      (by simp)).congr fun z _ => ?_
    exact map_zero (readL s (𝒜.ψ i) z)
  · have hen : 0 < ‖e‖ := norm_pos_iff.2 he
    have h2 := (hrb ((r / (2 * ‖e‖)) • e) (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp; linarith) i).smul (2 * ‖e‖ / r)
    refine (h2.congr fun z _ => ?_).mono (le_of_eq ?_)
    · rw [map_smul, smul_smul, show 2 * ‖e‖ / r * (r / (2 * ‖e‖)) = 1 by field_simp, one_smul]
      rfl
    · rw [abs_of_pos (by positivity), mul_one]; ring

lemma holE_add {A B : Omega01 X.j} {a b : ℝ} (hA : 𝒜.HolE A.val a) (hB : 𝒜.HolE B.val b) :
    𝒜.HolE (A + B).val (a + b) := fun i =>
  ((hA i).add (hB i)).congr fun z _ => DiscAtlas.readE_add _ A B z

lemma holE_sub {A B : Omega01 X.j} {a b : ℝ} (hA : 𝒜.HolE A.val a) (hB : 𝒜.HolE B.val b) :
    𝒜.HolE (A - B).val (a + b) := fun i =>
  ((hA i).sub (hB i)).congr fun z _ => DiscAtlas.readE_sub _ A B z

variable {t}

/-- **The estimate behind openness**: for small `v`, the form `π(∂̄_v V + Dj(v)e)` differs from `∂̄V + s(e)` by
at most half of its Hölder norm. -/
theorem eventually_step (hker : ∀ V ∈ Gamma0 Z, IsDbar X.j V (0 : Omega01 X.j).val → V = 0)
    (hs : ∀ e, s e ∈ imDbar X.j Z → e = 0) :
    ∀ᶠ v in 𝓝 (0 : E), ∃ hv : ∀ᶠ v' in 𝓝 v, Good (halfI s) v', ∀ V ∈ Gamma0 Z,
      ∀ A : Omega01 X.j, IsDbar X.j V A.val → ∀ Av : Omega01 (famJ (halfI s) v),
        IsDbar (famJ (halfI s) v) V Av.val → ∀ e b, 𝒜.HolE (A + s e).val b →
          𝒜.HolE (A + s e - projForm (Av + KSfield (famJ (halfI s)) (smoothJ_famJ hv) e).val
            (Av + KSfield (famJ (halfI s)) (smoothJ_famJ hv) e).smooth).val (b / 2) := by
  have : Nonempty X.S := by
    obtain ⟨q⟩ := X.connected.toNonempty
    obtain ⟨x, -⟩ := Quot.exists_rep q
    exact ⟨x⟩
  obtain ⟨i₀, -, -⟩ := 𝒜.cover (Classical.arbitrary X.S)
  obtain ⟨C, hC, hap⟩ := 𝒜.exists_apriori hker s.toAddMonoidHom
    (fun r e => (by
      change s (r • e) = (r : ℂ) • s e
      rw [← map_smul]; congr 1)) hs
  obtain ⟨C₁, hC₁, hreg⟩ := 𝒜.exists_regularity
  obtain ⟨C₂, hC₂, hsH⟩ := exists_hol_linear 𝒜 s
  set D := (C₁ + 1) * (1 + C + C₂ * C) with hD
  have hD0 : 0 < D := by positivity
  set ε := 1 / (110 * D + 1) with hε
  have hεp : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by positivity)]; linarith
  have hεD : 5 * (11 * (ε * D)) ≤ 1 / 2 := by
    have : ε * (110 * D + 1) = 1 := by rw [hε]; field_simp
    nlinarith
  have hgood := eventually_good 𝒜 (halfI s)
  filter_upwards [eventually_close 𝒜 (halfI s) hεp, eventually_eventually_nhds.2 hgood]
    with v hv hvg
  refine ⟨hvg, fun V hV A hA Av hAv e b hb => ?_⟩
  have hb0 : 0 ≤ b := (norm_nonneg _).trans ((hb i₀).1 0 (by simp))
  -- the a priori and the Hölder estimate
  obtain ⟨hVb, he⟩ := hap V hV A hA e b hb0 hb.bddE
  have hAh : 𝒜.HolE A.val ((1 + C + C₂ * C) * b) := by
    have h1 := holE_sub 𝒜 hb (hsH e)
    rw [add_sub_cancel_right] at h1
    refine fun i => (h1 i).mono ?_
    have := mul_le_mul_of_nonneg_left he hC₂
    nlinarith [mul_nonneg hC hb0]
  have hVb' : 𝒜.BddV V ((1 + C + C₂ * C) * b) := fun i z hz => (hVb i z hz).trans (by
    nlinarith [mul_nonneg hC hb0, mul_nonneg (mul_nonneg hC₂ hC) hb0])
  have hr := hreg V A _ hV.1 hA hVb' hAh
  have hDb : C₁ * ((1 + C + C₂ * C) * b) ≤ D * b := by
    rw [hD]
    have : 0 ≤ (1 + C + C₂ * C) * b := by positivity
    nlinarith
  have heD : ‖e‖ ≤ D * b := he.trans (by
    refine mul_le_mul_of_nonneg_right ?_ hb0
    rw [hD]
    nlinarith [mul_nonneg hC₂ hC, mul_nonneg hC₁ (by positivity : 0 ≤ 1 + C + C₂ * C)])
  have hDb0 : 0 ≤ D * b := by positivity
  intro i
  obtain ⟨hK, hK', hG⟩ := hv i
  have hG' : HolOn (closedBall 0 1) (fun z => famG (halfI s) (𝒜.ψ i) (v, z) e) (ε * (D * b)) := by
    refine ⟨fun z hz => ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hG.1 z hz) heD
      (norm_nonneg _) hεp.le)), fun z hz w hw => ?_⟩
    rw [← _root_.sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (hG.2 z hz w hw) heD
      (norm_nonneg _) (mul_nonneg hεp.le (Real.sqrt_nonneg _))).trans (le_of_eq (by ring)))
  have herr := holOn_remTerm hεp.le hε1 hDb0 hK hK' ((hr i).1.mono hDb) ((hr i).2.mono hDb) hG'
  have hpi := (herr.piI (by positivity)).neg
  refine (hpi.congr fun z hz => ?_).mono ?_
  · -- the readings
    have hzt : z ∈ (𝒜.ψ i).target :=
      𝒜.mem_target ((mem_closedBall_zero_iff.1 hz).trans one_le_two)
    have hφ := 𝒜.hol i
    set φ := 𝒜.ψ i
    set f := readV φ V
    have hvgood := hvg.self_of_nhds
    have hKs := contDiffAt_famK (𝒜.smooth i) hvgood hzt
    have r1 : readE φ (famJ (halfI s) v).J =ᶠ[𝓝 z] fun z => famK (halfI s) φ (v, z) := by
      filter_upwards [φ.open_target.mem_nhds hzt] with w hw using readE_famJ (𝒜.smooth i) hvgood hw
    have r2 : fderiv ℝ (readE φ (famJ (halfI s) v).J) z = famK' (halfI s) φ (v, z) := by
      rw [r1.fderiv_eq]
      exact ((hKs.differentiableAt (by simp)).hasFDerivAt.comp z (f := fun z : ℂ => (v, z))
        (hasFDerivAt_prodMk_right v z)).fderiv
    have r3 : readE φ X.j.J =ᶠ[𝓝 z] fun _ => mulI := by
      filter_upwards [φ.open_target.mem_nhds hzt] with w hw using readE_j hφ hw
    have eAv : readE φ Av.val z = (2⁻¹ : ℝ) • (fderiv ℝ f z + famK (halfI s) φ (v, z) *
        (fderiv ℝ f z * famK (halfI s) φ (v, z)) -
          famK (halfI s) φ (v, z) * famK' (halfI s) φ (v, z) (f z)) := by
      ext1 w
      have := isDbar_read hV.1 hAv (𝒜.smooth i) hzt w
      rw [r2, r1.self_of_nhds] at this
      change _ = (2⁻¹ : ℝ) • (_ : ℂ)
      rw [eq_inv_smul_iff₀ two_ne_zero]
      exact this
    have eA : readE φ A.val z = (2⁻¹ : ℝ) • (fderiv ℝ f z + mulI * (fderiv ℝ f z * mulI)) := by
      ext1 w
      have := isDbar_read hV.1 hA (𝒜.smooth i) hzt w
      rw [r3.fderiv_eq, r3.self_of_nhds, fderiv_const_apply] at this
      change _ = (2⁻¹ : ℝ) • (_ : ℂ)
      rw [eq_inv_smul_iff₀ two_ne_zero]
      refine this.trans ?_
      simp only [_root_.zero_apply, map_zero, sub_zero]
      rfl
    have eG : famG (halfI s) φ (v, z) e = readE φ
        (KSfield (famJ (halfI s)) (smoothJ_famJ hvg) e).val z - readE φ (s e).val z := by
      have a1 := readE_KSfield_famJ (𝒜.smooth i) hvg e hzt
      have a2 := readE_KSfield_famJ (𝒜.smooth i) hgood e hzt
      have a4 : readE φ (KSfield (famJ (halfI s)) (smoothJ_famJ hgood) e).val z =
          readE φ (s e).val z := by
        rw [readE, readE, KSfield_famJ_zero (halfI s) hgood, halfI_smul]
      rw [a1, ← a4, a2]
      rfl
    have e1 : readE φ (Av + KSfield (famJ (halfI s)) (smoothJ_famJ hvg) e).val z =
        readE φ Av.val z + readE φ (KSfield (famJ (halfI s)) (smoothJ_famJ hvg) e).val z :=
      DiscAtlas.readE_add _ _ _ _
    have e2 : remTerm (fun z => famK (halfI s) φ (v, z)) (fun z => famK' (halfI s) φ (v, z)) f
        (fderiv ℝ f) (fun z => famG (halfI s) φ (v, z) e) z =
        readE φ (Av + KSfield (famJ (halfI s)) (smoothJ_famJ hvg) e).val z -
          readE φ (A + s e).val z := by
      rw [e1, DiscAtlas.readE_add, eAv, eA, remTerm, eG]
      simp only [sub_mul, mul_sub, smul_add, smul_sub]
      abel
    rw [e2, piI_sub, piI_of_anti hφ _ hzt, DiscAtlas.readE_sub, readE_projForm hφ _ hzt, neg_sub]
  · have := mul_le_mul_of_nonneg_right hεD hb0
    linarith

/-- **`π` is injective** on the forms which are antilinear for `j(v)`, `v` small, with a bound. -/
theorem eventually_proj_bound : ∀ᶠ v in 𝓝 (0 : E), ∀ (B : Omega01 (famJ t v)) (b : ℝ),
    𝒜.BddE (projForm B.val B.smooth).val b → 𝒜.BddE B.val (2 * b) := by
  filter_upwards [eventually_close 𝒜 t (show (0 : ℝ) < 1 / 8 by norm_num), eventually_good 𝒜 t]
    with v hv hvg B b hB i z hz
  have hzt := 𝒜.mem_target (i := i) (hz.trans one_le_two)
  have h1 := hB i z hz
  rw [readE_projForm (𝒜.hol i) B.smooth hzt] at h1
  have h2 := (hv i).1.1 z (mem_closedBall_zero_iff.2 hz)
  have hK := readE_famJ (𝒜.smooth i) hvg hzt
  set K := famK t (𝒜.ψ i) (v, z)
  set β := readE (𝒜.ψ i) B.val z
  have h3 : β = K * (β * K) := by
    have hq := (𝒜.smooth i).dci_comp_dc ((𝒜.ψ i).map_target hzt)
    rw [← hK]
    simp only [β, readE]
    rw [← conj_mul hq, ← conj_mul hq]
    congr 2
    ext1 w
    change _ = (famJ t v).J _ (B.val _ ((famJ t v).J _ w))
    rw [B.anti, map_neg, J_J, neg_neg]
  have h4 : β = piI β + (2⁻¹ : ℝ) • ((K - mulI) * (β * K) + mulI * (β * (K - mulI))) := by
    have h5 : (K - mulI) * (β * K) + mulI * (β * (K - mulI)) = β - mulI * (β * mulI) := by
      rw [sub_mul, ← h3, mul_sub, mul_sub]; abel
    rw [h5, piI, ← smul_add, show β + mulI * (β * mulI) + (β - mulI * (β * mulI)) = (2 : ℝ) • β by
      rw [two_smul]; abel, smul_smul]
    norm_num
  have hKn : ‖K‖ ≤ 2 := by
    have := norm_add_le (K - mulI) mulI
    rw [sub_add_cancel] at this
    linarith [norm_mulI_le]
  have h6 : ‖(K - mulI) * (β * K)‖ ≤ 1 / 8 * (‖β‖ * 2) :=
    (norm_mul_le _ _).trans (mul_le_mul h2 ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left hKn (norm_nonneg _))) (norm_nonneg _) (by norm_num))
  have h7 : ‖mulI * (β * (K - mulI))‖ ≤ 1 * (‖β‖ * (1 / 8)) :=
    (norm_mul_le _ _).trans (mul_le_mul norm_mulI_le ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))) (norm_nonneg _) zero_le_one)
  have h8 : ‖β‖ ≤ ‖piI β‖ + 2⁻¹ * (‖(K - mulI) * (β * K)‖ + ‖mulI * (β * (K - mulI))‖) := by
    conv_lhs => rw [h4]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
  linarith [norm_nonneg β]

/-- The uniform norms of two atlases are comparable. -/
theorem DiscAtlas.exists_change {k k' : AlmostComplexStructure E2 X.S} {Z Z' : Set X.S}
    (𝒜 : DiscAtlas k Z) (ℬ : DiscAtlas k' Z') : ∃ C, 0 ≤ C ∧
      ∀ (A : X.S → E2 →L[ℝ] E2) (b : ℝ), 0 ≤ b → 𝒜.BddE A b → ℬ.BddE A (C * b) := by
  choose c hc0 _ hc using fun i => 𝒜.exists_bound (ℬ.smooth i) (isCompact_closedBall (0 : ℂ) 1)
    ((closedBall_subset_closedBall one_le_two).trans (ℬ.target i))
  exact ⟨∑ i, c i, Finset.sum_nonneg fun i _ => hc0 i, fun A b hb hA i z hz =>
    (hc i A b hA z (mem_closedBall_zero_iff.2 hz)).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ => hc0 i) (Finset.mem_univ i)) hb)⟩

lemma projForm_add {k : AlmostComplexStructure E2 X.S} (A B : Omega01 k) :
    projForm (A + B).val (A + B).smooth = projForm A.val A.smooth + projForm B.val B.smooth :=
  Omega01.ext fun x v => by
    change (2⁻¹ : ℝ) • ((A.val x v + B.val x v) + X.j.J x (A.val x (X.j.J x v) + B.val x (X.j.J x v))) =
      (2⁻¹ : ℝ) • (A.val x v + X.j.J x (A.val x (X.j.J x v))) +
        (2⁻¹ : ℝ) • (B.val x v + X.j.J x (B.val x (X.j.J x v)))
    rw [map_add, ← smul_add]; congr 1; abel

lemma projForm_zero (B : X.S → E2 →L[ℝ] E2) (hB : SmoothField B) (h : ∀ x, B x = 0) :
    projForm B hB = 0 := Omega01.ext fun x w => by
  change (2⁻¹ : ℝ) • (B x w + X.j.J x (B x (X.j.J x w))) = 0
  rw [h]
  simp

include 𝒜 in
/-- **`∂̄_v` is injective** on `Γ₀` for `v` near `0`, if `∂̄` is. -/
theorem eventually_injective (hker : ∀ V ∈ Gamma0 Z, IsDbar X.j V (0 : Omega01 X.j).val → V = 0)
    (hs : ∀ e, s e ∈ imDbar X.j Z → e = 0) : ∀ᶠ v in 𝓝 (0 : E), ∀ V ∈ Gamma0 Z,
      IsDbar (famJ (halfI s) v) V (0 : Omega01 (famJ (halfI s) v)).val → V = 0 := by
  obtain ⟨C, hC, hap⟩ := 𝒜.exists_apriori hker s.toAddMonoidHom
    (fun r e => (by
      change s (r • e) = (r : ℂ) • s e
      rw [← map_smul]; congr 1)) hs
  filter_upwards [eventually_step 𝒜 s hker hs] with v ⟨hv, hstep⟩ V hV hd
  obtain ⟨A, hA⟩ := exists_isDbar X.j hV.1
  obtain ⟨b, hb0, hb⟩ := 𝒜.exists_holE (A + s 0).smooth
  have hz : projForm (0 + KSfield (famJ (halfI s)) (smoothJ_famJ hv) 0).val (Omega01.smooth _) =
      0 := projForm_zero _ _ fun x => by
    rw [zero_add, KSfield_apply, map_zero]
  have hhalf : ∀ n : ℕ, 𝒜.HolE (A + s 0).val (b / 2 ^ n) := fun n => by
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      have := hstep _ hV A hA _ hd 0 _ ih
      rw [hz, sub_zero, div_div, ← pow_succ] at this
      exact this
  let _ := 𝒜.fieldNorm
  have hle : ∀ n : ℕ, ‖(⟨V, hV.1⟩ : DiscAtlas.fields X)‖ ≤ C * (b / 2 ^ n) := fun n =>
    (𝒜.fieldNorm_le (by positivity)).2 (hap _ hV A hA 0 _ (by positivity) (hhalf n).bddE).1
  have hlim : Tendsto (fun n : ℕ => C * (b / 2 ^ n)) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (C * b)
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    rw [one_div, inv_pow]; ring
  exact congrArg Subtype.val (norm_le_zero_iff.1 (ge_of_tendsto' hlim hle))

/-- **Openness**: the Kodaira differential of the family is bijective for `v` near `0`. -/
theorem eventually_bijective_ks (hZ : Z.Finite)
    (hker : ∀ V ∈ Gamma0 Z, IsDbar X.j V (0 : Omega01 X.j).val → V = 0)
    (hs : ∀ e, s e ∈ imDbar X.j Z → e = 0)
    (hs' : ∀ A : Omega01 X.j, ∃ e, A - s e ∈ imDbar X.j Z) :
    ∀ᶠ v in 𝓝 (0 : E), ∃ hv : ∀ᶠ v' in 𝓝 v, Good (halfI s) v',
      Bijective (ks (famJ (halfI s)) Z (smoothJ_famJ hv)) := by
  obtain ⟨𝒜⟩ := exists_discAtlas X.j hZ
  obtain ⟨C, hC, hap⟩ := 𝒜.exists_apriori hker s.toAddMonoidHom
    (fun r e => (by
      change s (r • e) = (r : ℂ) • s e
      rw [← map_smul]; congr 1)) hs
  filter_upwards [eventually_step 𝒜 s hker hs, eventually_proj_bound 𝒜 (t := halfI s),
    eventually_injective 𝒜 s hker hs] with v ⟨hv, hstep⟩ hproj hkerv
  refine ⟨hv, ?_, ?_⟩
  · -- injectivity
    refine (injective_iff_map_eq_zero (ks (famJ (halfI s)) Z (smoothJ_famJ hv))).2 fun e he => ?_
    obtain ⟨ξ, hξ, hd⟩ := H1.mk_eq_zero.1 he
    have hV : (fun x => (-1 : ℝ) • ξ x) ∈ Gamma0 Z :=
      ⟨hξ.1.smul _, fun x hx => by
        change (-1 : ℝ) • ξ x = 0
        rw [hξ.2 x hx, smul_zero]⟩
    obtain ⟨A, hA⟩ := exists_isDbar X.j hV.1
    obtain ⟨b, hb0, hb⟩ := 𝒜.exists_holE (A + s e).smooth
    have hz : projForm (((-1 : ℝ) : ℂ) • KSfield (famJ (halfI s)) (smoothJ_famJ hv) e +
        KSfield (famJ (halfI s)) (smoothJ_famJ hv) e).val (Omega01.smooth _) = 0 := by
      have h0 : ((-1 : ℝ) : ℂ) • KSfield (famJ (halfI s)) (smoothJ_famJ hv) e +
          KSfield (famJ (halfI s)) (smoothJ_famJ hv) e = 0 := by
        rw [ofReal_neg, ofReal_one, neg_one_smul, neg_add_cancel]
      refine Omega01.ext fun x w => ?_
      rw [h0]
      change (2⁻¹ : ℝ) • ((0 : E2) + X.j.J x 0) = 0
      rw [map_zero, add_zero, smul_zero]
    have hhalf : ∀ n : ℕ, 𝒜.HolE (A + s e).val (b / 2 ^ n) := fun n => by
      induction n with
      | zero => simpa using hb
      | succ n ih =>
        have := hstep _ hV A hA _ (isDbar_real_smul hξ.1 hd (-1)) e _ ih
        rw [hz, sub_zero, div_div, ← pow_succ] at this
        exact this
    have hle : ∀ n : ℕ, ‖e‖ ≤ C * (b / 2 ^ n) := fun n =>
      (hap _ hV A hA e _ (by positivity) (hhalf n).bddE).2
    have hlim : Tendsto (fun n : ℕ => C * (b / 2 ^ n)) atTop (𝓝 0) := by
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (C * b)
      rw [mul_zero] at h1
      refine h1.congr fun n => ?_
      rw [one_div, inv_pow]; ring
    exact norm_le_zero_iff.1 (ge_of_tendsto' hlim hle)
  · -- surjectivity
    set jv := famJ (halfI s) v
    set 𝓀 := ks (famJ (halfI s)) Z (smoothJ_famJ hv)
    obtain ⟨ℬ⟩ := exists_discAtlas jv hZ
    have hfin : FiniteDimensional ℂ (H1 jv Z) := ℬ.finiteDimensional_H1 hkerv
    obtain ⟨C', hC', hch⟩ := 𝒜.exists_change ℬ
    let _ := ℬ.formNorm
    let _ := ℬ.formNormedSpace
    have hcl : IsClosed (imDbar jv Z : Set (Omega01 jv)) := ℬ.isClosed_imDbar hkerv
    have hcl2 : IsClosed (LinearMap.range 𝓀 : Set (H1 jv Z)) :=
      Submodule.closed_of_finiteDimensional _
    intro y
    obtain ⟨B, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨b, hb0, hb⟩ := 𝒜.exists_holE (projForm B.val B.smooth).smooth
    -- the approximation
    have happ : ∀ n : ℕ, ∃ B' : Omega01 jv, H1.mk jv Z B' ∈ LinearMap.range 𝓀 ∧
        𝒜.HolE (projForm B.val B.smooth - projForm B'.val B'.smooth).val (b / 2 ^ n) := fun n => by
      induction n with
      | zero =>
        refine ⟨0, by rw [show H1.mk jv Z 0 = 0 from map_zero _]; exact Submodule.zero_mem _, ?_⟩
        have h0 : projForm (0 : Omega01 jv).val (0 : Omega01 jv).smooth = 0 :=
          Omega01.ext fun x w => by
            change (2⁻¹ : ℝ) • ((0 : E2) + X.j.J x 0) = 0
            rw [map_zero, add_zero, smul_zero]
        rw [h0, sub_zero]
        simpa using hb
      | succ n ih =>
        obtain ⟨B', hB', hh⟩ := ih
        set w := projForm B.val B.smooth - projForm B'.val B'.smooth with hw
        obtain ⟨e, V, hV, hVd⟩ := hs' w
        obtain ⟨Av, hAv⟩ := exists_isDbar jv hV.1
        have h1 := hstep V hV _ hVd Av hAv e (b / 2 ^ n) (by rw [sub_add_cancel]; exact hh)
        rw [sub_add_cancel, div_div, ← pow_succ] at h1
        refine ⟨B' + (Av + KSfield (famJ (halfI s)) (smoothJ_famJ hv) e), ?_, ?_⟩
        · have h2 : H1.mk jv Z (B' + (Av + KSfield (famJ (halfI s)) (smoothJ_famJ hv) e)) =
              H1.mk jv Z B' + (H1.mk jv Z Av + 𝓀 e) := by
            refine (map_add (imDbar jv Z).mkQ _ _).trans ?_
            exact congrArg _ (map_add (imDbar jv Z).mkQ _ _)
          have h3 : H1.mk jv Z Av = 0 := H1.mk_eq_zero.2 ⟨V, hV, hAv⟩
          rw [h2, h3, zero_add]
          exact Submodule.add_mem _ hB' (LinearMap.mem_range_self _ _)
        · rw [projForm_add, ← sub_sub]
          exact h1
    refine hcl2.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    have hlim : Tendsto (fun n : ℕ => C' * (2 * (b / 2 ^ n))) atTop (𝓝 0) := by
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (C' * 2 * b)
      rw [mul_zero] at h1
      refine h1.congr fun n => ?_
      rw [one_div, inv_pow]; ring
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    obtain ⟨B', hB', hh⟩ := happ n
    refine ⟨_, hB', ?_⟩
    have h1 : projForm (B - B').val (B - B').smooth =
        projForm B.val B.smooth - projForm B'.val B'.smooth := by
      rw [eq_sub_iff_add_eq, ← projForm_add]
      congr 1
      rw [sub_add_cancel]
    have h2 := hproj (B - B') _ (by rw [h1]; exact hh.bddE)
    have h3 := hch _ _ (by positivity) h2
    have h4 : ‖B - B'‖ ≤ C' * (2 * (b / 2 ^ n)) := (ℬ.formNorm_le (by positivity)).2 h3
    rw [dist_eq_norm]
    have h5 : (imDbar jv Z).mkQ B - H1.mk jv Z B' = H1.mk jv Z (B - B') :=
      (map_sub (imDbar jv Z).mkQ _ _).symm
    rw [h5]
    exact ((Submodule.Quotient.norm_mk_le _ _).trans h4).trans_lt hn

end Family

end GWMemoir.General
