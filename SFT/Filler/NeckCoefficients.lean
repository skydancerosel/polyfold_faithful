import SFT.Fredholm.LoopCoeff

/-!
# The coefficients of the linearization in a frame along the limits

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11 and §18.2–§18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4, for a node.

At an end the linearization along a map `w(s, t) = q(p, t) + r(s, t)` is `½ (∂_s k + J(p, w) ∂_t k + (D₂J(p, w) k) ∂_t w)`.  A frame `G(p, t)` along the limits `q(p, ·)` transforms
`J(p, q) ∂_t + D₂J(p, q)(·) ∂_t q` into `J₁(p) ∂_t + S_p(t)`.

* **`EndFrame`**: the data of one end, for parameters `p` in a set `K`; the coordinate `s → ∞` at both ends of a neck.
* `EndFrame.jj`, `EndFrame.nn`: the coefficients in the frame; **`EndFrame.frame_op`**: `G (½ (∂_s + 𝒥 ∂_t + S) η + N η)` is the linearization applied to `G η`.
* `EndFrame.uniSmooth_jj`, `EndFrame.uniSmooth_nn`: `𝒥 - J₁` and `N` have the bounds of the remainder `r`, uniformly in `p`; `EndFrame.exists_radius`: `𝒥² = -1` for small remainders.
* `EndFrame.Match`: the two ends of a neck with the twist `ϑ`.
* `gluR`: the glued remainder.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General SFT.Fredholm
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT.Filler

variable {P E F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {I : Type*} {w : I → ℝ × ℝ → ℝ}

/-! ## 1. Loops with parameters in a compact set -/

/-- **Smooth loops with parameters in a compact set** are bounded with all derivatives. -/
theorem uniSmooth_loop {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set P} (hK : IsCompact K) {g : P × ℝ → V} (hg : ContDiff ℝ ∞ g)
    (hp : ∀ p t, g (p, t + 1) = g (p, t)) {p : I → P} (h : ∀ i, p i ∈ K) : UniSmooth (fun _ _ => 1) fun i (x : ℝ × ℝ) => g (p i, x.2) := by
  refine ⟨fun i => hg.comp (contDiff_const.prodMk contDiff_snd), fun i s t => hp _ _, fun n => ?_⟩
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn ((hg.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)).continuousOn)
  refine ⟨C, fun i x => ?_⟩
  have hf : ContDiff ℝ ∞ fun x : ℝ × ℝ => g (p i, x.2) := hg.comp (contDiff_const.prodMk contDiff_snd)
  have e : iteratedFDeriv ℝ n (fun x : ℝ × ℝ => g (p i, x.2)) x = iteratedFDeriv ℝ n (fun x : ℝ × ℝ => g (p i, x.2)) (x.1, Int.fract x.2) := by
    have h2 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun x : ℝ × ℝ => g (p i, x.2)) n (0, (⌊x.2⌋ : ℝ)) (x.1, Int.fract x.2)
    have h3 : (fun z : ℝ × ℝ => g (p i, (z + (0, (⌊x.2⌋ : ℝ))).2)) = fun z => g (p i, z.2) := funext fun z => by
      have h4 : Function.Periodic (fun t => g (p i, t)) 1 := hp (p i)
      have h5 := h4.int_mul ⌊x.2⌋ z.2
      rw [mul_one] at h5; exact h5
    rw [h3] at h2
    rw [h2]; congr 1; ext <;> simp
  rw [e, mul_one]
  have e2 : (fun x : ℝ × ℝ => g (p i, x.2)) = (fun z => g ((p i, (0 : ℝ)) + z)) ∘ ⇑((ContinuousLinearMap.inr ℝ P ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
    funext z; simp
  have h6 : ContDiff ℝ ∞ fun z => g ((p i, (0 : ℝ)) + z) := hg.comp (contDiff_const.add contDiff_id)
  rw [e2, ContinuousLinearMap.iteratedFDeriv_comp_right _ h6 _ (by exact_mod_cast le_top), iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h7 : ‖(ContinuousLinearMap.inr ℝ P ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.inr_apply, one_mul]
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]; exact norm_snd_le z
  refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => h7)).trans ?_
  have := hC (p i, Int.fract x.2) ⟨h i, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  rwa [show (p i, (0 : ℝ)) + ((ContinuousLinearMap.inr ℝ P ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) (x.1, Int.fract x.2) = (p i, Int.fract x.2) by simp]

/-- Compositions of continuous linear maps. -/
lemma _root_.GWMemoir.General.UniSmooth.clmComp {V W X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ X]
    {w' : I → ℝ × ℝ → ℝ} {A : I → ℝ × ℝ → W →L[ℝ] X} {B : I → ℝ × ℝ → V →L[ℝ] W} (hA : UniSmooth w A) (hB : UniSmooth w' B) (hw : ∀ i x, 0 ≤ w i x) (hw' : ∀ i x, 0 ≤ w' i x) :
    UniSmooth (fun i x => w i x * w' i x) fun i x => (A i x).comp (B i x) :=
  hA.bilin hB hw hw' (ContinuousLinearMap.compL ℝ V W X)

/-! ## 2. The data of an end -/

variable (P E F) in
/-- **The data of an end**: the endomorphisms `J(p, z)`, the limits `q(p, t)` and a frame `G(p, t)` along them, with inverses `L(p, t)`, for the parameters `p` in the set `K`. -/
structure EndFrame (K : Set P) (J₀ : E →L[ℝ] E) where
  /-- the endomorphisms -/
  J : P × F → F →L[ℝ] F
  /-- the limits -/
  q : P × ℝ → F
  /-- the frame -/
  G : P × ℝ → E →L[ℝ] F
  /-- the inverse of the frame -/
  L : P × ℝ → F →L[ℝ] E
  /-- the complex structure in the frame -/
  J₁ : P → E →L[ℝ] E
  /-- the term of order zero in the frame -/
  S : P → ℝ → E →L[ℝ] E
  smooth_J : ContDiff ℝ ∞ J
  smooth_q : ContDiff ℝ ∞ q
  smooth_G : ContDiff ℝ ∞ G
  smooth_L : ContDiff ℝ ∞ L
  per_q : ∀ p t, q (p, t + 1) = q (p, t)
  per_G : ∀ p t, G (p, t + 1) = G (p, t)
  per_L : ∀ p t, L (p, t + 1) = L (p, t)
  L_G : ∀ p ∈ K, ∀ t u, L (p, t) (G (p, t) u) = u
  G_L : ∀ p ∈ K, ∀ t u, G (p, t) (L (p, t) u) = u
  J_eq : ∀ p ∈ K, ∀ t u, J (p, q (p, t)) (G (p, t) u) = G (p, t) (J₁ p u)
  S_eq : ∀ p ∈ K, ∀ t u, J (p, q (p, t)) (fderiv ℝ G (p, t) (0, 1) u) + fderiv ℝ J (p, q (p, t)) (0, G (p, t) u) (fderiv ℝ q (p, t) (0, 1)) = G (p, t) (S p t u)
  /-- the radius of the ball in which `J² = -1` -/
  ε : ℝ
  ε_pos : 0 < ε
  sq : ∀ p ∈ K, ∀ t z, ‖z‖ < ε → ∀ u, J (p, q (p, t) + z) (J (p, q (p, t) + z) u) = -u
  close : ∀ p ∈ K, ‖(J₁ p - J₀).comp J₀‖ ≤ 1 / 2

namespace EndFrame

variable {K : Set P} {J₀ : E →L[ℝ] E} (A A' : EndFrame P E F K J₀)

/-- `D₂J(z)`, as a map `w' ↦ (k ↦ (D₂J(z) k) w')`. -/
def dJ (z : P × F) : F →L[ℝ] F →L[ℝ] F := ((fderiv ℝ A.J z).comp (ContinuousLinearMap.inr ℝ P F)).flip

lemma dJ_apply (z : P × F) (w' k : F) : A.dJ z w' k = fderiv ℝ A.J z (0, k) w' := rfl

lemma contDiff_dJ : ContDiff ℝ ∞ A.dJ := by
  have h1 : ContDiff ℝ ∞ fun z => (fderiv ℝ A.J z).comp (ContinuousLinearMap.inr ℝ P F) := (A.smooth_J.fderiv_right (m := ∞) le_rfl).clm_comp contDiff_const
  exact (ContinuousLinearMap.flipₗᵢ ℝ F F F).contDiff.comp h1

/-- `∂_t G`. -/
def Gt (y : P × ℝ) : E →L[ℝ] F := fderiv ℝ A.G y (0, 1)
/-- `∂_t q`. -/
def qt (y : P × ℝ) : F := fderiv ℝ A.q y (0, 1)

lemma contDiff_Gt : ContDiff ℝ ∞ A.Gt := (A.smooth_G.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
lemma contDiff_qt : ContDiff ℝ ∞ A.qt := (A.smooth_q.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

lemma hasFDerivAt_loop {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : P × ℝ → V} (hg : ContDiff ℝ ∞ g) (p : P) (x : ℝ × ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ => g (p, x.2)) ((fderiv ℝ g (p, x.2)).comp ((ContinuousLinearMap.inr ℝ P ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) x := by
  have h2 : HasFDerivAt (fun x : ℝ × ℝ => (p, x.2)) ((ContinuousLinearMap.inr ℝ P ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
    have := (hasFDerivAt_const (𝕜 := ℝ) p x).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x))
    refine this.congr_fderiv ?_
    ext <;> simp
  exact ((hg.differentiable (by simp)) (p, x.2)).hasFDerivAt.comp x h2

lemma fderiv_periodic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : P × ℝ → V} (hp : ∀ p t, g (p, t + 1) = g (p, t)) (p : P) (t : ℝ) (v : P × ℝ) :
    fderiv ℝ g (p, t + 1) v = fderiv ℝ g (p, t) v := by
  have h1 : (fun y => g (y + (0, 1))) = g := funext fun y => by rw [show y + (0, 1) = (y.1, y.2 + 1) from Prod.ext (add_zero _) rfl, hp]
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := g) (x := (p, t)) (0, 1)
  rw [h1] at h2
  rw [h2]; congr 2; simp

/-- The map `q(p, t) + r(s, t)`. -/
def mp (p : P) (r : ℝ × ℝ → F) (x : ℝ × ℝ) : F := A.q (p, x.2) + r x

/-- **The complex structure in the frame**, along `q + r`. -/
def jj (p : P) (r : ℝ × ℝ → F) (x : ℝ × ℝ) : E →L[ℝ] E := (A.L (p, x.2)).comp ((A.J (p, A.mp p r x)).comp (A.G (p, x.2)))

/-- **The term of order zero in the frame**, along `q + r`, without `½ S`. -/
def nn (p : P) (r : ℝ × ℝ → F) (x : ℝ × ℝ) : E →L[ℝ] E :=
  (1 / 2 : ℝ) • ((A.L (p, x.2)).comp ((A.J (p, A.mp p r x)).comp (A.Gt (p, x.2)) + (A.dJ (p, A.mp p r x) (A.qt (p, x.2) + fderiv ℝ r x (0, 1))).comp (A.G (p, x.2))) - A.S p x.2)

/-- **The linearization along `q + r`**, applied to `k`. -/
def lin (p : P) (r k : ℝ × ℝ → F) (x : ℝ × ℝ) : F :=
  (1 / 2 : ℝ) • (fderiv ℝ k x (1, 0) + A.J (p, A.mp p r x) (fderiv ℝ k x (0, 1)) + fderiv ℝ A.J (p, A.mp p r x) (0, k x) (A.qt (p, x.2) + fderiv ℝ r x (0, 1)))

/-- **The linearization in the frame.** -/
theorem frame_op {p : P} (hp : p ∈ K) (r : ℝ × ℝ → F) {η : ℝ × ℝ → E} {x : ℝ × ℝ} (hη : DifferentiableAt ℝ η x) :
    A.G (p, x.2) ((1 / 2 : ℝ) • (fderiv ℝ η x (1, 0) + A.jj p r x (fderiv ℝ η x (0, 1))) + A.nn p r x (η x) + (1 / 2 : ℝ) • A.S p x.2 (η x)) =
      A.lin p r (fun y => A.G (p, y.2) (η y)) x := by
  have h1 := (hasFDerivAt_loop A.smooth_G p x).clm_apply hη.hasFDerivAt
  have e : ∀ v, fderiv ℝ (fun y => A.G (p, y.2) (η y)) x v = A.G (p, x.2) (fderiv ℝ η x v) + v.2 • A.Gt (p, x.2) (η x) := fun v => by
    rw [h1.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.inr_apply]
    rw [show ((0 : P), v.2) = v.2 • ((0 : P), (1 : ℝ)) by simp, map_smul]; rfl
  rw [lin, e, e, jj, nn]
  simp only [map_add, map_smul, map_sub, smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply, A.G_L p hp, dJ_apply, one_smul, zero_smul, add_zero]
  module

/-! ## 3. Uniform bounds -/

section Uniform

variable (hK : IsCompact K) {p : I → P} (hp : ∀ i, p i ∈ K) {r : I → ℝ × ℝ → F} (hw : ∀ i x, 0 ≤ w i x) (hw2 : ∀ i x, w i x ≤ 2) (hr : UniSmooth w r)

include hK hp in
lemma uniSmooth_pt : UniSmooth (fun _ _ => 1) fun i (_ : ℝ × ℝ) => p i := by
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  exact .const fun i => hC _ (hp i)

include hK hp hw hw2 hr in
lemma uniSmooth_args : UniSmooth (fun _ _ => 1) (fun i x => (p i, A.mp (p i) (r i) x)) ∧ UniSmooth (fun _ _ => 1) (fun i (x : ℝ × ℝ) => (p i, A.q (p i, x.2))) ∧
    UniSmooth w fun i x => (p i, A.mp (p i) (r i) x) - (p i, A.q (p i, x.2)) := by
  have h1 := uniSmooth_loop hK A.smooth_q A.per_q hp
  have h2 := uniSmooth_pt hK hp
  have h3 : UniSmooth (fun (_ : I) _ => 1) r := hr.mono hw (K := 2) fun i x => by rw [mul_one]; exact hw2 i x
  have g1 := (h2.clm (ContinuousLinearMap.inl ℝ P F)).add (h1.clm (ContinuousLinearMap.inr ℝ P F))
  have g2 := g1.add (h3.clm (ContinuousLinearMap.inr ℝ P F))
  refine ⟨?_, ?_, ?_⟩
  · refine cast (congrArg _ (funext fun i => funext fun x => ?_)) g2
    simp [mp]
  · refine cast (congrArg _ (funext fun i => funext fun x => ?_)) g1
    simp
  · refine cast (congrArg _ (funext fun i => funext fun x => ?_)) (hr.clm (ContinuousLinearMap.inr ℝ P F))
    simp [mp]

include hK hp hw hw2 hr

/-- **`𝒥 - J₁` is bounded by the remainder.** -/
theorem uniSmooth_jj : UniSmooth w fun i x => A.jj (p i) (r i) x - A.J₁ (p i) := by
  obtain ⟨h1, h2, h3⟩ := A.uniSmooth_args hK hp hw hw2 hr
  have h4 := h1.comp_sub h2 hw h3 A.smooth_J
  have hG := uniSmooth_loop hK A.smooth_G A.per_G hp
  have hL := uniSmooth_loop hK A.smooth_L A.per_L hp
  have h5 := hL.clmComp (h4.clmComp hG hw fun _ _ => zero_le_one) (fun _ _ => zero_le_one) fun i x => mul_nonneg (hw i x) zero_le_one
  simp only [one_mul, mul_one] at h5
  refine cast (congrArg _ (funext fun i => funext fun x => ContinuousLinearMap.ext fun u => ?_)) h5
  simp only [jj, sub_apply, ContinuousLinearMap.comp_apply, map_sub, A.J_eq _ (hp i), A.L_G _ (hp i)]

/-- **The term of order zero is bounded by the remainder.** -/
theorem uniSmooth_nn : UniSmooth w fun i x => A.nn (p i) (r i) x := by
  obtain ⟨h1, h2, h3⟩ := A.uniSmooth_args hK hp hw hw2 hr
  have h4 := h1.comp_sub h2 hw h3 A.smooth_J
  have h4' := h1.comp_sub h2 hw h3 A.contDiff_dJ
  have hG := uniSmooth_loop hK A.smooth_G A.per_G hp
  have hGt := uniSmooth_loop hK A.contDiff_Gt (fun p t => fderiv_periodic A.per_G p t _) hp
  have hqt := uniSmooth_loop hK A.contDiff_qt (fun p t => fderiv_periodic A.per_q p t _) hp
  have hL := uniSmooth_loop hK A.smooth_L A.per_L hp
  have hrt := hr.fderiv (0, 1)
  have hrt1 : UniSmooth (fun (_ : I) _ => 1) fun i x => fderiv ℝ (r i) x (0, 1) := hrt.mono hw (K := 2) fun i x => by rw [mul_one]; exact hw2 i x
  have hw1 : ∀ (i : I) (x : ℝ × ℝ), (0 : ℝ) ≤ 1 := fun _ _ => zero_le_one
  have t1 := h4.clmComp hGt hw hw1
  have t2 := (h4'.bilin (hqt.add hrt1) hw hw1 (ContinuousLinearMap.id ℝ (F →L[ℝ] F →L[ℝ] F))).clmComp hG (fun i x => mul_nonneg (hw i x) zero_le_one) hw1
  have t3 := ((h2.comp A.contDiff_dJ).bilin hrt hw1 hw (ContinuousLinearMap.id ℝ (F →L[ℝ] F →L[ℝ] F))).clmComp hG (fun i x => mul_nonneg zero_le_one (hw i x)) hw1
  simp only [one_mul, mul_one] at t1 t2 t3
  have t4 := hL.clmComp ((t1.add t2).add t3) hw1 hw
  simp only [one_mul] at t4
  refine cast (congrArg _ (funext fun i => funext fun x => ContinuousLinearMap.ext fun u => ?_)) (t4.clm ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (E →L[ℝ] E)))
  have e : A.S (p i) x.2 u = A.L (p i, x.2) (A.J (p i, A.q (p i, x.2)) (A.Gt (p i, x.2) u) + A.dJ (p i, A.q (p i, x.2)) (A.qt (p i, x.2)) (A.G (p i, x.2) u)) := by
    rw [dJ_apply, Gt, qt, A.S_eq _ (hp i), A.L_G _ (hp i)]
  simp only [nn, smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, e, map_add, map_sub]
  module

end Uniform

/-- **For small remainders** `𝒥² = -1`, and `𝒥` is close to `J₀`. -/
theorem exists_radius (hK : IsCompact K) : ∃ ε > 0, ∀ p ∈ K, ∀ (r : ℝ × ℝ → F) x, ‖r x‖ ≤ ε → (∀ u, A.jj p r x (A.jj p r x u) = -u) ∧ ‖(A.jj p r x - J₀).comp J₀‖ ≤ 1 := by
  -- uniform continuity on a compact set
  let Φ : P × ℝ × F → E →L[ℝ] E := fun y => ((A.L (y.1, y.2.1)).comp ((A.J (y.1, A.q (y.1, y.2.1) + y.2.2)).comp (A.G (y.1, y.2.1))) - A.J₁ y.1).comp J₀
  let Ψ : P × ℝ × F → E →L[ℝ] E := fun y => ((A.L (y.1, y.2.1)).comp ((A.J (y.1, A.q (y.1, y.2.1) + y.2.2) - A.J (y.1, A.q (y.1, y.2.1))).comp (A.G (y.1, y.2.1)))).comp J₀
  have hpt : Continuous fun y : P × ℝ × F => (y.1, y.2.1) := by fun_prop
  have hz : Continuous fun y : P × ℝ × F => y.2.2 := by fun_prop
  have hq := A.smooth_q.continuous.comp hpt
  have hΨ : Continuous Ψ := ((A.smooth_L.continuous.comp hpt).clm_comp
    (((A.smooth_J.continuous.comp (continuous_fst.prodMk (hq.add hz))).sub (A.smooth_J.continuous.comp (continuous_fst.prodMk hq))).clm_comp (A.smooth_G.continuous.comp hpt))).clm_comp
    continuous_const
  have hO : IsOpen {y : P × ℝ × F | ‖Ψ y‖ < 1 / 2} := isOpen_lt hΨ.norm continuous_const
  have hsub : (K ×ˢ Icc (0 : ℝ) 1) ×ˢ ({0} : Set F) ⊆ (fun y : (P × ℝ) × F => (y.1.1, y.1.2, y.2)) ⁻¹' {y : P × ℝ × F | ‖Ψ y‖ < 1 / 2} := by
    rintro ⟨⟨p, t⟩, z⟩ ⟨-, rfl⟩
    simp [Ψ]
  obtain ⟨u, v, -, hv, hu', hv', huv⟩ := generalized_tube_lemma (hK.prod isCompact_Icc) (isCompact_singleton (x := (0 : F))) (hO.preimage (by fun_prop)) hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv' rfl)
  refine ⟨min (ε / 2) (A.ε / 2), lt_min (half_pos hε) (half_pos A.ε_pos), fun p hp r x hx => ⟨fun u => ?_, ?_⟩⟩
  · have h1 : ‖r x‖ < A.ε := hx.trans_lt ((min_le_right _ _).trans_lt (half_lt_self A.ε_pos))
    simp only [jj, ContinuousLinearMap.comp_apply, A.G_L p hp, mp, A.sq p hp _ _ h1, map_neg, A.L_G p hp]
  · have h1 : r x ∈ v := hball (mem_ball_zero_iff.2 (hx.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))))
    -- reduce `t` to `[0, 1)`
    have hf : ∀ {V : Type} (g : P × ℝ → V), (∀ p t, g (p, t + 1) = g (p, t)) → g (p, x.2) = g (p, Int.fract x.2) := fun g hg => by
      have h4 : Function.Periodic (fun t => g (p, t)) 1 := hg p
      have h5 := h4.sub_zsmul_eq ⌊x.2⌋ (x := x.2)
      rw [zsmul_eq_mul, mul_one] at h5
      exact h5.symm
    have h2 : ‖Ψ (p, Int.fract x.2, r x)‖ < 1 / 2 := @huv ((p, Int.fract x.2), r x) ⟨hu' ⟨hp, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, h1⟩
    have h3 : (A.jj p r x - J₀).comp J₀ = Ψ (p, Int.fract x.2, r x) + (A.J₁ p - J₀).comp J₀ := by
      ext u
      simp only [Ψ, jj, mp, ← hf A.L A.per_L, ← hf A.G A.per_G, ← hf A.q A.per_q, add_apply, sub_apply, ContinuousLinearMap.comp_apply, map_sub, A.J_eq p hp, A.L_G p hp]
      abel
    rw [h3]
    exact (norm_add_le _ _).trans (by linarith [A.close p hp])

/-! ## 4. The two ends of a neck -/

/-- **The two ends of a neck match** for the parameter `p` and the twist `ϑ`: `t'' = ϑ - t`. -/
structure Match (p : P) (ϑ : ℝ) : Prop where
  J_eq : ∀ z, A'.J (p, z) = A.J (p, z)
  q_eq : ∀ t, A'.q (p, ϑ - t) = A.q (p, t)
  G_eq : ∀ t, A'.G (p, ϑ - t) = A.G (p, t)
  L_eq : ∀ t, A'.L (p, ϑ - t) = A.L (p, t)
  S_eq : ∀ t, A'.S p (ϑ - t) = -A.S p t

variable {A A'}

lemma Match.symm {p : P} {ϑ : ℝ} (h : A.Match A' p ϑ) : A'.Match A p ϑ where
  J_eq z := (h.J_eq z).symm
  q_eq t := by rw [← h.q_eq, sub_sub_cancel]
  G_eq t := by rw [← h.G_eq, sub_sub_cancel]
  L_eq t := by rw [← h.L_eq, sub_sub_cancel]
  S_eq t := by rw [← neg_eq_iff_eq_neg, ← h.S_eq, sub_sub_cancel]

lemma fderiv_refl_loop {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g g' : P × ℝ → V} (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g') {p : P} {ϑ : ℝ}
    (h : ∀ t, g' (p, ϑ - t) = g (p, t)) (t : ℝ) : fderiv ℝ g' (p, ϑ - t) (0, 1) = -fderiv ℝ g (p, t) (0, 1) := by
  have k : ∀ {f : P × ℝ → V}, ContDiff ℝ ∞ f → ∀ t, HasDerivAt (fun t => f (p, t)) (fderiv ℝ f (p, t) (0, 1)) t := fun hf t =>
    ((hf.differentiable (by simp)) (p, t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t p).prodMk (hasDerivAt_id t))
  have h1 := (k hg' (ϑ - t)).scomp t ((hasDerivAt_id t).const_sub ϑ)
  have h2 : ((fun t => g' (p, t)) ∘ fun t => ϑ - t) = fun t => g (p, t) := funext h
  have h3 : HasDerivAt (fun t => g (p, t)) (-1 • fderiv ℝ g' (p, ϑ - t) (0, 1)) t := by rw [← h2]; simpa using h1
  rw [← h3.unique (k hg t)]; simp

variable {p : P} {ϑ : ℝ} (hM : A.Match A' p ϑ) {r r' : ℝ × ℝ → F} {R : ℝ} (hr : ∀ x, r' ((R, ϑ) - x) = r x)
include hM hr

lemma Match.mp_eq (x : ℝ × ℝ) : A'.mp p r' ((R, ϑ) - x) = A.mp p r x := by
  rw [mp, mp, hr]; exact congrArg (· + _) (hM.q_eq x.2)

/-- The complex structures of the two ends. -/
theorem Match.jj_eq (x : ℝ × ℝ) : A'.jj p r' ((R, ϑ) - x) = A.jj p r x := by
  rw [jj, jj, hM.mp_eq hr, hM.J_eq]
  change (A'.L (p, ϑ - x.2)).comp (_ ∘L A'.G (p, ϑ - x.2)) = _
  rw [hM.L_eq, hM.G_eq]

/-- The terms of order zero of the two ends. -/
theorem Match.nn_eq (hd : Differentiable ℝ r') (x : ℝ × ℝ) : A'.nn p r' ((R, ϑ) - x) = -A.nn p r x := by
  have e1 : fderiv ℝ r x (0, 1) = -fderiv ℝ r' ((R, ϑ) - x) (0, 1) := by
    have e0 : r = fun x => r' ((R, ϑ) - x) := funext fun x => (hr x).symm
    have h1 := (hd ((R, ϑ) - x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_sub (R, ϑ))
    rw [show fderiv ℝ r x = _ from (congrArg (fun f => fderiv ℝ f x) e0).trans h1.fderiv]
    simp
  have e2 : ∀ z, A'.dJ (p, z) = A.dJ (p, z) := fun z => by
    have h1 : ∀ B : EndFrame P E F K J₀, (fderiv ℝ B.J (p, z)).comp (ContinuousLinearMap.inr ℝ P F) = fderiv ℝ (fun z => B.J (p, z)) z := fun B =>
      (((B.smooth_J.differentiable (by simp)) (p, z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right p z)).fderiv.symm
    rw [dJ, dJ, h1, h1, show (fun z => A'.J (p, z)) = fun z => A.J (p, z) from funext hM.J_eq]
  have e3 : A'.Gt (p, ϑ - x.2) = -A.Gt (p, x.2) := fderiv_refl_loop A.smooth_G A'.smooth_G hM.G_eq x.2
  have e4 : A'.qt (p, ϑ - x.2) = -A.qt (p, x.2) := fderiv_refl_loop A.smooth_q A'.smooth_q hM.q_eq x.2
  rw [nn, nn, hM.mp_eq hr, hM.J_eq, e2]
  change (1 / 2 : ℝ) • ((A'.L (p, ϑ - x.2)).comp (_ ∘L A'.Gt (p, ϑ - x.2) + (A.dJ _ (A'.qt (p, ϑ - x.2) + _)).comp (A'.G (p, ϑ - x.2))) - A'.S p (ϑ - x.2)) = _
  rw [hM.L_eq, hM.G_eq, e3, e4, hM.S_eq, show fderiv ℝ r' ((R, ϑ) - x) (0, 1) = -fderiv ℝ r x (0, 1) by rw [e1, neg_neg]]
  ext u
  simp only [smul_apply, sub_apply, add_apply, neg_apply, ContinuousLinearMap.comp_apply, map_add, map_neg]
  module

end EndFrame

/-! ## 5. The glued remainder -/

section Glue

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {r : Bool → ℝ × ℝ → F}

variable (β r) in
/-- **The glued remainder** `β(s - R/2) r_b(s, t) + (1 - β(s - R/2)) r_{b'}(R - s, ϑ - t)`, for the two ends `b`, `b'`. -/
def gluR (R ϑ : ℝ) (b : Bool) (x : ℝ × ℝ) : F := β (x.1 - R / 2) • r b x + (1 - β (x.1 - R / 2)) • r (!b) ((R, ϑ) - x)

include hβ

lemma gluR_refl (R ϑ : ℝ) (b : Bool) (x : ℝ × ℝ) : gluR β r R ϑ (!b) ((R, ϑ) - x) = gluR β r R ϑ b x := by
  have e : β ((R - x.1) - R / 2) = 1 - β (x.1 - R / 2) := by
    have h := hβ.symm (x.1 - R / 2)
    rw [show R - x.1 - R / 2 = -(x.1 - R / 2) by ring]
    linarith
  rw [gluR, gluR, Bool.not_not, sub_sub_cancel]
  simp only [Prod.fst_sub, e]
  rw [sub_sub_cancel, add_comm]

lemma norm_gluR_le {ε : ℝ} (h : ∀ b x, ‖r b x‖ ≤ ε) (R ϑ : ℝ) (b : Bool) (x : ℝ × ℝ) : ‖gluR β r R ϑ b x‖ ≤ ε := by
  obtain ⟨h0, h1⟩ := hβ.mem (x.1 - R / 2)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (sub_nonneg.2 h1)]
  nlinarith [mul_le_mul_of_nonneg_left (h b x) h0, mul_le_mul_of_nonneg_left (h (!b) ((R, ϑ) - x)) (sub_nonneg.2 h1)]

/-- **The glued remainders** are bounded by `e^{-ρ s} + e^{-ρ (R - s)}`, uniformly in the parameters. -/
theorem uniSmooth_gluR {ρ : ℝ} (hr : UniSmooth (fun _ x => wt (-ρ) x) r) (R ϑ : I → ℝ) (b : I → Bool) :
    UniSmooth (neckWt ρ R) fun i => gluR β r (R i) (ϑ i) (b i) := by
  have hb : UniSmooth (fun (_ : I) _ => 1) fun i (x : ℝ × ℝ) => β (x.1 - R i / 2) := by
    refine (uniSmooth_cut hβ.smooth isClosed_univ (fun s hs => absurd (mem_univ s) hs) (a₁ := -1) (a₂ := 1)
      (c₁ := 1) (c₂ := 0) (fun s hs => hβ.one_of_le s hs) (fun s hs => hβ.zero_of_ge hs)
      _).mono (fun _ _ => indicator_one_nonneg _ _) (K := 1) fun i x => by simp
  have hb' : UniSmooth (fun (_ : I) _ => 1) fun i (x : ℝ × ℝ) => 1 - β (x.1 - R i / 2) :=
    (UniSmooth.const (c := fun _ => (1 : ℝ)) (C := 1) fun _ => by simp).sub hb
  have h1 := hb.bilin (hr.reindex b) (fun _ _ => zero_le_one) (fun _ x => (wt_pos _ x).le) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)
  have h2 := hb'.bilin ((hr.reindex fun i => !b i).comp_affine (ε := -1) (Or.inr rfl) fun i => (R i, ϑ i)) (fun _ _ => zero_le_one)
    (fun _ x => (wt_pos _ _).le) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)
  simp only [one_mul] at h1 h2
  have k1 := h1.mono (fun _ x => (wt_pos _ x).le) (K := 1) (w' := neckWt ρ R) fun q x => by
    rw [one_mul]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  have k2 := h2.mono (fun _ x => (wt_pos _ _).le) (K := 1) (w' := neckWt ρ R) fun q x => by
    rw [one_mul]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (wt_pos _ x).le)
    simp [wt, sub_eq_add_neg]
  have := k1.add k2
  refine cast (congrArg _ (funext fun i => funext fun x => ?_)) this
  simp only [gluR, ContinuousLinearMap.lsmul_apply, neg_smul, _root_.one_smul, ← sub_eq_add_neg]

end Glue

end SFT.Filler
