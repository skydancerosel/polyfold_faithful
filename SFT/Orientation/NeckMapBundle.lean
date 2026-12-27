import SFT.Orientation.NeckSurfGlue
import SFT.Building.MapBundle
import SFT.Building.StraightenEnd
import SFT.Orbit.StraightenVary

/-!
# Frames on the necks of a glued map

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §8.2, §10.1 and Lecture 11.1; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4 and §4.5.

Let `X'` be obtained from `X` by gluing at pairs of punctures. The bundle over `X'` agrees with the one over `X` outside the middle of the necks. In the middle a frame is obtained from the two frames at the punctures by interpolation, if both are near the same loop of frames.

* `cxAvg`: the complex linear part of a map, with values in the fibre; `exists_inv_cxAvg`: near a complex linear isomorphism onto the fibre it is one.
* **`NeckGlue.exists_neckBdl`**: the frames on the necks, for all bundles.
* **`NeckGlue.exists_neckBdl_map`**: the bundles `(a, u)^* T(ℝ × Q)` and the zero order terms of the linearized Cauchy–Riemann operators, for a map `(a', u')` on `X'` which is `(a + c, u)` outside the middle of the necks, `c` locally constant.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm

noncomputable section

namespace SFT.Orientation

/-! ## 1. The complex linear part of a map -/

section Algebra

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The complex linear part of `M`**, with values in the image of `p`. -/
def cxAvg (p k : F →L[ℝ] F) (j : V →L[ℝ] V) (M : V →L[ℝ] F) : V →L[ℝ] F := (1 / 2 : ℝ) • (p ∘L M - k ∘L M ∘L j)

variable {p k : F →L[ℝ] F} {j : V →L[ℝ] V} {M : V →L[ℝ] F}

lemma cxAvg_apply (v : V) : cxAvg p k j M v = (1 / 2 : ℝ) • (p (M v) - k (M (j v))) := rfl

lemma proj_cxAvg (hp : ∀ v, p (p v) = p v) (pk : ∀ v, p (k v) = k v) (v : V) : p (cxAvg p k j M v) = cxAvg p k j M v := by
  simp only [cxAvg_apply, map_smul, map_sub, hp, pk]

lemma cplx_cxAvg (hk : ∀ v, k (k v) = -p v) (kp : ∀ v, k (p v) = k v) (hj : ∀ v, j (j v) = -v) (v : V) : k (cxAvg p k j M v) = cxAvg p k j M (j v) := by
  simp only [cxAvg_apply, map_smul, map_sub, hk, kp, hj, map_neg]
  congr 1; abel

lemma cxAvg_eq (h1 : ∀ v, p (M v) = M v) (h2 : ∀ v, k (M v) = M (j v)) (hj : ∀ v, j (j v) = -v) : cxAvg p k j M = M := by
  ext v
  rw [cxAvg_apply, h1, h2, hj, map_neg, sub_neg_eq_add, ← two_smul ℝ (M v), smul_smul]; norm_num

variable {G : V →L[ℝ] F} {L : F →L[ℝ] V} {C ε : ℝ}

/-- **The complex linear part of a map near `G`**, if `p` and `k` are near `G L` and `G j L`. -/
theorem norm_cxAvg_sub_le (hC : 1 ≤ C) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hG : ‖G‖ ≤ C) (hL : ‖L‖ ≤ C) (hj1 : ‖j‖ ≤ 1) (hj : ∀ v, j (j v) = -v) (LG : ∀ v, L (G v) = v)
    (hM : ‖M - G‖ ≤ ε) (hp : ‖p - G ∘L L‖ ≤ ε) (hk : ‖k - G ∘L (j ∘L L)‖ ≤ ε) : ‖cxAvg p k j M - G‖ ≤ 3 * C ^ 2 * ε := by
  have h0 : 0 ≤ C := by linarith
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hjL : ‖j ∘L L‖ ≤ C := (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul hj1 hL (norm_nonneg _) zero_le_one).trans (one_mul C).le)
  have np : ‖p‖ ≤ 2 * C ^ 2 := by
    have h1 : ‖p‖ ≤ ‖p - G ∘L L‖ + ‖G ∘L L‖ := by simpa using norm_add_le (p - G ∘L L) (G ∘L L)
    have h2 : ‖G ∘L L‖ ≤ C * C := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hG hL (norm_nonneg _) h0)
    nlinarith
  have nk : ‖k‖ ≤ 2 * C ^ 2 := by
    have h1 : ‖k‖ ≤ ‖k - G ∘L (j ∘L L)‖ + ‖G ∘L (j ∘L L)‖ := by simpa using norm_add_le (k - G ∘L (j ∘L L)) (G ∘L (j ∘L L))
    have h2 : ‖G ∘L (j ∘L L)‖ ≤ C * C := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hG hjL (norm_nonneg _) h0)
    nlinarith
  have e : cxAvg p k j M - G = (1 / 2 : ℝ) • ((p ∘L (M - G) + (p - G ∘L L) ∘L G) - ((k ∘L (M - G)) ∘L j + ((k - G ∘L (j ∘L L)) ∘L G) ∘L j)) := by
    ext v
    simp only [cxAvg, _root_.sub_apply, _root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply, map_sub, LG, hj, map_neg]
    module
  have b1 : ‖p ∘L (M - G)‖ ≤ 2 * C ^ 2 * ε := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul np hM (norm_nonneg _) (by positivity))
  have b2 : ‖(p - G ∘L L) ∘L G‖ ≤ ε * C := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hp hG (norm_nonneg _) hε)
  have bj : ∀ T : V →L[ℝ] F, ‖T ∘L j‖ ≤ ‖T‖ := fun T => (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hj1)
  have b3 : ‖(k ∘L (M - G)) ∘L j‖ ≤ 2 * C ^ 2 * ε := (bj _).trans ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul nk hM (norm_nonneg _) (by positivity)))
  have b4 : ‖((k - G ∘L (j ∘L L)) ∘L G) ∘L j‖ ≤ ε * C := (bj _).trans ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hk hG (norm_nonneg _) hε))
  rw [e, norm_smul]
  have b5 := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) ((norm_add_le _ _).trans (add_le_add b3 b4)))
  have b6 : ε * C ≤ C ^ 2 * ε := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hC two_ne_zero) hε
  rw [show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num]
  linarith

/-- **Near a complex linear isomorphism onto the fibre the complex linear part is one**, with an inverse. -/
theorem exists_inv_cxAvg [FiniteDimensional ℝ V] (hC : 1 ≤ C) (hε : 0 ≤ ε) (hε1 : 6 * C ^ 3 * ε ≤ 1) (hG : ‖G‖ ≤ C) (hL : ‖L‖ ≤ C) (hj1 : ‖j‖ ≤ 1) (hj : ∀ v, j (j v) = -v) (LG : ∀ v, L (G v) = v)
    (hM : ‖M - G‖ ≤ ε) (hp : ‖p - G ∘L L‖ ≤ ε) (hk : ‖k - G ∘L (j ∘L L)‖ ≤ ε) (pp : ∀ v, p (p v) = p v) (pk : ∀ v, p (k v) = k v) :
    ∃ N : F →L[ℝ] V, (∀ v, N (cxAvg p k j M v) = v) ∧ ∀ v, cxAvg p k j M (N v) = p v := by
  have hC3 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  have e1 : ε ≤ 1 / 6 := by nlinarith
  have h1 := norm_cxAvg_sub_le hC hε (by linarith) hG hL hj1 hj LG hM hp hk
  set Λ := cxAvg p k j M
  have h2 : ∀ v, ‖L (Λ v) - v‖ ≤ 1 / 2 * ‖v‖ := fun v => by
    have a1 : L (Λ v) - v = L ((Λ - G) v) := by rw [_root_.sub_apply, map_sub, LG]
    rw [a1]
    have a2 : ‖(Λ - G) v‖ ≤ 3 * C ^ 2 * ε * ‖v‖ := (Λ - G).le_of_opNorm_le h1 v
    have a3 := (L.le_of_opNorm_le hL ((Λ - G) v)).trans (mul_le_mul_of_nonneg_left a2 (by linarith : (0 : ℝ) ≤ C))
    refine a3.trans (le_of_eq_of_le (by ring : C * (3 * C ^ 2 * ε * ‖v‖) = 1 / 2 * (6 * C ^ 3 * ε) * ‖v‖) ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hi : Injective ((L ∘L Λ : V →L[ℝ] V) : V →ₗ[ℝ] V) := (injective_iff_map_eq_zero _).2 fun v hv => by
    have a := h2 v
    rw [show L (Λ v) = 0 from hv, zero_sub, norm_neg] at a
    exact norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _))
  let T : V ≃L[ℝ] V := (LinearEquiv.ofInjectiveEndo _ hi).toContinuousLinearEquiv
  have hT : ∀ v, T v = L (Λ v) := fun v => rfl
  have h3 : ∀ w, p w = w → L w = 0 → w = 0 := fun w a1 a2 => by
    have a3 : (p - G ∘L L) w = w := by rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, a1, a2, map_zero, sub_zero]
    have a4 := (p - G ∘L L).le_of_opNorm_le hp w
    rw [a3] at a4
    exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg w]) (norm_nonneg _))
  refine ⟨(T.symm : V →L[ℝ] V) ∘L L ∘L p, fun v => ?_, fun v => ?_⟩
  · change T.symm (L (p (Λ v))) = v
    rw [proj_cxAvg pp pk, ← hT, T.symm_apply_apply]
  · change Λ (T.symm (L (p v))) = p v
    refine sub_eq_zero.1 (h3 _ ?_ ?_)
    · rw [map_sub, proj_cxAvg pp pk, pp]
    · rw [map_sub, ← hT, T.apply_symm_apply, sub_self]

variable [CompleteSpace V] {S : Type*} [TopologicalSpace S] [ChartedSpace E2 S]

/-- **The inverse of a smooth family is smooth.** -/
theorem contMDiffAt_inverse {f : S → V →L[ℝ] F} {q : S → F →L[ℝ] F} {g : S → F →L[ℝ] V} {y : S} (hf : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V →L[ℝ] F) ∞ f y) (hq : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F) ∞ q y)
    (h : ∀ᶠ z in 𝓝 y, (∀ v, g z (f z v) = v) ∧ ∀ v, f z (g z v) = q z v) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] V) ∞ g y := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V →L[ℝ] V) ∞ (fun z => g y ∘L f z) y := contMDiffAt_const.clm_comp hf
  have e : g y ∘L f y = ((1 : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) := ContinuousLinearMap.ext h.self_of_nhds.1
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V →L[ℝ] V) ∞ (fun z => Ring.inverse (g y ∘L f z)) y := by
    have a : ContDiffAt ℝ ∞ (Ring.inverse : (V →L[ℝ] V) → V →L[ℝ] V) (g y ∘L f y) := by rw [e]; exact contDiffAt_ringInverse ℝ 1
    exact a.contMDiffAt.comp y h1
  have h3 : ∀ᶠ z in 𝓝 y, IsUnit (g y ∘L f z) := h1.continuousAt.eventually (Units.isOpen.mem_nhds (by change IsUnit (g y ∘L f y); rw [e]; exact Units.isUnit 1))
  refine ContMDiffAt.congr_of_eventuallyEq (f := fun z => Ring.inverse (g y ∘L f z) ∘L (g y ∘L q z)) (h2.clm_comp (contMDiffAt_const.clm_comp hq)) ?_
  filter_upwards [h, h3] with z hz hu
  ext v
  change _ = Ring.inverse (g y ∘L f z) (g y (q z v))
  rw [← hz.2 v]
  exact (congrArg (fun T : V →L[ℝ] V => T (g z v)) (Ring.inverse_mul_cancel _ hu)).symm

end Algebra

/-! ## 2. Coordinates on the necks -/

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {𝒩 : Type} {V : 𝒩 → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
  {π : X.S → X'.S} {U : Set X.S} {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {R : 𝒩 → ℝ}

lemma nkPt_per (b : Bool) (i : 𝒩) (q : ℝ × ℝ) (n : ℤ) : nkPt Φ R b i (q.1, q.2 + n) = nkPt Φ R b i q := by
  have h : ∀ (s t : ℝ) (n : ℤ), X.polar (Φ b i).φ (s, t + n) = X.polar (Φ b i).φ (s, t) := fun s t n => per_shift (F := X.polar (Φ b i).φ) (fun s t => X.polar_add_one _ s t) s t n
  cases b
  · change X.polar _ (R i - q.1, -(q.2 + n)) = X.polar _ (R i - q.1, -q.2)
    rw [← h _ (-q.2) (-n)]; congr 2; push_cast; ring
  · exact h _ _ n

lemma norm_J_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (J : ComplexStr V) : ‖J.J‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  have h := J.skew v (J.J v)
  rw [J.sq, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  rw [one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h |>.le

namespace NeckGlue

variable (G : NeckGlue W' π U Φ R)
include G

/-- Points of the neck with the same image have the same `s`, and `t` up to an integer. -/
lemma eq_of_proj {i : 𝒩} {q q' : ℝ × ℝ} (hq : |q.1| < 6) (hq' : |q'.1| < 6) (h : π (nkPt Φ R true i q') = π (nkPt Φ R true i q)) : ∃ n : ℤ, q' = (q.1, q.2 + n) := by
  have h1 : nkPt Φ R true i q' = nkPt Φ R true i q := G.inj_ring i ⟨q', hq', rfl⟩ ⟨q, hq, rfl⟩ h
  have h2 := congrArg (Φ true i).φ h1
  rw [nkPt, nkPt, NodedSurface.polar, NodedSurface.polar, (Φ true i).φ.right_inv (G.mem true i _ (lt_pos hq' true)), (Φ true i).φ.right_inv (G.mem true i _ (lt_pos hq true))] at h2
  obtain ⟨n, hn⟩ := eq_add_int_of_expPolar_eq h2
  have h3 := congrArg Prod.fst hn
  have h4 := congrArg Prod.snd hn
  exact ⟨n, Prod.ext (add_right_cancel (b := R i) h3) h4⟩

/-- **Local coordinates on the neck of `X'`.** -/
theorem exists_coord [Nonempty X.S] [Finite 𝒩] {i : 𝒩} {q : ℝ × ℝ} (hq : |q.1| < 6) : ∃ κ : X'.S → ℝ × ℝ, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) ∞ κ (π (nkPt Φ R true i q)) ∧ κ (π (nkPt Φ R true i q)) = q ∧
    ∀ᶠ ζ in 𝓝 (π (nkPt Φ R true i q)), |(κ ζ).1| < 6 ∧ π (nkPt Φ R true i (κ ζ)) = ζ := by
  have ho := G.isOpen_ring i
  have hs := G.ring_subset i
  have hi := G.inj_ring i
  have hy : nkPt Φ R true i q ∈ ring Φ R i := ⟨q, hq, rfl⟩
  have hm := G.mem true i _ (lt_pos hq true)
  have e0 : (Φ true i).φ (nkPt Φ R true i q) = expPolar (pos true (R i) q) := (Φ true i).φ.right_inv hm
  have hsrc : nkPt Φ R true i q ∈ (Φ true i).φ.source := (Φ true i).φ.map_target hm
  obtain ⟨g, g1, g2⟩ := exists_polSec (pos true (R i) q)
  have e1 := G.cover.inv_proj ho hs hi hy
  have s1 := G.cover.inv_smooth ho hs hi hy
  have s2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun ζ => (Φ true i).φ (G.cover.inv ho hs hi ζ)) (π (nkPt Φ R true i q)) :=
    ContMDiffAt.comp (g := (Φ true i).φ) _ (by rw [e1]; exact (Φ true i).hφ.smooth _ hsrc) s1
  have e2 : (Φ true i).φ (G.cover.inv ho hs hi (π (nkPt Φ R true i q))) = expPolar (pos true (R i) q) := by rw [e1, e0]
  have s3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) ∞ (fun ζ => g ((Φ true i).φ (G.cover.inv ho hs hi ζ)) - (R i, 0)) (π (nkPt Φ R true i q)) :=
    (ContMDiffAt.comp (g := g) _ (by rw [e2]; exact g2.self_of_nhds.1.contMDiffAt) s2).sub contMDiffAt_const
  have e3 : g ((Φ true i).φ (G.cover.inv ho hs hi (π (nkPt Φ R true i q)))) - (R i, 0) = q := by
    rw [e2, g1]; exact Prod.ext (add_sub_cancel_right _ _) (sub_zero _)
  refine ⟨_, s3, e3, ?_⟩
  have c1 := s3.continuousAt.fst.abs
  have c2 := s2.continuousAt
  have c3 := s1.continuousAt
  have n1 : ∀ᶠ ζ in 𝓝 (π (nkPt Φ R true i q)), ζ ∈ (G.cover.inv ho hs hi).source := (G.cover.inv ho hs hi).open_source.mem_nhds (G.cover.inv_mem ho hs hi hy)
  have d1 := c1.preimage_mem_nhds (t := Iio 6) (Iio_mem_nhds (by rw [e3]; exact hq))
  have d2 := c2.preimage_mem_nhds (t := {z | ContDiffAt ℝ ∞ g z ∧ expPolar (g z) = z}) (by rw [e2]; exact g2)
  have d3 := c3.preimage_mem_nhds (by rw [e1]; exact (Φ true i).φ.open_source.mem_nhds hsrc)
  filter_upwards [d1, d2, d3, n1] with ζ a1 a2 a3 a4
  refine ⟨a1, ?_⟩
  have b1 : nkPt Φ R true i (g ((Φ true i).φ (G.cover.inv ho hs hi ζ)) - (R i, 0)) = G.cover.inv ho hs hi ζ := by
    rw [nkPt, NodedSurface.polar, show pos true (R i) (g ((Φ true i).φ (G.cover.inv ho hs hi ζ)) - (R i, 0)) = g ((Φ true i).φ (G.cover.inv ho hs hi ζ)) from Prod.ext (sub_add_cancel _ _) (sub_zero _), a2.2]
    exact (Φ true i).φ.left_inv a3
  rw [b1]
  exact (G.cover.inv ho hs hi).left_inv a4

/-- A function on `X'` is smooth on the neck if it is smooth in the coordinates `(s, t)`. -/
theorem smooth_of_coord [Nonempty X.S] [Finite 𝒩] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {i : 𝒩} {f : X'.S → Z} {m : ℝ × ℝ → Z} (h : ∀ q, |q.1| < 6 → f (π (nkPt Φ R true i q)) = m q) {q : ℝ × ℝ} (hq : |q.1| < 6) (hm : ContDiffAt ℝ ∞ m q) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, Z) ∞ f (π (nkPt Φ R true i q)) := by
  obtain ⟨κ, h1, h2, h3⟩ := G.exists_coord hq
  refine ContMDiffAt.congr_of_eventuallyEq (f := fun ζ => m (κ ζ)) (ContMDiffAt.comp (g := m) _ (by rw [h2]; exact hm.contMDiffAt) h1) (h3.mono fun ζ hζ => ?_)
  change f ζ = m (κ ζ)
  rw [← h _ hζ.1, hζ.2]

omit G in
lemma contDiff_pos (b : Bool) (r : ℝ) : ContDiff ℝ ∞ (pos b r) := by
  cases b
  · exact (contDiff_const.sub contDiff_fst).prodMk contDiff_snd.neg
  · exact (contDiff_fst.add contDiff_const).prodMk contDiff_snd

lemma smooth_frame {b : Bool} {i : 𝒩} {q : ℝ × ℝ} (hq : |q.1| < 6) : ContDiffAt ℝ ∞ (fun q => (Φ b i).Λ (nkPt Φ R b i q)) q := by
  have hp := lt_pos (R := R) (i := i) hq b
  have h := (smooth_polar (Φ := Φ b i) (p := pos b (R i) q) ⟨G.mem b i _ hp, G.sub b i ((polar_mem_cap (G.mem b i _ hp)).2 hp)⟩ (Φ b i).smooth).self_of_nhds
  exact h.comp q (contDiff_pos b (R i)).contDiffAt

/-! ## 3. The frames on the necks -/

omit G in
/-- The function `1` for `s ≤ -1`, `0` for `s ≥ 1`. -/
def chiN (s : ℝ) : ℝ := Real.smoothTransition ((1 - s) / 2)

omit G in
variable (Φ R) in
/-- The interpolation of the two frames. -/
def midN (i : 𝒩) (q : ℝ × ℝ) : V i →L[ℝ] F := chiN q.1 • (Φ true i).Λ (nkPt Φ R true i q) + (1 - chiN q.1) • (Φ false i).Λ (nkPt Φ R false i q)

omit G in
variable (B' π Φ J R) in
/-- The frame on the neck, in the coordinates `(s, t)`. -/
def lamN (i : 𝒩) (q : ℝ × ℝ) : V i →L[ℝ] F := cxAvg (B'.P (π (nkPt Φ R true i q))) (B'.K (π (nkPt Φ R true i q))) (J i).J (midN Φ R i q)

omit G in
lemma lamN_per (i : 𝒩) (q : ℝ × ℝ) (n : ℤ) : lamN B' π Φ J R i (q.1, q.2 + n) = lamN B' π Φ J R i q := by
  simp only [lamN, midN, nkPt_per]

omit G in
variable (B' π Φ J R) in
/-- The frame on the neck, as a function on `X'`. -/
def LamN (i : 𝒩) (ζ : X'.S) : V i →L[ℝ] F := open Classical in if h : ∃ q : ℝ × ℝ, |q.1| < 6 ∧ π (nkPt Φ R true i q) = ζ then lamN B' π Φ J R i h.choose else 0

lemma LamN_eq {i : 𝒩} {q : ℝ × ℝ} (hq : |q.1| < 6) : LamN B' π Φ J R i (π (nkPt Φ R true i q)) = lamN B' π Φ J R i q := by
  have h : ∃ q' : ℝ × ℝ, |q'.1| < 6 ∧ π (nkPt Φ R true i q') = π (nkPt Φ R true i q) := ⟨q, hq, rfl⟩
  rw [LamN, dif_pos h]
  obtain ⟨n, hn⟩ := G.eq_of_proj hq h.choose_spec.1 h.choose_spec.2
  rw [hn, lamN_per]

lemma proj_notMem {i : 𝒩} {q : ℝ × ℝ} (hq : |q.1| < 6) : π (nkPt Φ R true i q) ∉ W'.pts := fun h => G.ring_notMem hq true ((G.pts _ (G.ring_sub i q hq)).1 h)

lemma smooth_field {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : X'.S → Z} (hf : W'.IsCoeff f) {i : 𝒩} {q : ℝ × ℝ} (hq : |q.1| < 6) : ContDiffAt ℝ ∞ (fun q => f (π (nkPt Φ R true i q))) q := by
  have hm := G.mem true i _ (lt_pos hq true)
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (nkPt Φ R true i) q :=
    ContMDiffAt.comp (g := (Φ true i).φ.symm) q ((Φ true i).hφ.smooth_symm _ hm) ((GWMemoir.contDiff_expPolar.comp (contDiff_pos true (R i))).contDiffAt.contMDiffAt)
  exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := f) q (hf.smooth _ (G.proj_notMem hq)) (ContMDiffAt.comp (g := π) q (G.cover.contMDiffAt (G.ring_sub i q hq)) h1))

lemma smooth_lamN {i : 𝒩} {q : ℝ × ℝ} (hq : |q.1| < 6) : ContDiffAt ℝ ∞ (lamN B' π Φ J R i) q := by
  have hc : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => chiN q.1) q := (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_fst).div_const 2)).contDiffAt
  have hc' : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => 1 - chiN q.1) q := contDiffAt_const.sub hc
  have hT := G.smooth_frame (b := true) (i := i) hq
  have hF := G.smooth_frame (b := false) (i := i) hq
  have hM : ContDiffAt ℝ ∞ (midN Φ R i) q := (hc.smul hT).add (hc'.smul hF)
  have hj : ContDiffAt ℝ ∞ (fun _ : ℝ × ℝ => (J i).J) q := contDiffAt_const
  have h1 := ((G.smooth_field (i := i) B'.P_coeff hq).clm_comp hM).sub ((G.smooth_field (i := i) B'.K_coeff hq).clm_comp (hM.clm_comp hj))
  have h2 : ContDiffAt ℝ ∞ (fun _ : ℝ × ℝ => (1 / 2 : ℝ)) q := contDiffAt_const
  exact h2.smul h1

/-- **The bundles of a glued surface and frames on the necks**, with the frames: on the neck they are `Λ = ½ (P M - K M J)`, `M = χ Λ⁺ + (1 - χ) Λ⁻`, see `LamN`. The hypotheses are those of `exists_neckBdl`. -/
theorem exists_neckBdl_Lam [Nonempty X.S] [Finite 𝒩] (hP : ∀ y ∈ outer Φ R, y ∉ W.pts → B'.P (π y) = B.P y) (hK : ∀ y ∈ outer Φ R, y ∉ W.pts → B'.K (π y) = B.K y)
    (hA : ∀ y ∈ outer Φ R, y ∉ W.pts → ∀ (v : F) (w : E2), A' (π y) v (tm X X' π y w) = A y v w) (hJ : ∀ b i, (Φ b i).J₀ = J i)
    {C ε : 𝒩 → ℝ} (hC : ∀ i, 1 ≤ C i) (hε : ∀ i, 6 * C i ^ 3 * ε i ≤ 1) {G₀ : ∀ i, ℝ → V i →L[ℝ] F} {L₀ : ∀ i, ℝ → F →L[ℝ] V i} (nG : ∀ i t, ‖G₀ i t‖ ≤ C i) (nL : ∀ i t, ‖L₀ i t‖ ≤ C i) (LG : ∀ i t v, L₀ i t (G₀ i t v) = v)
    (nΛ : ∀ b i q, |q.1| < 6 → ‖(Φ b i).Λ (nkPt Φ R b i q) - G₀ i q.2‖ ≤ ε i) (nP : ∀ i q, |q.1| < 6 → ‖B'.P (π (nkPt Φ R true i q)) - G₀ i q.2 ∘L L₀ i q.2‖ ≤ ε i)
    (nK : ∀ i q, |q.1| < 6 → ‖B'.K (π (nkPt Φ R true i q)) - G₀ i q.2 ∘L ((J i).J ∘L L₀ i q.2)‖ ≤ ε i) : ∃ K : NeckBdl (B := B) B' A' π Φ J R, K.Λ = LamN B' π Φ J R := by
  classical
  have key : ∀ i (q : ℝ × ℝ), |q.1| < 6 → ∃ N : F →L[ℝ] V i, (∀ v, N (LamN B' π Φ J R i (π (nkPt Φ R true i q)) v) = v) ∧ ∀ v, LamN B' π Φ J R i (π (nkPt Φ R true i q)) (N v) = B'.P (π (nkPt Φ R true i q)) v := fun i q hq => by
    rw [G.LamN_eq hq]
    have hn := G.proj_notMem (i := i) hq
    have c0 : 0 ≤ chiN q.1 := Real.smoothTransition.nonneg _
    have c1 : chiN q.1 ≤ 1 := Real.smoothTransition.le_one _
    refine exists_inv_cxAvg (hC i) ((norm_nonneg _).trans (nΛ true i q hq)) (hε i) (nG i q.2) (nL i q.2) (norm_J_le _) (J i).sq (LG i q.2) ?_ (nP i q hq) (nK i q hq) (fun v => B'.P_P _ hn v) fun v => B'.P_K _ hn v
    have e : midN Φ R i q - G₀ i q.2 = chiN q.1 • ((Φ true i).Λ (nkPt Φ R true i q) - G₀ i q.2) + (1 - chiN q.1) • ((Φ false i).Λ (nkPt Φ R false i q) - G₀ i q.2) := by rw [midN]; module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg c0, Real.norm_of_nonneg (sub_nonneg.2 c1)]
    nlinarith [mul_le_mul_of_nonneg_left (nΛ true i q hq) c0, mul_le_mul_of_nonneg_left (nΛ false i q hq) (sub_nonneg.2 c1)]
  let Λ' : ∀ i, X'.S → F →L[ℝ] V i := fun i ζ => if h : ∃ N : F →L[ℝ] V i, (∀ v, N (LamN B' π Φ J R i ζ v) = v) ∧ ∀ v, LamN B' π Φ J R i ζ (N v) = B'.P ζ v then h.choose else 0
  have hΛ' : ∀ i (q : ℝ × ℝ), |q.1| < 6 → (∀ v, Λ' i (π (nkPt Φ R true i q)) (LamN B' π Φ J R i (π (nkPt Φ R true i q)) v) = v) ∧
      ∀ v, LamN B' π Φ J R i (π (nkPt Φ R true i q)) (Λ' i (π (nkPt Φ R true i q)) v) = B'.P (π (nkPt Φ R true i q)) v := fun i q hq => by
    have h := key i q hq
    change (∀ v, (dite _ _ _ : F →L[ℝ] V i) _ = v) ∧ ∀ v, LamN B' π Φ J R i _ ((dite _ _ _ : F →L[ℝ] V i) v) = _
    rw [dif_pos h]; exact h.choose_spec
  have sm : ∀ i (q : ℝ × ℝ), |q.1| < 6 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V i →L[ℝ] F) ∞ (LamN B' π Φ J R i) (π (nkPt Φ R true i q)) := fun i q hq =>
    G.smooth_of_coord (fun q' hq' => G.LamN_eq hq') hq (G.smooth_lamN hq)
  refine ⟨⟨hP, hK, hA, hJ, LamN B' π Φ J R, Λ', sm, fun i q hq => ?_, fun i q hq => (hΛ' i q hq).1, fun i q hq => (hΛ' i q hq).2, fun i q hq v => ?_, fun b i q h1 h2 => ?_⟩, rfl⟩
  · obtain ⟨κ, -, -, k3⟩ := G.exists_coord hq
    refine contMDiffAt_inverse (sm i q hq) (B'.P_coeff.smooth _ (G.proj_notMem hq)) (k3.mono fun ζ hζ => ?_)
    have h := hΛ' i _ hζ.1
    rwa [hζ.2] at h
  · have hn := G.proj_notMem (i := i) hq
    rw [G.LamN_eq hq]
    exact cplx_cxAvg (fun v => B'.K_K _ hn v) (fun v => B'.K_P _ hn v) (J i).sq v
  · have hq := abs_lt_of_pos h1 h2
    have ho := G.nkPt_outer h1 h2
    have hy := G.ring_notMem (i := i) hq b
    have hU : nkPt Φ R b i q ∈ (Φ b i).U := G.sub b i ((polar_mem_cap (G.mem b i _ h1)).2 h1)
    have e : midN Φ R i q = (Φ b i).Λ (nkPt Φ R b i q) := by
      cases b
      · have h3 : chiN q.1 = 0 := Real.smoothTransition.zero_of_nonpos (by change R i - q.1 < R i - 1 at h2; linarith)
        rw [midN, h3, zero_smul, zero_add, sub_zero, one_smul]
      · have h3 : chiN q.1 = 1 := Real.smoothTransition.one_of_one_le (by change q.1 + R i < R i - 1 at h2; linarith)
        rw [midN, h3, sub_self, zero_smul, add_zero, one_smul]
    rw [G.LamN_eq hq, lamN, G.proj_eq (b := b) hq, hP _ ho hy, hK _ ho hy, e]
    refine cxAvg_eq (fun v => ?_) (fun v => ?_) (J i).sq
    · rw [← (Φ b i).proj _ hU hy, (Φ b i).inv _ hU hy]
    · rw [(Φ b i).cplx _ hU hy, hJ]

/-- **The bundles of a glued surface and frames on the necks.** The bundles and the terms of order zero agree under `π` outside the middle of the necks, and on the neck `i` the two frames of `B` and the bundle `B'` are near a loop of frames `G_i(t)` with inverse `L_i(t)`. Then there are frames of `B'` on the necks which agree with those of `B` for `|s| > 1`. -/
theorem exists_neckBdl [Nonempty X.S] [Finite 𝒩] (hP : ∀ y ∈ outer Φ R, y ∉ W.pts → B'.P (π y) = B.P y) (hK : ∀ y ∈ outer Φ R, y ∉ W.pts → B'.K (π y) = B.K y)
    (hA : ∀ y ∈ outer Φ R, y ∉ W.pts → ∀ (v : F) (w : E2), A' (π y) v (tm X X' π y w) = A y v w) (hJ : ∀ b i, (Φ b i).J₀ = J i)
    {C ε : 𝒩 → ℝ} (hC : ∀ i, 1 ≤ C i) (hε : ∀ i, 6 * C i ^ 3 * ε i ≤ 1) {G₀ : ∀ i, ℝ → V i →L[ℝ] F} {L₀ : ∀ i, ℝ → F →L[ℝ] V i} (nG : ∀ i t, ‖G₀ i t‖ ≤ C i) (nL : ∀ i t, ‖L₀ i t‖ ≤ C i) (LG : ∀ i t v, L₀ i t (G₀ i t v) = v)
    (nΛ : ∀ b i q, |q.1| < 6 → ‖(Φ b i).Λ (nkPt Φ R b i q) - G₀ i q.2‖ ≤ ε i) (nP : ∀ i q, |q.1| < 6 → ‖B'.P (π (nkPt Φ R true i q)) - G₀ i q.2 ∘L L₀ i q.2‖ ≤ ε i)
    (nK : ∀ i q, |q.1| < 6 → ‖B'.K (π (nkPt Φ R true i q)) - G₀ i q.2 ∘L ((J i).J ∘L L₀ i q.2)‖ ≤ ε i) : Nonempty (NeckBdl (B := B) B' A' π Φ J R) :=
  let ⟨K, _⟩ := G.exists_neckBdl_Lam hP hK hA hJ hC hε nG nL LG nΛ nP nK
  ⟨K⟩

/-! ## 4. The bundle of a map and the term of order zero -/

section Map

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {Jt : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Ψ : Q → ι → ℝ}
  (𝒜 : Ambient Jt Ψ) {a : X.S → ℝ} {u : X.S → Q} {a' : X'.S → ℝ} {u' : X'.S → Q}

omit G in
/-- **The term of order zero of the linearized operator is carried along by `π`**, if `(a, u) = (a' - c, u') ∘ π` with a locally constant function `c`. -/
theorem mapTerm_proj (hπ : NodedSurface.IsHolCover (X := X) (X' := X') π U) (h' : W'.IsSmoothCylMap Jt.Jtilde a' u') {c : X.S → ℝ} (hc : IsLocallyConstant c) {y : X.S} (hy : y ∈ U) (hy' : π y ∉ W'.pts)
    (hu : ∀ᶠ z in 𝓝 y, u' (π z) = u z) (ha : ∀ᶠ z in 𝓝 y, a' (π z) = a z + c z) (v : ℝ × (ι → ℝ)) (w : E2) : mapTerm 𝒜 a' u' (π y) v (tm X X' π y w) = mapTerm 𝒜 a u y v w := by
  have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) (ambMap Ψ a' u') (π y) (X'.d (ambMap Ψ a' u') (π y)) :=
    ((smooth_ambMap 𝒜 (h'.smooth _ hy').1 (h'.smooth _ hy').2).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := h1.comp y (hπ.diff y hy).hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) (fun z => ambMap Ψ a' u' (π z) - (c y, 0)) y (X'.d (ambMap Ψ a' u') (π y) ∘L tm X X' π y) := by
    have h4 := h2.sub (hasMFDerivAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℝ × (ι → ℝ))) ((c y, 0) : ℝ × (ι → ℝ)) y)
    exact h4.congr_mfderiv (sub_zero _)
  have h5 : (fun z => ambMap Ψ a' u' (π z) - (c y, 0)) =ᶠ[𝓝 y] ambMap Ψ a u := by
    filter_upwards [hu, ha, (IsLocallyConstant.iff_eventually_eq c).1 hc y] with z b1 b2 b3
    refine Prod.ext ?_ ?_
    · change a' (π z) - c y = a z; rw [b2, b3]; ring
    · change Ψ (u' (π z)) - 0 = Ψ (u z); rw [b1, sub_zero]
  have h6 : ∀ w : E2, X.d (ambMap Ψ a u) y w = X'.d (ambMap Ψ a' u') (π y) (tm X X' π y w) := fun w =>
    congrArg (fun T : E2 →L[ℝ] ℝ × (ι → ℝ) => T w) (h3.congr_of_eventuallyEq h5.symm).mfderiv
  rw [mapTerm_apply, mapTerm_apply, h6, h6, hu.self_of_nhds, show tm X X' π y (X.j.J y w) = X'.j.J (π y) (tm X X' π y w) from hπ.holo y hy w]

omit G in
/-- **The bundle and the term of order zero at a glued map**, with the frames `LamN` on the necks. The hypotheses are those of `exists_neckBdl_map`. -/
theorem exists_neckBdl_map_Lam [Nonempty X.S] [Finite 𝒩] {h : W.IsSmoothCylMap Jt.Jtilde a u} (h' : W'.IsSmoothCylMap Jt.Jtilde a' u') {Φ : Bool → ∀ i, (mapBundle 𝒜 h).Frame (V i) (mapTerm 𝒜 a u)} (G : NeckGlue W' π U Φ R)
    {c : X.S → ℝ} (hc : IsLocallyConstant c) (hu : ∀ y ∈ outer Φ R, y ∉ W.pts → u' (π y) = u y) (ha : ∀ y ∈ outer Φ R, y ∉ W.pts → a' (π y) = a y + c y) (hJ : ∀ b i, (Φ b i).J₀ = J i)
    {C ε : 𝒩 → ℝ} (hC : ∀ i, 1 ≤ C i) (hε : ∀ i, 6 * C i ^ 3 * ε i ≤ 1) {G₀ : ∀ i, ℝ → V i →L[ℝ] ℝ × (ι → ℝ)} {L₀ : ∀ i, ℝ → ℝ × (ι → ℝ) →L[ℝ] V i} (nG : ∀ i t, ‖G₀ i t‖ ≤ C i) (nL : ∀ i t, ‖L₀ i t‖ ≤ C i) (LG : ∀ i t v, L₀ i t (G₀ i t v) = v)
    (nΛ : ∀ b i q, |q.1| < 6 → ‖(Φ b i).Λ (nkPt Φ R b i q) - G₀ i q.2‖ ≤ ε i) (nP : ∀ i q, |q.1| < 6 → ‖𝒜.aP (Ψ (u' (π (nkPt Φ R true i q)))) - G₀ i q.2 ∘L L₀ i q.2‖ ≤ ε i)
    (nK : ∀ i q, |q.1| < 6 → ‖𝒜.aK (Ψ (u' (π (nkPt Φ R true i q)))) - G₀ i q.2 ∘L ((J i).J ∘L L₀ i q.2)‖ ≤ ε i) :
    ∃ K : NeckBdl (B := mapBundle 𝒜 h) (mapBundle 𝒜 h') (mapTerm 𝒜 a' u') π Φ J R, K.Λ = LamN (mapBundle 𝒜 h') π Φ J R := by
  refine G.exists_neckBdl_Lam (fun y hy hy' => ?_) (fun y hy hy' => ?_) (fun y hy hy' => ?_) hJ hC hε nG nL LG nΛ nP nK
  · exact congrArg (fun q => 𝒜.aP (Ψ q)) (hu y hy hy')
  · exact congrArg (fun q => 𝒜.aK (Ψ q)) (hu y hy hy')
  · have ho : ∀ᶠ z in 𝓝 y, z ∈ outer Φ R ∧ z ∉ W.pts := Filter.Eventually.and (G.isOpen_outer.mem_nhds hy) (W.finite_pts.isClosed.isOpen_compl.mem_nhds hy')
    exact mapTerm_proj 𝒜 G.cover h' hc (G.outer_sub hy) (fun hp => hy' ((G.pts y (G.outer_sub hy)).1 hp)) (ho.mono fun z hz => hu z hz.1 hz.2) (ho.mono fun z hz => ha z hz.1 hz.2)

omit G in
/-- **The bundle and the term of order zero at a glued map, with frames on the necks.** `(a', u')` is `(a + c, u)` outside the middle of the necks, `c` locally constant. On the neck `i` the frames of `(a, u)^* T(ℝ × Q)`, the projection to `T(ℝ × Q)` along `u'` and `J̃` are near a loop of frames `G_i(t)`. -/
theorem exists_neckBdl_map [Nonempty X.S] [Finite 𝒩] {h : W.IsSmoothCylMap Jt.Jtilde a u} (h' : W'.IsSmoothCylMap Jt.Jtilde a' u') {Φ : Bool → ∀ i, (mapBundle 𝒜 h).Frame (V i) (mapTerm 𝒜 a u)} (G : NeckGlue W' π U Φ R)
    {c : X.S → ℝ} (hc : IsLocallyConstant c) (hu : ∀ y ∈ outer Φ R, y ∉ W.pts → u' (π y) = u y) (ha : ∀ y ∈ outer Φ R, y ∉ W.pts → a' (π y) = a y + c y) (hJ : ∀ b i, (Φ b i).J₀ = J i)
    {C ε : 𝒩 → ℝ} (hC : ∀ i, 1 ≤ C i) (hε : ∀ i, 6 * C i ^ 3 * ε i ≤ 1) {G₀ : ∀ i, ℝ → V i →L[ℝ] ℝ × (ι → ℝ)} {L₀ : ∀ i, ℝ → ℝ × (ι → ℝ) →L[ℝ] V i} (nG : ∀ i t, ‖G₀ i t‖ ≤ C i) (nL : ∀ i t, ‖L₀ i t‖ ≤ C i) (LG : ∀ i t v, L₀ i t (G₀ i t v) = v)
    (nΛ : ∀ b i q, |q.1| < 6 → ‖(Φ b i).Λ (nkPt Φ R b i q) - G₀ i q.2‖ ≤ ε i) (nP : ∀ i q, |q.1| < 6 → ‖𝒜.aP (Ψ (u' (π (nkPt Φ R true i q)))) - G₀ i q.2 ∘L L₀ i q.2‖ ≤ ε i)
    (nK : ∀ i q, |q.1| < 6 → ‖𝒜.aK (Ψ (u' (π (nkPt Φ R true i q)))) - G₀ i q.2 ∘L ((J i).J ∘L L₀ i q.2)‖ ≤ ε i) :
    Nonempty (NeckBdl (B := mapBundle 𝒜 h) (mapBundle 𝒜 h') (mapTerm 𝒜 a' u') π Φ J R) :=
  let ⟨K, _⟩ := exists_neckBdl_map_Lam 𝒜 h' G hc hu ha hJ hC hε nG nL LG nΛ nP nK
  ⟨K⟩

end Map

end NeckGlue

end SFT.Orientation
