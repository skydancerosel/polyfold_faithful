import GWMemoir.General.HolomorphicLimits

/-!
# Convergence of sequences of maps with all derivatives

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Remark 4.10 (p. 104).  The convergence of maps in `C^∞_loc` is expressed point by point:
`D^i f_n(y') → D^i f(y)` as `n → ∞` and `y' → y`.  In this form it is visibly compatible with
compositions, and so it makes sense on manifolds.

* `PointJetConv N l f g y`: for `i ≤ N` the derivatives of order `i` converge, jointly in the index
  and in the point near `y`; `PointJetConv.comp`, `PointJetConv.prodMk`, `PointJetConv.fderiv`,
  `PointJetConv.of_fderiv`, `PointJetConv.symm` (inverse maps).
* `SmoothConvAt l f g x`: the same for maps between manifolds, in charts; `SmoothConvAt.comp`,
  `smoothConvAt_const`, `smoothConvAt_iff_pointJetConv` (between vector spaces).
* **`SmoothLocConv.smoothConvAt`**: the convergence of `HolomorphicLimits` gives this one.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff
open Set Filter Metric

noncomputable section

namespace GWMemoir.General

section Vector

variable {ι : Type*} {l : Filter ι}
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Convergence of jets**: near `y` the maps are smooth, and their derivatives of order `i ≤ N`
converge, jointly in the index and in the point. -/
structure PointJetConv (N : ℕ∞) (l : Filter ι) (f : ι → E → F) (g : E → F) (y : E) : Prop where
  smooth : ∀ᶠ p in l ×ˢ 𝓝 y, ContDiffAt ℝ ∞ (f p.1) p.2
  smooth_lim : ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y'
  tendsto : ∀ i : ℕ, (i : ℕ∞) ≤ N → Tendsto (fun p : ι × E => iteratedFDeriv ℝ i (f p.1) p.2)
    (l ×ˢ 𝓝 y) (𝓝 (iteratedFDeriv ℝ i g y))

/-- Equality near a point holds near the neighbouring points. -/
lemma eventuallyEq_nhds_of_prod {X : Type*} [TopologicalSpace X] {Y : Type*} {y : X} {f f' : ι → X → Y}
    (h : ∀ᶠ p in l ×ˢ 𝓝 y, f p.1 p.2 = f' p.1 p.2) :
    ∀ᶠ p in l ×ˢ 𝓝 y, f p.1 =ᶠ[𝓝 p.2] f' p.1 := by
  obtain ⟨P, hP, R, hR, h⟩ := eventually_prod_iff.1 h
  refine eventually_prod_iff.2 ⟨P, hP, fun x => ∀ᶠ x' in 𝓝 x, R x', eventually_eventually_nhds.2 hR,
    fun {n} hn {x} hx => ?_⟩
  exact hx.mono fun x' hx' => h hn hx'

/-- A condition near the limit point is satisfied along `l × 𝓝 y`. -/
lemma eventually_snd {X : Type*} [TopologicalSpace X] {y : X} {P : X → Prop} (h : ∀ᶠ x in 𝓝 y, P x) :
    ∀ᶠ p in l ×ˢ 𝓝 y, P p.2 := tendsto_snd.eventually h

namespace PointJetConv

variable {N : ℕ∞} {f f' : ι → E → F} {g g' : E → F} {y : E}

lemma mono (h : PointJetConv N l f g y) {N' : ℕ∞} (hN : N' ≤ N) : PointJetConv N' l f g y :=
  ⟨h.smooth, h.smooth_lim, fun i hi => h.tendsto i (hi.trans hN)⟩

lemma of_forall_nat (h : ∀ n : ℕ, PointJetConv n l f g y) : PointJetConv ⊤ l f g y :=
  ⟨(h 0).smooth, (h 0).smooth_lim, fun i _ => (h i).tendsto i le_rfl⟩

lemma congr (h : PointJetConv N l f g y) (hf : ∀ᶠ p in l ×ˢ 𝓝 y, f' p.1 p.2 = f p.1 p.2)
    (hg : g' =ᶠ[𝓝 y] g) : PointJetConv N l f' g' y := by
  have h1 := eventuallyEq_nhds_of_prod hf
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · filter_upwards [h1, h.smooth] with p hp hs using hs.congr_of_eventuallyEq hp
  · filter_upwards [hg.eventually_nhds, h.smooth_lim] with p hp hs using hs.congr_of_eventuallyEq hp
  · rw [(hg.iteratedFDeriv ℝ i).self_of_nhds]
    refine (h.tendsto i hi).congr' ?_
    filter_upwards [h1] with p hp using ((hp.iteratedFDeriv ℝ i).self_of_nhds).symm

lemma tendsto_zero (h : PointJetConv N l f g y) :
    Tendsto (fun p : ι × E => f p.1 p.2) (l ×ˢ 𝓝 y) (𝓝 (g y)) := by
  have h2 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) F 0).continuous.tendsto _).comp
    (h.tendsto 0 (by simp))
  simpa [Function.comp_def] using h2

/-- A sequence of indices. -/
lemma comp_index {κ : Type*} {l' : Filter κ} (h : PointJetConv N l f g y) {φ : κ → ι}
    (hφ : Tendsto φ l' l) : PointJetConv N l' (fun k => f (φ k)) g y := by
  have h1 : Tendsto (fun p : κ × E => (φ p.1, p.2)) (l' ×ˢ 𝓝 y) (l ×ˢ 𝓝 y) :=
    hφ.prodMap tendsto_id
  exact ⟨h1.eventually h.smooth, h.smooth_lim, fun i hi => (h.tendsto i hi).comp h1⟩

lemma const (h : ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y') : PointJetConv N l (fun _ => g) g y := by
  refine ⟨eventually_snd h, h, fun i _ => ?_⟩
  have h1 : ContinuousAt (iteratedFDeriv ℝ i g) y :=
    (h.self_of_nhds.iteratedFDeriv_right (m := 0) (i := i) (by exact_mod_cast le_top)).continuousAt
  exact h1.tendsto.comp tendsto_snd

/-- The convergence at `y` for a map which does not depend on the point. -/
lemma of_const {a : ι → F} {b : F} (h : Tendsto a l (𝓝 b)) :
    PointJetConv N l (fun n (_ : E) => a n) (fun _ => b) y := by
  refine ⟨Eventually.of_forall fun p => contDiffAt_const, Eventually.of_forall fun p =>
    contDiffAt_const, fun i _ => ?_⟩
  rcases i with _ | i
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 h).comp
      (tendsto_fst (f := l) (g := 𝓝 y))
    refine h1.congr fun p => ?_
    simp only [Function.comp_apply, iteratedFDeriv_zero_eq_comp, ← map_sub, LinearIsometryEquiv.norm_map]
  · simp [iteratedFDeriv_const_of_ne, tendsto_const_nhds]

theorem comp {f : ι → E → F} {g : E → F} {f₂ : ι → F → G} {g₂ : F → G}
    (h₂ : PointJetConv N l f₂ g₂ (g y)) (h : PointJetConv N l f g y) :
    PointJetConv N l (fun n x => f₂ n (f n x)) (fun x => g₂ (g x)) y := by
  have h0 : Tendsto (fun p : ι × E => (p.1, f p.1 p.2)) (l ×ˢ 𝓝 y) (l ×ˢ 𝓝 (g y)) :=
    tendsto_fst.prodMk h.tendsto_zero
  have hg : ContinuousAt g y := h.smooth_lim.self_of_nhds.continuousAt
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · filter_upwards [h.smooth, h0.eventually h₂.smooth] with p hp hq using hq.comp p.2 hp
  · filter_upwards [h.smooth_lim, hg.eventually h₂.smooth_lim] with p hp hq using hq.comp p hp
  · have e1 : ∀ᶠ p in l ×ˢ 𝓝 y, iteratedFDeriv ℝ i (fun x => f₂ p.1 (f p.1 x)) p.2 =
        ∑ c : OrderedFinpartition i, c.compAlongOrderedFinpartitionL ℝ E F G
          (iteratedFDeriv ℝ c.length (f₂ p.1) (f p.1 p.2))
          fun j => iteratedFDeriv ℝ (c.partSize j) (f p.1) p.2 := by
      filter_upwards [h.smooth, h0.eventually h₂.smooth] with p hp hq
      exact iteratedFDeriv_comp (n := ∞) hq hp (by exact_mod_cast le_top)
    have e2 : iteratedFDeriv ℝ i (fun x => g₂ (g x)) y =
        ∑ c : OrderedFinpartition i, c.compAlongOrderedFinpartitionL ℝ E F G
          (iteratedFDeriv ℝ c.length g₂ (g y)) fun j => iteratedFDeriv ℝ (c.partSize j) g y :=
      iteratedFDeriv_comp (n := ∞) h₂.smooth_lim.self_of_nhds h.smooth_lim.self_of_nhds
        (by exact_mod_cast le_top)
    rw [e2]
    refine Tendsto.congr' (e1.mono fun _ h => h.symm) (tendsto_finsetSum _ fun c _ => ?_)
    have a1 : Tendsto (fun p : ι × E => iteratedFDeriv ℝ c.length (f₂ p.1) (f p.1 p.2))
        (l ×ˢ 𝓝 y) (𝓝 (iteratedFDeriv ℝ c.length g₂ (g y))) :=
      (h₂.tendsto c.length ((Nat.cast_le.2 c.length_le).trans hi)).comp h0
    have a2 : Tendsto (fun p : ι × E => fun j => iteratedFDeriv ℝ (c.partSize j) (f p.1) p.2)
        (l ×ˢ 𝓝 y) (𝓝 fun j => iteratedFDeriv ℝ (c.partSize j) g y) :=
      tendsto_pi_nhds.2 fun j =>
        h.tendsto _ ((Nat.cast_le.2 (c.partSize_le j)).trans hi)
    have a3 : Continuous fun q : (F [×c.length]→L[ℝ] G) × (∀ j, E [×c.partSize j]→L[ℝ] F) =>
        c.compAlongOrderedFinpartitionL ℝ E F G q.1 q.2 :=
      ((c.compAlongOrderedFinpartitionL ℝ E F G).continuous.comp continuous_fst).eval continuous_snd
    exact (a3.tendsto _).comp (a1.prodMk_nhds a2)

theorem prodMk {f₂ : ι → E → G} {g₂ : E → G} (h : PointJetConv N l f g y) (h₂ : PointJetConv N l f₂ g₂ y) :
    PointJetConv N l (fun n x => (f n x, f₂ n x)) (fun x => (g x, g₂ x)) y := by
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · filter_upwards [h.smooth, h₂.smooth] with p hp hq using hp.prodMk hq
  · filter_upwards [h.smooth_lim, h₂.smooth_lim] with p hp hq using hp.prodMk hq
  · have hi' : ((i : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have e1 : ∀ᶠ p in l ×ˢ 𝓝 y, iteratedFDeriv ℝ i (fun x => (f p.1 x, f₂ p.1 x)) p.2 =
        (iteratedFDeriv ℝ i (f p.1) p.2).prod (iteratedFDeriv ℝ i (f₂ p.1) p.2) := by
      filter_upwards [h.smooth, h₂.smooth] with p hp hq using iteratedFDeriv_prodMk hp hq hi'
    rw [show iteratedFDeriv ℝ i (fun x => (g x, g₂ x)) y = _ from
      iteratedFDeriv_prodMk h.smooth_lim.self_of_nhds h₂.smooth_lim.self_of_nhds hi']
    refine Tendsto.congr' (e1.mono fun _ h => h.symm) ?_
    exact ((ContinuousMultilinearMap.prodL ℝ (fun _ : Fin i => E) F G).continuous.tendsto _).comp
      ((h.tendsto i hi).prodMk_nhds (h₂.tendsto i hi))

/-- The derivatives converge. -/
theorem fderiv {n : ℕ} (h : PointJetConv (n + 1 : ℕ) l f g y) :
    PointJetConv n l (fun k => _root_.fderiv ℝ (f k)) (_root_.fderiv ℝ g) y := by
  have hs : ∀ {u : E → F} {x : E}, ContDiffAt ℝ ∞ u x → ContDiffAt ℝ ∞ (_root_.fderiv ℝ u) x :=
    fun hu => hu.fderiv_right (by simp)
  refine ⟨h.smooth.mono fun p hp => hs hp, h.smooth_lim.mono fun p hp => hs hp, fun i hi => ?_⟩
  have e : ∀ (u : E → F) (x : E), iteratedFDeriv ℝ i (_root_.fderiv ℝ u) x =
      continuousMultilinearCurryRightEquiv' ℝ i E F (iteratedFDeriv ℝ (i + 1) u x) := fun u x => by
    rw [iteratedFDeriv_succ_eq_comp_right]
    simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  simp only [e]
  exact ((continuousMultilinearCurryRightEquiv' ℝ i E F).continuous.tendsto _).comp
    (h.tendsto (i + 1) (by exact_mod_cast Nat.add_le_add_right (by exact_mod_cast hi) 1))

/-- Convergence of the values and of the derivatives. -/
theorem of_fderiv {n : ℕ} (hs : ∀ᶠ p in l ×ˢ 𝓝 y, ContDiffAt ℝ ∞ (f p.1) p.2)
    (hg : ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y')
    (h0 : Tendsto (fun p : ι × E => f p.1 p.2) (l ×ˢ 𝓝 y) (𝓝 (g y)))
    (h1 : PointJetConv n l (fun k => _root_.fderiv ℝ (f k)) (_root_.fderiv ℝ g) y) :
    PointJetConv (n + 1 : ℕ) l f g y := by
  refine ⟨hs, hg, fun i hi => ?_⟩
  rcases i with _ | i
  · rw [tendsto_iff_norm_sub_tendsto_zero] at h0 ⊢
    refine h0.congr fun p => ?_
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]
  · simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
    exact ((continuousMultilinearCurryRightEquiv' ℝ i E F).symm.continuous.tendsto _).comp
      (h1.tendsto i (by exact_mod_cast Nat.le_of_succ_le_succ (by exact_mod_cast hi)))

lemma zero_of_tendsto (hs : ∀ᶠ p in l ×ˢ 𝓝 y, ContDiffAt ℝ ∞ (f p.1) p.2)
    (hg : ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y')
    (h0 : Tendsto (fun p : ι × E => f p.1 p.2) (l ×ˢ 𝓝 y) (𝓝 (g y))) :
    PointJetConv (0 : ℕ) l f g y := by
  refine ⟨hs, hg, fun i hi => ?_⟩
  obtain rfl : i = 0 := by exact_mod_cast (le_antisymm hi (by simp) : (i : ℕ∞) = 0)
  rw [tendsto_iff_norm_sub_tendsto_zero] at h0 ⊢
  refine h0.congr fun p => ?_
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]

/-- Composition with a fixed smooth map. -/
theorem smooth_comp {g₂ : F → G} (h₂ : ∀ᶠ x in 𝓝 (g y), ContDiffAt ℝ ∞ g₂ x)
    (h : PointJetConv N l f g y) : PointJetConv N l (fun n x => g₂ (f n x)) (fun x => g₂ (g x)) y :=
  (PointJetConv.const h₂).comp h

theorem comp_smooth {f₂ : ι → F → G} {g₂ : F → G} (h₂ : PointJetConv N l f₂ g₂ (g y))
    (h : ∀ᶠ x in 𝓝 y, ContDiffAt ℝ ∞ g x) :
    PointJetConv N l (fun n x => f₂ n (g x)) (fun x => g₂ (g x)) y :=
  h₂.comp (PointJetConv.const h)

/-- **Inverse maps**: if `f_n → g` near `y`, `Dg(y)` is invertible, and `F_n`, `G` are local
inverses with `F_n → G` pointwise near `g(y)`, then `F_n → G` with all derivatives. -/
theorem symm [CompleteSpace E] {f : ι → E → F} {g : E → F} {H : ι → F → E} {K : F → E} {x : F}
    (h : PointJetConv ⊤ l f g (K x)) (hu : ∃ A : E ≃L[ℝ] F, (A : E →L[ℝ] F) = _root_.fderiv ℝ g (K x))
    (hs : ∀ᶠ p in l ×ˢ 𝓝 x, ContDiffAt ℝ ∞ (H p.1) p.2) (hK : ∀ᶠ x' in 𝓝 x, ContDiffAt ℝ ∞ K x')
    (h0 : Tendsto (fun p : ι × F => H p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (K x)))
    (hr : ∀ᶠ p in l ×ˢ 𝓝 x, f p.1 (H p.1 p.2) = p.2) (hr' : ∀ᶠ x' in 𝓝 x, g (K x') = x') :
    PointJetConv ⊤ l H K x := by
  refine of_forall_nat fun n => ?_
  induction n with
  | zero => exact zero_of_tendsto hs hK h0
  | succ n ih =>
    refine of_fderiv hs hK h0 ?_
    -- the derivative of the inverse
    have key : ∀ {u : E → F} {v : F → E} {z : F}, ContDiffAt ℝ ∞ v z → ContDiffAt ℝ ∞ u (v z) →
        (∀ᶠ z' in 𝓝 z, u (v z') = z') → (∃ A : E ≃L[ℝ] F, (A : E →L[ℝ] F) = _root_.fderiv ℝ u (v z)) →
        _root_.fderiv ℝ v z = ContinuousLinearMap.inverse (_root_.fderiv ℝ u (v z)) := by
      rintro u v z hv huv hz ⟨A, hA⟩
      have d1 := (huv.differentiableAt (by simp)).hasFDerivAt.comp z
        (hv.differentiableAt (by simp)).hasFDerivAt
      have d2 : HasFDerivAt (u ∘ v) (ContinuousLinearMap.id ℝ F) z :=
        (hasFDerivAt_id z).congr_of_eventuallyEq hz
      have d3 := d1.unique d2
      rw [← hA] at d3 ⊢
      rw [ContinuousLinearMap.inverse_equiv]
      ext w
      have := congrArg (fun T : F →L[ℝ] F => A.symm (T w)) d3
      simpa using this
    obtain ⟨A, hA⟩ := hu
    have hu' : ∀ᶠ B in 𝓝 (_root_.fderiv ℝ g (K x)), (∃ A : E ≃L[ℝ] F, (A : E →L[ℝ] F) = B) ∧
        ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] F) → (F →L[ℝ] E)) B := by
      rw [← hA]
      filter_upwards [ContinuousLinearEquiv.nhds A] with B hB
      obtain ⟨A', rfl⟩ := hB
      exact ⟨⟨A', rfl⟩, contDiffAt_map_inverse A'⟩
    have hf1 : PointJetConv n l (fun k => _root_.fderiv ℝ (f k)) (_root_.fderiv ℝ g) (K x) :=
      (h.mono le_top).fderiv
    have h2 : PointJetConv n l (fun k x => _root_.fderiv ℝ (f k) (H k x))
        (fun x => _root_.fderiv ℝ g (K x)) x := hf1.comp ih
    have h3 := PointJetConv.smooth_comp (g := fun x => _root_.fderiv ℝ g (K x)) (y := x)
      (hu'.mono fun B hB => hB.2) h2
    have hKc : ContinuousAt K x := hK.self_of_nhds.continuousAt
    refine h3.congr ?_ ?_
    · have h4 : Tendsto (fun p : ι × F => (p.1, H p.1 p.2)) (l ×ˢ 𝓝 x) (l ×ˢ 𝓝 (K x)) :=
        tendsto_fst.prodMk h0
      have hr2 := eventuallyEq_nhds_of_prod (f := fun k x => f k (H k x)) (f' := fun _ x => x) hr
      filter_upwards [hs, h4.eventually h.smooth, hr2, h2.tendsto_zero.eventually hu'] with p a b c d
      exact key a b c d.1
    · filter_upwards [hK, hKc.eventually h.smooth_lim, hr'.eventually_nhds,
        h2.smooth_lim.self_of_nhds.continuousAt.eventually hu'] with p a b c d
      exact key a b c d.1

end PointJetConv

/-- Uniform convergence of all derivatives on a neighbourhood. -/
lemma pointJetConv_of_tendstoUniformlyOn {f : ℕ → E → F} {g : E → F} {y : E} {U : Set E} (hU : U ∈ 𝓝 y)
    (hs : ∀ᶠ p in atTop ×ˢ 𝓝 y, ContDiffAt ℝ ∞ (f p.1) p.2)
    (hg : ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y')
    (h : ∀ n : ℕ, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ n (f k)) (iteratedFDeriv ℝ n g)
      atTop U) : PointJetConv ⊤ atTop f g y := by
  refine ⟨hs, hg, fun i _ => ?_⟩
  have h1 : ContinuousAt (iteratedFDeriv ℝ i g) y :=
    (hg.self_of_nhds.iteratedFDeriv_right (m := 0) (i := i) (by exact_mod_cast le_top)).continuousAt
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h2 := Metric.tendstoUniformlyOn_iff.1 (h i) (ε / 2) (by positivity)
  have h3 := Metric.tendsto_nhds.1 h1.tendsto (ε / 2) (by positivity)
  filter_upwards [tendsto_fst.eventually h2, tendsto_snd.eventually h3,
    tendsto_snd.eventually hU] with p a b c
  calc _ ≤ dist (iteratedFDeriv ℝ i (f p.1) p.2) (iteratedFDeriv ℝ i g p.2) + _ := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact a _ c) b
    _ = ε := by ring

/-- Convergence at every point of a compact set is uniform. -/
lemma tendstoUniformlyOn_of_prod {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {f : ι → X → Y} {g : X → Y} {K : Set X} (hK : IsCompact K) (hg : ContinuousOn g K)
    (h : ∀ y ∈ K, Tendsto (fun p : ι × X => f p.1 p.2) (l ×ˢ 𝓝 y) (𝓝 (g y))) :
    TendstoUniformlyOn f g l K := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK,
    tendstoLocallyUniformlyOn_iff_filter]
  intro y hy
  rw [Metric.tendstoUniformlyOnFilter_iff]
  intro ε hε
  have h2 := (Metric.tendsto_nhds.1 (h y hy) (ε / 2) (by positivity)).filter_mono
    (Filter.prod_mono le_rfl (nhdsWithin_le_nhds (s := K)))
  have h3 := Metric.tendsto_nhds.1 (hg y hy).tendsto (ε / 2) (by positivity)
  filter_upwards [h2, tendsto_snd.eventually h3] with p a b
  calc _ ≤ _ + dist (g y) (f p.1 p.2) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add b (by rw [dist_comm]; exact a)
    _ = ε := by ring

lemma PointJetConv.tendstoUniformlyOn {f : ι → E → F} {g : E → F} {K : Set E} (hK : IsCompact K)
    (h : ∀ y ∈ K, PointJetConv ⊤ l f g y) (i : ℕ) :
    TendstoUniformlyOn (fun k => iteratedFDeriv ℝ i (f k)) (iteratedFDeriv ℝ i g) l K :=
  tendstoUniformlyOn_of_prod hK (fun y hy => ((h y hy).smooth_lim.self_of_nhds.iteratedFDeriv_right
    (m := 0) (i := i) (by exact_mod_cast le_top)).continuousAt.continuousWithinAt)
    fun y hy => (h y hy).tendsto i le_top

end Vector

/-! ## 2. Maps between manifolds -/

section Manifold

variable {ι : Type*} {l : Filter ι}
  {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  {M₁ M₂ M₃ : Type*} [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [TopologicalSpace M₂]
  [ChartedSpace E₂ M₂] [TopologicalSpace M₃] [ChartedSpace E₃ M₃]

variable (E₁ E₂) in
/-- **Convergence of maps between manifolds with all derivatives**, at the point `x`: the values
converge, jointly in the index and the point, and so do all derivatives in charts. -/
structure SmoothConvAt (l : Filter ι) (f : ι → M₁ → M₂) (g : M₁ → M₂) (x : M₁) : Prop where
  cont : ContinuousAt g x
  tendsto : Tendsto (fun p : ι × M₁ => f p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (g x))
  jet : PointJetConv ⊤ l (fun n y => chartAt E₂ (g x) (f n ((chartAt E₁ x).symm y)))
    (fun y => chartAt E₂ (g x) (g ((chartAt E₁ x).symm y))) (chartAt E₁ x x)

lemma tendsto_chart_symm_nhds (x : M₁) :
    Tendsto (chartAt E₁ x).symm (𝓝 (chartAt E₁ x x)) (𝓝 x) := by
  have := ((chartAt E₁ x).continuousAt_symm (mem_chart_target E₁ x)).tendsto
  rwa [(chartAt E₁ x).left_inv (mem_chart_source E₁ x)] at this

lemma tendsto_chart_symm (l : Filter ι) (x : M₁) :
    Tendsto (fun p : ι × E₁ => (p.1, (chartAt E₁ x).symm p.2)) (l ×ˢ 𝓝 (chartAt E₁ x x))
      (l ×ˢ 𝓝 x) := tendsto_id.prodMap (tendsto_chart_symm_nhds x)

namespace SmoothConvAt

variable {f f' : ι → M₁ → M₂} {g g' : M₁ → M₂} {x : M₁}

lemma congr (h : SmoothConvAt E₁ E₂ l f g x) (hf : ∀ᶠ p in l ×ˢ 𝓝 x, f' p.1 p.2 = f p.1 p.2)
    (hg : g' =ᶠ[𝓝 x] g) : SmoothConvAt E₁ E₂ l f' g' x := by
  have h0 : g' x = g x := hg.self_of_nhds
  refine ⟨h.cont.congr hg.symm, ?_, ?_⟩
  · rw [h0]; exact h.tendsto.congr' (hf.mono fun _ h => h.symm)
  · rw [h0]
    refine h.jet.congr ?_ ?_
    · filter_upwards [(tendsto_chart_symm l x).eventually hf] with p hp
      exact congrArg _ hp
    · filter_upwards [(tendsto_chart_symm_nhds x).eventually hg] with p hp
      exact congrArg _ hp

/-- A sequence of indices. -/
lemma comp_index {κ : Type*} {l' : Filter κ} (h : SmoothConvAt E₁ E₂ l f g x) {φ : κ → ι}
    (hφ : Tendsto φ l' l) : SmoothConvAt E₁ E₂ l' (fun k => f (φ k)) g x :=
  ⟨h.cont, h.tendsto.comp (hφ.prodMap tendsto_id), h.jet.comp_index hφ⟩

theorem comp {f₂ : ι → M₂ → M₃} {g₂ : M₂ → M₃} (h₂ : SmoothConvAt E₂ E₃ l f₂ g₂ (g x))
    (h : SmoothConvAt E₁ E₂ l f g x) :
    SmoothConvAt E₁ E₃ l (fun n y => f₂ n (f n y)) (fun y => g₂ (g y)) x := by
  have h0 : Tendsto (fun p : ι × M₁ => (p.1, f p.1 p.2)) (l ×ˢ 𝓝 x) (l ×ˢ 𝓝 (g x)) :=
    tendsto_fst.prodMk h.tendsto
  have hs : (chartAt E₂ (g x)).source ∈ 𝓝 (g x) := chart_source_mem_nhds _ _
  have e0 : g ((chartAt E₁ x).symm (chartAt E₁ x x)) = g x := by
    rw [(chartAt E₁ x).left_inv (mem_chart_source E₁ x)]
  have hx := tendsto_chart_symm_nhds (E₁ := E₁) x
  refine ⟨h₂.cont.comp h.cont, h₂.tendsto.comp h0, ?_⟩
  have h3 := PointJetConv.comp (y := chartAt E₁ x x)
    (g := fun y => chartAt E₂ (g x) (g ((chartAt E₁ x).symm y))) (by rw [e0]; exact h₂.jet) h.jet
  refine h3.congr ?_ ?_
  · filter_upwards [(tendsto_chart_symm l x).eventually (h.tendsto.eventually hs)] with p hp
    rw [(chartAt E₂ (g x)).left_inv hp]
  · filter_upwards [hx.eventually (h.cont.eventually hs)] with p hp
    rw [(chartAt E₂ (g x)).left_inv hp]

end SmoothConvAt

/-- Between vector spaces the charts are the identity. -/
theorem smoothConvAt_iff_pointJetConv {f : ι → E₁ → E₂} {g : E₁ → E₂} {x : E₁} :
    SmoothConvAt E₁ E₂ l f g x ↔ PointJetConv ⊤ l f g x := by
  constructor
  · intro h
    exact h.jet
  · intro h
    exact ⟨h.smooth_lim.self_of_nhds.continuousAt, h.tendsto_zero, h⟩

section Smooth

variable [IsManifold 𝓘(ℝ, E₁) ∞ M₁] [IsManifold 𝓘(ℝ, E₂) ∞ M₂]

/-- A smooth map read in the charts. -/
lemma contDiffAt_read {g : M₁ → M₂} {x : M₁} {q : M₂} {y : E₁} (hy : y ∈ (chartAt E₁ x).target)
    (hq : g ((chartAt E₁ x).symm y) ∈ (chartAt E₂ q).source)
    (h : ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ g ((chartAt E₁ x).symm y)) :
    ContDiffAt ℝ ∞ (fun y => chartAt E₂ q (g ((chartAt E₁ x).symm y))) y := by
  rw [← contMDiffAt_iff_contDiffAt]
  have h1 : ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) ∞ (chartAt E₁ x).symm y :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E₁)) (n := ∞) (x := x)).contMDiffAt
      ((chartAt E₁ x).open_target.mem_nhds hy)
  have h2 : ContMDiffAt 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) ∞ (chartAt E₂ q) (g ((chartAt E₁ x).symm y)) :=
    (contMDiffOn_chart (I := 𝓘(ℝ, E₂)) (n := ∞) (x := q)).contMDiffAt
      ((chartAt E₂ q).open_source.mem_nhds hq)
  exact h2.comp y (h.comp y h1)

theorem smoothConvAt_const {g : M₁ → M₂} {x : M₁}
    (h : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ g y) :
    SmoothConvAt E₁ E₂ l (fun _ => g) g x := by
  have hc : ContinuousAt g x := h.self_of_nhds.continuousAt
  refine ⟨hc, hc.tendsto.comp tendsto_snd, PointJetConv.const ?_⟩
  have hx := tendsto_chart_symm_nhds (E₁ := E₁) x
  filter_upwards [hx.eventually h, hx.eventually (hc.eventually (chart_source_mem_nhds E₂ (g x))),
    chart_target_mem_nhds E₁ x] with y h1 h2 h3
  exact contDiffAt_read h3 h2 h1

/-- Convergence follows from the convergence of the readings through local inverses. -/
theorem smoothConvAt_of_read {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {f : ι → M₁ → M₂} {g : M₁ → M₂} {x : M₁}
    (φ : OpenPartialHomeomorph M₁ F₁) (ψ : OpenPartialHomeomorph M₂ F₂) (hx : x ∈ φ.source)
    (hgx : g x ∈ ψ.source) (hφ : ∀ y ∈ φ.source, ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, F₁) ∞ φ y)
    (hψ : ∀ z ∈ ψ.target, ContMDiffAt 𝓘(ℝ, F₂) 𝓘(ℝ, E₂) ∞ ψ.symm z)
    (hc : ContinuousAt g x) (hf : ∀ᶠ p in l ×ˢ 𝓝 x, f p.1 p.2 ∈ ψ.source)
    (h : PointJetConv ⊤ l (fun n y => ψ (f n (φ.symm y))) (fun y => ψ (g (φ.symm y))) (φ x)) :
    SmoothConvAt E₁ E₂ l f g x := by
  have h1 : SmoothConvAt E₁ F₁ l (fun _ => φ) φ x := smoothConvAt_const
    (Filter.mem_of_superset (φ.open_source.mem_nhds hx) hφ)
  have h2 := (smoothConvAt_iff_pointJetConv.2 h).comp h1
  have e : ψ (g (φ.symm (φ x))) = ψ (g x) := by rw [φ.left_inv hx]
  have h3 : SmoothConvAt F₂ E₂ l (fun _ => ψ.symm) ψ.symm (ψ (g (φ.symm (φ x)))) :=
    smoothConvAt_const (by
      rw [e]
      exact Filter.mem_of_superset (ψ.open_target.mem_nhds (ψ.map_source hgx)) hψ)
  refine (h3.comp (g := fun y => ψ (g (φ.symm (φ y)))) h2).congr ?_ ?_
  · filter_upwards [hf, eventually_snd (φ.open_source.mem_nhds hx)] with p hp hp'
    rw [φ.left_inv hp', ψ.left_inv hp]
  · filter_upwards [hc.eventually (ψ.open_source.mem_nhds hgx), φ.open_source.mem_nhds hx]
      with p hp hp'
    rw [φ.left_inv hp', ψ.left_inv hp]

end Smooth

end Manifold

/-! ## 3. The convergence of `HolomorphicLimits` -/

section Hol

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- The convergence of `HolomorphicLimits` in the present form. -/
theorem SmoothLocConv.smoothConvAt {u : ℕ → ℂ → Q} {v : ℂ → Q} {O : Set ℂ}
    (h : SmoothLocConv E u v O) {z : ℂ} (hz : z ∈ O)
    (hu : ∀ᶠ p in atTop ×ˢ 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (u p.1) p.2)
    (hv : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ v y) : SmoothConvAt ℂ E atTop u v z := by
  obtain ⟨q, r, hr, hrO, h1, h2, h3⟩ := h z hz
  have hb : ball z r ∈ 𝓝 z := ball_mem_nhds z hr
  have hsrc : ∀ᶠ p in atTop ×ˢ 𝓝 z, u p.1 p.2 ∈ (chartAt E q).source := by
    filter_upwards [tendsto_fst.eventually h2, tendsto_snd.eventually hb] with p a b using a b
  refine smoothConvAt_of_read (OpenPartialHomeomorph.refl ℂ) (chartAt E q) (mem_univ _)
    (h1 (mem_ball_self hr)) (fun y _ => contMDiffAt_id) (fun x hx =>
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞) (x := q)).contMDiffAt
        ((chartAt E q).open_target.mem_nhds hx)) hv.self_of_nhds.continuousAt hsrc ?_
  refine pointJetConv_of_tendstoUniformlyOn hb ?_ ?_ h3
  · filter_upwards [hsrc, hu] with p a b
    exact contDiffAt_read (g := u p.1) (x := z) (mem_univ _) a b
  · filter_upwards [hv, hb] with p a b
    exact contDiffAt_read (g := v) (x := z) (mem_univ _) (h1 b) a

end Hol

end GWMemoir.General
