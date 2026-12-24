import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Convergence of smooth maps with all derivatives

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179: the convergence in `C^∞_loc`
used in §2.1 (the `C^∞`-topology on the almost complex structures), Lemma 3.4 and Appendix 5.2.

For maps `F_i : V → W` between normed spaces, a filter `l` on the index set and a point `z`,

* `JetTend l n F F₀ z`: the derivatives of `F_i` of order at most `n` at `y` converge to those of `F₀` at
  `z` as `i → l`, `y → z`;
* **`SmoothConv l F F₀ z`**: the maps are smooth near `z` and `JetTend` holds for every `n`.

On an open set this is the locally uniform convergence of all derivatives.

## Main results

* `SmoothConv.congr`, `SmoothConv.const`, `SmoothConv.fderiv`;
* **`SmoothConv.bilinear`**, `SmoothConv.comp_left` (composition with a fixed smooth map of the
  values), `SmoothConv.comp_right` (composition with a fixed smooth map of the variables);
* `SmoothConv.iteratedFDeriv`, `smoothConv_of_iteratedFDeriv`: the description by `iteratedFDeriv`;
* `SmoothConv.eventually_norm_le`: uniform bounds on compact sets for a limit which vanishes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace GWMemoir.General

variable {ι : Type*} {l : Filter ι} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {z : V}

/-- A property which holds for `i → l`, `y → z` holds near `y`. -/
lemma eventually_prod_nhds {P : ι → V → Prop} (h : ∀ᶠ p in l ×ˢ 𝓝 z, P p.1 p.2) :
    ∀ᶠ p in l ×ˢ 𝓝 z, ∀ᶠ y in 𝓝 p.2, P p.1 y := by
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 h
  exact eventually_prod_iff.2 ⟨A, hA, _, hB.eventually_nhds, fun ha _ hb =>
    hb.mono fun _ hy => hAB ha hy⟩

/-- The derivatives of order at most `n` converge. -/
def JetTend (l : Filter ι) : ℕ → ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W],
    (ι → V → W) → (V → W) → V → Prop
  | 0, _, _, _, F, F₀, z => Tendsto (fun p : ι × V => F p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (F₀ z))
  | n + 1, _, _, _, F, F₀, z => Tendsto (fun p : ι × V => F p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (F₀ z)) ∧
      JetTend l n (fun i => fderiv ℝ (F i)) (fderiv ℝ F₀) z

namespace JetTend

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F G : ι → V → W} {F₀ G₀ : V → W}
  {n : ℕ}

lemma tendsto (h : JetTend l n F F₀ z) :
    Tendsto (fun p : ι × V => F p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (F₀ z)) := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

lemma pred : ∀ {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ι → V → W}
    {F₀ : V → W}, JetTend l (n + 1) F F₀ z → JetTend l n F F₀ z
  | 0, _, _, _, _, _, h => h.1
  | _ + 1, _, _, _, _, _, h => ⟨h.1, h.2.pred⟩

lemma congr : ∀ {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F G : ι → V → W}
    {F₀ G₀ : V → W}, JetTend l n F F₀ z → (∀ᶠ p in l ×ˢ 𝓝 z, F p.1 p.2 = G p.1 p.2) →
      F₀ =ᶠ[𝓝 z] G₀ → JetTend l n G G₀ z
  | 0, _, _, _, _, _, _, _, h, h1, h2 => by
    rw [JetTend, ← h2.eq_of_nhds]; exact Tendsto.congr' h1 h
  | n + 1, _, _, _, F, G, _, _, h, h1, h2 => by
    refine ⟨by rw [← h2.eq_of_nhds]; exact Tendsto.congr' h1 h.1, h.2.congr ?_ h2.fderiv⟩
    exact (eventually_prod_nhds (P := fun i y => F i y = G i y) h1).mono fun p hp =>
      Filter.EventuallyEq.fderiv_eq hp

lemma add : ∀ {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F G : ι → V → W}
    {F₀ G₀ : V → W}, (∀ᶠ p in l ×ˢ 𝓝 z, ContDiffAt ℝ n (F p.1) p.2) →
      (∀ᶠ p in l ×ˢ 𝓝 z, ContDiffAt ℝ n (G p.1) p.2) →
      (∀ᶠ y in 𝓝 z, ContDiffAt ℝ n F₀ y) → (∀ᶠ y in 𝓝 z, ContDiffAt ℝ n G₀ y) →
      JetTend l n F F₀ z → JetTend l n G G₀ z →
      JetTend l n (fun i y => F i y + G i y) (fun y => F₀ y + G₀ y) z
  | 0, _, _, _, _, _, _, _, _, _, _, _, h, h' => Tendsto.add h h'
  | n + 1, _, _, _, F, G, F₀, G₀, s1, s2, s3, s4, h, h' => by
    refine ⟨h.1.add h'.1, ?_⟩
    have e : ((n + 1 : ℕ) : WithTop ℕ∞) = n + 1 := by push_cast; rfl
    have ne : ((n + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
    refine JetTend.congr (JetTend.add (s1.mono fun p hp => hp.fderiv_right e.ge)
      (s2.mono fun p hp => hp.fderiv_right e.ge) (s3.mono fun p hp => hp.fderiv_right e.ge)
      (s4.mono fun p hp => hp.fderiv_right e.ge) h.2 h'.2) ?_ ?_
    · filter_upwards [s1, s2] with p a b
      exact (fderiv_fun_add (a.differentiableAt ne) (b.differentiableAt ne)).symm
    · filter_upwards [s3, s4] with p a b
      exact (fderiv_fun_add (a.differentiableAt ne) (b.differentiableAt ne)).symm

lemma bilinear : ∀ {n : ℕ} {W W₁ W₂ : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    (B : W₁ →L[ℝ] W₂ →L[ℝ] W) {F : ι → V → W₁} {G : ι → V → W₂}
    {F₀ : V → W₁} {G₀ : V → W₂}, (∀ᶠ p in l ×ˢ 𝓝 z, ContDiffAt ℝ n (F p.1) p.2) →
      (∀ᶠ p in l ×ˢ 𝓝 z, ContDiffAt ℝ n (G p.1) p.2) →
      (∀ᶠ y in 𝓝 z, ContDiffAt ℝ n F₀ y) → (∀ᶠ y in 𝓝 z, ContDiffAt ℝ n G₀ y) →
      JetTend l n F F₀ z → JetTend l n G G₀ z →
      JetTend l n (fun i y => B (F i y) (G i y)) (fun y => B (F₀ y) (G₀ y)) z
  | 0, _, _, _, _, _, _, _, _, _, B, _, _, _, _, _, _, _, _, h, h' =>
    (B.continuous₂.tendsto (_, _)).comp (h.prodMk_nhds h')
  | n + 1, _, _, _, _, _, _, _, _, _, B, F, G, F₀, G₀, s1, s2, s3, s4, h, h' => by
    refine ⟨(B.continuous₂.tendsto (_, _)).comp (h.1.prodMk_nhds h'.1), ?_⟩
    have e : ((n + 1 : ℕ) : WithTop ℕ∞) = n + 1 := by push_cast; rfl
    have le : (n : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ n
    have ne : ((n + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
    have a1 := s1.mono fun p hp => ContDiffAt.of_le hp le
    have a2 := s2.mono fun p hp => ContDiffAt.of_le hp le
    have a3 := s3.mono fun p hp => ContDiffAt.of_le hp le
    have a4 := s4.mono fun p hp => ContDiffAt.of_le hp le
    have b1 := s1.mono fun p hp => ContDiffAt.fderiv_right hp e.ge
    have b2 := s2.mono fun p hp => ContDiffAt.fderiv_right hp e.ge
    have b3 := s3.mono fun p hp => ContDiffAt.fderiv_right hp e.ge
    have b4 := s4.mono fun p hp => ContDiffAt.fderiv_right hp e.ge
    refine JetTend.congr (JetTend.add ?_ ?_ ?_ ?_
      (JetTend.bilinear (ContinuousLinearMap.precompR V B) a1 b2 a3 b4 h.pred h'.2)
      (JetTend.bilinear (ContinuousLinearMap.precompL V B) b1 a2 b3 a4 h.2 h'.pred)) ?_ ?_
    · filter_upwards [a1, b2] with p a b
      exact ((ContinuousLinearMap.contDiff _).contDiffAt.comp p.2 a).clm_apply b
    · filter_upwards [b1, a2] with p a b
      exact ((ContinuousLinearMap.contDiff _).contDiffAt.comp p.2 a).clm_apply b
    · filter_upwards [a3, b4] with p a b
      exact ((ContinuousLinearMap.contDiff _).contDiffAt.comp p a).clm_apply b
    · filter_upwards [b3, a4] with p a b
      exact ((ContinuousLinearMap.contDiff _).contDiffAt.comp p a).clm_apply b
    · filter_upwards [s1, s2] with p a b
      exact (B.fderiv_of_bilinear (a.differentiableAt ne) (b.differentiableAt ne)).symm
    · filter_upwards [s3, s4] with p a b
      exact (B.fderiv_of_bilinear (a.differentiableAt ne) (b.differentiableAt ne)).symm

/-- Constant sequences. -/
lemma const : ∀ {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F₀ : V → W},
    (∀ᶠ y in 𝓝 z, ContDiffAt ℝ n F₀ y) → JetTend l n (fun _ => F₀) F₀ z
  | 0, _, _, _, _, h => h.self_of_nhds.continuousAt.tendsto.comp tendsto_snd
  | n + 1, _, _, _, _, h => by
    have e : ((n + 1 : ℕ) : WithTop ℕ∞) = n + 1 := by push_cast; rfl
    exact ⟨h.self_of_nhds.continuousAt.tendsto.comp tendsto_snd,
      const (h.mono fun p hp => hp.fderiv_right e.ge)⟩

/-- **Composition with a fixed map of the values.** -/
lemma comp_left : ∀ {n : ℕ} {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] {F : ι → V → W} {F₀ : V → W} {g : W → W'},
    (∀ᶠ p in l ×ˢ 𝓝 z, ContDiffAt ℝ n (F p.1) p.2) → (∀ᶠ y in 𝓝 z, ContDiffAt ℝ n F₀ y) →
    (∀ᶠ w in 𝓝 (F₀ z), ContDiffAt ℝ n g w) → JetTend l n F F₀ z →
    JetTend l n (fun i y => g (F i y)) (fun y => g (F₀ y)) z
  | 0, _, _, _, _, _, _, _, _, _, _, _, s3, h => s3.self_of_nhds.continuousAt.tendsto.comp h
  | n + 1, W, W', _, _, _, _, F, F₀, g, s1, s2, s3, h => by
    have e : ((n + 1 : ℕ) : WithTop ℕ∞) = n + 1 := by push_cast; rfl
    have le : (n : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ n
    have ne : ((n + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
    refine ⟨s3.self_of_nhds.continuousAt.tendsto.comp h.1, ?_⟩
    have a1 := s1.mono fun p hp => ContDiffAt.of_le hp le
    have a2 := s2.mono fun p hp => ContDiffAt.of_le hp le
    have a3 := s3.mono fun p hp => ContDiffAt.fderiv_right hp e.ge
    have b1 := s1.mono fun p hp => ContDiffAt.fderiv_right hp e.ge
    have b2 := s2.mono fun p hp => ContDiffAt.fderiv_right hp e.ge
    have c2 := s2.self_of_nhds.continuousAt
    have h1 := comp_left a1 a2 a3 h.pred
    refine JetTend.congr (JetTend.bilinear (ContinuousLinearMap.compL ℝ V W W') ?_ b1 ?_ b2 h1 h.2)
      ?_ ?_
    · filter_upwards [a1, h.1.eventually a3] with p a b using b.comp p.2 a
    · filter_upwards [a2, c2.eventually a3] with p a b using b.comp p a
    · filter_upwards [s1, h.1.eventually s3] with p a b
      exact (fderiv_comp p.2 (b.differentiableAt ne) (a.differentiableAt ne)).symm
    · filter_upwards [s2, c2.eventually s3] with p a b
      exact (fderiv_comp p (b.differentiableAt ne) (a.differentiableAt ne)).symm

/-- **Composition with a fixed map of the variables.** -/
lemma comp_right {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {τ : V' → V} {z' : V'} :
    ∀ {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ι → V → W} {F₀ : V → W},
    (∀ᶠ y in 𝓝 z', ContDiffAt ℝ n τ y) → (∀ᶠ p in l ×ˢ 𝓝 (τ z'), ContDiffAt ℝ n (F p.1) p.2) →
    (∀ᶠ y in 𝓝 (τ z'), ContDiffAt ℝ n F₀ y) → JetTend l n F F₀ (τ z') →
    JetTend l n (fun i y => F i (τ y)) (fun y => F₀ (τ y)) z'
  | 0, _, _, _, _, _, s1, _, _, h =>
    Tendsto.comp h (tendsto_fst.prodMk (s1.self_of_nhds.continuousAt.tendsto.comp tendsto_snd))
  | n + 1, W, _, _, F, F₀, s1, s2, s3, h => by
    have e : ((n + 1 : ℕ) : WithTop ℕ∞) = n + 1 := by push_cast; rfl
    have le : (n : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ n
    have ne : ((n + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
    have c1 := s1.self_of_nhds.continuousAt
    have hT : Tendsto (fun p : ι × V' => (p.1, τ p.2)) (l ×ˢ 𝓝 z') (l ×ˢ 𝓝 (τ z')) :=
      tendsto_fst.prodMk (c1.tendsto.comp tendsto_snd)
    refine ⟨Tendsto.comp h.1 hT, ?_⟩
    have a1 := s1.mono fun p hp => ContDiffAt.of_le hp le
    have b1 := s1.mono fun p hp => ContDiffAt.fderiv_right hp e.ge
    have b2 := s2.mono fun p hp => ContDiffAt.fderiv_right hp e.ge
    have b3 := s3.mono fun p hp => ContDiffAt.fderiv_right hp e.ge
    have h1 := comp_right a1 b2 b3 h.2
    refine JetTend.congr (JetTend.bilinear (ContinuousLinearMap.compL ℝ V' V W) ?_
      (tendsto_snd.eventually b1) ?_ b1 h1 (JetTend.const b1)) ?_ ?_
    · filter_upwards [tendsto_snd.eventually a1, hT.eventually b2] with p a b using b.comp p.2 a
    · filter_upwards [a1, c1.eventually b3] with p a b using b.comp p a
    · filter_upwards [tendsto_snd.eventually s1, hT.eventually s2] with p a b
      exact (fderiv_comp p.2 (b.differentiableAt ne) (a.differentiableAt ne)).symm
    · filter_upwards [s1, c1.eventually s3] with p a b
      exact (fderiv_comp p (b.differentiableAt ne) (a.differentiableAt ne)).symm

/-- The description by `iteratedFDeriv`. -/
lemma iff_iteratedFDeriv : ∀ {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ι → V → W} {F₀ : V → W}, JetTend l n F F₀ z ↔ ∀ i ≤ n,
      Tendsto (fun p : ι × V => iteratedFDeriv ℝ i (F p.1) p.2) (l ×ˢ 𝓝 z)
        (𝓝 (iteratedFDeriv ℝ i F₀ z))
  | 0, W, _, _, F, F₀ => by
    have e : ∀ f : V → W, ∀ x, iteratedFDeriv ℝ 0 f x =
      (continuousMultilinearCurryFin0 ℝ V W).symm (f x) := fun f x => rfl
    constructor
    · intro h i hi
      obtain rfl := Nat.le_zero.1 hi
      simp only [e]
      exact ((LinearIsometryEquiv.continuous _).tendsto _).comp h
    · intro h
      have h1 := h 0 le_rfl
      simp only [e] at h1
      have h2 := ((continuousMultilinearCurryFin0 ℝ V W).continuous.tendsto _).comp h1
      simp only [LinearIsometryEquiv.apply_symm_apply] at h2
      refine h2.congr fun p => ?_
      simp
  | n + 1, W, _, _, F, F₀ => by
    have e : ∀ (i : ℕ) (f : V → W), ∀ x, iteratedFDeriv ℝ (i + 1) f x =
        (continuousMultilinearCurryRightEquiv' ℝ i V W).symm
          (iteratedFDeriv ℝ i (fun y => fderiv ℝ f y) x) := fun i f x =>
      iteratedFDeriv_succ_eq_comp_right
    have h0 := iff_iteratedFDeriv (n := 0) (F := F) (F₀ := F₀)
    have h1 := iff_iteratedFDeriv (n := n) (F := fun i => fderiv ℝ (F i)) (F₀ := fderiv ℝ F₀)
    constructor
    · intro h i hi
      cases i with
      | zero => exact h0.1 h.1 0 le_rfl
      | succ i =>
        simp only [e]
        exact ((LinearIsometryEquiv.continuous _).tendsto _).comp (h1.1 h.2 i (by omega))
    · intro h
      refine ⟨h0.2 fun i hi => h i (by omega), h1.2 fun i hi => ?_⟩
      have h2 := h (i + 1) (by omega)
      simp only [e] at h2
      have h3 := ((continuousMultilinearCurryRightEquiv' ℝ i V W).continuous.tendsto _).comp h2
      simp only [LinearIsometryEquiv.apply_symm_apply] at h3
      refine h3.congr fun p => ?_
      exact LinearIsometryEquiv.apply_symm_apply _ _

end JetTend

/-! ## Smooth convergence at a point -/

variable {W W₁ W₂ : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]

/-- **`F_i → F₀` with all derivatives** as `i → l`, near `z`. -/
structure SmoothConv (l : Filter ι) (F : ι → V → W) (F₀ : V → W) (z : V) : Prop where
  smooth : ∀ᶠ p in l ×ˢ 𝓝 z, ContDiffAt ℝ ∞ (F p.1) p.2
  smooth₀ : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ F₀ y
  tend : ∀ n, JetTend l n F F₀ z

namespace SmoothConv

variable {F G : ι → V → W} {F₀ G₀ : V → W}

private lemma le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

lemma tendsto (h : SmoothConv l F F₀ z) :
    Tendsto (fun p : ι × V => F p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (F₀ z)) := (h.tend 0).tendsto

lemma congr (h : SmoothConv l F F₀ z) (h1 : ∀ᶠ p in l ×ˢ 𝓝 z, F p.1 p.2 = G p.1 p.2)
    (h2 : F₀ =ᶠ[𝓝 z] G₀) : SmoothConv l G G₀ z where
  smooth := by
    filter_upwards [h.smooth, eventually_prod_nhds (P := fun i y => F i y = G i y) h1] with p a b
    exact a.congr_of_eventuallyEq (EventuallyEq.symm b)
  smooth₀ := by
    filter_upwards [h.smooth₀, h2.eventually_nhds] with p a b
    exact a.congr_of_eventuallyEq (EventuallyEq.symm b)
  tend n := (h.tend n).congr h1 h2

lemma const (h : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ F₀ y) : SmoothConv l (fun _ => F₀) F₀ z where
  smooth := tendsto_snd.eventually h
  smooth₀ := h
  tend n := .const (h.mono fun _ hy => hy.of_le (le_infty n))

/-- **Products.** -/
theorem bilinear (B : W₁ →L[ℝ] W₂ →L[ℝ] W) {F : ι → V → W₁} {G : ι → V → W₂} {F₀ : V → W₁}
    {G₀ : V → W₂} (h : SmoothConv l F F₀ z) (h' : SmoothConv l G G₀ z) :
    SmoothConv l (fun i y => B (F i y) (G i y)) (fun y => B (F₀ y) (G₀ y)) z where
  smooth := by
    filter_upwards [h.smooth, h'.smooth] with p a b
    exact (B.contDiff.contDiffAt.comp p.2 a).clm_apply b
  smooth₀ := by
    filter_upwards [h.smooth₀, h'.smooth₀] with p a b
    exact (B.contDiff.contDiffAt.comp p a).clm_apply b
  tend n := .bilinear B (h.smooth.mono fun _ hy => hy.of_le (le_infty n))
    (h'.smooth.mono fun _ hy => hy.of_le (le_infty n))
    (h.smooth₀.mono fun _ hy => hy.of_le (le_infty n))
    (h'.smooth₀.mono fun _ hy => hy.of_le (le_infty n)) (h.tend n) (h'.tend n)

/-- **Composition with a fixed smooth map of the values.** -/
theorem comp_left {g : W → W₁} (hg : ∀ᶠ w in 𝓝 (F₀ z), ContDiffAt ℝ ∞ g w)
    (h : SmoothConv l F F₀ z) : SmoothConv l (fun i y => g (F i y)) (fun y => g (F₀ y)) z where
  smooth := by
    filter_upwards [h.smooth, h.tendsto.eventually hg] with p a b using b.comp p.2 a
  smooth₀ := by
    filter_upwards [h.smooth₀, h.smooth₀.self_of_nhds.continuousAt.eventually hg] with p a b
      using b.comp p a
  tend n := .comp_left (h.smooth.mono fun _ hy => hy.of_le (le_infty n))
    (h.smooth₀.mono fun _ hy => hy.of_le (le_infty n))
    (hg.mono fun _ hy => hy.of_le (le_infty n)) (h.tend n)

/-- **Composition with a fixed smooth map of the variables.** -/
theorem comp_right {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {τ : V' → V} {z' : V'}
    (hτ : ∀ᶠ y in 𝓝 z', ContDiffAt ℝ ∞ τ y) (h : SmoothConv l F F₀ (τ z')) :
    SmoothConv l (fun i y => F i (τ y)) (fun y => F₀ (τ y)) z' := by
  have c1 := hτ.self_of_nhds.continuousAt
  have hT : Tendsto (fun p : ι × V' => (p.1, τ p.2)) (l ×ˢ 𝓝 z') (l ×ˢ 𝓝 (τ z')) :=
    tendsto_fst.prodMk (c1.tendsto.comp tendsto_snd)
  exact {
    smooth := by
      filter_upwards [tendsto_snd.eventually hτ, hT.eventually h.smooth] with p a b
        using b.comp p.2 a
    smooth₀ := by
      filter_upwards [hτ, c1.eventually h.smooth₀] with p a b using b.comp p a
    tend := fun n => .comp_right (hτ.mono fun _ hy => hy.of_le (le_infty n))
      (h.smooth.mono fun _ hy => hy.of_le (le_infty n))
      (h.smooth₀.mono fun _ hy => hy.of_le (le_infty n)) (h.tend n) }

theorem iteratedFDeriv (h : SmoothConv l F F₀ z) (n : ℕ) :
    Tendsto (fun p : ι × V => _root_.iteratedFDeriv ℝ n (F p.1) p.2) (l ×ˢ 𝓝 z)
      (𝓝 (_root_.iteratedFDeriv ℝ n F₀ z)) := JetTend.iff_iteratedFDeriv.1 (h.tend n) n le_rfl

/-- **Uniform bounds on compact sets** if the limit vanishes near the points of the set. -/
theorem eventually_norm_le {K : Set V} (hK : IsCompact K)
    (h : ∀ z ∈ K, SmoothConv l F (fun _ => 0) z) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ y ∈ K, ‖_root_.iteratedFDeriv ℝ n (F i) y‖ ≤ ε := by
  have h1 : {p : ι × V | ‖_root_.iteratedFDeriv ℝ n (F p.1) p.2‖ ≤ ε} ∈ l ×ˢ 𝓝ˢ K := by
    refine hK.mem_prod_nhdsSet_of_forall fun z hz => ?_
    have h2 := ((h z hz).iteratedFDeriv n).norm
    have h3 : ‖_root_.iteratedFDeriv ℝ n (fun _ : V => (0 : W)) z‖ < ε := by
      rw [iteratedFDeriv_fun_zero]; simpa using hε
    exact (h2.eventually_lt tendsto_const_nhds h3).mono fun _ hp => le_of_lt hp
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 h1
  filter_upwards [hA] with i hi y hy using hAB (mk_mem_prod hi (subset_of_mem_nhdsSet hB hy))

/-- Smoothness near compact sets. -/
theorem eventually_contDiffAt {K : Set V} (hK : IsCompact K)
    (h : ∀ z ∈ K, SmoothConv l F F₀ z) : ∀ᶠ i in l, ∀ y ∈ K, ContDiffAt ℝ ∞ (F i) y := by
  have h1 : {p : ι × V | ContDiffAt ℝ ∞ (F p.1) p.2} ∈ l ×ˢ 𝓝ˢ K :=
    hK.mem_prod_nhdsSet_of_forall fun z hz => (h z hz).smooth
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 h1
  filter_upwards [hA] with i hi y hy using hAB (mk_mem_prod hi (subset_of_mem_nhdsSet hB hy))

end SmoothConv

/-- The description of the convergence by `iteratedFDeriv`. -/
theorem smoothConv_of_iteratedFDeriv {F : ι → V → W} {F₀ : V → W}
    (h1 : ∀ᶠ p in l ×ˢ 𝓝 z, ContDiffAt ℝ ∞ (F p.1) p.2) (h2 : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ F₀ y)
    (h : ∀ n, Tendsto (fun p : ι × V => iteratedFDeriv ℝ n (F p.1) p.2) (l ×ˢ 𝓝 z)
      (𝓝 (iteratedFDeriv ℝ n F₀ z))) : SmoothConv l F F₀ z :=
  ⟨h1, h2, fun _ => JetTend.iff_iteratedFDeriv.2 fun i _ => h i⟩

end GWMemoir.General
