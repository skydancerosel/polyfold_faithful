import SFT.Building.EndForms
import SFT.Building.MapSpaceCenter
import SFT.Orbit.ComplexEmbedding
import GWMemoir.General.SobolevMultipliers
import GWMemoir.General.FormsStructureChange

/-!
# The forms of type `(0,1)` along a map into `ℝ × Q`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 to 11.3; *Polyfold and SFT Notes II*
(arXiv 1808.04939), §3.7.1 (complex coordinates); HWZ, *Applications of Polyfold Theory I*, §1.2 and §3.6, (3.7), (3.8).

`X` is a noded surface with an `EndSystem W`: a finite set of points (nodal points, punctures) with weights `w_m(x)`. A map
`u : S → Q`, asymptotic to loops at these points, is only of class `H³_loc`, or `(3, δ)`; so the bundle of the forms along `u` has
coefficients of finite regularity.

* `LoopEnd`, `EndSystem.IsLoopCoeff`: coefficients of class `k`, asymptotic to loops; they act on the classes `ℓ + m ≤ k`
  (`IsLoopCoeff.comp_mem_forms`, `IsLoopCoeff.exists_levelOp`).
* `EndSystem.IsTargetMap`, `EndSystem.IsCylMap`: the maps `u`, and the maps `(a, u)` asymptotic to `J̃`-holomorphic cylinders.
* **`EndSystem.along`**: the forms along `u` of class `(ℓ + m, w_m)`. The definition uses no embedding of `Q`.
* **`EndSystem.mem_along_iff`**, `alongEquiv`: these are the forms `ξ` with values in `(ℝ × V) ⊗ ℂ`, `V ⊇ Q`, with `Pr(u) ξ = ξ`.
* **`EndSystem.fibEquiv`**, **`IsTargetMap.exists_levelProj`**, `isScSubspace_fibSub`: the space of forms as the image of a projection in a
  fixed sc-Banach space, on the levels `m` with `ℓ + m ≤ k`; for `ℓ = 2`, `k = 3 + m₀` these are the levels `m ≤ m₀ + 1`.
* **`EndSystem.IsCylMap.crForm_mem`**: `½ (T ũ + J̃ T ũ j)` is of class `(ℓ + m, w_m)` if `ũ` is of class `(ℓ + m + 1, w_m)`.
* **`IsoAlong.push`**, `pushForm_trans`, **`push_crForm`**: the action of isomorphisms.
* **`EndSystem.shiftEquiv`**: the change of the complex structure of the surface.
* `IsTargetMap.exists_form_ne_zero`: the spaces are not zero.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

local notation "β" => Real.smoothTransition

noncomputable section

namespace SFT

/-! ## 1. Functions at an end which are asymptotic to loops -/

section Loops

variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {k k' : ℕ} {δ ρ : ℝ} {F : ℝ × ℝ → V} {w : ℝ → V}

/-- **`F(s, t)` is asymptotic to the smooth loop `w(t)`**: `F - w` is of class `(k, δ)` for large `s`. -/
structure LoopEnd (k : ℕ) (δ : ℝ) (F : ℝ × ℝ → V) (w : ℝ → V) : Prop where
  smooth : ContDiff ℝ ∞ w
  per : ∀ t, w (t + 1) = w t
  cls : P1WiEnd k δ fun p => F p - w p.2

omit [FiniteDimensional ℝ V] in
/-- Loops are bounded coefficients. -/
theorem bddEnd_loop (hw : ContDiff ℝ ∞ w) (hp : ∀ t, w (t + 1) = w t) : BddEnd fun p : ℝ × ℝ => w p.2 := by
  refine ⟨fun p => w p.2, 0, ⟨hw.comp contDiff_snd, fun k => ?_⟩, fun _ t => hp t, fun _ _ => rfl⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hw.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn
  have hper : Function.Periodic (iteratedFDeriv ℝ k w) 1 := fun t => by
    have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := w) k (1 : ℝ) t
    rw [← h1]; congr 1; funext t; exact hp t
  refine ⟨|B| * ∏ _ : Fin k, ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖, by positivity, fun x _ => ?_⟩
  rw [mul_one]
  have := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_right hw x (i := k) (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ k (w ∘ ⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) x‖ ≤ _
  rw [this]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  obtain ⟨t, ht, h2⟩ := hper.exists_mem_Ico₀ one_pos (ContinuousLinearMap.snd ℝ ℝ ℝ x)
  rw [h2]
  exact (hB t ⟨ht.1, ht.2.le⟩).trans (le_abs_self _)

/-- **Smooth functions of `F` are asymptotic to loops.** -/
theorem LoopEnd.comp (hk : 2 ≤ k) (h : LoopEnd k δ F w) {G : V → V'} (hG : ContDiff ℝ ∞ G) :
    LoopEnd k δ (fun p => G (F p)) fun t => G (w t) := by
  refine ⟨hG.comp h.smooth, fun t => by rw [h.per], ?_⟩
  obtain ⟨s₀, h0⟩ := end_comp_loop hk h.cls h.smooth h.per
  obtain ⟨s₂, h2, h3, -⟩ := h.cls
  have hwc : ∀ p : ℝ × ℝ, ContinuousAt (fun p : ℝ × ℝ => w p.2) p := fun p => (h.smooth.continuous.comp continuous_snd).continuousAt
  refine ⟨max s₀ s₂, fun p hp => ?_, fun s t hs => ?_, fun s hs ℓ => ?_⟩
  · have h4 : ContinuousAt F p := ((h2 p ((le_max_right _ _).trans hp)).add (hwc p)).congr
      (Eventually.of_forall fun q => sub_add_cancel _ _)
    exact (hG.continuous.continuousAt.comp h4).sub (hG.continuous.continuousAt.comp (hwc p))
  · have h4 := h3 s t ((le_max_right _ _).trans hs)
    simp only [h.per, sub_left_inj] at h4 ⊢
    rw [h4]
  · refine (congrArg (P1WiH k δ) (funext fun p => ?_)).mp (h0 (fun y => ℓ (G y)) (ℓ.contDiff.comp hG) s ((le_max_left _ _).trans hs))
    simp only [add_sub_cancel, map_sub]

/-- **Families of linear maps which are asymptotic to a loop act on the class `(k', δ)`**, `k' ≤ k`. -/
theorem LoopEnd.apply_end [FiniteDimensional ℝ V'] (hk : 3 ≤ k) (hk' : 2 ≤ k') (hkk : k' ≤ k) {M : ℝ × ℝ → V →L[ℝ] V'}
    {M₀ : ℝ → V →L[ℝ] V'} (h : LoopEnd k ρ M M₀) {g : ℝ × ℝ → V} (hg : P1WiEnd k' δ g) : P1WiEnd k' δ fun p => M p (g p) := by
  have h1 : EndClass k ρ (fun p => M p - M₀ p.2) 0 := by
    rw [EndClass]; simpa only [sub_zero] using h.cls
  refine ((h1.clm_apply_end hk hk' hkk hg).add ((bddEnd_loop h.smooth h.per).mul_end hg)).congr (s₁ := 0) fun p _ => ?_
  simp

/-- The product of the difference of a family and its loop with a loop. -/
theorem LoopEnd.sub_apply [FiniteDimensional ℝ V'] {M : ℝ × ℝ → V →L[ℝ] V'} {M₀ : ℝ → V →L[ℝ] V'} (h : LoopEnd k ρ M M₀)
    (hw : ContDiff ℝ ∞ w) (hp : ∀ t, w (t + 1) = w t) : P1WiEnd k ρ fun p => M p (w p.2) - M₀ p.2 (w p.2) :=
  ((((bddEnd_loop hw hp).clm (ContinuousLinearMap.apply ℝ V').toContinuousLinearMap)).mul_end h.cls).congr (s₁ := 0) fun p _ => by
    simp

/-- **The derivatives of a function of class `(k + 1, δ)` for large `s`** are of class `(k, δ)`. -/
theorem end_fderiv (hk : 2 ≤ k) (h : P1WiEnd (k + 1) δ F) :
    P1WiEnd k δ (fun p => fderiv ℝ F p (1, 0)) ∧ P1WiEnd k δ fun p => fderiv ℝ F p (0, 1) := by
  obtain ⟨s₀, h0⟩ := cylClass_cut h
  have hC := h0 s₀ le_rfl
  have key : ∀ p : ℝ × ℝ, s₀ + 2 ≤ p.1 → fderiv ℝ (fun q : ℝ × ℝ => β (q.1 - s₀) • F q) p = fderiv ℝ F p := fun p hp => by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (show s₀ + 1 < p.1 by linarith))] with q hq
    have hq' : s₀ + 1 < q.1 := hq
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  exact ⟨(hC.fderiv_s hk).end_.congr (s₁ := s₀ + 2) fun p hp => by rw [key p hp],
    (hC.fderiv_t hk).end_.congr (s₁ := s₀ + 2) fun p hp => by rw [key p hp]⟩

end Loops

/-! ## 2. Coefficients of finite regularity -/

section Coeff

variable {X : NodedSurface} {W : EndSystem X} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {k k' ℓ m : ℕ} {x y : X.S}

omit [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] in
/-- The class `H^k_loc` from the coordinates. -/
theorem hloc_of_coords [FiniteDimensional ℝ F] {f : X.S → F} (h : ∀ L : F →L[ℝ] ℝ, SobInvHloc k (fun z => L (f z)) y) : SobInvHloc k f y := by
  refine NodedSurface.hloc_congr (NodedSurface.hloc_sum Finset.univ fun i _ => NodedSurface.hloc_clm (h (p1wiCo F i))
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (Module.finBasis ℝ F i))) (Eventually.of_forall fun z => ?_)
  simpa using p1wiCo_sum (f z)

/-- The sum of two functions of class `H^k_loc`. -/
theorem hloc_add {f g : X.S → F} (hf : SobInvHloc k f y) (hg : SobInvHloc k g y) : SobInvHloc k (fun z => f z + g z) y :=
  SobInvAt.add hf hg

/-- Families of linear maps of class `H^k_loc` act on the class `H^{k'}_loc`, `k' ≤ k`. -/
theorem hloc_apply (hk : 3 ≤ k) (hk' : 2 ≤ k') (hkk : k' ≤ k) {M : X.S → F →L[ℝ] G} {f : X.S → F} (hM : SobInvHloc k M y)
    (hf : SobInvHloc k' f y) : SobInvHloc k' (fun z => M z (f z)) y := by
  have : Nonempty X.S := ⟨y⟩
  exact sobInvHloc_clm_apply (X := X.conn) hk hk' hkk hM hf

variable (W) in
/-- **Coefficients of class `k`**: of class `H^k_loc` off the points of `W`, and asymptotic to loops at the points of `W`. -/
structure EndSystem.IsLoopCoeff (k : ℕ) (M : X.S → F) : Prop where
  loc : ∀ y ∉ W.pts, SobInvHloc k M y
  end_ : ∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧ ∃ (ρ : ℝ) (w : ℝ → F), LoopEnd k ρ (fun p => M (X.polar φ p)) w

/-- **Complex linear coefficients of class `k` act on the forms** of class `ℓ + m ≤ k`. -/
theorem EndSystem.IsLoopCoeff.comp_mem_forms {B : W.EndBundle F} {B' : W.EndBundle G} {M : X.S → F →L[ℝ] G} (hM : W.IsLoopCoeff k M)
    (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ) (hkk : ℓ + m ≤ k) (hK : ∀ y ∉ W.pts, ∀ v, M y (B.K y v) = B'.K y (M y v)) {ξ : X.S → E2 →L[ℝ] F}
    (hξ : ξ ∈ B.forms ℓ m) : (fun y => M y ∘L ξ y) ∈ B'.forms ℓ m := by
  refine ⟨⟨fun y hy v => ?_, fun y hy => by rw [hξ.1.zero y hy, ContinuousLinearMap.comp_zero]⟩, fun x hx => ?_, fun y hy => ?_⟩
  · rw [ContinuousLinearMap.comp_apply, hξ.1.anti y hy, map_neg, hK y hy]; rfl
  · obtain ⟨φ, hφ, ρ, w, h1⟩ := hM.end_ x hx
    exact ⟨φ, hφ, h1.apply_end hk (by omega) hkk (EndSystem.EndBundle.forms_end hξ hx hφ)⟩
  · obtain ⟨φ, hφ, h1⟩ := hξ.2.2 y hy
    exact ⟨φ, hφ, hloc_apply (f := fun z => ξ z (X.vec φ z 1)) hk (by omega) hkk (hM.loc y hy) h1⟩

end Coeff

/-! ## 3. Maps into `ℝ × Q` -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {X : NodedSurface}

section Maps

variable (E) in
/-- **Maps `u : S → Q` of class `(k, w_m)`**: off the points of `W` continuous and of class `H^k_loc`; at the points of `W` asymptotic, in
the class `(k, w_m(x))`, to a smooth loop in `Q`, which may be constant. The class at a point of `W` is tested by smooth functions on `Q`. -/
structure EndSystem.IsTargetMap (W : EndSystem X) (k m : ℕ) (u : X.S → Q) : Prop where
  cont : ∀ y ∉ W.pts, ContinuousAt u y
  loc : ∀ y ∉ W.pts, X.IsHlocNear (F := E) k u y
  end_ : ∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧ ∃ q : ℝ → Q, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ q ∧ (∀ t, q (t + 1) = q t) ∧
    ∀ f : Q → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → P1WiEnd k (W.w m x) fun p => f (u (X.polar φ p)) - f (q p.2)

/-- **Maps `(a, u) : S → ℝ × Q` of class `(k, w_m)`, asymptotic to `J`-holomorphic cylinders `(As + c, q(t))`** at the points of `W`. At a
nodal point `A = 0` and `q` is constant; at a puncture `A = ±T` and `q(t) = γ(±kt)`. -/
structure EndSystem.IsCylMap (W : EndSystem X) (J : Q → ℝ × E →L[ℝ] ℝ × E) (k m : ℕ) (a : X.S → ℝ) (u : X.S → Q) : Prop where
  cont : ∀ y ∉ W.pts, ContinuousAt a y ∧ ContinuousAt u y
  loc : ∀ y ∉ W.pts, X.IsHlocNear (F := ℝ) k a y ∧ X.IsHlocNear (F := E) k u y
  end_ : ∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧ ∃ (A c : ℝ) (q : ℝ → Q), ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ q ∧ (∀ t, q (t + 1) = q t) ∧
    (∀ t, ((A, 0) : ℝ × E) + J (q t) (0, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) q t : ℝ →L[ℝ] E) 1) = 0) ∧
    P1WiEnd k (W.w m x) (fun p => a (X.polar φ p) - (A * p.1 + c)) ∧
    ∀ f : Q → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → P1WiEnd k (W.w m x) fun p => f (u (X.polar φ p)) - f (q p.2)

variable {W : EndSystem X} {J : Q → ℝ × E →L[ℝ] ℝ × E} {k ℓ m m' : ℕ} {a : X.S → ℝ} {u u' : X.S → Q} {Φ : Q → V}

theorem EndSystem.IsCylMap.target (h : W.IsCylMap J k m a u) : W.IsTargetMap E k m u where
  cont y hy := (h.cont y hy).2
  loc y hy := (h.loc y hy).2
  end_ x hx := by
    obtain ⟨φ, hφ, -, -, q, h1, h2, -, -, h3⟩ := h.end_ x hx
    exact ⟨φ, hφ, q, h1, h2, h3⟩

/-- `Φ ∘ u` is asymptotic to the loop `Φ ∘ q`. -/
theorem loopEnd_emb {δ : ℝ} {φ : OpenPartialHomeomorph X.S ℂ} {q : ℝ → Q} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ) (hδ : 0 ≤ δ)
    (hq : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ q) (hp : ∀ t, q (t + 1) = q t)
    (h : ∀ f : Q → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → P1WiEnd k δ fun p => f (u (X.polar φ p)) - f (q p.2)) :
    LoopEnd k δ (fun p => Φ (u (X.polar φ p))) fun t => Φ (q t) :=
  ⟨contMDiff_iff_contDiff.1 (hΦ.comp hq), fun t => by rw [hp], end_of_coords hδ fun ℓ => by
    simp only [map_sub]
    exact h (fun q => ℓ (Φ q)) (ℓ.contDiff.contMDiff.comp hΦ)⟩

/-- **Smooth functions of `Φ ∘ u` are coefficients of class `k`.** -/
theorem EndSystem.IsTargetMap.coeff (hu : W.IsTargetMap E k m u) (hk : 3 ≤ k) (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ) {G : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {M : V → G} (hM : ContDiff ℝ ∞ M) :
    W.IsLoopCoeff k fun y => M (Φ (u y)) where
  loc y hy := hloc_comp hk ((EndSystem.eventually_notMem hy).mono hu.cont) (hu.loc y hy) (hM.contMDiff.comp hΦ)
  end_ x hx := by
    obtain ⟨φ, hφ, q, h1, h2, h3⟩ := hu.end_ x hx
    exact ⟨φ, hφ, _, _, (loopEnd_emb hΦ (W.w_pos m x).le h1 h2 h3).comp (by omega) hM⟩

theorem EndSystem.IsTargetMap.mdiff (hu : W.IsTargetMap E k m u) (hk : 3 ≤ k) {y : X.S} (hy : y ∉ W.pts) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u y :=
  (NodedSurface.contMDiffAt_of_isHlocNear hk ((EndSystem.eventually_notMem hy).mono hu.cont) (hu.loc y hy)).mdifferentiableAt
    one_ne_zero

end Maps

/-! ## 4. The forms along a map -/

section Along

/-- **The `(0,1)`-forms along `u`**, pointwise: `e(y) : T_yS → T_{(a,u)(y)}(ℝ × Q) = ℝ × T_{u(y)}Q` is complex anti-linear, `e ∘ j = -J̃ e`,
for `y` off the finite set `Z`. The value at a point of `Z` has no meaning and is set to `0`. As `J̃` is `ℝ`-invariant, only `u` enters. -/
structure IsFormAlong (J : Q → ℝ × E →L[ℝ] ℝ × E) (u : X.S → Q) (Z : Set X.S) (e : X.S → E2 →L[ℝ] ℝ × E) : Prop where
  anti : ∀ y ∉ Z, ∀ v, e y (X.j.J y v) = -J (u y) (e y v)
  zero : ∀ y ∈ Z, e y = 0

/-- The differential of the function `c a + f(q)` on `ℝ × Q`. -/
def dTest (c : ℝ) (f : Q → ℝ) (q : Q) : ℝ × E →L[ℝ] ℝ :=
  c • ContinuousLinearMap.fst ℝ ℝ E + dEmb E f q ∘L ContinuousLinearMap.snd ℝ ℝ E

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
lemma dTest_apply (c : ℝ) (f : Q → ℝ) (q : Q) (v : ℝ × E) :
    dTest c f q v = c * v.1 + dEmb E f q v.2 := rfl

/-- **The space `μ(u)` of the `(0,1)`-forms along `u` of class `(ℓ + m, w_m)`** (14.1 with `ℓ = 2`, `m = 0`): of class `H^{ℓ+m}_loc` off the
points of `W`; at the points `x` of `W` the values `e(∂_s)` in holomorphic polar coordinates are of class `H^{ℓ+m, w_m(x)}`, without
constants and without conditions of matching at the nodes. Vectors in `T(ℝ × Q)` are read by the differentials of the functions
`c a + f(q)`, for all smooth `f : Q → ℝ`. -/
def EndSystem.along (W : EndSystem X) (J : Q → ℝ × E →L[ℝ] ℝ × E) (u : X.S → Q) (ℓ m : ℕ) : Submodule ℝ (X.S → E2 →L[ℝ] ℝ × E) where
  carrier := {e | IsFormAlong J u W.pts e ∧ ∀ (c : ℝ) (f : Q → ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
    (∀ x ∈ W.pts, ∀ φ, X.IsHolChart φ x →
      P1WiEnd (ℓ + m) (W.w m x) fun p => dTest c f (u (X.polar φ p)) (e (X.polar φ p) (X.ds φ (X.polar φ p)))) ∧
    ∀ y ∉ W.pts, ∀ φ x, X.IsHolChart φ x → y ∈ φ.source → ∀ v : ℂ,
      SobInvHloc (ℓ + m) (fun z => dTest c f (u z) (e z (X.vec φ z v))) y}
  add_mem' {e e'} h h' := by
    refine ⟨⟨fun y hy v => ?_, fun y hy => ?_⟩, fun c f hf => ⟨fun x hx φ hφ => ?_, fun y hy φ x hφ hs v => ?_⟩⟩
    · simp only [Pi.add_apply, _root_.add_apply, h.1.anti y hy, h'.1.anti y hy, map_add, neg_add]
    · rw [Pi.add_apply, h.1.zero y hy, h'.1.zero y hy, add_zero]
    · simp only [Pi.add_apply, _root_.add_apply, map_add]
      exact ((h.2 c f hf).1 x hx φ hφ).add ((h'.2 c f hf).1 x hx φ hφ)
    · simp only [Pi.add_apply, _root_.add_apply, map_add]
      exact SobInvAt.add ((h.2 c f hf).2 y hy φ x hφ hs v) ((h'.2 c f hf).2 y hy φ x hφ hs v)
  zero_mem' := by
    refine ⟨⟨fun y hy v => by simp, fun _ _ => rfl⟩, fun c f hf => ⟨fun x hx φ hφ => ?_, fun y hy φ x hφ hs v => ?_⟩⟩
    · have := EndClass.const (F := ℝ) (k := ℓ + m) (W.w_pos m x).le 0
      rw [EndClass] at this
      simpa using this
    · simpa using NodedSurface.hloc_const (0 : ℝ)
  smul_mem' r e h := by
    refine ⟨⟨fun y hy v => ?_, fun y hy => ?_⟩, fun c f hf => ⟨fun x hx φ hφ => ?_, fun y hy φ x hφ hs v => ?_⟩⟩
    · simp only [Pi.smul_apply, _root_.smul_apply, h.1.anti y hy, map_smul, smul_neg]
    · rw [Pi.smul_apply, h.1.zero y hy, smul_zero]
    · simp only [Pi.smul_apply, _root_.smul_apply, map_smul]
      exact ((h.2 c f hf).1 x hx φ hφ).clm (r • ContinuousLinearMap.id ℝ ℝ)
    · simp only [Pi.smul_apply, _root_.smul_apply, map_smul]
      exact NodedSurface.hloc_clm ((h.2 c f hf).2 y hy φ x hφ hs v) (r • ContinuousLinearMap.id ℝ ℝ)

variable {W : EndSystem X} {J : Q → ℝ × E →L[ℝ] ℝ × E} {k ℓ m m' : ℕ} {a : X.S → ℝ} {u u' : X.S → Q} {Φ : Q → V}
  {e : X.S → E2 →L[ℝ] ℝ × E}

/-- **Only the values of `u` off the points of `W` enter.** -/
theorem EndSystem.along_congr (h : ∀ y ∉ W.pts, u' y = u y) : W.along J u' ℓ m = W.along J u ℓ m := by
  have key : ∀ {u u' : X.S → Q}, (∀ y ∉ W.pts, u' y = u y) → W.along J u ℓ m ≤ W.along J u' ℓ m := fun {u u'} h e he => by
    refine ⟨⟨fun y hy v => by rw [he.1.anti y hy, h y hy], he.1.zero⟩, fun c f hf => ⟨fun x hx φ hφ => ?_, fun y hy φ x hφ hs v => ?_⟩⟩
    · obtain ⟨s, h1⟩ := hφ.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
      exact ((he.2 c f hf).1 x hx φ hφ).congr (s₁ := s) fun p hp => by rw [h _ (h1 p hp).2]
    · refine NodedSurface.hloc_congr ((he.2 c f hf).2 y hy φ x hφ hs v) ?_
      filter_upwards [EndSystem.eventually_notMem hy] with z hz
      rw [h z hz]
  exact le_antisymm (key fun y hy => (h y hy).symm) (key h)

/-! ## 5. Complex coordinates (14.2) -/

variable (W V) in
/-- The trivial bundle with fibre `(ℝ × V) ⊗ ℂ`. -/
abbrev EndSystem.cxBundle : W.EndBundle (Cx V) := EndSystem.EndBundle.const W (mulI V) mulI_mulI

/-- **The form `e`, read in `(ℝ × V) ⊗ ℂ`**: `ê(y) = v̂ - i (J̃ v)^`, `v = e(y)`. -/
def cxRead (Φ : Q → V) (J : Q → ℝ × E →L[ℝ] ℝ × E) (u : X.S → Q) : (X.S → E2 →L[ℝ] ℝ × E) →ₗ[ℝ] X.S → E2 →L[ℝ] Cx V where
  toFun e y := embC Φ J (u y) ∘L e y
  map_add' _ _ := funext fun _ => ContinuousLinearMap.comp_add _ _ _
  map_smul' _ _ := funext fun _ => ContinuousLinearMap.comp_smul _ _ _

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [FiniteDimensional ℝ V] in
lemma cxRead_apply (y : X.S) (v : E2) : cxRead Φ J u e y v = embC Φ J (u y) (e y v) := rfl

/-- The chain rule. -/
theorem dEmb_comp {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ) {g : V → V'} {q : Q}
    (hg : DifferentiableAt ℝ g (Φ q)) : dEmb E (fun q => g (Φ q)) q = fderiv ℝ g (Φ q) ∘L dEmb E Φ q := by
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, V) Φ q (dEmb (V := V) E Φ q) := (hΦ.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  obtain ⟨D, hD⟩ : ∃ D : V →L[ℝ] V', D = fderiv ℝ g (Φ q) := ⟨_, rfl⟩
  have h4 : HasFDerivAt g D (Φ q) := hD ▸ hg.hasFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V') g (Φ q) D := h4.hasMFDerivAt
  rw [← hD]
  exact (h3.comp q h2).mfderiv

/-- `ℓ(v̂)` is the differential of a function `c a + f(q)`. -/
lemma dTest_emb (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ) (L : ℝ × V →L[ℝ] ℝ) (q : Q) (v : ℝ × E) :
    L (hatV E Φ q v) = dTest (L (1, 0)) (fun q => L (0, Φ q)) q v := by
  have h1 : dEmb E (fun q => L (0, Φ q)) q = (L ∘L ContinuousLinearMap.inr ℝ ℝ V) ∘L dEmb E Φ q := by
    have h2 := dEmb_comp (q := q) hΦ (L ∘L ContinuousLinearMap.inr ℝ ℝ V).differentiableAt
    rw [ContinuousLinearMap.fderiv] at h2
    exact h2
  rw [dTest_apply, h1, hatV_apply]
  have h3 : ((v.1, dEmb E Φ q v.2) : ℝ × V) = v.1 • ((1 : ℝ), (0 : V)) + (0, dEmb E Φ q v.2) := by simp
  rw [h3, map_add, map_smul, smul_eq_mul, mul_comm]
  rfl

/-- **`e` is of class `(ℓ + m, w_m)` if and only if its reading in `(ℝ × V) ⊗ ℂ` is**, for maps `u` of class `k ≥ ℓ + m`. -/
theorem EndSystem.mem_along_iff (hΦ : IsProperEmbedding E Φ) (hJ : IsSmoothCyl J) (hJ2 : ∀ q x, J q (J q x) = -x) (hk : 3 ≤ k)
    (hℓ : 2 ≤ ℓ) (hkk : ℓ + m ≤ k) (hu : W.IsTargetMap E k m' u) :
    e ∈ W.along J u ℓ m ↔ cxRead Φ J u e ∈ (W.cxBundle V).forms ℓ m := by
  obtain ⟨M, hM, hMe⟩ := exists_contDiff_embC hΦ hJ
  have hcoeff := hu.coeff hk hΦ.contMDiff hM
  constructor
  · intro he
    refine ⟨⟨fun y hy v => ?_, fun y hy => ?_⟩, fun x hx => ?_, fun y hy => ?_⟩
    · rw [cxRead_apply, he.1.anti y hy, map_neg, embC_apply_J Φ hJ2]; rfl
    · change embC Φ J (u y) ∘L e y = 0
      rw [he.1.zero y hy, ContinuousLinearMap.comp_zero]
    · obtain ⟨φ, hφ, ρ, w, h1⟩ := hcoeff.end_ x hx
      have h2 : P1WiEnd (ℓ + m) (W.w m x) fun p => hatV E Φ (u (X.polar φ p)) (e (X.polar φ p) (X.ds φ (X.polar φ p))) :=
        end_of_coords (W.w_pos m x).le fun L => by
          simp only [dTest_emb hΦ.contMDiff]
          exact (he.2 _ _ ((L ∘L ContinuousLinearMap.inr ℝ ℝ V).contDiff.contMDiff.comp hΦ.contMDiff)).1 x hx φ hφ
      refine ⟨φ, hφ, (h1.apply_end hk (by omega) hkk h2).congr (s₁ := 0) fun p _ => ?_⟩
      rw [hMe]; rfl
    · obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
      have h2 : SobInvHloc (ℓ + m) (fun z => hatV E Φ (u z) (e z (X.vec φ z 1))) y := hloc_of_coords fun L => by
        simp only [dTest_emb hΦ.contMDiff]
        exact (he.2 _ _ ((L ∘L ContinuousLinearMap.inr ℝ ℝ V).contDiff.contMDiff.comp hΦ.contMDiff)).2 y hy φ y hφ hφ.1 1
      refine ⟨φ, hφ, NodedSurface.hloc_congr (hloc_apply hk (by omega) hkk (hcoeff.loc y hy) h2) (Eventually.of_forall fun z => ?_)⟩
      exact hMe _ _
  · intro he
    have hinj := fun y => embC_injective hΦ J (u y)
    refine ⟨⟨fun y hy v => hinj y ?_, fun y hy => ?_⟩, fun c f hf => ?_⟩
    · rw [map_neg, embC_apply_J Φ hJ2]
      exact he.1.anti y hy v
    · ext1 v
      refine hinj y ?_
      rw [_root_.zero_apply, map_zero]
      exact congrArg (fun T : E2 →L[ℝ] Cx V => T v) (he.1.zero y hy)
    obtain ⟨g, hg, hgf⟩ := exists_contDiff_extension hΦ hf
    -- the differential of `c a + f`, on `(ℝ × V) ⊗ ℂ`, made complex linear
    let N : V → Cx V →L[ℝ] ℝ := fun p => c • (ContinuousLinearMap.fst ℝ ℝ V ∘L ContinuousLinearMap.fst ℝ (ℝ × V) (ℝ × V)) +
      fderiv ℝ g p ∘L (ContinuousLinearMap.snd ℝ ℝ V ∘L ContinuousLinearMap.fst ℝ (ℝ × V) (ℝ × V))
    have hN : ContDiff ℝ ∞ N := contDiff_const.add ((hg.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const)
    let K₀ : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)
    have hK₀ : ∀ v, K₀ (K₀ v) = -v := fun v => rfl
    let M' : V → Cx V →L[ℝ] ℝ × ℝ := fun p => ContinuousLinearMap.inl ℝ ℝ ℝ ∘L N p + ContinuousLinearMap.inr ℝ ℝ ℝ ∘L (N p ∘L mulI V)
    have hM' : ContDiff ℝ ∞ M' := (contDiff_const.clm_comp hN).add (contDiff_const.clm_comp (hN.clm_comp contDiff_const))
    have hMa : ∀ p z, M' p z = (N p z, N p (mulI V z)) := fun p z => by simp [M']
    have h1 := (hu.coeff hk hΦ.contMDiff hM').comp_mem_forms (B := W.cxBundle V) (B' := EndSystem.EndBundle.const W K₀ hK₀) hk hℓ hkk
      (fun y _ v => by
        change M' (Φ (u y)) (mulI V v) = K₀ (M' (Φ (u y)) v)
        rw [hMa, hMa, mulI_mulI, map_neg]; rfl) he
    have h2 : ∀ y v, (M' (Φ (u y)) (cxRead Φ J u e y v)).1 = dTest c f (u y) (e y v) := fun y v => by
      have h3 : dEmb E f (u y) = fderiv ℝ g (Φ (u y)) ∘L dEmb E Φ (u y) := by
        have h5 := dEmb_comp (q := u y) hΦ.contMDiff (hg.differentiable (by simp) (Φ (u y)))
        rwa [show (fun q => g (Φ q)) = f from funext hgf] at h5
      rw [hMa, dTest_apply, h3, cxRead_apply, embC_apply, hatV_apply]
      simp [N]
    refine ⟨fun x hx φ hφ => ?_, fun y hy φ x hφ hs v => ?_⟩
    · refine ((EndSystem.EndBundle.forms_end h1 hx hφ).clm (ContinuousLinearMap.fst ℝ ℝ ℝ)).congr (s₁ := 0) fun p _ => ?_
      exact h2 _ _
    · refine NodedSurface.hloc_congr (NodedSurface.hloc_clm (EndSystem.EndBundle.forms_hloc h1 hy hφ hs (c := fun _ => v)
        (Eventually.of_forall fun _ => contMDiffAt_const)) (ContinuousLinearMap.fst ℝ ℝ ℝ)) (Eventually.of_forall fun z => ?_)
      exact h2 _ _

end Along

/-! ## 6. The fibre as a subspace of an sc-Banach space -/

section Fibre

variable {W : EndSystem X} {J : Q → ℝ × E →L[ℝ] ℝ × E} {k ℓ m m' : ℕ} {u : X.S → Q} {Φ : Q → V} {Pr : V → Cx V →L[ℝ] Cx V}

/-- **Smooth families of complex linear projections `Pr(Φ(q))` of `(ℝ × V) ⊗ ℂ` onto the images of `T(ℝ × Q)`.** -/
structure IsCxProj (J : Q → ℝ × E →L[ℝ] ℝ × E) (Φ : Q → V) (Pr : V → Cx V →L[ℝ] Cx V) : Prop where
  smooth : ContDiff ℝ ∞ Pr
  mulI : ∀ p z, Pr p (mulI V z) = SFT.mulI V (Pr p z)
  self : ∀ q v, Pr (Φ q) (embC Φ J q v) = embC Φ J q v
  into : ∀ q z, ∃ v, Pr (Φ q) z = embC Φ J q v

/-- There are such families. -/
theorem exists_isCxProj (hΦ : IsProperEmbedding E Φ) (hJ : IsSmoothCyl J) (hJ2 : ∀ q x, J q (J q x) = -x) : ∃ Pr, IsCxProj J Φ Pr := by
  obtain ⟨P, h1, h2, h3⟩ := exists_projection hΦ hJ hJ2
  exact ⟨P, h1, h2, fun q => (h3 q).1, fun q => (h3 q).2⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [FiniteDimensional ℝ V] in
theorem IsCxProj.idem (h : IsCxProj J Φ Pr) (q : Q) (z : Cx V) : Pr (Φ q) (Pr (Φ q) z) = Pr (Φ q) z := by
  obtain ⟨v, hv⟩ := h.into q z
  rw [hv, h.self]

/-- **The forms `ξ` with values in `(ℝ × V) ⊗ ℂ` and `Pr(u) ξ = ξ`** (14.2). -/
def EndSystem.cxFib (W : EndSystem X) (u : X.S → Q) (Φ : Q → V) (Pr : V → Cx V →L[ℝ] Cx V) (ℓ m : ℕ) : Submodule ℝ (X.S → E2 →L[ℝ] Cx V) :=
  (W.cxBundle V).forms ℓ m ⊓
    { carrier := {ξ | ∀ y ∉ W.pts, ∀ v, Pr (Φ (u y)) (ξ y v) = ξ y v}
      add_mem' := fun h h' y hy v => by simp only [Pi.add_apply, _root_.add_apply, map_add, h y hy, h' y hy]
      zero_mem' := fun y _ v => by simp
      smul_mem' := fun c ξ h y hy v => by simp only [Pi.smul_apply, _root_.smul_apply, map_smul, h y hy] }

theorem EndSystem.mem_cxFib {ξ : X.S → E2 →L[ℝ] Cx V} :
    ξ ∈ W.cxFib u Φ Pr ℓ m ↔ ξ ∈ (W.cxBundle V).forms ℓ m ∧ ∀ y ∉ W.pts, ∀ v, Pr (Φ (u y)) (ξ y v) = ξ y v := Iff.rfl

/-- **`μ(u)` is the space of the forms `ξ` with values in `(ℝ × V) ⊗ ℂ` and `Pr(u) ξ = ξ`**, by `e ↦ v̂ - i (J̃ v)^`, `v = e(·)`. -/
def EndSystem.alongEquiv (hΦ : IsProperEmbedding E Φ) (hJ : IsSmoothCyl J) (hJ2 : ∀ q x, J q (J q x) = -x) (hPr : IsCxProj J Φ Pr)
    (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ) (hkk : ℓ + m ≤ k) (hu : W.IsTargetMap E k m' u) : W.along J u ℓ m ≃ₗ[ℝ] W.cxFib u Φ Pr ℓ m :=
  LinearEquiv.ofBijective (((cxRead Φ J u).comp (W.along J u ℓ m).subtype).codRestrict (W.cxFib u Φ Pr ℓ m) fun e =>
    ⟨(EndSystem.mem_along_iff hΦ hJ hJ2 hk hℓ hkk hu).1 e.2, fun y _ v => hPr.self _ _⟩) (by
    refine ⟨fun e e' h => Subtype.ext (funext fun y => ContinuousLinearMap.ext fun v => embC_injective hΦ J (u y) ?_), fun ξ => ?_⟩
    · exact congrArg (fun T : E2 →L[ℝ] Cx V => T v) (congrFun (congrArg Subtype.val h) y)
    · have key : ∀ y, ∃ e : E2 →L[ℝ] ℝ × E, embC Φ J (u y) ∘L e = ξ.1 y := fun y => by
        have h0 : LinearMap.ker (embC Φ J (u y) : ℝ × E →ₗ[ℝ] Cx V) = ⊥ := LinearMap.ker_eq_bot.2 (embC_injective hΦ J (u y))
        obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ h0
        refine ⟨LinearMap.toContinuousLinearMap (g ∘ₗ (ξ.1 y : E2 →ₗ[ℝ] Cx V)), ContinuousLinearMap.ext fun v => ?_⟩
        have hv : ∃ w, ξ.1 y v = embC Φ J (u y) w := by
          by_cases hy : y ∈ W.pts
          · exact ⟨0, by rw [ξ.2.1.1.zero y hy, map_zero]; rfl⟩
          · obtain ⟨w, hw⟩ := hPr.into (u y) (ξ.1 y v)
            exact ⟨w, (ξ.2.2 y hy v).symm.trans hw⟩
        obtain ⟨w, hw⟩ := hv
        change embC Φ J (u y) (g (ξ.1 y v)) = ξ.1 y v
        rw [hw]
        exact congrArg (embC Φ J (u y)) (LinearMap.congr_fun hg w)
      choose e he using key
      have h1 : cxRead Φ J u e = ξ.1 := funext he
      exact ⟨⟨e, (EndSystem.mem_along_iff hΦ hJ hJ2 hk hℓ hkk hu).2 (h1 ▸ ξ.2.1)⟩, Subtype.ext h1⟩)

theorem EndSystem.alongEquiv_apply (hΦ : IsProperEmbedding E Φ) (hJ : IsSmoothCyl J) (hJ2 : ∀ q x, J q (J q x) = -x)
    (hPr : IsCxProj J Φ Pr) (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ) (hkk : ℓ + m ≤ k) (hu : W.IsTargetMap E k m' u) (e : W.along J u ℓ m) (y : X.S) :
    (W.alongEquiv hΦ hJ hJ2 hPr hk hℓ hkk hu e).1 y = embC Φ J (u y) ∘L e.1 y := rfl

section Level

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G]

/-- **Complex linear coefficients of class `k` are bounded operators between the spaces of level `m`**, `ℓ + m ≤ k`. -/
theorem EndSystem.IsLoopCoeff.exists_levelOp (B : W.EndBundle F) (B' : W.EndBundle G) {M : X.S → F →L[ℝ] G} (hM : W.IsLoopCoeff k M)
    (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ) (hkk : ℓ + m ≤ k) (hK : ∀ y ∉ W.pts, ∀ v, M y (B.K y v) = B'.K y (M y v)) :
    ∃ T : (B.sp ℓ hℓ) m →L[ℝ] (B'.sp ℓ hℓ) m, ∀ v y, B'.ev hℓ m y (T v) = M y ∘L B.ev hℓ m y v := by
  have h1 : ∀ v : (B.sp ℓ hℓ) m, ∃ w : (B'.sp ℓ hℓ) m, ∀ y, B'.ev hℓ m y w = M y ∘L B.ev hℓ m y v := fun v =>
    B'.exists_form (hℓ := hℓ) (hM.comp_mem_forms hk hℓ hkk hK (B.ev_mem_forms v))
  choose T hT using h1
  let L : (B.sp ℓ hℓ) m →ₗ[ℝ] (B'.sp ℓ hℓ) m :=
    { toFun := T
      map_add' := fun v w => B'.ev_inj fun y => by rw [map_add, hT, hT, hT, map_add, ContinuousLinearMap.comp_add]
      map_smul' := fun c v => B'.ev_inj fun y => by
        rw [RingHom.id_apply, map_smul, hT, hT, map_smul, ContinuousLinearMap.comp_smul] }
  refine ⟨⟨L, L.continuous_of_seq_closed_graph fun v x w hv hw => B'.ev_inj fun y => ?_⟩, hT⟩
  have h2 : Tendsto (fun n => B'.ev hℓ m y (L (v n))) atTop (𝓝 (B'.ev hℓ m y w)) := ((B'.ev hℓ m y).continuous.tendsto w).comp hw
  have h3 : Tendsto (fun n => M y ∘L B.ev hℓ m y (v n)) atTop (𝓝 (M y ∘L B.ev hℓ m y x)) :=
    (((ContinuousLinearMap.compL ℝ E2 F G (M y)).continuous.comp (B.ev hℓ m y).continuous).tendsto x).comp hv
  refine (tendsto_nhds_unique (h2.congr fun n => hT (v n) y) h3).trans (hT x y).symm

/-- Complex linear coefficients of all classes are sc-operators. -/
theorem EndSystem.exists_scOp_of_coeff (B : W.EndBundle F) (B' : W.EndBundle G) {M : X.S → F →L[ℝ] G} (hM : ∀ k, W.IsLoopCoeff k M)
    (hℓ : 2 ≤ ℓ) (hK : ∀ y ∉ W.pts, ∀ v, M y (B.K y v) = B'.K y (M y v)) :
    ∃ T : ScOperator (B.sp ℓ hℓ) (B'.sp ℓ hℓ), ∀ m v y, B'.ev hℓ m y (T m v) = M y ∘L B.ev hℓ m y v := by
  obtain ⟨T, hT⟩ := B'.exists_opForm (hℓ := hℓ) (fun y => ContinuousLinearMap.compL ℝ E2 F G (M y) ∘L B.ev hℓ 0 y) fun m v => by
    simp only [ContinuousLinearMap.comp_apply, EndSystem.EndBundle.ev_base]
    exact (hM (ℓ + m + 1)).comp_mem_forms (by omega) hℓ (by omega) hK (B.ev_mem_forms v)
  exact ⟨T, fun m v y => by rw [hT, ContinuousLinearMap.comp_apply, EndSystem.EndBundle.ev_base]; rfl⟩

end Level

/-- The elements `ξ` of level `0` with `Pr(u) ξ = ξ`. -/
def EndSystem.fibSub (W : EndSystem X) (u : X.S → Q) (Φ : Q → V) (Pr : V → Cx V →L[ℝ] Cx V) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) : Submodule ℝ (((W.cxBundle V).sp ℓ hℓ) 0) where
  carrier := {ξ | ∀ y ∉ W.pts, ∀ v, Pr (Φ (u y)) ((W.cxBundle V).ev hℓ 0 y ξ v) = (W.cxBundle V).ev hℓ 0 y ξ v}
  add_mem' h h' y hy v := by simp only [map_add, _root_.add_apply, h y hy, h' y hy]
  zero_mem' y _ v := by simp
  smul_mem' c ξ h y hy v := by simp only [map_smul, _root_.smul_apply, h y hy]

theorem EndSystem.mem_levelSub_fibSub {hℓ : 2 ≤ ℓ} (ξ : ((W.cxBundle V).sp ℓ hℓ) m) :
    ξ ∈ ((W.cxBundle V).sp ℓ hℓ).levelSub (W.fibSub u Φ Pr ℓ hℓ) m ↔ (fun y => (W.cxBundle V).ev hℓ m y ξ) ∈ W.cxFib u Φ Pr ℓ m := by
  rw [ScBanach.mem_levelSub, EndSystem.mem_cxFib]
  change (∀ y ∉ W.pts, ∀ v, Pr (Φ (u y)) ((W.cxBundle V).ev hℓ 0 y (((W.cxBundle V).sp ℓ hℓ).toBase m ξ) v) = _) ↔ _
  simp only [EndSystem.EndBundle.ev_base]
  exact ⟨fun h => ⟨EndSystem.EndBundle.ev_mem_forms _ ξ, h⟩, fun h => h.2⟩

/-- **The elements of level `m` of the fibre are the forms along `u` of class `(ℓ + m, w_m)`**, for a map `u` of class `k ≥ ℓ + m`. For
`ℓ = 2` and a map of class `3 + m₀` these are the levels `m ≤ m₀ + 1`: the two filtrations of a strong bundle. -/
def EndSystem.fibEquiv (hΦ : IsProperEmbedding E Φ) (hJ : IsSmoothCyl J) (hJ2 : ∀ q x, J q (J q x) = -x) (hPr : IsCxProj J Φ Pr)
    (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ) (hkk : ℓ + m ≤ k) (hu : W.IsTargetMap E k m' u) :
    ((W.cxBundle V).sp ℓ hℓ).levelSub (W.fibSub u Φ Pr ℓ hℓ) m ≃ₗ[ℝ] W.along J u ℓ m :=
  (LinearEquiv.ofBijective
    ({ toFun := fun ξ => ⟨fun y => (W.cxBundle V).ev hℓ m y ξ.1, (EndSystem.mem_levelSub_fibSub ξ.1).1 ξ.2⟩
       map_add' := fun v w => Subtype.ext (funext fun y => map_add _ v.1 w.1)
       map_smul' := fun c v => Subtype.ext (funext fun y => map_smul _ c v.1) } :
      ((W.cxBundle V).sp ℓ hℓ).levelSub (W.fibSub u Φ Pr ℓ hℓ) m →ₗ[ℝ] W.cxFib u Φ Pr ℓ m)
    ⟨fun ξ ξ' h => Subtype.ext ((W.cxBundle V).ev_inj fun y => congrFun (congrArg Subtype.val h) y), fun η => by
      obtain ⟨ξ, hξ⟩ := (W.cxBundle V).exists_form (hℓ := hℓ) η.2.1
      exact ⟨⟨ξ, (EndSystem.mem_levelSub_fibSub ξ).2 ((funext hξ : _ = η.1) ▸ η.2)⟩, Subtype.ext (funext hξ)⟩⟩).trans
    (W.alongEquiv hΦ hJ hJ2 hPr hk hℓ hkk hu).symm

theorem EndSystem.fibEquiv_apply (hΦ : IsProperEmbedding E Φ) (hJ : IsSmoothCyl J) (hJ2 : ∀ q x, J q (J q x) = -x)
    (hPr : IsCxProj J Φ Pr) (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ) (hkk : ℓ + m ≤ k) (hu : W.IsTargetMap E k m' u)
    (ξ : ((W.cxBundle V).sp ℓ hℓ).levelSub (W.fibSub u Φ Pr ℓ hℓ) m) (y : X.S) :
    embC Φ J (u y) ∘L (W.fibEquiv hΦ hJ hJ2 hPr hk hℓ hkk hu ξ).1 y = (W.cxBundle V).ev hℓ m y ξ.1 := by
  have h := (W.alongEquiv hΦ hJ hJ2 hPr hk hℓ hkk hu).apply_symm_apply
    ⟨_, (EndSystem.mem_levelSub_fibSub ξ.1).1 ξ.2⟩
  exact congrFun (congrArg Subtype.val h) y

/-- **The projection onto the fibre** on level `m`, for a map of class `k ≥ ℓ + m`: a bounded projection with image the elements of
level `m` of the fibre. -/
theorem EndSystem.IsTargetMap.exists_levelProj (hu : W.IsTargetMap E k m' u) (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ) (hPr : IsCxProj J Φ Pr)
    (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ) (hkk : ℓ + m ≤ k) :
    ∃ T : ((W.cxBundle V).sp ℓ hℓ) m →L[ℝ] ((W.cxBundle V).sp ℓ hℓ) m,
      (∀ ξ y, (W.cxBundle V).ev hℓ m y (T ξ) = Pr (Φ (u y)) ∘L (W.cxBundle V).ev hℓ m y ξ) ∧ (∀ ξ, T (T ξ) = T ξ) ∧
        ∀ ξ, T ξ = ξ ↔ ξ ∈ ((W.cxBundle V).sp ℓ hℓ).levelSub (W.fibSub u Φ Pr ℓ hℓ) m := by
  obtain ⟨T, hT⟩ := (hu.coeff hk hΦ hPr.smooth).exists_levelOp (W.cxBundle V) (W.cxBundle V) hk hℓ hkk fun y _ v => hPr.mulI _ v
  refine ⟨T, hT, fun ξ => (W.cxBundle V).ev_inj fun y => ?_, fun ξ => ?_⟩
  · rw [hT, hT]
    exact ContinuousLinearMap.ext fun v => hPr.idem (u y) _
  · rw [EndSystem.mem_levelSub_fibSub, EndSystem.mem_cxFib]
    refine ⟨fun h => ⟨EndSystem.EndBundle.ev_mem_forms _ ξ, fun y _ v => ?_⟩, fun h => (W.cxBundle V).ev_inj fun y => ?_⟩
    · exact congrArg (fun S : E2 →L[ℝ] Cx V => S v) ((hT ξ y).symm.trans (by rw [h]))
    · rw [hT]
      refine ContinuousLinearMap.ext fun v => ?_
      by_cases hy : y ∈ W.pts
      · have h0 := (EndSystem.EndBundle.ev_mem_forms (W.cxBundle V) ξ).1.zero y hy
        rw [ContinuousLinearMap.comp_apply, h0]; simp
      · exact h.2 y hy v

/-- **The fibre over a smooth map is an sc-subspace.** -/
theorem EndSystem.isScSubspace_fibSub (hu : ∀ k, ∃ k' ≥ k, ∃ m', W.IsTargetMap E k' m' u) (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ)
    (hPr : IsCxProj J Φ Pr) (hℓ : 2 ≤ ℓ) : ((W.cxBundle V).sp ℓ hℓ).IsScSubspace (W.fibSub u Φ Pr ℓ hℓ) := by
  have hM : ∀ k, W.IsLoopCoeff k fun y => Pr (Φ (u y)) := fun k => by
    obtain ⟨k', hk', m', h⟩ := hu (max 3 k)
    have h1 := h.coeff ((le_max_left _ _).trans hk') hΦ hPr.smooth
    have hkk : k ≤ k' := (le_max_right 3 k).trans hk'
    refine ⟨fun y hy => ?_, fun x hx => ?_⟩
    · have : Nonempty X.S := ⟨y⟩
      exact LocClass.mono (X := X.conn) hkk (h1.loc y hy)
    · obtain ⟨φ, hφ, ρ, w, h2⟩ := h1.end_ x hx
      exact ⟨φ, hφ, ρ, w, h2.smooth, h2.per, P1WiEnd.mono hkk h2.cls⟩
  obtain ⟨T, hT⟩ := EndSystem.exists_scOp_of_coeff (W.cxBundle V) (W.cxBundle V) hM hℓ fun y _ v => hPr.mulI _ v
  have h1 : W.fibSub u Φ Pr ℓ hℓ = LinearMap.ker ((ContinuousLinearMap.id ℝ _ - T 0 :
      ((W.cxBundle V).sp ℓ hℓ) 0 →L[ℝ] ((W.cxBundle V).sp ℓ hℓ) 0) : ((W.cxBundle V).sp ℓ hℓ) 0 →ₗ[ℝ] ((W.cxBundle V).sp ℓ hℓ) 0) := by
    ext ξ
    have h2 : ξ - T 0 ξ = 0 ↔ ξ ∈ W.fibSub u Φ Pr ℓ hℓ := by
      rw [sub_eq_zero]
      refine ⟨fun h y _ v => ?_, fun h => (W.cxBundle V).ev_inj fun y => ?_⟩
      · exact congrArg (fun S : E2 →L[ℝ] Cx V => S v) ((hT 0 ξ y).symm.trans (by rw [← h]))
      · rw [hT]
        refine ContinuousLinearMap.ext fun v => ?_
        by_cases hy : y ∈ W.pts
        · have h0 := (EndSystem.EndBundle.ev_mem_forms (W.cxBundle V) ξ).1.zero y hy
          rw [ContinuousLinearMap.comp_apply, h0]; simp
        · exact (h y hy v).symm
    exact h2.symm
  rw [h1]
  refine isScSubspace_of_proj T fun ξ => (W.cxBundle V).ev_inj fun y => ?_
  rw [hT, hT]
  exact ContinuousLinearMap.ext fun v => hPr.idem (u y) _

end Fibre

/-! ## 7. The Cauchy–Riemann form -/

section CauchyRiemann

/-- The differential `T(a, u)(y) : T_yS → ℝ × T_{u(y)}Q`. -/
def NodedSurface.tmap (X : NodedSurface) (a : X.S → ℝ) (u : X.S → Q) (y : X.S) : E2 →L[ℝ] ℝ × E :=
  (X.d a y).prod (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y)

open Classical in
/-- **The form `½ (T ũ + J̃(u) T ũ j)`**, `ũ = (a, u)`, with the value `0` on the finite set `Z`. -/
def crForm (Z : Set X.S) (J : Q → ℝ × E →L[ℝ] ℝ × E) (a : X.S → ℝ) (u : X.S → Q) (y : X.S) : E2 →L[ℝ] ℝ × E :=
  if y ∈ Z then 0 else (1 / 2 : ℝ) • (X.tmap a u y + J (u y) ∘L X.tmap a u y ∘L X.j.J y)

variable {W : EndSystem X} {J : Q → ℝ × E →L[ℝ] ℝ × E} {k ℓ m : ℕ} {a : X.S → ℝ} {u : X.S → Q} {Φ : Q → V} {y : X.S}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
lemma crForm_of_mem {Z : Set X.S} (hy : y ∈ Z) : crForm Z J a u y = 0 := if_pos hy

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
lemma crForm_of_notMem {Z : Set X.S} (hy : y ∉ Z) (v : E2) :
    crForm Z J a u y v = (1 / 2 : ℝ) • (X.tmap a u y v + J (u y) (X.tmap a u y (X.j.J y v))) := by
  rw [crForm, if_neg hy]; rfl

/-- The differential of `(a, Φ ∘ u)`. -/
theorem d_emb (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ) (ha : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a y)
    (hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u y) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × V) (fun z => (a z, Φ (u z))) y ∧
      X.d (fun z => (a z, Φ (u z))) y = hatV E Φ (u y) ∘L X.tmap a u y := by
  obtain ⟨D, hD⟩ : ∃ D : E2 →L[ℝ] E, D = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y := ⟨_, rfl⟩
  have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u y D := hD ▸ hu.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, V) Φ (u y) (dEmb (V := V) E Φ (u y)) := (hΦ.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, V) (fun z => Φ (u z)) y (dEmb (V := V) E Φ (u y) ∘L D) := h2.comp y h1
  have h4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a y (X.d a y) := ha.hasMFDerivAt
  have h5 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × V) (fun z => (a z, Φ (u z))) y ((X.d a y).prod (dEmb (V := V) E Φ (u y) ∘L D)) :=
    ⟨h4.1.prodMk h3.1, h4.2.prodMk h3.2⟩
  refine ⟨h5.mdifferentiableAt, h5.mfderiv.trans ?_⟩
  rw [NodedSurface.tmap, ← hD]
  exact ContinuousLinearMap.ext fun v => (hatV_apply Φ (u y) ((X.d a y).prod D v)).symm

/-- **The form `½ (T ũ + J̃ T ũ j)` of a map of class `(ℓ + m + 1, w_m)` is of class `(ℓ + m, w_m)`**: at the points of `W` the
asymptotic cylinder `(As + c, q(t))` satisfies the Cauchy–Riemann equation, so that no constant term remains. -/
theorem EndSystem.IsCylMap.crForm_mem (h : W.IsCylMap J (ℓ + m + 1) m a u) (hΦ : IsProperEmbedding E Φ) (hJ : IsSmoothCyl J)
    (hJ2 : ∀ q x, J q (J q x) = -x) (hℓ : 2 ≤ ℓ) : crForm W.pts J a u ∈ W.along J u ℓ m := by
  have hk : 3 ≤ ℓ + m + 1 := by omega
  have hu := h.target
  refine (EndSystem.mem_along_iff hΦ hJ hJ2 hk hℓ (Nat.le_succ _) hu).2 ?_
  obtain ⟨M, hM, hMe⟩ := exists_contDiff_embC hΦ hJ
  obtain ⟨N, hN, hNe⟩ := exists_extension_hatV hΦ hJ
  have cM := hu.coeff hk hΦ.contMDiff hM
  have cN := hu.coeff hk hΦ.contMDiff hN
  set g : X.S → ℝ × V := fun z => (a z, Φ (u z)) with hg
  have hmd : ∀ y ∉ W.pts, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × V) g y ∧ X.d g y = hatV E Φ (u y) ∘L X.tmap a u y := fun y hy =>
    d_emb hΦ.contMDiff ((NodedSurface.contMDiffAt_of_isHlocNear hk ((EndSystem.eventually_notMem hy).mono fun z hz => (h.cont z hz).1)
      (h.loc y hy).1).mdifferentiableAt one_ne_zero) (hu.mdiff hk hy)
  have hform : ∀ y ∉ W.pts, ∀ v, cxRead Φ J u (crForm W.pts J a u) y v =
      M (Φ (u y)) ((1 / 2 : ℝ) • (X.d g y v + N (Φ (u y)) (X.d g y (X.j.J y v)))) := fun y hy v => by
    rw [cxRead_apply, crForm_of_notMem hy, ← hMe, (hmd y hy).2, map_smul, map_add]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hNe]
  refine ⟨⟨fun y hy v => ?_, fun y hy => ?_⟩, fun x hx => ?_, fun y hy => ?_⟩
  · rw [cxRead_apply, cxRead_apply]
    change _ = -mulI V _
    rw [← embC_apply_J Φ hJ2, ← map_neg]
    congr 1
    rw [crForm_of_notMem hy, crForm_of_notMem hy, X.j.J_J, map_neg, map_neg, map_smul, map_add, hJ2, ← smul_neg]
    congr 1
    abel
  · change embC Φ J (u y) ∘L crForm W.pts J a u y = 0
    rw [crForm_of_mem hy, ContinuousLinearMap.comp_zero]
  · obtain ⟨φ, hφ, A, c, q, q1, q2, q3, ha, hq⟩ := h.end_ x hx
    have hE := loopEnd_emb hΦ.contMDiff (W.w_pos m x).le q1 q2 hq
    set b : ℝ → V := fun t => Φ (q t) with hb
    set D : ℝ × ℝ → ℝ × V := fun p => g (X.polar φ p) - (A * p.1 + c, b p.2) with hD
    have h1 : P1WiEnd (ℓ + m + 1) (W.w m x) D :=
      ((ha.clm (ContinuousLinearMap.inl ℝ ℝ V)).add (hE.cls.clm (ContinuousLinearMap.inr ℝ ℝ V))).congr (s₁ := 0) fun p _ => by
        simp [hD, hg]
    obtain ⟨h2, h3⟩ := end_fderiv (by omega) h1
    have hbd : ∀ t, HasDerivAt b (dEmb (V := V) E Φ (q t) ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) q t : ℝ →L[ℝ] E) 1)) t := fun t => by
      obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] E, L = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) q t := ⟨_, rfl⟩
      have e1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) q t L := hL ▸ (q1.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
      have e2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, V) Φ (q t) (dEmb (V := V) E Φ (q t)) :=
        (hΦ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
      have e3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) b t (dEmb (V := V) E Φ (q t) ∘L L) := e2.comp t e1
      rw [← hL]
      have e4 : HasFDerivAt b (dEmb (V := V) E Φ (q t) ∘L L) t := e3.hasFDerivAt
      exact e4.hasDerivAt
    have hbs : ContDiff ℝ ∞ b := hE.smooth
    have hdb : ∀ t, deriv b (t + 1) = deriv b t := fun t => by
      rw [← deriv_comp_add_const]; congr 1; funext t; exact hE.per t
    have hds : ContDiff ℝ ∞ fun t => ((0 : ℝ), deriv b t) := contDiff_const.prodMk (contDiff_infty_iff_deriv.1 hbs).2
    -- the derivatives of `(a, Φ ∘ u)`
    obtain ⟨s₁, hs₁⟩ := hφ.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
    have hder : ∀ p : ℝ × ℝ, s₁ ≤ p.1 →
        X.d g (X.polar φ p) (X.ds φ (X.polar φ p)) = fderiv ℝ D p (1, 0) + (A, 0) ∧
        X.d g (X.polar φ p) (X.j.J (X.polar φ p) (X.ds φ (X.polar φ p))) = fderiv ℝ D p (0, 1) + (0, deriv b p.2) := fun p hp => by
      obtain ⟨e1, e2⟩ := hs₁ p hp
      have e3 := NodedSurface.d_polar hφ e1 (hmd _ e2).1
      have e4 : HasFDerivAt (fun p : ℝ × ℝ => (A * p.1 + c, b p.2)) ((A • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (((1 : ℝ →L[ℝ] ℝ).smulRight (deriv b p.2)) ∘L ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_smul A |>.add_const c).prodMk
          (((hbd p.2).differentiableAt.hasDerivAt).hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
      have e5 : fderiv ℝ D p = _ := (e3.sub e4).fderiv
      have e6 : φ (X.polar φ p) = expPolar p := φ.right_inv e1
      have e7 : X.polar φ p ∈ φ.source := φ.map_target e1
      rw [e5]
      constructor
      · rw [NodedSurface.ds, e6]
        simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply, areaPLin_apply]
        simp
        congr 2; ring
      · rw [NodedSurface.ds, hφ.J_vec e7, e6]
        simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply, areaPLin_apply]
        simp
        congr 2; ring
    have hzero : ∀ t, ((A, 0) : ℝ × V) + N (b t) (0, deriv b t) = 0 := fun t => by
      have e1 := congrArg (hatV E Φ (q t)) (q3 t)
      rw [map_add, map_zero, ← hNe, hatV_apply, hatV_apply, map_zero] at e1
      rw [(hbd t).deriv]
      exact e1
    obtain ⟨φ', hφ', -⟩ := cN.end_ x hx
    have lN : LoopEnd (ℓ + m + 1) (W.w m x) (fun p => N (Φ (u (X.polar φ p)))) fun t => N (b t) := hE.comp (by omega) hN
    have lM : LoopEnd (ℓ + m + 1) (W.w m x) (fun p => M (Φ (u (X.polar φ p)))) fun t => M (b t) := hE.comp (by omega) hM
    have t1 := lN.apply_end hk (by omega) (Nat.le_succ (ℓ + m)) h3
    have t2 : P1WiEnd (ℓ + m) (W.w m x) fun p => N (Φ (u (X.polar φ p))) (0, deriv b p.2) - N (b p.2) (0, deriv b p.2) :=
      P1WiEnd.mono (Nat.le_succ _) (lN.sub_apply hds fun t => by rw [hdb])
    have t3 := lM.apply_end hk (by omega) (Nat.le_succ (ℓ + m))
      (((h2.add t1).add t2).clm ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × V)))
    refine ⟨φ, hφ, t3.congr (s₁ := s₁) fun p hp => ?_⟩
    rw [hform _ (hs₁ p hp).2, (hder p hp).1, (hder p hp).2]
    congr 1
    refine (congrArg _ ?_ : (1 / 2 : ℝ) • (fderiv ℝ D p (1, 0) + N (Φ (u (X.polar φ p))) (fderiv ℝ D p (0, 1)) +
      (N (Φ (u (X.polar φ p))) (0, deriv b p.2) - N (b p.2) (0, deriv b p.2))) = _)
    rw [map_add, eq_neg_of_add_eq_zero_left (hzero p.2)]
    abel
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
    have hloc : ∀ᶠ z in 𝓝 y, SobInvHloc (ℓ + m + 1) g z := by
      filter_upwards [EndSystem.eventually_notMem hy] with z hz
      have hz' := EndSystem.eventually_notMem hz
      have e1 := (NodedSurface.isHlocNear_iff_model (hz'.mono fun z hz => (h.cont z hz).1)).1 (h.loc z hz).1
      have e2 := SFT.hloc_comp hk (hz'.mono hu.cont) (h.loc z hz).2 hΦ.contMDiff
      refine NodedSurface.hloc_congr (hloc_add (NodedSurface.hloc_clm e1 (ContinuousLinearMap.inl ℝ ℝ V))
        (NodedSurface.hloc_clm e2 (ContinuousLinearMap.inr ℝ ℝ V))) (Eventually.of_forall fun w => ?_)
      simp [hg]
    have h1 := NodedSurface.hloc_d (by omega) hloc hφ hφ.1 1
    have h2 := NodedSurface.hloc_d (by omega) hloc hφ hφ.1 Complex.I
    have t1 := hloc_apply hk (by omega) (Nat.le_succ (ℓ + m)) (cN.loc y hy) h2
    have t2 := hloc_apply hk (by omega) (Nat.le_succ (ℓ + m)) (cM.loc y hy)
      (NodedSurface.hloc_clm (hloc_add h1 t1) ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × V)))
    refine ⟨φ, hφ, NodedSurface.hloc_congr t2 ?_⟩
    filter_upwards [EndSystem.eventually_notMem hy, φ.open_source.mem_nhds hφ.1] with z hz hzs
    rw [hform z hz, hφ.J_vec hzs, mul_one]
    rfl

end CauchyRiemann

/-! ## 8. The action of isomorphisms -/

section Action

variable {X Y Z : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The action of an isomorphism `φ`**: `φ_* e = e ∘ Tφ⁻¹`. -/
def pushForm (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : X.Iso Y) : (X.S → E2 →L[ℝ] F) →ₗ[ℝ] Y.S → E2 →L[ℝ] F where
  toFun e y := e (φ.symm.φ y) ∘L φ.symm.D y
  map_add' _ _ := funext fun _ => ContinuousLinearMap.add_comp _ _ _
  map_smul' _ _ := funext fun _ => ContinuousLinearMap.smul_comp _ _ _

lemma pushForm_apply (φ : X.Iso Y) (e : X.S → E2 →L[ℝ] F) (y : Y.S) (v : E2) :
    pushForm F φ e y v = e (φ.symm.φ y) (φ.symm.D y v) := rfl

/-- `(φ_* e)(φ(x)) ∘ Tφ(x) = e(x)`. -/
lemma pushForm_φ (φ : X.Iso Y) (e : X.S → E2 →L[ℝ] F) (x : X.S) (v : E2) : pushForm F φ e (φ.φ x) (φ.D x v) = e x v := by
  rw [pushForm_apply, φ.D_symm_apply, φ.symm_φ_apply]

/-- `φ_* e` is determined by its values at `φ(x)` on the vectors `Tφ(x) v`. -/
lemma pushForm_unique (φ : X.Iso Y) {e : X.S → E2 →L[ℝ] F} {e' : Y.S → E2 →L[ℝ] F} (h : ∀ x v, e' (φ.φ x) (φ.D x v) = e x v) :
    e' = pushForm F φ e := by
  funext y
  obtain ⟨x, rfl⟩ := φ.surjective y
  refine ContinuousLinearMap.ext fun v => ?_
  rw [← φ.D_apply_symm x v, h, pushForm_φ]

theorem pushForm_refl (e : X.S → E2 →L[ℝ] F) : pushForm F (NodedSurface.Iso.refl X) e = e :=
  (pushForm_unique _ fun x v => by
    have h : (NodedSurface.Iso.refl X).D x v = v :=
      congrArg (fun T : E2 →L[ℝ] E2 => T v) (mfderiv_id (I := 𝓘(ℝ, E2)) (x := x))
    rw [h]; rfl).symm

theorem pushForm_trans (φ : X.Iso Y) (ψ : Y.Iso Z) (e : X.S → E2 →L[ℝ] F) :
    pushForm F (φ.trans ψ) e = pushForm F ψ (pushForm F φ e) :=
  (pushForm_unique _ fun x v => by
    rw [NodedSurface.Iso.D_trans]
    change pushForm F ψ (pushForm F φ e) (ψ.φ (φ.φ x)) (ψ.D (φ.φ x) (φ.D x v)) = _
    rw [pushForm_φ, pushForm_φ]).symm

/-- The coordinate vector fields correspond to each other. -/
theorem NodedSurface.Iso.D_vec (e : X.Iso Y) {φ : OpenPartialHomeomorph Y.S ℂ} {x : X.S} {y : Y.S} (hφ : Y.IsHolChart φ y)
    (hx : e.φ x ∈ φ.source) (c : ℂ) : e.D x (X.vec (e.chart φ) x c) = Y.vec φ (e.φ x) c := by
  have hc : X.IsHolChart (e.chart φ) (e.φ.symm y) := NodedSurface.IsHolChart.comp_iso e (by rwa [e.φ.apply_symm_apply])
  have hs : x ∈ (e.chart φ).source := by rw [e.chart_source]; exact hx
  have h1 := hc.hasMFDerivAt_symm hs
  have h2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) e.φ ((e.chart φ).symm (e.chart φ x)) (e.D x) := by
    rw [(e.chart φ).left_inv hs]; exact (e.mdiff x).hasMFDerivAt
  have h3 := (h2.comp (e.chart φ x) h1).mfderiv
  have h4 : ⇑e.φ ∘ ⇑(e.chart φ).symm = φ.symm := funext fun z => e.φ_chart_symm φ z
  rw [h4] at h3
  exact (congrArg (fun T : ℂ →L[ℝ] E2 => T c) h3).symm

variable {W : EndSystem X} {W' : EndSystem Y} {W'' : EndSystem Z} {J : Q → ℝ × E →L[ℝ] ℝ × E} {ℓ m : ℕ} {u : X.S → Q} {u' : Y.S → Q}
  {u'' : Z.S → Q}

/-- The isomorphism `φ` carries the points with weights and the map `u` to those on `Y`. -/
structure IsoAlong (φ : X.Iso Y) (W : EndSystem X) (W' : EndSystem Y) (u : X.S → Q) (u' : Y.S → Q) : Prop where
  pts : ∀ x, φ.φ x ∈ W'.pts ↔ x ∈ W.pts
  w : ∀ m, ∀ x ∈ W.pts, W'.w m (φ.φ x) = W.w m x
  map : ∀ x ∉ W.pts, u' (φ.φ x) = u x

theorem IsoAlong.refl (W : EndSystem X) (u : X.S → Q) : IsoAlong (NodedSurface.Iso.refl X) W W u u :=
  ⟨fun _ => Iff.rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem IsoAlong.symm {φ : X.Iso Y} (h : IsoAlong φ W W' u u') : IsoAlong φ.symm W' W u' u where
  pts y := by obtain ⟨x, rfl⟩ := φ.surjective y; rw [φ.symm_φ_apply, h.pts]
  w m y hy := by obtain ⟨x, rfl⟩ := φ.surjective y; rw [φ.symm_φ_apply, h.w m x ((h.pts x).1 hy)]
  map y hy := by obtain ⟨x, rfl⟩ := φ.surjective y; rw [φ.symm_φ_apply, h.map x fun h1 => hy ((h.pts x).2 h1)]

theorem IsoAlong.trans {φ : X.Iso Y} {ψ : Y.Iso Z} (h : IsoAlong φ W W' u u') (h' : IsoAlong ψ W' W'' u' u'') :
    IsoAlong (φ.trans ψ) W W'' u u'' where
  pts x := (h'.pts _).trans (h.pts x)
  w m x hx := (h'.w m _ ((h.pts x).2 hx)).trans (h.w m x hx)
  map x hx := (h'.map _ fun h1 => hx ((h.pts x).1 h1)).trans (h.map x hx)

/-- **Isomorphisms carry forms along `u` to forms along `u ∘ φ⁻¹`, on every level.** -/
theorem IsoAlong.push_mem {φ : X.Iso Y} (h : IsoAlong φ W W' u u') {e : X.S → E2 →L[ℝ] ℝ × E} (he : e ∈ W.along J u ℓ m) :
    pushForm (ℝ × E) φ e ∈ W'.along J u' ℓ m := by
  have key : ∀ {χ : OpenPartialHomeomorph Y.S ℂ} {y : Y.S} (_ : Y.IsHolChart χ y) {x : X.S} (_ : φ.φ x ∈ χ.source) (c : ℂ),
      pushForm (ℝ × E) φ e (φ.φ x) (Y.vec χ (φ.φ x) c) = e x (X.vec (φ.chart χ) x c) := fun hχ x hx c => by
    rw [← φ.D_vec hχ hx, pushForm_φ]
  refine ⟨⟨fun y hy v => ?_, fun y hy => ?_⟩, fun c f hf => ⟨fun y hy χ hχ => ?_, fun y hy χ x' hχ hs v => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := φ.surjective y
    have hx : x ∉ W.pts := fun h1 => hy ((h.pts x).2 h1)
    rw [← φ.D_apply_symm x v, ← φ.D_J, pushForm_φ, pushForm_φ, he.1.anti x hx, h.map x hx]
  · obtain ⟨x, rfl⟩ := φ.surjective y
    refine ContinuousLinearMap.ext fun v => ?_
    rw [← φ.D_apply_symm x v, pushForm_φ, he.1.zero x ((h.pts x).1 hy)]; rfl
  · obtain ⟨x, rfl⟩ := φ.surjective y
    have hx := (h.pts x).1 hy
    have hχ' : X.IsHolChart (φ.chart χ) x := NodedSurface.IsHolChart.comp_iso φ hχ
    obtain ⟨s, hs⟩ := hχ'.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
    rw [h.w m x hx]
    refine ((he.2 c f hf).1 x hx _ hχ').congr (s₁ := s) fun p hp => ?_
    obtain ⟨h1, h2⟩ := hs p hp
    have h3 : φ.φ (X.polar (φ.chart χ) p) ∈ χ.source := by
      have := (φ.chart χ).map_target h1
      rwa [φ.chart_source] at this
    rw [← φ.φ_polar, show Y.ds χ (φ.φ (X.polar (φ.chart χ) p)) = Y.vec χ _ _ from rfl, key hχ h3, h.map _ h2]
    rfl
  · obtain ⟨x, rfl⟩ := φ.surjective y
    have hx : x ∉ W.pts := fun h1 => hy ((h.pts x).2 h1)
    have hc : X.IsHolChart (φ.chart χ) (φ.φ.symm x') := NodedSurface.IsHolChart.comp_iso φ (by rwa [φ.φ.apply_symm_apply])
    have h1 := (he.2 c f hf).2 x hx _ _ hc (by rw [φ.chart_source]; exact hs) v
    have h2 : SobInvHloc (ℓ + m) (fun z => dTest c f (u z) (e z (X.vec (φ.chart χ) z v))) (φ.φ.symm (φ.φ x)) := by
      rwa [φ.φ.symm_apply_apply]
    refine NodedSurface.hloc_congr (sobInvHloc_diffeo φ.φ.symm h2) ?_
    filter_upwards [EndSystem.eventually_notMem hy, χ.open_source.mem_nhds hs] with y hy' hys
    obtain ⟨z, rfl⟩ := φ.surjective y
    rw [key hχ hys, h.map z fun h1 => hy' ((h.pts z).2 h1), φ.φ.symm_apply_apply]

/-- **The action of an isomorphism on the forms along a map**, a linear isomorphism on every level. -/
def IsoAlong.push {φ : X.Iso Y} (h : IsoAlong φ W W' u u') (J : Q → ℝ × E →L[ℝ] ℝ × E) (ℓ m : ℕ) :
    W.along J u ℓ m ≃ₗ[ℝ] W'.along J u' ℓ m :=
  LinearEquiv.ofLinearMap ((pushForm (ℝ × E) φ).restrict fun _ he => h.push_mem he)
    ((pushForm (ℝ × E) φ.symm).restrict fun _ he => h.symm.push_mem he)
    (LinearMap.ext fun e => Subtype.ext (funext fun y => by
      obtain ⟨x, rfl⟩ := φ.surjective y
      refine ContinuousLinearMap.ext fun v => ?_
      change pushForm (ℝ × E) φ (pushForm (ℝ × E) φ.symm e.1) (φ.φ x) v = e.1 (φ.φ x) v
      rw [pushForm_apply, φ.symm_φ_apply]
      have h1 := pushForm_φ φ.symm e.1 (φ.φ x) v
      rwa [φ.symm_φ_apply] at h1))
    (LinearMap.ext fun e => Subtype.ext (funext fun x => by
      refine ContinuousLinearMap.ext fun v => ?_
      change pushForm (ℝ × E) φ.symm (pushForm (ℝ × E) φ e.1) x v = e.1 x v
      have h1 := pushForm_φ φ.symm (pushForm (ℝ × E) φ e.1) (φ.φ x) (φ.D x v)
      rwa [φ.symm_φ_apply, φ.D_symm_apply, pushForm_φ] at h1))

theorem IsoAlong.push_coe {φ : X.Iso Y} (h : IsoAlong φ W W' u u') (e : W.along J u ℓ m) :
    ((h.push J ℓ m e : W'.along J u' ℓ m) : Y.S → E2 →L[ℝ] ℝ × E) = pushForm (ℝ × E) φ e.1 := rfl

/-- **The Cauchy–Riemann form is equivariant**: under isomorphisms, under shifts of `a` which are locally constant, and under changes of
the values on the finite set. -/
theorem push_crForm (φ : X.Iso Y) {S : Set X.S} {S' : Set Y.S} (hS : S.Finite) (hSS : ∀ x, φ.φ x ∈ S' ↔ x ∈ S) {a : X.S → ℝ} {a' : Y.S → ℝ}
    {c : X.S → ℝ} (hc : IsLocallyConstant c) (ha : ∀ x ∉ S, a' (φ.φ x) = a x + c x) (hu : ∀ x ∉ S, u' (φ.φ x) = u x)
    (hd : ∀ y ∉ S', MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a' y ∧ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u' y) :
    crForm S' J a' u' = pushForm (ℝ × E) φ (crForm S J a u) := by
  refine pushForm_unique φ fun x v => ?_
  by_cases hx : x ∈ S
  · rw [crForm_of_mem hx, crForm_of_mem ((hSS x).2 hx)]; rfl
  have hy : φ.φ x ∉ S' := fun h1 => hx ((hSS x).1 h1)
  obtain ⟨h1, h2⟩ := hd _ hy
  have hev : ∀ᶠ z in 𝓝 x, z ∉ S := hS.isClosed.isOpen_compl.mem_nhds hx
  have key : ∀ w, Y.tmap a' u' (φ.φ x) (φ.D x w) = X.tmap a u x w := fun w => by
    have h3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fun z => a' (φ.φ z)) x (Y.d a' (φ.φ x) ∘L φ.D x) :=
      h1.hasMFDerivAt.comp x (φ.mdiff x).hasMFDerivAt
    have h4 := (h2.hasMFDerivAt.comp x (φ.mdiff x).hasMFDerivAt).mfderiv
    have h5 : X.d a x = Y.d a' (φ.φ x) ∘L φ.D x := by
      have e1 : (fun z => a' (φ.φ z) - c x) =ᶠ[𝓝 x] a := by
        filter_upwards [hev, hc.eventually_eq x] with z hz hz'
        rw [ha z hz, hz']; ring
      have e2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fun z => a' (φ.φ z) - c x) x (Y.d a' (φ.φ x) ∘L φ.D x) :=
        ⟨h3.1.sub continuousAt_const, h3.2.sub_const (c x)⟩
      exact (e2.congr_of_eventuallyEq e1.symm).mfderiv
    have h6 : u' ∘ φ.φ =ᶠ[𝓝 x] u := hev.mono fun z hz => hu z hz
    have h7 := h6.mfderiv_eq.symm.trans h4
    refine Prod.ext ?_ ?_
    · exact (congrArg (fun T : E2 →L[ℝ] ℝ => T w) h5).symm
    · exact (congrArg (fun T : E2 →L[ℝ] E => T w) h7).symm
  rw [crForm_of_notMem hx, crForm_of_notMem hy, key, ← φ.D_J, key, hu x hx]

end Action

/-! ## 9. Change of the complex structure of the surface (14.4) -/

section StructureChange

variable (X) in
/-- The surface with the complex structure `κ`. -/
def NodedSurface.withJ (κ : AlmostComplexStructure E2 X.S) : NodedSurface where
  S := X.S
  j := κ
  nodes := X.nodes
  finite_nodes := X.finite_nodes
  not_diag := X.not_diag
  disjoint := X.disjoint

/-- The same points and weights, on the surface with another complex structure. -/
def EndSystem.withJ (W : EndSystem X) (κ : AlmostComplexStructure E2 X.S) : EndSystem (X.withJ κ) where
  Γ := W.Γ
  D := W.D
  finite := W.finite
  sub := W.sub
  disj := W.disj
  w := W.w
  pos := W.pos
  mono := W.mono
  lt := W.lt

variable {W : EndSystem X} {κ : AlmostComplexStructure E2 X.S} {J : Q → ℝ × E →L[ℝ] ℝ × E} {k ℓ m : ℕ} {u : X.S → Q} {x x' y : X.S}
  {φ φ' : OpenPartialHomeomorph X.S ℂ}

/-- A coordinate which is holomorphic for `κ₁` is, near a point near which `κ₁ = κ₂`, holomorphic for `κ₂`. -/
theorem exists_restr_holChart {κ₁ κ₂ : AlmostComplexStructure E2 X.S} (h : (X.withJ κ₁).IsHolChart φ' x) (hκ : ∀ᶠ z in 𝓝 x, κ₁.J z = κ₂.J z) :
    ∃ φ : OpenPartialHomeomorph X.S ℂ, (X.withJ κ₂).IsHolChart φ x ∧ (φ.symm : ℂ → X.S) = φ'.symm ∧ (φ : X.S → ℂ) = φ' := by
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1 hκ
  refine ⟨φ'.restrOpen U hUo, ⟨⟨h.1, hxU⟩, h.2.1, fun y hy => ?_⟩, rfl, rfl⟩
  obtain ⟨h1, h2⟩ := h.2.2 y hy.1
  refine ⟨h1, fun v => ?_⟩
  have h3 := h2 v
  change (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ' y (κ₁.J y v)) = _ at h3
  rw [hU y hy.2] at h3
  exact h3

/-- The change of the two coordinates. -/
theorem mixed_change (hφ : X.IsHolChart φ x) (hφ' : (X.withJ κ).IsHolChart φ' x') (hy : y ∈ φ.source) (hy' : y ∈ φ'.source) :
    HasFDerivAt (fun z => φ (φ'.symm z)) (X.dφ φ y ∘L X.vec φ' y) (φ' y) :=
  hφ'.d_vec hy' (hφ.2.2 y hy).1

theorem mixed_smooth (hφ : X.IsHolChart φ x) (hφ' : (X.withJ κ).IsHolChart φ' x') (hy : y ∈ φ.source) (hy' : y ∈ φ'.source) (c : ℂ) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun z => X.dφ φ z (X.vec φ' z c)) y := by
  have h0 : ContDiffAt ℝ ∞ (fun z => φ (φ'.symm z)) (φ' y) := by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := φ) (φ' y) ?_ (hφ'.smooth_symm _ (φ'.map_source hy')))
    rw [φ'.left_inv hy']; exact hφ.smooth y hy
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ (fun z => fderiv ℝ (fun w => φ (φ'.symm w)) (φ' z)) y :=
    (h0.fderiv_right (m := ∞) (by simp)).contMDiffAt.comp y (hφ'.smooth y hy')
  refine (h1.clm_apply (contMDiffAt_const (c := c))).congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hy, φ'.open_source.mem_nhds hy'] with z hz hz'
  rw [(mixed_change hφ hφ' hz hz').fderiv]; rfl

/-- The coordinate `f(z)` of `χ(∂'_x)` in the chart `φ`, where `χ = ½ (id - j κ)`. -/
def chiFactor (κ : AlmostComplexStructure E2 X.S) (φ φ' : OpenPartialHomeomorph X.S ℂ) (z : X.S) : ℂ :=
  X.dφ φ z (shiftJ X.j κ z (X.vec φ' z 1))

/-- `χ` is multiplication by `f(z)` in the two coordinates. -/
theorem shiftJ_vec (hφ : X.IsHolChart φ x) (hφ' : (X.withJ κ).IsHolChart φ' x') (hy : y ∈ φ.source) (hy' : y ∈ φ'.source) (v : ℂ) :
    shiftJ X.j κ y (X.vec φ' y v) = X.vec φ y (chiFactor κ φ φ' y * v) := by
  have h1 : κ.J y (X.vec φ' y 1) = X.vec φ' y Complex.I := by
    have := hφ'.J_vec hy' 1
    rwa [mul_one] at this
  have h2 : X.dφ φ y (shiftJ X.j κ y (X.vec φ' y Complex.I)) = Complex.I * chiFactor κ φ φ' y := by
    rw [← h1, shiftJ_comp]; exact (hφ.2.2 y hy).2 _
  have h3 : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp [Complex.re_add_im]
  have h4 : X.dφ φ y (shiftJ X.j κ y (X.vec φ' y v)) = chiFactor κ φ φ' y * v := by
    conv_lhs => rw [h3]
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h2]
    change v.re • chiFactor κ φ φ' y + _ = _
    conv_rhs => rw [h3]
    simp only [Complex.real_smul]
    ring
  rw [← h4, hφ.vec_dφ hy]

theorem chiFactor_smooth (hφ : X.IsHolChart φ x) (hφ' : (X.withJ κ).IsHolChart φ' x') (hy : y ∈ φ.source) (hy' : y ∈ φ'.source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (chiFactor κ φ φ') y := by
  have h3 : ContDiff ℝ ∞ fun q : ℂ × ℂ => (1 / 2 : ℝ) • (q.1 - Complex.I * q.2) :=
    (contDiff_fst.sub (contDiff_const.mul contDiff_snd)).const_smul _
  refine (h3.contMDiff.contMDiffAt.comp y ((mixed_smooth hφ hφ' hy hy' 1).prodMk_space
    (mixed_smooth hφ hφ' hy hy' Complex.I))).congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hy, φ'.open_source.mem_nhds hy'] with z hz hz'
  have h1 : κ.J z (X.vec φ' z 1) = X.vec φ' z Complex.I := by
    have := hφ'.J_vec hz' 1
    rwa [mul_one] at this
  have h2 : X.dφ φ z (X.j.J z (X.vec φ' z Complex.I)) = Complex.I * X.dφ φ z (X.vec φ' z Complex.I) := (hφ.2.2 z hz).2 _
  rw [chiFactor, shiftJ_apply, h1, map_smul, map_sub, h2]
  rfl

theorem chiFactor_ne_zero (hφ : X.IsHolChart φ x) (hφ' : (X.withJ κ).IsHolChart φ' x') (hy : y ∈ φ.source) (hy' : y ∈ φ'.source)
    (hi : Injective (shiftJ X.j κ y)) : chiFactor κ φ φ' y ≠ 0 := fun h => by
  have h1 := shiftJ_vec (κ := κ) hφ hφ' hy hy' 1
  rw [h, zero_mul, map_zero] at h1
  have h2 := hi (h1.trans (map_zero _).symm)
  have h3 : (X.withJ κ).dφ φ' y ((X.withJ κ).vec φ' y 1) = 1 := hφ'.dφ_vec hy' 1
  have h4 : (X.withJ κ).vec φ' y 1 = 0 := h2
  rw [h4, map_zero] at h3
  exact zero_ne_one h3

omit [FiniteDimensional ℝ E] in
/-- Values of forms on smooth vector fields, from the values on the coordinate vectors. -/
theorem hloc_vec {T : X.S → E2 →L[ℝ] ℝ} (h : ∀ c : ℂ, SobInvHloc k (fun z => T z (X.vec φ z c)) y) {g : X.S → ℂ}
    (hg : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ g z) : SobInvHloc k (fun z => T z (X.vec φ z (g z))) y := by
  have h1 := NodedSurface.hloc_smul (h 1) (χ := fun z => (g z).re)
    (hg.mono fun z hz => Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp z hz)
  have h2 := NodedSurface.hloc_smul (h Complex.I) (χ := fun z => (g z).im)
    (hg.mono fun z hz => Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp z hz)
  refine NodedSurface.hloc_congr (hloc_add h1 h2) (Eventually.of_forall fun z => ?_)
  have h3 : g z = (g z).re • (1 : ℂ) + (g z).im • Complex.I := by simp [Complex.re_add_im]
  change (g z).re • T z (X.vec φ z 1) + (g z).im • T z (X.vec φ z Complex.I) = T z (X.vec φ z (g z))
  conv_rhs => rw [h3]
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]

omit [FiniteDimensional ℝ E] in
lemma ds_congr (h2 : (φ.symm : ℂ → X.S) = φ'.symm) (h3 : (φ : X.S → ℂ) = φ') (z : X.S) : X.ds φ z = X.ds φ' z := by
  have h : ∀ {f f' : ℂ → X.S} {w w' : ℂ}, f = f' → w = w' →
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) f w : ℂ →L[ℝ] E2) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) f' w' := by
    rintro f _ w _ rfl rfl; rfl
  simp only [NodedSurface.ds, NodedSurface.vec, h3]
  exact congrArg (fun T : ℂ →L[ℝ] E2 => T (-2 * Real.pi * φ' z)) (h h2 (congrFun h3 z))

/-- **`e ↦ e ∘ χ`, `χ = ½ (id - j κ)`, carries the forms for `j` to the forms for `κ`**, on every level, if `κ = j` near the points of `W`. -/
theorem EndSystem.shiftForm_mem (hκ : ∀ x ∈ W.pts, ∀ᶠ z in 𝓝 x, κ.J z = X.j.J z) {e : X.S → E2 →L[ℝ] ℝ × E} (he : e ∈ W.along J u ℓ m) :
    (fun y => e y ∘L shiftJ X.j κ y) ∈ (W.withJ κ).along J u ℓ m := by
  refine ⟨⟨fun (y : X.S) hy v => ?_, fun (y : X.S) hy => ?_⟩, fun c f hf => ⟨fun (x : X.S) (hx : x ∈ W.pts)
    (φ' : OpenPartialHomeomorph X.S ℂ) hφ' => ?_, fun (y : X.S) (hy : y ∉ W.pts) (φ' : OpenPartialHomeomorph X.S ℂ) (x' : X.S) hφ' hs v => ?_⟩⟩
  · change e y (shiftJ X.j κ y (κ.J y v)) = -J (u y) (e y (shiftJ X.j κ y v))
    rw [shiftJ_comp, he.1.anti y hy]
  · rw [he.1.zero y hy, ContinuousLinearMap.zero_comp]
  · obtain ⟨φ, h1, h2, h3⟩ := exists_restr_holChart (κ₂ := X.j) hφ' (hκ x hx)
    have hφ : X.IsHolChart φ x := h1
    obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (hκ x hx)
    refine ((he.2 c f hf).1 x hx φ hφ).congr (s₁ := s) fun p hp => ?_
    have h4 : X.polar φ p = X.polar φ' p := congrFun h2 _
    have h6 := (hs p hp).2
    rw [h4] at h6
    change _ = dTest c f (u (X.polar φ' p)) (e (X.polar φ' p) (shiftJ X.j κ (X.polar φ' p) (X.ds φ' (X.polar φ' p))))
    rw [shiftJ_eq_id h6, h4, ds_congr h2 h3]
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
    have hn : ∀ᶠ z in 𝓝 y, z ∈ φ.source ∧ z ∈ φ'.source := 
      Filter.Eventually.and (φ.open_source.mem_nhds hφ.1) (φ'.open_source.mem_nhds hs)
    refine NodedSurface.hloc_congr (X := X) (hloc_vec (T := fun z => dTest c f (u z) ∘L e z) (φ := φ) (g := fun z => chiFactor κ φ φ' z * v)
      (fun c' => (he.2 c f hf).2 y hy φ y hφ hφ.1 c') (hn.mono fun z hz =>
        (ContDiff.contMDiff (contDiff_id.mul contDiff_const)).contMDiffAt.comp z (chiFactor_smooth hφ hφ' hz.1 hz.2))) ?_
    filter_upwards [hn] with z hz
    change _ = dTest c f (u z) (e z (shiftJ X.j κ z (X.vec φ' z v)))
    rw [shiftJ_vec hφ hφ' hz.1 hz.2]; rfl

/-- Every form for `κ` arises in this way, if `χ` is injective. -/
theorem EndSystem.exists_shiftForm (hκ : ∀ x ∈ W.pts, ∀ᶠ z in 𝓝 x, κ.J z = X.j.J z) (hi : ∀ y, Injective (shiftJ X.j κ y))
    {e' : X.S → E2 →L[ℝ] ℝ × E} (he' : e' ∈ (W.withJ κ).along J u ℓ m) :
    ∃ e ∈ W.along J u ℓ m, (fun y => e y ∘L shiftJ X.j κ y) = e' := by
  have hinv : ∀ y, ∃ g : E2 →L[ℝ] E2, (∀ v, g (shiftJ X.j κ y v) = v) ∧ ∀ v, shiftJ X.j κ y (g v) = v := fun y => by
    let L := LinearEquiv.ofInjectiveEndo (shiftJ X.j κ y : E2 →ₗ[ℝ] E2) (hi y)
    exact ⟨LinearMap.toContinuousLinearMap (L.symm : E2 →ₗ[ℝ] E2), fun v => L.symm_apply_apply v, fun v => L.apply_symm_apply v⟩
  choose g hg hg' using hinv
  refine ⟨fun y => e' y ∘L g y, ⟨⟨fun y hy v => ?_, fun y hy => ?_⟩, fun c f hf => ⟨fun x hx φ hφ => ?_, fun y hy φ x' hφ hs v => ?_⟩⟩,
    funext fun y => ContinuousLinearMap.ext fun v => congrArg (e' y) (hg y v)⟩
  · have h1 : g y (X.j.J y v) = κ.J y (g y v) := hi y (by rw [hg', shiftJ_comp, hg'])
    change e' y (g y (X.j.J y v)) = -J (u y) (e' y (g y v))
    rw [h1]; exact he'.1.anti y hy _
  · rw [he'.1.zero y hy, ContinuousLinearMap.zero_comp]
  · obtain ⟨φ', hφ', h2, h3⟩ := exists_restr_holChart (X := X) (κ₁ := X.j) (κ₂ := κ) hφ ((hκ x hx).mono fun _ h => h.symm)
    obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (hκ x hx)
    refine ((he'.2 c f hf).1 x hx φ' hφ').congr (s₁ := s) fun p hp => ?_
    have h4 : X.polar φ' p = X.polar φ p := congrFun h2 _
    change dTest c f (u (X.polar φ' p)) (e' (X.polar φ' p) (X.ds φ' (X.polar φ' p))) =
      dTest c f (u (X.polar φ p)) (e' (X.polar φ p) (g _ (X.ds φ (X.polar φ p))))
    rw [h4, ds_congr h2 h3]
    have h6 := hg (X.polar φ p) (X.ds φ (X.polar φ p))
    rw [shiftJ_eq_id (hs p hp).2] at h6
    rw [h6]
  · obtain ⟨φ', hφ'⟩ := (X.withJ κ).exists_isHolChart y
    have hn : ∀ᶠ z in 𝓝 y, z ∈ φ.source ∧ z ∈ φ'.source := 
      Filter.Eventually.and (φ.open_source.mem_nhds hs) (φ'.open_source.mem_nhds hφ'.1)
    have h0 : ∀ z, z ∈ φ.source ∧ z ∈ φ'.source → chiFactor κ φ φ' z ≠ 0 := fun z hz => chiFactor_ne_zero hφ hφ' hz.1 hz.2 (hi z)
    refine NodedSurface.hloc_congr (X := X) (hloc_vec (T := fun z => dTest c f (u z) ∘L e' z) (φ := φ')
      (g := fun z => (chiFactor κ φ φ' z)⁻¹ * v) (fun c' => (he'.2 c f hf).2 y hy φ' y hφ' hφ'.1 c') (hn.mono fun z hz =>
        ((contDiffAt_inv ℝ (h0 z hz)).mul contDiffAt_const).contMDiffAt.comp z (chiFactor_smooth hφ hφ' hz.1 hz.2))) ?_
    filter_upwards [hn] with z hz
    change dTest c f (u z) (e' z (X.vec φ' z ((chiFactor κ φ φ' z)⁻¹ * v))) = dTest c f (u z) (e' z (g z (X.vec φ z v)))
    congr 2
    refine hi z ?_
    rw [hg', shiftJ_vec hφ hφ' hz.1 hz.2, ← mul_assoc, mul_inv_cancel₀ (h0 z hz), one_mul]

/-- **Change of the complex structure of the surface** (14.4): `e ↦ e ∘ χ`, `χ = ½ (id - j κ) : (TS, κ) → (TS, j)`, is a linear isomorphism
of the spaces of forms on every level, if `κ = j` near the points with weights and `χ` is injective, for example `κ` near `j`
(`shiftJ_injective_of_norm_lt`). -/
def EndSystem.shiftEquiv (hκ : ∀ x ∈ W.pts, ∀ᶠ z in 𝓝 x, κ.J z = X.j.J z) (hi : ∀ y, Injective (shiftJ X.j κ y)) :
    W.along J u ℓ m ≃ₗ[ℝ] (W.withJ κ).along J u ℓ m :=
  LinearEquiv.ofBijective
    ({ toFun := fun e => ⟨fun y => e.1 y ∘L shiftJ X.j κ y, EndSystem.shiftForm_mem hκ e.2⟩
       map_add' := fun _ _ => Subtype.ext (funext fun _ => ContinuousLinearMap.add_comp _ _ _)
       map_smul' := fun _ _ => Subtype.ext (funext fun _ => ContinuousLinearMap.smul_comp _ _ _) } :
      W.along J u ℓ m →ₗ[ℝ] (W.withJ κ).along J u ℓ m)
    ⟨fun e e' h => Subtype.ext (funext fun y => by
      have h1 : Surjective (shiftJ X.j κ y : E2 →ₗ[ℝ] E2) := LinearMap.injective_iff_surjective.1 (hi y)
      refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨w, rfl⟩ := h1 v
      exact congrArg (fun T : E2 →L[ℝ] ℝ × E => T w) (congrFun (congrArg Subtype.val h) y)), fun e' => by
      obtain ⟨e, he, h⟩ := EndSystem.exists_shiftForm hκ hi e'.2
      exact ⟨⟨e, he⟩, Subtype.ext h⟩⟩

theorem EndSystem.shiftEquiv_apply (hκ : ∀ x ∈ W.pts, ∀ᶠ z in 𝓝 x, κ.J z = X.j.J z) (hi : ∀ y, Injective (shiftJ X.j κ y))
    (e : W.along J u ℓ m) (y : X.S) (v : E2) : (EndSystem.shiftEquiv hκ hi e).1 y v = e.1 y (shiftJ X.j κ y v) := rfl

end StructureChange

/-! ## 10. The spaces are not zero -/

section NonZero

variable {W : EndSystem X} {J : Q → ℝ × E →L[ℝ] ℝ × E} {k ℓ m m' : ℕ} {u : X.S → Q} {Φ : Q → V} {y : X.S}

/-- **Every point `y` off the points of `W` has a form which is not zero at `y`**, with support near `y`. -/
theorem EndSystem.IsTargetMap.exists_form_ne_zero (hu : W.IsTargetMap E k m' u) (hΦ : IsProperEmbedding E Φ) (hJ : IsSmoothCyl J)
    (hJ2 : ∀ q x, J q (J q x) = -x) (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ) (hkk : ℓ + m ≤ k) (hy : y ∉ W.pts) :
    ∃ e ∈ W.along J u ℓ m, e y ≠ 0 := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
  obtain ⟨M, hM, hMe⟩ := exists_contDiff_embC hΦ hJ
  have cM := hu.coeff hk hΦ.contMDiff hM
  have hUo : IsOpen (φ.source ∩ W.ptsᶜ) := φ.open_source.inter W.finite_pts.isClosed.isOpen_compl
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ, E2) hUo.isClosed_compl (isClosed_singleton (x := y))
    (Set.disjoint_singleton_right.2 fun h => h ⟨hφ.1, hy⟩)
  have h0' : ∀ z ∉ φ.source ∩ W.ptsᶜ, ∀ᶠ w in 𝓝 z, χ w = 0 := fun z hz => (eventually_nhdsSet_iff_forall.1 h0) z hz
  have h1' : χ y = 1 := ((eventually_nhdsSet_iff_forall.1 h1) y rfl).self_of_nhds
  let e : X.S → E2 →L[ℝ] ℝ × E := fun z => χ z • ((Complex.reCLM ∘L X.dφ φ z).smulRight ((1, 0) : ℝ × E) -
    (Complex.imCLM ∘L X.dφ φ z).smulRight (J (u z) (1, 0)))
  have hea : ∀ z v, e z v = χ z • ((X.dφ φ z v).re • ((1, 0) : ℝ × E) - (X.dφ φ z v).im • J (u z) (1, 0)) := fun z v => rfl
  have hev : ∀ z ∈ φ.source, e z (X.vec φ z 1) = χ z • ((1, 0) : ℝ × E) := fun z hz => by
    rw [hea, hφ.dφ_vec hz]; simp
  refine ⟨e, (EndSystem.mem_along_iff hΦ hJ hJ2 hk hℓ hkk hu).2 ⟨⟨fun z hz v => ?_, fun z hz => ?_⟩, fun x hx => ?_, fun z hz => ?_⟩, fun h => ?_⟩
  · rw [cxRead_apply, cxRead_apply]
    change _ = -mulI V _
    rw [← embC_apply_J Φ hJ2, ← map_neg]
    congr 1
    by_cases hs : z ∈ φ.source
    · have h2 : X.dφ φ z (X.j.J z v) = Complex.I * X.dφ φ z v := (hφ.2.2 z hs).2 v
      rw [hea, hea, h2, map_smul, map_sub, map_smul, map_smul, hJ2, ← smul_neg]
      congr 1
      simp only [Complex.I_mul_re, Complex.I_mul_im, smul_neg, neg_smul]
      abel
    · rw [hea, hea, (h0' z fun h => hs h.1).self_of_nhds, zero_smul, zero_smul, map_zero, neg_zero]
  · refine ContinuousLinearMap.ext fun v => ?_
    rw [cxRead_apply, hea, (h0' z fun h => h.2 hz).self_of_nhds, zero_smul, map_zero]; rfl
  · obtain ⟨φ', hφ'⟩ := X.exists_isHolChart x
    obtain ⟨s, hs⟩ := hφ'.exists_polar_nhds (h0' x fun h => h.2 hx)
    have h3 := EndClass.const (F := Cx V) (k := ℓ + m) (W.w_pos m x).le 0
    rw [EndClass] at h3
    refine ⟨φ', hφ', h3.congr (s₁ := s) fun p hp => ?_⟩
    rw [cxRead_apply, hea, (hs p hp).2, zero_smul, map_zero, sub_zero]
  · by_cases hs : z ∈ φ.source
    · obtain ⟨φ', hφ'⟩ := X.exists_isHolChart z
      refine ⟨φ', hφ', ?_⟩
      have hs' : ∀ᶠ w in 𝓝 z, w ∈ φ.source ∧ w ∈ φ'.source := Filter.Eventually.and (φ.open_source.mem_nhds hs) (φ'.open_source.mem_nhds hφ'.1)
      set g : X.S → ℂ := fun w => X.dφ φ w (X.vec φ' w 1) with hg
      have hgs : ∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ g w := hs'.mono fun w hw =>
        hφ.smooth_factor hφ' hw.1 hw.2 contMDiffAt_const
      have h2 : SobInvHloc (ℓ + m) (fun w => M (Φ (u w)) (1, 0)) z := hloc_apply (f := fun _ => ((1, 0) : ℝ × V)) hk (by omega) hkk
        (cM.loc z hz) (NodedSurface.hloc_const _)
      have h3 := NodedSurface.hloc_smul h2 (χ := fun w => χ w * (g w).re) (hgs.mono fun w hw =>
        (χ.contMDiff.contMDiffAt).mul (Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp w hw))
      have h4 := NodedSurface.hloc_smul (NodedSurface.hloc_clm h2 (mulI V)) (χ := fun w => -(χ w * (g w).im)) (hgs.mono fun w hw =>
        ((χ.contMDiff.contMDiffAt).mul (Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp w hw)).neg)
      refine NodedSurface.hloc_congr (hloc_add h3 h4) (Eventually.of_forall fun w => ?_)
      have h5 : M (Φ (u w)) (1, 0) = embC Φ J (u w) (1, 0) := by
        rw [← hMe, hatV_apply, map_zero]
      change (χ w * (g w).re) • M (Φ (u w)) (1, 0) + (-(χ w * (g w).im)) • mulI V (M (Φ (u w)) (1, 0)) =
        cxRead Φ J u e w (X.vec φ' w 1)
      rw [h5, ← embC_apply_J Φ hJ2, cxRead_apply, hea, map_smul, map_sub, map_smul, map_smul]
      simp only [hg]
      module
    · obtain ⟨φ', hφ'⟩ := X.exists_isHolChart z
      refine ⟨φ', hφ', NodedSurface.hloc_congr (NodedSurface.hloc_const (0 : Cx V)) ?_⟩
      filter_upwards [h0' z fun h => hs h.1] with w hw
      rw [cxRead_apply, hea, hw, zero_smul, map_zero]
  · have h2 := hev y hφ.1
    rw [h, h1', one_smul] at h2
    exact one_ne_zero (congrArg Prod.fst h2).symm

end NonZero

end SFT
