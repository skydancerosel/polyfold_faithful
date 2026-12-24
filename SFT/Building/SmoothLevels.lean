import SFT.Orbit.ParamCompositionOpen

/-!
# Maps which are smooth on every level, and their contraction estimates

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definitions 15.1 to 15.3 (contraction germs) and
§18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4. The parts of the Cauchy–Riemann operator without a gluing parameter
are `C^∞` as maps from level `m` to level `m`, for every `m`. This file contains what follows from this property alone.

* `SmoothLevels X Y O N`: a family of maps `N_m : O × X_m → Y_m`, `O` an open set in a finite-dimensional space `P`, which are `C^∞` and
  compatible with the inclusions of the levels. `SmoothLevels.isScSmooth`: `N_0` is sc-smooth. Sums, and compositions with
  sc-operators.
* **`SmoothLevels.lin`**: the linearization `𝓛` at a smooth point `(p₀, h₀)` in the direction of `X`, an sc-operator.
* **`SmoothLevels.contraction`**: `N(v, h₀ + k) - N(v, h₀ + k') = 𝓛(k - k') + e` with `‖e‖_m ≤ ε ‖k - k'‖_m`, for `(v, k, k')` near
  `(p₀, 0, 0)` on level `m`; `𝓛` depends on neither `v` nor `m`. This is the form of the estimate of `SFT/Filler/NeckContraction.lean`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped ContDiff
open Polyfold SFT.Orbit

noncomputable section

namespace SFT

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {X Y Z : ScBanach} {O : Set P}

/-- **A family of maps `N_m : O × X_m → Y_m`**, `C^∞` on every level and compatible with the inclusions of the levels. -/
structure SmoothLevels (X Y : ScBanach) (O : Set P) (N : ∀ m, P × X m → Y m) : Prop where
  contDiffOn : ∀ m, ContDiffOn ℝ ∞ (N m) (O ×ˢ univ)
  toBase : ∀ m, ∀ p ∈ O, ∀ u, Y.toBase m (N m (p, u)) = N 0 (p, X.toBase m u)

namespace SmoothLevels

variable {N N' : ∀ m, P × X m → Y m}

/-- **Such a family is sc-smooth.** -/
theorem isScSmooth [FiniteDimensional ℝ P] (h : SmoothLevels X Y O N) (hO : IsOpen O) :
    IsScSmooth (E := (ScBanach.const P).prod X) (F := Y) (O ×ˢ univ) (N 0) := by
  have e : ∀ (m : ℕ) (x : ((ScBanach.const P).prod X) m), ((ScBanach.const P).prod X).toBase m x = (x.1, X.toBase m x.2) := fun m x => by
    rw [ScBanach.prod_toBase, ScBanach.const_toBase]
  have e1 : ∀ (m : ℕ) (x : ((ScBanach.const P).prod X) m), x ∈ ((ScBanach.const P).prod X).lvlSet (O ×ˢ univ) m → x.1 ∈ O := fun m x hx => by
    rw [ScBanach.mem_lvlSet, e] at hx; exact hx.1
  have e2 : ∀ (m : ℕ) (x : ((ScBanach.const P).prod X) m), x.1 ∈ O → Y.toBase m (N m x) = N 0 (((ScBanach.const P).prod X).toBase m x) :=
    fun m x hx => by rw [e]; exact h.toBase m x.1 hx x.2
  refine IsScSmooth.of_contDiffOn_levels (E := (ScBanach.const P).prod X) (F := Y) (isScDomain_of_isOpen (hO.prod isOpen_univ))
    (fun m x hx => ⟨N m x, e2 m x (e1 m x hx)⟩) fun m => ?_
  refine ((h.contDiffOn m).mono fun x hx => ⟨e1 m x hx, mem_univ _⟩).congr fun x hx => ?_
  exact levelMap_eq_of_toBase_eq (e2 m x (e1 m x hx))

theorem add (h : SmoothLevels X Y O N) (h' : SmoothLevels X Y O N') : SmoothLevels X Y O fun m x => N m x + N' m x :=
  ⟨fun m => (h.contDiffOn m).add (h'.contDiffOn m), fun m p hp u => by rw [map_add, h.toBase m p hp, h'.toBase m p hp]⟩

theorem sum {ι : Type*} (s : Finset ι) {N : ι → ∀ m, P × X m → Y m} (h : ∀ i ∈ s, SmoothLevels X Y O (N i)) :
    SmoothLevels X Y O fun m x => ∑ i ∈ s, N i m x :=
  ⟨fun m => ContDiffOn.sum fun i hi => (h i hi).contDiffOn m, fun m p hp u => by
    rw [map_sum]; exact Finset.sum_congr rfl fun i hi => (h i hi).toBase m p hp u⟩

theorem clm_comp (h : SmoothLevels X Y O N) (T : ScOperator Y Z) : SmoothLevels X Z O fun m x => T m (N m x) :=
  ⟨fun m => (T m).contDiff.comp_contDiffOn (h.contDiffOn m), fun m p hp u => by rw [T.toBase_comm, h.toBase m p hp]⟩

theorem comp_clm (h : SmoothLevels X Y O N) (T : ScOperator Z X) : SmoothLevels Z Y O fun m x => N m (x.1, T m x.2) :=
  ⟨fun m => (h.contDiffOn m).comp (contDiff_fst.prodMk ((T m).contDiff.comp contDiff_snd)).contDiffOn fun x hx => ⟨hx.1, mem_univ _⟩,
    fun m p hp u => by rw [h.toBase m p hp, T.toBase_comm]⟩

theorem mono {O' : Set P} (h : SmoothLevels X Y O N) (hO : O' ⊆ O) : SmoothLevels X Y O' N :=
  ⟨fun m => (h.contDiffOn m).mono (prod_mono_left hO), fun m p hp u => h.toBase m p (hO hp) u⟩

variable (h : SmoothLevels X Y O N) (hO : IsOpen O) {p₀ : P} (hp : p₀ ∈ O) {h₀ : X 0} (hh : ∀ m, h₀ ∈ range (X.toBase m))
include h hO hp

lemma contDiffAt (m : ℕ) (u : X m) : ContDiffAt ℝ ∞ (N m) (p₀, u) :=
  (h.contDiffOn m).contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)

/-- **The linearization at the smooth point `(p₀, h₀)`** in the direction of `X`, as an sc-operator. -/
def lin : ScOperator X Y where
  lvl m := (fderiv ℝ (N m) (p₀, (hh m).choose)).comp (ContinuousLinearMap.inr ℝ P (X m))
  incl_comm m x := by
    have e : X.incl m (hh (m + 1)).choose = (hh m).choose := X.toBase_injective m (by
      rw [← ScScale.toBase_succ, (hh (m + 1)).choose_spec, (hh m).choose_spec])
    have g1 := (Y.incl m).hasFDerivAt.comp (p₀, (hh (m + 1)).choose) ((h.contDiffAt hO hp (m + 1) _).differentiableAt (by simp)).hasFDerivAt
    have g2 := ((h.contDiffAt hO hp m (X.incl m (hh (m + 1)).choose)).differentiableAt (by simp)).hasFDerivAt.comp (p₀, (hh (m + 1)).choose)
      (hasFDerivAt_fst.prodMk ((X.incl m).hasFDerivAt.comp (p₀, (hh (m + 1)).choose) hasFDerivAt_snd))
    have g3 : Y.incl m ∘ N (m + 1) =ᶠ[𝓝 (p₀, (hh (m + 1)).choose)] N m ∘ fun x : P × X (m + 1) => (x.1, X.incl m x.2) := by
      filter_upwards [(hO.prod isOpen_univ).mem_nhds (show (p₀, (hh (m + 1)).choose) ∈ O ×ˢ univ from ⟨hp, mem_univ _⟩)] with y hy
      refine Y.toBase_injective m ?_
      change Y.toBase m (Y.incl m (N (m + 1) (y.1, y.2))) = Y.toBase m (N m (y.1, X.incl m y.2))
      rw [← ScScale.toBase_succ, h.toBase _ _ hy.1, h.toBase _ _ hy.1, ScScale.toBase_succ]
    have g4 := congrArg (fun L : P × X (m + 1) →L[ℝ] Y m => L (0, x)) ((g1.congr_of_eventuallyEq g3.symm).unique g2)
    rw [e] at g4
    exact g4

/-- The values of the linearization, for every choice of the element of level `m` which gives `h₀`. -/
theorem lin_apply (m : ℕ) {u : X m} (hu : X.toBase m u = h₀) (k : X m) : h.lin hO hp hh m k = fderiv ℝ (N m) (p₀, u) (0, k) := by
  have e : (hh m).choose = u := X.toBase_injective m ((hh m).choose_spec.trans hu.symm)
  change fderiv ℝ (N m) (p₀, (hh m).choose) (0, k) = _
  rw [e]

/-- The linearization is the derivative along the lines `t ↦ h₀ + t k`. -/
theorem hasDerivAt_lin (m : ℕ) {u : X m} (hu : X.toBase m u = h₀) (k : X m) :
    HasDerivAt (fun t : ℝ => N m (p₀, u + t • k)) (h.lin hO hp hh m k) 0 := by
  rw [h.lin_apply hO hp hh m hu]
  have h1 : HasDerivAt (fun t : ℝ => (p₀, u + t • k)) ((0 : P), k) 0 := by
    refine (hasDerivAt_const (0 : ℝ) p₀).prodMk ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const k).const_add u
  have h2 : HasFDerivAt (N m) (fderiv ℝ (N m) (p₀, u)) (p₀, u + (0 : ℝ) • k) := by
    rw [zero_smul, add_zero]; exact ((h.contDiffAt hO hp m u).differentiableAt (by simp)).hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) h1

/-- **The contraction estimate.** On every level `m` and for every `ε > 0` there is an `r > 0` such that for `‖v - p₀‖ < r` and
`k, k' ∈ X_m` with norms less than `r`: `N(v, h₀ + k) - N(v, h₀ + k') = 𝓛(k - k') + e`, `‖e‖_m ≤ ε ‖k - k'‖_m`. -/
theorem contraction (m : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ r > 0, ∀ v, ‖v - p₀‖ < r → v ∈ O ∧ ∀ k k' : X m, ‖k‖ < r → ‖k'‖ < r →
    ∃ e : Y m, ‖e‖ ≤ ε * ‖k - k'‖ ∧
      N 0 (v, h₀ + X.toBase m k) - N 0 (v, h₀ + X.toBase m k') = h.lin hO hp hh 0 (X.toBase m (k - k')) + Y.toBase m e := by
  obtain ⟨u, hu⟩ := hh m
  have h1 := (h.contDiffAt hO hp m u).hasStrictFDerivAt (by simp)
  have h2 := h1.isLittleO.bound hε
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  obtain ⟨r', hr', h4⟩ := Metric.isOpen_iff.1 hO p₀ hp
  have hv : ∀ v, ‖v - p₀‖ < min r r' → v ∈ O := fun v hv => h4 (by rw [mem_ball_iff_norm]; exact hv.trans_le (min_le_right _ _))
  refine ⟨min r r', lt_min hr hr', fun v hvr => ⟨hv v hvr, fun k k' hk hk' => ?_⟩⟩
  have h5 : ∀ j : X m, ‖j‖ < min r r' → dist (v, u + j) (p₀, u) < r := fun j hj => by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, add_sub_cancel_left]
    exact max_lt (hvr.trans_le (min_le_left _ _)) (hj.trans_le (min_le_left _ _))
  have h6 := h3 ((v, u + k), (v, u + k')) (by
    rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (h5 k hk) (h5 k' hk'))
  have h7 : ((v, u + k) : P × X m) - (v, u + k') = (0, k - k') := Prod.ext (sub_self v) (add_sub_add_left_eq_sub _ _ _)
  simp only [h7] at h6
  have h8 : ‖((0 : P), k - k')‖ = ‖k - k'‖ := by rw [Prod.norm_def, norm_zero]; exact max_eq_right (norm_nonneg _)
  rw [h8] at h6
  refine ⟨_, h6, ?_⟩
  have h9 : ∀ j : X m, N 0 (v, h₀ + X.toBase m j) = Y.toBase m (N m (v, u + j)) := fun j => by
    rw [h.toBase m v (hv v hvr), map_add, hu]
  rw [h9, h9, ← (h.lin hO hp hh).toBase_comm, h.lin_apply hO hp hh m hu, ← map_sub, ← map_add]
  congr 1; abel

end SmoothLevels

end SFT
