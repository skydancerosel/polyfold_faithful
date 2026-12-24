import SFT.Building.EndFredholm
import SFT.Building.FormsAlong
import SFT.Building.MapSpaceCenter
import SFT.Fredholm.FrameIndex

/-!
# Frames at a point with weights, from the asymptotic behaviour of the bundle

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §6.3 and Definition 18.21.  Theorem `isScFredholm_cr`
needs a frame of the bundle at every point with a weight.  Here it is constructed from the behaviour of the bundle and of the term of order
zero for `s → ∞`.

* `AsymForm`: the operator converges for `s → ∞` to `∂_s + J₀ ∂_t + S(t)` in a trivialization of the bundle over the circle, and the
  asymptotic operator `-J₀ ∂_t - S` has no eigenvalue between `-w_m(x)` and `0`.
* **`AsymForm.hasFrame`**: then there is a frame at the point `x`.
* **`exists_asymForm_node`**: at a point of a nodal pair nothing is assumed about the spectrum: it is enough that the complex structure of the
  bundle has a limit there, as the projection has by `IsMatched`; the condition on the eigenvalues holds because the weights are below `2π`.
* **`isScFredholm_of_ends`**: the Cauchy–Riemann operator is sc-Fredholm if there is an asymptotic form at each puncture and the
  complex structure has limits at the nodal points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (IsSymm IsLoopSmooth DomBy)
open SFT.Node (isSymm_zero isLoopSmooth_zero eq_zero_of_mem_specSet)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ## 1. Bounded functions with a limit -/

section Asy

variable {V V' V'' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup V''] [NormedSpace ℝ V''] [FiniteDimensional ℝ V''] {d : ℕ → ℝ}

/-- `f - f₀` decays with all derivatives, with all weights `d m`; `f`, `f₀` are bounded with all derivatives. -/
structure Asy (d : ℕ → ℝ) (f f₀ : ℝ × ℝ → V) : Prop where
  bdd : BddEnd f
  bdd₀ : BddEnd f₀
  cls : ∀ k m, P1WiEnd k (d m) fun p => f p - f₀ p

theorem _root_.SFT.BddEnd.comp_smooth {f : ℝ × ℝ → V} (h : BddEnd f) {𝓕 : V → V'} (h𝓕 : ContDiff ℝ ∞ 𝓕) : BddEnd fun p => 𝓕 (f p) := by
  obtain ⟨g, s, h1, h2, h3⟩ := h
  exact ⟨fun p => 𝓕 (g p), s, h1.comp_one h𝓕, fun s t => congrArg 𝓕 (h2 s t), fun p hp => congrArg 𝓕 (h3 p hp)⟩

namespace Asy

variable {f f₀ g g₀ : ℝ × ℝ → V}

theorem refl (hd : ∀ m, 0 ≤ d m) (h : BddEnd f) : Asy d f f := ⟨h, h, fun _ m => (EndSystem.EndBundle.end_zero (hd m)).congr (s₁ := 0) fun _ _ => (sub_self _).symm⟩

theorem congr (h : Asy d f f₀) {f' f₀' : ℝ × ℝ → V} {s : ℝ} (e : ∀ p : ℝ × ℝ, s ≤ p.1 → f p = f' p) (e₀ : ∀ p : ℝ × ℝ, s ≤ p.1 → f₀ p = f₀' p) : Asy d f' f₀' :=
  ⟨h.bdd.congr e, h.bdd₀.congr e₀, fun k m => (h.cls k m).congr (s₁ := s) fun p hp => by rw [e p hp, e₀ p hp]⟩

theorem add (h : Asy d f f₀) (h' : Asy d g g₀) : Asy d (fun p => f p + g p) fun p => f₀ p + g₀ p :=
  ⟨h.bdd.add h'.bdd, h.bdd₀.add h'.bdd₀, fun k m => ((h.cls k m).add (h'.cls k m)).congr (s₁ := 0) fun p _ => by abel⟩

theorem clm (h : Asy d f f₀) (L : V →L[ℝ] V') : Asy d (fun p => L (f p)) fun p => L (f₀ p) :=
  ⟨h.bdd.clm L, h.bdd₀.clm L, fun k m => ((h.cls k m).clm L).congr (s₁ := 0) fun _ _ => map_sub _ _ _⟩

theorem smul (h : Asy d f f₀) (c : ℝ) : Asy d (fun p => c • f p) fun p => c • f₀ p := h.clm (c • ContinuousLinearMap.id ℝ V)

theorem sub (h : Asy d f f₀) (h' : Asy d g g₀) : Asy d (fun p => f p - g p) fun p => f₀ p - g₀ p :=
  (h.add (h'.smul (-1))).congr (s := 0) (fun p _ => by simp [sub_eq_add_neg]) fun p _ => by simp [sub_eq_add_neg]

theorem comp {a a₀ : ℝ × ℝ → V' →L[ℝ] V''} {b b₀ : ℝ × ℝ → V →L[ℝ] V'} (h : Asy d a a₀) (h' : Asy d b b₀) : Asy d (fun p => a p ∘L b p) fun p => a₀ p ∘L b₀ p := by
  let C := ContinuousLinearMap.compL ℝ V V' V''
  refine ⟨h.bdd.bilin C h'.bdd, h.bdd₀.bilin C h'.bdd₀, fun k m => ?_⟩
  refine (((h'.bdd.clm C.flip).mul_end (h.cls k m)).add ((h.bdd₀.clm C).mul_end (h'.cls k m))).congr (s₁ := 0) fun p _ => ?_
  change (a p - a₀ p) ∘L b p + a₀ p ∘L (b p - b₀ p) = _
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel

theorem tendsto (h : Asy d f f₀) (hd : ∀ m, 0 < d m) : Tendsto (fun p => f p - f₀ p) (comap Prod.fst atTop) (𝓝 0) := tendsto_of_end le_rfl (hd 0) (h.cls 2 0)

theorem eventually_lt (h : Asy d f f₀) (hd : ∀ m, 0 < d m) {ε : ℝ} (hε : 0 < ε) : ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → ‖f p - f₀ p‖ < ε := by
  obtain ⟨I, hI, hIU⟩ := mem_comap.1 (h.tendsto hd (ball_mem_nhds _ hε))
  obtain ⟨s, hs⟩ := mem_atTop_sets.1 hI
  exact ⟨s, fun p hp => mem_ball_zero_iff.1 (hIU (hs p.1 hp))⟩

/-- Bounded functions are differentiable for large `s`, with bounded derivatives. -/
theorem _root_.SFT.BddEnd.fderiv_end (h : BddEnd f) (v : ℝ × ℝ) : BddEnd (fun p => fderiv ℝ f p v) ∧ ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → DifferentiableAt ℝ f p := by
  obtain ⟨g, s, h1, h2, h3⟩ := h
  have e : ∀ p : ℝ × ℝ, s + 1 ≤ p.1 → f =ᶠ[𝓝 p] g := fun p hp => by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (show s < p.1 by linarith))] with q hq using h3 q (le_of_lt hq)
  refine ⟨⟨fun p => fderiv ℝ g p v, s + 1, domBy_half (h1.fderiv_apply v) (by linarith), fun s t => ?_, fun p hp => ?_⟩, s + 1, fun p hp => ?_⟩
  · beta_reduce; rw [Fredholm.EndFrame.fderiv_per h2]
  · beta_reduce; rw [(e p hp).fderiv_eq]
  · exact ((h1.smooth.differentiable (by simp)) p).congr_of_eventuallyEq (e p hp)

/-- The partial derivatives. -/
theorem fderiv (h : Asy d f f₀) : Asy d (fun p => fderiv ℝ f p (1, 0)) (fun p => _root_.fderiv ℝ f₀ p (1, 0)) ∧
    Asy d (fun p => _root_.fderiv ℝ f p (0, 1)) fun p => _root_.fderiv ℝ f₀ p (0, 1) := by
  obtain ⟨-, s, hs⟩ := h.bdd.fderiv_end (1, 0)
  obtain ⟨-, s', hs'⟩ := h.bdd₀.fderiv_end (1, 0)
  have e : ∀ p : ℝ × ℝ, max s s' ≤ p.1 → ∀ v, _root_.fderiv ℝ (fun p => f p - f₀ p) p v = _root_.fderiv ℝ f p v - _root_.fderiv ℝ f₀ p v := fun p hp v => by
    rw [fderiv_fun_sub (hs p ((le_max_left _ _).trans hp)) (hs' p ((le_max_right _ _).trans hp))]; rfl
  have key : ∀ k m, P1WiEnd k (d m) (fun p => _root_.fderiv ℝ (fun p => f p - f₀ p) p (1, 0)) ∧ P1WiEnd k (d m) fun p => _root_.fderiv ℝ (fun p => f p - f₀ p) p (0, 1) :=
    fun k m => by
      obtain ⟨h1, h2⟩ := end_fderiv (k := k + 2) (by omega) (h.cls (k + 3) m)
      exact ⟨h1.mono (by omega), h2.mono (by omega)⟩
  exact ⟨⟨(h.bdd.fderiv_end _).1, (h.bdd₀.fderiv_end _).1, fun k m => (key k m).1.congr (s₁ := max s s') fun p hp => e p hp _⟩,
    ⟨(h.bdd.fderiv_end _).1, (h.bdd₀.fderiv_end _).1, fun k m => (key k m).2.congr (s₁ := max s s') fun p hp => e p hp _⟩⟩

/-- **The inverse**, if the limit is `1`. -/
theorem inverse (hd : ∀ m, 0 < d m) {a : ℝ × ℝ → V →L[ℝ] V} (h : Asy d a fun _ => 1) :
    (∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → IsUnit (a p)) ∧ Asy d (fun p => Ring.inverse (a p)) fun _ => 1 := by
  have hu : ∀ᶠ y in 𝓝 (1 : V →L[ℝ] V), IsUnit y := Units.isOpen.mem_nhds isUnit_one
  have hs : ∀ᶠ y in 𝓝 (1 : V →L[ℝ] V), ContDiffAt ℝ ∞ Ring.inverse y := hu.mono fun y hy => by
    obtain ⟨u, rfl⟩ := hy; exact contDiffAt_ringInverse ℝ u
  obtain ⟨g, hg, he⟩ := exists_smooth_ext hs
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 (hu.and he)
  obtain ⟨s, hs'⟩ := h.eventually_lt hd hr
  have hs1 : ∀ p : ℝ × ℝ, s ≤ p.1 → IsUnit (a p) ∧ g (a p) = Ring.inverse (a p) := fun p hp => hr' _ (mem_ball_iff_norm.2 (hs' p hp))
  refine ⟨⟨s, fun p hp => (hs1 p hp).1⟩, (h.bdd.comp_smooth hg).congr (s₁ := s) fun p hp => (hs1 p hp).2, .const _, fun k m => ?_⟩
  have h1 := endClass_comp (k := k + 3) (by omega) (show EndClass (k + 3) (d m) a 1 from h.cls (k + 3) m) hs
  rw [Ring.inverse_one] at h1
  exact P1WiEnd.mono (by omega) h1

end Asy

end Asy

/-! ## 2. The algebra of a frame -/

section Algebra

variable {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `½ (P g - K g J)`. -/
def upF (P K : F →L[ℝ] F) (J : V →L[ℝ] V) (g : V →L[ℝ] F) : V →L[ℝ] F := (1 / 2 : ℝ) • (P ∘L g - K ∘L (g ∘L J))

/-- `½ (l P - J l K)`. -/
def dnF (P K : F →L[ℝ] F) (J : V →L[ℝ] V) (l : F →L[ℝ] V) : F →L[ℝ] V := (1 / 2 : ℝ) • (l ∘L P - (J ∘L l) ∘L K)

theorem frame_alg {P K : F →L[ℝ] F} {J : V →L[ℝ] V} {g : V →L[ℝ] F} {l : F →L[ℝ] V} (PP : ∀ v, P (P v) = P v) (KK : ∀ v, K (K v) = -P v)
    (PK : ∀ v, P (K v) = K v) (KP : ∀ v, K (P v) = K v) (JJ : ∀ v, J (J v) = -v) (hu : IsUnit (dnF P K J l ∘L upF P K J g))
    (hq : ‖P - upF P K J g ∘L (Ring.inverse (dnF P K J l ∘L upF P K J g) ∘L dnF P K J l)‖ < 1) :
    (∀ v, Ring.inverse (dnF P K J l ∘L upF P K J g) (dnF P K J l (upF P K J g v)) = v) ∧
      (∀ v, upF P K J g (Ring.inverse (dnF P K J l ∘L upF P K J g) (dnF P K J l v)) = P v) ∧ ∀ v, K (upF P K J g v) = upF P K J g (J v) := by
  set Λ := upF P K J g
  set L := dnF P K J l
  set I := Ring.inverse (L ∘L Λ)
  have hΛ : ∀ v, Λ v = (1 / 2 : ℝ) • (P (g v) - K (g (J v))) := fun _ => rfl
  have hL : ∀ v, L v = (1 / 2 : ℝ) • (l (P v) - J (l (K v))) := fun _ => rfl
  have i1 : ∀ v, I (L (Λ v)) = v := fun v => congrArg (fun M : V →L[ℝ] V => M v) (Ring.inverse_mul_cancel _ hu)
  have i2 : ∀ v, P (Λ v) = Λ v := fun v => by rw [hΛ, map_smul, map_sub, PP, PK]
  have i3 : ∀ v, L (P v) = L v := fun v => by rw [hL, hL, PP, KP]
  set q : F →L[ℝ] F := P - Λ ∘L (I ∘L L)
  have i4 : q * q = q := by
    ext1 v
    change P (P v - Λ (I (L v))) - Λ (I (L (P v - Λ (I (L v))))) = P v - Λ (I (L v))
    rw [map_sub, map_sub, map_sub, PP, i2, i3, i1, sub_self, map_zero, sub_zero]
  have i5 : q = 0 := by
    by_contra hne
    have h1 : 0 < ‖q‖ := norm_pos_iff.2 hne
    have h2 := norm_mul_le q q
    rw [i4] at h2
    nlinarith
  refine ⟨i1, fun v => ?_, fun v => ?_⟩
  · have := congrArg (fun M : F →L[ℝ] F => M v) i5
    exact (sub_eq_zero.1 this).symm
  · rw [hΛ, hΛ, map_smul, map_sub, KP, KK, JJ, map_neg, map_neg]
    congr 1; abel

end Algebra

/-! ## 3. Asymptotic forms and frames -/

namespace EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable (V) in
/-- **An asymptotic form of the operator at `x`**: for `s → ∞` the projection `P`, the complex structure `K` and the term `A(∂_s)` converge to
functions of `t`, faster than all weights of the system at `x`; `G(t)` is a trivialization of the limit bundle over the circle, with the inverse
`L(t)`, in which the limit of `2 (∂̄ + A)(∂_s)` is `∂_s + J₀ ∂_t + S(t)`; and `-J₀ ∂_t - S` has no eigenvalue between `-w_m(x)` and `0`. -/
structure AsymForm (B : W.EndBundle F) (A : X.S → F →L[ℝ] E2 →L[ℝ] F) (x : X.S) where
  φ : OpenPartialHomeomorph X.S ℂ
  hφ : X.IsHolChart φ x
  J₀ : ComplexStr V
  S : C(S¹, V →L[ℝ] V)
  symm : IsSymm S
  smooth_S : IsLoopSmooth S
  gap : ∀ m, ∀ μ ∈ specSet (SFT.Fredholm.asymOp J₀ S), μ ∉ Ioo (-W.w m x) 0
  G : ℝ → V →L[ℝ] F
  L : ℝ → F →L[ℝ] V
  a : ℝ → F →L[ℝ] F
  smooth_G : ContDiff ℝ ∞ G
  smooth_L : ContDiff ℝ ∞ L
  smooth_a : ContDiff ℝ ∞ a
  per_G : ∀ t, G (t + 1) = G t
  per_L : ∀ t, L (t + 1) = L t
  per_a : ∀ t, a (t + 1) = a t
  inv : ∀ t v, L t (G t v) = v
  lim_P : ∀ k m, P1WiEnd k (W.w m x) fun p => B.P (X.polar φ p) - G p.2 ∘L L p.2
  lim_K : ∀ k m, P1WiEnd k (W.w m x) fun p => B.K (X.polar φ p) - G p.2 ∘L (J₀.J ∘L L p.2)
  lim_A : ∀ k m, P1WiEnd k (W.w m x) fun p => ContinuousLinearMap.apply ℝ F (X.ds φ (X.polar φ p)) ∘L A (X.polar φ p) - a p.2
  eq_S : ∀ (t : ℝ) v, J₀.J (L t (deriv G t v)) + (2 : ℝ) • L t (a t (G t v)) = S (t : S¹) v

variable {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {x : X.S}

/-- The term of order zero in two holomorphic coordinates. -/
theorem IsZeroOrder.change (hA : B.IsZeroOrder A) (hx : x ∈ W.pts) {φ φ' : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x) :
    ∃ M : ℝ × ℝ → F →L[ℝ] F, BddEnd M ∧ ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → M p ∘L (ContinuousLinearMap.apply ℝ F (X.ds φ (X.polar φ' p)) ∘L A (X.polar φ' p)) =
      ContinuousLinearMap.apply ℝ F (X.ds φ' (X.polar φ' p)) ∘L A (X.polar φ' p) := by
  obtain ⟨q, hq, -, hq1⟩ := hφ.exists_ds_factor hφ'
  refine ⟨fun p => (q (expPolar p)).re • ContinuousLinearMap.id ℝ F - (q (expPolar p)).im • B.K (X.polar φ' p), ?_, ?_⟩
  · have h2 : BddEnd fun p => q (expPolar p) := bddEnd_polar (Eventually.of_forall fun z => hq.contDiffAt)
    have h3 := ((h2.clm Complex.reCLM).clm ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ F))).add
      (((h2.clm Complex.imCLM).bilin (ContinuousLinearMap.lsmul ℝ ℝ) (B.K_coeff.bdd x hx φ' hφ')).clm (-ContinuousLinearMap.id ℝ (F →L[ℝ] F)))
    exact h3.congr (s₁ := 0) fun p _ => by simp [sub_eq_add_neg]
  · obtain ⟨s, hs⟩ := hφ'.exists_polar_mem ((EndSystem.eventually_ne_notMem (W := W) x).and (nhdsWithin_le_nhds (hq1.and (φ.open_source.mem_nhds hφ.1))))
    refine ⟨s, fun p hp => ContinuousLinearMap.ext fun u => ?_⟩
    obtain ⟨h2, h3, h4, h5⟩ := hs p hp
    change _ = A (X.polar φ' p) u (X.ds φ' (X.polar φ' p))
    have h6 : φ' (X.polar φ' p) = expPolar p := φ'.right_inv h2
    rw [h6] at h4
    have h7 := anti_mul (η := A (X.polar φ' p) u) (fun v => hA.anti _ h3 u v) hφ h5
    have h8 : X.ds φ' (X.polar φ' p) = X.vec φ (X.polar φ' p) (q (expPolar p) * (-2 * Real.pi * φ (X.polar φ' p))) := by rw [← h4, hφ.vec_dφ h5]
    rw [h8, h7]; rfl

theorem IsZeroOrder.bdd_any (hA : B.IsZeroOrder A) (hx : x ∈ W.pts) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) :
    BddEnd fun p => ContinuousLinearMap.apply ℝ F (X.ds φ (X.polar φ p)) ∘L A (X.polar φ p) := by
  obtain ⟨φ', hφ', h1, -⟩ := hA.bdd x hx
  obtain ⟨M, hM, s, hs⟩ := hA.change hx hφ' hφ
  exact (hM.bilin (ContinuousLinearMap.compL ℝ F F F) (NodedSurface.bddEnd_change (f := fun y => ContinuousLinearMap.apply ℝ F (X.ds φ' y) ∘L A y) hφ' hφ h1)).congr hs

/-- **Frames from the asymptotic form.** -/
theorem AsymForm.hasFrame (Ψ : B.AsymForm V A x) (hA : B.IsZeroOrder A) (hx : x ∈ W.pts) : ∃ U, x ∈ U ∧ HasFrame B A U := by
  have hw : ∀ m, 0 < W.w m x := fun m => W.w_pos m x
  have hw' : ∀ m, 0 ≤ W.w m x := fun m => (hw m).le
  set φ := Ψ.φ
  have hφ := Ψ.hφ
  let J := Ψ.J₀.J
  have JJ : ∀ v, J (J v) = -v := Ψ.J₀.sq
  -- the trivialization on the surface
  let ty : X.S → ℝ := fun y => (SFT.cyl (φ y)).2
  let Λ : X.S → V →L[ℝ] F := fun y => upF (B.P y) (B.K y) J (Ψ.G (ty y))
  let L : X.S → F →L[ℝ] V := fun y => dnF (B.P y) (B.K y) J (Ψ.L (ty y))
  let D : X.S → V →L[ℝ] V := fun y => L y ∘L Λ y
  let Λ' : X.S → F →L[ℝ] V := fun y => Ring.inverse (D y) ∘L L y
  obtain ⟨s₀, hs₀⟩ := hφ.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
  have hpφ : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → φ (X.polar φ p) = expPolar p := fun p hp => φ.right_inv (hs₀ p hp).1
  have hty : ∀ {E : Type} (g : ℝ → E), (∀ t, g (t + 1) = g t) → ∀ p : ℝ × ℝ, s₀ ≤ p.1 → g (ty (X.polar φ p)) = g p.2 := fun g hg p hp => by
    change g (SFT.cyl (φ (X.polar φ p))).2 = g p.2
    rw [hpφ p hp]
    exact per_cyl (G := fun q : ℝ × ℝ => g q.2) (fun _ t => hg t) p
  -- the limits
  have aG : Asy (fun m => W.w m x) (fun p => Ψ.G p.2) fun p => Ψ.G p.2 := .refl hw' (bddEnd_loop Ψ.smooth_G Ψ.per_G)
  have aL : Asy (fun m => W.w m x) (fun p => Ψ.L p.2) fun p => Ψ.L p.2 := .refl hw' (bddEnd_loop Ψ.smooth_L Ψ.per_L)
  have aJ : Asy (fun m => W.w m x) (fun _ => J) fun _ => J := .refl hw' (.const _)
  have aP : Asy (fun m => W.w m x) (fun p => B.P (X.polar φ p)) fun p => Ψ.G p.2 ∘L Ψ.L p.2 := ⟨B.P_coeff.bdd x hx φ hφ, (aG.comp aL).bdd, Ψ.lim_P⟩
  have aK : Asy (fun m => W.w m x) (fun p => B.K (X.polar φ p)) fun p => Ψ.G p.2 ∘L (J ∘L Ψ.L p.2) := ⟨B.K_coeff.bdd x hx φ hφ, (aG.comp (aJ.comp aL)).bdd, Ψ.lim_K⟩
  have aA : Asy (fun m => W.w m x) (fun p => ContinuousLinearMap.apply ℝ F (X.ds φ (X.polar φ p)) ∘L A (X.polar φ p)) fun p => Ψ.a p.2 := by
    refine ⟨?_, bddEnd_loop Ψ.smooth_a Ψ.per_a, Ψ.lim_A⟩
    exact hA.bdd_any hx hφ
  have aΛ : Asy (fun m => W.w m x) (fun p => Λ (X.polar φ p)) fun p => Ψ.G p.2 := by
    refine (((aP.comp aG).sub (aK.comp (aG.comp aJ))).smul (1 / 2)).congr (s := s₀) (fun p hp => ?_) fun p _ => ?_
    · change _ = upF _ _ J (Ψ.G (ty (X.polar φ p)))
      rw [hty Ψ.G Ψ.per_G p hp]; rfl
    · ext1 v
      change (1 / 2 : ℝ) • (Ψ.G p.2 (Ψ.L p.2 (Ψ.G p.2 v)) - Ψ.G p.2 (J (Ψ.L p.2 (Ψ.G p.2 (J v))))) = Ψ.G p.2 v
      rw [Ψ.inv, Ψ.inv, JJ, map_neg, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
  have aL' : Asy (fun m => W.w m x) (fun p => L (X.polar φ p)) fun p => Ψ.L p.2 := by
    refine (((aL.comp aP).sub ((aJ.comp aL).comp aK)).smul (1 / 2)).congr (s := s₀) (fun p hp => ?_) fun p _ => ?_
    · change _ = dnF _ _ J (Ψ.L (ty (X.polar φ p)))
      rw [hty Ψ.L Ψ.per_L p hp]; rfl
    · ext1 v
      change (1 / 2 : ℝ) • (Ψ.L p.2 (Ψ.G p.2 (Ψ.L p.2 v)) - J (Ψ.L p.2 (Ψ.G p.2 (J (Ψ.L p.2 v))))) = Ψ.L p.2 v
      rw [Ψ.inv, Ψ.inv, JJ, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
  have aD : Asy (fun m => W.w m x) (fun p => D (X.polar φ p)) fun _ => 1 :=
    (aL'.comp aΛ).congr (s := 0) (fun _ _ => rfl) fun p _ => ContinuousLinearMap.ext fun v => Ψ.inv p.2 v
  obtain ⟨⟨s₁, hs₁⟩, aI⟩ := aD.inverse hw
  have aΛ' : Asy (fun m => W.w m x) (fun p => Λ' (X.polar φ p)) fun p => Ψ.L p.2 :=
    (aI.comp aL').congr (s := 0) (fun _ _ => rfl) fun _ _ => ContinuousLinearMap.id_comp _
  obtain ⟨s₂, hs₂⟩ := (aP.sub (aΛ.comp aΛ')).eventually_lt hw one_pos
  -- the domain
  have hgood : ∀ᶠ y in 𝓝[≠] x, y ∉ W.pts ∧ IsUnit (D y) ∧ ‖B.P y - Λ y ∘L Λ' y‖ < 1 :=
    hφ.eventually_of_polar_ge (s := max s₀ (max s₁ s₂)) fun p hp => by
      obtain ⟨h1, h2⟩ := max_le_iff.1 hp
      obtain ⟨h2, h3⟩ := max_le_iff.1 h2
      refine ⟨(hs₀ p h1).2, hs₁ p h2, ?_⟩
      have h4 := hs₂ p h3
      rwa [sub_self, sub_zero] at h4
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1 ((eventually_nhdsWithin_iff.1 hgood).and (φ.open_source.eventually_mem hφ.1))
  have hyx : ∀ {y}, y ∉ W.pts → y ∈ ({x}ᶜ : Set X.S) := fun hy h => hy (mem_singleton_iff.1 h ▸ hx)
  have hne : ∀ {y}, y ∈ U → y ∉ W.pts → φ y ≠ 0 := fun hy hW h => hyx hW (φ.injOn (hU _ hy).2 hφ.1 (h.trans hφ.2.1.symm))
  have hcyl : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E), ContDiff ℝ ∞ g → (∀ t, g (t + 1) = g t) → ∀ y ∈ U, y ∉ W.pts →
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (fun y => g (ty y)) y := fun g hg hp y hy hW =>
    contMDiffAt_cyl (G := fun q : ℝ × ℝ => g q.2) (hφ.smooth y (hU y hy).2) (hne hy hW) (hg.comp contDiff_snd).contMDiff fun _ t => hp t
  have sΛ : ∀ y ∈ U, y ∉ W.pts → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V →L[ℝ] F) ∞ Λ y := fun y hy hW =>
    (contMDiffAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℝ)) (c := (1 / 2 : ℝ))).smul
      (((B.P_coeff.smooth y hW).clm_comp (hcyl _ Ψ.smooth_G Ψ.per_G y hy hW)).sub
        ((B.K_coeff.smooth y hW).clm_comp ((hcyl _ Ψ.smooth_G Ψ.per_G y hy hW).clm_comp contMDiffAt_const)))
  have sL : ∀ y ∈ U, y ∉ W.pts → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] V) ∞ L y := fun y hy hW =>
    (contMDiffAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℝ)) (c := (1 / 2 : ℝ))).smul
      (((hcyl _ Ψ.smooth_L Ψ.per_L y hy hW).clm_comp (B.P_coeff.smooth y hW)).sub
        ((contMDiffAt_const.clm_comp (hcyl _ Ψ.smooth_L Ψ.per_L y hy hW)).clm_comp (B.K_coeff.smooth y hW)))
  have alg := fun y (hy : y ∈ U) (hW : y ∉ W.pts) => frame_alg (P := B.P y) (K := B.K y) (J := J) (g := Ψ.G (ty y)) (l := Ψ.L (ty y)) (B.P_P y hW) (B.K_K y hW)
    (B.P_K y hW) (B.K_P y hW) JJ ((hU y hy).1 (hyx hW)).2.1 ((hU y hy).1 (hyx hW)).2.2
  refine ⟨U, hxU, V, inferInstance, inferInstance, inferInstance, {
    φ := φ
    x := x
    hφ := hφ
    U := U
    isOpen := hUo
    sub := fun y hy => (hU y hy).2
    pt := fun y hy hW => by_contra fun h => ((hU y hy).1 h).1 hW
    off := Or.inl hx
    J₀ := Ψ.J₀
    S := Ψ.S
    symm := Ψ.symm
    smooth_S := Ψ.smooth_S
    gap := Ψ.gap
    Λ := Λ
    Λ' := Λ'
    smooth := sΛ
    smooth' := fun y hy hW => by
      obtain ⟨u, hu⟩ := ((hU y hy).1 (hyx hW)).2.1
      have h1 : ContDiffAt ℝ ∞ Ring.inverse (D y) := hu ▸ contDiffAt_ringInverse ℝ u
      exact (h1.contMDiffAt.comp y ((sL y hy hW).clm_comp (sΛ y hy hW))).clm_comp (sL y hy hW)
    bdd := fun _ => aΛ.bdd
    bdd' := fun _ => aΛ'.bdd
    inv := fun y hy hW => (alg y hy hW).1
    proj := fun y hy hW => (alg y hy hW).2.1
    cplx := fun y hy hW => (alg y hy hW).2.2
    rest := fun _ k m => ?_ }, rfl⟩
  obtain ⟨dΛ1, dΛ2⟩ := aΛ.fderiv
  have key := aΛ'.comp (((aP.comp dΛ1).add (aK.comp dΛ2)).add ((aA.comp aΛ).smul 2))
  obtain ⟨s₃, hs₃⟩ := hφ.exists_polar_nhds (hUo.mem_nhds hxU)
  refine (key.cls k m).congr (s₁ := max s₀ s₃) fun p hp => ?_
  obtain ⟨h1, h2⟩ := max_le_iff.1 hp
  have hW := (hs₀ p h1).2
  have hd := (sΛ _ (hs₃ p h2).2 hW).mdifferentiableAt (by simp)
  have h3 := (NodedSurface.d_polar (f := Λ) hφ (hs₀ p h1).1 hd).fderiv
  have h4 : fderiv ℝ (fun q => Λ (X.polar φ q)) p (1, 0) = X.d Λ (X.polar φ p) (X.ds φ (X.polar φ p)) ∧
      fderiv ℝ (fun q => Λ (X.polar φ q)) p (0, 1) = X.d Λ (X.polar φ p) (X.j.J (X.polar φ p) (X.ds φ (X.polar φ p))) := by
    rw [h3, NodedSurface.ds, hφ.J_vec (hU _ (hs₃ p h2).2).2, hpφ p h1]
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, areaPLin_apply]
    constructor <;> congr 2 <;> simp <;> ring
  have h5 := (Ψ.smooth_G.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have h6 : fderiv ℝ (fun q : ℝ × ℝ => Ψ.G q.2) p = _ := h5.fderiv
  rw [h4.1, h4.2, h6]
  congr 1
  ext1 v
  rw [← Ψ.eq_S]
  simp [J, Ψ.inv]

/-! ## 4. The nodal points -/

variable (B) in
/-- **The complex structure has a limit at the points of the nodal pairs**, of every class of the system, as `P` has by `IsMatched`. -/
def HasNodeLim : Prop :=
  ∀ x ∈ W.pts, x ∉ W.Γ → ∃ φ, X.IsHolChart φ x ∧ ∃ K₀ : F →L[ℝ] F, ∀ k m, 2 ≤ k → EndClass k (W.w m x) (fun p => B.K (X.polar φ p)) K₀

/-- **At a nodal point there is always an asymptotic form**, with `S = 0`: the eigenvalue of `-J₀ ∂_t` which is next to `0` is `±2π`. -/
theorem exists_asymForm_node (hB : B.IsMatched) (hK : B.HasNodeLim) (hA : B.IsZeroOrder A) (hx : x ∈ W.pts) (hΓ : x ∉ W.Γ) :
    ∃ k, Nonempty (B.AsymForm (CxE k) A x) := by
  obtain ⟨φ₁, h1, limP⟩ := hB.lim x hx hΓ
  obtain ⟨φ₂, h2, K₀, limK⟩ := hK x hx hΓ
  obtain ⟨φ, hφ, -, limA⟩ := hA.bdd x hx
  have limP' := fun k m hk => NodedSurface.endClass_change h1 hφ (limP k m hk)
  have limK' := fun k m hk => NodedSurface.endClass_change h2 hφ (limK k m hk)
  set P₀ := B.P x
  -- the algebra of the limits
  have : (comap (Prod.fst : ℝ × ℝ → ℝ) atTop).NeBot := comap_neBot fun s hs => by
    obtain ⟨a, ha⟩ := atTop.nonempty_of_mem hs; exact ⟨(a, 0), ha⟩
  have tP : Tendsto (fun p => B.P (X.polar φ p)) (comap Prod.fst atTop) (𝓝 P₀) :=
    tendsto_sub_nhds_zero_iff.1 (tendsto_of_end le_rfl (W.w_pos 0 x) (limP' 2 0 le_rfl))
  have tK : Tendsto (fun p => B.K (X.polar φ p)) (comap Prod.fst atTop) (𝓝 K₀) :=
    tendsto_sub_nhds_zero_iff.1 (tendsto_of_end le_rfl (W.w_pos 0 x) (limK' 2 0 le_rfl))
  obtain ⟨s, hs⟩ := hφ.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
  have ev : ∀ᶠ p in comap (Prod.fst : ℝ × ℝ → ℝ) atTop, X.polar φ p ∉ W.pts := mem_comap.2 ⟨Ici s, Ici_mem_atTop s, fun p hp => (hs p hp).2⟩
  have at' : ∀ {f : ℝ × ℝ → F →L[ℝ] F} {f₀ : F →L[ℝ] F}, Tendsto f (comap Prod.fst atTop) (𝓝 f₀) → ∀ {g : ℝ × ℝ → F} {g₀ : F},
      Tendsto g (comap Prod.fst atTop) (𝓝 g₀) → Tendsto (fun p => f p (g p)) (comap Prod.fst atTop) (𝓝 (f₀ g₀)) := fun {_ f₀} hf {_ g₀} hg =>
    ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := F)).continuous.tendsto (f₀, g₀)).comp (hf.prodMk_nhds hg)
  have cst : ∀ v : F, Tendsto (fun _ : ℝ × ℝ => v) (comap Prod.fst atTop) (𝓝 v) := fun v => tendsto_const_nhds
  have PP : ∀ v, P₀ (P₀ v) = P₀ v := fun v => tendsto_nhds_unique ((at' tP (at' tP (cst v))).congr' (ev.mono fun p hp => B.P_P _ hp v)) (at' tP (cst v))
  have PK : ∀ v, P₀ (K₀ v) = K₀ v := fun v => tendsto_nhds_unique ((at' tP (at' tK (cst v))).congr' (ev.mono fun p hp => B.P_K _ hp v)) (at' tK (cst v))
  have KP : ∀ v, K₀ (P₀ v) = K₀ v := fun v => tendsto_nhds_unique ((at' tK (at' tP (cst v))).congr' (ev.mono fun p hp => B.K_P _ hp v)) (at' tK (cst v))
  have KK : ∀ v, K₀ (K₀ v) = -P₀ v := fun v => tendsto_nhds_unique ((at' tK (at' tK (cst v))).congr' (ev.mono fun p hp => B.K_K _ hp v)) (at' tP (cst v)).neg
  -- the fibre of the limit
  let R : Submodule ℝ F := LinearMap.range (P₀ : F →ₗ[ℝ] F)
  have hR : ∀ v : R, P₀ v = v := fun ⟨v, w, hw⟩ => by
    have hw' : P₀ w = v := hw
    change P₀ v = v; rw [← hw', PP]
  let K₁ : R →L[ℝ] R := (K₀.comp R.subtypeL).codRestrict R fun v => ⟨K₀ v, PK v⟩
  obtain ⟨k, T, hT⟩ := exists_cxE K₁ fun v => Subtype.ext (by
    change K₀ (K₀ v) = -(v : F)
    rw [KK, hR])
  let g : CxE k →L[ℝ] F := R.subtypeL.comp (T : CxE k →L[ℝ] R)
  let l : F →L[ℝ] CxE k := (T.symm : R →L[ℝ] CxE k).comp (P₀.codRestrict R fun v => ⟨v, rfl⟩)
  have hKg : ∀ v, K₀ (g v) = g ((cxE k).J v) := fun v => congrArg Subtype.val (hT v)
  have hgl : ∀ v, g (l v) = P₀ v := fun v => by
    change ((T (T.symm _) : R) : F) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]; rfl
  have hlg : ∀ v, l (g v) = v := fun v => by
    change T.symm _ = v
    rw [ContinuousLinearEquiv.symm_apply_eq]; exact Subtype.ext (hR (T v))
  exact ⟨k, ⟨{
    φ := φ
    hφ := hφ
    J₀ := cxE k
    S := 0
    symm := isSymm_zero
    smooth_S := isLoopSmooth_zero
    gap := fun m μ hμ h => h.2.ne (eq_zero_of_mem_specSet hμ (by rw [abs_of_neg h.2]; linarith [h.1, W.lt m x]))
    G := fun _ => g
    L := fun _ => l
    a := fun _ => 0
    smooth_G := contDiff_const
    smooth_L := contDiff_const
    smooth_a := contDiff_const
    per_G := fun _ => rfl
    per_L := fun _ => rfl
    per_a := fun _ => rfl
    inv := fun _ => hlg
    lim_P := fun n m => P1WiEnd.congr (s₁ := 0) (P1WiEnd.mono (Nat.le_add_right n 2) (limP' (n + 2) m (by omega))) fun p _ =>
      congrArg (B.P (X.polar φ p) - ·) (ContinuousLinearMap.ext fun v => (hgl v).symm)
    lim_K := fun n m => P1WiEnd.congr (s₁ := 0) (P1WiEnd.mono (Nat.le_add_right n 2) (limK' (n + 2) m (by omega))) fun p _ =>
      congrArg (B.K (X.polar φ p) - ·) (ContinuousLinearMap.ext fun v => by
        change K₀ v = g ((cxE _).J (l v)); rw [← hKg, hgl, KP])
    lim_A := fun n m => (limA hΓ n m).congr (s₁ := 0) fun p _ => (sub_zero _).symm
    eq_S := fun t v => by simp }⟩⟩

/-! ## 5. The theorem -/

variable (B A) in
/-- **The hypothesis on the ends**: an asymptotic form at every puncture, and limits of the complex structure at the nodal points. -/
structure IsAsymptotic : Prop where
  punct : ∀ x ∈ W.Γ, ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V), Nonempty (B.AsymForm V A x)
  node : B.HasNodeLim

theorem IsAsymptotic.exists_frame (h : B.IsAsymptotic A) (hB : B.IsMatched) (hA : B.IsZeroOrder A) : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U := fun x hx => by
  by_cases hΓ : x ∈ W.Γ
  · obtain ⟨V, i1, i2, i3, ⟨Ψ⟩⟩ := h.punct x hΓ
    exact Ψ.hasFrame hA hx
  · obtain ⟨k, ⟨Ψ⟩⟩ := exists_asymForm_node hB h.node hA hx hΓ
    exact Ψ.hasFrame hA hx

/-- **The Cauchy–Riemann operator on a noded surface with weights is sc-Fredholm**, with an index which does not depend on the level. -/
theorem isScFredholm_of_ends {ℓ : ℕ} (hB : B.IsMatched) (hA : B.IsZeroOrder A) (hℓ : 2 ≤ ℓ) (h : B.IsAsymptotic A)
    {T : ScOperator (sec hB (ℓ + 1) (by omega)) (B.sp ℓ hℓ)} (hT : ∀ m v y, B.ev hℓ m y (T m v) = B.cr A (fun z => sev hB (by omega) m z v) y) :
    Polyfold.IsScFredholm T ∧ ∀ m, (T m).IsFredholm ∧ fredholmIndex (T m) = fredholmIndex (T 0) :=
  isScFredholm_cr hB hA hℓ (h.exists_frame hB hA) hT

/-- **The same with the asymptotic constants.** -/
theorem EndFields.isScFredholm_of_ends {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] {ℓ : ℕ} (Z : B.EndFields A C)
    (hB : B.IsMatched) (hA : B.IsZeroOrder A) (hℓ : 2 ≤ ℓ) (h : B.IsAsymptotic A) : Polyfold.IsScFredholm (Z.crFull hB hA hℓ) ∧
      ∀ m, (Z.crFull hB hA hℓ m).IsFredholm ∧ fredholmIndex (Z.crFull hB hA hℓ m) = fredholmIndex (Z.crFull hB hA hℓ 0) :=
  Z.isScFredholm_crFull hB hA hℓ (h.exists_frame hB hA)

/-! ## 6. The trivial bundle on every surface -/

/-- **The trivial bundle has asymptotic forms at every point**, with `A = 0` and any weights of the system. -/
theorem isAsymptotic_const (W : EndSystem X) (J₀ : F →L[ℝ] F) (hJ : ∀ v, J₀ (J₀ v) = -v) : (EndBundle.const W J₀ hJ).IsAsymptotic 0 := by
  have hc : ∀ (x : X.S) (c : F →L[ℝ] F) k m, EndClass k (W.w m x) (fun _ => c) c := fun x c k m => EndClass.const (W.w_pos m x).le c
  refine ⟨fun x _ => ?_, fun x _ _ => ?_⟩
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    obtain ⟨k, T, hT⟩ := exists_cxE J₀ hJ
    have hz : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] k m, P1WiEnd k (W.w m x) fun _ : ℝ × ℝ => (0 : E) := fun _ m => end_zero (W.w_pos m x).le
    exact ⟨CxE k, inferInstance, inferInstance, inferInstance, ⟨{
      φ := φ
      hφ := hφ
      J₀ := cxE k
      S := 0
      symm := isSymm_zero
      smooth_S := isLoopSmooth_zero
      gap := fun m μ hμ h => h.2.ne (eq_zero_of_mem_specSet hμ (by rw [abs_of_neg h.2]; linarith [h.1, W.lt m x]))
      G := fun _ => T
      L := fun _ => T.symm
      a := fun _ => 0
      smooth_G := contDiff_const
      smooth_L := contDiff_const
      smooth_a := contDiff_const
      per_G := fun _ => rfl
      per_L := fun _ => rfl
      per_a := fun _ => rfl
      inv := fun _ => T.symm_apply_apply
      lim_P := fun k m => (hz k m).congr (s₁ := 0) fun p _ => by
        ext1 v; change 0 = v - T (T.symm v); rw [T.apply_symm_apply, sub_self]
      lim_K := fun k m => (hz k m).congr (s₁ := 0) fun p _ => by
        ext1 v; change 0 = J₀ v - T ((cxE _).J (T.symm v)); rw [← hT, T.apply_symm_apply, sub_self]
      lim_A := fun k m => (hz k m).congr (s₁ := 0) fun p _ => by ext1 v; simp
      eq_S := fun t v => by simp }⟩⟩
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    exact ⟨φ, hφ, J₀, fun k m _ => hc x J₀ k m⟩

end EndSystem.EndBundle

end SFT
