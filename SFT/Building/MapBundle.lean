import SFT.Building.EndOrbit
import SFT.Fredholm.AmbientTerm
import GWMemoir.General.CoreParametrix
import GWMemoir.General.ContractionFormReadings

/-!
# The bundle of a map into `ℝ × Q`, and the term of order zero

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §6.3, Lecture 11.1 and Definition 18.21.

`X` is a noded surface with punctures and nodal pairs, given by an `EndSystem W`, and `Φ : Q → ℝ^ι` is a proper embedding with the extensions `𝒜` of
`J̃` and of a projection onto the tangent spaces.

* `CylEndAt W J a u x φ A c q`: for `s → ∞` the map `(a, u)` converges at `x` to the holomorphic cylinder `(A s + c, q(t))`, with all derivatives and with
  all weights of `W` at `x`. **`EndSystem.IsSmoothCylMap`**: `(a, u)` is smooth off the points of `W`; it has such an end at every puncture, and limits
  in `ℝ × Q` at the points of the nodal pairs, the same limit in `Q` at both points.
* **`mapBundle`**: the bundle `(a, u)^* T(ℝ × Q)`, as a summand of the trivial bundle with fibre `ℝ × ℝ^ι`; `isMatched_mapBundle`, `hasNodeLim_mapBundle`.
* **`mapTerm`**: the term of order zero of the linearized Cauchy–Riemann operator; `isZeroOrder_mapTerm`. **`cr_eq_linearized`**: on sections `h` of the
  bundle `½(P∇h + K∇h j) + A h` is the complex anti-linear part of `½ P (∇h + 𝐉 ∇h j + D𝐉(h) dU j)`, `U = (a, Φ ∘ u)`; if `U` is holomorphic, this expression
  is itself anti-linear (`cr_eq_of_holomorphic`).
* `CylEndAt.lim_term`: the limits of the coefficients for `s → ∞`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap DomBy)

local notation "β" => Real.smoothTransition

noncomputable section

namespace SFT

/-! ## 1. Functions of all classes at an end -/

section Conv

variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']

/-- Smooth functions are of every class `H^k_loc`. -/
lemma sobInvAt_of_smooth (k : ℕ) {f : ℝ × ℝ → V} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) : SobInvAt saGL k f p :=
  ⟨hf.continuous.continuousAt, Eventually.of_forall fun ε ℓ => sobInvGood_smooth ((ℓ.contDiff.comp hf).comp (sobInv_contDiff_pl saGL p ε))⟩

/-- **A function which is smooth and periodic for large `s`, and of every class `(k, δ)` at the end, is bounded with all its derivatives.** -/
theorem bddEnd_of_classes {f : ℝ × ℝ → V} {s₁ d : ℝ} (hs : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → ContDiffAt ℝ ∞ f p)
    (hp : ∀ s t, s₁ ≤ s → f (s, t + 1) = f (s, t)) (hc : ∀ k, P1WiEnd k d f) : BddEnd f := by
  have hd := (hc 0).nonneg
  set F : ℝ × ℝ → V := fun p => β (p.1 - (s₁ + 1)) • f p with hF
  have h0 : ∀ p : ℝ × ℝ, p.1 ≤ s₁ + 1 → F p = 0 := fun p hp => by
    rw [hF]; beta_reduce; rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  have h1 : ∀ p : ℝ × ℝ, s₁ + 2 ≤ p.1 → F p = f p := fun p hp => by
    rw [hF]; beta_reduce; rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  have hper : ∀ s t, F (s, t + 1) = F (s, t) := fun s t => by
    rcases le_total s₁ s with h | h
    · simp only [hF, hp s t h]
    · rw [h0 _ (by change s ≤ _; linarith), h0 _ (by change s ≤ _; linarith)]
  have hsm : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun p => by
    rcases le_or_gt s₁ p.1 with h | h
    · exact ((Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)).contDiffAt).smul (hs p h)
    · refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h)] with q hq
      exact h0 q (by linarith [show q.1 < s₁ from hq])
  have hC : ∀ k, CylClass k d F := fun k => CylClass.of_end hper h0 (sobInvAt_of_smooth k hsm)
    ((hc k).congr fun p hp => (h1 p hp).symm)
  have hU := uniSmooth_of_uniCyl (ι := Unit) (F := fun _ => F) hd fun k => (hC k).uni
  refine ⟨F, s₁ + 2, ⟨hsm, fun k => ?_⟩, hper, fun p hp => (h1 p hp).symm⟩
  obtain ⟨C, hC⟩ := hU.bound k
  refine ⟨|C|, abs_nonneg _, fun x _ => (hC () x).trans ?_⟩
  refine mul_le_mul (le_abs_self C) ?_ (Real.exp_pos _).le (abs_nonneg C)
  exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hd) (abs_nonneg _))

namespace Asy

variable {d : ℕ → ℝ} {f : ℝ × ℝ → V} {w : ℝ → V}

/-- **Smooth functions which converge to a loop in every class.** -/
theorem of_loop (hw : ContDiff ℝ ∞ w) (hwp : ∀ t, w (t + 1) = w t) {s₁ : ℝ} (hs : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → ContDiffAt ℝ ∞ f p)
    (hp : ∀ s t, s₁ ≤ s → f (s, t + 1) = f (s, t)) (hc : ∀ k m, P1WiEnd k (d m) fun p => f p - w p.2) : Asy d f fun p => w p.2 := by
  have h1 : BddEnd fun p => f p - w p.2 := bddEnd_of_classes (s₁ := s₁) (d := d 0) (fun p hp => (hs p hp).sub (hw.comp contDiff_snd).contDiffAt)
    (fun s t h => by simp only [hp s t h, hwp]) fun k => hc k 0
  exact ⟨(h1.add (bddEnd_loop hw hwp)).congr (s₁ := 0) fun p _ => by simp, bddEnd_loop hw hwp, hc⟩

/-- Smooth functions of functions which converge to loops. -/
theorem comp_loop (h : Asy d f fun p => w p.2) (hw : ContDiff ℝ ∞ w) (hwp : ∀ t, w (t + 1) = w t) {G : V → V'} (hG : ContDiff ℝ ∞ G) :
    Asy d (fun p => G (f p)) fun p => G (w p.2) :=
  ⟨h.bdd.comp_smooth hG, h.bdd₀.comp_smooth hG, fun k m =>
    P1WiEnd.mono (Nat.le_add_right k 2) (LoopEnd.comp (k := k + 2) (by omega) ⟨hw, hwp, h.cls (k + 2) m⟩ hG).cls⟩

theorem prodMk {f₀ : ℝ × ℝ → V} {g g₀ : ℝ × ℝ → V'} (h : Asy d f f₀) (h' : Asy d g g₀) : Asy d (fun p => (f p, g p)) fun p => (f₀ p, g₀ p) :=
  ((h.clm (ContinuousLinearMap.inl ℝ V V')).add (h'.clm (ContinuousLinearMap.inr ℝ V V'))).congr (s := 0) (fun p _ => by simp) fun p _ => by simp

end Asy

end Conv

/-! ## 2. Polar coordinates -/

section Polar

variable {X : NodedSurface} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {φ : OpenPartialHomeomorph X.S ℂ} {x y : X.S}

namespace NodedSurface.IsHolChart

/-- `∂_s` and `∂_t` of a map read in polar coordinates. -/
lemma fderiv_st (hφ : X.IsHolChart φ x) {p : ℝ × ℝ} (hp : expPolar p ∈ φ.target) {h : X.S → V} (hh : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) h (X.polar φ p)) :
    fderiv ℝ (fun q => h (X.polar φ q)) p (1, 0) = X.d h (X.polar φ p) (X.ds φ (X.polar φ p)) ∧
      fderiv ℝ (fun q => h (X.polar φ q)) p (0, 1) = X.d h (X.polar φ p) (X.j.J (X.polar φ p) (X.ds φ (X.polar φ p))) := by
  have h1 : φ (X.polar φ p) = expPolar p := φ.right_inv hp
  have h2 := (NodedSurface.d_polar (f := h) hφ hp hh).fderiv
  rw [h2, NodedSurface.ds, hφ.J_vec (show X.polar φ p ∈ φ.source from φ.map_target hp), h1]
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, areaPLin_apply]
  constructor <;> congr 2 <;> simp <;> ring

/-- A map which is smooth off a finite set is smooth in polar coordinates for large `s`. -/
lemma exists_smooth_polar (hφ : X.IsHolChart φ x) {h : X.S → V} (hh : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ h y) :
    ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → expPolar p ∈ φ.target ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ h (X.polar φ p) ∧
      ContDiffAt ℝ ∞ (fun q => h (X.polar φ q)) p := by
  obtain ⟨s, hs⟩ := hφ.exists_polar_mem hh
  refine ⟨s, fun p hp => ⟨(hs p hp).1, (hs p hp).2, ?_⟩⟩
  have h1 : ContDiffAt ℝ ∞ (fun z => h (φ.symm z)) (expPolar p) :=
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := h) (expPolar p) (hs p hp).2 (hφ.smooth_symm _ (hs p hp).1))
  exact h1.comp p (contDiff_expPolar.contDiffAt)

end NodedSurface.IsHolChart

end Polar

/-! ## 3. Maps with cylindrical ends -/

section Maps

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {X : NodedSurface}

variable (E) in
/-- The velocity `q'(t)`. -/
def velo (q : ℝ → Q) (t : ℝ) : E := (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) q t : ℝ →L[ℝ] E) 1

/-- **The map `(a, u)` converges at `x` to the holomorphic cylinder `(A s + c, q(t))`**, in the coordinate `φ = e^{-2π(s+it)}`, in every class and with all
weights of `W` at `x`. -/
structure CylEndAt (W : EndSystem X) (J : Q → ℝ × E →L[ℝ] ℝ × E) (a : X.S → ℝ) (u : X.S → Q) (x : X.S) (φ : OpenPartialHomeomorph X.S ℂ) (A c : ℝ) (q : ℝ → Q) :
    Prop where
  hol : X.IsHolChart φ x
  smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ q
  per : ∀ t, q (t + 1) = q t
  eq : ∀ t, ((A, 0) : ℝ × E) + J (q t) (0, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) q t : ℝ →L[ℝ] E) 1) = 0
  a_cls : ∀ k m, P1WiEnd k (W.w m x) fun p => a (X.polar φ p) - (A * p.1 + c)
  u_cls : ∀ f : Q → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → ∀ k m, P1WiEnd k (W.w m x) fun p => f (u (X.polar φ p)) - f (q p.2)

/-- **Smooth maps `(a, u) : S → ℝ × Q` which are asymptotic to holomorphic cylinders** at the punctures and have limits at the nodal points. -/
structure EndSystem.IsSmoothCylMap (W : EndSystem X) (J : Q → ℝ × E →L[ℝ] ℝ × E) (a : X.S → ℝ) (u : X.S → Q) : Prop where
  smooth : ∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ a y ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u y
  punct : ∀ x ∈ W.Γ, ∃ φ A c q, CylEndAt W J a u x φ A c q
  node : ∀ x ∈ W.pts, x ∉ W.Γ → ∃ φ c, CylEndAt W J a u x φ 0 c fun _ => u x
  pair : ∀ x y, s(x, y) ∈ W.D → u x = u y

variable {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} {x y : X.S} {φ : OpenPartialHomeomorph X.S ℂ} {A c : ℝ} {q : ℝ → Q}

theorem EndSystem.IsSmoothCylMap.exists_end (h : W.IsSmoothCylMap J.Jtilde a u) (hx : x ∈ W.pts) : ∃ φ A c q, CylEndAt W J.Jtilde a u x φ A c q := by
  by_cases hΓ : x ∈ W.Γ
  · exact h.punct x hΓ
  · obtain ⟨φ, c, h1⟩ := h.node x hx hΓ
    exact ⟨φ, _, c, _, h1⟩

variable (Φ a u) in
/-- `U = (a, Φ ∘ u)`. -/
def ambMap (y : X.S) : ℝ × (ι → ℝ) := (a y, Φ (u y))

include 𝒜 in
theorem smooth_emb (hu : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u y) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ι → ℝ) ∞ (fun y => Φ (u y)) y := (𝒜.emb.contMDiff _).comp y hu

include 𝒜 in
theorem smooth_ambMap (ha : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ a y) (hu : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u y) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) ∞ (ambMap Φ a u) y := ha.prodMk_space (smooth_emb 𝒜 hu)

namespace CylEndAt

variable (h : CylEndAt W J.Jtilde a u x φ A c q)
include h

include 𝒜 in
theorem smooth_loop : ContDiff ℝ ∞ (fun t => Φ (q t)) := contMDiff_iff_contDiff.1 (𝒜.emb.contMDiff.comp h.smooth)

theorem per_loop (t : ℝ) : Φ (q (t + 1)) = Φ (q t) := by rw [h.per]

theorem per_deriv (t : ℝ) : deriv (fun t => Φ (q t)) (t + 1) = deriv (fun t => Φ (q t)) t := by
  rw [← deriv_comp_add_const]; exact congrArg (deriv · t) (funext h.per_loop)

include 𝒜 in
theorem deriv_loop (t : ℝ) : deriv (fun t => Φ (q t)) t = tanMap E Φ (q t) (velo E q t) := by
  have h1 := (𝒜.hasMFDerivAt_emb (q t)).comp t ((h.smooth t).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasFDerivAt (fun t => Φ (q t)) ((tanMap E Φ (q t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) q t : ℝ →L[ℝ] E)) t := h1.hasFDerivAt
  exact h2.hasDerivAt.deriv

/-- The equation of the holomorphic cylinder, in the ambient space. -/
theorem eq_amb (t : ℝ) : ((A, 0) : ℝ × (ι → ℝ)) + 𝒜.A (Φ (q t)) (0, deriv (fun t => Φ (q t)) t) = 0 := by
  have h1 : ((A, 0) : ℝ × E) + J.Jtilde (q t) (0, velo E q t) = 0 := h.eq t
  rw [h.deriv_loop 𝒜, 𝒜.ext_A]
  have h2 := congrArg Prod.fst h1
  have h3 := congrArg Prod.snd h1
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, zero_add] at h2 h3
  rw [h3, map_zero]
  exact Prod.ext h2 (add_zero _)

theorem tan_deriv (t : ℝ) : 𝒜.aP (Φ (q t)) (0, deriv (fun t => Φ (q t)) t) = (0, deriv (fun t => Φ (q t)) t) := by
  rw [h.deriv_loop 𝒜]; exact 𝒜.aP_tv 0 _

include 𝒜 in
/-- **`Φ ∘ u` converges to the loop.** -/
theorem asy_emb (hu : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u y) :
    Asy (fun m => W.w m x) (fun p => Φ (u (X.polar φ p))) fun p => Φ (q p.2) := by
  obtain ⟨s, hs⟩ := h.hol.exists_smooth_polar (hu.mono fun y hy => smooth_emb 𝒜 hy)
  refine Asy.of_loop (w := fun t => Φ (q t)) (h.smooth_loop 𝒜) h.per_loop (s₁ := s) (fun p hp => (hs p hp).2.2) (fun s t _ => by rw [NodedSurface.polar_add_one])
    fun k m => ?_
  refine end_of_coords (W.w_pos m x).le fun ℓ => ?_
  simp only [map_sub]
  exact h.u_cls (fun q => ℓ (Φ q)) (ℓ.contDiff.contMDiff.comp 𝒜.emb.contMDiff) k m

include 𝒜 in
/-- **The derivatives of `U = (a, Φ ∘ u)` converge**: `∂_s U → (A, 0)`, `∂_t U → (0, (Φ ∘ q)')`. -/
theorem asy_deriv (ha : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ a y) (hu : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u y) :
    Asy (fun m => W.w m x) (fun p => X.d (ambMap Φ a u) (X.polar φ p) (X.ds φ (X.polar φ p))) (fun _ => (A, 0)) ∧
      Asy (fun m => W.w m x) (fun p => X.d (ambMap Φ a u) (X.polar φ p) (X.j.J (X.polar φ p) (X.ds φ (X.polar φ p))))
        fun p => (0, deriv (fun t => Φ (q t)) p.2) := by
  obtain ⟨s, hs⟩ := h.hol.exists_smooth_polar ha
  obtain ⟨s', hs'⟩ := h.hol.exists_smooth_polar (hu.mono fun y hy => smooth_emb 𝒜 hy)
  obtain ⟨s'', hs''⟩ := h.hol.exists_smooth_polar ((ha.and hu).mono fun y hy => smooth_ambMap 𝒜 hy.1 hy.2)
  have h1 : Asy (fun m => W.w m x) (fun p => a (X.polar φ p) - (A * p.1 + c)) fun _ => (0 : ℝ) :=
    Asy.of_loop (w := fun _ => (0 : ℝ)) contDiff_const (fun _ => rfl) (s₁ := s)
      (fun p hp => (hs p hp).2.2.sub ((contDiff_const.mul contDiff_fst).add contDiff_const).contDiffAt)
      (fun s t _ => by rw [NodedSurface.polar_add_one]) fun k m => by simpa only [sub_zero] using h.a_cls k m
  have d1 := h1.fderiv
  have d2 := (h.asy_emb 𝒜 hu).fderiv
  have hl := h.smooth_loop 𝒜
  have e1 : ∀ p : ℝ × ℝ, max s (max s' s'') ≤ p.1 → ∀ v, fderiv ℝ (fun q => ambMap Φ a u (X.polar φ q)) p v =
      (fderiv ℝ (fun p => a (X.polar φ p) - (A * p.1 + c)) p v + A * v.1, fderiv ℝ (fun p => Φ (u (X.polar φ p))) p v) := fun p hp v => by
    have g1 := ((hs p ((le_max_left _ _).trans hp)).2.2.differentiableAt (by simp)).hasFDerivAt
    have g2 := ((hs' p ((le_max_left _ _).trans ((le_max_right _ _).trans hp))).2.2.differentiableAt (by simp)).hasFDerivAt
    have g3 : HasFDerivAt (fun p => a (X.polar φ p) - (A * p.1 + c)) _ p :=
      g1.sub (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul A).add_const c)
    have g4 : HasFDerivAt (fun q => ambMap Φ a u (X.polar φ q)) _ p := g1.prodMk g2
    rw [g4.fderiv, g3.fderiv]
    refine Prod.ext ?_ rfl
    simp
  have e2 : ∀ p : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ => Φ (q p.2)) p (1, 0) = 0 ∧ fderiv ℝ (fun p : ℝ × ℝ => Φ (q p.2)) p (0, 1) = deriv (fun t => Φ (q t)) p.2 :=
    fun p => by
      have g1 : HasFDerivAt (fun p : ℝ × ℝ => Φ (q p.2)) _ p :=
        ((hl.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt).comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      rw [g1.fderiv]; simp
  have e3 : ∀ p : ℝ × ℝ, max s (max s' s'') ≤ p.1 → _ := fun p hp =>
    h.hol.fderiv_st (hs'' p ((le_max_right _ _).trans ((le_max_right _ _).trans hp))).1
      ((hs'' p ((le_max_right _ _).trans ((le_max_right _ _).trans hp))).2.1.mdifferentiableAt (by simp))
  constructor
  · refine (((d1.1.add (Asy.refl (fun m => (W.w_pos m x).le) (.const A))).prodMk d2.1)).congr (s := max s (max s' s'')) (fun p hp => ?_) fun p _ => ?_
    · rw [← (e3 p hp).1, e1 p hp]; simp
    · rw [(e2 p).1]; simp
  · refine ((d1.2.prodMk d2.2)).congr (s := max s (max s' s'')) (fun p hp => ?_) fun p _ => ?_
    · rw [← (e3 p hp).2, e1 p hp]; simp
    · rw [(e2 p).2]; simp

end CylEndAt

/-! ## 4. The bundle -/

theorem EndSystem.IsSmoothCylMap.eventually (h : W.IsSmoothCylMap J.Jtilde a u) (x : X.S) :
    (∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ a y) ∧ ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u y :=
  ⟨(EndSystem.eventually_ne_notMem (W := W) x).mono fun y hy => (h.smooth y hy).1, (EndSystem.eventually_ne_notMem (W := W) x).mono fun y hy => (h.smooth y hy).2⟩

include 𝒜 in
/-- **Smooth functions of `Φ ∘ u` are coefficients.** -/
theorem EndSystem.IsSmoothCylMap.coeff (h : W.IsSmoothCylMap J.Jtilde a u) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {M : (ι → ℝ) → V} (hM : ContDiff ℝ ∞ M) : W.IsCoeff fun y => M (Φ (u y)) := by
  refine EndSystem.isCoeff_iff_exists.2 ⟨fun y hy => hM.contMDiff.contMDiffAt.comp y (smooth_emb 𝒜 (h.smooth y hy).2), fun x hx => ?_⟩
  obtain ⟨φ, A, c, q, h1⟩ := h.exists_end hx
  exact ⟨φ, h1.hol, (h1.asy_emb 𝒜 (h.eventually x).2).bdd.comp_smooth hM⟩

/-- **The bundle `(a, u)^* T(ℝ × Q)`.** -/
def mapBundle (h : W.IsSmoothCylMap J.Jtilde a u) : W.EndBundle (ℝ × (ι → ℝ)) where
  P y := 𝒜.aP (Φ (u y))
  K y := 𝒜.aK (Φ (u y))
  P_P _ _ v := 𝒜.aP_aP v
  K_K _ _ v := 𝒜.aK_aK v
  P_K _ _ v := 𝒜.aP_aK v
  K_P _ _ v := 𝒜.aK_aP v
  P_coeff := h.coeff 𝒜 𝒜.contDiff_aP
  K_coeff := h.coeff 𝒜 𝒜.contDiff_aK

variable (h : W.IsSmoothCylMap J.Jtilde a u)

@[simp] lemma mapBundle_P (y : X.S) : (mapBundle 𝒜 h).P y = 𝒜.aP (Φ (u y)) := rfl
@[simp] lemma mapBundle_K (y : X.S) : (mapBundle 𝒜 h).K y = 𝒜.aK (Φ (u y)) := rfl

/-- The fibre is the image of `T_{(a,u)(y)}(ℝ × Q)`. -/
theorem mem_fib_mapBundle (hy : y ∉ W.pts) (v : ℝ × (ι → ℝ)) : v ∈ (mapBundle 𝒜 h).fib y ↔ ∃ w : ℝ × E, v = (w.1, tanMap E Φ (u y) w.2) := by
  rw [EndSystem.EndBundle.mem_fib _ hy, mapBundle_P]
  constructor
  · intro e
    obtain ⟨b, ξ, h1⟩ := 𝒜.exists_tv_of e
    exact ⟨(b, ξ), h1⟩
  · rintro ⟨w, rfl⟩
    exact 𝒜.aP_tv w.1 w.2

include 𝒜 h in
/-- Smooth functions of `Φ ∘ u` have limits at the nodal points. -/
theorem EndSystem.IsSmoothCylMap.lim_node (hx : x ∈ W.pts) (hΓ : x ∉ W.Γ) : ∃ φ, X.IsHolChart φ x ∧
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {M : (ι → ℝ) → V}, ContDiff ℝ ∞ M →
      ∀ k m, EndClass k (W.w m x) (fun p => M (Φ (u (X.polar φ p)))) (M (Φ (u x))) := by
  obtain ⟨φ, c, h1⟩ := h.node x hx hΓ
  exact ⟨φ, h1.hol, fun hM => ((h1.asy_emb 𝒜 (h.eventually x).2).comp_loop (w := fun _ => Φ (u x)) contDiff_const (fun _ => rfl) hM).cls⟩

theorem isMatched_mapBundle : (mapBundle 𝒜 h).IsMatched where
  lim x hx hΓ := by
    obtain ⟨φ, h1, h2⟩ := h.lim_node 𝒜 hx hΓ
    exact ⟨φ, h1, fun k m _ => h2 𝒜.contDiff_aP k m⟩
  pair x y hxy := by rw [mapBundle_P, mapBundle_P, h.pair x y hxy]

theorem hasNodeLim_mapBundle : (mapBundle 𝒜 h).HasNodeLim := fun x hx hΓ => by
  obtain ⟨φ, h1, h2⟩ := h.lim_node 𝒜 hx hΓ
  exact ⟨φ, h1, _, fun k m _ => h2 𝒜.contDiff_aK k m⟩

/-! ## 5. The term of order zero -/

/-- `w₁ ↦ zB (w₁, w₂)` in the variables `h`, `v`. -/
def mapTerm (a : X.S → ℝ) (u : X.S → Q) (y : X.S) : ℝ × (ι → ℝ) →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ) :=
  ContinuousLinearMap.flip (LinearMap.toContinuousLinearMap
    { toFun := fun v => 𝒜.zB (Φ (u y)) (X.d (ambMap Φ a u) y v, X.d (ambMap Φ a u) y (X.j.J y v))
      map_add' := fun v v' => by
        simp only [Ambient.zB, map_add, Ambient.zA_add, ContinuousLinearMap.comp_add, ← smul_add]; congr 1; abel
      map_smul' := fun r v => by
        simp only [Ambient.zB, map_smul, Ambient.zA_smul, ContinuousLinearMap.comp_smul, ← smul_sub, RingHom.id_apply]
        rw [smul_comm] })

lemma apply_mapTerm (y : X.S) (v : E2) : ContinuousLinearMap.apply ℝ (ℝ × (ι → ℝ)) v ∘L mapTerm 𝒜 a u y =
    𝒜.zB (Φ (u y)) (X.d (ambMap Φ a u) y v, X.d (ambMap Φ a u) y (X.j.J y v)) := rfl

lemma mapTerm_apply (y : X.S) (h : ℝ × (ι → ℝ)) (v : E2) : mapTerm 𝒜 a u y h v =
    𝒜.zB (Φ (u y)) (X.d (ambMap Φ a u) y v, X.d (ambMap Φ a u) y (X.j.J y v)) h := rfl

include 𝒜 in
/-- **The limit of the term of order zero** for `s → ∞`. -/
theorem CylEndAt.lim_term (h1 : CylEndAt W J.Jtilde a u x φ A c q) (ha : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ a y)
    (hu : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u y) :
    Asy (fun m => W.w m x) (fun p => ContinuousLinearMap.apply ℝ (ℝ × (ι → ℝ)) (X.ds φ (X.polar φ p)) ∘L mapTerm 𝒜 a u (X.polar φ p))
      fun p => 𝒜.zB (Φ (q p.2)) ((A, 0), (0, deriv (fun t => Φ (q t)) p.2)) := by
  obtain ⟨h2, h3⟩ := h1.asy_deriv 𝒜 ha hu
  have hl := h1.smooth_loop 𝒜
  have hl' : ContDiff ℝ ∞ (deriv fun t => Φ (q t)) := (contDiff_infty_iff_deriv.1 hl).2
  exact ((h1.asy_emb 𝒜 hu).prodMk (h2.prodMk h3)).comp_loop
    (w := fun t => (Φ (q t), (((A, 0) : ℝ × (ι → ℝ)), ((0 : ℝ), deriv (fun t => Φ (q t)) t)))) (hl.prodMk (contDiff_const.prodMk (contDiff_const.prodMk hl')))
    (fun t => by
      have e1 := h1.per_loop (Φ := Φ) t
      have e2 := h1.per_deriv (Φ := Φ) t
      rw [e1, e2]) 𝒜.contDiff_zB

lemma zB_zero (v : ι → ℝ) : 𝒜.zB v (0, 0) = 0 := by
  have h1 : 𝒜.zA v 0 = 0 := by have := 𝒜.zA_smul v 0 0; rwa [zero_smul, zero_smul] at this
  rw [Ambient.zB, h1, ContinuousLinearMap.comp_zero, sub_zero, smul_zero]

/-- **The term of order zero of the operator of a map.** -/
theorem isZeroOrder_mapTerm : (mapBundle 𝒜 h).IsZeroOrder (mapTerm 𝒜 a u) where
  anti y hy w v := by
    rw [mapTerm_apply, mapTerm_apply, EndSystem.EndBundle.J_J, map_neg, mapBundle_K]
    set w₁ := X.d (ambMap Φ a u) y v
    set w₂ := X.d (ambMap Φ a u) y (X.j.J y v)
    simp only [Ambient.zB, _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, Ambient.zA_neg, _root_.neg_apply, map_smul, map_sub]
    rw [𝒜.aK_aK, show 𝒜.aP (Φ (u y)) (𝒜.zA (Φ (u y)) w₁ w) = 𝒜.zA (Φ (u y)) w₁ w from 𝒜.aP_aP _, ← smul_neg]
    congr 1; abel
  smooth y hy := by
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
    refine ⟨φ, hφ, ?_⟩
    have h1 : ∀ᶠ z in 𝓝 y, z ∉ W.pts := EndSystem.eventually_notMem hy
    filter_upwards [φ.open_source.mem_nhds hφ.1, h1, eventually_eventually_nhds.2 h1] with z hz hzW hzW'
    have h2 : ∀ᶠ z' in 𝓝 z, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) ∞ (ambMap Φ a u) z' :=
      hzW'.mono fun z' hz' => smooth_ambMap 𝒜 (h.smooth z' hz').1 (h.smooth z' hz').2
    have h3 : ∀ c : ℂ, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) ∞ (fun z => X.d (ambMap Φ a u) z (X.vec φ z c)) z := fun c =>
      EndSystem.EndBundle.Frame.smooth_d_vec' hφ hz h2 contMDiffAt_const
    have h4 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, (ι → ℝ) × (ℝ × (ι → ℝ)) × (ℝ × (ι → ℝ))) ∞
        (fun z => (Φ (u z), (X.d (ambMap Φ a u) z (X.vec φ z 1), X.d (ambMap Φ a u) z (X.vec φ z (Complex.I * 1))))) z :=
      (smooth_emb 𝒜 (h.smooth z hzW).2).prodMk_space ((h3 1).prodMk_space (h3 _))
    refine (𝒜.contDiff_zB.contMDiff.contMDiffAt.comp z h4).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hz] with z' hz'
    rw [apply_mapTerm, hφ.J_vec hz']; rfl
  bdd x hx := by
    by_cases hΓ : x ∈ W.Γ
    · obtain ⟨φ, A, c, q, h1⟩ := h.punct x hΓ
      exact ⟨φ, h1.hol, (h1.lim_term 𝒜 (h.eventually x).1 (h.eventually x).2).bdd, fun h' => absurd hΓ h'⟩
    · obtain ⟨φ, c, h1⟩ := h.node x hx hΓ
      have h2 := h1.lim_term 𝒜 (h.eventually x).1 (h.eventually x).2
      refine ⟨φ, h1.hol, h2.bdd, fun _ k m => (h2.cls k m).congr (s₁ := 0) fun p _ => ?_⟩
      have h3 : deriv (fun _ : ℝ => Φ (u x)) p.2 = 0 := deriv_const _ _
      have h4 : 𝒜.zB (Φ (u x)) (((0 : ℝ), (0 : ι → ℝ)), ((0 : ℝ), deriv (fun _ : ℝ => Φ (u x)) p.2)) = 0 := by rw [h3]; exact zB_zero 𝒜 _
      rw [h4, sub_zero]

/-! ## 6. The linearized operator -/

/-- The expression `½ P (∇h(v) + 𝐉 ∇h(jv) + D𝐉(h) dU(jv))`. -/
def linExpr (a : X.S → ℝ) (u : X.S → Q) (h : X.S → ℝ × (ι → ℝ)) (y : X.S) (v : E2) : ℝ × (ι → ℝ) :=
  (1 / 2 : ℝ) • 𝒜.aP (Φ (u y)) (X.d h y v + 𝒜.A (Φ (u y)) (X.d h y (X.j.J y v)) + 𝒜.dA (Φ (u y)) (h y) (X.d (ambMap Φ a u) y (X.j.J y v)))

theorem linExpr_eq {g : X.S → ℝ × (ι → ℝ)} (hy : y ∉ W.pts) (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) g y)
    (hP : ∀ᶠ z in 𝓝 y, 𝒜.aP (Φ (u z)) (g z) = g z) (v : E2) : linExpr 𝒜 a u g y v =
      (mapBundle 𝒜 h).dbar g y v + (1 / 2 : ℝ) • 𝒜.zA (Φ (u y)) (X.d (ambMap Φ a u) y (X.j.J y v)) (g y) := by
  -- the derivative of `P g = g`
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
  have hU := (smooth_ambMap 𝒜 (h.smooth y hy).1 (h.smooth y hy).2).mdifferentiableAt (n := ∞) (by simp)
  have h1 : ∀ w, X.d g y w = 𝒜.aP (Φ (u y)) (X.d g y w) + 𝒜.dP (Φ (u y)) (X.d (ambMap Φ a u) y w) (g y) := fun w => by
    have e1 := hφ.d_vec hφ.1 hU
    have e2 := hφ.d_vec hφ.1 hg
    have hy' : φ.symm (φ y) = y := φ.left_inv hφ.1
    have e3 : HasFDerivAt 𝒜.aP (fderiv ℝ 𝒜.aP (Φ (u y))) ((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)) (ambMap Φ a u (φ.symm (φ y)))) := by
      rw [hy']; exact 𝒜.hasFDerivAt_aP _
    have e4 := (e3.comp (φ y) ((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).hasFDerivAt.comp (φ y) e1)).clm_apply e2
    have e5 : ∀ᶠ z in 𝓝 (φ y), g (φ.symm z) = 𝒜.aP (Φ (u (φ.symm z))) (g (φ.symm z)) := by
      have h3 : Tendsto φ.symm (𝓝 (φ y)) (𝓝 y) := by
        have := φ.continuousAt_symm (φ.map_source hφ.1)
        rwa [ContinuousAt, hy'] at this
      exact (h3.eventually hP).mono fun z hz => hz.symm
    have e6 := congrArg (fun L : ℂ →L[ℝ] ℝ × (ι → ℝ) => L (X.dφ φ y w)) (e2.unique (e4.congr_of_eventuallyEq e5))
    simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, ContinuousLinearMap.flip_apply, hφ.vec_dφ hφ.1, comp_apply, hy'] at e6
    exact e6
  have h2 := h1 (X.j.J y v)
  rw [linExpr, EndSystem.EndBundle.dbar_apply _ _ hy, mapBundle_P, mapBundle_K, ← smul_add, Ambient.zA_apply, map_add, map_add, map_add]
  congr 1
  conv_lhs => rw [h2, map_add]
  rw [map_add, show 𝒜.A (Φ (u y)) (𝒜.aP (Φ (u y)) (X.d g y (X.j.J y v))) = 𝒜.aK (Φ (u y)) (X.d g y (X.j.J y v)) from rfl, 𝒜.aP_aK]
  abel

/-- **On sections of the bundle the operator is the complex anti-linear part of the linearization** `½ P (∇h + 𝐉 ∇h j + D𝐉(h) dU j)`. -/
theorem cr_eq_linearized {g : X.S → ℝ × (ι → ℝ)} (hy : y ∉ W.pts) (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) g y)
    (hP : ∀ᶠ z in 𝓝 y, 𝒜.aP (Φ (u z)) (g z) = g z) (v : E2) : (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) g y v =
      (1 / 2 : ℝ) • (linExpr 𝒜 a u g y v + 𝒜.aK (Φ (u y)) (linExpr 𝒜 a u g y (X.j.J y v))) := by
  rw [linExpr_eq 𝒜 h hy hg hP, linExpr_eq 𝒜 h hy hg hP, EndSystem.EndBundle.cr_off _ _ hy, _root_.add_apply, mapTerm_apply,
    ((mapBundle 𝒜 h).isForm_dbar g).anti y hy, mapBundle_K, EndSystem.EndBundle.J_J, map_neg, Ambient.zA_neg, Ambient.zB]
  have h1 : 𝒜.aP (Φ (u y)) ((mapBundle 𝒜 h).dbar g y v) = (mapBundle 𝒜 h).dbar g y v := ((mapBundle 𝒜 h).isForm_dbar g).proj hy v
  simp only [_root_.smul_apply, _root_.sub_apply, _root_.neg_apply, ContinuousLinearMap.comp_apply, map_add, map_neg, map_smul, 𝒜.aK_aK, h1, smul_neg]
  module

/-- The differential of `U` has values in the bundle. -/
theorem aP_d_ambMap (ha : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a y) (hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u y) (v : E2) :
    𝒜.aP (Φ (u y)) (X.d (ambMap Φ a u) y v) = X.d (ambMap Φ a u) y v := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
  have hy' : φ.symm (φ y) = y := φ.left_inv hφ.1
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ι → ℝ) (fun y => Φ (u y)) y := ((𝒜.emb.contMDiff _).mdifferentiableAt (by simp)).comp y hu
  have e1 := hφ.d_vec hφ.1 ha
  have e2 := hφ.d_vec hφ.1 h1
  have e3 := hφ.d_vec hφ.1 (ha.prodMk_space h1)
  have e4 := congrArg (fun L : ℂ →L[ℝ] ℝ × (ι → ℝ) => L (X.dφ φ y v)) (e3.unique (e1.prodMk e2))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hφ.vec_dφ hφ.1] at e4
  have e5 : X.d (fun y => Φ (u y)) y v = tanMap E Φ (u y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) v) := by
    have h2 := (𝒜.hasMFDerivAt_emb (u y)).comp y hu.hasMFDerivAt
    exact congrArg (fun L : E2 →L[ℝ] (ι → ℝ) => L v) h2.mfderiv
  have e6 : X.d (ambMap Φ a u) y v = (X.d a y v, tanMap E Φ (u y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) v)) := by rw [← e5]; exact e4
  rw [e6]; exact 𝒜.aP_tv _ _

/-- **At a holomorphic map the linearization is complex anti-linear**, so the operator is `½ P (∇h + 𝐉 ∇h j + D𝐉(h) dU j)`. -/
theorem cr_eq_of_holomorphic {g : X.S → ℝ × (ι → ℝ)} (hy : y ∉ W.pts) (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) g y)
    (hP : ∀ᶠ z in 𝓝 y, 𝒜.aP (Φ (u z)) (g z) = g z)
    (hJ : ∀ v, X.d (ambMap Φ a u) y v + 𝒜.A (Φ (u y)) (X.d (ambMap Φ a u) y (X.j.J y v)) = 0) (v : E2) :
    (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) g y v = linExpr 𝒜 a u g y v := by
  have hT : ∀ v, 𝒜.aP (Φ (u y)) (X.d (ambMap Φ a u) y v) = X.d (ambMap Φ a u) y v := aP_d_ambMap 𝒜 ((h.smooth y hy).1.mdifferentiableAt (by simp))
    ((h.smooth y hy).2.mdifferentiableAt (by simp))
  rw [EndSystem.EndBundle.cr_off _ _ hy, _root_.add_apply, mapTerm_apply, linExpr_eq 𝒜 h hy hg hP, 𝒜.zB_eq (hT _) (hT _) (hJ v) hP.self_of_nhds]

end Maps

end SFT
