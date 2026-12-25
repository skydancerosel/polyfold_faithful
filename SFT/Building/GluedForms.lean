import SFT.Building.FormTransfer
import SFT.Building.GluedMapFamily

/-!
# The forms on a glued surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 11.2; *Polyfold and SFT Notes II* (arXiv 1808.04939), 14.1 there; blueprint for the
stable buildings, 14.3 and 14.4.

Let `X` be a surface with necks `N`, `a = (a_i)` gluing parameters, `κ` a second complex structure which is `j` on the discs of the necks, and `X'` the surface which arises from
`(X, κ)` by gluing the necks with `a_i ≠ 0`; `π` is the projection. The hat gluing of a form `ξ` on `X` is, on the neck `i`,
`⊕̂(ξ)(∂_s) = β(s - R/2) ξ(∂_s)(s, t) + β(-(s - R/2)) ξ(∂_{s'})(s - R, t - ϑ)`.

* **`Necks.NeckGluing N κ W' π a`**: `X'` is the glued surface.
* `Necks.hat_neck`: the values of `ρ_a ξ = 𝑓̂_a(⊕̂_a ξ)` on the necks.
* `NeckGluing.IsHatGlue`: the relation `π^* η = ⊕̂(ξ) ∘ χ`, `χ = ½ (id - j κ)`, stated at the points with `s < R/2 + 1`, which suffice (`cover_mid`); `IsHatGlue.neck`: the formula on the
  whole necks; `exists_isHatGlue`, `IsHatGlue.unique`: for every form `ξ` on `(X, j)` there is exactly one such form `η` on `X'`.
* `NeckGluing.hatGlue`: the linear map `ξ ↦ ⊕̂(ξ) ∘ χ` on every level `(2 + m, w_m)`; `IsHatGlue.proj_iff`: it respects the equations `P ξ = ξ`.
* **`NeckGluing.bijective_hatGlue`**: it is bijective from the forms with `ρ_a ξ = ξ` to the forms on `X'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

namespace EndSystem

variable {X : NodedSurface} {W : EndSystem X} {I : Type} [Fintype I] (N : W.Necks I) {F ι : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Fintype ι]
  {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) (e : F ≃L[ℝ] (ι → ℝ)) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-! ## 1. The values on the necks -/

namespace Necks

local notation "BJ" => EndBundle.const W J₀ hJ

/-- The value of a form on `∂_s` at the point with the polar coordinates `p` of the disc `q`. -/
def neckVal (q : I × Bool) (ξ : X.S → E2 →L[ℝ] F) (p : ℝ × ℝ) : F := ξ (X.polar (N.φ q) p) (X.ds (N.φ q) (X.polar (N.φ q) p))

/-- The hat gluing `⊕̂_a(ξ)(∂_s)` on the neck `i`, in the coordinates of the disc `(i, b)`. -/
def hatPlus (β : ℝ → ℝ) (a : I → ℂ) (i : I) (b : Bool) (ξ : X.S → E2 →L[ℝ] F) (s t : ℝ) : F :=
  β (s - glLength (a i) / 2) • N.neckVal (i, b) ξ (s, t) - β (-(s - glLength (a i) / 2)) • N.neckVal (i, !b) ξ (glLength (a i) - s, glTwist (a i) - t)

lemma hatPlus_rev (a : I → ℂ) (i : I) (b : Bool) (ξ : X.S → E2 →L[ℝ] F) (s t : ℝ) :
    N.hatPlus β a i (!b) ξ (glLength (a i) - s) (glTwist (a i) - t) = -N.hatPlus β a i b ξ s t := by
  rw [hatPlus, hatPlus, Bool.not_not, sub_sub_cancel, sub_sub_cancel, show glLength (a i) - s - glLength (a i) / 2 = -(s - glLength (a i) / 2) by ring, neg_neg]
  abel

variable {a : I → ℂ} (ha : a ∈ polydisc I)
include ha

/-- **The values of `ρ_a ξ` on the necks**: `β(s - R/2 - 2) ⊕̂_a(ξ)(∂_s)` for `s ≤ R`, and `0` for `s ≥ R/2 + 3`. -/
theorem hat_neck {i : I} (hi : a i ≠ 0) (b : Bool) (ξ : ((BJ).sp 2 le_rfl) 0) {s t : ℝ} (h0 : 0 ≤ s) :
    (s ≤ glLength (a i) → N.neckVal (i, b) (fun y => (BJ).ev le_rfl 0 y (N.hatOp BJ le_rfl e hβ a 0 ξ)) (s, t) =
      β (s - glLength (a i) / 2 - 2) • N.hatPlus β a i b (fun y => (BJ).ev le_rfl 0 y ξ) s t) ∧
    (glLength (a i) / 2 + 3 ≤ s → N.neckVal (i, b) (fun y => (BJ).ev le_rfl 0 y (N.hatOp BJ le_rfl e hβ a 0 ξ)) (s, t) = 0) := by
  have hf := (N.fixed_iff hJ e hβ ha (N.hatOp BJ le_rfl e hβ a 0 ξ)).1 (N.hatOp_idem le_rfl e hβ (fun _ _ _ => rfl) ha 0 ξ) i hi
  have hk : 2 ≤ 2 + 0 := le_rfl
  have hs : ∀ u, 1 - β u = β (-u) := fun u => by have := hβ.symm u; linarith
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · set R := glLength (a i) with hRd
    set θ := glTwist (a i)
    set g := N.res BJ le_rfl e i 0 ξ
    have hr := N.res_hatOp (B := BJ) le_rfl e hβ (fun _ _ _ => rfl) ha 0 ξ i
    refine e.injective (funext fun j => ?_)
    cases b
    · refine neg_injective ?_
      have h2 : 0 ≤ -s + R := by linarith
      have e0 := N.res_snd hJ e i (N.hatOp BJ le_rfl e hβ a 0 ξ) j ⟨-s, neg_nonpos.2 h0⟩ (-t)
      rw [hr, neg_neg, neg_neg] at e0
      have e1 := N.res_fst hJ e i ξ j ⟨-s + R, h2⟩ (-t + θ)
      have e2 := N.res_snd hJ e i ξ j ⟨-s, neg_nonpos.2 h0⟩ (-t)
      rw [AddCircle.coe_add] at e1
      have e3 := fnC_gluCut_snd' hβ hi (ha i) hk g j (⟨-s, neg_nonpos.2 h0⟩, ((-t : ℝ) : S1)) h2
      refine e0.symm.trans (e3.trans ?_)
      rw [e1, e2, neg_neg, neg_neg]
      dsimp only
      rw [neg_add_eq_sub, neg_add_eq_sub, neg_add_eq_sub, ← hRd, hs, show -(R / 2 - s) = s - R / 2 by ring, show R / 2 - s = -(s - R / 2) by ring]
      simp only [sideP, sideN, hatPlus, neckVal, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, Bool.not_false]
      ring
    · have e0 := N.res_fst hJ e i (N.hatOp BJ le_rfl e hβ a 0 ξ) j ⟨s, h0⟩ t
      rw [hr] at e0
      have e1 := N.res_fst hJ e i ξ j ⟨s, h0⟩ t
      have e2 := N.res_snd hJ e i ξ j ⟨s - R, sub_nonpos.2 h1⟩ (t - θ)
      rw [AddCircle.coe_sub] at e2
      refine e0.symm.trans ((fnC_gluCut_fst' hβ hi (ha i) hk g j (⟨s, h0⟩, (t : S1)) h1).trans ?_)
      rw [e1, e2, neg_sub, neg_sub, hs]
      simp only [sideP, sideN, hatPlus, neckVal, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, Bool.not_true]
      ring
  · have h2 := hf.1 s t h1
    cases b
    · exact e.map_eq_zero_iff.1 (neg_eq_zero.1 h2.2)
    · exact e.map_eq_zero_iff.1 h2.1

/-- The same on every level. -/
theorem hat_neck_level {m : ℕ} {i : I} (hi : a i ≠ 0) (b : Bool) (ξ : ((BJ).sp 2 le_rfl) m) {s t : ℝ} (h0 : 0 ≤ s) :
    (s ≤ glLength (a i) → N.neckVal (i, b) (fun y => (BJ).ev le_rfl m y (N.hatOp BJ le_rfl e hβ a m ξ)) (s, t) =
      β (s - glLength (a i) / 2 - 2) • N.hatPlus β a i b (fun y => (BJ).ev le_rfl m y ξ) s t) ∧
    (glLength (a i) / 2 + 3 ≤ s → N.neckVal (i, b) (fun y => (BJ).ev le_rfl m y (N.hatOp BJ le_rfl e hβ a m ξ)) (s, t) = 0) := by
  have h1 : (fun y => (BJ).ev le_rfl m y (N.hatOp BJ le_rfl e hβ a m ξ)) = fun y => (BJ).ev le_rfl 0 y (N.hatOp BJ le_rfl e hβ a 0 (((BJ).sp 2 le_rfl).toBase m ξ)) := funext fun y => by
    rw [← (N.hatOp BJ le_rfl e hβ a).toBase_comm, EndBundle.ev_base]
  have h2 : (fun y => (BJ).ev le_rfl m y ξ) = fun y => (BJ).ev le_rfl 0 y (((BJ).sp 2 le_rfl).toBase m ξ) := funext fun y => by rw [EndBundle.ev_base]
  rw [h1, h2]
  exact N.hat_neck hJ e hβ ha hi b _ h0

end Necks

/-! ## 2. Points and vectors on the necks -/

namespace Necks

/-- **The points with `s < h_i`** on both sides of the necks with `a_i ≠ 0`, and all points off these necks. -/
def below (a : I → ℂ) (h : I → ℝ) : Set X.S := {y | ∀ i, a i ≠ 0 → ∀ b, y ∉ (N.φ (i, b)).symm '' closedBall 0 (Real.exp (-2 * Real.pi * h i))}

variable {N} {a : I → ℂ} {h h' : I → ℝ}

lemma exp_le_one {u : ℝ} (hu : 0 ≤ u) : Real.exp (-2 * Real.pi * u) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos]

lemma isOpen_below (hh : ∀ i, a i ≠ 0 → 0 ≤ h i) : IsOpen (N.below a h) := by
  have h1 : N.below a h = ⋂ i : {i // a i ≠ 0}, ⋂ b, ((N.φ (i.1, b)).symm '' closedBall 0 (Real.exp (-2 * Real.pi * h i.1)))ᶜ := by
    ext y; simp only [below, mem_ofPred_eq, mem_iInter, Subtype.forall, mem_compl_iff]
  rw [h1]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun b => (?_ : IsClosed _).isOpen_compl
  exact ((isCompact_closedBall (0 : ℂ) _).image_of_continuousOn ((N.φ (i.1, b)).continuousOn_symm.mono
    ((closedBall_subset_closedBall (exp_le_one (hh _ i.2))).trans (N.disk (i.1, b)).target))).isClosed

lemma of_notMem_below {y : X.S} (hy : y ∉ N.below a h) : ∃ i, a i ≠ 0 ∧ ∃ b, y ∈ (N.φ (i, b)).symm '' closedBall 0 (Real.exp (-2 * Real.pi * h i)) := by
  by_contra hcon
  exact hy fun i h0 b hb => hcon ⟨i, h0, b, hb⟩

lemma below_mono (hh : ∀ i, a i ≠ 0 → h i ≤ h' i) : N.below a h ⊆ N.below a h' := fun y hy i hi b hb => hy i hi b
  (image_mono (closedBall_subset_closedBall (Real.exp_le_exp.2 (by nlinarith [hh i hi, Real.pi_pos]))) hb)

lemma polar_mem_below {i : I} (hi : a i ≠ 0) (b : Bool) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hh : ∀ i, a i ≠ 0 → 0 ≤ h i) : X.polar (N.φ (i, b)) p ∈ N.below a h ↔ p.1 < h i := by
  constructor
  · intro h1
    by_contra hcon
    refine h1 i hi b ⟨expPolar p, mem_closedBall_zero_iff.2 ?_, rfl⟩
    rw [GWMemoir.norm_expPolar]
    exact Real.exp_le_exp.2 (by nlinarith [not_lt.1 hcon, Real.pi_pos])
  · rintro h1 j hj b' ⟨z, hz, h2⟩
    have hz1 : z ∈ closedBall (0 : ℂ) 1 := closedBall_subset_closedBall (exp_le_one (hh j hj)) hz
    have h3 : (i, b) = (j, b') := by
      by_contra hne
      exact Set.disjoint_left.1 (N.disj _ _ hne) (polar_mem_disc _ hp) ⟨z, hz1, h2⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
    have h4 := congrArg (fun y => ‖N.φ (i, b) y‖) h2
    simp only [N.chart_polar _ hp, (N.φ (i, b)).right_inv ((N.disk (i, b)).target hz1), GWMemoir.norm_expPolar] at h4
    have h5 := mem_closedBall_zero_iff.1 hz
    rw [h4] at h5
    have h6 := Real.exp_le_exp.1 h5
    nlinarith [Real.pi_pos]

/-- A point of `below a h` is off the discs of the necks with `a_i ≠ 0`, or it is `(s, t)` with `0 ≤ s < h_i` on one of them. -/
lemma below_cases (hh : ∀ i, a i ≠ 0 → 0 ≤ h i) {y : X.S} (hy : y ∈ N.below a h) : y ∉ N.active a ∨ ∃ i b, ∃ p : ℝ × ℝ, a i ≠ 0 ∧ 0 ≤ p.1 ∧ p.1 < h i ∧ X.polar (N.φ (i, b)) p = y := by
  by_cases hya : y ∈ N.active a
  · obtain ⟨i, h0, h1⟩ := mem_iUnion₂.1 hya
    obtain ⟨b, hb⟩ : ∃ b, y ∈ N.disc (i, b) := h1.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
    obtain ⟨p, hp, rfl⟩ := N.exists_polar hb (by
      rintro rfl
      refine hy i h0 b ⟨0, mem_closedBall_self (Real.exp_pos _).le, ?_⟩
      have h3 := (N.φ (i, b)).left_inv (N.disk (i, b)).hol.1
      rwa [(N.disk (i, b)).hol.2.1] at h3)
    exact Or.inr ⟨i, b, p, h0, hp, (polar_mem_below h0 b hp hh).1 hy, rfl⟩
  · exact Or.inl hya

/-- The differential of a map in the direction `∂_s` is the derivative along the curve `s ↦ (s, t)`. -/
lemma hasMFDerivAt_polar {X' : NodedSurface} {π : X.S → X'.S} (q : I × Bool) {s t : ℝ} (hs : 0 ≤ s)
    (hπ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) π (X.polar (N.φ q) (s, t))) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun u : ℝ => π (X.polar (N.φ q) (u, t))) s
      (ContinuousLinearMap.toSpanSingleton ℝ (tm X X' π (X.polar (N.φ q) (s, t)) (X.ds (N.φ q) (X.polar (N.φ q) (s, t))))) := by
  have h1 : expPolar (s, t) ∈ (N.φ q).target := (N.disk q).target (by rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar, Real.exp_le_one_iff]; nlinarith [Real.pi_pos])
  have h2 := (N.disk q).hol.hasMFDerivAt_symm ((N.φ q).map_target h1)
  rw [(N.φ q).right_inv h1] at h2
  have h3 : HasDerivAt (fun u : ℝ => expPolar (u, t)) (-2 * Real.pi * expPolar (s, t)) s := by
    have h4 : HasDerivAt (fun u : ℝ => -(2 * Real.pi * (u + t * Complex.I)) : ℝ → ℂ) (-(2 * Real.pi)) s := by
      have := (((Complex.ofRealCLM.hasDerivAt (x := s)).add_const (t * Complex.I)).const_mul (2 * Real.pi : ℂ)).neg
      exact HasDerivAt.congr_deriv this (by simp)
    have h5 := h4.cexp
    refine (h5.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    · rw [expPolar]; push_cast; ring_nf
    · change expPolar (u, t) = _
      rw [expPolar]; congr 1; push_cast; ring
  have h6 := (hπ.hasMFDerivAt.comp (expPolar (s, t)) h2).comp s h3.hasFDerivAt.hasMFDerivAt
  refine h6.congr_mfderiv ?_
  ext
  change tm X X' π (X.polar (N.φ q) (s, t)) (X.vec (N.φ q) (X.polar (N.φ q) (s, t)) ((1 : ℝ) • (-2 * Real.pi * expPolar (s, t)))) =
    (1 : ℝ) • tm X X' π (X.polar (N.φ q) (s, t)) (X.vec (N.φ q) (X.polar (N.φ q) (s, t)) (-2 * Real.pi * N.φ q (X.polar (N.φ q) (s, t))))
  rw [one_smul, one_smul, show N.φ q (X.polar (N.φ q) (s, t)) = expPolar (s, t) from (N.φ q).right_inv h1]

end Necks

/-! ## 3. The glued surface -/

variable {X' : NodedSurface}

variable (κ : AlmostComplexStructure E2 X.S) (W' : EndSystem X') (π : X.S → X'.S) (a : I → ℂ) in
/-- **`X'` is the surface obtained from `(X, κ)` by gluing the necks with `a_i ≠ 0`**: `(s, t)` on one side and `(R_i - s, ϑ_i - t)` on the other side are identified for `0 < s < R_i`; the points
of `W'` are the other points of `W`, with the same weights. The structure `κ` is `j` near the points of `W` and on the discs. -/
structure Necks.NeckGluing : Prop where
  cover : NodedSurface.IsHolCover (X := X.withJ κ) (X' := X') π (N.below a fun i => glLength (a i))
  glue : ∀ i, a i ≠ 0 → ∀ b, ∀ s t : ℝ, 0 < s → s < glLength (a i) →
    π (X.polar (N.φ (i, b)) (s, t)) = π (X.polar (N.φ (i, !b)) (glLength (a i) - s, glTwist (a i) - t))
  inj : ∀ y ∈ N.below a (fun i => glLength (a i)), ∀ y' ∈ N.below a (fun i => glLength (a i)), π y = π y' → y = y' ∨
    ∃ i, a i ≠ 0 ∧ ∃ b, ∃ s t : ℝ, 0 < s ∧ s < glLength (a i) ∧ y = X.polar (N.φ (i, b)) (s, t) ∧ y' = X.polar (N.φ (i, !b)) (glLength (a i) - s, glTwist (a i) - t)
  pts : ∀ y ∈ N.below a (fun i => glLength (a i)), π y ∈ W'.pts ↔ y ∈ W.pts
  weight : ∀ y ∈ N.below a (fun i => glLength (a i)), y ∈ W.pts → ∀ m, W'.w m (π y) = W.w m y
  near : ∀ x ∈ W.pts, ∀ᶠ z in 𝓝 x, κ.J z = X.j.J z
  disc : ∀ i, a i ≠ 0 → ∀ b, ∀ z ∈ N.disc (i, b), κ.J z = X.j.J z

lemma ten_lt {a : I → ℂ} (ha : a ∈ polydisc I) {i : I} (hi : a i ≠ 0) : 10 < glLength (a i) := by
  have := lt_half_glLength (N := 5) hi ((ha i).trans_le (quarter_le_stepRad (by norm_num)))
  linarith

/-- The value on `v` from the value on `∂_s`. -/
lemma eq_ds {φ : OpenPartialHomeomorph X.S ℂ} {x y : X.S} (hφ : X.IsHolChart φ x) (hy : y ∈ φ.source) (h0 : φ y ≠ 0) (v : E2) :
    v = (EndBundle.lam φ y v).re • X.ds φ y + (EndBundle.lam φ y v).im • X.j.J y (X.ds φ y) := by
  have h1 : (-2 * Real.pi * φ y : ℂ) ≠ 0 := mul_ne_zero (by simp [Real.pi_ne_zero]) h0
  have h2 : v = X.vec φ y (EndBundle.lam φ y v * (-2 * Real.pi * φ y)) := by
    conv_lhs => rw [← hφ.vec_dφ hy v]
    congr 1
    simp only [EndBundle.lam, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
    field_simp
  rw [NodedSurface.ds, hφ.J_vec hy, ← map_smul, ← map_smul, ← map_add]
  refine h2.trans (congrArg _ ?_)
  conv_lhs => rw [← Complex.re_add_im (EndBundle.lam φ y v)]
  rw [Complex.real_smul, Complex.real_smul]; ring

/-- Two anti-linear maps with the same value on `∂_s` are equal. -/
lemma anti_ext {φ : OpenPartialHomeomorph X.S ℂ} {x y : X.S} (hφ : X.IsHolChart φ x) (hy : y ∈ φ.source) (h0 : φ y ≠ 0) {T T' : E2 →L[ℝ] F}
    (hT : ∀ v, T (X.j.J y v) = -J₀ (T v)) (hT' : ∀ v, T' (X.j.J y v) = -J₀ (T' v)) (h : T (X.ds φ y) = T' (X.ds φ y)) : T = T' := by
  ext1 v
  rw [eq_ds hφ hy h0 v, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hT, hT', h]

/-- The points with `s < R/2 + 1`. -/
abbrev Necks.mid (N : W.Necks I) (a : I → ℂ) : Set X.S := N.below a fun i => glLength (a i) / 2 + 1

namespace Necks.NeckGluing

variable {N} {κ : AlmostComplexStructure E2 X.S} {W' : EndSystem X'} {π : X.S → X'.S} {a : I → ℂ} (G : N.NeckGluing κ W' π a) (ha : a ∈ polydisc I)
include G ha

omit G in
lemma len_pos : ∀ i, a i ≠ 0 → 0 ≤ glLength (a i) := fun i hi => by linarith [ten_lt ha hi]

omit G in
lemma mid_pos : ∀ i, a i ≠ 0 → 0 ≤ glLength (a i) / 2 + 1 := fun i hi => by linarith [ten_lt ha hi]

omit G in
lemma mid_subset : N.mid a ⊆ N.below a fun i => glLength (a i) := Necks.below_mono fun i hi => by linarith [ten_lt ha hi]

/-- The points with `s < R/2 + 1` suffice for the glued surface. -/
theorem cover_mid : NodedSurface.IsHolCover (X := X.withJ κ) (X' := X') π (N.mid a :) := by
  refine G.cover.mono (mid_subset ha) (Necks.isOpen_below (mid_pos ha)) fun ζ => ?_
  obtain ⟨y, hy, rfl⟩ := G.cover.surj ζ
  by_cases hy1 : y ∈ N.mid a
  · exact ⟨y, hy1, rfl⟩
  rcases Necks.below_cases (len_pos ha) hy with h | ⟨i, b, ⟨s, t⟩, hi, h0, h1, rfl⟩
  · refine absurd (fun i hi b hb => h ?_) hy1
    have hb' := image_mono (closedBall_subset_closedBall (Necks.exp_le_one (mid_pos ha i hi))) hb
    exact mem_iUnion₂.2 ⟨i, hi, by cases b; exacts [Or.inr hb', Or.inl hb']⟩
  · have h2 : glLength (a i) / 2 + 1 ≤ s := not_lt.1 (fun h => hy1 ((Necks.polar_mem_below hi b h0 (mid_pos ha)).2 h))
    have h3 := ten_lt ha hi
    dsimp only at h0 h1 h2
    exact ⟨_, (Necks.polar_mem_below hi (!b) (p := (glLength (a i) - s, glTwist (a i) - t)) (by dsimp only; linarith) (mid_pos ha)).2 (by dsimp only; linarith),
      (G.glue i hi b s t (by linarith) h1).symm⟩

/-- **The vectors `∂_s` on the two sides of a neck** are opposite on the glued surface. -/
theorem tm_ds {i : I} (hi : a i ≠ 0) (b : Bool) {s t : ℝ} (h0 : 0 < s) (h1 : s < glLength (a i)) :
    tm X X' π (X.polar (N.φ (i, !b)) (glLength (a i) - s, glTwist (a i) - t)) (X.ds (N.φ (i, !b)) (X.polar (N.φ (i, !b)) (glLength (a i) - s, glTwist (a i) - t))) =
      -tm X X' π (X.polar (N.φ (i, b)) (s, t)) (X.ds (N.φ (i, b)) (X.polar (N.φ (i, b)) (s, t))) := by
  have h2 := Necks.hasMFDerivAt_polar (N := N) (X' := X') (π := π) (i, b) (t := t) h0.le
    (G.cover.diff _ ((Necks.polar_mem_below hi b (p := (s, t)) h0.le (len_pos ha)).2 h1))
  have h3 := Necks.hasMFDerivAt_polar (N := N) (X' := X') (π := π) (i, !b) (t := glTwist (a i) - t) (sub_pos.2 h1).le
    (G.cover.diff _ ((Necks.polar_mem_below hi (!b) (p := (glLength (a i) - s, glTwist (a i) - t)) (sub_pos.2 h1).le (len_pos ha)).2 (by dsimp only; linarith)))
  have h4 := h3.comp s ((hasDerivAt_id s).const_sub (glLength (a i))).hasFDerivAt.hasMFDerivAt
  have h5 := h4.congr_of_eventuallyEq (f₁ := fun u => π (X.polar (N.φ (i, b)) (u, t))) (by
    filter_upwards [lt_mem_nhds h0, gt_mem_nhds h1] with u hu hu'
    exact G.glue i hi b u t hu hu')
  have h6 := congrArg (fun T : ℝ →L[ℝ] E2 => T 1) (hasMFDerivAt_unique h2 h5)
  have h7 : tm X X' π (X.polar (N.φ (i, b)) (s, t)) (X.ds (N.φ (i, b)) (X.polar (N.φ (i, b)) (s, t))) =
      -tm X X' π (X.polar (N.φ (i, !b)) (glLength (a i) - s, glTwist (a i) - t)) (X.ds (N.φ (i, !b)) (X.polar (N.φ (i, !b)) (glLength (a i) - s, glTwist (a i) - t))) := by
    have h8 := (one_smul ℝ _).symm.trans h6
    refine h8.trans (Eq.trans (b := ((1 : ℝ) • (-1 : ℝ)) • _) rfl ?_)
    rw [one_smul, neg_one_smul]
  rw [h7, neg_neg]

/-! ## 4. The forms on the glued surface -/

variable (hi : ∀ y, Injective (shiftJ X.j κ y))

local notation "BJ" => EndBundle.const W J₀ hJ
local notation "BJ'" => EndBundle.const W' J₀ hJ

omit G ha in
lemma polar_src (q : I × Bool) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : X.polar (N.φ q) p ∈ (N.φ q).source ∧ N.φ q (X.polar (N.φ q) p) ≠ 0 := by
  refine ⟨(N.φ q).map_target ((N.disk q).target ?_), by rw [N.chart_polar q hp]; exact expPolar_ne_zero _⟩
  rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar, Real.exp_le_one_iff]; nlinarith [Real.pi_pos]

omit ha in
/-- On the discs of the glued necks `χ = id`. -/
lemma shift_polar {i : I} (hi : a i ≠ 0) (b : Bool) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (v : E2) : shiftJ X.j κ (X.polar (N.φ (i, b)) p) v = v :=
  shiftJ_eq_id (G.disc i hi b _ (polar_mem_disc _ hp)) v

variable (N) in
omit G ha in
/-- **The hat gluing**: `η` is the form on the glued surface with `π^* η = ⊕̂_a(ξ) ∘ χ`, where `⊕̂_a(ξ)` is written as `ρ_a ξ` at the points with `s < R/2 + 1`. -/
def IsHatGlue (κ : AlmostComplexStructure E2 X.S) (π : X.S → X'.S) (a : I → ℂ) {m : ℕ} (ξ : ((BJ).sp 2 le_rfl) m) (η : X'.S → E2 →L[ℝ] F) : Prop :=
  ∀ y ∈ N.mid a, ∀ v, η (π y) (tm X X' π y v) = (BJ).ev le_rfl m y (N.hatOp BJ le_rfl e hβ a m ξ) (shiftJ X.j κ y v)

include hi

omit hi in
/-- The hat gluing is unique. -/
theorem IsHatGlue.unique {m : ℕ} {ξ : ((BJ).sp 2 le_rfl) m} {η η' : X'.S → E2 →L[ℝ] F} (h : IsHatGlue N hJ e hβ κ π a ξ η) (h' : IsHatGlue N hJ e hβ κ π a ξ η') : η = η' := by
  funext ζ
  obtain ⟨y, hy, rfl⟩ := (G.cover_mid ha).surj ζ
  ext1 v
  obtain ⟨u, rfl⟩ := ((G.cover_mid ha).tm_bijective hy).2 v
  exact (h y hy u).trans (h' y hy u).symm

omit hi in
/-- The values on the necks: `⊕̂_a(ξ)(∂_s)`, for `0 < s < R`. -/
theorem IsHatGlue.neck {m : ℕ} {ξ : ((BJ).sp 2 le_rfl) m} {η : X'.S → E2 →L[ℝ] F} (h : IsHatGlue N hJ e hβ κ π a ξ η) {i : I} (h0 : a i ≠ 0) (b : Bool) {s t : ℝ} (hs : 0 < s)
    (hs' : s < glLength (a i)) : η (π (X.polar (N.φ (i, b)) (s, t))) (tm X X' π (X.polar (N.φ (i, b)) (s, t)) (X.ds (N.φ (i, b)) (X.polar (N.φ (i, b)) (s, t)))) =
      N.hatPlus β a i b (fun y => (BJ).ev le_rfl m y ξ) s t := by
  have key : ∀ b (s t : ℝ), 0 < s → s < glLength (a i) → s < glLength (a i) / 2 + 1 →
      η (π (X.polar (N.φ (i, b)) (s, t))) (tm X X' π (X.polar (N.φ (i, b)) (s, t)) (X.ds (N.φ (i, b)) (X.polar (N.φ (i, b)) (s, t)))) =
        N.hatPlus β a i b (fun y => (BJ).ev le_rfl m y ξ) s t := fun b s t hs hs' h1 => by
    rw [h _ ((Necks.polar_mem_below h0 b (p := (s, t)) hs.le (mid_pos ha)).2 h1), G.shift_polar h0 b (p := (s, t)) hs.le]
    refine ((N.hat_neck_level hJ e hβ ha h0 b ξ (t := t) hs.le).1 hs'.le).trans ?_
    rw [hβ.one_of_le _ (by linarith), one_smul]
  by_cases h1 : s < glLength (a i) / 2 + 1
  · exact key b s t hs hs' h1
  · have h2 := key (!b) (glLength (a i) - s) (glTwist (a i) - t) (by linarith) (by linarith) (by linarith)
    rw [G.tm_ds ha h0 b hs hs', ← G.glue i h0 b s t hs hs', map_neg, N.hatPlus_rev] at h2
    exact neg_injective h2

omit hi in
/-- **The hat gluing exists**, and is a form on the glued surface of the same class. -/
theorem exists_isHatGlue {m : ℕ} (ξ : ((BJ).sp 2 le_rfl) m) : ∃ η ∈ (BJ').forms 2 m, IsHatGlue N hJ e hβ κ π a ξ η := by
  set ξ₁ : X.S → E2 →L[ℝ] F := fun y => (BJ).ev le_rfl m y (N.hatOp BJ le_rfl e hβ a m ξ) with hξ₁
  have h1 : ξ₁ ∈ (BJ).forms 2 m := EndBundle.ev_mem_forms _ _
  have h2 := shift_forms hJ G.near h1
  have hc := G.cover_mid ha
  obtain ⟨η, hη⟩ := hc.exists_push (ξ := fun y => ξ₁ y ∘L shiftJ X.j κ y) (by
    intro (y : X.S) hy (y' : X.S) hy' hyy v v' hv
    rcases G.inj y (mid_subset ha hy) y' (mid_subset ha hy') hyy with rfl | ⟨i, h0, b, s, t, hs, hs', rfl, rfl⟩
    · rw [(hc.tm_bijective hy).1 hv]
    have h3 : 0 < glLength (a i) - s := sub_pos.2 hs'
    have h4 : s < glLength (a i) / 2 + 1 := (Necks.polar_mem_below h0 b (p := (s, t)) hs.le (mid_pos ha)).1 hy
    have h5 : glLength (a i) - s < glLength (a i) / 2 + 1 := (Necks.polar_mem_below h0 (!b) (p := (glLength (a i) - s, glTwist (a i) - t)) h3.le (mid_pos ha)).1 hy'
    have h6 : ξ₁ (X.polar (N.φ (i, !b)) (glLength (a i) - s, glTwist (a i) - t)) (X.ds (N.φ (i, !b)) (X.polar (N.φ (i, !b)) (glLength (a i) - s, glTwist (a i) - t))) =
        -ξ₁ (X.polar (N.φ (i, b)) (s, t)) (X.ds (N.φ (i, b)) (X.polar (N.φ (i, b)) (s, t))) := by
      refine ((N.hat_neck_level hJ e hβ ha h0 (!b) ξ (t := glTwist (a i) - t) h3.le).1 (by linarith)).trans ?_
      refine Eq.trans ?_ (congrArg Neg.neg ((N.hat_neck_level hJ e hβ ha h0 b ξ (t := t) hs.le).1 hs'.le)).symm
      rw [hβ.one_of_le _ (by linarith), hβ.one_of_le _ (by linarith), one_smul, one_smul, N.hatPlus_rev]
    change ξ₁ _ (shiftJ X.j κ _ v) = ξ₁ _ (shiftJ X.j κ _ v')
    rw [G.shift_polar h0 b (p := (s, t)) hs.le, G.shift_polar h0 (!b) (p := (glLength (a i) - s, glTwist (a i) - t)) h3.le]
    obtain ⟨p1, p2⟩ := polar_src (N := N) (i, b) (p := (s, t)) hs.le
    obtain ⟨p3, p4⟩ := polar_src (N := N) (i, !b) (p := (glLength (a i) - s, glTwist (a i) - t)) h3.le
    have n1 : X.polar (N.φ (i, b)) (s, t) ∉ W.pts := (N.disk (i, b)).polar_notMem (p := (s, t)) hs.le
    have n2 : X.polar (N.φ (i, !b)) (glLength (a i) - s, glTwist (a i) - t) ∉ W.pts := (N.disk (i, !b)).polar_notMem (p := (glLength (a i) - s, glTwist (a i) - t)) h3.le
    have e1 := G.cover.holo _ (mid_subset ha hy)
    have e2 := G.cover.holo _ (mid_subset ha hy')
    have k1 := G.disc i h0 b _ (polar_mem_disc _ (z := (s, t)) hs.le)
    have k2 := G.disc i h0 (!b) _ (polar_mem_disc _ (z := (glLength (a i) - s, glTwist (a i) - t)) h3.le)
    have e3 := G.tm_ds ha h0 b (t := t) hs hs'
    set y := X.polar (N.φ (i, b)) (s, t)
    set y' := X.polar (N.φ (i, !b)) (glLength (a i) - s, glTwist (a i) - t)
    set u := X.ds (N.φ (i, b)) y
    set u' := X.ds (N.φ (i, !b)) y'
    set c := EndBundle.lam (N.φ (i, b)) y v
    have e4 : v = c.re • u + c.im • X.j.J y u := eq_ds (N.disk (i, b)).hol p1 p2 v
    have e5 : tm X X' π y (X.j.J y u) = X'.j.J (π y) (tm X X' π y u) := by rw [← k1]; exact e1 u
    have e6 : tm X X' π y' (X.j.J y' u') = -X'.j.J (π y) (tm X X' π y u) := by
      rw [← k2, hyy]
      exact (e2 u').trans ((congrArg (X'.j.J (π y')) e3).trans (map_neg _ _))
    have e7 : v' = -(c.re • u' + c.im • X.j.J y' u') := by
      refine (hc.tm_bijective hy').1 ?_
      change tm X X' π y' v' = tm X X' π y' _
      refine Eq.trans hv.symm ?_
      change tm X X' π y v = _
      rw [e4, map_add, map_smul, map_smul, e5, map_neg, map_add, map_smul, map_smul, e6, e3]
      module
    have e8 : ξ₁ y (X.j.J y u) = -J₀ (ξ₁ y u) := h1.1.anti y n1 u
    have e9 : ξ₁ y' (X.j.J y' u') = -J₀ (ξ₁ y' u') := h1.1.anti y' n2 u'
    rw [e7, e4, map_add, map_smul, map_smul, e8, map_neg, map_add, map_smul, map_smul, e9, h6, map_neg]
    module)
  refine ⟨η, hc.push_forms (W := W.withJ κ) hJ (fun y hy => G.pts y (mid_subset ha hy)) (fun y hy hyp => G.weight y (mid_subset ha hy) hyp m) h2 hη fun ζ hζ => ?_, hη⟩
  obtain ⟨y, hy, rfl⟩ := hc.surj ζ
  have hyp : y ∈ W.pts := (G.pts y (mid_subset ha hy)).1 hζ
  ext1 v
  obtain ⟨u, rfl⟩ := (hc.tm_bijective hy).2 v
  refine (hη y hy u).trans ?_
  change ξ₁ y _ = _
  rw [h1.1.zero y hyp]; rfl

/-- The hat gluing is zero only for `ρ_a ξ = 0`. -/
theorem IsHatGlue.eq_zero {m : ℕ} {ξ : ((BJ).sp 2 le_rfl) m} (h : IsHatGlue N hJ e hβ κ π a ξ 0) : N.hatOp BJ le_rfl e hβ a m ξ = 0 := by
  have h1 := EndBundle.ev_mem_forms (BJ) (N.hatOp BJ le_rfl e hβ a m ξ)
  have key : ∀ y ∈ N.mid a, (BJ).ev le_rfl m y (N.hatOp BJ le_rfl e hβ a m ξ) = 0 := fun y hy => by
    ext1 v
    obtain ⟨u, rfl⟩ := (LinearMap.injective_iff_surjective (f := (shiftJ X.j κ y : E2 →ₗ[ℝ] E2))).1 (hi y) v
    exact (h y hy u).symm
  refine EndSystem.ev_ext hJ fun y hyp => Eq.trans ?_ (map_zero _).symm
  by_cases hy : y ∈ N.mid a
  · exact key y hy
  obtain ⟨i, h0, b, hb⟩ := Necks.of_notMem_below hy
  have hb' := image_mono (closedBall_subset_closedBall (Necks.exp_le_one (mid_pos ha i h0))) hb
  obtain ⟨⟨s, t⟩, hs, rfl⟩ := N.exists_polar hb' (by rintro rfl; exact hyp (N.mem _))
  have h2 : glLength (a i) / 2 + 1 ≤ s := by
    by_contra hcon
    exact (Necks.polar_mem_below h0 b hs (mid_pos ha)).2 (not_le.1 hcon) i h0 b hb
  dsimp only at hs
  have h3 := ten_lt ha h0
  obtain ⟨p1, p2⟩ := polar_src (N := N) (i, b) (p := (s, t)) hs
  refine anti_ext (J₀ := J₀) (N.disk (i, b)).hol p1 p2 (h1.1.anti _ hyp) (fun v => by simp) ?_
  change N.neckVal (i, b) (fun y => (BJ).ev le_rfl m y (N.hatOp BJ le_rfl e hβ a m ξ)) (s, t) = 0
  by_cases h4 : s < glLength (a i)
  · have h5 := (N.hat_neck_level hJ e hβ ha h0 (!b) ξ (s := glLength (a i) - s) (t := glTwist (a i) - t) (by linarith)).1 (by linarith)
    rw [Necks.neckVal, key _ ((Necks.polar_mem_below h0 (!b) (p := (glLength (a i) - s, glTwist (a i) - t)) (by dsimp only; linarith) (mid_pos ha)).2 (by dsimp only; linarith)),
      hβ.one_of_le _ (by linarith), one_smul, N.hatPlus_rev] at h5
    rw [(N.hat_neck_level hJ e hβ ha h0 b ξ (t := t) hs).1 h4.le, neg_eq_zero.1 h5.symm, smul_zero]
  · exact (N.hat_neck_level hJ e hβ ha h0 b ξ (t := t) hs).2 (by linarith)

/-- **Every form on the glued surface is a hat gluing.** -/
theorem exists_isHatGlue_eq {m : ℕ} {η : X'.S → E2 →L[ℝ] F} (hη : η ∈ (BJ').forms 2 m) : ∃ ξ : ((BJ).sp 2 le_rfl) m, IsHatGlue N hJ e hβ κ π a ξ η := by
  classical
  let D : Set X.S := N.below a fun i => glLength (a i)
  let cut : I × Bool → X.S → ℝ := fun q => surfCut (farCut (glLength (a q.1) / 2 + 1)) (N.φ q)
  let bb : X.S → ℝ := fun y => 1 - ∑ q : {q : I × Bool // a q.1 ≠ 0}, cut q.1 y
  have hcut : ∀ q : {q : I × Bool // a q.1 ≠ 0}, W.IsCut (N.pt q.1) (farCut (glLength (a q.1.1) / 2 + 1)) := fun q => isCut_farCut (N.mem _) (mid_pos ha _ q.2)
  have hbb : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ bb := contMDiff_const.sub (ContMDiff.sum fun q _ => contMDiff_surfCut (N.disk q.1) (hcut q))
  have b1 : ∀ y ∉ N.active a, bb y = 1 := fun y hy => by
    change 1 - _ = _
    rw [Finset.sum_eq_zero, sub_zero]
    exact fun q _ => surfCut_eq_zero (hcut q) fun h => hy (mem_iUnion₂.2 ⟨q.1.1, q.2, by obtain ⟨⟨i, b⟩, h0⟩ := q; cases b; exacts [Or.inr h, Or.inl h]⟩)
  have b2 : ∀ i, a i ≠ 0 → ∀ b, ∀ p : ℝ × ℝ, 0 ≤ p.1 → bb (X.polar (N.φ (i, b)) p) = 1 - Real.smoothTransition (p.1 - (glLength (a i) / 2 + 1)) := fun i h0 b p hp => by
    change 1 - _ = _
    rw [Finset.sum_eq_single_of_mem ⟨(i, b), h0⟩ (Finset.mem_univ _)]
    · change 1 - surfCut _ _ _ = _
      rw [surfCut, if_pos (polar_src (i, b) hp).1, N.chart_polar _ hp, farCut_expPolar]
    · exact fun q _ hq => surfCut_eq_zero (hcut q) fun h => Set.disjoint_left.1 (N.disj q.1 (i, b) fun h' => hq (Subtype.ext h')) h (polar_mem_disc _ hp)
  have b3 : ∀ y ∈ N.mid a, bb y = 1 := fun y hy => by
    rcases Necks.below_cases (mid_pos ha) hy with h | ⟨i, b, p, h0, hp, hp', rfl⟩
    · exact b1 y h
    · rw [b2 i h0 b p hp, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  let ξ' : X.S → E2 →L[ℝ] F := fun y => if y ∈ D ∧ y ∉ W.pts then bb y • (η (π y) ∘L tm X X' π y) else 0
  have hξ' : ξ' ∈ (EndBundle.const (W.withJ κ) J₀ hJ).forms 2 m := by
    refine G.cover.pull_forms (W := W.withJ κ) hJ G.pts (fun y hy hyp => G.weight y hy hyp m) hη (b := bb) (fun y _ => hbb y) (fun (x : X.S) hx hxD => ?_)
      (fun y hy hyp v => ?_) (fun y hyp => ?_) fun (y : X.S) hy => ?_
    · have h1 : x ∉ N.active a := fun h => by
        obtain ⟨i, h0, h1⟩ := mem_iUnion₂.1 h
        obtain ⟨b, hb⟩ : ∃ b, x ∈ N.disc (i, b) := h1.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
        rcases Necks.below_cases (len_pos ha) hxD with h2 | ⟨i, b, p, h0, hp, hp', rfl⟩
        · exact h2 h
        · exact (N.disk (i, b)).polar_notMem hp hx
      have h2 : IsClosed (N.active a) := by
        refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => (isClosed_diskImage (N.disk _)).union (isClosed_diskImage (N.disk _))
      filter_upwards [h2.isOpen_compl.mem_nhds h1] with z hz using b1 z hz
    · change (if _ then _ else _ : E2 →L[ℝ] F) v = _
      rw [if_pos ⟨hy, hyp⟩]; rfl
    · exact if_neg fun h => h.2 hyp
    · obtain ⟨i, h0, b, z, hz, rfl⟩ := Necks.of_notMem_below hy
      have h3 := ten_lt ha h0
      have h4 : (N.φ (i, b)).symm z ∈ (N.φ (i, b)).source := (N.φ (i, b)).map_target ((N.disk (i, b)).target (closedBall_subset_closedBall (Necks.exp_le_one (len_pos ha i h0)) hz))
      have h5 : N.φ (i, b) ((N.φ (i, b)).symm z) = z := (N.φ (i, b)).right_inv ((N.disk (i, b)).target (closedBall_subset_closedBall (Necks.exp_le_one (len_pos ha i h0)) hz))
      have h6 : N.φ (i, b) ⁻¹' ball 0 (Real.exp (-2 * Real.pi * (glLength (a i) / 2 + 2))) ∈ 𝓝 ((N.φ (i, b)).symm z) := by
        refine ((N.φ (i, b)).continuousAt h4).preimage_mem_nhds (isOpen_ball.mem_nhds ?_)
        rw [h5]
        exact mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt (Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])))
      filter_upwards [h6, (N.φ (i, b)).open_source.mem_nhds h4] with z' hz1 hz2
      by_cases hzp : z' ∈ W.pts
      · exact if_neg fun h => h.2 hzp
      have hz3 := mem_ball_zero_iff.1 hz1
      obtain ⟨p, hp, rfl⟩ := N.exists_polar (q := (i, b)) (y := z') ⟨_, mem_closedBall_zero_iff.2 (hz3.le.trans (Necks.exp_le_one (by linarith))), (N.φ (i, b)).left_inv hz2⟩
        (by rintro rfl; exact hzp (N.mem _))
      rw [N.chart_polar _ hp, GWMemoir.norm_expPolar, Real.exp_lt_exp] at hz3
      have h7 : glLength (a i) / 2 + 2 ≤ p.1 := by nlinarith [Real.pi_pos]
      change (if _ then _ else _ : E2 →L[ℝ] F) = _
      split_ifs
      · rw [b2 i h0 b p hp, Real.smoothTransition.one_of_one_le (by linarith), sub_self, zero_smul]
      · rfl
  obtain ⟨ξ₀, h1, h2⟩ := exists_shift_forms hJ G.near hi hξ'
  obtain ⟨ξ, hξ⟩ := (BJ).exists_form (hℓ := le_rfl) h1
  have h3 : ∀ y v, (BJ).ev le_rfl m y ξ (shiftJ X.j κ y v) = ξ' y v := fun y v => by rw [hξ]; exact DFunLike.congr_fun (congrFun h2 y) v
  have h4 : ∀ y ∈ N.mid a, ∀ v, ξ' y v = η (π y) (tm X X' π y v) := fun y hy v => by
    change (if _ then _ else _ : E2 →L[ℝ] F) v = _
    by_cases hyp : y ∈ W.pts
    · rw [if_neg fun h => h.2 hyp, hη.1.zero _ ((G.pts y (mid_subset ha hy)).2 hyp)]; rfl
    · rw [if_pos ⟨mid_subset ha hy, hyp⟩, b3 y hy, one_smul]; rfl
  have hh := EndBundle.ev_mem_forms (BJ) (N.hatOp BJ le_rfl e hβ a m ξ)
  refine ⟨ξ, fun y hy v => ?_⟩
  rcases Necks.below_cases (mid_pos ha) hy with h | ⟨i, b, ⟨s, t⟩, h0, hs, hs', rfl⟩
  · rw [N.hatOp_off _ _ _ _ a m ξ h, h3, h4 y hy]
  dsimp only at hs hs'
  have hR := ten_lt ha h0
  have hsR : s < glLength (a i) := by linarith
  set y := X.polar (N.φ (i, b)) (s, t) with hyd
  have hyp : y ∉ W.pts := (N.disk (i, b)).polar_notMem (p := (s, t)) hs
  obtain ⟨p1, p2⟩ := polar_src (N := N) (i, b) (p := (s, t)) hs
  have val : ∀ b (s t : ℝ), 0 ≤ s → s < glLength (a i) / 2 + 1 → N.neckVal (i, b) (fun y => (BJ).ev le_rfl m y ξ) (s, t) =
      η (π (X.polar (N.φ (i, b)) (s, t))) (tm X X' π (X.polar (N.φ (i, b)) (s, t)) (X.ds (N.φ (i, b)) (X.polar (N.φ (i, b)) (s, t)))) := fun b s t hs hs' => by
    have h5 := h3 (X.polar (N.φ (i, b)) (s, t)) (X.ds (N.φ (i, b)) (X.polar (N.φ (i, b)) (s, t)))
    rw [G.shift_polar h0 b (p := (s, t)) hs, h4 _ ((Necks.polar_mem_below h0 b (p := (s, t)) hs (mid_pos ha)).2 hs')] at h5
    exact h5
  have hP : N.hatPlus β a i b (fun y => (BJ).ev le_rfl m y ξ) s t = η (π y) (tm X X' π y (X.ds (N.φ (i, b)) y)) := by
    rw [Necks.hatPlus, val b s t hs hs']
    by_cases h5 : s ≤ glLength (a i) / 2 - 1
    · rw [hβ.one_of_le _ (by linarith), hβ.zero_of_ge (by linarith), one_smul, zero_smul, sub_zero]
    · have h6 : 0 < s := by linarith
      rw [val (!b) _ _ (by linarith) (by linarith), G.tm_ds ha h0 b h6 hsR, ← G.glue i h0 b s t h6 hsR, map_neg, smul_neg, sub_neg_eq_add, ← add_smul, add_comm, hβ.symm, one_smul]
  have hT := anti_ext (J₀ := J₀) (T := η (π y) ∘L tm X X' π y) (T' := (BJ).ev le_rfl m y (N.hatOp BJ le_rfl e hβ a m ξ)) (N.disk (i, b)).hol p1 p2 (fun v => ?_) (hh.1.anti y hyp) ?_
  · rw [G.shift_polar h0 b (p := (s, t)) hs]
    exact DFunLike.congr_fun hT v
  · change η (π y) (tm X X' π y (X.j.J y v)) = _
    rw [← G.disc i h0 b y (polar_mem_disc _ (z := (s, t)) hs)]
    refine (congrArg (η (π y)) (G.cover.holo y (mid_subset ha hy) v)).trans ?_
    exact hη.1.anti _ (fun h => hyp ((G.pts y (mid_subset ha hy)).1 h)) _
  · refine Eq.trans hP.symm (((N.hat_neck_level hJ e hβ ha h0 b ξ (t := t) hs).1 hsR.le).trans ?_).symm
    rw [hβ.one_of_le _ (by linarith), one_smul]

omit G hi ha in
lemma mem_mid_of_notMem_active (ha : a ∈ polydisc I) {y : X.S} (h : y ∉ N.active a) : y ∈ N.mid a := fun i h0 b hb => h (mem_iUnion₂.2 ⟨i, h0, by
  have hb' := image_mono (closedBall_subset_closedBall (Necks.exp_le_one (mid_pos ha i h0))) hb
  cases b; exacts [Or.inr hb', Or.inl hb']⟩)

/-- **Projections.** Let `Q_ζ` be linear maps of `F` which commute with `J₀`. For `ρ_a ξ = ξ` the values of the hat gluing satisfy `Q η = η` if and only if the values of `ξ` satisfy
`Q ξ = ξ` at the points which are used for the glued surface. -/
theorem IsHatGlue.proj_iff {m : ℕ} {ξ : ((BJ).sp 2 le_rfl) m} {η : X'.S → E2 →L[ℝ] F} (h : IsHatGlue N hJ e hβ κ π a ξ η) (hξ : N.hatOp BJ le_rfl e hβ a m ξ = ξ)
    {P : X'.S → F →L[ℝ] F} (hP : ∀ ζ v, P ζ (J₀ v) = J₀ (P ζ v)) :
    (∀ ζ ∉ W'.pts, ∀ v, P ζ (η ζ v) = η ζ v) ↔ ∀ y ∉ W.pts, y ∈ N.kept a → ∀ v, P (π y) ((BJ).ev le_rfl m y ξ v) = (BJ).ev le_rfl m y ξ v := by
  have h1 := EndBundle.ev_mem_forms (BJ) ξ
  have hG := h
  rw [IsHatGlue, hξ] at h
  constructor
  · intro hQ y hyp hyk v
    by_cases hy : y ∈ N.mid a
    · obtain ⟨u, rfl⟩ := (LinearMap.injective_iff_surjective (f := (shiftJ X.j κ y : E2 →ₗ[ℝ] E2))).1 (hi y) v
      have h2 := hQ (π y) (fun hp => hyp ((G.pts y (mid_subset ha hy)).1 hp)) (tm X X' π y u)
      rw [h y hy u] at h2
      exact h2
    · have hya : y ∈ N.active a := by
        by_contra hcon
        exact hy (mem_mid_of_notMem_active ha hcon)
      obtain ⟨i, h0, h3⟩ := mem_iUnion₂.1 hya
      obtain ⟨b, hb⟩ : ∃ b, y ∈ N.disc (i, b) := h3.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
      obtain ⟨⟨s, t⟩, hs, rfl⟩ := N.exists_polar hb (by rintro rfl; exact hyp (N.mem _))
      have h4 : s < glLength (a i) / 2 + 3 := hyk i h0 b (s, t) hs rfl
      have h5 : ¬ s < glLength (a i) / 2 + 1 := fun h => hy ((Necks.polar_mem_below h0 b (p := (s, t)) hs (mid_pos ha)).2 h)
      have hR := ten_lt ha h0
      have hs' : s < glLength (a i) := by linarith
      have hs0 : 0 < s := by linarith
      obtain ⟨p1, p2⟩ := polar_src (N := N) (i, b) (p := (s, t)) hs
      have h6 : (BJ).ev le_rfl m (X.polar (N.φ (i, b)) (s, t)) ξ (X.ds (N.φ (i, b)) (X.polar (N.φ (i, b)) (s, t))) = β (s - glLength (a i) / 2 - 2) •
          η (π (X.polar (N.φ (i, b)) (s, t))) (tm X X' π (X.polar (N.φ (i, b)) (s, t)) (X.ds (N.φ (i, b)) (X.polar (N.φ (i, b)) (s, t)))) := by
        rw [IsHatGlue.neck hJ e hβ G ha hG h0 b hs0 hs']
        have h7 := (N.hat_neck_level hJ e hβ ha h0 b ξ (t := t) hs).1 hs'.le
        rw [hξ] at h7
        exact h7
      have h8 := anti_ext (J₀ := J₀) (T := P (π (X.polar (N.φ (i, b)) (s, t))) ∘L (BJ).ev le_rfl m (X.polar (N.φ (i, b)) (s, t)) ξ) (T' := (BJ).ev le_rfl m (X.polar (N.φ (i, b)) (s, t)) ξ)
        (N.disk (i, b)).hol p1 p2 (fun v => ?_) (h1.1.anti _ hyp) ?_
      · exact DFunLike.congr_fun h8 v
      · have h9 : (BJ).ev le_rfl m (X.polar (N.φ (i, b)) (s, t)) ξ (X.j.J (X.polar (N.φ (i, b)) (s, t)) v) = -J₀ ((BJ).ev le_rfl m (X.polar (N.φ (i, b)) (s, t)) ξ v) := h1.1.anti _ hyp v
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h9, map_neg, hP]
      · rw [ContinuousLinearMap.comp_apply, h6, map_smul, hQ _ fun hp => hyp ((G.pts _ ((Necks.polar_mem_below h0 b (p := (s, t)) hs (len_pos ha)).2 hs')).1 hp)]
  · intro hQ ζ hζ v
    obtain ⟨y, hy, rfl⟩ := (G.cover_mid ha).surj ζ
    obtain ⟨u, rfl⟩ := ((G.cover_mid ha).tm_bijective hy).2 v
    have h2 := h y hy u
    refine (congrArg (P (π y)) h2).trans (Eq.trans ?_ h2.symm)
    refine hQ y (fun hp => hζ ((G.pts y (mid_subset ha hy)).2 hp)) (fun i h0 b p hp hyp => ?_) _
    have h3 := (Necks.polar_mem_below h0 b hp (mid_pos ha)).1 (hyp ▸ hy)
    linarith

/-- **The hat gluing as a linear map** `ξ ↦ ⊕̂_a(ξ) ∘ χ` to the forms on the glued surface, on every level. -/
def hatGlue (m : ℕ) : ((BJ).sp 2 le_rfl) m →ₗ[ℝ] (BJ').forms 2 m where
  toFun ξ := ⟨(G.exists_isHatGlue hJ e hβ ha ξ).choose, (G.exists_isHatGlue hJ e hβ ha ξ).choose_spec.1⟩
  map_add' ξ ξ' := by
    refine Subtype.ext (IsHatGlue.unique hJ e hβ G ha (G.exists_isHatGlue hJ e hβ ha (ξ + ξ')).choose_spec.2 fun y hy v => ?_)
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) ((G.exists_isHatGlue hJ e hβ ha ξ).choose_spec.2 y hy v) ((G.exists_isHatGlue hJ e hβ ha ξ').choose_spec.2 y hy v)
  map_smul' c ξ := by
    refine Subtype.ext (IsHatGlue.unique hJ e hβ G ha (G.exists_isHatGlue hJ e hβ ha (c • ξ)).choose_spec.2 fun y hy v => ?_)
    rw [map_smul, map_smul]
    exact congrArg (c • ·) ((G.exists_isHatGlue hJ e hβ ha ξ).choose_spec.2 y hy v)

omit hi in
theorem isHatGlue_hatGlue {m : ℕ} (ξ : ((BJ).sp 2 le_rfl) m) : IsHatGlue N hJ e hβ κ π a ξ (G.hatGlue hJ e hβ ha m ξ).1 := (G.exists_isHatGlue hJ e hβ ha ξ).choose_spec.2

/-- **`ξ ↦ ⊕̂_a(ξ) ∘ χ` is a linear isomorphism** from the forms of level `m` with `ρ_a ξ = ξ` to the forms of level `m` on the glued surface. -/
theorem bijective_hatGlue (m : ℕ) :
    Bijective ((G.hatGlue hJ e hβ ha m).domRestrict (LinearMap.eqLocus (N.hatOp BJ le_rfl e hβ a m : ((BJ).sp 2 le_rfl) m →ₗ[ℝ] ((BJ).sp 2 le_rfl) m) LinearMap.id)) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun ξ h => Subtype.ext ?_
    have h1 := G.isHatGlue_hatGlue hJ e hβ ha ξ.1
    rw [show (G.hatGlue hJ e hβ ha m ξ.1).1 = 0 from congrArg Subtype.val h] at h1
    exact (show N.hatOp BJ le_rfl e hβ a m ξ.1 = ξ.1 from ξ.2).symm.trans (IsHatGlue.eq_zero hJ e hβ G ha hi h1)
  · rintro ⟨η, hη⟩
    obtain ⟨ξ, hξ⟩ := G.exists_isHatGlue_eq hJ e hβ ha hi hη
    have h1 := N.hatOp_idem (B := BJ) le_rfl e hβ (fun _ _ _ => rfl) ha m ξ
    refine ⟨⟨N.hatOp BJ le_rfl e hβ a m ξ, h1⟩, Subtype.ext ?_⟩
    refine IsHatGlue.unique hJ e hβ G ha (G.isHatGlue_hatGlue hJ e hβ ha _) fun y hy v => ?_
    refine (hξ y hy v).trans ?_
    exact congrArg (fun ζ => (BJ).ev le_rfl m y ζ (shiftJ X.j κ y v)) h1.symm

end Necks.NeckGluing

end EndSystem

end SFT
