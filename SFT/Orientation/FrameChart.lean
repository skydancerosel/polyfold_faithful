import SFT.Orientation.CapShift
import SFT.Building.IndexSpliceSurface
import SFT.Building.IndexGlueOrbitChart

/-!
# A frame at a puncture in another holomorphic coordinate

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (the operators at the punctures depend on the asymptotic markers, not on the coordinates); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.

`Λ` is a frame of the bundle near a puncture `x`, in which the operator `∂̄ + A` has the form `∂_s + J₀ ∂_t + S(t)` in the coordinate `φ = e^{-2π(s+it)}`. Let `φ'` be another holomorphic coordinate at `x`, `φ ∘ φ'⁻¹(w) = w e^{-2π g(w)}`, `z = g(0)`.

* `end_of_smooth_vec`: smooth functions of `(t, e^{-2π(s+it)})` which vanish for `s = ∞` decay.
* `Angle φ φ' ϑ`: the coordinate `φ'` differs from `φ` by the angle `ϑ = Im z`, up to integers.
* **`end_chart`**: the limit `G(t)` of a function at the puncture becomes `G(t + ϑ)` in the coordinate `φ'`.
* **`chartFrame`**: in the coordinate `φ'` the same frame gives the form `∂_s + J₀ ∂_t + S(t + ϑ)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev
open SFT.Fredholm (SmLoop)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle SFT.Glue

/-- **Smooth functions of `(t, e^{-2π(s+it)})` which vanish for `s = ∞`** are of every class `(k, δ)`, `δ < 2π`. -/
theorem end_of_smooth_vec {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {δ : ℝ} (hk : 2 ≤ k) (hδ : 0 ≤ δ) (hδ' : δ < 2 * Real.pi) {g : ℝ × ℂ → V} (hg : ContDiff ℝ ∞ g)
    (hp : ∀ t w, g (t + 1, w) = g (t, w)) (h0 : ∀ t, g (t, 0) = 0) : P1WiEnd k δ fun p => g (p.2, expPolar p) := by
  let b := Module.finBasis ℝ V
  let c : Fin (finrank ℝ V) → V →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  have h1 : ∀ i, P1WiEnd k δ fun p => c i (g (p.2, expPolar p)) • b i := fun i =>
    (end_of_smooth hk hδ hδ' ((c i).contDiff.comp hg) (fun t w => congrArg (c i) (hp t w)) fun t => by rw [comp_apply, h0, map_zero]).clm ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i))
  have h2 : ∀ s : Finset (Fin (finrank ℝ V)), P1WiEnd k δ fun p => ∑ i ∈ s, c i (g (p.2, expPolar p)) • b i := fun s => by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact end_zero hδ
    | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h1 i).add ih
  exact (h2 Finset.univ).congr (s₁ := 0) fun p _ => b.sum_repr (g (p.2, expPolar p))

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The form `2 Λ' (∂̄ + A) Λ` is antilinear. -/
lemma zo_anti (Φ : B.Frame V A) (hA : B.IsZeroOrder A) {y : X.S} (hU : y ∈ Φ.U) (hW : y ∉ W.pts) (v : V) {q c : ℂ} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ Φ.x) (hy : y ∈ φ.source) :
    Φ.Λ' y (B.P y (X.d Φ.Λ y (X.vec φ y (q * c)) v) + B.K y (X.d Φ.Λ y (X.j.J y (X.vec φ y (q * c))) v) + (2 : ℝ) • A y (Φ.Λ y v) (X.vec φ y (q * c))) =
      (q.re • ContinuousLinearMap.id ℝ V - q.im • Φ.J₀.J) (Φ.Λ' y (B.P y (X.d Φ.Λ y (X.vec φ y c) v) + B.K y (X.d Φ.Λ y (X.j.J y (X.vec φ y c)) v) + (2 : ℝ) • A y (Φ.Λ y v) (X.vec φ y c))) := by
  let η : E2 →L[ℝ] F := B.P y ∘L (X.d Φ.Λ y).flip v + B.K y ∘L (X.d Φ.Λ y ∘L X.j.J y).flip v + (2 : ℝ) • A y (Φ.Λ y v)
  have h1 : ∀ w, η (X.j.J y w) = -B.K y (η w) := fun w => by
    change B.P y (X.d Φ.Λ y (X.j.J y w) v) + B.K y (X.d Φ.Λ y (X.j.J y (X.j.J y w)) v) + (2 : ℝ) • A y (Φ.Λ y v) (X.j.J y w) = -B.K y (B.P y (X.d Φ.Λ y w v) + B.K y (X.d Φ.Λ y (X.j.J y w) v) + (2 : ℝ) • A y (Φ.Λ y v) w)
    rw [EndBundle.J_J, map_neg, _root_.neg_apply, map_neg, map_add, map_add, map_smul, B.K_P y hW, B.K_K y hW, hA.anti y hW, smul_neg]
    abel
  have h2 := anti_mul h1 hφ hy q c
  change Φ.Λ' y (η _) = (q.re • ContinuousLinearMap.id ℝ V - q.im • Φ.J₀.J) (Φ.Λ' y (η _))
  have h3 : ∀ w, B.P y (η w) = η w := fun w => by
    have h5 := h1 (X.j.J y w)
    rw [EndBundle.J_J, map_neg, h1, map_neg, neg_neg, B.K_K y hW, neg_inj] at h5
    exact h5.symm
  have h4 : ∀ f, B.P y f = f → Φ.Λ' y (B.K y f) = Φ.J₀.J (Φ.Λ' y f) := fun f hf => by
    conv_lhs => rw [← hf, ← Φ.proj y hU hW, Φ.cplx y hU hW, Φ.inv y hU hW]
  rw [h2]
  simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul]
  rw [h4 _ (h3 _)]

/-- **The coordinate `φ'` differs from `φ` by the angle `ϑ`**: the derivative of `φ ∘ φ'⁻¹` at `0` is a positive multiple of `e^{-2πiϑ}`. -/
def Angle (φ φ' : OpenPartialHomeomorph X.S ℂ) (ϑ : ℝ) : Prop := ∃ r : ℝ, 0 < r ∧ deriv (fun w => φ (φ'.symm w)) 0 = r * Complex.exp (-2 * Real.pi * (ϑ * Complex.I))

/-- The angle and a logarithm of the derivative. -/
theorem Angle.exists_int {φ φ' : OpenPartialHomeomorph X.S ℂ} {ϑ : ℝ} (h : Angle φ φ' ϑ) {z : ℂ} (hz : deriv (fun w => φ (φ'.symm w)) 0 = Complex.exp (-2 * Real.pi * z)) : ∃ n : ℤ, z.im = ϑ - n := by
  obtain ⟨r, hr, e⟩ := h
  have h1 : Complex.exp (-2 * Real.pi * z) = Complex.exp (Real.log r + -2 * Real.pi * (ϑ * Complex.I)) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr, ← e, hz]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have h2 := congrArg Complex.im hn
  have h3 : -2 * Real.pi * z.im = -2 * Real.pi * ϑ + n * (2 * Real.pi) := by
    simpa [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.exp_re] using h2
  refine ⟨n, ?_⟩
  have := Real.pi_pos
  have h5 : 2 * Real.pi * (z.im - (ϑ - n)) = 0 := by linear_combination -h3
  linarith [(mul_eq_zero.1 h5).resolve_left (by positivity)]

/-- **The limit of a function in another coordinate**: if `f → G(t)` in the coordinate `φ`, then `f → G(t + ϑ)` in the coordinate `φ'`. -/
theorem end_chart {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {x : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x) {ϑ : ℝ} (hϑ : Angle φ φ' ϑ) {f : X.S → E'} {G : ℝ → E'}
    (hG : ContDiff ℝ ∞ G) (hGp : ∀ t, G (t + 1) = G t) {k : ℕ} {δ : ℝ} (hk : 2 ≤ k) (hδ' : δ < 2 * Real.pi) (h : P1WiEnd k δ fun p => f (X.polar φ p) - G p.2) : P1WiEnd k δ fun p => f (X.polar φ' p) - G (p.2 + ϑ) := by
  obtain ⟨hψ, hψ0, hd⟩ := hφ.analytic_change hφ'
  obtain ⟨g, hg, hgψ, hg0⟩ := exists_log hψ hψ0 hd
  obtain ⟨n, hn⟩ := hϑ.exists_int hg0
  have him : ContDiff ℝ ∞ fun w => (g w).im := Complex.imCLM.contDiff.comp hg
  have hGi : ∀ (t : ℝ) (j : ℤ), G (t + j) = G t := fun t j => by simpa using (Function.Periodic.int_mul (f := G) (c := 1) hGp j) t
  obtain ⟨s₁, hs₁⟩ := hφ'.exists_polar_mem (nhdsWithin_le_nhds (φ.open_source.eventually_mem hφ.1))
  obtain ⟨s₂, hs₂⟩ := AreaR.areaR_exists_s_mem hgψ
  have hpt : ∀ p : ℝ × ℝ, max s₁ s₂ ≤ p.1 → X.polar φ (p.1 + (g (expPolar p)).re, p.2 + (g (expPolar p)).im) = X.polar φ' p := fun p hp => by
    have e1 := hs₂ p ((le_max_right _ _).trans hp)
    have e2 := (hs₁ p ((le_max_left _ _).trans hp)).2
    rw [NodedSurface.polar, ← expPolar_mul_exp, ← e1]
    exact φ.left_inv e2
  have h1 := p1wi_end_transfer h hψ hψ0 hd (s₂ := s₂) (F' := fun p => f (X.polar φ (p.1 + (g (expPolar p)).re, p.2 + (g (expPolar p)).im)) - G (p.2 + (g (expPolar p)).im)) fun p q hp hq => by
    have e1 : expPolar q = expPolar (p.1 + (g (expPolar p)).re, p.2 + (g (expPolar p)).im) := by
      rw [← expPolar_mul_exp, hq]; exact hs₂ p hp
    obtain ⟨-, j, hj⟩ := expPolar_injOn e1
    simp only [NodedSurface.polar, e1, hj, hGi]
  have h4 : P1WiEnd k δ fun p => G (p.2 + (g (expPolar p)).im) - G (p.2 + (g 0).im) :=
    end_of_smooth_vec hk h.nonneg hδ' (g := fun r : ℝ × ℂ => G (r.1 + (g r.2).im) - G (r.1 + (g 0).im))
      ((hG.comp (contDiff_fst.add (him.comp contDiff_snd))).sub (hG.comp (contDiff_fst.add contDiff_const))) (fun t w => by simp only [add_right_comm t 1, hGp]) fun t => sub_self _
  refine (h1.add h4).congr (s₁ := max s₁ s₂) fun p hp => ?_
  have e : G (p.2 + (g 0).im) = G (p.2 + ϑ) := by
    rw [hn, ← hGi (p.2 + (ϑ - n)) n]; congr 1; ring
  rw [hpt p hp, e]; abel

/-- **The form of the operator in the coordinate `φ'`**: the loop is `S(t + ϑ)`. -/
theorem rest_chart (Φ : B.Frame V A) (hA : B.IsZeroOrder A) (hx : Φ.x ∈ W.pts) (hU : Φ.x ∈ Φ.U) {φ' : OpenPartialHomeomorph X.S ℂ} (hφ' : X.IsHolChart φ' Φ.x) {ϑ : ℝ} (hϑ : Angle Φ.φ φ' ϑ) (k m : ℕ) :
    P1WiEnd k (W.w m Φ.x) fun p => zoOf B A φ' Φ.Λ Φ.Λ' (X.polar φ' p) - (rotS Φ.loop ϑ).1 (p.2 : AddCircle (1 : ℝ)) := by
  have hφ := Φ.hφ
  obtain ⟨q, hq, hq0, hq1⟩ := hφ.exists_ds_factor hφ'
  have hSm : ContDiff ℝ ∞ fun t : ℝ => Φ.S (t : AddCircle (1 : ℝ)) := Φ.smooth_S
  have hper : ∀ t : ℝ, Φ.S ((t + 1 : ℝ) : AddCircle (1 : ℝ)) = Φ.S (t : AddCircle (1 : ℝ)) := fun t => by rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  let M : ℂ → V →L[ℝ] V := fun w => (q w).re • ContinuousLinearMap.id ℝ V - (q w).im • Φ.J₀.J
  have hM : ContDiff ℝ ∞ M := ((Complex.reCLM.contDiff.comp hq).smul contDiff_const).sub ((Complex.imCLM.contDiff.comp hq).smul contDiff_const)
  have hM0 : M 0 = ContinuousLinearMap.id ℝ V := by simp only [M, hq0, Complex.one_re, Complex.one_im, one_smul, zero_smul, sub_zero]
  have key : ∀ k, 2 ≤ k → P1WiEnd k (W.w m Φ.x) fun p => zoOf B A φ' Φ.Λ Φ.Λ' (X.polar φ' p) - (rotS Φ.loop ϑ).1 (p.2 : AddCircle (1 : ℝ)) := fun k hk => by
    obtain ⟨s₁, hs₁⟩ := hφ'.exists_polar_mem ((EndSystem.eventually_ne_notMem (W := W) Φ.x).and (nhdsWithin_le_nhds (hq1.and ((Φ.φ.open_source.eventually_mem hφ.1).and (Φ.isOpen.eventually_mem hU)))))
    have h1 := end_chart hφ hφ' hϑ (f := zoOf B A Φ.φ Φ.Λ Φ.Λ') hSm hper hk (W.lt m Φ.x) (Φ.rest hx k m)
    have h2 : BddEnd fun p => M (expPolar p) := bddEnd_polar (Eventually.of_forall fun z => hM.contDiffAt)
    have h3 : P1WiEnd k (W.w m Φ.x) fun p => M (expPolar p) ∘L (zoOf B A Φ.φ Φ.Λ Φ.Λ' (X.polar φ' p) - Φ.S ((p.2 + ϑ : ℝ) : AddCircle (1 : ℝ))) :=
      BddEnd.mul_end (h2.clm (ContinuousLinearMap.compL ℝ V V V)) h1
    have h4 : P1WiEnd k (W.w m Φ.x) fun p => M (expPolar p) ∘L Φ.S ((p.2 + ϑ : ℝ) : AddCircle (1 : ℝ)) - Φ.S ((p.2 + ϑ : ℝ) : AddCircle (1 : ℝ)) :=
      end_of_smooth_vec hk (W.w_pos m Φ.x).le (W.lt m Φ.x) (g := fun r : ℝ × ℂ => M r.2 ∘L Φ.S ((r.1 + ϑ : ℝ) : AddCircle (1 : ℝ)) - Φ.S ((r.1 + ϑ : ℝ) : AddCircle (1 : ℝ)))
        (((hM.comp contDiff_snd).clm_comp (hSm.comp (contDiff_fst.add contDiff_const))).sub (hSm.comp (contDiff_fst.add contDiff_const)))
        (fun t w => by simp only [add_right_comm t 1, hper]) fun t => by simp only [hM0, ContinuousLinearMap.id_comp, sub_self]
    refine (h3.add h4).congr (s₁ := s₁) fun p hp => ?_
    rw [rotS_coe]
    obtain ⟨a1, a2, a3, a5, a6⟩ := hs₁ p hp
    have a7 : φ' (X.polar φ' p) = expPolar p := φ'.right_inv a1
    have a8 : X.ds φ' (X.polar φ' p) = X.vec Φ.φ (X.polar φ' p) (q (expPolar p) * (-2 * Real.pi * Φ.φ (X.polar φ' p))) := by rw [← a7, ← a3, hφ.vec_dφ a5]
    have a9 : zoOf B A φ' Φ.Λ Φ.Λ' (X.polar φ' p) = M (expPolar p) ∘L zoOf B A Φ.φ Φ.Λ Φ.Λ' (X.polar φ' p) := ContinuousLinearMap.ext fun v => by
      have := zo_anti Φ hA a6 a2 v (q := q (expPolar p)) (c := -2 * Real.pi * Φ.φ (X.polar φ' p)) hφ a5
      rw [← a8] at this
      exact this
    rw [a9, ContinuousLinearMap.comp_sub]
    change _ = M (expPolar p) ∘L zoOf B A Φ.φ Φ.Λ Φ.Λ' (X.polar φ' p) - Φ.S ((p.2 + ϑ : ℝ) : AddCircle (1 : ℝ))
    abel
  exact P1WiEnd.mono (Nat.le_add_right k 2) (key (k + 2) (Nat.le_add_left 2 k))

/-- **The same frame in another holomorphic coordinate**, with the loop `S(t + ϑ)`. -/
def chartFrame (Φ : B.Frame V A) (hA : B.IsZeroOrder A) (hx : Φ.x ∈ W.pts) (hU : Φ.x ∈ Φ.U) {φ' : OpenPartialHomeomorph X.S ℂ} (hφ' : X.IsHolChart φ' Φ.x) {ϑ : ℝ} (hϑ : Angle Φ.φ φ' ϑ) : B.Frame V A where
  φ := φ'
  x := Φ.x
  hφ := hφ'
  U := Φ.U ∩ φ'.source
  isOpen := Φ.isOpen.inter φ'.open_source
  sub := inter_subset_right
  pt := fun y hy => Φ.pt y hy.1
  off := Or.inl hx
  J₀ := Φ.J₀
  S := (rotS Φ.loop ϑ).1
  symm := (rotS Φ.loop ϑ).2.1
  smooth_S := (rotS Φ.loop ϑ).2.2
  gap := fun m μ hμ => Φ.gap m μ (spec_rotS (S := Φ.loop) (ϑ := ϑ) hμ)
  Λ := Φ.Λ
  Λ' := Φ.Λ'
  smooth := fun y hy => Φ.smooth y hy.1
  smooth' := fun y hy => Φ.smooth' y hy.1
  bdd := fun _ => NodedSurface.bddEnd_change Φ.hφ hφ' (Φ.bdd hx)
  bdd' := fun _ => NodedSurface.bddEnd_change Φ.hφ hφ' (Φ.bdd' hx)
  inv := fun y hy => Φ.inv y hy.1
  proj := fun y hy => Φ.proj y hy.1
  cplx := fun y hy => Φ.cplx y hy.1
  rest := fun _ => rest_chart Φ hA hx hU hφ' hϑ

end SFT.Orientation
