import SFT.Building.NeckTrivialization

/-!
# The Cauchy–Riemann operator of a bundle in a trivialization at an end

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 to 11.3 and 18; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4 and §4.5.

* **`EndTriv`**: a trivialization `L(y) : P(y) F → ℝ × ℝ^ι` of the bundle for `s > s₀` at an end, and a map `V(s, t)` such that `L K L⁻¹ = J₀(V̄)`, and the term of order zero
  `Z = ½ (L P ∂_s L⁻¹ + L K ∂_t L⁻¹) + L A(∂_s) L⁻¹ - ½ D J₀(V̄)(·) ∂_t V` has all its derivatives of size `e^{-δ_m s}` for all `m`.
* **`EndTriv.read_eq`**: `L (D h)(∂_s) = ½ (∂_s z + J₀(V̄) ∂_t z + D J₀(V̄)(z̄) ∂_t V) + Z z` for `z = L h`: the operator of the surface is at the end the linearized operator of the neck, up to `Z`.
* **`cylClass_rest`**: `k'(s) f` and `k(s) Z f` are of class `(ℓ + m + 1, δ_{m+1})` if `f` is of class `(ℓ + 1 + m, δ_m)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Filler (IsRep IsMulOp sgn)

noncomputable section

namespace SFT

/-! ## 1. A gain of one level -/

section Rest

variable {V G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- **The terms which the cut-off functions and the terms of order zero with exponential decay produce** are of the next level. -/
theorem cylClass_rest {k n : ℕ} {δ δ' s₀ s₁ s₂ : ℝ} (h01 : s₀ < s₁) (hn : 3 ≤ n) (hk : k ≤ n) (hδ' : 0 ≤ δ') {Z : ℝ × ℝ → V →L[ℝ] G} (hZ : ∀ p : ℝ × ℝ, s₀ < p.1 → ContDiffAt ℝ ∞ Z p)
    (pZ : ∀ s t, s₀ < s → Z (s, t + 1) = Z (s, t)) (dZ : P1WiEnd n δ' Z) {f : ℝ × ℝ → V} (hf : ∀ p : ℝ × ℝ, s₀ < p.1 → SobInvAt saGL n f p)
    (pf : ∀ s t, s₀ < s → f (s, t + 1) = f (s, t)) (df : P1WiEnd n δ f) {j l : ℝ → ℝ} (hj : ContDiff ℝ ∞ j) (hl : ContDiff ℝ ∞ l) (j0 : ∀ s ≤ s₁, j s = 0) (l0 : ∀ s ≤ s₁, l s = 0)
    (j1 : ∀ s, s₂ ≤ s → j s = 0) (l1 : ∀ s, s₂ ≤ s → l s = 1) (B : V →L[ℝ] G) :
    CylClass k δ' fun p => j p.1 • B (f p) + l p.1 • Z p (f p) := by
  have hz : ∀ p : ℝ × ℝ, p.1 ≤ s₁ → j p.1 • B (f p) + l p.1 • Z p (f p) = 0 := fun p hp => by rw [j0 _ hp, l0 _ hp, zero_smul, zero_smul, add_zero]
  refine CylClass.of_end (a := s₁) (fun s t => ?_) hz (fun p => ?_) ?_
  · rcases le_or_gt s s₁ with h | h
    · rw [hz (s, t + 1) h, hz (s, t) h]
    · simp only [pf s t (h01.trans h), pZ s t (h01.trans h)]
  · rcases lt_or_ge p.1 s₁ with h | h
    · refine (sobInvAt_const saGL (0 : G) p).congr ?_
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h)] with q hq
      exact (hz q (le_of_lt hq)).symm
    · have h1 := hf p (h01.trans_le h)
      have e1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, ContDiffAt ℝ ∞ Z q := by
        filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (h01.trans_le h))] with q hq using hZ q hq
      have h2 : SobInvAt saGL n (fun q => Z q (f q)) p := sobInvAt_mul e1 h1
      have h3 := (gwIsoIR_sobInvAt_clm h1 B).smul (h := fun q : ℝ × ℝ => j q.1) (Eventually.of_forall fun q => (hj.comp contDiff_fst).contDiffAt)
      have h4 := h2.smul (h := fun q : ℝ × ℝ => l q.1) (Eventually.of_forall fun q => (hl.comp contDiff_fst).contDiffAt)
      exact p1wi_mono hk (h3.add h4)
  · have h1 := (EndClass.bilin_zero hn (by omega) le_rfl dZ df (ContinuousLinearMap.id ℝ (V →L[ℝ] G)))
    have h3 : EndClass n (δ' + δ) (fun p => Z p (f p)) 0 := h1.congr (s₁ := 0) fun p _ => (sub_zero _).symm
    have h2 : P1WiEnd n δ' fun p => Z p (f p) := P1WiEnd.congr (h3.mono_weight hδ' (le_add_of_nonneg_right df.nonneg)) (s₁ := 0) fun p _ => sub_zero _
    refine (P1WiEnd.mono hk h2).congr (s₁ := s₂) fun p hp => ?_
    rw [j1 _ hp, l1 _ hp, zero_smul, zero_add, one_smul]

end Rest

/-! ## 2. The trivialization -/

section Triv

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (B : W.EndBundle F)
  (A : X.S → F →L[ℝ] E2 →L[ℝ] F) (x : X.S) (φ : OpenPartialHomeomorph X.S ℂ) {ι : Type} [Fintype ι]

/-- The value of the term of order zero on `∂_s`, in polar coordinates. -/
def termAt (p : ℝ × ℝ) : F →L[ℝ] F := ContinuousLinearMap.apply ℝ F (X.ds φ (X.polar φ p)) ∘L A (X.polar φ p)

/-- **The term of order zero of the operator** in the trivialization `L`, compared with the linearization at `V`. -/
def restTerm (L : X.S → F →L[ℝ] Orbit.Tgt ι) (L' : X.S → Orbit.Tgt ι →L[ℝ] F) (J₀ : (ι → ℝ) → Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι) (V : ℝ × ℝ → Orbit.Tgt ι) (p : ℝ × ℝ) :
    Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι :=
  (1 / 2 : ℝ) • ((L (X.polar φ p) ∘L B.P (X.polar φ p)) ∘L fderiv ℝ (fun q => L' (X.polar φ q)) p (1, 0) +
      (L (X.polar φ p) ∘L B.K (X.polar φ p)) ∘L fderiv ℝ (fun q => L' (X.polar φ q)) p (0, 1)) +
    L (X.polar φ p) ∘L termAt A φ p ∘L L' (X.polar φ p) -
    (1 / 2 : ℝ) • ((fderiv ℝ J₀ (V p).2).flip (fderiv ℝ V p (0, 1)) ∘L ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))

/-- **A trivialization of the bundle at the end `x`**, in which the operator is the linearized operator of the neck up to a term of order zero with exponential decay. -/
structure EndTriv (J₀ : (ι → ℝ) → Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι) (V : ℝ × ℝ → Orbit.Tgt ι) where
  L : X.S → F →L[ℝ] Orbit.Tgt ι
  L' : X.S → Orbit.Tgt ι →L[ℝ] F
  s₀ : ℝ
  s₀_nonneg : 0 ≤ s₀
  coeff_L : W.IsCoeff L
  coeff_L' : W.IsCoeff L'
  smooth_J : ContDiff ℝ ∞ J₀
  smooth_V : ∀ p : ℝ × ℝ, s₀ < p.1 → ContDiffAt ℝ ∞ V p
  per_V : ∀ s t, s₀ < s → V (s, t + 1) = V (s, t)
  smooth_A : ∀ p : ℝ × ℝ, s₀ < p.1 → ContDiffAt ℝ ∞ (termAt A φ) p
  L_L' : ∀ p : ℝ × ℝ, s₀ < p.1 → ∀ v, L (X.polar φ p) (L' (X.polar φ p) v) = v
  L'_L : ∀ p : ℝ × ℝ, s₀ < p.1 → ∀ v, L' (X.polar φ p) (L (X.polar φ p) v) = B.P (X.polar φ p) v
  L_K : ∀ p : ℝ × ℝ, s₀ < p.1 → ∀ v, L (X.polar φ p) (B.K (X.polar φ p) (L' (X.polar φ p) v)) = J₀ (V p).2 v
  decay : ∀ k m, P1WiEnd k (W.w m x) (restTerm B A φ L L' J₀ V)

lemma contDiffAt_fderiv_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ × ℝ → G} {p : ℝ × ℝ} (hf : ContDiffAt ℝ ∞ f p) (v : ℝ × ℝ) :
    ContDiffAt ℝ ∞ (fun q => fderiv ℝ f q v) p := (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma contDiffAt_dterm {J₀ : (ι → ℝ) → Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι} (hJ : ContDiff ℝ ∞ J₀) {V : ℝ × ℝ → Orbit.Tgt ι} {p : ℝ × ℝ} (hV : ContDiffAt ℝ ∞ V p) :
    ContDiffAt ℝ ∞ (fun q => (fderiv ℝ J₀ (V q).2).flip (fderiv ℝ V q (0, 1)) ∘L ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)) p := by
  have h1 : ContDiffAt ℝ ∞ (fun q => (V q).2) p := contDiff_snd.contDiffAt.comp p hV
  have h2 : ContDiffAt ℝ ∞ (fun q => fderiv ℝ J₀ (V q).2) p := (hJ.fderiv_right (m := ∞) (by simp)).contDiffAt.comp p h1
  have h3 : ContDiffAt ℝ ∞ (fun q => (fderiv ℝ J₀ (V q).2).flip) p :=
    (ContinuousLinearMap.flipₗᵢ ℝ (ι → ℝ) (Orbit.Tgt ι) (Orbit.Tgt ι)).toContinuousLinearEquiv.contDiff.contDiffAt.comp p h2
  exact (h3.clm_apply (contDiffAt_fderiv_apply hV _)).clm_comp contDiffAt_const

namespace EndTriv

variable {B A x φ} {J₀ : (ι → ℝ) → Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι} {V : ℝ × ℝ → Orbit.Tgt ι} (T : EndTriv B A x φ J₀ V) (h : W.IsDisk φ x)

/-- The rest `Z` of the trivialization. -/
def Z : ℝ × ℝ → Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι := restTerm B A φ T.L T.L' J₀ V

include h

lemma _root_.SFT.EndSystem.IsCoeff.smooth_polar {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {C : X.S → G} (hC : W.IsCoeff C) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    ContDiffAt ℝ ∞ (fun q => C (X.polar φ q)) p := by
  have h1 : ContDiffAt ℝ ∞ (fun z => C (φ.symm z)) (expPolar p) :=
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := C) (expPolar p) (hC.smooth _ (h.polar_notMem hp)) (h.hol.smooth_symm _ (h.target (mem_closedBall_zero_iff.2
      (by rw [GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))))))
  exact h1.comp p contDiff_expPolar.contDiffAt

lemma P_L' {p : ℝ × ℝ} (hp : T.s₀ < p.1) (v : Orbit.Tgt ι) : B.P (X.polar φ p) (T.L' (X.polar φ p) v) = T.L' (X.polar φ p) v := by
  rw [← T.L'_L p hp, T.L_L' p hp]

lemma L_P {p : ℝ × ℝ} (hp : T.s₀ < p.1) (v : F) : T.L (X.polar φ p) (B.P (X.polar φ p) v) = T.L (X.polar φ p) v := by
  rw [← T.L'_L p hp, T.L_L' p hp]

theorem smooth_Z {p : ℝ × ℝ} (hp : T.s₀ < p.1) : ContDiffAt ℝ ∞ T.Z p := by
  have h0 := T.s₀_nonneg.trans hp.le
  have hL := T.coeff_L.smooth_polar h h0
  have hL' := T.coeff_L'.smooth_polar h h0
  have h2 := (hL.clm_comp (B.P_coeff.smooth_polar h h0)).clm_comp (contDiffAt_fderiv_apply hL' (1, 0))
  have h3 := (hL.clm_comp (B.K_coeff.smooth_polar h h0)).clm_comp (contDiffAt_fderiv_apply hL' (0, 1))
  have h4 := hL.clm_comp ((T.smooth_A p hp).clm_comp hL')
  have h5 : ContDiffAt ℝ ∞ (fun q => (fderiv ℝ J₀ (V q).2).flip (fderiv ℝ V q (0, 1)) ∘L ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)) p := contDiffAt_dterm T.smooth_J (T.smooth_V p hp)
  exact (((contDiffAt_const (c := (1 / 2 : ℝ))).smul (h2.add h3)).add h4).sub ((contDiffAt_const (c := (1 / 2 : ℝ))).smul h5)

omit h in
lemma _root_.SFT.fderiv_per_at {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ × ℝ → G} {s₀ s : ℝ} (hs : s₀ < s) (hf : ∀ s t, s₀ < s → f (s, t + 1) = f (s, t)) (t : ℝ) :
    fderiv ℝ f (s, t + 1) = fderiv ℝ f (s, t) := by
  have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := (s, t)) (0, 1)
  rw [show ((s, t) : ℝ × ℝ) + (0, 1) = (s, t + 1) from Prod.ext (add_zero _) rfl] at h1
  rw [← h1]
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (show s₀ < ((s, t) : ℝ × ℝ).1 from hs))] with q hq
  rw [show q + (0, 1) = (q.1, q.2 + 1) from Prod.ext (add_zero _) rfl, hf q.1 q.2 hq]

omit h in
theorem per_Z {s : ℝ} (t : ℝ) (hs : T.s₀ < s) : T.Z (s, t + 1) = T.Z (s, t) := by
  have h1 : fderiv ℝ (fun q => T.L' (X.polar φ q)) (s, t + 1) = fderiv ℝ (fun q => T.L' (X.polar φ q)) (s, t) := fderiv_per_at hs (fun s t _ => by rw [NodedSurface.polar_add_one]) t
  simp only [Z, restTerm, termAt, NodedSurface.polar_add_one, h1, T.per_V s t hs, fderiv_per_at hs T.per_V t]

/-- **The operator of the surface in the trivialization**, at a point of the end. -/
theorem read_eq {g : X.S → F} {p : ℝ × ℝ} (hp : T.s₀ < p.1) (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) g (X.polar φ p)) {z : ℝ × ℝ → Orbit.Tgt ι} (hz : DifferentiableAt ℝ z p)
    (hgz : ∀ᶠ q in 𝓝 p, g (X.polar φ q) = T.L' (X.polar φ q) (z q)) :
    T.L (X.polar φ p) (B.cr A g (X.polar φ p) (X.ds φ (X.polar φ p))) = SFT.Orbit.linAt J₀ V z p + T.Z p (z p) := by
  have h0 := T.s₀_nonneg.trans hp.le
  have hy := h.polar_notMem h0
  have ht : expPolar p ∈ φ.target := h.target (mem_closedBall_zero_iff.2 (by rw [GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])))
  obtain ⟨e1, e2⟩ := h.hol.fderiv_st ht hg
  have hL' := (T.coeff_L'.smooth_polar h h0).differentiableAt (by simp)
  have hgz' : (fun q => g (X.polar φ q)) =ᶠ[𝓝 p] fun q => T.L' (X.polar φ q) (z q) := hgz
  have e3 : ∀ v, fderiv ℝ (fun q => g (X.polar φ q)) p v = fderiv ℝ (fun q => T.L' (X.polar φ q)) p v (z p) + T.L' (X.polar φ p) (fderiv ℝ z p v) := fun v => by
    rw [hgz'.fderiv_eq, fderiv_clm_apply hL' hz]
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]; abel
  rw [EndSystem.EndBundle.cr_off _ _ hy, _root_.add_apply, EndSystem.EndBundle.dbar_apply B g hy, ← e1, ← e2, e3, e3, hgz'.eq_of_nhds]
  simp only [map_add, map_smul, T.L_K p hp, T.L_P h hp, T.L_L' p hp, Z, restTerm, SFT.Orbit.linAt, termAt, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_snd']
  module

end EndTriv

end Triv

end SFT
