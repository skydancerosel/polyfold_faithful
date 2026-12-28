import SFT.Examples.PantsDescent
import SFT.Building.EndRegularityLoop

/-!
# The ends of the curve in the mapping torus

At the punctures `0` and `1` the curve of `PantsDescent.lean` is asymptotic to orbits of period `1` and at `∞` to an orbit of period `2`, with all derivatives and exponential weights, as in the definition of
the maps in Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §3.1.

* `end_comp_per`: compositions `Φ(t, h(s, t))` with `Φ` smooth, periodic in `t` and `Φ(t, 0) = 0`.
* **`EigenBasis.exists_endRep`**: a map of the form `(ε N t + ρ, e^{μ …} p, e^{-μ …} q)` along a closed line has an end at the orbit.
* **`PantsLift.end_zero`, `end_one`, `end_infty`**: the ends of the curve.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff MatrixGroups
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

local notation "β" => Real.smoothTransition
local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

open Pants hiding dt
open MappingTorus E3 QuotientMfd

/-! ## 1. Compositions which are periodic in `t` -/

/-- **Compositions `Φ(t, h(s, t))`** with `Φ` smooth, periodic in `t` and `Φ(t, 0) = 0`. -/
theorem end_comp_per {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {δ : ℝ} (hk : 2 ≤ k) {h : ℝ × ℝ → V} (hh : P1WiEnd k δ h) {Φ : ℝ × V → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hp : ∀ t v, Φ (t + 1, v) = Φ (t, v)) (h0 : ∀ t, Φ (t, 0) = 0) : P1WiEnd k δ fun p => Φ (p.2, h p) := by
  have hδ := hh.nonneg
  obtain ⟨s₀, c1, c2, h3⟩ := hh
  choose hδ' v hv using fun i : Fin (Module.finrank ℝ V) => h3 s₀ le_rfl (p1wiCo V i)
  set Ψ : ℝ × ℝ × (Fin (Module.finrank ℝ V) → ℝ) → ℝ := fun x => Φ (x.2.1, ∑ i, x.2.2 i • Module.finBasis ℝ V i) with hΨ
  have hN : SFT.Orbit.Nem Ψ := by
    refine ⟨⟨hΦ.comp (by fun_prop), fun p t z => hp _ _⟩, fun p t => ?_⟩
    simp [hΨ, h0]
  have hH : P1WiH k δ fun p => Ψ (0, p.2, fun i => β (p.1 - s₀) * p1wiCo V i (h p)) := by
    refine ⟨hδ, SFT.Orbit.nem hk hδ hN ((0 : ℝ), v), ?_⟩
    filter_upwards [SFT.Orbit.val_nem hk hδ hN ((0 : ℝ), v), ae_all_iff.2 hv] with p e1 e2
    rw [e1]
    simp only [e2]
  refine ⟨s₀ + 1, fun p hp' => ?_, fun s t hs => ?_, fun s hs ℓ => ?_⟩
  · exact hΦ.continuous.continuousAt.comp (continuousAt_snd.prodMk (c1 p (by linarith)))
  · simp only [c2 s t (by linarith), hp]
  · refine ((hH.cut s).smul (ℓ 1)).congr' fun p => ?_
    have e : ∀ x : ℝ, ℓ x = x * ℓ 1 := fun x => by
      conv_lhs => rw [← mul_one x, ← smul_eq_mul, map_smul, smul_eq_mul]
    rw [e (Φ (p.2, h p))]
    by_cases hps : p.1 ≤ s
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
    · push Not at hps
      have e' : β (p.1 - s₀) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      simp only [hΨ, e', one_mul, p1wiCo_sum]
      ring

/-! ## 2. Ends along a closed line -/

namespace EigenBasis

variable {A : SL(2, ℤ)} (e : EigenBasis A)

theorem contDiff_lineP (W : E3) : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => e.lineP W x.1 x.2.1 x.2.2 :=
  ((contDiff_const.add (contDiff_fst.smul contDiff_const)).add ((contDiff_fst.comp contDiff_snd).smul contDiff_const)).add ((contDiff_snd.comp contDiff_snd).smul contDiff_const)

/-- The point `W + r ∂_t + e^{μr} p e_U + e^{-μr} q e_S`. -/
def nearP (W : E3) (r p q : ℝ) : E3 := e.lineP W r (Real.exp (e.μ * r) * p) (Real.exp (-e.μ * r) * q)

theorem contDiff_nearP (W : E3) : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => e.nearP W x.1 x.2.1 x.2.2 := by
  have k2 : ∀ m : ℝ, ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => Real.exp (m * x.1) := fun m => Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)
  have k5 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => ((x.1, Real.exp (e.μ * x.1) * x.2.1, Real.exp (-e.μ * x.1) * x.2.2) : ℝ × ℝ × ℝ) :=
    contDiff_fst.prodMk (((k2 e.μ).mul (contDiff_fst.comp contDiff_snd)).prodMk ((k2 (-e.μ)).mul (contDiff_snd.comp contDiff_snd)))
  exact (e.contDiff_lineP W).comp k5

theorem nearP_zero (W : E3) (r : ℝ) : e.nearP W r 0 0 = W + r • dt := by simp [nearP, lineP]

/-- The points `nearP` under an element of the group. -/
theorem proj_nearP_of_smul {W W' : E3} {g : DeckGroup A} (hg : g • W = W' + (g.k : ℝ) • dt) (r p q : ℝ) :
    proj (DeckGroup A) (e.nearP W' (r + g.k) p q) = proj _ (e.nearP W r p q) := by
  have h := e.proj_lineP_of_smul hg r (Real.exp (e.μ * r) * p) (Real.exp (-e.μ * r) * q)
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add] at h
  rw [nearP, nearP, ← h]
  congr 4 <;> ring

theorem proj_nearP {W : E3} {k : ℤ} (h : proj (DeckGroup A) (W + (k : ℝ) • dt) = proj _ W) (r p q : ℝ) : proj (DeckGroup A) (e.nearP W (r + k) p q) = proj _ (e.nearP W r p q) := by
  obtain ⟨g, rfl, hg⟩ := exists_smul_of_closed h
  exact e.proj_nearP_of_smul hg r p q

attribute [irreducible] nearP

/-- A parametrization of the orbit through `W`, with a shift. -/
theorem exists_rep {P : PeriodicOrbit E3 (MappingTorus A)} (hP : IsReebOrbit (mappingTorusSH A) P) {W : E3} (hpt : ∃ γ ∈ P.reps, ∃ c, γ.1 c = proj (DeckGroup A) W) (c₀ : ℝ) :
    ∃ γ ∈ P.reps, ∀ t : ℝ, γ.1 ((P.k * t : ℝ) : S¹) = proj (DeckGroup A) (W + (P.T * t + c₀) • dt) := by
  obtain ⟨γ₀, h1, c, h2⟩ := hpt
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hm := P.minPeriod_pos
  refine ⟨loopRot γ₀ ((c + c₀ / P.minPeriod : ℝ) : S¹), loopRot_mem h1 _, fun t => ?_⟩
  have h3 := eq_line hm (hP γ₀ h1)
  have h4 : ∀ s : ℝ, γ₀.1 ((c + s : ℝ) : S¹) = proj (DeckGroup A) (W + (P.minPeriod * s) • dt) := fun s => by
    rw [h3, mul_add, add_smul, ← add_assoc, ← fl_proj, ← h3 c]
    exact (congrArg _ h2).trans (fl_proj _ _)
  rw [loopRot_apply, ← AddCircle.coe_add, show P.k * t + (c + c₀ / P.minPeriod) = c + (P.k * t + c₀ / P.minPeriod) by ring, h4]
  congr 3
  rw [← P.k_mul_minPeriod]; field_simp

theorem end_nearP {W : E3} {N' : ℤ} (hN' : proj (DeckGroup A) (W + (N' : ℝ) • dt) = proj _ W) {κ : ℝ} (hκ : (N' : ℝ) = κ) {k : ℕ} {δ : ℝ} (hk : 2 ≤ k) {h : ℝ × ℝ → ℝ × ℝ × ℝ} (hh : P1WiEnd k δ h)
    {f : MappingTorus A → ℝ} (hF : ContDiff ℝ ∞ fun z : E3 => f (proj (DeckGroup A) z)) (c₀ : ℝ) :
    P1WiEnd k δ fun x => f (proj (DeckGroup A) (e.nearP W (κ * x.2 + c₀ + (h x).1) (h x).2.1 (h x).2.2)) - f (proj (DeckGroup A) (e.nearP W (κ * x.2 + c₀ + 0) 0 0)) := by
  have k5 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => ((κ * x.1 + c₀ + x.2.1, x.2.2.1, x.2.2.2) : ℝ × ℝ × ℝ) := by fun_prop
  have k7 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => ((κ * x.1 + c₀ + 0, 0, 0) : ℝ × ℝ × ℝ) := by fun_prop
  have k6 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => f (proj (DeckGroup A) (e.nearP W x.1 x.2.1 x.2.2)) := hF.comp (e.contDiff_nearP W)
  have hper : ∀ t r p q : ℝ, f (proj (DeckGroup A) (e.nearP W (κ * (t + 1) + c₀ + r) p q)) = f (proj (DeckGroup A) (e.nearP W (κ * t + c₀ + r) p q)) := fun t r p q => by
    have e1 : κ * (t + 1) + c₀ + r = κ * t + c₀ + r + N' := by rw [hκ]; ring
    rw [e1, e.proj_nearP hN']
  have k8 := k6.comp k5
  have k9 := k6.comp k7
  simp only [Function.comp_def] at k8 k9
  exact end_comp_per hk hh (Φ := fun x : ℝ × ℝ × ℝ × ℝ => f (proj (DeckGroup A) (e.nearP W (κ * x.1 + c₀ + x.2.1) x.2.2.1 x.2.2.2)) - f (proj (DeckGroup A) (e.nearP W (κ * x.1 + c₀ + 0) 0 0)))
    (k8.sub k9) (fun t v => by simp only [hper]) fun t => sub_self _

/-- **Ends along a closed line.** -/
theorem exists_endRep {X : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} {a : X.S → ℝ} {u : X.S → MappingTorus A} {W : E3} {N : ℤ} (hW : proj (DeckGroup A) (W + (N : ℝ) • dt) = proj _ W) {ε : ℝ}
    (hε : IsEndSign ε) {P : PeriodicOrbit E3 (MappingTorus A)} (hP : IsReebOrbit (mappingTorusSH A) P) (hT : P.T = N) (hpt : ∃ γ ∈ P.reps, ∃ c, γ.1 c = proj (DeckGroup A) W) {k : ℕ} {δ : ℝ} (hk : 2 ≤ k)
    {α ρ p q : ℝ × ℝ → ℝ} (hα : P1WiEnd k δ α) (hρ : P1WiEnd k δ ρ) (hp : P1WiEnd k δ p) (hq : P1WiEnd k δ q) {c₀ s₁ : ℝ} (ha : ∀ x : ℝ × ℝ, s₁ ≤ x.1 → a (X.polar φ x) = ε * N * x.1 + α x)
    (hu : ∀ x : ℝ × ℝ, s₁ ≤ x.1 → u (X.polar φ x) = proj (DeckGroup A) (e.nearP W (ε * N * x.2 + c₀ + ρ x) (p x) (q x))) :
    ∃ γ ∈ P.reps, X.EndRep k δ ε P a u φ 0 γ := by
  obtain ⟨γ, h1, h2⟩ := exists_rep hP hpt c₀
  refine ⟨γ, h1, hα.congr (s₁ := s₁) fun x hx => by rw [ha x hx, hT]; ring, fun f hf => ?_⟩
  have hF : ContDiff ℝ ∞ fun z : E3 => f (proj (DeckGroup A) z) := contMDiff_iff_contDiff.1 (hf.comp contMDiff_proj)
  obtain ⟨N', hN'⟩ : ∃ N' : ℤ, (N' : ℝ) = ε * N ∧ proj (DeckGroup A) (W + (N' : ℝ) • dt) = proj _ W := by
    rcases hε with rfl | rfl
    · exact ⟨N, by ring, hW⟩
    · refine ⟨N * (-1), by push_cast; ring, proj_add_mul hW (-1)⟩
  have hcl : P1WiEnd k δ fun x => ((ρ x, p x, q x) : ℝ × ℝ × ℝ) := by
    refine (((hρ.clm (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ))).add (hp.clm (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) ∘L ContinuousLinearMap.inl ℝ ℝ ℝ))).add
      (hq.clm (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ))).congr (s₁ := 0) fun x _ => ?_
    simp
  have hmain := e.end_nearP hN'.2 hN'.1 hk hcl hF c₀
  refine hmain.congr (s₁ := s₁) fun x hx => ?_
  rw [hu x hx]
  refine congrArg₂ (· - ·) rfl (congrArg f ?_)
  have h3 := h2 (ε * x.2)
  rw [show ε * P.k * x.2 = P.k * (ε * x.2) by ring, h3, hT]
  refine (congrArg (proj (DeckGroup A)) (e.nearP_zero W _)).trans ?_
  congr 3
  ring

/-! ## 3. The arguments near the punctures -/

/-- The argument of `e^{-2π(s+it)}` is `-2πt` up to a multiple of `2π`. -/
theorem exists_arg_expPolar (x : ℝ × ℝ) : ∃ n : ℤ, Complex.arg (expPolar x) = -(2 * Real.pi) * x.2 + n * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := Complex.log_exp_exists (-2 * Real.pi * ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I))
  refine ⟨n, ?_⟩
  have h := congrArg Complex.im hn
  rw [Complex.log_im] at h
  refine h.trans ?_
  simp

/-- Real linear functions of `log (1 + c e^{-2π(s+it)})` decay. -/
theorem end_log (T : ℂ →L[ℝ] ℝ) (c : ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 2 * Real.pi) (k : ℕ) : P1WiEnd k δ fun p => T (Complex.log (1 + c * expPolar p)) := by
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (fun z : ℂ => T (Complex.log (1 + c * z))) z := by
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), 1 + c * z ∈ Complex.slitPlane := by
      have : ContinuousAt (fun z : ℂ => 1 + c * z) 0 := by fun_prop
      exact this.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by simp))
    filter_upwards [h2] with z hz
    exact T.contDiff.contDiffAt.comp z (((Complex.contDiffAt_log hz).restrict_scalars ℝ).comp z (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)))
  refine (end_smooth h1 hδ hδ' k).congr (s₁ := 0) fun p _ => ?_
  simp

/-- Integer multiples: arguments of products. -/
theorem exists_arg_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) : ∃ n : ℤ, Complex.arg (z * w) = Complex.arg z + Complex.arg w + n * (2 * Real.pi) := by
  have h := Complex.arg_mul_coe_angle hz hw
  rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by linear_combination hn⟩

/-- For large `z` the argument of `1 - z = (-z)(1 - 1/z)` is the sum of the arguments. -/
theorem arg_one_sub {z : ℂ} (hz : 1 < ‖z‖) : Complex.arg (1 - z) = Complex.arg (-z) + Complex.arg (1 - z⁻¹) := by
  have h0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hi : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have hre : 0 < (1 - z⁻¹).re := by
    have := (Complex.abs_re_le_norm z⁻¹).trans_lt hi
    rw [Complex.sub_re, Complex.one_re]; linarith [(abs_lt.1 this).2]
  have h1 : 1 - z⁻¹ ≠ 0 := fun h => by rw [h] at hre; simp at hre
  obtain ⟨n, hn⟩ := exists_arg_mul (neg_ne_zero.2 h0) h1
  rw [show -z * (1 - z⁻¹) = 1 - z by field_simp; ring] at hn
  have h2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  have hπ := Real.pi_pos
  have h3 : |Complex.arg (1 - z) - Complex.arg (-z)| ≤ Real.pi := by
    have e1 : (1 - z).im = (-z).im := by simp
    rw [abs_le]
    by_cases h : 0 ≤ (-z).im
    · have a1 := Complex.arg_nonneg_iff.2 h
      have a2 := Complex.arg_nonneg_iff.2 (e1.symm ▸ h)
      constructor <;> linarith [Complex.arg_le_pi (-z), Complex.arg_le_pi (1 - z)]
    · push Not at h
      have a1 := Complex.arg_neg_iff.2 h
      have a2 := Complex.arg_neg_iff.2 (e1.symm ▸ h)
      constructor <;> linarith [Complex.neg_pi_lt_arg (-z), Complex.neg_pi_lt_arg (1 - z)]
  rw [abs_le] at h3
  have h4 : n = 0 := by
    have b1 : (n : ℝ) < 1 := by nlinarith [h3.2, h2.1]
    have b2 : (-1 : ℝ) < n := by nlinarith [h3.1, h2.2]
    have b3 : n < 1 := by exact_mod_cast b1
    have b4 : -1 < n := by exact_mod_cast b2
    omega
  rw [hn, h4]; simp

/-- The function `t` near `∞`. -/
theorem tD_infty {z : ℂ} (hz : 1 < ‖z‖) : tD z = Complex.arg z / Real.pi + 1 / 2 - up z + Complex.arg (1 - z⁻¹) / (2 * Real.pi) := by
  have hπ := Real.pi_pos
  have h0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  rw [tD, arg_one_sub hz]
  by_cases h : 0 < z.im ∨ (z.im = 0 ∧ z.re < 0)
  · have h1 : up z = 1 := if_pos (h.imp id fun h => ⟨h.1, by linarith [h.2]⟩)
    rw [h1, Complex.arg_neg_eq_arg_sub_pi_iff.2 h]; field_simp; ring
  · have h2 : z.im < 0 ∨ (z.im = 0 ∧ 0 < z.re) := by
      push Not at h
      rcases h.1.lt_or_eq with h3 | h3
      · exact Or.inl h3
      · exact Or.inr ⟨h3, lt_of_le_of_ne (h.2 h3) fun h4 => h0 (Complex.ext h4.symm h3)⟩
    have h1 : up z = 0 := by
      refine if_neg ?_
      rintro (h3 | h3)
      · exact h (Or.inl h3)
      · rcases h2 with h4 | h4
        · linarith [h3.1]
        · have h5 : ‖z‖ = z.re := by
            rw [show z = ((z.re : ℝ) : ℂ) from Complex.ext rfl (by simp [h4.1]), Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg h4.2.le]
          linarith [h3.2]
    rw [h1, Complex.arg_neg_eq_arg_add_pi_iff.2 h2]; field_simp; ring

/-! ## 4. The ends of the curve -/

namespace PantsLift

variable {e} (L : e.PantsLift)

theorem lft_eq {z : ℂ} {W : E3} (hU : e.U L.v * (Real.exp (e.μ * tD z) * nf e.μ z + bx z) = e.U W) (hS : e.S L.v * (Real.exp (-e.μ * tD z) * nf (-e.μ) z + bx z) = e.S W) (hW : t W = 0) :
    L.lft tD z = e.nearP W (tD z + L.θ) (L.ξ (pt z)).re (L.ξ (pt z)).im := by
  rw [lft, cU, cS, hU, hS, nearP, lineP, lineP]
  conv_rhs => rw [e.eq_of_t_eq_zero hW]
  rw [add_smul (e.U W), add_smul (e.S W)]; abel

/-- Near `0`. -/
theorem lft_zero {z : ℂ} (hz : ‖z‖ < 1 / 3) : L.lft tD z = e.nearP 0 (tD z + L.θ) (L.ξ (pt z)).re (L.ξ (pt z)).im := by
  have h1 := (Complex.abs_re_le_norm z).trans hz.le
  have h2 := (Complex.abs_im_le_norm z).trans hz.le
  have h3 : Pants.ch z = 0 := ch_zero (by linarith) (by linarith)
  have h4 : bx z = 0 := bx_zero (abs_le.1 h1).2
  refine L.lft_eq ?_ ?_ rfl <;> rw [nf, h3, h4] <;> simp

/-- Near `1`. -/
theorem lft_one {z : ℂ} (hz : ‖z - 1‖ < 1 / 3) : L.lft tD z = e.nearP L.v (tD z + L.θ) (L.ξ (pt z)).re (L.ξ (pt z)).im := by
  have h1 := (Complex.abs_re_le_norm (z - 1)).trans hz.le
  have h2 := (Complex.abs_im_le_norm (z - 1)).trans hz.le
  rw [Complex.sub_re, Complex.one_re, abs_le] at h1
  rw [Complex.sub_im, Complex.one_im, sub_zero] at h2
  have h3 : Pants.ch z = 0 := ch_zero (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
  have h4 : bx z = 1 := bx_one (by linarith)
  refine L.lft_eq ?_ ?_ L.t_v <;> rw [nf, h3, h4] <;> simp

/-- The points of the orbit at `∞`: `W₁ = B (1 + B)⁻¹ v` and `W₀ = (1 + B)⁻¹ v`. -/
def Winf (k : ℝ) : E3 := (e.U L.v * (Real.exp (e.μ * k) / (1 + Real.exp e.μ))) • e.eU + (e.S L.v * (Real.exp (-e.μ * k) / (1 + Real.exp (-e.μ)))) • e.eS

theorem t_Winf (k : ℝ) : t (L.Winf k) = 0 := by
  change e.U L.v * _ * t e.eU + e.S L.v * _ * t e.eS = 0
  rw [e.t_eU, e.t_eS]; ring

/-- Near `∞`. -/
theorem lft_infty {z : ℂ} (hz : 4 ≤ ‖z‖) : L.lft tD z = e.nearP (L.Winf (up z)) (tD z + L.θ) (L.ξ (pt z)).re (L.ξ (pt z)).im := by
  have h3 : Pants.ch z = 1 := by
    refine ch_one ?_
    by_contra h
    push Not at h
    have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith [h.1, h.2]
  have key : ∀ m : ℝ, Real.exp (m * tD z) * nf m z + bx z = Real.exp (m * up z) / (1 + Real.exp m) := fun m => by
    rw [nf, h3, one_mul, mf, ef, ← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]; ring
  refine L.lft_eq ?_ ?_ (L.t_Winf _)
  · rw [key, Winf, map_add, map_smul, map_smul, U_eU, U_eS]; simp
  · rw [key, Winf, map_add, map_smul, map_smul, S_eU, S_eS]; simp

/-- The two points are related by the group. -/
theorem Winf_smul : (∃ g : DeckGroup A, g.k = 1 ∧ g • L.Winf 0 = L.Winf 1 + (g.k : ℝ) • dt) ∧ ∃ g : DeckGroup A, g.k = 1 ∧ g • L.Winf 1 = L.Winf 0 + (g.k : ℝ) • dt := by
  have hB : ∀ a b : ℝ, mapL A (a • e.eU + b • e.eS) = (Real.exp e.μ * a) • e.eU + (Real.exp (-e.μ) * b) • e.eS := fun a b => by
    have h1 := e.map_zpow_eU 1
    have h2 := e.map_zpow_eS 1
    rw [zpow_one, Int.cast_one, one_mul] at h1 h2
    rw [map_add, map_smul, map_smul, h1, h2, smul_smul, smul_smul, mul_comm a, mul_comm b]
  have n1 : 1 + Real.exp e.μ ≠ 0 := by positivity
  have n2 : 1 + Real.exp (-e.μ) ≠ 0 := by positivity
  constructor
  · refine ⟨⟨1, 0, 0⟩, rfl, ?_⟩
    have h0 : mapL A (L.Winf 0) = L.Winf 1 := by
      rw [Winf, hB, Winf]; congr 2 <;> · simp only [mul_zero, mul_one, Real.exp_zero]; ring
    rw [DeckGroup.smul_def, zpow_one, h0]
    congr 1
    refine ext' ?_ ?_ ?_
    · change ((1 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) * t dt; rw [t_dt]; ring
    · change ((0 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) * E3.x dt; rw [x_dt]; simp
    · change ((0 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) * E3.y dt; rw [y_dt]; simp
  · obtain ⟨g, hk, hg⟩ := exists_smul_of_closed L.closed
    refine ⟨g, hk, ?_⟩
    have h0 : mapL A (L.Winf 1) + L.v = mapL A L.v + L.Winf 0 := by
      conv_lhs => rw [e.eq_of_t_eq_zero L.t_v]
      conv_rhs => rw [e.eq_of_t_eq_zero L.t_v]
      simp only [Winf, hB, mul_zero, mul_one, Real.exp_zero]
      have m1 : Real.exp e.μ * (e.U L.v * (Real.exp e.μ / (1 + Real.exp e.μ))) + e.U L.v = Real.exp e.μ * e.U L.v + e.U L.v * (1 / (1 + Real.exp e.μ)) := by field_simp; ring
      have m2 : Real.exp (-e.μ) * (e.S L.v * (Real.exp (-e.μ) / (1 + Real.exp (-e.μ)))) + e.S L.v = Real.exp (-e.μ) * e.S L.v + e.S L.v * (1 / (1 + Real.exp (-e.μ))) := by field_simp; ring
      rw [add_add_add_comm, ← add_smul, ← add_smul, m1, m2, add_smul, add_smul, add_add_add_comm]
    rw [DeckGroup.smul_def, hk, zpow_one] at hg ⊢
    have h1 := congrArg₂ (· + ·) h0 hg
    beta_reduce at h1
    have h2 : (mapL A L.v + L.v) + (mapL A (L.Winf 1) + g.shift) = (mapL A L.v + L.v) + (L.Winf 0 + ((1 : ℤ) : ℝ) • dt) := by
      rw [show mapL A L.v + L.v + (mapL A (L.Winf 1) + g.shift) = mapL A (L.Winf 1) + L.v + (mapL A L.v + g.shift) by abel, h1]; abel
    exact add_left_cancel h2

/-- **The line at `∞` closes after the time `2`.** -/
theorem closed_infty : proj (DeckGroup A) (L.Winf 1 + ((2 : ℤ) : ℝ) • dt) = proj _ (L.Winf 1) := by
  obtain ⟨⟨g, h1, h2⟩, ⟨g', h3, h4⟩⟩ := L.Winf_smul
  have a1 : proj (DeckGroup A) (L.Winf 1 + (1 : ℝ) • dt) = proj _ (L.Winf 0) := by
    rw [← proj_smul g (L.Winf 0), h2, h1, Int.cast_one]
  have a2 : proj (DeckGroup A) (L.Winf 0 + (1 : ℝ) • dt) = proj _ (L.Winf 1) := by
    rw [← proj_smul g' (L.Winf 1), h4, h3, Int.cast_one]
  refine Eq.trans ?_ a2
  have a3 := congrArg (fun q : MappingTorus A => MappingTorus.fl 1 q) a1
  beta_reduce at a3
  rw [fl_proj, fl_proj, add_assoc, ← add_smul] at a3
  rw [← a3]; norm_num

/-- The function `a` in the coordinate of the sphere. -/
theorem aM_pt (z : ℂ) : aM (pt z) = (Real.log ‖z‖ + Real.log ‖z - 1‖) / (2 * Real.pi) := by rw [aM, Zc_pt]

theorem log_norm_expPolar (x : ℝ × ℝ) : Real.log ‖expPolar x‖ = -2 * Real.pi * x.1 := by rw [GWMemoir.norm_expPolar, Real.log_exp]

/-- Large `s` make `e^{-2π(s+it)}` small. -/
theorem exists_small {c : ℝ} (hc : 0 < c) : ∃ s₁ : ℝ, ∀ x : ℝ × ℝ, s₁ ≤ x.1 → ‖expPolar x‖ < c := by
  refine ⟨(1 - Real.log c) / (2 * Real.pi), fun x hx => ?_⟩
  rw [GWMemoir.norm_expPolar, ← Real.lt_log_iff_exp_lt hc]
  rw [div_le_iff₀ (by positivity)] at hx
  linarith

variable {k : ℕ} {δ : ℝ} (hk : 2 ≤ k) (hδ : 0 ≤ δ) (hδ' : δ < 2 * Real.pi) {P : PeriodicOrbit E3 (MappingTorus A)} (hP : IsReebOrbit (mappingTorusSH A) P)
include hk hδ hδ' hP

/-- **The end at `0`.** -/
theorem end_zero (hξ : P1WiEnd k δ fun p => L.ξ (dom.polar (chP (pt 0)) p)) (hT : P.T = 1) (hpt : ∃ γ ∈ P.reps, ∃ c, γ.1 c = proj (DeckGroup A) 0) :
    ∃ γ ∈ P.reps, dom.EndRep k δ (-1) P aM L.uM (chP (pt 0)) 0 γ := by
  have hpol : ∀ x, dom.polar (chP (pt 0)) x = pt (expPolar x) := fun x => by
    change (chP (pt 0)).symm (expPolar x) = _; rw [chP, if_neg (pt_ne_inft 0), Zc_pt, Zs_symm, add_zero]
  obtain ⟨s₁, hs⟩ := exists_small (c := 1 / 3) (by norm_num)
  have hπ := Real.pi_pos
  refine e.exists_endRep (N := 1) (proj_zero 1) (Or.inr rfl) hP (by rw [hT]; simp) hpt hk (end_log ((2 * Real.pi)⁻¹ • Complex.reCLM) (-1) hδ hδ' k) (end_log ((2 * Real.pi)⁻¹ • Complex.imCLM) (-1) hδ hδ' k)
    (hξ.clm Complex.reCLM) (hξ.clm Complex.imCLM) (c₀ := L.θ) (s₁ := s₁) (fun x hx => ?_) fun x hx => ?_
  · rw [hpol, aM_pt, log_norm_expPolar, norm_sub_rev]
    change _ = -1 * ((1 : ℤ) : ℝ) * x.1 + (2 * Real.pi)⁻¹ * (Complex.log (1 + -1 * expPolar x)).re
    rw [Complex.log_re, show 1 + -1 * expPolar x = 1 - expPolar x by ring]; push_cast; field_simp
  · obtain ⟨n, hn⟩ := exists_arg_expPolar x
    rw [hpol, uM, Zc_pt, L.lft_zero (hs x hx), ← e.proj_nearP (proj_zero (-n))]
    congr 2
    change _ = -1 * ((1 : ℤ) : ℝ) * x.2 + L.θ + (2 * Real.pi)⁻¹ * (Complex.log (1 + -1 * expPolar x)).im
    rw [Complex.log_im, show 1 + -1 * expPolar x = 1 - expPolar x by ring, tD, hn]; push_cast; field_simp; ring

/-- **The end at `1`.** -/
theorem end_one (hξ : P1WiEnd k δ fun p => L.ξ (dom.polar (chP (pt 1)) p)) (hT : P.T = 1) (hpt : ∃ γ ∈ P.reps, ∃ c, γ.1 c = proj (DeckGroup A) L.v) :
    ∃ γ ∈ P.reps, dom.EndRep k δ (-1) P aM L.uM (chP (pt 1)) 0 γ := by
  have hpol : ∀ x, dom.polar (chP (pt 1)) x = pt (expPolar x + 1) := fun x => by
    change (chP (pt 1)).symm (expPolar x) = _; rw [chP, if_neg (pt_ne_inft 1), Zc_pt, Zs_symm]
  obtain ⟨s₁, hs⟩ := exists_small (c := 1 / 3) (by norm_num)
  have hπ := Real.pi_pos
  refine e.exists_endRep (N := 1) L.closed (Or.inr rfl) hP (by rw [hT]; simp) hpt hk (end_log ((2 * Real.pi)⁻¹ • Complex.reCLM) 1 hδ hδ' k) (end_log ((2 * Real.pi)⁻¹ • Complex.imCLM) 1 hδ hδ' k)
    (hξ.clm Complex.reCLM) (hξ.clm Complex.imCLM) (c₀ := L.θ + 1 / 2) (s₁ := s₁) (fun x hx => ?_) fun x hx => ?_
  · rw [hpol, aM_pt, add_sub_cancel_right, log_norm_expPolar, add_comm (expPolar x)]
    change _ = -1 * ((1 : ℤ) : ℝ) * x.1 + (2 * Real.pi)⁻¹ * (Complex.log (1 + 1 * expPolar x)).re
    rw [Complex.log_re, one_mul (expPolar x)]; push_cast; field_simp; ring
  · obtain ⟨n, hn⟩ := exists_arg_expPolar x
    obtain ⟨m, hm⟩ := exists_arg_mul (neg_ne_zero.2 one_ne_zero) (expPolar_ne_zero x)
    rw [hpol, uM, Zc_pt, L.lft_one (by rw [add_sub_cancel_right]; exact hs x hx), ← e.proj_nearP (L.proj_v (-(n + m)))]
    congr 2
    change _ = -1 * ((1 : ℤ) : ℝ) * x.2 + (L.θ + 1 / 2) + (2 * Real.pi)⁻¹ * (Complex.log (1 + 1 * expPolar x)).im
    rw [Complex.log_im, one_mul (expPolar x), tD, show 1 - (expPolar x + 1) = -1 * expPolar x by ring, hm, hn, Complex.arg_neg_one, add_comm (expPolar x)]; push_cast; field_simp; ring

/-- **The end at `∞`.** -/
theorem end_infty (hξ : P1WiEnd k δ fun p => L.ξ (dom.polar (chP inft) p)) (hT : P.T = 2) (hpt : ∃ γ ∈ P.reps, ∃ c, γ.1 c = proj (DeckGroup A) (L.Winf 1)) :
    ∃ γ ∈ P.reps, dom.EndRep k δ 1 P aM L.uM (chP inft) 0 γ := by
  have hpol : ∀ x, dom.polar (chP inft) x = pt (expPolar x)⁻¹ := fun x => by
    change (chP inft).symm (expPolar x) = _; rw [chP, if_pos rfl, pt_inv (expPolar_ne_zero x)]
  obtain ⟨s₁, hs⟩ := exists_small (c := 1 / 4) (by norm_num)
  have hπ := Real.pi_pos
  refine e.exists_endRep (N := 2) L.closed_infty (Or.inl rfl) hP (by rw [hT]; simp) hpt hk (end_log ((2 * Real.pi)⁻¹ • Complex.reCLM) (-1) hδ hδ' k) (end_log ((2 * Real.pi)⁻¹ • Complex.imCLM) (-1) hδ hδ' k)
    (hξ.clm Complex.reCLM) (hξ.clm Complex.imCLM) (c₀ := L.θ - 1 / 2) (s₁ := s₁) (fun x hx => ?_) fun x hx => ?_
  · have h0 := expPolar_ne_zero x
    have h1 : 1 - expPolar x ≠ 0 := fun h => by
      have h2 := hs x hx
      rw [← sub_eq_zero.1 h, norm_one] at h2; norm_num at h2
    rw [hpol, aM_pt, show (expPolar x)⁻¹ - 1 = (expPolar x)⁻¹ * (1 - expPolar x) by field_simp, norm_mul, norm_inv, Real.log_mul (inv_ne_zero (norm_ne_zero_iff.2 h0)) (norm_ne_zero_iff.2 h1), Real.log_inv, log_norm_expPolar]
    change _ = 1 * ((2 : ℤ) : ℝ) * x.1 + (2 * Real.pi)⁻¹ * (Complex.log (1 + -1 * expPolar x)).re
    rw [Complex.log_re, show 1 + -1 * expPolar x = 1 - expPolar x by ring]; push_cast; field_simp; ring
  · have h0 := expPolar_ne_zero x
    have h4 : 4 ≤ ‖(expPolar x)⁻¹‖ := by
      rw [norm_inv, le_inv_comm₀ (by norm_num) (norm_pos_iff.2 h0)]; linarith [hs x hx]
    obtain ⟨m, hm⟩ : ∃ m : ℤ, Complex.arg (expPolar x)⁻¹ = 2 * Real.pi * x.2 + m * (2 * Real.pi) := by
      obtain ⟨n, hn⟩ := exists_arg_expPolar x
      obtain ⟨m, hm⟩ := exists_arg_mul h0 (inv_ne_zero h0)
      rw [mul_inv_cancel₀ h0, Complex.arg_one, hn] at hm
      exact ⟨-(n + m), by push_cast; linarith⟩
    set z := (expPolar x)⁻¹ with hz
    have hmain : tD z + L.θ = 2 * x.2 + (L.θ - 1 / 2) + (2 * Real.pi)⁻¹ * (Complex.log (1 + -1 * expPolar x)).im + (1 - up z) + 2 * m := by
      rw [tD_infty (by linarith), hm, hz, inv_inv, Complex.log_im, show 1 + -1 * expPolar x = 1 - expPolar x by ring]; field_simp; ring
    rw [hpol, uM, Zc_pt, L.lft_infty h4]
    change _ = proj (DeckGroup A) (e.nearP _ (1 * ((2 : ℤ) : ℝ) * x.2 + (L.θ - 1 / 2) + (2 * Real.pi)⁻¹ * (Complex.log (1 + -1 * expPolar x)).im) (L.ξ (pt z)).re (L.ξ (pt z)).im)
    have h2 : ∀ (r : ℝ) (j : ℤ) (p q : ℝ), proj (DeckGroup A) (e.nearP (L.Winf 1) (r + 2 * j) p q) = proj _ (e.nearP (L.Winf 1) r p q) := fun r j p q => by
      have := e.proj_nearP (proj_add_mul L.closed_infty j) r p q
      rwa [Int.cast_mul, Int.cast_ofNat] at this
    have hup : up z = 1 ∨ up z = 0 := by unfold up; split_ifs <;> simp
    rcases hup with hu | hu
    · rw [hu] at hmain ⊢
      refine Eq.trans ?_ (h2 _ m _ _)
      rw [hmain]
      congr 2; push_cast; ring
    · obtain ⟨g, g1, g2⟩ := L.Winf_smul.1
      rw [hu] at hmain ⊢
      have h3 := e.proj_nearP_of_smul g2 (tD z + L.θ) (L.ξ (pt z)).re (L.ξ (pt z)).im
      refine (h3.symm.trans ?_).trans (h2 _ (m + 1) _ _)
      rw [hmain, g1]
      congr 2; push_cast; ring

end PantsLift

end EigenBasis

end SFT
