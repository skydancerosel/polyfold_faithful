import SFT.Orbit.CylinderDecayLinear
import SFT.Orbit.SmoothFamily
import GWMemoir.General.CompactnessNeckNorm
import GWMemoir.NeckNegWeight

/-!
# Convergence in the weighted spaces from convergence on compact parts and uniform decay

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the necks); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147,
Lecture 8.  The argument is ours.

* `norm_iteratedFDeriv_cut_le`: the derivatives of `a(s) f(s, t)`.
* `exists_H_of_decay`: a smooth function on the cylinder whose derivatives are at most `ε e^{-ν|s|}`, `ν > δ`, is an element of `H^{k,δ}` of norm at most `C ε`.
* `exists_H_window`: uniform convergence of all derivatives on `(-η, ℓ + η) × S¹` gives elements of `H^{k,δ}` which converge and which agree with the functions on `[0, ℓ] × S¹`.
* **`exists_tendsto_of_decay`**: functions `f_i` on `[0, ∞) × S¹` which converge on every part `[0, ℓ] × S¹` in `H^k`, and whose derivatives are at most `M e^{-μ s}`, `μ > δ`, for `s > S`, with `M`, `S`
  independent of `i`, converge in `H^{k,δ}` of the half-cylinder.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory
open scoped ContDiff
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

section Cut

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The derivatives of `a(s) f(s, t)` at a point.** -/
theorem norm_iteratedFDeriv_cut_le {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {f : ℝ × ℝ → V} {p : ℝ × ℝ} (hf : ContDiffAt ℝ ∞ f p) {k : ℕ} {K E : ℝ} (hK : 0 ≤ K) (h1 : ∀ i ≤ k, |iteratedDeriv i a p.1| ≤ K)
    (h2 : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f p‖ ≤ E) (j : ℕ) (hj : j ≤ k) : ‖iteratedFDeriv ℝ j (fun x => a x.1 • f x) p‖ ≤ 2 ^ k * K * E := by
  have hE : 0 ≤ E := (norm_nonneg _).trans (h2 0 (Nat.zero_le _))
  have ha' : ContDiff ℝ ∞ fun x : ℝ × ℝ => a x.1 := ha.comp contDiff_fst
  have h3 : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun x : ℝ × ℝ => a x.1) p‖ ≤ K := fun i hi => by
    have e : iteratedFDeriv ℝ i (fun x : ℝ × ℝ => a x.1) p = (iteratedFDeriv ℝ i a p.1).compContinuousLinearMap fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_right (f := a) ha p (by exact_mod_cast le_top)
    rw [e]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    refine (mul_le_mul (h1 i hi) (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) (Finset.prod_nonneg fun _ _ => norm_nonneg _) hK).trans_eq (mul_one _)
  refine (norm_iteratedFDeriv_smul_le_at ha'.contDiffAt hf j).trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (K * E) := Finset.sum_le_sum fun i hi => by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (h3 i (by have := Finset.mem_range.1 hi; omega)) (h2 _ (by omega)) (norm_nonneg _) hK) (Nat.cast_nonneg _)
    _ = 2 ^ j * (K * E) := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; norm_cast
    _ ≤ 2 ^ k * K * E := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) (mul_nonneg hK hE)

end Cut

variable {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

/-- **Decaying functions are elements of the weighted spaces**, with a bound for the norm. -/
theorem exists_H_of_decay (k : ℕ) {δ ν : ℝ} (hδ : 0 ≤ δ) (h : δ < ν) : ∃ C : ℝ, 0 < C ∧ ∀ (F : ℝ × ℝ → ℝ) (ε : ℝ), SmPer F → 0 ≤ ε →
    (∀ i ≤ k, ∀ x : ℝ × ℝ, ‖iteratedFDeriv ℝ i F x‖ ≤ ε * Real.exp (-(ν * |x.1|))) → ∃ u : H k hδ, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] F ∧ ‖u‖ ≤ C * ε := by
  obtain ⟨C, hC, key⟩ := exists_norm_le_of_decay k hδ h
  refine ⟨C, hC, fun F ε hF hε hb => ?_⟩
  have hc : 0 < 2 * (ν - δ) := by linarith
  have hgL : MemLp (fun x : ℝ × ℝ => Real.exp (-((ν - δ) * |x.1|))) 2 cyl := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    refine (SFT.CylDecay.integrable_exp_abs hc 0).1.congr (Eventually.of_forall fun x => ?_)
    simp only [← Real.exp_nat_mul, sub_zero]
    congr 1; push_cast; ring
  have b3 : ∀ a b, a + b ≤ k → MemLp (fun x => wt δ x * pD a b F x) 2 cyl := fun a b hab => by
    refine (hgL.const_mul ε).of_le ((continuous_wt δ).aestronglyMeasurable.mul (contDiff_pD hF.smooth _ _).continuous.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    have h1 := norm_iteratedFDeriv_pD_le hF.smooth a b 0 x
    rw [zero_add, norm_iteratedFDeriv_zero] at h1
    rw [norm_mul, Real.norm_of_nonneg (wt_pos δ x).le, Real.norm_of_nonneg (mul_nonneg hε (Real.exp_pos _).le)]
    refine (mul_le_mul_of_nonneg_left (h1.trans (hb _ hab x)) (wt_pos δ x).le).trans (le_of_eq ?_)
    rw [wt, mul_left_comm, ← Real.exp_add]; congr 2; ring
  have h0 : MemLp F 2 cyl := by have := memLp_of_weighted hδ (b3 0 0 (Nat.zero_le _)); exact this
  have hu : h0.toLp F ∈ Hsub k hδ := fun a b hab => ⟨pD a b F, (hF.hasWeakDeriv a b).congr_ae h0.coeFn_toLp.symm (ae_eq_refl _), b3 a b hab⟩
  exact ⟨(⟨_, hu⟩ : Hsub k hδ), h0.coeFn_toLp, key F ε hF.smooth hF.hasWeakDeriv hε hb _ h0.coeFn_toLp⟩

/-- The continuous representative of a smooth periodic function. -/
theorem repC_of_ae (hk : 2 ≤ k) {u : H k hδ} {F : ℝ × ℝ → ℝ} (hF : Continuous F) (hp : ∀ s t, F (s, t + 1) = F (s, t)) (h : (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] F) (p : ℝ × ℝ) :
    repC hk u (p.1, ((p.2 : ℝ) : S¹)) = F p := by
  have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) ((↑) : ℝ → S¹)) := IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  let G : ℝ × S¹ → ℝ := fun x => Periodic.lift (f := fun t => F (x.1, t)) (c := 1) (fun t => hp x.1 t) x.2
  have hG : Continuous G := by rw [← hq.continuous_comp_iff]; exact hF
  exact congrFun (repC_eq hk u hG h) (p.1, ((p.2 : ℝ) : S¹))

/-- Elements with the same representative are equal. -/
theorem H_ext_repC (hk : 2 ≤ k) {u v : H k hδ} (h : ∀ p : ℝ × ℝ, repC hk u (p.1, ((p.2 : ℝ) : S¹)) = repC hk v (p.1, ((p.2 : ℝ) : S¹))) : u = v := by
  refine H_ext_ae ?_
  filter_upwards [repC_ae hk u, repC_ae hk v] with y h1 h2
  rw [h1, h2, h]

/-- **Convergence of all derivatives on `(-η, ℓ + η) × S¹`, `η > 0`, gives converging elements of `H^{k,δ}`**, which agree with the functions on `[0, ℓ] × S¹`. -/
theorem exists_H_window (hk : 2 ≤ k) (hδ : 0 ≤ δ) {ι : Type*} {l : Filter ι} {f : ι → ℝ × ℝ → ℝ} {f₀ : ℝ × ℝ → ℝ} {ℓ η : ℝ} (hη : 0 < η)
    (hf : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) (Ioo (-η) (ℓ + η) ×ˢ univ) ∧ ∀ s t, s ∈ Ioo (-η) (ℓ + η) → f i (s, t + 1) = f i (s, t))
    (hf₀ : ContDiffOn ℝ ∞ f₀ (Ioo (-η) (ℓ + η) ×ˢ univ) ∧ ∀ s t, s ∈ Ioo (-η) (ℓ + η) → f₀ (s, t + 1) = f₀ (s, t))
    (hc : ∀ ε, 0 < ε → ∀ᶠ i in l, ∀ j ≤ k, ∀ p : ℝ × ℝ, p.1 ∈ Ioo (-η) (ℓ + η) → ‖iteratedFDeriv ℝ j (fun x => f i x - f₀ x) p‖ ≤ ε) :
    ∃ (g : ι → H k hδ) (g₀ : H k hδ), Tendsto g l (𝓝 g₀) ∧ (∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ ℓ → repC hk (g i) (p.1, ((p.2 : ℝ) : S¹)) = f i p) ∧
      ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ ℓ → repC hk g₀ (p.1, ((p.2 : ℝ) : S¹)) = f₀ p := by
  have hβ := isCutoff_stdCutoff
  set β := stdCutoff with hβd
  set a : ℝ → ℝ := fun s => β (-(4 * (s / η + 1 / 2))) * β (4 * ((s - ℓ) / η - 1 / 2)) with ha
  have has : ContDiff ℝ ∞ a := (hβ.smooth.comp (by fun_prop)).mul (hβ.smooth.comp (by fun_prop))
  have a1 : ∀ s, 0 ≤ s → s ≤ ℓ → a s = 1 := fun s h1 h2 => by
    have h3 : 0 ≤ s / η := div_nonneg h1 hη.le
    have h4 : (s - ℓ) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
    simp only [ha]; rw [hβ.one_of_le _ (by linarith), hβ.one_of_le _ (by linarith), one_mul]
  have a0 : ∀ s, s ∉ Icc (-(3 / 4 * η)) (ℓ + 3 / 4 * η) → a s = 0 := fun s hs => by
    simp only [ha]
    rcases lt_or_ge s (-(3 / 4 * η)) with h | h
    · have h1 : s / η < -(3 / 4) := by rw [div_lt_iff₀ hη]; linarith
      rw [hβ.zero_of_ge (s := -(4 * (s / η + 1 / 2))) (by linarith), zero_mul]
    · have h2 : ℓ + 3 / 4 * η < s := by by_contra h3; exact hs ⟨h, not_lt.1 h3⟩
      have h3 : 3 / 4 < (s - ℓ) / η := by rw [lt_div_iff₀ hη]; linarith
      rw [hβ.zero_of_ge (s := 4 * ((s - ℓ) / η - 1 / 2)) (by linarith), mul_zero]
  have aM : Mult k a := GWMemoir.NeckNeg.mult_of_vanish has (R := |ℓ| + η) (fun s hs => a0 s fun h => by
    have h1 : |s| ≤ |ℓ| + η := abs_le.2 ⟨by linarith [h.1, abs_nonneg ℓ], by linarith [h.2, le_abs_self ℓ]⟩
    linarith) k
  obtain ⟨K₀, hK₀⟩ := aM.bdd
  set K := max K₀ 0 with hK
  have hop : IsOpen (Ioo (-η) (ℓ + η) ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hzero : ∀ (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ), p.1 ∉ Ioo (-η) (ℓ + η) → (fun x => a x.1 • F x) =ᶠ[𝓝 p] fun _ => 0 := fun F p hp => by
    have h1 : {x : ℝ × ℝ | x.1 ∉ Icc (-(3 / 4 * η)) (ℓ + 3 / 4 * η)} ∈ 𝓝 p := (isClosed_Icc.preimage continuous_fst).isOpen_compl.mem_nhds fun h => hp ⟨by have : -(3 / 4 * η) ≤ p.1 := h.1; linarith, by have : p.1 ≤ ℓ + 3 / 4 * η := h.2; linarith⟩
    filter_upwards [h1] with x hx
    rw [a0 _ hx, zero_smul]
  have htest : ∀ F : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ F (Ioo (-η) (ℓ + η) ×ˢ univ) → (∀ s t, s ∈ Ioo (-η) (ℓ + η) → F (s, t + 1) = F (s, t)) → IsTest fun x => a x.1 • F x := fun F h1 h2 => by
    refine ⟨contDiff_iff_contDiffAt.2 fun p => ?_, fun s t => ?_, ⟨|ℓ| + η, fun s t hs => ?_⟩⟩
    · by_cases hp : p.1 ∈ Ioo (-η) (ℓ + η)
      · exact ((has.comp contDiff_fst).contDiffAt).smul (h1.contDiffAt (hop.mem_nhds ⟨hp, mem_univ _⟩))
      · exact contDiffAt_const.congr_of_eventuallyEq (hzero F p hp)
    · by_cases hs : s ∈ Ioo (-η) (ℓ + η)
      · simp only [h2 s t hs]
      · have h3 : a s • F (s, t) = 0 := (hzero F (s, t) hs).self_of_nhds
        have h4 : a s • F (s, t + 1) = 0 := (hzero F (s, t + 1) hs).self_of_nhds
        exact h4.trans h3.symm
    · change a s • F (s, t) = 0
      rw [a0 s fun h => ?_, zero_smul]
      have h1 : |s| ≤ |ℓ| + η := abs_le.2 ⟨by linarith [h.1, abs_nonneg ℓ], by linarith [h.2, le_abs_self ℓ]⟩
      linarith
  have T₀ := htest f₀ hf₀.1 hf₀.2
  have hval : ∀ {φ : ℝ × ℝ → ℝ} (h : IsTest φ), (H.val (toH k hδ h) : ℝ × ℝ → ℝ) =ᵐ[cyl] φ := fun h => (h.memLp 2).coeFn_toLp
  obtain ⟨C, hC, key⟩ := exists_norm_le_of_decay k hδ (lt_add_one δ)
  classical
  let g : ι → H k hδ := fun i => if h : IsTest fun x => a x.1 • f i x then toH k hδ h else 0
  refine ⟨g, toH k hδ T₀, ?_, ?_, fun p h1 h2 => ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    set E := Real.exp ((δ + 1) * (|ℓ| + η)) with hE
    set θ := ε / (2 * C * (2 ^ k * (K + 1)) * E) with hθ
    have hK0 : 0 ≤ K := le_max_right _ _
    have hE0 : 0 < E := Real.exp_pos _
    have hθ0 : 0 < θ := by positivity
    filter_upwards [hf, hc θ hθ0] with i h1 h2
    have Ti := htest (f i) h1.1 h1.2
    have e : g i = toH k hδ Ti := dif_pos Ti
    rw [dist_zero_right, norm_norm, e]
    have h3 : ∀ j ≤ k, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j (fun x => a x.1 • f i x - a x.1 • f₀ x) p‖ ≤ 2 ^ k * (K + 1) * θ * E * Real.exp (-((δ + 1) * |p.1|)) := fun j hj p => by
      by_cases hp : p.1 ∈ Ioo (-η) (ℓ + η)
      · have e1 : (fun x => a x.1 • f i x - a x.1 • f₀ x) = fun x => a x.1 • (f i x - f₀ x) := funext fun x => (smul_sub _ _ _).symm
        rw [e1]
        have hp' : p ∈ Ioo (-η) (ℓ + η) ×ˢ (univ : Set ℝ) := ⟨hp, mem_univ _⟩
        refine (norm_iteratedFDeriv_cut_le has ((h1.1.contDiffAt (hop.mem_nhds hp')).sub (hf₀.1.contDiffAt (hop.mem_nhds hp'))) (K := K + 1) (E := θ) (by positivity)
          (fun i hi => (hK₀ i hi _).trans ((le_max_left _ _).trans (by linarith))) (fun i hi => h2 i hi p hp) j hj).trans ?_
        rw [mul_assoc (2 ^ k * (K + 1) * θ)]
        refine le_mul_of_one_le_right (by positivity) ?_
        rw [hE, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have h5 : |p.1| ≤ |ℓ| + η := abs_le.2 ⟨by linarith [hp.1, abs_nonneg ℓ], by linarith [hp.2, le_abs_self ℓ]⟩
        nlinarith
      · have e1 : (fun x => a x.1 • f i x - a x.1 • f₀ x) =ᶠ[𝓝 p] fun _ => 0 := by
          filter_upwards [hzero (f i) p hp, hzero f₀ p hp] with x h5 h6
          exact (congrArg₂ (· - ·) h5 h6).trans (sub_zero _)
        rw [(e1.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero_fun]
        simp only [Pi.zero_apply, norm_zero]; positivity
    have h4 := key _ _ (Ti.smooth.sub T₀.smooth) (SmPer.hasWeakDeriv ⟨Ti.smooth.sub T₀.smooth, fun s t => by rw [Ti.periodic, T₀.periodic]⟩) (by positivity) h3 (toH k hδ Ti - toH k hδ T₀) (by
      filter_upwards [val_sub_ae (toH k hδ Ti) (toH k hδ T₀), hval Ti, hval T₀] with x h5 h6 h7
      rw [h5, h6, h7])
    refine h4.trans_lt ?_
    have : C * (2 ^ k * (K + 1) * θ * E) = ε / 2 := by rw [hθ]; field_simp
    rw [this]; linarith
  · filter_upwards [hf] with i h1 p h2 h3
    have Ti := htest (f i) h1.1 h1.2
    have e : g i = toH k hδ Ti := dif_pos Ti
    rw [e, repC_of_ae hk Ti.smooth.continuous Ti.periodic (hval Ti), a1 _ h2 h3, one_smul]
  · rw [repC_of_ae hk T₀.smooth.continuous T₀.periodic (hval T₀), a1 _ h1 h2, one_smul]

/-- **Convergence on compact parts and uniform exponential decay give convergence in the weighted norm of the half-cylinder.** -/
theorem exists_tendsto_of_decay (hk : 2 ≤ k) (hδ : 0 ≤ δ) {μ : ℝ} (h : δ < μ) {ι : Type*} {l : Filter ι} {f : ι → ℝ × ℝ → ℝ} {u₀ : H k hδ} {S M : ℝ}
    (tail : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) (Ioi S ×ˢ univ) ∧ (∀ s t, S < s → f i (s, t + 1) = f i (s, t)) ∧
      ∀ j ≤ k, ∀ p : ℝ × ℝ, S < p.1 → ‖iteratedFDeriv ℝ j (f i) p‖ ≤ M * Real.exp (-(μ * p.1)))
    (loc : ∀ ℓ : ℝ, ∃ (g : ι → H k hδ) (g₀ : H k hδ), Tendsto g l (𝓝 g₀) ∧ (∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ ℓ → repC hk (g i) (p.1, ((p.2 : ℝ) : S¹)) = f i p) ∧
      ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ ℓ → repC hk g₀ (p.1, ((p.2 : ℝ) : S¹)) = repC hk u₀ (p.1, ((p.2 : ℝ) : S¹))) :
    ∃ (u : ι → H k hδ) (u' : H k hδ), Tendsto u l (𝓝 u') ∧ (∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → repC hk (u i) (p.1, ((p.2 : ℝ) : S¹)) = f i p) ∧
      ∀ p : ℝ × ℝ, 0 ≤ p.1 → repC hk u' (p.1, ((p.2 : ℝ) : S¹)) = repC hk u₀ (p.1, ((p.2 : ℝ) : S¹)) := by
  have hβ := isCutoff_stdCutoff
  set β := stdCutoff with hβd
  have hμ0 : 0 < μ := hδ.trans_lt h
  -- the cut-off `φ = 0` for `s ≤ c - 1` and `φ = 1` for `s ≥ c + 1`
  set c : ℝ := max S 0 + 2 with hc
  have hcS : S + 1 < c := by have := le_max_left S 0; linarith
  have hc0 : 2 ≤ c := by have := le_max_right S 0; linarith
  set φ : ℝ → ℝ := fun s => 1 - βa β (2 * c) s with hφ
  have hφM : Mult k φ := m2 hβ (2 * c) k
  have φ0 : ∀ s, s ≤ c - 1 → φ s = 0 := fun s hs => by rw [hφ]; simp only; rw [βa_one hβ (by linarith), sub_self]
  obtain ⟨K₀, hK₀⟩ := hφM.bdd
  obtain ⟨K₁, hK₁0, hK₁⟩ := chi_bdd k
  set K := max K₀ 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  have hK₀' : ∀ i ≤ k, ∀ s, |iteratedDeriv i φ s| ≤ K := fun i hi s => (hK₀ i hi s).trans (le_max_left _ _)
  set M₀ := |M| with hM₀
  set M₁ : ℝ := 2 ^ k * K * M₀ with hM₁
  have hM₁0 : 0 ≤ M₁ := by positivity
  set F : ι → ℝ × ℝ → ℝ := fun i x => φ x.1 • f i x with hF
  have hop : IsOpen (Ioi S ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have Fz : ∀ i (p : ℝ × ℝ), p.1 < c - 1 → F i =ᶠ[𝓝 p] fun _ => 0 := fun i p hp => by
    filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds (show p.1 < c - 1 from hp)] with x hx
    change φ x.1 • f i x = 0
    rw [φ0 _ (le_of_lt hx), zero_smul]
  have good : ∀ᶠ i in l, SmPer (F i) ∧ ∀ j ≤ k, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j (F i) p‖ ≤ M₁ * Real.exp (-(μ * |p.1|)) := by
    filter_upwards [tail] with i hi
    obtain ⟨h1, h2, h3⟩ := hi
    refine ⟨⟨contDiff_iff_contDiffAt.2 fun p => ?_, fun s t => ?_⟩, fun j hj p => ?_⟩
    · rcases lt_or_ge p.1 (c - 1) with hp | hp
      · exact contDiffAt_const.congr_of_eventuallyEq (Fz i p hp)
      · exact ((hφM.smooth.comp contDiff_fst).contDiffAt).smul (h1.contDiffAt (hop.mem_nhds ⟨by change S < p.1; linarith, mem_univ _⟩))
    · rcases lt_or_ge s (c - 1) with hp | hp
      · rw [(Fz i (s, t) hp).self_of_nhds, (Fz i (s, t + 1) hp).self_of_nhds]
      · simp only [hF, h2 s t (by linarith)]
    · rcases lt_or_ge p.1 (c - 1) with hp | hp
      · rw [((Fz i p hp).iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero_fun]
        simp only [Pi.zero_apply, norm_zero]; positivity
      · have hpS : S < p.1 := by linarith
        refine (norm_iteratedFDeriv_cut_le hφM.smooth (h1.contDiffAt (hop.mem_nhds ⟨hpS, mem_univ _⟩)) (E := M₀ * Real.exp (-(μ * p.1))) hK0 (fun i hi => hK₀' i hi _)
          (fun j hj => (h3 j hj p hpS).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)) j hj).trans (le_of_eq ?_)
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ p.1), hM₁]; ring
  -- the elements for `φ f_i`
  obtain ⟨C₁, -, hC₁⟩ := exists_H_of_decay k hδ h
  set ν := (δ + μ) / 2 with hν
  have hν1 : δ < ν := by linarith
  have hν2 : ν < μ := by linarith
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_H_of_decay k hδ hν1
  classical
  let t : ι → H k hδ := fun i => if h : ∃ u : H k hδ, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] F i then h.choose else 0
  have ht : ∀ᶠ i in l, (H.val (t i) : ℝ × ℝ → ℝ) =ᵐ[cyl] F i := by
    filter_upwards [good] with i hi
    have h1 : ∃ u : H k hδ, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] F i := by
      obtain ⟨u, hu, -⟩ := hC₁ (F i) M₁ hi.1 hM₁0 hi.2; exact ⟨u, hu⟩
    have e : t i = h1.choose := dif_pos h1
    rw [e]; exact h1.choose_spec
  -- the part far out is uniformly small
  have hfar : ∀ᶠ i in l, ∀ n : ℕ, ‖t i - mulHL (chi n) (chi_mult k n) (t i)‖ ≤ C₂ * (2 ^ k * (K₁ + 1) * M₁ * Real.exp (-((μ - ν) * n))) := by
    filter_upwards [good, ht] with i hi hti n
    set ψ : ℝ → ℝ := fun s => 1 - chi n s with hψ
    have hψs : ContDiff ℝ ∞ ψ := contDiff_const.sub (chi_smooth n)
    have hψb : ∀ j ≤ k, ∀ s, |iteratedDeriv j ψ s| ≤ K₁ + 1 := fun j hj s => by
      have e : iteratedDeriv j ψ s = iteratedDeriv j (fun _ => (1 : ℝ)) s - iteratedDeriv j (chi n) s :=
        iteratedDeriv_fun_sub (contDiffAt_const.of_le le_top) ((chi_smooth n).contDiffAt.of_le (by exact_mod_cast le_top))
      rw [e]
      refine (abs_sub _ _).trans ?_
      have h1 : |iteratedDeriv j (fun _ : ℝ => (1 : ℝ)) s| ≤ 1 := by
        rw [iteratedDeriv_const]; split_ifs <;> simp
      linarith [hK₁ n j hj s]
    have h1 : SmPer fun x => ψ x.1 • F i x := ⟨(hψs.comp contDiff_fst).smul hi.1.smooth, fun s t => by simp only [hi.1.periodic]⟩
    have h2 : ∀ j ≤ k, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j (fun x => ψ x.1 • F i x) p‖ ≤ 2 ^ k * (K₁ + 1) * M₁ * Real.exp (-((μ - ν) * n)) * Real.exp (-(ν * |p.1|)) := fun j hj p => by
      rcases lt_or_ge |p.1| n with hp | hp
      · have e1 : (fun x : ℝ × ℝ => ψ x.1 • F i x) =ᶠ[𝓝 p] fun _ => 0 := by
          filter_upwards [(isOpen_Iio.preimage (continuous_abs.comp continuous_fst)).mem_nhds (show |p.1| < n from hp)] with x hx
          rw [hψ]; simp only
          rw [chi_one (le_of_lt hx), sub_self, zero_smul]
        rw [(e1.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero_fun]
        simp only [Pi.zero_apply, norm_zero]; positivity
      · refine (norm_iteratedFDeriv_cut_le hψs hi.1.smooth.contDiffAt (by positivity) (fun j hj => hψb j hj _) (fun j hj => hi.2 j hj p) j hj).trans ?_
        rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add, mul_assoc (2 ^ k * (K₁ + 1)) M₁]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM₁0) (by positivity)
        nlinarith
    obtain ⟨w, hw, hwn⟩ := hC₂ _ _ h1 (by positivity) h2
    have e : t i - mulHL (chi n) (chi_mult k n) (t i) = w := H_ext_ae (by
      filter_upwards [val_sub_ae (t i) (mulHL (chi n) (chi_mult k n) (t i)), val_mulHL (chi n) (chi_mult k n) (t i), hti, hw] with x h3 h4 h5 h6
      have h4' : H.val (mulHL (chi n) (chi_mult k n) (t i)) x = chi n x.1 * H.val (t i) x := h4
      rw [h3, h4', h6, h5, hψ]; simp only [smul_eq_mul]; ring)
    rw [e]; exact hwn
  -- convergence of `φ f_i`
  have hlim : Tendsto t l (𝓝 (mulHL φ hφM u₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 : Tendsto (fun n : ℕ => mulHL (chi n) (chi_mult k n) (mulHL φ hφM u₀)) atTop (𝓝 (mulHL φ hφM u₀)) := tendsto_cut _
    have h2 : Tendsto (fun n : ℕ => C₂ * (2 ^ k * (K₁ + 1) * M₁ * Real.exp (-((μ - ν) * n)))) atTop (𝓝 (C₂ * (2 ^ k * (K₁ + 1) * M₁ * 0))) :=
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 hν2))).const_mul _).const_mul _
    rw [mul_zero, mul_zero] at h2
    obtain ⟨n, h3, h4⟩ := ((Metric.tendsto_nhds.1 h1 (ε / 3) (by positivity)).and (h2.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)))).exists
    obtain ⟨g, g₀, hg, hgf, hg₀⟩ := loc (2 * ((n : ℝ) + 1) + 1)
    set T : H k hδ →L[ℝ] H k hδ := (mulHL (chi n) (chi_mult k n)).comp (mulHL φ hφM) with hT
    have ez : ∀ s : ℝ, ¬(0 ≤ s ∧ s ≤ 2 * ((n : ℝ) + 1) + 1) → chi n s * φ s = 0 := fun s hs => by
      rcases lt_or_ge s 0 with h5 | h5
      · rw [φ0 s (by linarith), mul_zero]
      · have h6 : 2 * ((n : ℝ) + 1) < |s| := by rw [abs_of_nonneg h5]; by_contra h7; exact hs ⟨h5, by linarith⟩
        have h7 := chi_deriv_zero_out n 0 h6
        rw [iteratedDeriv_zero] at h7; rw [h7, zero_mul]
    have e0 : T g₀ = mulHL (chi n) (chi_mult k n) (mulHL φ hφM u₀) := H_ext_repC hk fun p => by
      change repC hk (mulHL (chi n) (chi_mult k n) (mulHL φ hφM g₀)) _ = _
      rw [repC_mulHL, repC_mulHL, repC_mulHL, repC_mulHL, ← mul_assoc, ← mul_assoc]
      by_cases hp : 0 ≤ p.1 ∧ p.1 ≤ 2 * ((n : ℝ) + 1) + 1
      · rw [hg₀ p hp.1 hp.2]
      · rw [ez _ hp, zero_mul, zero_mul]
    have h5 : Tendsto (fun i => T (g i)) l (𝓝 (mulHL (chi n) (chi_mult k n) (mulHL φ hφM u₀))) := by
      rw [← e0]; exact (T.continuous.tendsto _).comp hg
    filter_upwards [hfar, ht, hgf, good, Metric.tendsto_nhds.1 h5 (ε / 3) (by positivity)] with i h6 h7 h8 h9 h10
    have e1 : T (g i) = mulHL (chi n) (chi_mult k n) (t i) := H_ext_repC hk fun p => by
      change repC hk (mulHL (chi n) (chi_mult k n) (mulHL φ hφM (g i))) _ = _
      rw [repC_mulHL, repC_mulHL, repC_mulHL, repC_of_ae hk h9.1.smooth.continuous h9.1.periodic h7, ← mul_assoc]
      change _ = chi n p.1 * (φ p.1 * f i p)
      rw [← mul_assoc]
      by_cases hp : 0 ≤ p.1 ∧ p.1 ≤ 2 * ((n : ℝ) + 1) + 1
      · rw [h8 p hp.1 hp.2]
      · rw [ez _ hp, zero_mul, zero_mul]
    rw [e1] at h10
    have h11 := h6 n
    rw [← dist_eq_norm] at h11
    calc dist (t i) (mulHL φ hφM u₀) ≤ _ := dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add (h11.trans_lt h4) h10) h3
      _ = ε := by ring
  -- the part near the finite end
  obtain ⟨g, g₀, hg, hgf, hg₀⟩ := loc (c + 1)
  have hχM : Mult k fun s => βa β (2 * c) s := m1 hβ (2 * c) k
  refine ⟨fun i => mulHL _ hχM (g i) + t i, mulHL _ hχM g₀ + mulHL φ hφM u₀, (((mulHL _ hχM).continuous.tendsto _).comp hg).add hlim, ?_, fun p hp => ?_⟩
  · filter_upwards [ht, hgf, good] with i h1 h2 h3 p hp
    rw [repC_add, Pi.add_apply, repC_mulHL, repC_of_ae hk h3.1.smooth.continuous h3.1.periodic h1]
    change βa β (2 * c) p.1 * _ + (1 - βa β (2 * c) p.1) * f i p = f i p
    rcases le_or_gt p.1 (c + 1) with h4 | h4
    · rw [h2 p hp h4]; ring
    · rw [βa_zero hβ (by linarith)]; ring
  · rw [repC_add, Pi.add_apply, repC_mulHL, repC_mulHL]
    change βa β (2 * c) p.1 * _ + (1 - βa β (2 * c) p.1) * _ = _
    rcases le_or_gt p.1 (c + 1) with h4 | h4
    · rw [hg₀ p hp h4]; ring
    · rw [βa_zero hβ (by linarith)]; ring

end SFT
