import SFT.Examples.PantsEnergy
import SFT.Building.FilledCollarPoint
import SFT.Building.IndexCloseDense
import SFT.Invariance.ConstSphereIndex
import SFT.SectionIndex.PieceIndex

/-!
# The solution on the pair of pants

The equation of `PantsEnergy.lean` is `(∂̄ + A) ξ = -ρ_v` for the operator of `PantsOperator.lean` on the decaying sections over the sphere with three punctures, as in Fish–Hofer, *Lectures on Polyfolds
and Symplectic Field Theory* (arXiv 1808.07147), §3.1.

* `bform r s`: the form `ρ_v` for `v = (r, s)`; `isSmoothF_bform`: it extends smoothly over the sphere.
* **`isSol_of_cr`**: smooth decaying solutions of `(∂̄ + A) ξ = -ρ_v` are solutions in the sense of `IsSol`.
* **`ker_and_index`**: `∂̄ + A` is injective, and its index is `-1`.
* **`exists_solution`**: for `a b < 0` there is a shift `θ` and a solution for `(e^{-μθ} a, e^{μθ} b)`; the area is `-(e^μ - 1)/(e^μ + 1) · a b`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Pants

open EndSystem EndSystem.EndBundle

/-! ## 1. The inhomogeneous term -/

/-- `ρ_v(∂_x)`. -/
def rho (μ r s : ℝ) (z : ℂ) : ℂ := (1 / 2 : ℝ) • (((r * ff μ z 1 - s * ff (-μ) z Complex.I : ℝ) : ℂ) + ((r * ff μ z Complex.I + s * ff (-μ) z 1 : ℝ) : ℂ) * Complex.I)

lemma contDiff_rho (μ r s : ℝ) : ContDiff ℝ ∞ (rho μ r s) := by
  have h1 := contDiff_ff μ
  have h2 := contDiff_ff (-μ)
  have k : ∀ v, ContDiff ℝ ∞ (fun z => ff μ z v) ∧ ContDiff ℝ ∞ fun z => ff (-μ) z v := fun v => ⟨h1.clm_apply contDiff_const, h2.clm_apply contDiff_const⟩
  have a1 : ContDiff ℝ ∞ fun z => r * ff μ z 1 - s * ff (-μ) z Complex.I := (contDiff_const.mul (k _).1).sub (contDiff_const.mul (k _).2)
  have a2 : ContDiff ℝ ∞ fun z => r * ff μ z Complex.I + s * ff (-μ) z 1 := (contDiff_const.mul (k _).1).add (contDiff_const.mul (k _).2)
  exact ((Complex.ofRealCLM.contDiff.comp a1).add ((Complex.ofRealCLM.contDiff.comp a2).mul contDiff_const)).const_smul _

lemma rho_zero {μ r s : ℝ} {z : ℂ} (h1 : ff μ z = 0) (h2 : ff (-μ) z = 0) : rho μ r s z = 0 := by simp [rho, h1, h2]

/-- **The form `ρ_v`** on the sphere. -/
def bform (μ r s : ℝ) (y : dom.S) : E2 →L[ℝ] ℂ :=
  open Classical in if y ∈ punct then 0 else (ContinuousLinearMap.mul ℝ ℂ (rho μ r s (Zc y))) ∘L Complex.conjCLE.toContinuousLinearMap ∘L dom.dφ Zc y

lemma bform_off (μ r s : ℝ) {y : dom.S} (h : y ∉ punct) (v : E2) : bform μ r s y v = rho μ r s (Zc y) * (starRingEnd ℂ) (dom.dφ Zc y v) := by rw [bform, if_neg h]; rfl

lemma bform_on (μ r s : ℝ) {y : dom.S} (h : y ∈ punct) : bform μ r s y = 0 := by rw [bform, if_pos h]

lemma bform_comb (μ r s : ℝ) (y : dom.S) : bform μ r s y = r • bform μ 1 0 y + s • bform μ 0 1 y := by
  by_cases h : y ∈ punct
  · rw [bform_on μ r s h, bform_on μ 1 0 h, bform_on μ 0 1 h, smul_zero, smul_zero, add_zero]
  · ext v
    have e : rho μ r s (Zc y) = r • rho μ 1 0 (Zc y) + s • rho μ 0 1 (Zc y) := by
      simp only [rho, Complex.real_smul]; push_cast; ring
    rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, bform_off _ _ _ h, bform_off _ _ _ h, bform_off _ _ _ h, e, add_mul, smul_mul_assoc, smul_mul_assoc]

/-- The form is `0` near the punctures. -/
lemma bform_near (μ r s : ℝ) {x : dom.S} (hx : x ∈ punct) : ∀ᶠ y in 𝓝 x, bform μ r s y = 0 := by
  have key : ∀ y, (y ≠ inft → rho μ r s (Zc y) = 0) → bform μ r s y = 0 := fun y h => by
    by_cases hy : y ∈ punct
    · exact bform_on _ _ _ hy
    · ext v
      rw [bform_off _ _ _ hy, h fun h2 => hy (by rw [h2]; simp [punct]), zero_mul]; rfl
  have fin : ∀ c : ℂ, c = 0 ∨ c = 1 → ∀ᶠ y in 𝓝 (pt c), bform μ r s y = 0 := fun c hc => by
    have h1 : Tendsto Zc (𝓝 (pt c)) (𝓝 c) := by
      have := (Zc.continuousAt (pt_mem c)).tendsto
      rwa [Zc_pt] at this
    filter_upwards [h1.eventually ((ff_near hc μ).and (ff_near hc (-μ)))] with y hy
    exact key y fun _ => rho_zero hy.1 hy.2
  rcases hx with rfl | rfl | rfl
  · exact fin 0 (Or.inl rfl)
  · exact fin 1 (Or.inr rfl)
  · have h1 : IsCompact (pt '' closedBall (0 : ℂ) 6) := by
      rw [show pt = Zc.symm from funext fun z => (Zc_symm z).symm]
      exact (isCompact_closedBall _ _).image_of_continuousOn (Zc.continuousOn_symm.mono (by rw [Zc_target]; exact subset_univ _))
    filter_upwards [h1.isClosed.isOpen_compl.mem_nhds (by rintro ⟨z, -, h⟩; exact pt_ne_inft z h)] with y hy
    refine key y fun h => ?_
    have h2 : 3 < |(Zc y).re| ∨ 3 < |(Zc y).im| := by
      by_contra hc
      push Not at hc
      refine hy ⟨Zc y, mem_closedBall_zero_iff.2 ?_, pt_Zc h⟩
      linarith [Complex.norm_le_abs_re_add_abs_im (Zc y), hc.1, hc.2]
    exact rho_zero (ff_eq_zero _ h2) (ff_eq_zero _ h2)

variable (d : ℕ → dom.S → ℝ) (h0 : ∀ x, 0 < d 0 x) (hm : ∀ x, StrictMono fun m => d m x) (h2 : ∀ m x, d m x < 2 * Real.pi)

theorem isSmoothF_bform (μ r s : ℝ) : IsSmoothF (sys d h0 hm h2) (bform μ r s) := by
  refine ⟨⟨fun y hy v => ?_, fun y hy => bform_on _ _ _ (by rwa [sys_pts] at hy)⟩, fun y => ?_⟩
  · rw [sys_pts] at hy
    obtain ⟨z, -, -, rfl⟩ := not_punct.1 hy
    have e : dom.dφ Zc (pt z) (dom.j.J (pt z) v) = Complex.I * dom.dφ Zc (pt z) v := (hol_Zc.2.2 _ (pt_mem z)).2 v
    rw [bform_off _ _ _ hy, bform_off _ _ _ hy, e, triv_K, smul_eq_mul, map_mul, Complex.conj_I]
    ring
  · by_cases hy : y ∈ punct
    · refine ⟨chP y, (exists_end hy).1, fun _ => 0, Eventually.of_forall fun _ => contMDiffAt_const, ?_⟩
      filter_upwards [bform_near μ r s hy] with z hz _
      rw [hz]; rfl
    · obtain ⟨z, hz0, hz1, rfl⟩ := not_punct.1 hy
      refine ⟨Zs z, hol_Zs z, fun y => rho μ r s (Zc y), ?_, ?_⟩
      · filter_upwards [Zc.open_source.mem_nhds (pt_mem z)] with w hw
        exact (contDiff_rho μ r s).contMDiff.contMDiffAt.comp w (hol_Zc.smooth _ hw)
      · filter_upwards [Zc.open_source.mem_nhds (pt_mem z)] with w hw hw'
        rw [sys_pts] at hw'
        rw [bform_off _ _ _ hw', dφ_vec_Zs z hw, map_one, mul_one]

/-! ## 2. The equation -/

variable {d h0 hm h2}

/-- **Smooth solutions of `(∂̄ + A) ξ = -ρ_v`.** -/
theorem isSol_of_cr {μ r s : ℝ} {ξ : dom.S → ℂ} (h1 : ∀ y ∉ punct, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ ξ y) (h3 : ∀ x ∈ punct, ∃ δ : ℝ, 0 < δ ∧ P1WiEnd 3 δ fun p => ξ (dom.polar (chP x) p))
    (h4 : ∀ y ∉ punct, (triv (sys d h0 hm h2) ℂ).cr (term μ) ξ y = -bform μ r s y) : IsSol μ r s ξ := by
  refine ⟨h1, h3, fun z hz0 hz1 => ?_⟩
  have hz : pt z ∉ punct := not_punct.2 ⟨z, hz0, hz1, rfl⟩
  have hsm : ContDiffAt ℝ ∞ (fun z => ξ (pt z)) z := by
    have k2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ Zc.symm z := hol_Zc.smooth_symm z (by rw [Zc_target]; trivial)
    rw [show pt = Zc.symm from funext fun z => (Zc_symm z).symm]
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := ξ) z (by rw [Zc_symm]; exact h1 _ hz) k2)
  have hd := hsm.differentiableAt (by simp)
  obtain ⟨v, hv⟩ := areaMD_surjective (X := Xs) hol_Zc.holChart (pt_mem z) 1
  have hv' : dom.dφ Zc (pt z) v = 1 := hv
  have e : dom.dφ Zc (pt z) (dom.j.J (pt z) v) = Complex.I := ((hol_Zc.2.2 _ (pt_mem z)).2 v).trans (by rw [show (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) Zc (pt z) v) = 1 from hv', mul_one])
  have e2 : ∀ w, dom.d ξ (pt z) w = fderiv ℝ (fun z => ξ (pt z)) z (dom.dφ Zc (pt z) w) := fun w => by
    refine (areaMD_comp_chart (X := Xs) (κ := Zc) (g := ξ) (G := fun z => ξ (pt z)) hol_Zc.holChart (pt_mem z) ((Zc_pt z).symm ▸ hd) ?_ w).trans
      (congrArg (fun u => fderiv ℝ (fun z => ξ (pt z)) u (dom.dφ Zc (pt z) w)) (Zc_pt z))
    refine Filter.mem_of_superset (Zc.open_source.mem_nhds (pt_mem z)) fun y hy => ?_
    exact congrArg ξ (pt_Zc (mem_Zc.1 hy)).symm
  have h5 := DFunLike.congr_fun (h4 _ hz) v
  have hz' : pt z ∉ (sys d h0 hm h2).pts := by rwa [sys_pts]
  rw [cr_off _ _ hz', _root_.add_apply, dbar_apply _ _ hz', triv_P, triv_K, term_apply, e2, e2, e, hv', Zc_pt, _root_.neg_apply, bform_off _ _ _ hz, hv', Zc_pt, map_one (starRingEnd ℂ), mul_one,
    mul_one, rho, smul_eq_mul] at h5
  have r1 : ∀ v, fderiv ℝ (fun z => (ξ (pt z)).re) z v = (fderiv ℝ (fun z => ξ (pt z)) z v).re := fun v => by
    have : HasFDerivAt (fun z => (ξ (pt z)).re) _ z := Complex.reCLM.hasFDerivAt.comp z hd.hasFDerivAt
    rw [this.fderiv]; rfl
  have r2 : ∀ v, fderiv ℝ (fun z => (ξ (pt z)).im) z v = (fderiv ℝ (fun z => ξ (pt z)) z v).im := fun v => by
    have : HasFDerivAt (fun z => (ξ (pt z)).im) _ z := Complex.imCLM.hasFDerivAt.comp z hd.hasFDerivAt
    rw [this.fderiv]; rfl
  have t1 : dt z 1 = (gz z).im := by rw [dt_apply, mul_one]
  have t2 : dt z Complex.I = (gz z).re := by rw [dt_apply]; simp
  have a1 := congrArg Complex.re h5
  have a2 := congrArg Complex.im h5
  simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im] at a1 a2
  simp only [al, _root_.add_apply, _root_.smul_apply, smul_eq_mul, r1, r2, t1, t2]
  constructor <;> linarith

/-! ## 3. The index and the kernel -/

/-- The smooth decaying sections over the sphere with the three punctures. -/
abbrev Dom3 (d : ℕ → dom.S → ℝ) (h0 : ∀ x, 0 < d 0 x) (hm : ∀ x, StrictMono fun m => d m x) (h2 : ∀ m x, d m x < 2 * Real.pi) : ScBanach := sec (isMatched_triv (sys d h0 hm h2) ℂ) (2 + 1) (le_rfl.trans (Nat.le_succ 2))

/-- The forms. -/
abbrev Cod3 (d : ℕ → dom.S → ℝ) (h0 : ∀ x, 0 < d 0 x) (hm : ∀ x, StrictMono fun m => d m x) (h2 : ∀ m x, d m x < 2 * Real.pi) : ScBanach := (triv (sys d h0 hm h2) ℂ).sp 2 le_rfl

lemma ncard_punct : punct.ncard = 3 := by
  have h01 : pt 0 ≠ pt 1 := fun h => zero_ne_one (pt_inj h)
  rw [punct, ncard_insert_of_notMem, ncard_pair (pt_ne_inft 1)]
  simp only [mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨h01, pt_ne_inft 0⟩

lemma sys_Γ : (sys d h0 hm h2).Γ = punct := rfl

lemma halfEuler_dom : halfEuler (univ : Set dom.S) = 1 := by
  have h := Building.nodalEuler_sphere
  rw [NodedSurface.nodalEuler, nodalPts_spheres, empty_inter, ncard_empty] at h
  push_cast at h
  linarith

/-- **An operator on a level at an element of all levels.** -/
lemma mem_all {μ : ℝ} (hμ : 0 < μ) (hμ' : ∀ m, ∀ x ∈ punct, d m x < μ * |limP x|) {D : ScOperator (Dom3 d h0 hm h2) (Cod3 d h0 hm h2)}
    (hD : ∀ m v y, (triv (sys d h0 hm h2) ℂ).ev le_rfl m y (D m v) = (triv (sys d h0 hm h2) ℂ).cr (term μ) (fun z => sev (isMatched_triv (sys d h0 hm h2) ℂ) (le_rfl.trans (Nat.le_succ 2)) m z v) y)
    {v : (Dom3 d h0 hm h2) 0} {r s : ℝ} (hv : ∀ y, (triv (sys d h0 hm h2) ℂ).ev le_rfl 0 y (D 0 v) = -bform μ r s y) :
    let ξ := fun z => sev (isMatched_triv (sys d h0 hm h2) ℂ) (le_rfl.trans (Nat.le_succ 2)) 0 z v
    IsSol μ r s ξ ∧ ∀ x ∈ punct, ξ x = 0 ∧ ∀ m, P1WiEnd (3 + m) (d m x) fun p => ξ (dom.polar (chP x) p) := by
  intro ξ
  have hA := isZeroOrder_term d h0 hm h2 μ
  have hadm := adm_loops d h0 hm h2 (μ := μ) fun m x hx => (hμ' m x hx).trans_eq (by rw [abs_of_pos hμ])
  have hF := (isScFredholm_of_ends (isMatched_triv (sys d h0 hm h2) ℂ) hA le_rfl ((hasLoops_term d h0 hm h2 μ).isAsymptotic hadm) hD).1
  have hall : ∀ m, ∃ x : (Dom3 d h0 hm h2) m, (Dom3 d h0 hm h2).toBase m x = v := fun m => by
    have h3 : (fun y => -bform μ r s y) ∈ (triv (sys d h0 hm h2) ℂ).forms 2 m := by
      have h4 := ((isSmoothF_bform d h0 hm h2 μ r s).smul (-1)).mem_forms (ℓ := 2) (m := m) (by omega)
      have h5 : (-1 : ℝ) • bform μ r s = fun y => -bform μ r s y := funext fun y => neg_one_smul ℝ _
      rwa [h5] at h4
    obtain ⟨w, hw⟩ := exists_form (hℓ := le_rfl) _ h3
    refine hF.isRegularizing m v ⟨w, (triv (sys d h0 hm h2) ℂ).ev_inj fun y => ?_⟩
    rw [hv, ← hw, ev_base]
  choose x₀ hx₀ using hall
  have hx0 : x₀ 0 = v := sev_inj _ fun y => by rw [← hx₀ 0, sev_base]
  have hx : ∀ m, (Dom3 d h0 hm h2).toBase m (x₀ m) = x₀ 0 := fun m => (hx₀ m).trans hx0.symm
  have hev : ∀ m z, sev (isMatched_triv (sys d h0 hm h2) ℂ) (le_rfl.trans (Nat.le_succ 2)) m z (x₀ m) = ξ z := fun m z => by
    rw [← sev_base, hx₀]
  have hend : ∀ x ∈ punct, ξ x = 0 ∧ ∀ m, P1WiEnd (3 + m) (d m x) fun p => ξ (dom.polar (chP x) p) := fun x hx => by
    have h3 : ξ x = 0 := (mem_maps.1 (sev_mem _ v).1).2.1 x hx
    refine ⟨h3, fun m => ?_⟩
    have h4 := end_of_mem (sev_mem (isMatched_triv (sys d h0 hm h2) ℂ) (x₀ m)).1 (x := x) (by rw [sys_pts]; exact hx) (exists_end hx).1
    simp only [hev] at h4
    rw [h3] at h4
    exact P1WiEnd.congr h4 (s₁ := 0) fun p _ => sub_zero _
  refine ⟨isSol_of_cr (d := d) (h0 := h0) (hm := hm) (h2 := h2) (fun y hy => ?_) (fun x hx => ⟨d 0 x, h0 x, (hend x hx).2 0⟩) fun y hy => ?_, hend⟩
  · have := contMDiffAt_sev_all hx 0 (y := y) (by rwa [sys_pts])
    simpa only [hev] using this
  · rw [← hD, hv]

/-- **The operator `∂̄ + A` is injective, and its index is `-1`.** -/
theorem ker_and_index {μ : ℝ} (hμ : 0 < μ) (hμ' : ∀ m, ∀ x ∈ punct, d m x < μ * |limP x|) {D : ScOperator (Dom3 d h0 hm h2) (Cod3 d h0 hm h2)}
    (hD : ∀ m v y, (triv (sys d h0 hm h2) ℂ).ev le_rfl m y (D m v) = (triv (sys d h0 hm h2) ℂ).cr (term μ) (fun z => sev (isMatched_triv (sys d h0 hm h2) ℂ) (le_rfl.trans (Nat.le_succ 2)) m z v) y) :
    LinearMap.ker (D 0 : (Dom3 d h0 hm h2) 0 →ₗ[ℝ] (Cod3 d h0 hm h2) 0) = ⊥ ∧ (D 0).IsFredholm ∧ fredholmIndex (D 0) = -1 := by
  have hμa : ∀ m, ∀ x ∈ punct, d m x < |μ| * |limP x| := fun m x hx => (hμ' m x hx).trans_eq (by rw [abs_of_pos hμ])
  refine ⟨(Submodule.eq_bot_iff _).2 fun v hv => sev_inj _ fun y => ?_, ?_⟩
  · have hv' : D 0 v = 0 := hv
    obtain ⟨h3, h4⟩ := mem_all hμ hμ' hD (v := v) (r := 0) (s := 0) fun y => by
      rw [hv', map_zero, bform_comb, zero_smul, zero_smul, add_zero, neg_zero]
    rw [map_zero]
    by_cases hy : y ∈ punct
    · exact (h4 y hy).1
    · rcases h3.dichotomy hμ with h5 | h5
      · simp at h5
      · exact h5.2.2 y hy
  · have : Fintype (sys d h0 hm h2).Γ := finite_punct.fintype
    obtain ⟨ε, hε, hlt⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ punct, ε < d 1 x := by
      have hd1 : ∀ x, 0 < d 1 x := fun x => (h0 x).trans (hm x zero_lt_one)
      obtain ⟨y, -, hy⟩ := finite_punct.exists_minimalFor (d 1) punct ⟨inft, by simp [punct]⟩
      refine ⟨d 1 y / 2, half_pos (hd1 y), fun x hx => ?_⟩
      have h3 : d 1 y ≤ d 1 x := (le_total (d 1 y) (d 1 x)).elim id fun h => hy hx h
      linarith [hd1 y]
    have h3 := (ends d h0 hm h2).index_formula (isZeroOrder_term d h0 hm h2 μ) (adm_loops d h0 hm h2 hμa) (hasLoops_term d h0 hm h2 μ) 0 hD (ε := ε) hε fun x hx => hlt x hx
    refine ⟨h3.1, h3.2.trans ?_⟩
    rw [Finset.sum_congr rfl fun x _ => czE_loops d h0 hm h2 hμa x (ε := ε) hε (by exact hlt x.1 x.2), sys_D, halfEuler_conn, halfEuler_dom, show (sys d h0 hm h2).Γ.ncard = 3 from ncard_punct]
    simp

/-! ## 4. The solution -/

/-- **Existence of a solution** for some `(r, s)` with `r s < 0`. -/
theorem exists_isSol (d : ℕ → dom.S → ℝ) (h0 : ∀ x, 0 < d 0 x) (hm : ∀ x, StrictMono fun m => d m x) (h2 : ∀ m x, d m x < 2 * Real.pi) {μ : ℝ} (hμ : 0 < μ) (hμ' : ∀ m, ∀ x ∈ punct, d m x < μ * |limP x|) :
    ∃ (r s : ℝ) (ξ : dom.S → ℂ), r * s < 0 ∧ IsSol μ r s ξ ∧ ∀ x ∈ punct, ξ x = 0 ∧ ∀ m, P1WiEnd (3 + m) (d m x) fun p => ξ (dom.polar (chP x) p) := by
  obtain ⟨D, hD⟩ := exists_crOp (isMatched_triv (sys d h0 hm h2) ℂ) (isZeroOrder_term d h0 hm h2 μ) (ℓ := 2) le_rfl
  obtain ⟨k1, k2, k3⟩ := ker_and_index hμ hμ' hD
  have fc := (IsFredholm.hasFiniteIndex k2).finite_coker
  have hdim : finrank ℝ ((Cod3 d h0 hm h2) 0 ⧸ LinearMap.range (D 0 : (Dom3 d h0 hm h2) 0 →ₗ[ℝ] (Cod3 d h0 hm h2) 0)) = 1 := by
    rw [fredholmIndex, linIndex, k1, finrank_bot] at k3
    omega
  obtain ⟨w₁, hw₁⟩ := exists_form (hℓ := le_rfl) _ ((isSmoothF_bform d h0 hm h2 μ 1 0).mem_forms (ℓ := 2) (m := 0) le_rfl)
  obtain ⟨w₂, hw₂⟩ := exists_form (hℓ := le_rfl) _ ((isSmoothF_bform d h0 hm h2 μ 0 1).mem_forms (ℓ := 2) (m := 0) le_rfl)
  let R := LinearMap.range (D 0 : (Dom3 d h0 hm h2) 0 →ₗ[ℝ] (Cod3 d h0 hm h2) 0)
  obtain ⟨r, s, hrs, hne⟩ : ∃ r s : ℝ, r • w₁ + s • w₂ ∈ R ∧ ¬(r = 0 ∧ s = 0) := by
    have h3 : ¬LinearIndependent ℝ ![R.mkQ w₁, R.mkQ w₂] := fun h => by
      have := h.fintype_card_le_finrank
      rw [hdim] at this
      simp at this
    rw [LinearIndependent.pair_iff] at h3
    push Not at h3
    obtain ⟨r, s, h4, h5⟩ := h3
    refine ⟨r, s, ?_, fun h => h5 h.1 h.2⟩
    rw [← map_smul, ← map_smul, ← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h4
    exact h4
  obtain ⟨v, hv⟩ := R.neg_mem hrs
  have hv' : D 0 v = -(r • w₁ + s • w₂) := hv
  obtain ⟨h3, h4⟩ := mem_all hμ hμ' hD (v := v) (r := r) (s := s) fun y => by
    rw [hv', map_neg, map_add, map_smul, map_smul, hw₁, hw₂, bform_comb μ r s]
  refine ⟨r, s, _, (h3.dichotomy hμ).resolve_right fun h => hne ⟨h.1, h.2.1⟩, h3, h4⟩

/-- Real multiples of solutions. -/
theorem IsSol.smul {μ r s : ℝ} {ξ : dom.S → ℂ} (h : IsSol μ r s ξ) (c : ℝ) : IsSol μ (c * r) (c * s) fun y => c • ξ y := by
  refine ⟨fun y hy => (c • ContinuousLinearMap.id ℝ ℂ).contDiff.contMDiff.contMDiffAt.comp y (h.smooth y hy), fun x hx => ?_, fun z hz0 hz1 => ?_⟩
  · obtain ⟨δ, hδ, h1⟩ := h.end_ x hx
    exact ⟨δ, hδ, h1.clm (c • ContinuousLinearMap.id ℝ ℂ)⟩
  · have hd := (h.contDiffAt hz0 hz1).differentiableAt (by simp)
    have r1 : fderiv ℝ (fun z => (c • ξ (pt z)).re) z = c • fderiv ℝ (fun z => (ξ (pt z)).re) z := by
      have h1 : HasFDerivAt (fun z => (ξ (pt z)).re) _ z := Complex.reCLM.hasFDerivAt.comp z hd.hasFDerivAt
      rw [h1.fderiv, ← (h1.const_smul c).fderiv]
      exact congrArg (fun f => fderiv ℝ f z) (funext fun z => by simp)
    have r2 : fderiv ℝ (fun z => (c • ξ (pt z)).im) z = c • fderiv ℝ (fun z => (ξ (pt z)).im) z := by
      have h1 : HasFDerivAt (fun z => (ξ (pt z)).im) _ z := Complex.imCLM.hasFDerivAt.comp z hd.hasFDerivAt
      rw [h1.fderiv, ← (h1.const_smul c).fderiv]
      exact congrArg (fun f => fderiv ℝ f z) (funext fun z => by simp)
    have e1 : al μ (c * r) (fun z => (c • ξ (pt z)).re) z = c • al μ r (fun z => (ξ (pt z)).re) z := by
      rw [al, al, r1, smul_add, smul_add, smul_smul, smul_smul, Complex.smul_re, smul_eq_mul, mul_left_comm μ c]
    have e2 : al (-μ) (c * s) (fun z => (c • ξ (pt z)).im) z = c • al (-μ) s (fun z => (ξ (pt z)).im) z := by
      rw [al, al, r2, smul_add, smul_add, smul_smul, smul_smul, Complex.smul_im, smul_eq_mul, mul_left_comm (-μ) c]
    obtain ⟨h3, h4⟩ := h.eq z hz0 hz1
    rw [e1, e2, _root_.smul_apply, _root_.smul_apply, _root_.smul_apply, _root_.smul_apply, h3, h4, smul_neg]
    exact ⟨rfl, rfl⟩

/-- **Existence of the solution for given `(a, b)` with `a b < 0`**, after a shift `θ` of the coordinate `t`; it decays with all derivatives, and its area is
`-(e^μ - 1)/(e^μ + 1) · a b`. -/
theorem exists_solution (d : ℕ → dom.S → ℝ) (h0 : ∀ x, 0 < d 0 x) (hm : ∀ x, StrictMono fun m => d m x) (h2 : ∀ m x, d m x < 2 * Real.pi) {μ : ℝ} (hμ : 0 < μ) (hμ' : ∀ m, ∀ x ∈ punct, d m x < μ * |limP x|) {a b : ℝ} (hab : a * b < 0) :
    ∃ (θ : ℝ) (ξ : dom.S → ℂ), IsSol μ (Real.exp (-μ * θ) * a) (Real.exp (μ * θ) * b) ξ ∧ (∀ x ∈ punct, ξ x = 0 ∧ ∀ m, P1WiEnd (3 + m) (d m x) fun p => ξ (dom.polar (chP x) p)) ∧
      SurfIntegrable Xs (areaF μ (Real.exp (-μ * θ) * a) (Real.exp (μ * θ) * b) ξ) ∧ Xs.surfaceIntegral (areaF μ (Real.exp (-μ * θ) * a) (Real.exp (μ * θ) * b) ξ) = -(kap μ * (a * b)) := by
  obtain ⟨r, s, ξ, hrs, h3, h4⟩ := exists_isSol d h0 hm h2 hμ hμ'
  have hr : r ≠ 0 := fun h => by rw [h, zero_mul] at hrs; exact lt_irrefl _ hrs
  have hs : s ≠ 0 := fun h => by rw [h, mul_zero] at hrs; exact lt_irrefl _ hrs
  have ha : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact lt_irrefl _ hab
  have hb : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact lt_irrefl _ hab
  have hq : 0 < (a * s) / (b * r) := by
    have h5 : 0 < (a * b) * (r * s) := mul_pos_of_neg_of_neg hab hrs
    rw [show (a * s) / (b * r) = (a * b) * (r * s) / ((b * r) ^ 2) by field_simp]
    exact div_pos h5 (by positivity)
  set θ := Real.log ((a * s) / (b * r)) / (2 * μ) with hθ
  set E := Real.exp (μ * θ) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE2 : E * E = (a * s) / (b * r) := by
    rw [hE, ← Real.exp_add, show μ * θ + μ * θ = Real.log ((a * s) / (b * r)) by rw [hθ]; field_simp; ring, Real.exp_log hq]
  have hEi : Real.exp (-μ * θ) = E⁻¹ := by rw [neg_mul, Real.exp_neg]
  set c := E * b / s with hc
  have e1 : c * r = Real.exp (-μ * θ) * a := by
    rw [hEi, hc, eq_inv_mul_iff_mul_eq₀ hE0.ne', show E * (E * b / s * r) = (E * E) * (b * r / s) by ring, hE2]
    field_simp
  have e2 : c * s = E * b := by rw [hc]; field_simp
  have h5 := h3.smul c
  rw [e1, e2] at h5
  refine ⟨θ, _, h5, fun x hx => ⟨by rw [(h4 x hx).1, smul_zero], fun m => ((h4 x hx).2 m).clm (c • ContinuousLinearMap.id ℝ ℂ)⟩, h5.energy.1, ?_⟩
  rw [h5.energy.2, hEi]
  field_simp

end SFT.Pants
