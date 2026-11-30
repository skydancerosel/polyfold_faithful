import GWMemoir.GwIsoIsoSec

/-!
# The splice of a periodic map on `ℂ` with a constant

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the splicing
isomorphism, pp. 45–47), at the self-node of `sphereNode`.

`GWMemoir.GwIsoIsoSec` splices a map `w` on the torus `S_a` into a section of `S²` through its
lift `W : ℂ → E` and the circle average `c` of `W` at the middle of the neck.  The construction
only uses that `W` is `i`-periodic and locally `H³`.  This file makes it for any such map
`g : ℂ → E` and any constant `c ∈ E`, at a length `R ≥ 0`:

  `η̂(ζ) = c + m_R(Re ζ) (g(ζ) - c)`,   `η(χ⁻¹(e^{-2πζ})) = η̂(ζ)`,   `η(±e₂) = c`.

* `gwIsoQ_splHat`, `gwIsoQ_spl`: the two maps; `gwIsoQ_spl_chi`: the reading in `χ`.
* `gwIsoQ_spl_nhds_pt2`, `gwIsoQ_spl_nhds_neg`: `η = c` near `±e₂`.
* **`gwIsoQ_spl_sobInvHloc`**: `η` is locally `H³` at every point of `S²` when `g` is of class
  `SobInvAt 3` at every point of `ℂ` and `g(ζ + i) = g(ζ)`.
* `gwIsoQ_spl_add`, `gwIsoQ_spl_smul`: `η` is linear in the pair `(c, g)`.
* **`gwIsoQ_spl_eta`**: for the lift `W` of a map on the torus and its circle average, the splice
  is the section `gwIsoIS_eta` of `GWMemoir.GwIsoIsoSec`.
-/

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

section Spl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (β : ℝ → ℝ) (R : ℝ)

/-- **`η̂(ζ) = c + m_R(Re ζ) (g(ζ) - c)`.** -/
def gwIsoQ_splHat (c : E) (g : ℂ → E) (ζ : ℂ) : E :=
  c + gwIsoIS_m β R ζ.re • (g ζ - c)

open Classical in
/-- **The splice of `g` with `c`**: `η(±e₂) = c`, and `η(y) = η̂(-log(χ(y))/2π)` otherwise. -/
def gwIsoQ_spl (c : E) (g : ℂ → E) (y : S2) : E :=
  if y = pt 2 ∨ y = -pt 2 then c
  else gwIsoQ_splHat β R c g (-(Complex.log (nodeU_chart y)) / (2 * Real.pi))

variable {β R}

/-- **For the lift of a map on the torus and its circle average, the splice is
`gwIsoIS_eta`.** -/
theorem gwIsoQ_spl_eta {a : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2}
    (w : (gwIsoT_surf ha0 ha).S → E) :
    gwIsoQ_spl β (glLength a) (gwIsoIS_c ha0 ha w) (gwIsoIS_W ha0 ha w) =
      gwIsoIS_eta ha0 ha β w := rfl

lemma gwIsoQ_spl_pt2 (c : E) (g : ℂ → E) : gwIsoQ_spl β R c g (pt 2) = c :=
  if_pos (Or.inl rfl)

lemma gwIsoQ_spl_neg (c : E) (g : ℂ → E) : gwIsoQ_spl β R c g (-pt 2) = c :=
  if_pos (Or.inr rfl)

lemma gwIsoQ_spl_of_ne (c : E) (g : ℂ → E) {y : S2} (h2 : y ≠ pt 2) (hn : y ≠ -pt 2) :
    gwIsoQ_spl β R c g y =
      gwIsoQ_splHat β R c g (-(Complex.log (nodeU_chart y)) / (2 * Real.pi)) :=
  if_neg (by tauto)

/-! ## 1. Linearity in `(c, g)` -/

lemma gwIsoQ_splHat_add (c c' : E) (g g' : ℂ → E) :
    gwIsoQ_splHat β R (c + c') (g + g') =
      gwIsoQ_splHat β R c g + gwIsoQ_splHat β R c' g' := by
  funext ζ
  simp only [gwIsoQ_splHat, Pi.add_apply]
  rw [show g ζ + g' ζ - (c + c') = (g ζ - c) + (g' ζ - c') by abel, smul_add]
  abel

lemma gwIsoQ_splHat_smul (r : ℝ) (c : E) (g : ℂ → E) :
    gwIsoQ_splHat β R (r • c) (r • g) = r • gwIsoQ_splHat β R c g := by
  funext ζ
  simp only [gwIsoQ_splHat, Pi.smul_apply]
  rw [← smul_sub, smul_comm, smul_add]

lemma gwIsoQ_spl_add (c c' : E) (g g' : ℂ → E) :
    gwIsoQ_spl β R (c + c') (g + g') = gwIsoQ_spl β R c g + gwIsoQ_spl β R c' g' := by
  funext y
  by_cases h : y = pt 2 ∨ y = -pt 2
  · simp only [gwIsoQ_spl, if_pos h, Pi.add_apply]
  · simp only [gwIsoQ_spl, if_neg h, Pi.add_apply, gwIsoQ_splHat_add]

lemma gwIsoQ_spl_smul (r : ℝ) (c : E) (g : ℂ → E) :
    gwIsoQ_spl β R (r • c) (r • g) = r • gwIsoQ_spl β R c g := by
  funext y
  by_cases h : y = pt 2 ∨ y = -pt 2
  · simp only [gwIsoQ_spl, if_pos h, Pi.smul_apply]
  · simp only [gwIsoQ_spl, if_neg h, Pi.smul_apply, gwIsoQ_splHat_smul]

/-! ## 2. The reading in `χ` -/

variable {c : E} {g : ℂ → E}

lemma gwIsoQ_spl_perIntI (hper : ∀ ζ, g (ζ + Complex.I) = g ζ) (ζ : ℂ) (n : ℤ) :
    g (ζ + n * Complex.I) = g ζ := by
  have hP : Function.Periodic g Complex.I := hper
  have := (hP.int_mul n) ζ
  simpa using this

lemma gwIsoQ_splHat_add_I (hper : ∀ ζ, g (ζ + Complex.I) = g ζ) (ζ : ℂ) (n : ℤ) :
    gwIsoQ_splHat β R c g (ζ + n * Complex.I) = gwIsoQ_splHat β R c g ζ := by
  have hre : (ζ + n * Complex.I).re = ζ.re := by simp
  simp only [gwIsoQ_splHat, hre, gwIsoQ_spl_perIntI hper ζ n]

lemma gwIsoQ_splHat_log (hper : ∀ ζ, g (ζ + Complex.I) = g ζ) (ζ : ℂ) :
    gwIsoQ_splHat β R c g (-(Complex.log (Complex.exp (-2 * Real.pi * ζ))) / (2 * Real.pi)) =
      gwIsoQ_splHat β R c g ζ := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (Complex.exp_log (Complex.exp_ne_zero (-2 * Real.pi * ζ)))
  have e : -(Complex.log (Complex.exp (-2 * Real.pi * ζ))) / (2 * Real.pi) =
      ζ + ((-n : ℤ) : ℂ) * Complex.I := by
    rw [hn]; push_cast; field_simp; ring
  rw [e, gwIsoQ_splHat_add_I hper]

/-- **The reading of the splice in `χ`**: `η(χ⁻¹(e^{-2πζ})) = η̂(ζ)`. -/
lemma gwIsoQ_spl_chi (hper : ∀ ζ, g (ζ + Complex.I) = g ζ) (ζ : ℂ) :
    gwIsoQ_spl β R c g (nodeU_chart.symm (Complex.exp (-2 * Real.pi * ζ))) =
      gwIsoQ_splHat β R c g ζ := by
  have hu := Complex.exp_ne_zero (-2 * Real.pi * ζ)
  rw [gwIsoQ_spl_of_ne c g (sobInv_chi_symm_ne_pt2 hu) (nodeSa_chi_symm_ne _),
    nodeSa_chi_chi_symm, gwIsoQ_splHat_log hper]

/-! ## 3. Near the nodal points -/

variable (hβ : IsCutoff β) (hR : 0 ≤ R)

include hβ hR in
lemma gwIsoQ_splHat_hi {ζ : ℂ} (h : R / 2 + 2 ≤ ζ.re) : gwIsoQ_splHat β R c g ζ = c := by
  rw [gwIsoQ_splHat, gwIsoIS_m_hi hβ R hR h, zero_smul, add_zero]

include hβ hR in
lemma gwIsoQ_splHat_lo {ζ : ℂ} (h : ζ.re ≤ -(R / 2) - 2) : gwIsoQ_splHat β R c g ζ = c := by
  rw [gwIsoQ_splHat, gwIsoIS_m_lo hβ R hR h, zero_smul, add_zero]

/-- The radius `e^{-2π(R/2 + 2)}`. -/
def gwIsoQ_spl_r (R : ℝ) : ℝ := Real.exp (-(2 * Real.pi) * (R / 2 + 2))

lemma gwIsoQ_spl_r_pos : 0 < gwIsoQ_spl_r R := Real.exp_pos _

lemma gwIsoQ_spl_re_hi {u : ℂ} (hu0 : u ≠ 0) (hu : ‖u‖ < gwIsoQ_spl_r R) :
    R / 2 + 2 ≤ (-(Complex.log u) / (2 * Real.pi)).re := by
  rw [gwIsoIS_re_log, le_div_iff₀ (by positivity)]
  have h := Real.log_lt_log (norm_pos_iff.2 hu0) hu
  rw [gwIsoQ_spl_r, Real.log_exp] at h
  linarith

lemma gwIsoQ_spl_re_lo {u : ℂ} (hu0 : u ≠ 0) (hu : ‖u⁻¹‖ < gwIsoQ_spl_r R) :
    (-(Complex.log u) / (2 * Real.pi)).re ≤ -(R / 2) - 2 := by
  rw [gwIsoIS_re_log, div_le_iff₀ (by positivity)]
  have h := Real.log_lt_log (norm_pos_iff.2 (inv_ne_zero hu0)) hu
  rw [gwIsoQ_spl_r, Real.log_exp, norm_inv, Real.log_inv] at h
  linarith

include hβ hR in
/-- **`η = c` near `e₂`.** -/
theorem gwIsoQ_spl_nhds_pt2 : ∀ᶠ y in 𝓝 (pt 2), gwIsoQ_spl β R c g y = c := by
  have hs : pt 2 ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff _).2 nodeSa_pt2_ne_neg
  have h0 : nodeU_chart (pt 2) = 0 := (nodeSa_chi_eq_zero_iff nodeSa_pt2_ne_neg).2 rfl
  have h1 : ∀ᶠ y in 𝓝 (pt 2), ‖nodeU_chart y‖ < gwIsoQ_spl_r R := by
    refine (nodeU_chart.continuousAt hs).eventually (p := fun u => ‖u‖ < gwIsoQ_spl_r R) ?_
    rw [h0]
    exact (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using gwIsoQ_spl_r_pos)
  filter_upwards [h1] with y hy
  by_cases h : y = pt 2 ∨ y = -pt 2
  · exact if_pos h
  push Not at h
  rw [gwIsoQ_spl_of_ne c g h.1 h.2]
  have hu0 : nodeU_chart y ≠ 0 := fun e => h.1 ((nodeSa_chi_eq_zero_iff h.2).1 e)
  exact gwIsoQ_splHat_hi hβ hR (gwIsoQ_spl_re_hi hu0 hy)

include hβ hR in
/-- **`η = c` near `-e₂`.** -/
theorem gwIsoQ_spl_nhds_neg : ∀ᶠ y in 𝓝 (-pt 2), gwIsoQ_spl β R c g y = c := by
  have hs : -pt 2 ∈ sig.source := (mem_sig_source_iff _).2 nodeSa_pt2_ne_neg.symm
  have h1 : ∀ᶠ y in 𝓝 (-pt 2), ‖sig y‖ < gwIsoQ_spl_r R := by
    refine (sig.continuousAt hs).eventually (p := fun u => ‖u‖ < gwIsoQ_spl_r R) ?_
    rw [nodeSa_sig_neg_pt2]
    exact (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using gwIsoQ_spl_r_pos)
  filter_upwards [h1] with y hy
  by_cases h : y = pt 2 ∨ y = -pt 2
  · exact if_pos h
  push Not at h
  rw [gwIsoQ_spl_of_ne c g h.1 h.2]
  have hu0 : nodeU_chart y ≠ 0 := fun e => h.1 ((nodeSa_chi_eq_zero_iff h.2).1 e)
  rw [nodeSa_sig_eq_inv h.2 h.1] at hy
  exact gwIsoQ_splHat_lo hβ hR (gwIsoQ_spl_re_lo hu0 hy)

/-! ## 4. Regularity -/

include hβ in
/-- **`η̂` is locally `H³` at every point of `ℂ`.** -/
theorem gwIsoQ_splHat_sobInvAt (hg : ∀ ζ, SobInvAt sobInv_Lℂ 3 g ζ) (ζ : ℂ) :
    SobInvAt sobInv_Lℂ 3 (gwIsoQ_splHat β R c g) ζ := by
  have h1 : SobInvAt sobInv_Lℂ 3 (fun ζ => g ζ - c) ζ :=
    ((hg ζ).add (sobInvAt_const sobInv_Lℂ (-c) ζ)).congr
      (Eventually.of_forall fun _ => by simp [sub_eq_add_neg])
  have h2 := h1.smul (h := fun ζ => gwIsoIS_m β R ζ.re)
    (Eventually.of_forall fun _ =>
      ((gwIsoIS_contDiff_m hβ _).comp Complex.reCLM.contDiff).contDiffAt)
  exact ((sobInvAt_const sobInv_Lℂ c ζ).add h2).congr (Eventually.of_forall fun _ => rfl)

include hβ hR in
/-- **The splice is locally `H³` at every point of `S²`.** -/
theorem gwIsoQ_spl_sobInvHloc (hg : ∀ ζ, SobInvAt sobInv_Lℂ 3 g ζ)
    (hper : ∀ ζ, g (ζ + Complex.I) = g ζ) (y : S2) : SobInvHloc 3 (gwIsoQ_spl β R c g) y := by
  by_cases h2 : y = pt 2
  · subst h2; exact gwIsoIS_sobInvHloc_const (gwIsoQ_spl_nhds_pt2 hβ hR)
  by_cases hn : y = -pt 2
  · subst hn; exact gwIsoIS_sobInvHloc_const (gwIsoQ_spl_nhds_neg hβ hR)
  rw [sobInvHloc_iff_hol (-1) (by norm_num) ((nodeSa_mem_chi_source_iff y).2 hn)]
  set u₀ := nodeU_chart y
  have hu0 : u₀ ≠ 0 := fun e => h2 ((nodeSa_chi_eq_zero_iff hn).1 e)
  set ζ₀ : ℂ := -(Complex.log u₀) / (2 * Real.pi)
  set p₀ : ℝ × ℝ := (ζ₀.re, ζ₀.im)
  have hLp : ∀ p : ℝ × ℝ, sobInv_Lℂ p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := fun p => by
    rw [sobInv_Lℂ, Complex.equivRealProdCLM_symm_apply]
  have hexp : expPolar p₀ = u₀ := by
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [expPolar, show ((p₀.1 : ℂ) + (p₀.2 : ℂ) * Complex.I) = ζ₀ from Complex.re_add_im ζ₀]
    rw [show -2 * (Real.pi : ℂ) * ζ₀ = Complex.log u₀ by simp only [ζ₀]; field_simp,
      Complex.exp_log hu0]
  have hc : SobInvAt saGL 3 ((gwIsoQ_spl β R c g ∘ nodeU_chart.symm) ∘ expPolar) p₀ := by
    have := (gwIsoQ_splHat_sobInvAt (R := R) (c := c) hβ hg (sobInv_Lℂ p₀)).comp (L₁ := saGL)
      (ψ := fun p => sobInv_Lℂ p) (φ := fun ζ => sobInv_Lℂ.symm ζ) (w := p₀) rfl
      (Eventually.of_forall fun p => ⟨sobInv_Lℂ.contDiff.contDiffAt, by simp,
        (sobInv_Lℂ.symm : ℂ →L[ℝ] ℝ × ℝ).differentiableAt⟩)
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [comp_apply, hLp]
    exact (gwIsoQ_spl_chi hper _).symm
  have := saG_sobInvAt_expPolar hc
  rw [hexp] at this
  exact this

include hβ hR in
theorem gwIsoQ_spl_continuous (hg : ∀ ζ, SobInvAt sobInv_Lℂ 3 g ζ)
    (hper : ∀ ζ, g (ζ + Complex.I) = g ζ) : Continuous (gwIsoQ_spl β R c g) :=
  continuous_iff_continuousAt.2 fun y => (gwIsoQ_spl_sobInvHloc hβ hR hg hper y).continuousAt

end Spl

end GWMemoir
