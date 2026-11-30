import GWMemoir.GwIsoQOut
import GWMemoir.GwIsoMixLW

/-!
# The splicing at a given parameter keeps local `H^k`, for every `k`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1, 1.4
(pp. 3–4), §2.4 (the splicing isomorphism, pp. 45–47) and §3.1 (the scale `H^{3+m,δ_m}_c`,
p. 66), at the self-node of `sphereNode`.

`GWMemoir.GwIsoQOutRep`, `GWMemoir.GwIsoQSpl` and `GWMemoir.GwIsoQOut` give the local class
`H³` of the periodic representative of an element of `H^{3,δ}(ℝ × S¹)`, of a tuple of them, and
of the splice of such a representative with a constant.  The same proofs give the class `H^k`
for every `k`; this is what places the splicing at `a₀` on the levels of the scale.

* **`gwIsoQOS_rep_sobInvAt`**: a continuous, `1`-periodic representative of an element of
  `H^{k,δ}` is of class `SobInvAt k` at every point of `ℝ × ℝ`.
* `gwIsoQOS_repH_sobInvAt_of`: the chosen representative of `u ∈ H^{3,d}` is of class
  `SobInvAt k` everywhere as soon as `u` agrees almost everywhere with an element of `H^{k,d'}`.
* **`gwIsoQOS_rep_sobInvAt'`**: the same for the representative `gwIsoQ_rep h : ℂ → E` of a
  tuple, read in `ℂ`.
* `gwIsoQOS_splHat_sobInvAt`, **`gwIsoQOS_spl_sobInvHloc`**: the splice `gwIsoQ_spl β R c g` of
  an `i`-periodic map `g` of class `SobInvAt k` everywhere is locally `H^k` at every point of
  `S²`.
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

/-! ## 1. The representative of an element of `H^{k,δ}` -/

section Rep

variable {δ : ℝ} {hδ : 0 ≤ δ} {k : ℕ}

/-- **A continuous periodic representative of an element of `H^{k,δ}` is of class `SobInvAt k`
at every point**, read in the strip coordinates. -/
theorem gwIsoQOS_rep_sobInvAt (u : H k hδ) {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hper : ∀ s t, g (s, t + 1) = g (s, t)) (hug : (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] g)
    (z : ℝ × ℝ) : SobInvAt saGL k g z := by
  set ϑ := 1 / 2 - z.2
  have hrot : (H.val (Neck.shH 0 ϑ u) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => g (x.1, x.2 - ϑ) := by
    have h1 := Neck.val_shH 0 ϑ u
    have h2 := (Neck.measurePreserving_shT 0 ϑ).quasiMeasurePreserving.ae_eq_comp hug
    refine h1.trans (h2.trans (Eventually.of_forall fun x => ?_))
    obtain ⟨n, hn⟩ := Neck.rot_int ϑ x.2
    simp only [Function.comp, Neck.shT, sub_zero]
    rw [hn, gwIsoQ_rep_perInt hper]
  have hG : SobInvGood k fun x => g (x.1, x.2 - ϑ) := saG_good_of_ae hδ _ hrot
  have hgood : ∀ ℓ : ℝ →L[ℝ] ℝ, SobInvGood k (sobInv_cut saGL g ℓ z (1 / 4)) := by
    intro ℓ
    have hℓ : ∀ r : ℝ, ℓ r = ℓ 1 * r := fun r => by
      rw [mul_comm, ← smul_eq_mul, ← ℓ.map_smul, smul_eq_mul, mul_one]
    have h := saG_good_recut (k := k) (hG.const_mul (ℓ 1)) (p₁ := (z.1, 1 / 2)) (ρ := 1 / 4)
      (by norm_num) (b := fun _ => 1)
      (G := fun p => ℓ (g (sobInv_pl saGL z (1 / 4) p))) contDiff_const
      (fun p _ => by
        simp only [saGTheta, sobInv_pl, ContinuousLinearEquiv.refl_apply, one_mul]
        conv_rhs => rw [hℓ]
        congr 2
        refine Prod.ext ?_ ?_
        · simp
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ϑ]; ring)
      (fun _ _ => one_ne_zero)
      (fun p hp => by
        have hb := abs_le.1 (sobInv_K_bdd hp).2
        refine ⟨mem_univ _, ?_, ?_⟩ <;> simp only [saGTheta] <;> linarith)
    exact h
  exact saG_sobInvAt_of_cut hg.continuousAt (by norm_num) hgood

/-- **The chosen representative of `u ∈ H^{3,d}` is of class `SobInvAt k` everywhere** when `u`
agrees almost everywhere with an element `x` of `H^{k,d'}`. -/
theorem gwIsoQOS_repH_sobInvAt_of {d d' : ℝ} {hd : 0 ≤ d} {hd' : 0 ≤ d'} (u : H 3 hd)
    (x : H k hd') (hx : (H.val x : ℝ × ℝ → ℝ) =ᵐ[cyl] H.val u) (z : ℝ × ℝ) :
    SobInvAt saGL k (gwIsoQ_repH (inclH hd hd (by norm_num : 2 ≤ 3) le_rfl u)) z :=
  gwIsoQOS_rep_sobInvAt x (gwIsoQ_repH_continuous _) (gwIsoQ_repH_per _)
    (hx.trans (gwIsoQ_repH_ae (inclH hd hd (by norm_num : 2 ≤ 3) le_rfl u))) z

end Rep

/-! ## 2. The representative of a tuple -/

section Tuple

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {d : ℝ} {hd : 0 ≤ d} {k : ℕ}

local notation "nE" => Module.finrank ℝ E
local notation "Z" => Fin (Module.finrank ℝ E) → H 3 hd
local notation "ι23" => inclH hd hd (by norm_num : 2 ≤ 3) le_rfl

/-- **The representative of a tuple is of class `SobInvAt k` at every point of `ℂ`** when the
representative of every coordinate is of class `SobInvAt k` everywhere. -/
theorem gwIsoQOS_rep_sobInvAt' (h : Z)
    (hk : ∀ i : Fin nE, ∀ z : ℝ × ℝ, SobInvAt saGL k (gwIsoQ_repH (ι23 (h i))) z) (ζ : ℂ) :
    SobInvAt sobInv_Lℂ k (gwIsoQ_rep h) ζ := by
  have hL : ∀ ξ : ℂ, sobInv_Lℂ.symm ξ = (ξ.re, ξ.im) := fun ξ => by
    simp [sobInv_Lℂ]
  have hi : ∀ i : Fin nE, SobInvAt sobInv_Lℂ k
      (fun ξ => gwIsoQ_repH (ι23 (h i)) (ξ.re, ξ.im) • Module.finBasis ℝ E i) ζ := by
    intro i
    have h1 := (hk i (sobInv_Lℂ.symm ζ)).comp (L₁ := sobInv_Lℂ)
      (ψ := fun ξ => sobInv_Lℂ.symm ξ) (φ := fun p => sobInv_Lℂ p) (w := ζ) rfl
      (Eventually.of_forall fun ξ => ⟨sobInv_Lℂ.symm.contDiff.contDiffAt, by simp,
        (sobInv_Lℂ : (ℝ × ℝ) →L[ℝ] ℂ).differentiableAt⟩)
    have h2 := gwIsoIR_sobInvAt_clm h1
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Module.finBasis ℝ E i))
    refine h2.congr (Eventually.of_forall fun ξ => ?_)
    simp only [comp_apply, hL, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply]
  exact gwIsoQ_Out_sobInvAtSum Finset.univ fun i _ => hi i

/-- **The tuple form**: if every coordinate of `h` agrees almost everywhere with an element of
`H^{k,d'}`, the representative `gwIsoQ_rep h` is of class `SobInvAt k` at every point. -/
theorem gwIsoQOS_rep_sobInvAt_of {d' : ℝ} {hd' : 0 ≤ d'} (h : Z)
    (hx : ∀ i : Fin nE, ∃ x : H k hd', (H.val x : ℝ × ℝ → ℝ) =ᵐ[cyl] H.val (h i)) (ζ : ℂ) :
    SobInvAt sobInv_Lℂ k (gwIsoQ_rep h) ζ :=
  gwIsoQOS_rep_sobInvAt' h (fun i z => by
    obtain ⟨x, hx⟩ := hx i
    exact gwIsoQOS_repH_sobInvAt_of (h i) x hx z) ζ

end Tuple

/-! ## 3. The splice -/

section Spl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {β : ℝ → ℝ} {R : ℝ} {c : E} {g : ℂ → E} {k : ℕ}

/-- **`η̂ = c + m_R(Re ζ)(g - c)` is locally `H^k` at every point of `ℂ`.** -/
theorem gwIsoQOS_splHat_sobInvAt (hβ : IsCutoff β) (hg : ∀ ζ, SobInvAt sobInv_Lℂ k g ζ)
    (ζ : ℂ) : SobInvAt sobInv_Lℂ k (gwIsoQ_splHat β R c g) ζ := by
  have h1 : SobInvAt sobInv_Lℂ k (fun ζ => g ζ - c) ζ :=
    ((hg ζ).add (sobInvAt_const sobInv_Lℂ (-c) ζ)).congr
      (Eventually.of_forall fun _ => by simp [sub_eq_add_neg])
  have h2 := h1.smul (h := fun ζ => gwIsoIS_m β R ζ.re)
    (Eventually.of_forall fun _ =>
      ((gwIsoIS_contDiff_m hβ _).comp Complex.reCLM.contDiff).contDiffAt)
  exact ((sobInvAt_const sobInv_Lℂ c ζ).add h2).congr (Eventually.of_forall fun _ => rfl)

/-- **The splice is locally `H^k` at every point of `S²`** when `g` is `i`-periodic and of class
`SobInvAt k` at every point of `ℂ`. -/
theorem gwIsoQOS_spl_sobInvHloc (hβ : IsCutoff β) (hR : 0 ≤ R)
    (hg : ∀ ζ, SobInvAt sobInv_Lℂ k g ζ) (hper : ∀ ζ, g (ζ + Complex.I) = g ζ) (y : S2) :
    SobInvHloc k (gwIsoQ_spl β R c g) y := by
  by_cases h2 : y = pt 2
  · subst h2; exact gwIsoMixL_sobInvHloc_const (gwIsoQ_spl_nhds_pt2 hβ hR)
  by_cases hn : y = -pt 2
  · subst hn; exact gwIsoMixL_sobInvHloc_const (gwIsoQ_spl_nhds_neg hβ hR)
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
  have hc : SobInvAt saGL k ((gwIsoQ_spl β R c g ∘ nodeU_chart.symm) ∘ expPolar) p₀ := by
    have := (gwIsoQOS_splHat_sobInvAt (R := R) (c := c) hβ hg (sobInv_Lℂ p₀)).comp
      (L₁ := saGL) (ψ := fun p => sobInv_Lℂ p) (φ := fun ζ => sobInv_Lℂ.symm ζ) (w := p₀) rfl
      (Eventually.of_forall fun p => ⟨sobInv_Lℂ.contDiff.contDiffAt, by simp,
        (sobInv_Lℂ.symm : ℂ →L[ℝ] ℝ × ℝ).differentiableAt⟩)
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [comp_apply, hLp]
    exact (gwIsoQ_spl_chi hper _).symm
  have := saG_sobInvAt_expPolar hc
  rw [hexp] at this
  exact this

end Spl

end GWMemoir
