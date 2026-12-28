import SFT.Compactness.FloorForms
import SFT.Compactness.PointLimit
import SFT.Compactness.NeckSplit

/-!
# The trivial cylinder on the sphere

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.1 and 10.2.4.  The map `(± T s + c, γ (± k t + m))` in the coordinate `ζ = e^{-2π(s+it)}` of the sphere, for the representative `γ = rep P`.

* `cylA`, `cylU`: the two components; `cylRead`: the reading in the coordinate `ζ` is `neckModel`.
* **`cylHol_cyl`**: the map is holomorphic for `ζ ≠ 0, ∞`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit SFT.Compactness SFT.Filler

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT.Compactness

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {k : ℕ} {H : StableHamiltonian E Q k} {J : H.CompatibleJ} {N : ℕ} {Φ : Q → RN N}

/-- The `ℝ`-component `± T s + c`. -/
def cylA (κ : EndKind H) (c : ℝ) (p : S2) : ℝ := κ.slope * (cyl (zetaS p)).1 + c

/-- The `Q`-component `γ (± k t + m)`. -/
def cylU (P : orbits H) (b : Bool) (m : ℝ) (p : S2) : Q := (rep P.1).1 ((EndKind.wind (some (P, b)) * (cyl (zetaS p)).2 + m : ℝ) : S¹)

theorem wind_per (P : orbits H) (b : Bool) (m t : ℝ) : (rep P.1).1 ((EndKind.wind (some (P, b)) * (t + 1) + m : ℝ) : S¹) = (rep P.1).1 ((EndKind.wind (some (P, b)) * t + m : ℝ) : S¹) := by
  rw [show ((EndKind.wind (some (P, b)) : ℝ) * (t + 1) + m : ℝ) = ((EndKind.wind (some (P, b)) : ℝ) * t + m) + ((EndKind.wind (some (P, b)) : ℤ) : ℝ) by ring, AddCircle.coe_add,
    show (((EndKind.wind (some (P, b)) : ℤ) : ℝ) : S¹) = 0 from (AddCircle.coe_eq_zero_iff 1).2 ⟨EndKind.wind (some (P, b)), by simp⟩, add_zero]

theorem cylA_polar (κ : EndKind H) (c : ℝ) (p : ℝ × ℝ) : cylA κ c (zetaS.symm (expPolar p)) = κ.slope * p.1 + c := by
  rw [cylA, zetaS_symm_apply, cyl_expPolar_fst]

theorem cylU_polar (P : orbits H) (b : Bool) (m : ℝ) (p : ℝ × ℝ) : cylU P b m (zetaS.symm (expPolar p)) = (rep P.1).1 ((EndKind.wind (some (P, b)) * p.2 + m : ℝ) : S¹) := by
  rw [cylU, zetaS_symm_apply]
  exact per_cyl (G := fun q => (rep P.1).1 ((EndKind.wind (some (P, b)) * q.2 + m : ℝ) : S¹)) (fun _ t => wind_per P b m t) p

/-- **The reading in the coordinate `ζ`** is the model. -/
theorem cylRead (P : orbits H) (b : Bool) (c m : ℝ) (q : Q) (p : ℝ × ℝ) :
    ((cylA (some (P, b)) c (zetaS.symm (expPolar p)), Φ (cylU P b m (zetaS.symm (expPolar p)))) : SFT.Tgt N) = neckModel Φ (some (P, b)) c m q p := by
  rw [cylA_polar, cylU_polar]; rfl

theorem reeb_rep (P : orbits H) (r : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => (rep P.1).1 t) r ((1 : ℝ →L[ℝ] ℝ).smulRight (P.1.minPeriod • H.reeb ((rep P.1).1 (r : S¹)))) :=
  (P.2 _ (rep_mem P.1) r (mem_univ _)).hasMFDerivAt univ_mem

/-- The trivial cylinder in the coordinate `z = -2π(s + i t)`. -/
theorem isPlaneCurve_cyl (P : orbits H) (b : Bool) (c m s₀ t₀ : ℝ) :
    IsPlaneCurve J univ (fun z => EndKind.slope (some (P, b)) * (s₀ - z.re / (2 * Real.pi)) + c) fun z => (rep P.1).1 ((EndKind.wind (some (P, b)) * (t₀ - z.im / (2 * Real.pi)) + m : ℝ) : S¹) := by
  set τ : ℝ := EndKind.slope (some (P, b)) with hτ
  set w : ℝ := ((EndKind.wind (some (P, b)) : ℤ) : ℝ) with hw
  have hwτ : w * P.1.minPeriod = τ := by
    rw [hw, hτ]
    change ((sgnK b P.1.k : ℤ) : ℝ) * _ = sgn b * P.1.T
    rw [← P.1.k_mul_minPeriod]
    cases b <;> simp [sgnK, sgn_true, sgn_false]
  have hlin : ContDiff ℝ ∞ fun z : ℂ => w * (t₀ - z.im / (2 * Real.pi)) + m :=
    (contDiff_const.mul (contDiff_const.sub (Complex.imCLM.contDiff.div_const _))).add contDiff_const
  have hlin' : ContDiff ℝ ∞ fun z : ℂ => τ * (s₀ - z.re / (2 * Real.pi)) + c :=
    (contDiff_const.mul (contDiff_const.sub (Complex.reCLM.contDiff.div_const _))).add contDiff_const
  refine ⟨hlin'.contDiffOn, ((rep P.1).2.smooth.comp hlin.contMDiff).contMDiffOn, fun z _ => ?_⟩
  set r : ℝ := w * (t₀ - z.im / (2 * Real.pi)) + m with hr
  have h2 : HasFDerivAt (fun z : ℂ => w * (t₀ - z.im / (2 * Real.pi)) + m) ((-w / (2 * Real.pi)) • Complex.imCLM) z := by
    have h := (((Complex.imCLM.hasFDerivAt (x := z)).const_mul (2 * Real.pi)⁻¹).const_sub t₀).const_mul w |>.add_const m
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · ext <;> simp [div_eq_mul_inv] <;> ring
    · simp only [Complex.imCLM_apply]; ring
  have h1 : HasFDerivAt (fun z : ℂ => τ * (s₀ - z.re / (2 * Real.pi)) + c) ((-τ / (2 * Real.pi)) • Complex.reCLM) z := by
    have h := (((Complex.reCLM.hasFDerivAt (x := z)).const_mul (2 * Real.pi)⁻¹).const_sub s₀).const_mul τ |>.add_const c
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · ext <;> simp [div_eq_mul_inv] <;> ring
    · simp only [Complex.reCLM_apply]; ring
  have h3 := HasMFDerivAt.comp (g := fun t : ℝ => (rep P.1).1 (t : S¹)) (f := fun z : ℂ => w * (t₀ - z.im / (2 * Real.pi)) + m) z (reeb_rep P r) h2.hasMFDerivAt
  have h4 : ∀ v, dQ E (fun z : ℂ => (rep P.1).1 ((w * (t₀ - z.im / (2 * Real.pi)) + m : ℝ) : S¹)) z v = (-τ / (2 * Real.pi) * v.im) • H.reeb ((rep P.1).1 (r : S¹)) := fun v => by
    refine (congrArg (fun L : ℂ →L[ℝ] E => L v) h3.mfderiv).trans ?_
    change ((-w / (2 * Real.pi)) * v.im) • P.1.minPeriod • H.reeb ((rep P.1).1 (r : S¹)) = _
    rw [smul_smul, ← hwτ]; congr 1; ring
  have h5 : ∀ v, fderiv ℝ (fun z : ℂ => τ * (s₀ - z.re / (2 * Real.pi)) + c) z v = -τ / (2 * Real.pi) * v.re := fun v => congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h1.fderiv
  rw [h4, h4, h5, h5]
  have h6 := J.Jtilde_eq ((rep P.1).1 (r : S¹)) (-τ / (2 * Real.pi)) 0 (H.xi ((rep P.1).1 (r : S¹))).zero_mem
  simp only [zero_smul, map_zero, add_zero, neg_zero] at h6
  simp only [Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, mul_zero, mul_one, zero_smul]
  exact h6.symm

/-- **The trivial cylinder on the sphere is holomorphic** for `ζ ≠ 0, ∞`. -/
theorem cylHol_cyl [T2Space Q] [CompactSpace Q] (P : orbits H) (b : Bool) (c m : ℝ) {p : S2} (h0 : p ≠ zeroS) (h1 : p ≠ inftyS) : CylHol J.Jtilde jStd (cylA (some (P, b)) c) (cylU P b m) p := by
  have hp : p ∈ zetaS.source := mem_zetaS_source.2 h1
  have hz := zetaS_ne_zero hp h0
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℝ × ℝ, expPolar p₀ = zetaS p := ⟨_, expPolar_cyl hz⟩
  set β : ℂ := -2 * Real.pi * ((p₀.1 : ℂ) + p₀.2 * Complex.I) with hβ
  have hχ : HolChart jStd (zetaS.trans (expDisc β)) := HolChart.expDisc holChart_zetaS β
  have hrd : ∀ z : ℂ, (zetaS.trans (expDisc β)).symm z = zetaS.symm (expPolar (p₀.1 - z.re / (2 * Real.pi), p₀.2 - z.im / (2 * Real.pi))) := fun z => by
    change zetaS.symm ((expDisc β).symm z) = _
    rw [expDisc_symm, expPolar]
    congr 2
    have hc : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    conv_lhs => rw [← Complex.re_add_im z]
    rw [hβ]; push_cast; field_simp; ring
  have h2 : (expDisc β).symm 0 = zetaS p := by rw [expDisc_symm, add_zero, ← hp₀, expPolar]
  have h3 : (0 : ℂ) ∈ (expDisc β).target := ball_subset_expDisc β (mem_ball_self one_pos)
  have h4 : p ∈ (zetaS.trans (expDisc β)).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hp, by rw [mem_preimage, ← h2]; exact (expDisc β).map_target h3⟩
  have key : ∀ᶠ q in 𝓝 p, q = (zetaS.trans (expDisc β)).symm ((zetaS.trans (expDisc β)) q) := by
    filter_upwards [(zetaS.trans (expDisc β)).open_source.mem_nhds h4] with q hq using ((zetaS.trans (expDisc β)).left_inv hq).symm
  refine cylHol_of_isPlaneCurve hχ isOpen_univ (isPlaneCurve_cyl P b c m p₀.1 p₀.2) h4 (mem_univ _) (key.mono fun q hq => ?_) (key.mono fun q hq => ?_)
  · conv_lhs => rw [hq, hrd, cylA_polar]
  · conv_lhs => rw [hq, hrd, cylU_polar]

end SFT.Compactness
