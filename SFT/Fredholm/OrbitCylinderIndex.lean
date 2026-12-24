import SFT.Fredholm.IndexFormula
import SFT.Fredholm.FrozenOperator
import SFT.Index.OrbitIndex

/-!
# The index of the operator on a cylinder between two periodic orbits

**Sources.**  Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, 18.14–18.24: the asymptotic operator and the index of a periodic
orbit.  Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, Proposition 1.7.1, for one positive and one negative puncture.

The operator is `D = ∂_s + (i ⊕ J₀) ∂_t + Z` on `ℂ ⊕ F`, where `ℂ` is the space spanned by `∂_a` and the Reeb vector field, `F = ξ`, and
`Z → 0 ⊕ (-k J₀ B(kt))` at the two ends (`asymS`).  The asymptotic operators have the kernel `ℂ ⊕ 0`.

**Results**, for non-degenerate periodic orbits `P₊`, `P₋` with special coordinates `φ₊`, `φ₋`:
* `cz_sumLoop`: `μ(Φ_{S ⊕ S'}) = μ(Φ_S) + μ(Φ_{S'})`.
* **`orbit_index`**: on the spaces with weight `e^{δ|s|}`, `ind D = μ(P₊) - μ(P₋) - 2`.
* **`orbit_index_constants`**: with the asymptotic constants, `2` real dimensions at each end, the index is `μ(P₊) - μ(P₋) + 2`.  The
  automorphisms of `ℝ × S¹` have dimension `2`, which gives the number `μ(P₊) - μ(P₋)` of the source for the space of unparametrized cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace Manifold
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg GWMemoir.NegWeight GWMemoir.General

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

/-! ### Direct sums -/

section Sum

variable {F₁ F₂ V : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {J₁ : ComplexStr F₁} {J₂ : ComplexStr F₂} {J : ComplexStr V}

/-- The fundamental solution of a direct sum. -/
theorem isFundamental_sum (e : Splitting J₁ J₂ J) {S₁ : C(S¹, F₁ →L[ℝ] F₁)} {S₂ : C(S¹, F₂ →L[ℝ] F₂)} {S : C(S¹, V →L[ℝ] V)}
    (hS : ∀ x, S x = e.sumL (S₁ x) (S₂ x)) {Φ₁ : SpArc J₁} {Φ₂ : SpArc J₂} (h₁ : IsFundamental (jLoop J₁ S₁) Φ₁)
    (h₂ : IsFundamental (jLoop J₂ S₂) Φ₂) : IsFundamental (jLoop J S) (sumArc e Φ₁ Φ₂) := by
  obtain ⟨X₁, h1, h1'⟩ := h₁
  obtain ⟨X₂, h2, h2'⟩ := h₂
  refine ⟨fun t => e.sumL (X₁ t) (X₂ t), fun t ht => ?_, fun t => ?_⟩
  · have a1 := (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) e.i₁).clm_comp ((h1 t ht).clm_comp (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) e.p₁))
    have a2 := (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) e.i₂).clm_comp ((h2 t ht).clm_comp (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) e.p₂))
    refine (a1.add a2).congr_deriv ?_
    ext v
    simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, zero_add, add_zero]
    change e.i₁ (J₁.J (S₁ t (X₁ t (e.p₁ v)))) + e.i₂ (J₂.J (S₂ t (X₂ t (e.p₂ v)))) = J.J (S t (e.sumL (X₁ t) (X₂ t) v))
    rw [hS, e.sumL_apply (S₁ t), e.p₁_sumL, e.p₂_sumL, map_add, e.complex₁, e.complex₂]
  · change e.sumL (Φ₁.path t : F₁ →L[ℝ] F₁) (Φ₂.path t : F₂ →L[ℝ] F₂) = _
    rw [h1' t, h2' t]

end Sum

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : ComplexStr F}

/-- `ℂ ⊕ F` with `i ⊕ J₀`. -/
def sumSplit (J₀ : ComplexStr F) : Splitting iStr J₀ (sumCS J₀) where
  i₁ := ((sumE F).symm : ℂ × F →L[ℝ] SumV F).comp (ContinuousLinearMap.inl ℝ ℂ F)
  i₂ := ((sumE F).symm : ℂ × F →L[ℝ] SumV F).comp (ContinuousLinearMap.inr ℝ ℂ F)
  isom₁ u v := by
    change ⟪(sumE F).symm (u, 0), (sumE F).symm (v, 0)⟫ = _
    rw [inner_sumV, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, add_zero]
  isom₂ u v := by
    change ⟪(sumE F).symm (0, u), (sumE F).symm (0, v)⟫ = _
    rw [inner_sumV, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, zero_add]
  orth u v := by
    change ⟪(sumE F).symm (u, 0), (sumE F).symm (0, v)⟫ = _
    rw [inner_sumV, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, inner_zero_right, add_zero]
  span w := ⟨(sumE F w).1, (sumE F w).2, by
    change w = (sumE F).symm ((sumE F w).1, 0) + (sumE F).symm (0, (sumE F w).2)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]; exact ((sumE F).symm_apply_apply w).symm⟩
  complex₁ v := (sumE F).injective (by
    change sumE F ((sumE F).symm (iStr.J v, 0)) = sumE F (sumMap iStr.J J₀.J ((sumE F).symm (v, 0)))
    rw [sumE_sumMap, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero])
  complex₂ v := (sumE F).injective (by
    change sumE F ((sumE F).symm (0, J₀.J v)) = sumE F (sumMap iStr.J J₀.J ((sumE F).symm (0, v)))
    rw [sumE_sumMap, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero])

theorem sumL_sumSplit (A : ℂ →L[ℝ] ℂ) (B : F →L[ℝ] F) : (sumSplit J₀).sumL A B = sumMap A B := ContinuousLinearMap.ext fun w => by
  obtain ⟨u, v, rfl⟩ := (sumSplit J₀).span w
  rw [map_add, Splitting.sumL_i₁, Splitting.sumL_i₂]
  refine (sumE F).injective ?_
  rw [sumE_sumMap, map_add, map_add]
  change sumE F ((sumE F).symm (A u, 0)) + sumE F ((sumE F).symm (0, B v)) =
    (A (sumE F ((sumE F).symm (u, 0)) + sumE F ((sumE F).symm (0, v))).1, B (sumE F ((sumE F).symm (u, 0)) + sumE F ((sumE F).symm (0, v))).2)
  simp

/-- The smooth loop `0 ⊕ S`. -/
def sumSmLoop (S : SmLoop F) : SmLoop (SumV F) := ⟨sumS S.1, isSymm_sumS S.2.1, isLoopSmooth_sumS S.2.2⟩

theorem cdim_iStr : iStr.cdim = 1 := by
  have h := iStr.finrank_eq
  rw [Complex.finrank_real_complex] at h; omega

theorem ne_two_pi {c : ℝ} (h0 : c ≠ 0) (h : |c| < 2 * Real.pi) (k : ℤ) : c ≠ k * (2 * Real.pi) := fun hk => by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [hk, abs_mul, abs_of_pos hp] at h
  have h1 : |(k : ℝ)| < 1 := by by_contra hn; nlinarith [not_lt.1 hn]
  have h2 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [h2, Int.cast_zero, zero_mul] at hk; exact h0 hk

/-- **The index of `(0 ⊕ S) + c`** is `μ(Φ_{S + c}) + 2 ⌊c / 2π⌋ + 1`. -/
theorem cz_sumLoop (S : SmLoop F) {c : ℝ} (h0 : c ≠ 0) (hc : |c| < 2 * Real.pi) (h : (S.shift c).Nd J₀) (h' : ((sumSmLoop S).shift c).Nd (sumCS J₀)) :
    ((sumSmLoop S).shift c).cz h' = (S.shift c).cz h + (2 * ⌊c / (2 * Real.pi)⌋ + 1) := by
  obtain ⟨Φ, hΦ⟩ := SmLoop.exists_arc h
  have h1 := isFundamental_scalar iStr (ne_two_pi h0 hc)
  have h2 : IsFundamental (jLoop (sumCS J₀) ((sumSmLoop S).shift c).1) (sumArc (sumSplit J₀) _ Φ) := isFundamental_sum (sumSplit J₀) (fun x => by
    rw [sumL_sumSplit]
    refine ContinuousLinearMap.ext fun v => (sumE F).injective ?_
    rw [sumE_sumMap]
    change sumE F (shiftS (sumS S.1) (-c) x v) = (c • (sumE F v).1, shiftS S.1 (-c) x (sumE F v).2)
    rw [shiftS_apply, shiftS_apply, map_sub, map_smul, sumE_sumS]
    refine Prod.ext ?_ rfl
    change 0 - (-c) • (sumE F v).1 = _
    module) h1 hΦ
  rw [SmLoop.cz_eq _ h2, cz_sum, cz_scalar iStr (ne_two_pi h0 hc), cdim_iStr, SmLoop.cz_eq h hΦ]; push_cast; ring

theorem cz_sumLoop_pos (S : SmLoop F) {ε : ℝ} (hε : 0 < ε) (hc : ε < 2 * Real.pi) (h : (S.shift ε).Nd J₀) (h' : ((sumSmLoop S).shift ε).Nd (sumCS J₀)) :
    ((sumSmLoop S).shift ε).cz h' = (S.shift ε).cz h + 1 := by
  rw [cz_sumLoop S hε.ne' (by rwa [abs_of_pos hε]) h]
  have : ⌊ε / (2 * Real.pi)⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by positivity, (div_lt_one (by positivity)).2 hc⟩
  rw [this]; ring

theorem cz_sumLoop_neg (S : SmLoop F) {ε : ℝ} (hε : 0 < ε) (hc : ε < 2 * Real.pi) (h : (S.shift (-ε)).Nd J₀)
    (h' : ((sumSmLoop S).shift (-ε)).Nd (sumCS J₀)) : ((sumSmLoop S).shift (-ε)).cz h' = (S.shift (-ε)).cz h - 1 := by
  rw [cz_sumLoop S (neg_ne_zero.2 hε.ne') (by rwa [abs_neg, abs_of_pos hε]) h]
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have : ⌊-ε / (2 * Real.pi)⌋ = -1 := by
    rw [Int.floor_eq_iff]; push_cast
    exact ⟨by rw [le_div_iff₀ hp]; linarith, by rw [neg_add_cancel, div_lt_iff₀ hp]; linarith⟩
  rw [this]; ring

theorem finrank_kerLoops_sum {S : SmLoop F} (h : S.Nd J₀) : finrank ℝ (kerLoops (sumCS J₀) (sumSmLoop S).1) = 2 := by
  obtain ⟨e, -, -⟩ := exists_kerBasis (J₀ := J₀) (S := S.1) h one_ne_zero
  exact (finrank_eq_card_basis e).trans (Fintype.card_fin 2)

/-- The gap of `0 ⊕ S`. -/
theorem exists_sum_gap {S : SmLoop F} (h : S.Nd J₀) : ∃ r > 0, r < 2 * Real.pi ∧ ∀ ε, 0 < ε → ε < r →
    (∀ μ ∈ specSet (asymOp J₀ S.1), ε < |μ|) ∧ ∀ μ ∈ specSet (asymOp (sumCS J₀) (sumSmLoop S).1), |μ| ≤ ε → μ = 0 := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hg : 0 < S.gap J₀ := S.gap_pos
  refine ⟨min (S.gap J₀) Real.pi, lt_min hg Real.pi_pos, (min_le_right _ _).trans_lt (by linarith [Real.pi_pos]), fun ε h0 h1 => ?_⟩
  have h2 : ∀ μ ∈ specSet (asymOp J₀ S.1), ε < |μ| := fun μ hμ => by
    by_contra hn
    have := S.gap_spec μ hμ ((not_lt.1 hn).trans (h1.le.trans (min_le_left _ _)))
    exact h (this ▸ hμ)
  exact ⟨h2, spec_sum (h1.trans_le ((min_le_right _ _).trans (by linarith [Real.pi_pos]))) h2⟩

/-! ### Two ends `0 ⊕ S_±` -/

section Ends

variable {N : ℕ} {b : OrthonormalBasis (Fin N) ℝ (SumV F)} {Par : Type*} [TopologicalSpace Par] {δ : ℕ → ℝ}
  (D : TwoEnds (sumCS J₀) b Par δ) {Sm Sp : SmLoop F}

/-- **The index for the ends `0 ⊕ S_±`**, `0 ∉ σ(-J₀ ∂_t - S_±)`, without the asymptotic constants: `μ(Φ_{S_+}) - μ(Φ_{S_-}) - 2`. -/
theorem sum_index (hSm : D.Sm = sumS Sm.1) (hSp : D.Sp = sumS Sp.1) {Φm Φp : SpArc J₀} (hm : IsFundamental (jLoop J₀ Sm.1) Φm)
    (hp : IsFundamental (jLoop J₀ Sp.1) Φp) (ℓ : ℕ) (hmono : StrictMono δ) (p : Par) (m : ℕ) :
    fredholmIndex (D.op ℓ hmono p m) = cz Φp - cz Φm - 2 := by
  have hΔ : 0 < D.Δ := (D.pos 0).trans (D.lt 0)
  have ndm := SmLoop.nd_of_arc hm
  have ndp := SmLoop.nd_of_arc hp
  obtain ⟨r, hr, hr2, hr'⟩ := exists_sum_gap ndm
  obtain ⟨q, hq, hq2, hq'⟩ := exists_sum_gap ndp
  have h3 : 0 < min (min r q) D.Δ := lt_min (lt_min hr hq) hΔ
  obtain ⟨ε, hε, hlt⟩ := exists_between h3
  have l1 : ε < r := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have l2 : ε < q := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have em : D.loopM = sumSmLoop Sm := Subtype.ext hSm
  have ep : D.loopP = sumSmLoop Sp := Subtype.ext hSp
  obtain ⟨nm, np, e⟩ := D.index_eq_cz_of_gap ℓ hmono p m hε (hlt.trans_le (min_le_right _ _))
  have g1 := (hr' ε hε l1).1
  have g2 := (hq' ε hε l2).1
  have n1 : (Sm.shift ε).Nd J₀ := SmLoop.nd_shift.2 fun h => absurd (g1 _ h) (by rw [abs_of_pos hε]; exact lt_irrefl _)
  have n2 : (Sp.shift (-ε)).Nd J₀ := SmLoop.nd_shift.2 fun h => absurd (g2 _ h) (by rw [abs_neg, abs_of_pos hε]; exact lt_irrefl _)
  have c1 := (SmLoop.cz_congr (congrArg (fun L => SmLoop.shift L ε) em) nm).trans (cz_sumLoop_pos Sm hε (l1.trans hr2) n1 _)
  have c2 := (SmLoop.cz_congr (congrArg (fun L => SmLoop.shift L (-ε)) ep) np).trans (cz_sumLoop_neg Sp hε (l2.trans hq2) n2 _)
  rw [SmLoop.cz_shift_of_gap Sm ndm (by rw [abs_of_pos hε]; exact g1) n1, SmLoop.cz_eq ndm hm] at c1
  rw [SmLoop.cz_shift_of_gap Sp ndp (by rw [abs_neg, abs_of_pos hε]; exact g2) n2, SmLoop.cz_eq ndp hp] at c2
  have key : ∀ {i a b x y : ℤ}, i = a - b → b = y + 1 → a = x - 1 → i = x - y - 2 := by omega
  exact key e c1 c2

/-- **The index with the asymptotic constants** `(z₊, 0)`, `(z₋, 0)`, `z_± ∈ ℂ`: `μ(Φ_{S_+}) - μ(Φ_{S_-}) + 2`. -/
theorem sum_index_constants (hSm : D.Sm = sumS Sm.1) (hSp : D.Sp = sumS Sp.1) {Φm Φp : SpArc J₀} (hm : IsFundamental (jLoop J₀ Sm.1) Φm)
    (hp : IsFundamental (jLoop J₀ Sp.1) Φp) (ℓ : ℕ) (hmono : StrictMono δ) (p : Par) (m : ℕ) {C : Type} [NormedAddCommGroup C]
    [NormedSpace ℝ C] [FiniteDimensional ℝ C] (hC : finrank ℝ C = finrank ℝ (kerLoops (sumCS J₀) D.Sp) + finrank ℝ (kerLoops (sumCS J₀) D.Sm))
    (lam : ScOperator (ScBanach.const C) (scDnN N ℓ δ (D.pos 0).le hmono)) : finrank ℝ C = 4 ∧
      fredholmIndex (((D.op ℓ hmono p).comp (ScBanach.prodFstOp (scUpN N ℓ δ (D.pos 0).le hmono) (ScBanach.const C)) +
        lam.comp (ScBanach.prodSndOp (scUpN N ℓ δ (D.pos 0).le hmono) (ScBanach.const C))) m) = cz Φp - cz Φm + 2 := by
  have h4 : finrank ℝ C = 4 := by
    rw [hC, hSm, hSp]
    have h1 := finrank_kerLoops_sum (SmLoop.nd_of_arc hm)
    have h2 := finrank_kerLoops_sum (SmLoop.nd_of_arc hp)
    have h1' : finrank ℝ (kerLoops (sumCS J₀) (sumS Sm.1)) = 2 := h1
    have h2' : finrank ℝ (kerLoops (sumCS J₀) (sumS Sp.1)) = 2 := h2
    rw [h1', h2']
  refine ⟨h4, ((D.isScFredholm_constants ℓ hmono p lam).2 m).trans ?_⟩
  rw [sum_index D hSm hSp hm hp ℓ hmono p 0, h4]; push_cast; ring

end Ends

/-! ### Periodic orbits -/

section Orbits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {Pm Pp : PeriodicOrbit E Q} {φm φp : SpecialCoord J J₀}

/-- The loop `-k J₀ B(kt)` of a periodic orbit. -/
def orbitSmLoop (hP : IsReebOrbit H Pm) (hφ : φm.IsFor Pm) : SmLoop F :=
  ⟨skewLoop J₀ (asymLoop φm Pm), isSymm_skewLoop (isSymmLoop_asymLoop hP hφ), isLoopSmooth_skewLoop φm Pm⟩

theorem orbitLoop_arc (hP : IsReebOrbit H Pm) (hφ : φm.IsFor Pm) (hn : Pm.IsNondegenerate H) :
    IsFundamental (jLoop J₀ (orbitSmLoop hP hφ).1) (orbitArc hP hφ hn) := by
  have e : jLoop J₀ (orbitSmLoop hP hφ).1 = asymLoop φm Pm := jLoop_skewLoop _
  rw [e]; exact orbitArc_spec hP hφ hn

variable {N : ℕ} {b : OrthonormalBasis (Fin N) ℝ (SumV F)} {Par : Type*} [TopologicalSpace Par] {δ : ℕ → ℝ}
  (D : TwoEnds (sumCS J₀) b Par δ) (hPm : IsReebOrbit H Pm) (hPp : IsReebOrbit H Pp) (hφm : φm.IsFor Pm) (hφp : φp.IsFor Pp)
  (hnm : Pm.IsNondegenerate H) (hnp : Pp.IsNondegenerate H)

/-- **The index on a cylinder from `P₋` to `P₊`**, without the asymptotic constants: `μ(P₊) - μ(P₋) - 2`. -/
theorem orbit_index (hSm : D.Sm = asymS φm Pm) (hSp : D.Sp = asymS φp Pp) (ℓ : ℕ) (hmono : StrictMono δ) (p : Par) (m : ℕ) :
    fredholmIndex (D.op ℓ hmono p m) = orbitIndex hPp hφp hnp - orbitIndex hPm hφm hnm - 2 :=
  sum_index D (Sm := orbitSmLoop hPm hφm) (Sp := orbitSmLoop hPp hφp) hSm hSp (orbitLoop_arc hPm hφm hnm) (orbitLoop_arc hPp hφp hnp) ℓ hmono p m

/-- **The index with the asymptotic constants**: `μ(P₊) - μ(P₋) + 2`.  `C` is the space of the asymptotic constants, of the dimension of
`ker A_+ ⊕ ker A_-`, which is `4`. -/
theorem orbit_index_constants (hSm : D.Sm = asymS φm Pm) (hSp : D.Sp = asymS φp Pp) (ℓ : ℕ) (hmono : StrictMono δ) (p : Par) (m : ℕ)
    {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    (hC : finrank ℝ C = finrank ℝ (kerLoops (sumCS J₀) D.Sp) + finrank ℝ (kerLoops (sumCS J₀) D.Sm))
    (lam : ScOperator (ScBanach.const C) (scDnN N ℓ δ (D.pos 0).le hmono)) : finrank ℝ C = 4 ∧
      fredholmIndex (((D.op ℓ hmono p).comp (ScBanach.prodFstOp (scUpN N ℓ δ (D.pos 0).le hmono) (ScBanach.const C)) +
        lam.comp (ScBanach.prodSndOp (scUpN N ℓ δ (D.pos 0).le hmono) (ScBanach.const C))) m) =
          orbitIndex hPp hφp hnp - orbitIndex hPm hφm hnm + 2 :=
  sum_index_constants D (Sm := orbitSmLoop hPm hφm) (Sp := orbitSmLoop hPp hφp) hSm hSp (orbitLoop_arc hPm hφm hnm) (orbitLoop_arc hPp hφp hnp)
    ℓ hmono p m hC lam

include hPm hPp hφm hφp in
/-- **Such operators exist** for any two periodic orbits. -/
theorem exists_orbit_ends (b : OrthonormalBasis (Fin N) ℝ (SumV F)) : ∃ δ : ℕ → ℝ, StrictMono δ ∧
    ∃ D : TwoEnds (sumCS J₀) b (Icc (0 : ℝ) 1) δ, D.Sp = asymS φp Pp ∧ D.Sm = asymS φm Pm := by
  obtain ⟨δ, h1, D, h2, h3, -⟩ := TwoEnds.example (sumCS J₀) b (isSymm_sumS (orbitSmLoop hPp hφp).2.1) (isSymm_sumS (orbitSmLoop hPm hφm).2.1)
    (isLoopSmooth_sumS (orbitSmLoop hPp hφp).2.2) (isLoopSmooth_sumS (orbitSmLoop hPm hφm).2.2)
  exact ⟨δ, h1, D, h2, h3⟩

end Orbits

end SFT.Fredholm
