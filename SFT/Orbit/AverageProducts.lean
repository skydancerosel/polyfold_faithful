import SFT.Orbit.AverageEstimate

/-!
# The comparison of a pair of maps with its average: the terms are sc-smooth

Fish–Hofer, *Polyfold and SFT Notes II: Local-Local M-Polyfold Constructions*, Lemma 3.49 and the proof of
Proposition 3.48.  The notation is that of `SFT.Orbit.AverageEstimate`: `R = φ(|a|)`, `Δ` is the phase shift,
`B(u, Δ) = ∫₀¹ γ₀'(u + τΔ) dτ`.

* `diffP`: `k^x = -β(s - R/2 - 2) · Δ · B(k t + m, Δ)` on `ℝ⁺ × S¹`, and `diffN`:
  `k^y = -β(-s' - R/2 - 2) · Δ · B(k t' + n, Δ)` on `ℝ⁻ × S¹`, written with linear forms `l_j` on `V` (for
  `V = ℝ^N` the coordinates).  By `fn_diffP`, `fn_diffN` they are
  `β(s - R/2 - 2) (γ₀(k t + m) - γ₀(k t + m + Δ))` and the same with `n` on `ℝ⁻`: the difference of the asymptotic
  orbits of `q` and of the average.
* **`isScSmooth_diffP`, `isScSmooth_diffN`**: both are sc-smooth, with the value `0` at `a = 0`.
* In the source `n = m + kϑ`.  Here `n` is a real variable of its own.  In the coordinates `(m, ϑ)` of the space of orbit
  pairs `ϑ` is a coordinate, also for `r = 0`, and `a = ρ e^{-2πiϑ}` is a function of `ρ` and `ϑ`;
  **`isScSmooth_diffN_polar`** is the statement in the independent variables `(ρ, ϑ, m, h)`, with
  `n = m + kϑ`; for `ρ > 0` this `ϑ` is the twist of `a` modulo `1` (`diffN_glTwist`).  `diffN_add_int`: `k^y` depends on `n` modulo `1` only, hence on `ϑ` modulo `1` only.
* `firstShift`: `ε₁ = ½ ∮ [b^x(R/2, t) + b^y(-R/2, t)] dt`, and `firstP`, `firstN`: the first components
  `-ε₁ β(s - R/2 - 2)`, `-ε₁ β(-s' - R/2 - 2)`; they are sc-smooth in `(a, b)` (`isScSmooth_firstShift`,
  `isScSmooth_firstP`, `isScSmooth_firstN`), with the value `0` at `a = 0`.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev MeasureTheory
open GWMemoir GWMemoir.Neck
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace SFT

local notation "S¹" => UnitAddCircle

/-! ## 1. Multiplication by `B(k t + m, Δ)` -/

section Product

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {γ : S¹ → V}
  {κ : Type} [Fintype κ] {I : Set ℝ} {F : ScBanach} (M : Orbit.SobModel I F) (hk : ∀ m, 2 ≤ M.k m)

/-- `v ↦ (v · l_j(B(k t + m, Δ)))_j`, for a scalar function `v` on `I × S¹`. -/
def velProduct (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (k : ℤ) (l : κ → V →L[ℝ] ℝ) (m Δ : ℝ) (v : F 0) : (vecSc κ F) 0 :=
  M.compSc (fun j => nem_velAverage hγ k (l j)) hk ((m, Δ), fun _ => v)

theorem fn_velProduct (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (k : ℤ) (l : κ → V →L[ℝ] ℝ) (m Δ : ℝ) (v : F 0) (j : κ) :
    ∀ᵐ y ∂cyl, y.1 ∈ I → M.fn (m := 0) (velProduct M hk hγ k l m Δ v j) y =
      M.fn (m := 0) v y * l j (velAverage γ (k * y.2 + m) Δ) :=
  M.fn_compSc (fun j => nem_velAverage hγ k (l j)) hk (m, Δ) (fun _ => v) j

/-- **The product with `B(k t + m, Δ)` is sc-smooth** in all variables. -/
theorem isScSmooth_velProduct (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (k : ℤ) (l : κ → V →L[ℝ] ℝ) {E : ScBanach}
    {U : Set (E 0)} (hU : IsScDomain E U) {μ D : E 0 → ℝ} {v : E 0 → F 0}
    (hμ : IsScSmooth (E := E) (F := ScBanach.const ℝ) U μ) (hD : IsScSmooth (E := E) (F := ScBanach.const ℝ) U D)
    (hv : IsScSmooth (E := E) (F := F) U v) :
    IsScSmooth (E := E) (F := vecSc κ F) U fun x => velProduct M hk hγ k l (μ x) (D x) (v x) := by
  have h1 := M.isScSmooth_compSc (fun j => nem_velAverage hγ k (l j)) hk
  have h2 : IsScSmooth (E := E) (F := ScBanach.const (ℝ × ℝ)) U fun x => (μ x, D x) := by
    have h3 : IsScSmooth (E := (ScBanach.const ℝ).prod (ScBanach.const ℝ)) (F := ScBanach.const (ℝ × ℝ)) univ
        fun p => p := IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) contDiff_id.contDiffOn
    exact IsScSmooth.comp hU (isScDomain_univ _) h3 (hμ.scPair hU hD) fun _ _ => mem_univ _
  have h4 : IsScSmooth (E := E) (F := vecSc Unit F) U fun x => fun _ => v x :=
    IsScSmooth.comp hU (isScDomain_univ _)
      ((piOp (F := fun _ : Unit => F) fun _ => ScOperator.id F).isScSmooth (isScDomain_univ _)) hv fun _ _ => mem_univ _
  exact IsScSmooth.comp hU (isScDomain_univ _) h1 (h2.scPair hU h4) fun _ _ => mem_univ _

theorem velProduct_add_int (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (k : ℤ) (l : κ → V →L[ℝ] ℝ) (m Δ : ℝ) (n : ℤ) (v : F 0) :
    velProduct M hk hγ k l (m + n) Δ v = velProduct M hk hγ k l m Δ v := by
  funext j
  refine (M.ext_iff (m := 0) _ _).2 ?_
  filter_upwards [fn_velProduct M hk hγ k l (m + n) Δ v j, fn_velProduct M hk hγ k l m Δ v j] with y e1 e2 hy
  have hp : Function.Periodic (fun u => velAverage γ u Δ) 1 := fun u => velAverage_add_one γ u Δ
  have h := hp.int_mul n (k * y.2 + m)
  simp only [mul_one] at h
  rw [e1 hy, e2 hy, ← add_assoc, h]

theorem velProduct_zero (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (k : ℤ) (l : κ → V →L[ℝ] ℝ) (m Δ : ℝ) :
    velProduct M hk hγ k l m Δ 0 = 0 := by
  have h0 : ∀ᵐ y ∂cyl, y.1 ∈ I → M.fn (m := 0) (0 : F 0) y = 0 := by
    filter_upwards [M.fn_π (m := 0) 0, val_zero_ae (k := M.k 0) (hd := M.δ_nonneg 0)] with y e1 e2 hy
    have h := e1 hy
    rw [map_zero] at h
    exact h.trans e2
  funext j
  refine (M.ext_iff (m := 0) _ _).2 ?_
  filter_upwards [fn_velProduct M hk hγ k l m Δ 0 j, h0] with y e1 e2 hy
  rw [e1 hy, e2 hy, zero_mul]; exact (e2 hy).symm

end Product

/-! ## 2. The `V`-valued terms -/

section Terms

variable (ℓ ℓ' : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hℓ : 2 ≤ ℓ) (hℓ' : 2 ≤ ℓ')
  {β : ℝ → ℝ} (hβ : IsCutoff β) {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
  {γ : C(S¹, V)} {A : AveragingCoordinate γ} {ε : ℝ}

/-- **The map** `k^x = -β(s - R/2 - 2) · Δ · B(k t + m, Δ)` on `ℝ⁺ × S¹`, `Δ = Δ(a, m, h)`; the component `j` is its
value under the linear form `l_j`. -/
def diffP (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ) (T : (ι → ℝ) →L[ℝ] V) (l : κ → V →L[ℝ] ℝ)
    (a : ℂ) (m : ℝ) (h : (pairSc ℓ δ h0 hmono ι) 0) : (vecSc κ (scHalfPosOff ℓ' δ h0 hmono)) 0 :=
  velProduct (posModel ℓ' δ h0 hmono) (fun m => (hℓ'.trans (Nat.le_add_right _ m) : 2 ≤ ℓ' + m)) hγ k (fun j => -l j) m
    (phaseShift A hε.1 k (m : S¹) (midCurve ℓ δ h0 hmono hℓ T a h))
    (stepP (isStep_β2 hβ) ℓ' δ h0 hmono (glLength a / 2) 0
      (phaseShift A hε.1 k (m : S¹) (midCurve ℓ δ h0 hmono hℓ T a h)))

/-- **The map** `k^y = -β(-s' - R/2 - 2) · Δ · B(k t' + n, Δ)` on `ℝ⁻ × S¹`, `Δ = Δ(a, m, h)`; in the source
`n = m + kϑ`. -/
def diffN (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ) (T : (ι → ℝ) →L[ℝ] V) (l : κ → V →L[ℝ] ℝ)
    (a : ℂ) (m n : ℝ) (h : (pairSc ℓ δ h0 hmono ι) 0) : (vecSc κ (scHalfNegOff ℓ' δ h0 hmono)) 0 :=
  velProduct (negModel ℓ' δ h0 hmono) (fun m => (hℓ'.trans (Nat.le_add_right _ m) : 2 ≤ ℓ' + m)) hγ k (fun j => -l j) n
    (phaseShift A hε.1 k (m : S¹) (midCurve ℓ δ h0 hmono hℓ T a h))
    (stepN (isStep_β2 hβ) ℓ' δ h0 hmono (glLength a / 2) 0
      (phaseShift A hε.1 k (m : S¹) (midCurve ℓ δ h0 hmono hℓ T a h)))

variable {ℓ ℓ' δ h0 hmono hℓ hℓ'}

/-- **The values of `k^x`**: `β(s - R/2 - 2) l_j(γ₀(k t + m) - γ₀(k t + m + Δ))`. -/
theorem fn_diffP (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ) (T : (ι → ℝ) →L[ℝ] V)
    (l : κ → V →L[ℝ] ℝ) (a : ℂ) (m : ℝ) (h : (pairSc ℓ δ h0 hmono ι) 0) (j : κ) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioi (0 : ℝ) →
      (posModel ℓ' δ h0 hmono).fn (m := 0) (diffP ℓ ℓ' δ h0 hmono hℓ hℓ' hβ hγ hε k T l a m h j) y =
        β (y.1 - glLength a / 2 - 2) * l j (γ (k • (y.2 : S¹) + (m : S¹)) - γ (k • (y.2 : S¹) +
          ((m + phaseShift A hε.1 k (m : S¹) (midCurve ℓ δ h0 hmono hℓ T a h) : ℝ) : S¹))) := by
  filter_upwards [fn_velProduct (posModel ℓ' δ h0 hmono) (fun m => (hℓ'.trans (Nat.le_add_right _ m) : 2 ≤ ℓ' + m)) hγ k
      (fun j => -l j) m (phaseShift A hε.1 k (m : S¹) (midCurve ℓ δ h0 hmono hℓ T a h))
      (stepP (isStep_β2 hβ) ℓ' δ h0 hmono (glLength a / 2) 0
        (phaseShift A hε.1 k (m : S¹) (midCurve ℓ δ h0 hmono hℓ T a h))) j,
    fn_stepP (ℓ := ℓ') (h0 := h0) (hmono := hmono) (isStep_β2 hβ) (glLength a / 2)
      (phaseShift A hε.1 k (m : S¹) (midCurve ℓ δ h0 hmono hℓ T a h))] with y e1 e2 hy
  refine (e1 hy).trans ?_
  have h3 := loop_shift_sub hγ k y.2 m (phaseShift A hε.1 k (m : S¹) (midCurve ℓ δ h0 hmono hℓ T a h))
  rw [e2 hy, ← neg_sub (γ (k • (y.2 : S¹) + ((m + _ : ℝ) : S¹))), h3, map_neg, map_smul, smul_eq_mul]
  change _ * (-(l j (velAverage γ (k * y.2 + m) _))) = _
  ring

/-- **The values of `k^y`**: `β(-s' - R/2 - 2) l_j(γ₀(k t' + n) - γ₀(k t' + n + Δ))`. -/
theorem fn_diffN (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ) (T : (ι → ℝ) →L[ℝ] V)
    (l : κ → V →L[ℝ] ℝ) (a : ℂ) (m n : ℝ) (h : (pairSc ℓ δ h0 hmono ι) 0) (j : κ) :
    ∀ᵐ y ∂cyl, y.1 ∈ Iio (0 : ℝ) →
      (negModel ℓ' δ h0 hmono).fn (m := 0) (diffN ℓ ℓ' δ h0 hmono hℓ hℓ' hβ hγ hε k T l a m n h j) y =
        β (-y.1 - glLength a / 2 - 2) * l j (γ (k • (y.2 : S¹) + (n : S¹)) - γ (k • (y.2 : S¹) +
          ((n + phaseShift A hε.1 k (m : S¹) (midCurve ℓ δ h0 hmono hℓ T a h) : ℝ) : S¹))) := by
  filter_upwards [fn_velProduct (negModel ℓ' δ h0 hmono) (fun m => (hℓ'.trans (Nat.le_add_right _ m) : 2 ≤ ℓ' + m)) hγ k
      (fun j => -l j) n (phaseShift A hε.1 k (m : S¹) (midCurve ℓ δ h0 hmono hℓ T a h))
      (stepN (isStep_β2 hβ) ℓ' δ h0 hmono (glLength a / 2) 0
        (phaseShift A hε.1 k (m : S¹) (midCurve ℓ δ h0 hmono hℓ T a h))) j,
    fn_stepN (ℓ := ℓ') (h0 := h0) (hmono := hmono) (isStep_β2 hβ) (glLength a / 2)
      (phaseShift A hε.1 k (m : S¹) (midCurve ℓ δ h0 hmono hℓ T a h))] with y e1 e2 hy
  refine (e1 hy).trans ?_
  have h3 := loop_shift_sub hγ k y.2 n (phaseShift A hε.1 k (m : S¹) (midCurve ℓ δ h0 hmono hℓ T a h))
  rw [e2 hy, ← neg_sub (γ (k • (y.2 : S¹) + ((n + _ : ℝ) : S¹))), h3, map_neg, map_smul, smul_eq_mul]
  change _ * (-(l j (velAverage γ (k * y.2 + n) _))) = _
  ring

/-- `k^x = 0` at `a = 0`. -/
theorem diffP_zero (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ) (T : (ι → ℝ) →L[ℝ] V)
    (l : κ → V →L[ℝ] ℝ) (m : ℝ) (h : (pairSc ℓ δ h0 hmono ι) 0) :
    diffP ℓ ℓ' δ h0 hmono hℓ hℓ' hβ hγ hε k T l 0 m h = 0 := by
  rw [diffP, cutPhaseP_zero hβ]; exact velProduct_zero _ _ hγ k _ _ _

/-- `k^y = 0` at `a = 0`. -/
theorem diffN_zero (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ) (T : (ι → ℝ) →L[ℝ] V)
    (l : κ → V →L[ℝ] ℝ) (m n : ℝ) (h : (pairSc ℓ δ h0 hmono ι) 0) :
    diffN ℓ ℓ' δ h0 hmono hℓ hℓ' hβ hγ hε k T l 0 m n h = 0 := by
  rw [diffN, cutPhaseN_zero hβ]; exact velProduct_zero _ _ hγ k _ _ _

/-- `k^y` depends on the phase `n` modulo `1` only. -/
theorem diffN_add_int (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ) (T : (ι → ℝ) →L[ℝ] V)
    (l : κ → V →L[ℝ] ℝ) (a : ℂ) (m n : ℝ) (i : ℤ) (h : (pairSc ℓ δ h0 hmono ι) 0) :
    diffN ℓ ℓ' δ h0 hmono hℓ hℓ' hβ hγ hε k T l a m (n + i) h = diffN ℓ ℓ' δ h0 hmono hℓ hℓ' hβ hγ hε k T l a m n h :=
  velProduct_add_int _ _ hγ k _ _ _ i _

section Smooth

variable {E : ScBanach} {U : Set (E 0)} (hU : IsScDomain E U) {α : E 0 → ℂ} {μ ν : E 0 → ℝ}
  {η : E 0 → (pairSc ℓ δ h0 hmono ι) 0}
  (hα : IsScSmooth (E := E) (F := ScBanach.const ℂ) U α) (hαB : ∀ x ∈ U, ‖α x‖ < 1 / 4)
  (hμ : IsScSmooth (E := E) (F := ScBanach.const ℝ) U μ) (hν : IsScSmooth (E := E) (F := ScBanach.const ℝ) U ν)
  (hη : IsScSmooth (E := E) (F := pairSc ℓ δ h0 hmono ι) U η)

include hU hα hαB hμ hη in
/-- **`k^x` is sc-smooth.** -/
theorem isScSmooth_diffP (hδ : 0 < δ 0) (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ)
    (T : (ι → ℝ) →L[ℝ] V) (l : κ → V →L[ℝ] ℝ) :
    IsScSmooth (E := E) (F := vecSc κ (scHalfPosOff ℓ' δ h0 hmono)) U
      fun x => diffP ℓ ℓ' δ h0 hmono hℓ hℓ' hβ hγ hε k T l (α x) (μ x) (η x) :=
  isScSmooth_velProduct _ _ hγ k _ hU hμ (isScSmooth_phaseShift hβ hU hα hαB hμ hη hγ hε k T)
    (isScSmooth_cutPhaseP hβ hU hα hαB hμ hη hδ hγ hε k T)

include hU hα hαB hμ hν hη in
/-- **`k^y` is sc-smooth**, with the phase `n` as a variable. -/
theorem isScSmooth_diffN (hδ : 0 < δ 0) (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ)
    (T : (ι → ℝ) →L[ℝ] V) (l : κ → V →L[ℝ] ℝ) :
    IsScSmooth (E := E) (F := vecSc κ (scHalfNegOff ℓ' δ h0 hmono)) U
      fun x => diffN ℓ ℓ' δ h0 hmono hℓ hℓ' hβ hγ hε k T l (α x) (μ x) (ν x) (η x) :=
  isScSmooth_velProduct _ _ hγ k _ hU hν (isScSmooth_phaseShift hβ hU hα hαB hμ hη hγ hε k T)
    (isScSmooth_cutPhaseN hβ hU hα hαB hμ hη hδ hγ hε k T)

end Smooth

/-- **`(a, m, h) ↦ k^x` is sc-smooth** on `|a| < 1/4`. -/
theorem isScSmooth_diffP_univ (hδ : 0 < δ 0) (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ)
    (T : (ι → ℝ) →L[ℝ] V) (l : κ → V →L[ℝ] ℝ) :
    IsScSmooth (E := parSc ℓ δ h0 hmono ι) (F := vecSc κ (scHalfPosOff ℓ' δ h0 hmono)) (parDom ℓ δ h0 hmono ι)
      fun x => diffP ℓ ℓ' δ h0 hmono hℓ hℓ' hβ hγ hε k T l x.1 x.2.1 x.2.2 :=
  have h := isScSmooth_parProj (isScDomain_parDom (ℓ := ℓ) (h0 := h0) (hmono := hmono) (ι := ι))
  isScSmooth_diffP hβ isScDomain_parDom h.1 (fun _ hx => hx) h.2.1 h.2.2 hδ hγ hε k T l

/-! ### The variables `(ρ, ϑ, m, h)` -/

/-- `a = ρ e^{-2πiϑ}`. -/
def polarPar (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * p.2)

lemma norm_polarPar (p : ℝ × ℝ) : ‖polarPar p‖ = |p.1| := by
  rw [polarPar, show (-2 * Real.pi * Complex.I * p.2 : ℂ) = ((-2 * Real.pi * p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma contDiff_polarPar : ContDiff ℝ ∞ polarPar :=
  (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp)

/-- For `ρ > 0` the twist of `a = ρ e^{-2πiϑ}` is `ϑ`, modulo `ℤ`. -/
lemma glTwist_polarPar {p : ℝ × ℝ} (hp : 0 < p.1) : ∃ i : ℤ, glTwist (polarPar p) = p.2 + i := by
  have h1 := glTwist_spec (polarPar p)
  rw [norm_polarPar, abs_of_pos hp] at h1
  have h3 := mul_left_cancel₀ (show (p.1 : ℂ) ≠ 0 by exact_mod_cast hp.ne') h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨n, ?_⟩
  have h4 : (glTwist (polarPar p) : ℂ) = p.2 + n := by
    have h5 : (2 * Real.pi * Complex.I : ℂ) * (glTwist (polarPar p) - p.2 - n) = 0 := by linear_combination hn
    have h6 := (mul_eq_zero.1 h5).resolve_left (by simp [hpi, Complex.I_ne_zero])
    linear_combination h6
  exact_mod_cast h4

/-- For `ρ > 0` the phase `m + kϑ` can be computed with the twist `ϑ(a)` of `a = ρ e^{-2πiϑ}`. -/
theorem diffN_glTwist (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ) (T : (ι → ℝ) →L[ℝ] V)
    (l : κ → V →L[ℝ] ℝ) {p : ℝ × ℝ} (hp : 0 < p.1) (m : ℝ) (h : (pairSc ℓ δ h0 hmono ι) 0) :
    diffN ℓ ℓ' δ h0 hmono hℓ hℓ' hβ hγ hε k T l (polarPar p) m (m + k * glTwist (polarPar p)) h =
      diffN ℓ ℓ' δ h0 hmono hℓ hℓ' hβ hγ hε k T l (polarPar p) m (m + k * p.2) h := by
  obtain ⟨i, hi⟩ := glTwist_polarPar hp
  rw [hi, ← diffN_add_int hβ hγ hε k T l (polarPar p) m (m + k * p.2) (k * i)]
  congr 1
  push_cast; ring

/-- **`k^y` in the independent variables `(ρ, ϑ, m, h)`**: with `a = ρ e^{-2πiϑ}` the map
`-β(-s' - R/2 - 2) · Δ · B(k t' + m + kϑ, Δ)` is sc-smooth on `|ρ| < 1/4`, `ρ = 0` included. -/
theorem isScSmooth_diffN_polar (hδ : 0 < δ 0) (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ)
    (T : (ι → ℝ) →L[ℝ] V) (l : κ → V →L[ℝ] ℝ) :
    IsScSmooth (E := (ScBanach.const (ℝ × ℝ)).prod ((ScBanach.const ℝ).prod (pairSc ℓ δ h0 hmono ι)))
      (F := vecSc κ (scHalfNegOff ℓ' δ h0 hmono)) {x | |(x.1 : ℝ × ℝ).1| < 1 / 4}
      fun x => diffN ℓ ℓ' δ h0 hmono hℓ hℓ' hβ hγ hε k T l (polarPar x.1) x.2.1
        ((x.2.1 : ℝ) + k * (x.1 : ℝ × ℝ).2) x.2.2 := by
  set E := (ScBanach.const (ℝ × ℝ)).prod ((ScBanach.const ℝ).prod (pairSc ℓ δ h0 hmono ι))
  have hO : IsOpen {x : E 0 | |(x.1 : ℝ × ℝ).1| < 1 / 4} :=
    isOpen_lt ((continuous_fst.comp continuous_fst).abs :
      Continuous fun x : (ℝ × ℝ) × ℝ × (pairSc ℓ δ h0 hmono ι) 0 => |x.1.1|) continuous_const
  have hU : IsScDomain E {x : E 0 | |(x.1 : ℝ × ℝ).1| < 1 / 4} := Orbit.isScDomain_of_isOpen hO
  have h1 : IsScSmooth (E := E) (F := ScBanach.const (ℝ × ℝ)) _ fun x => x.1 := (fstSc _ _).isScSmooth hU
  have h2 : IsScSmooth (E := E) (F := ScBanach.const ℝ) _ fun x => x.2.1 := ((fstSc _ _).comp (sndSc _ _)).isScSmooth hU
  have h3 : IsScSmooth (E := E) (F := pairSc ℓ δ h0 hmono ι) _ fun x => x.2.2 :=
    ((sndSc _ _).comp (sndSc _ _)).isScSmooth hU
  have p1 : IsScSmooth (E := ScBanach.const (ℝ × ℝ)) (F := ScBanach.const ℂ) univ polarPar :=
    IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) contDiff_polarPar.contDiffOn
  have p2 : IsScSmooth (E := ScBanach.const (ℝ × ℝ)) (F := ScBanach.const ℝ) univ fun p => (k : ℝ) * (p : ℝ × ℝ).2 :=
    IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _)
      (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => (k : ℝ) * p.2).contDiffOn
  have h4 : IsScSmooth (E := E) (F := ScBanach.const ℂ) _ fun x => polarPar x.1 :=
    IsScSmooth.comp hU (isScDomain_univ _) p1 h1 fun _ _ => mem_univ _
  have h5 : IsScSmooth (E := E) (F := ScBanach.const ℝ) _ fun x => (x.2.1 : ℝ) + k * (x.1 : ℝ × ℝ).2 :=
    h2.add hU (IsScSmooth.comp hU (isScDomain_univ _) p2 h1 fun _ _ => mem_univ _)
  exact isScSmooth_diffN hβ hU h4 (fun x hx => (norm_polarPar _).trans_lt hx) h2 h5 h3 hδ hγ hε k T l

end Terms

/-! ## 3. The first components -/

section First

variable (ℓ ℓ' : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "Hp" => scHalfPosOff ℓ δ h0 hmono
local notation "Hn" => scHalfNegOff ℓ δ h0 hmono

/-- **The shift of the first component**: `ε₁ = ½ ∮ [b^x(R/2, t) + b^y(-R/2, t)] dt`, `0` at `a = 0`. -/
def firstShift (a : ℂ) : ScOperator ((Hp).prod (Hn)) (ScBanach.const ℝ) :=
  smulSc (1 / 2) ((avX ℓ δ h0 hmono hℓ a).comp (fstSc _ _) + (avY ℓ δ h0 hmono hℓ a).comp (sndSc _ _))

/-- **The first component on `ℝ⁺ × S¹`**: `-ε₁ β(s - R/2 - 2)`. -/
def firstP (a : ℂ) : ScOperator ((Hp).prod (Hn)) (scHalfPosOff ℓ' δ h0 hmono) :=
  smulSc (-1) (smulSc (1 / 2) ((rkPP (isStep_β2 hβ) ℓ ℓ' δ h0 hmono hℓ a).comp (fstSc _ _) +
    (rkPN (isStep_β2 hβ) ℓ ℓ' δ h0 hmono hℓ a).comp (sndSc _ _)))

/-- **The first component on `ℝ⁻ × S¹`**: `-ε₁ β(-s' - R/2 - 2)`. -/
def firstN (a : ℂ) : ScOperator ((Hp).prod (Hn)) (scHalfNegOff ℓ' δ h0 hmono) :=
  smulSc (-1) (smulSc (1 / 2) ((rkNP (isStep_β2 hβ) ℓ ℓ' δ h0 hmono hℓ a).comp (fstSc _ _) +
    (rkNN (isStep_β2 hβ) ℓ ℓ' δ h0 hmono hℓ a).comp (sndSc _ _)))

variable {ℓ ℓ' δ h0 hmono hℓ}

lemma firstShift_apply (a : ℂ) (m : ℕ) (b : ((Hp).prod (Hn)) m) : firstShift ℓ δ h0 hmono hℓ a m b =
    (1 / 2 : ℝ) * ((show ℝ from avX ℓ δ h0 hmono hℓ a m b.1) + (show ℝ from avY ℓ δ h0 hmono hℓ a m b.2)) := rfl

/-- The value of `firstP`; see `fn_stepP`. -/
theorem firstP_apply (a : ℂ) (b : ((Hp).prod (Hn)) 0) : firstP ℓ ℓ' δ h0 hmono hℓ hβ a 0 b =
    stepP (isStep_β2 hβ) ℓ' δ h0 hmono (glLength a / 2) 0 (-(show ℝ from firstShift ℓ δ h0 hmono hℓ a 0 b)) := by
  set S : ℝ →L[ℝ] (scHalfPosOff ℓ' δ h0 hmono) 0 := stepP (isStep_β2 hβ) ℓ' δ h0 hmono (glLength a / 2) 0
  set p : ℝ := avX ℓ δ h0 hmono hℓ a 0 b.1
  set q : ℝ := avY ℓ δ h0 hmono hℓ a 0 b.2
  change (-1 : ℝ) • ((1 / 2 : ℝ) • (S p + S q)) = S (-(1 / 2 * (p + q)))
  rw [← map_add, ← map_smul, ← map_smul]
  exact congrArg S (by simp only [smul_eq_mul]; ring)

/-- The value of `firstN`; see `fn_stepN`. -/
theorem firstN_apply (a : ℂ) (b : ((Hp).prod (Hn)) 0) : firstN ℓ ℓ' δ h0 hmono hℓ hβ a 0 b =
    stepN (isStep_β2 hβ) ℓ' δ h0 hmono (glLength a / 2) 0 (-(show ℝ from firstShift ℓ δ h0 hmono hℓ a 0 b)) := by
  set S : ℝ →L[ℝ] (scHalfNegOff ℓ' δ h0 hmono) 0 := stepN (isStep_β2 hβ) ℓ' δ h0 hmono (glLength a / 2) 0
  set p : ℝ := avX ℓ δ h0 hmono hℓ a 0 b.1
  set q : ℝ := avY ℓ δ h0 hmono hℓ a 0 b.2
  change (-1 : ℝ) • ((1 / 2 : ℝ) • (S p + S q)) = S (-(1 / 2 * (p + q)))
  rw [← map_add, ← map_smul, ← map_smul]
  exact congrArg S (by simp only [smul_eq_mul]; ring)

/-- `ε₁ = 0` at `a = 0`; so the first components are `0` there. -/
theorem firstShift_zero (m : ℕ) (b : ((Hp).prod (Hn)) m) : firstShift ℓ δ h0 hmono hℓ 0 m b = 0 := by
  rw [firstShift_apply, avX_zero, avY_zero]
  exact (congrArg ((1 / 2 : ℝ) * ·) (add_zero (0 : ℝ))).trans (mul_zero _)

theorem isScFam_firstShift (n : ℕ) :
    IsScFam n ℂ ((Hp).prod (Hn)) (ScBanach.const ℝ) (Metric.ball 0 (1 / 2)) (firstShift ℓ δ h0 hmono hℓ) :=
  isScFam_half (isScFam_avX n) (isScFam_avY n)

theorem isScFam_firstP (hδ : 0 < δ 0) (n : ℕ) :
    IsScFam n ℂ ((Hp).prod (Hn)) (scHalfPosOff ℓ' δ h0 hmono) (Metric.ball 0 (1 / 2))
      (firstP ℓ ℓ' δ h0 hmono hℓ hβ) :=
  isScFam_smul (-1) (isScFam_half (isScFam_rkPP (isStep_β2 hβ) hδ n) (isScFam_rkPN (isStep_β2 hβ) hδ n))

theorem isScFam_firstN (hδ : 0 < δ 0) (n : ℕ) :
    IsScFam n ℂ ((Hp).prod (Hn)) (scHalfNegOff ℓ' δ h0 hmono) (Metric.ball 0 (1 / 2))
      (firstN ℓ ℓ' δ h0 hmono hℓ hβ) :=
  isScFam_smul (-1) (isScFam_half (isScFam_rkNP (isStep_β2 hβ) hδ n) (isScFam_rkNN (isStep_β2 hβ) hδ n))

/-- **`(a, b) ↦ ε₁` is sc-smooth.** -/
theorem isScSmooth_firstShift : IsScSmooth (famDom ((Hp).prod (Hn)) (Metric.ball (0 : ℂ) (1 / 2)))
    (famMap (firstShift ℓ δ h0 hmono hℓ)) := isScSmooth_famMap Metric.isOpen_ball fun n => isScFam_firstShift n

/-- **Lemma 3.49 on `ℝ⁺ × S¹`**: `(a, b) ↦ -ε₁ β(s - R/2 - 2)` is sc-smooth. -/
theorem isScSmooth_firstP (hδ : 0 < δ 0) : IsScSmooth (famDom ((Hp).prod (Hn)) (Metric.ball (0 : ℂ) (1 / 2)))
    (famMap (firstP ℓ ℓ' δ h0 hmono hℓ hβ)) := isScSmooth_famMap Metric.isOpen_ball fun n => isScFam_firstP hβ hδ n

/-- **Lemma 3.49 on `ℝ⁻ × S¹`**: `(a, b) ↦ -ε₁ β(-s' - R/2 - 2)` is sc-smooth. -/
theorem isScSmooth_firstN (hδ : 0 < δ 0) : IsScSmooth (famDom ((Hp).prod (Hn)) (Metric.ball (0 : ℂ) (1 / 2)))
    (famMap (firstN ℓ ℓ' δ h0 hmono hℓ hβ)) := isScSmooth_famMap Metric.isOpen_ball fun n => isScFam_firstN hβ hδ n

end First

end SFT
