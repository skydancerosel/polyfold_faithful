import SFT.Fredholm.FrozenOperator
import SFT.Filler.OrbitNeck
import SFT.Orbit.CauchyRiemannOrbit

/-!
# The data of the splicing along a periodic orbit of a stable Hamiltonian structure

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §11 and §18.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), Section 3.6.

`c` is a map `Φ : Q → ℝ^ι`, smooth near an embedded loop `γ` and immersive along `γ`, `γ̂ = Φ ∘ γ`, and `𝐉` is a smooth family of endomorphisms of `ℝ × ℝ^ι`.

* **`OrbitChart.loops`**: the loops `𝐉(γ̂(u))`, `S(u) v = (D𝐉(γ̂(u)) v̄)(0, k γ̂'(u))`, `X₁ = (1, 0)`, `X₂ = (0, γ̂'(u))`, and the dual loops `Y₁ = (1, 0)`,
  `Y₂ = (0, γ̂'(u)/‖γ̂'‖²)`, `‖γ̂'‖² = ∫₀¹ |γ̂'|²` (`OrbitChart.energy`), as data `OrbitLoops` of `SFT.Filler.OrbitNeck`.
* **`isoAt_orbitNeck`**: if `γ` represents a periodic orbit `([γ], T, k)`, if `𝐉` extends `J̃` near `γ`, if `card ι = dim Q`, and if the weights are admissible
  and less than `2π`, then the data `orbitNeck` satisfy the statement (F) for all parameters `(r, c^x, c^y, m, ϑ)` and on all levels.
* `isoAt_orbitNeck_weightSequence`: the same for the weights of a weight sequence (Definition 18.21).
* **`exists_orbitChart_comp`**: a proper embedding `ψ : Q → V` and smooth maps `f : V → ℝ^ι`, `g : ℝ^ι → V` with `g ∘ f ∘ ψ = ψ` near `γ` give a map
  `Φ = f ∘ ψ` and an extension `𝐉` of `J̃`.  This is a tube of the orbit if `card ι = dim Q`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module MeasureTheory
open scoped Manifold RealInnerProductSpace ContDiff
open Polyfold.CylinderSobolev GWMemoir.Neck SFT.Orbit SFT.Filler

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## 1. The loops -/

section Loops

variable {γ : S¹ → Q} (c : OrbitChart E γ ι)

/-- `γ̂ = Φ ∘ γ`, as a periodic function. -/
def OrbitChart.hat (u : ℝ) : ι → ℝ := c.Φ (γ (u : S¹))

theorem OrbitChart.hat_add_one (u : ℝ) : c.hat (u + 1) = c.hat u := by
  rw [OrbitChart.hat, AddCircle.coe_add_period, OrbitChart.hat]

variable {c} in
theorem OrbitChart.hasMFDerivAt_Φ (t : S¹) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) c.Φ (γ t) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) c.Φ (γ t)) :=
  ((c.smooth.contMDiffAt (c.isOpen.mem_nhds (c.mem t))).mdifferentiableAt (by simp)).hasMFDerivAt

variable (hγ : IsEmbeddedLoop E γ)
include hγ

theorem OrbitChart.contDiff_hat : ContDiff ℝ ∞ c.hat := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ι → ℝ) ∞ c.hat := fun u =>
    ContMDiffAt.comp u (c.smooth.contMDiffAt (c.isOpen.mem_nhds (c.mem u))) (hγ.smooth u)
  exact h.contDiff

theorem OrbitChart.deriv_hat_ne_zero (u : ℝ) : deriv c.hat u ≠ 0 := fun h => by
  obtain ⟨D, hD⟩ : ∃ D : E →L[ℝ] (ι → ℝ), D = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) c.Φ (γ u) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] E, L = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ (t : S¹)) u := ⟨_, rfl⟩
  have h1 := c.hasMFDerivAt_Φ (u : S¹)
  rw [← hD] at h1
  have h2 := ((hγ.smooth u).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [← hL] at h2
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ι → ℝ) c.hat u (D.comp L) := HasMFDerivAt.comp u h1 h2
  have h4 : HasFDerivAt c.hat (D.comp L) u := h3.hasFDerivAt
  have h5 : D (L 1) = D 0 := by rw [map_zero, ← h, h4.hasDerivAt.deriv]; rfl
  have h6 : Injective D := by rw [hD]; exact c.inj u
  have h7 : L 1 = 0 := h6 h5
  refine hγ.immersion u ?_
  rw [← hL]
  exact ContinuousLinearMap.ext_ring h7

/-- `|γ̂'(u)|²` for the standard inner product of `ℝ^ι`. -/
def OrbitChart.speed (u : ℝ) : ℝ := ∑ i, deriv c.hat u i * deriv c.hat u i

theorem OrbitChart.speed_ne_zero (u : ℝ) : c.speed u ≠ 0 := fun h => c.deriv_hat_ne_zero hγ u (funext fun i =>
  mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 h i (Finset.mem_univ i)))

theorem OrbitChart.contDiff_deriv_hat : ContDiff ℝ ∞ (deriv c.hat) := (contDiff_infty_iff_deriv.1 (c.contDiff_hat hγ)).2

theorem OrbitChart.contDiff_speed : ContDiff ℝ ∞ c.speed := by
  have h := fun i => (contDiff_apply ℝ ℝ i).comp (c.contDiff_deriv_hat hγ)
  exact ContDiff.sum fun i _ => (h i).mul (h i)

omit hγ in
/-- `‖γ̂'‖² = ∫₀¹ |γ̂'(u)|² du`. -/
def OrbitChart.energy : ℝ := ∫ u in Ioc (0 : ℝ) 1, c.speed u

theorem OrbitChart.energy_pos : 0 < c.energy := by
  have h1 : ∀ u, 0 < c.speed u := fun u =>
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm (c.speed_ne_zero hγ u))
  have h2 := (c.contDiff_speed hγ).continuous
  rw [OrbitChart.energy, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.intervalIntegral_pos_of_pos (h2.intervalIntegrable 0 1) h1 zero_lt_one

omit hγ in
theorem OrbitChart.deriv_hat_add_one (u : ℝ) : deriv c.hat (u + 1) = deriv c.hat u := by
  have h : (fun u => c.hat (u + 1)) = c.hat := funext c.hat_add_one
  rw [← deriv_comp_add_const, h]

/-- `X₁ = (1, 0)`, `X₂ = (0, γ̂'(u))`. -/
def OrbitChart.vecX (u : ℝ) (j : Fin 2) : SFT.Orbit.Tgt ι := if j = 0 then (1, 0) else (0, deriv c.hat u)

/-- `Y₁ = (1, 0)`, `Y₂ = (0, γ̂'(u)/‖γ̂'‖²)`. -/
def OrbitChart.vecY (u : ℝ) (j : Fin 2) : SFT.Orbit.Tgt ι := if j = 0 then (1, 0) else (0, c.energy⁻¹ • deriv c.hat u)

/-- `S(u) v = (D𝐉(γ̂(u)) v̄)(0, k γ̂'(u))`. -/
def OrbitChart.zeroS (A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι) (k : ℕ) (u : ℝ) : SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι :=
  ((fderiv ℝ A (c.hat u)).flip (0, (k : ℝ) • deriv c.hat u)).comp (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))

/-- **The loops of the splicing along the orbit.** -/
def OrbitChart.loops {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A) (k : ℕ) : OrbitLoops (Option ι) (Fin 2) where
  J i j u := entry (A (c.hat u)) i j
  S i j u := entry (c.zeroS A k u) i j
  X i j u := (vecE ι).symm (c.vecX u j) i
  Y j i u := (vecE ι).symm (c.vecY u j) i
  smooth_J i j := (contDiff_apply ℝ ℝ i).comp ((vecE ι).symm.contDiff.comp
    ((hA.comp (c.contDiff_hat hγ)).clm_apply contDiff_const))
  smooth_S i j := by
    have h1 : ContDiff ℝ ∞ fun u => fderiv ℝ A (c.hat u) := (hA.fderiv_right (m := ∞) (by simp)).comp (c.contDiff_hat hγ)
    have h2 : ContDiff ℝ ∞ fun u => ((0 : ℝ), (k : ℝ) • deriv c.hat u) :=
      contDiff_const.prodMk ((c.contDiff_deriv_hat hγ).const_smul (k : ℝ))
    exact (contDiff_apply ℝ ℝ i).comp ((vecE ι).symm.contDiff.comp ((h1.clm_apply contDiff_const).clm_apply h2))
  smooth_X i j := by
    refine (contDiff_apply ℝ ℝ i).comp ((vecE ι).symm.contDiff.comp ?_)
    unfold OrbitChart.vecX
    split_ifs
    · exact contDiff_const
    · exact contDiff_const.prodMk (c.contDiff_deriv_hat hγ)
  smooth_Y j i := by
    refine (contDiff_apply ℝ ℝ i).comp ((vecE ι).symm.contDiff.comp ?_)
    unfold OrbitChart.vecY
    split_ifs
    · exact contDiff_const
    · exact contDiff_const.prodMk ((c.contDiff_deriv_hat hγ).const_smul c.energy⁻¹)
  periodic_J i j u := by simp only [c.hat_add_one]
  periodic_S i j u := by simp only [OrbitChart.zeroS, c.hat_add_one, c.deriv_hat_add_one]
  periodic_X i j u := by simp only [OrbitChart.vecX, c.deriv_hat_add_one]
  periodic_Y i j u := by simp only [OrbitChart.vecY, c.deriv_hat_add_one]
  dual i j := by
    have h : ∀ u, ∑ l, (vecE ι).symm (c.vecY u i) l * (vecE ι).symm (c.vecX u j) l =
        if i = j then (if i = 0 then 1 else c.energy⁻¹ * c.speed u) else 0 := fun u => by
      have e : ∀ x y : SFT.Orbit.Tgt ι, ∑ l, (vecE ι).symm x l * (vecE ι).symm y l = x.1 * y.1 + ∑ l, x.2 l * y.2 l := fun x y =>
        Fintype.sum_option _
      rw [e]
      fin_cases i <;> fin_cases j <;> simp [OrbitChart.vecX, OrbitChart.vecY, OrbitChart.speed, mul_assoc, Finset.mul_sum]
    simp only [h]
    fin_cases i <;> fin_cases j
    · simp
    · simp
    · simp
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, if_true, if_false]
      rw [MeasureTheory.integral_const_mul]
      exact inv_mul_cancel₀ (c.energy_pos hγ).ne'

end Loops

/-! ## 2. The statement (F) for the data of the splicing -/

section Neck

variable [T2Space Q] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ} (hβ : IsCutoff β) {P : PeriodicOrbit E Q}

/-- **The statement (F) along a periodic orbit**: let `([γ], T, k)` be a periodic orbit of the stable Hamiltonian structure, `card ι = dim Q`, `𝐉` an extension
of `J̃` near `γ`, and let the weights `0 ≤ δ₀ < δ₁ < …` be admissible for `(γ, J)` and less than `2π`.  Then for all parameters `(r, c^x, c^y, m, ϑ)` and on all
levels the operator `(u, c) ↦ ∂_s u + 𝐉(γ̂(kt+m)) ∂_t u + S u - 2β'(s)(c₁ X₁ + c₂ X₂)` is bijective. -/
theorem isoAt_orbitNeck (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c : OrbitChart E (γ.1 : S¹ → Q) ι)
    (hι : Fintype.card ι = finrank ℝ E) {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A) (hE : c.Extends J A)
    {δ : ℕ → ℝ} (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : ∀ m, IsAdmissibleWeight J P (δ m) ∧ δ m < 2 * Real.pi)
    (T : ℝ) (p₀ : Par4) (v : ℝ × Par4) :
    (orbitNeck (c.loops γ.2 hA P.k) (k := (P.k : ℤ)) (by exact_mod_cast P.k_pos.ne') T p₀).IsoAt hℓ δ h0 hmono hβ v := by
  have hk := P.k_pos.ne'
  have hg := c.contDiff_hat γ.2
  let D : CRData (ℝ × Par4) ι := orbitData (J := fun x : (ℝ × Par4) × (ι → ℝ) => A x.2) (hA.comp contDiff_snd) hg c.hat_add_one P.k
    (μ := phX p₀) (contDiff_phX p₀)
  have hq : ∀ t, D.q (v, t) = c.hat (P.k * t + phX p₀ v) := fun t => rfl
  have hqt : ∀ t, D.qt (v, t) = (P.k : ℝ) • deriv c.hat (P.k * t + phX p₀ v) := fun t => orbitData_qt _ hg c.hat_add_one P.k _ v t
  refine isoAt_orbit hℓ h0 hmono hβ hP hγ c hι hδ _ (D := D) (μ := phX p₀ v) ⟨hE, fun t => rfl⟩ (fun i j t => ?_) (fun i j t => ?_)
    fun i j t => ?_
  · change entry (A (c.hat (((P.k : ℤ) : ℝ) * t + phX p₀ v))) i j = entry (A (D.q (v, t))) i j
    rw [hq, Int.cast_natCast]
  · change entry (c.zeroS A P.k (((P.k : ℤ) : ℝ) * t + phX p₀ v)) i j = entry (D.zeroOrd (v, t)) i j
    rw [Int.cast_natCast]
    congr 1
    refine ContinuousLinearMap.ext fun x => ?_
    rw [CRData.zeroOrd_apply, hqt, hq]
    have h1 : HasFDerivAt (fun x : (ℝ × Par4) × (ι → ℝ) => A x.2)
        ((fderiv ℝ A (c.hat (P.k * t + phX p₀ v))).comp (ContinuousLinearMap.snd ℝ (ℝ × Par4) (ι → ℝ))) (v, c.hat (P.k * t + phX p₀ v)) :=
      HasFDerivAt.comp (v, c.hat (P.k * t + phX p₀ v)) (hA.differentiable (by simp) _).hasFDerivAt hasFDerivAt_snd
    have h2 : fderiv ℝ D.J (v, c.hat (P.k * t + phX p₀ v)) = _ := h1.fderiv
    rw [h2]; rfl
  · change (vecE ι).symm (c.vecX (((P.k : ℤ) : ℝ) * t + phX p₀ v) j) i = (vecE ι).symm (crX D P.k (v, t) j) i
    rw [Int.cast_natCast, crX, hqt, smul_smul, inv_mul_cancel₀ hk, one_smul]; rfl

/-- **(F) for the weights of a weight sequence** (Definition 18.21). -/
theorem isoAt_orbitNeck_weightSequence (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c : OrbitChart E (γ.1 : S¹ → Q) ι)
    (hι : Fintype.card ι = finrank ℝ E) {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A) (hE : c.Extends J A)
    (w : WeightSequence J) (T : ℝ) (p₀ : Par4) (v : ℝ × Par4) :
    (orbitNeck (c.loops γ.2 hA P.k) (k := (P.k : ℤ)) (by exact_mod_cast P.k_pos.ne') T p₀).IsoAt hℓ (fun m => (w.δ m).δ (some ⟨P, hP⟩))
      ((w.δ 0).pos _).le (w.strictMono _) hβ v :=
  isoAt_orbitNeck hℓ hβ hP hγ c hι hA hE _ _ (fun m => ⟨(w.δ m).admissible ⟨P, hP⟩, (w.δ m).lt _⟩) T p₀ v

end Neck

/-! ## 3. Extensions in a tube -/

/-- **A map `Φ = f ∘ ψ` with an extension of `J̃`**, from a proper embedding `ψ` and maps with `g ∘ f ∘ ψ = ψ` on an open set `U ⊃ γ(S¹)`. -/
theorem exists_orbitChart_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (J : H.CompatibleJ) {ψ : Q → V}
    (hψ : IsProperEmbedding E ψ) {f : V → ι → ℝ} (hf : ContDiff ℝ ∞ f) {g : (ι → ℝ) → V} (hg : ContDiff ℝ ∞ g) {γ : S¹ → Q} {U : Set Q}
    (hU : IsOpen U) (hγ : ∀ t, γ t ∈ U) (h : ∀ q ∈ U, g (f (ψ q)) = ψ q) :
    ∃ (c : OrbitChart E γ ι) (A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι), c.Φ = f ∘ ψ ∧ c.U = U ∧ ContDiff ℝ ∞ A ∧ c.Extends J A := by
  obtain ⟨B, hB, e⟩ := exists_contDiff_extension_cyl hψ J.toCylJ.smooth
  have hψd : ∀ q, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, V) ψ q (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) ψ q) := fun q =>
    (hψ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  let dψ : Q → E →L[ℝ] V := fun q => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) ψ q
  have hfd : ∀ x, HasFDerivAt f (fderiv ℝ f x) x := fun x => (hf.differentiable (by simp) x).hasFDerivAt
  have hgd : ∀ x, HasFDerivAt g (fderiv ℝ g x) x := fun x => (hg.differentiable (by simp) x).hasFDerivAt
  have h1 : ∀ q, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) (f ∘ ψ) q ((fderiv ℝ f (ψ q)).comp (dψ q)) := fun q =>
    (hfd (ψ q)).hasMFDerivAt.comp q (hψd q)
  have h2 : ∀ q v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) (f ∘ ψ) q v = fderiv ℝ f (ψ q) (dψ q v) := fun q v => by rw [(h1 q).mfderiv]; rfl
  have h3 : ∀ q ∈ U, ∀ v, fderiv ℝ g (f (ψ q)) (fderiv ℝ f (ψ q) (dψ q v)) = dψ q v := fun q hq v => by
    have a1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, V) (g ∘ (f ∘ ψ)) q ((fderiv ℝ g (f (ψ q))).comp ((fderiv ℝ f (ψ q)).comp (dψ q))) :=
      (hgd (f (ψ q))).hasMFDerivAt.comp q (h1 q)
    have a2 : ψ =ᶠ[𝓝 q] g ∘ (f ∘ ψ) := by
      filter_upwards [hU.mem_nhds hq] with x hx using (h x hx).symm
    have a3 := hasMFDerivAt_unique (a1.congr_of_eventuallyEq a2) (hψd q)
    exact congrArg (fun L : E →L[ℝ] V => L v) a3
  refine ⟨⟨f ∘ ψ, U, hU, hγ, (hf.contMDiff.comp hψ.contMDiff).contMDiffOn, fun t v w hvw => ?_⟩,
    fun x => (idProd (fderiv ℝ f (g x))).comp ((B (g x)).comp (idProd (fderiv ℝ g x))), rfl, rfl, ?_, fun q hq a v => ?_⟩
  · have a1 : fderiv ℝ f (ψ (γ t)) (dψ (γ t) v) = fderiv ℝ f (ψ (γ t)) (dψ (γ t) w) := (h2 _ v).symm.trans (hvw.trans (h2 _ w))
    have a2 := congrArg (fderiv ℝ g (f (ψ (γ t)))) a1
    exact hψ.injective_mfderiv (γ t) ((h3 _ (hγ t) v).symm.trans (a2.trans (h3 _ (hγ t) w)))
  · have a1 : ContDiff ℝ ∞ fun x => idProd (fderiv ℝ f (g x)) := contDiff_iff_contDiffAt.2 fun x =>
      contDiffAt_idProd (((hf.fderiv_right (m := ∞) (by simp)).comp hg).contDiffAt)
    have a2 : ContDiff ℝ ∞ fun x => idProd (fderiv ℝ g x) := contDiff_iff_contDiffAt.2 fun x =>
      contDiffAt_idProd ((hg.fderiv_right (m := ∞) (by simp)).contDiffAt)
    exact a1.clm_comp ((hB.comp hg).clm_comp a2)
  · have a1 : g (f (ψ q)) = ψ q := h q hq
    have a2 : B (ψ q) (a, dψ q v) = ((J.Jtilde q (a, v)).1, dψ q (J.Jtilde q (a, v)).2) := e q a v
    have key : ∀ M : E →L[ℝ] (ι → ℝ), (∀ v, M v = fderiv ℝ f (ψ q) (dψ q v)) →
        idProd (fderiv ℝ f (g (f (ψ q)))) (B (g (f (ψ q))) (idProd (fderiv ℝ g (f (ψ q))) (a, M v))) =
          ((J.Jtilde q (a, v)).1, M (J.Jtilde q (a, v)).2) := fun M hM => by
      have a3 : idProd (fderiv ℝ g (f (ψ q))) (a, fderiv ℝ f (ψ q) (dψ q v)) = (a, dψ q v) := by
        rw [idProd_apply]; exact Prod.ext rfl (h3 q hq v)
      rw [hM, hM, a3, a1, a2, idProd_apply]
    exact key _ (h2 q)

end SFT.Fredholm
