import SFT.Building.CoreOperator
import SFT.Building.CREndForms
import SFT.Building.BuildingContraction
import SFT.Building.FormPatching

/-!
# The estimate on the core from local data

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definitions 3.1.7 and 3.1.11; *Applications of Polyfold Theory I*, §4.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

The core of a surface with necks consists of the points with `coreFn (σ + 3) ≠ 0`; the ends which are not glued belong to it. On the core nothing is glued, but the section may depend on the gluing parameters `b`, for example through the asymptotic constants, which are cut off on
the discs.

* `CoreLocalAt`: near a point `y` the maps `f_b(c, x)` have the values of maps with the estimate `Contracts`, with a family `(c, x) ↦ K_b c + A₀ x`.
* **`NeckSystem.coreEstimate_of_local`**: if this holds at every point of the core, `f` satisfies `CoreEstimate`.
* `CoreLocalAt.of_strict`: the case of a map of `(b, c, x)` which is strictly differentiable at the centre; `CoreLocalAt.of_smoothLevels`: the case of a family which is smooth on every level.
* **`CoreLocalAt.of_coef`**: off the points with weights: `f_b(c, x)` is `g((b, c), y, x(y), Dx(y))` near `y`, `g` smooth.
* **`CoreLocalAt.of_end`**: at a free end: `f_b(c, x)` is the Cauchy–Riemann expression in cylindrical coordinates, with smooth coefficients.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm SFT.Filler

noncomputable section

namespace SFT.Fredholm

/-- **A map of `(q, k)` which is strictly differentiable at `(q₀, 0)`** has the estimate, with a constant family. -/
theorem contracts_of_strict {Λ V W : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {F : Λ × V → W} {T : Λ × V →L[ℝ] W} {q₀ : Λ} (h : HasStrictFDerivAt F T (q₀, 0)) :
    Contracts (fun q k => F (q, k)) (fun _ => T.comp (ContinuousLinearMap.inr ℝ Λ V)) q₀ := fun ε hε => by
  have h1 := h.isLittleO.def hε
  rw [nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨pa, ha, pb, hb, h2⟩ := h1
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.1 (ha.and hb)
  refine ⟨r, hr, ?_⟩
  filter_upwards [Metric.ball_mem_nhds q₀ hr] with q hq k k' hk hk'
  have h4 : ∀ k : V, ‖k‖ < r → dist ((q, k) : Λ × V) (q₀, 0) < r := fun k hk => by
    rw [Prod.dist_eq]; exact max_lt hq (by rwa [dist_zero_right])
  have a1 := h3 (h4 k hk)
  have a2 := h3 (h4 k' hk')
  have h5 := h2 a1.1 a2.2
  have e : ((q, k) : Λ × V) - (q, k') = (0, k - k') := Prod.ext (sub_self q) rfl
  simp only [e] at h5
  refine h5.trans (le_of_eq ?_)
  rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]

end SFT.Fredholm

namespace SFT

open EndSystem

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {ℓ : ℕ} {hℓ : 2 ≤ ℓ}

/-! ## 1. Local data -/

/-- **The estimate near the point `y`**: for `b` near `b₀`, `(c, x)` near `0`, and `z` near `y`, the value of the form `f_b(c, x)` at `z` is that of a map `N_b(c, x)` which has the estimate with a family `K_b c + A x`, `K` strongly continuous. -/
def CoreLocalAt (B : W.EndBundle F) (hℓ : 2 ≤ ℓ) (m : ℕ) {G C E : Type*} [TopologicalSpace G] [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup E] [NormedSpace ℝ E] (b₀ : G) (f : G → C × E → (B.sp ℓ hℓ) m) (y : X.S) : Prop :=
  ∃ U : Set X.S, IsOpen U ∧ y ∈ U ∧ ∃ (N : G → C × E → (B.sp ℓ hℓ) m) (K : G → C →L[ℝ] (B.sp ℓ hℓ) m) (A : E →L[ℝ] (B.sp ℓ hℓ) m), StrongAt K b₀ ∧ Contracts N (fun b => (K b).coprod A) b₀ ∧
    ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : C × E, ‖x‖ < ε → ∀ z ∈ U, B.ev hℓ m z (f b x) = B.ev hℓ m z (N b x)

section Local

variable {m : ℕ} {G C E : Type*} [TopologicalSpace G] [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup E] [NormedSpace ℝ E] {b₀ : G} {f : G → C × E → (B.sp ℓ hℓ) m} {y : X.S}

/-- **A map of `(θ(b), c, x)` which is strictly differentiable at the centre.** -/
theorem CoreLocalAt.of_strict {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {θ : G → Λ} (hθ : ContinuousAt θ b₀) {N : Λ × (C × E) → (B.sp ℓ hℓ) m} {T : Λ × (C × E) →L[ℝ] (B.sp ℓ hℓ) m} (hN : HasStrictFDerivAt N T (θ b₀, 0)) {U : Set X.S} (hU : IsOpen U)
    (hy : y ∈ U) (e : ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : C × E, ‖x‖ < ε → ∀ z ∈ U, B.ev hℓ m z (f b x) = B.ev hℓ m z (N (θ b, x))) : CoreLocalAt B hℓ m b₀ f y := by
  let T' := T.comp (ContinuousLinearMap.inr ℝ Λ (C × E))
  refine ⟨U, hU, hy, fun b x => N (θ b, x), fun _ => T'.comp (ContinuousLinearMap.inl ℝ C E), T'.comp (ContinuousLinearMap.inr ℝ C E), StrongAt.const _, ?_, e⟩
  have h1 := (contracts_of_strict hN).comap hθ
  have e1 : (T'.comp (ContinuousLinearMap.inl ℝ C E)).coprod (T'.comp (ContinuousLinearMap.inr ℝ C E)) = T' := ContinuousLinearMap.ext fun x => by
    simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add]
    simp
  beta_reduce
  rw [e1]
  exact h1

/-- The points where nothing has to be shown: the form is `0` near `y`. -/
theorem CoreLocalAt.of_zero {U : Set X.S} (hU : IsOpen U) (hy : y ∈ U) (e : ∀ᶠ b in 𝓝 b₀, ∀ x, ∀ z ∈ U, B.ev hℓ m z (f b x) = 0) : CoreLocalAt B hℓ m b₀ f y := by
  refine ⟨U, hU, hy, fun _ _ => 0, fun _ => 0, 0, StrongAt.const _, ?_, 1, one_pos, e.mono fun b hb x _ z hz => by rw [hb x z hz, map_zero]⟩
  have e1 : ((0 : C →L[ℝ] (B.sp ℓ hℓ) m)).coprod (0 : E →L[ℝ] (B.sp ℓ hℓ) m) = 0 := ContinuousLinearMap.ext fun x => by simp
  beta_reduce
  rw [e1]
  exact Contracts.zero

/-- **A family which is smooth on every level.** The parameters `p` and the change `ω` of the argument are given by a map of `(θ(b), c)` which is strictly differentiable at the centre. -/
theorem CoreLocalAt.of_smoothLevels {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {θ : G → Λ} (hθ : ContinuousAt θ b₀) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {Y : ScBanach} {O : Set P} (hO : IsOpen O)
    {N : ∀ m, P × Y m → (B.sp ℓ hℓ) m} (hN : SmoothLevels Y (B.sp ℓ hℓ) O N) {π : Λ × C → P × Y m} {π' : Λ × C →L[ℝ] P × Y m} (hπ : HasStrictFDerivAt π π' (θ b₀, 0)) (hp : (π (θ b₀, 0)).1 ∈ O) (R : E →L[ℝ] Y m) {U : Set X.S} (hU : IsOpen U) (hy : y ∈ U)
    (e : ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : C × E, ‖x‖ < ε → ∀ z ∈ U, B.ev hℓ m z (f b x) = B.ev hℓ m z (N m (π (θ b, x.1) + (0, R x.2)))) : CoreLocalAt B hℓ m b₀ f y := by
  let a : Λ × (C × E) →L[ℝ] Λ × C := (ContinuousLinearMap.fst ℝ Λ (C × E)).prod ((ContinuousLinearMap.fst ℝ C E).comp (ContinuousLinearMap.snd ℝ Λ (C × E)))
  let c : Λ × (C × E) →L[ℝ] P × Y m := (ContinuousLinearMap.inr ℝ P (Y m)).comp (R.comp ((ContinuousLinearMap.snd ℝ C E).comp (ContinuousLinearMap.snd ℝ Λ (C × E))))
  have h1 : HasStrictFDerivAt (fun q : Λ × (C × E) => π (a q) + c q) (π'.comp a + c) (θ b₀, 0) :=
    (HasStrictFDerivAt.comp (g := π) (f := a) (θ b₀, 0) hπ a.hasStrictFDerivAt).add c.hasStrictFDerivAt
  have h2 : π (a (θ b₀, 0)) + c (θ b₀, 0) = π (θ b₀, 0) := by
    have e1 : c (θ b₀, 0) = 0 := by change ((0 : P), R 0) = 0; rw [map_zero]; rfl
    rw [e1, add_zero]; rfl
  have h3 : ContDiffAt ℝ ∞ (N m) (π (a (θ b₀, 0)) + c (θ b₀, 0)) := by
    rw [h2]; exact (hN.contDiffOn m).contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
  exact CoreLocalAt.of_strict hθ (N := fun q => N m (π (a q) + c q)) (HasStrictFDerivAt.comp (θ b₀, 0) (h3.hasStrictFDerivAt (by simp)) h1) hU hy e

/-- **From local data to the whole surface.** -/
theorem exists_contracts_of_local (h : ∀ y, CoreLocalAt B hℓ m b₀ f y) : ∃ (K : G → C →L[ℝ] (B.sp ℓ hℓ) m) (A : E →L[ℝ] (B.sp ℓ hℓ) m), StrongAt K b₀ ∧ Contracts f (fun b => (K b).coprod A) b₀ := by
  classical
  choose U hU hy N K A hK hN he using h
  obtain ⟨ι, _, a, χ, hχ⟩ := exists_patch W hU hy
  choose μ hμ using fun i => exists_fnForm (B := B) (hχ.smooth i) hℓ
  refine ⟨fun b => ∑ i, (μ i m).comp (K (a i) b), ∑ i, (μ i m).comp (A (a i)), ?_, ?_⟩
  · have h3 : ∀ s : Finset ι, StrongAt (fun b => ∑ i ∈ s, (μ i m).comp (K (a i) b)) b₀ := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using StrongAt.const (p₀ := b₀) (0 : C →L[ℝ] (B.sp ℓ hℓ) m)
      | insert n s hn ih => simpa only [Finset.sum_insert hn] using ((StrongAt.const (μ n m)).comp (hK (a n))).add ih
    exact h3 _
  have h1 : Contracts (fun b x => ∑ i, μ i m (N (a i) b x)) (fun b => ∑ i, (μ i m).comp ((K (a i) b).coprod (A (a i)))) b₀ :=
    Contracts.sum Finset.univ fun i _ => (hN (a i)).comp (μ i m) (ContinuousLinearMap.id ℝ _)
  have e1 : (fun b => (∑ i, (μ i m).comp (K (a i) b)).coprod (∑ i, (μ i m).comp (A (a i)))) = fun b => ∑ i, (μ i m).comp ((K (a i) b).coprod (A (a i))) := funext fun b => ContinuousLinearMap.ext fun x => by
    simp only [ContinuousLinearMap.coprod_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply, map_add, Finset.sum_add_distrib]
  rw [e1]
  choose ε hε he using he
  obtain ⟨r, hr, hr'⟩ : ∃ r > 0, ∀ i, r ≤ ε (a i) := by
    obtain ⟨M, hM⟩ := Finite.exists_le fun i => (ε (a i))⁻¹
    refine ⟨(max M 1)⁻¹, by positivity, fun i => ?_⟩
    rw [inv_le_comm₀ (by positivity) (hε _)]
    exact (hM i).trans (le_max_left _ _)
  refine h1.congr_near ⟨r, hr, (eventually_all.2 fun i => he (a i)).mono fun b hb x hx => EndBundle.ev_inj (B := B) fun z => ?_⟩
  rw [map_sum]
  have h2 : ∀ i, B.ev hℓ m z (μ i m (N (a i) b x)) = χ i z • B.ev hℓ m z (f b x) := fun i => by
    rw [hμ]
    by_cases hz : z ∈ U (a i)
    · rw [hb i x (hx.trans_le (hr' i)) z hz]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (hχ.sub i h), zero_smul, zero_smul]
  rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_smul, hχ.sum, one_smul]

/-- The local form does not change under the multiplication with a smooth function. -/
theorem CoreLocalAt.mul {χ : (B.sp ℓ hℓ) m →L[ℝ] (B.sp ℓ hℓ) m} {κ : X.S → ℝ} (hχ : ∀ w z, B.ev hℓ m z (χ w) = κ z • B.ev hℓ m z w) (h : CoreLocalAt B hℓ m b₀ f y) : CoreLocalAt B hℓ m b₀ (fun b x => χ (f b x)) y := by
  obtain ⟨U, hU, hy, N, K, A, hK, hN, ε, hε, he⟩ := h
  refine ⟨U, hU, hy, fun b x => χ (N b x), fun b => χ.comp (K b), χ.comp A, (StrongAt.const χ).comp hK, ?_, ε, hε, he.mono fun b hb x hx z hz => by rw [hχ, hχ, hb x hx z hz]⟩
  have e1 : (fun b => (χ.comp (K b)).coprod (χ.comp A)) = fun b => χ.comp ((K b).coprod A) := funext fun b => ContinuousLinearMap.ext fun x => (map_add χ _ _).symm
  rw [e1]
  exact hN.comp χ (ContinuousLinearMap.id ℝ _)

end Local

/-- **The estimate on the core from local data.** -/
theorem NeckSystem.coreEstimate_of_local {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {𝒩 : Type} [Fintype 𝒩] {ι : Type} [Fintype ι] (𝒮 : NeckSystem B A 𝒩 ι) (hB : B.IsMatched) {G : Type*} [TopologicalSpace G] {b₀ : G} {σ : ℝ} {m : ℕ} {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]
    {f : G → C × (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m} (h : ∀ y ∈ tsupport (𝒮.coreFn (σ + 3)), CoreLocalAt B hℓ m b₀ f y) : 𝒮.CoreEstimate hB b₀ σ m f := fun χ hχ => by
  refine exists_contracts_of_local (f := fun b x => χ (f b x)) fun y => ?_
  by_cases hy : y ∈ tsupport (𝒮.coreFn (σ + 3))
  · exact (h y hy).mul hχ
  · exact CoreLocalAt.of_zero (isClosed_tsupport _).isOpen_compl hy (Eventually.of_forall fun b x z hz => by rw [hχ, image_eq_zero_of_notMem_tsupport hz, zero_smul])

/-! ## 2. The Cauchy–Riemann section on the core -/

section Coef

variable {m : ℕ} {G : Type*} [TopologicalSpace G] {b₀ : G} {hB : B.IsMatched} {C Λ : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {θ : G → Λ}

/-- **Smooth coefficients near a point `y` without weight**: near `y` the form `f_b(c, x)` is `g((θ(b), c), z, x(z), Dx(z))`, where `g` has values in the forms of type `(0,1)` and is smooth for `(θ, c) ∈ O` and `|x| < r`. -/
theorem CoreLocalAt.of_coef (hθ : ContinuousAt θ b₀) {f : G → C × (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m} {y : X.S} (hyW : y ∉ W.pts) {O : Set (Λ × C)} (hO : IsOpen O) (hO0 : (θ b₀, 0) ∈ O) {r : ℝ} (hr : 0 < r)
    {g : Λ × C → X.S → F → (E2 →L[ℝ] F) → E2 →L[ℝ] F} (hg : IsSmoothCoef W O (ball 0 r) g) (ha : ∀ p ∈ O, ∀ z ∉ W.pts, ∀ u ∈ ball (0 : F) r, ∀ D v, g p z u D (X.j.J z v) = -B.K z (g p z u D v)) {U : Set X.S} (hU : IsOpen U) (hy : y ∈ U)
    (e : ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : C × (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, ‖x‖ < ε → ∀ z ∈ U, z ∉ W.pts →
      B.ev hℓ m z (f b x) = g (θ b, x.1) z (EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m z x.2) (X.d (fun z => EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m z x.2) z)) : CoreLocalAt B hℓ m b₀ f y := by
  have hℓ' : 2 ≤ ℓ + 1 := hℓ.trans (Nat.le_succ ℓ)
  have hV : U ∩ W.ptsᶜ ∈ 𝓝 y := (hU.inter W.finite_pts.isClosed.isOpen_compl).mem_nhds ⟨hy, hyW⟩
  obtain ⟨κ, -, hκ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E2)) y).mem_iff.1 hV
  obtain ⟨N, hN, hNv⟩ := exists_coreSmooth_local B hℓ κ.contMDiff (Set.disjoint_left.2 fun z hz => (hκ hz).2) hO hr hg ha
  obtain ⟨V, hV1, hV2, hV3⟩ := _root_.mem_nhds_iff.1 κ.eventuallyEq_one
  have hVU : V ⊆ U ∩ W.ptsᶜ := fun z hz => hκ (subset_tsupport _ (by rw [mem_support, hV1 hz]; exact one_ne_zero))
  obtain ⟨M, hM⟩ := W.exists_bound F (ℓ + 1) hℓ' m
  obtain ⟨ε, hε, he⟩ := e
  let R := EndBundle.incS hB hℓ' m
  have hπ : HasStrictFDerivAt (fun q : Λ × C => (q, (0 : (W.sp F (ℓ + 1) hℓ') m))) (ContinuousLinearMap.inl ℝ (Λ × C) ((W.sp F (ℓ + 1) hℓ') m)) (θ b₀, 0) := (ContinuousLinearMap.inl ℝ (Λ × C) ((W.sp F (ℓ + 1) hℓ') m)).hasStrictFDerivAt
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 hO _ hO0
  refine CoreLocalAt.of_smoothLevels hθ hO hN hπ hO0 R hV2 hV3 ⟨min (min ε ρ) (r / 2 / ((|M| + 1) * (‖R‖ + 1))), by positivity, ?_⟩
  filter_upwards [he, hθ.eventually (Metric.ball_mem_nhds _ hρ)] with b hb hbρ x hx z hz
  have h1 := hx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 := hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h3 := hx.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h3
  have hp : (θ b, x.1) ∈ O := hρO (by
    rw [mem_ball, Prod.dist_eq]; exact max_lt hbρ (by rw [dist_zero_right]; exact (norm_fst_le x).trans_lt h2))
  have h4 : ‖W.ev F hℓ' m z (R x.2)‖ ≤ r / 2 := by
    have a1 : ‖W.ev F hℓ' m z (R x.2)‖ ≤ M * ‖R x.2‖ := hM (R x.2) z
    have a2 : ‖R x.2‖ ≤ (‖R‖ + 1) * ‖x‖ := (R.le_opNorm x.2).trans (mul_le_mul (by linarith) (norm_snd_le x) (norm_nonneg _) (by positivity))
    have a3 : M * ‖R x.2‖ ≤ (|M| + 1) * ((‖R‖ + 1) * ‖x‖) := mul_le_mul (by linarith [le_abs_self M]) a2 (norm_nonneg _) (by positivity)
    nlinarith
  have h5 : (((θ b, x.1), (0 : (W.sp F (ℓ + 1) hℓ') m)) : (Λ × C) × (W.sp F (ℓ + 1) hℓ') m) + (0, R x.2) = ((θ b, x.1), R x.2) := Prod.ext (add_zero _) (zero_add _)
  have h6 : κ z = 1 := hV1 hz
  rw [hb x h1 z (hVU hz).1 (hVU hz).2, h5, hNv m _ hp (R x.2) z (hVU hz).2 h4, h6, one_smul]
  rfl

/-- **Example**: for every smooth coefficient `g` with values in the forms of type `(0,1)`, and every smooth function `κ` with support off the points of `W`, the forms `κ(z) g((θ(b), c), z, x(z), Dx(z))` have the estimate near every point where `κ = 1` nearby. -/
theorem CoreLocalAt.coef_example (hθ : ContinuousAt θ b₀) {κ : X.S → ℝ} (hκ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ κ) (hκW : Disjoint (tsupport κ) W.pts) {g : Λ × C → X.S → F → (E2 →L[ℝ] F) → E2 →L[ℝ] F} (hg : IsSmoothCoef W univ univ g)
    (ha : ∀ p, ∀ z ∉ W.pts, ∀ u D v, g p z u D (X.j.J z v) = -B.K z (g p z u D v)) :
    ∃ f : G → C × (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m,
      (∀ b x, ∀ z ∉ W.pts, B.ev hℓ m z (f b x) = κ z • g (θ b, x.1) z (EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m z x.2) (X.d (fun z => EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m z x.2) z)) ∧
      ∀ y, (∀ᶠ z in 𝓝 y, κ z = 1) → CoreLocalAt B hℓ m b₀ f y := by
  obtain ⟨N, -, hNv⟩ := exists_coreSmooth B hℓ hκ hκW isOpen_univ hg fun p _ => ha p
  have h1 : ∀ (b : G) (x : C × (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m), ∀ z ∉ W.pts, B.ev hℓ m z (N m ((θ b, x.1), EndBundle.incS hB (hℓ.trans (Nat.le_succ ℓ)) m x.2)) =
      κ z • g (θ b, x.1) z (EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m z x.2) (X.d (fun z => EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m z x.2) z) := fun b x z hz => hNv m _ (mem_univ _) _ z hz
  refine ⟨fun b x => N m ((θ b, x.1), EndBundle.incS hB (hℓ.trans (Nat.le_succ ℓ)) m x.2), h1, fun y hy => ?_⟩
  obtain ⟨U, hU, hUo, hyU⟩ := _root_.mem_nhds_iff.1 hy
  have hyW : y ∉ W.pts := Set.disjoint_left.1 hκW (subset_tsupport _ (by rw [mem_support, show κ y = 1 from hU hyU]; exact one_ne_zero))
  refine CoreLocalAt.of_coef hθ hyW isOpen_univ (mem_univ _) one_pos (fun a => (hg a).mono fun q hq => ⟨hq.1, hq.2.1, mem_univ _, hq.2.2.2⟩) (fun p _ z hz u _ => ha p z hz u) hUo hyU ⟨1, one_pos, Eventually.of_forall fun b x _ z hz hzW => ?_⟩
  rw [h1 b x z hzW, show κ z = 1 from hU hz, one_smul]

end Coef

section End

variable {m : ℕ} {G : Type*} [TopologicalSpace G] {b₀ : G} {hB : B.IsMatched} {C Λ : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {θ : G → Λ}

/-- **An end which is not glued**: in the polar coordinates at `y ∈ W.pts`, for `s ≥ s₁`, the form `f_b(c, x)` has the value `L 𝒟₀(p, u)(s, t)` on `∂_s`, where `𝒟₀` is the Cauchy–Riemann expression with the smooth coefficients `D`, and `(p, u) = π(θ(b), c) + (0, R x)`,
with a continuous linear map `R`, the reading of the sections in the coordinates of the end, and a map `π` which is strictly differentiable at the centre. -/
theorem CoreLocalAt.of_end (hθ : ContinuousAt θ b₀) {f : G → C × (EndBundle.sec hB 3 (Nat.le_succ 2)) m → (B.sp 2 le_rfl) m} {y : X.S} (hy : y ∈ W.pts) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : W.IsDisk φ y) {ι P : Type} [Fintype ι]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (D : SFT.Orbit.CRData P ι) (L : SFT.Orbit.Tgt ι →L[ℝ] F) {π : Λ × C → P × (W.sp (SFT.Orbit.Tgt ι) 3 (Nat.le_succ 2)) m} {π' : Λ × C →L[ℝ] P × (W.sp (SFT.Orbit.Tgt ι) 3 (Nat.le_succ 2)) m}
    (hπ : HasStrictFDerivAt π π' (θ b₀, 0)) (R : (EndBundle.sec hB 3 (Nat.le_succ 2)) m →L[ℝ] (W.sp (SFT.Orbit.Tgt ι) 3 (Nat.le_succ 2)) m) {s₁ : ℝ}
    (e : ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : C × (EndBundle.sec hB 3 (Nat.le_succ 2)) m, ‖x‖ < ε → ∀ q : ℝ × ℝ, 0 ≤ q.1 → s₁ ≤ q.1 →
      B.ev le_rfl m (X.polar φ q) (f b x) = B.antiForm φ (X.polar φ q) (L (punctExpr W (Nat.le_succ 2) φ y 1 D (π (θ b, x.1)).1 ((π (θ b, x.1)).2 + R x.2) q))) : CoreLocalAt B le_rfl m b₀ f y := by
  obtain ⟨N, hN, hNv⟩ := exists_endForm B hφ hy (isCut_neckCut hy) D L
  have h1 : φ ⁻¹' ball 0 (min (Real.exp (-2 * Real.pi)) (Real.exp (-2 * Real.pi * s₁))) ∈ 𝓝 y :=
    (φ.continuousAt hφ.hol.1).preimage_mem_nhds (by rw [hφ.hol.2.1]; exact ball_mem_nhds _ (by positivity))
  obtain ⟨U, hU, hUo, hyU⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem h1 (φ.open_source.mem_nhds hφ.hol.1))
  obtain ⟨ε, hε, he⟩ := e
  refine CoreLocalAt.of_smoothLevels hθ isOpen_univ hN hπ (mem_univ _) R hUo hyU ⟨ε, hε, he.mono fun b hb x hx z hz => ?_⟩
  by_cases hzy : z = y
  · subst hzy
    rw [(B.ev_mem_forms _).1.zero z hy, (B.ev_mem_forms _).1.zero z hy]
  obtain ⟨hz1, hz2⟩ := hU hz
  have hz3 : ‖φ z‖ < min (Real.exp (-2 * Real.pi)) (Real.exp (-2 * Real.pi * s₁)) := mem_ball_zero_iff.1 hz1
  obtain ⟨q, hq, rfl⟩ := hφ.exists_polar (y := z) ⟨φ z, mem_closedBall_zero_iff.2 ((hz3.le.trans (min_le_left _ _)).trans (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))), φ.left_inv hz2⟩ hzy
  rw [hφ.apply_polar hq] at hz3
  have hq1 : s₁ ≤ q.1 := by
    have h2 := hz3.trans_le (min_le_right _ _)
    rw [GWMemoir.norm_expPolar, Real.exp_lt_exp] at h2
    nlinarith [Real.pi_pos]
  have h3 := (hNv m (π (θ b, x.1) + (0, R x.2)).1 (π (θ b, x.1) + (0, R x.2)).2).1 q hq
  rw [hb x hx q hq hq1]
  refine Eq.trans ?_ h3.symm
  rw [neckCut_eq_one (hz3.le.trans (min_le_left _ _)), one_smul, Prod.fst_add, Prod.snd_add, add_zero]

/-- **Example**: for all smooth coefficients `D` there are forms with the values which `CoreLocalAt.of_end` asks for, for `s ≥ 1`. -/
theorem CoreLocalAt.end_example (hθ : ContinuousAt θ b₀) {y : X.S} (hy : y ∈ W.pts) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : W.IsDisk φ y) {ι P : Type} [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (D : SFT.Orbit.CRData P ι)
    (L : SFT.Orbit.Tgt ι →L[ℝ] F) {π : Λ × C → P × (W.sp (SFT.Orbit.Tgt ι) 3 (Nat.le_succ 2)) m} {π' : Λ × C →L[ℝ] P × (W.sp (SFT.Orbit.Tgt ι) 3 (Nat.le_succ 2)) m} (hπ : HasStrictFDerivAt π π' (θ b₀, 0))
    (R : (EndBundle.sec hB 3 (Nat.le_succ 2)) m →L[ℝ] (W.sp (SFT.Orbit.Tgt ι) 3 (Nat.le_succ 2)) m) :
    ∃ f : G → C × (EndBundle.sec hB 3 (Nat.le_succ 2)) m → (B.sp 2 le_rfl) m, (∀ b x, ∀ q : ℝ × ℝ, 0 ≤ q.1 → 1 ≤ q.1 →
      B.ev le_rfl m (X.polar φ q) (f b x) = B.antiForm φ (X.polar φ q) (L (punctExpr W (Nat.le_succ 2) φ y 1 D (π (θ b, x.1)).1 ((π (θ b, x.1)).2 + R x.2) q))) ∧ CoreLocalAt B le_rfl m b₀ f y := by
  obtain ⟨N, -, hNv⟩ := exists_endForm B hφ hy (isCut_neckCut hy) D L
  have h1 : ∀ (b : G) (x : C × (EndBundle.sec hB 3 (Nat.le_succ 2)) m), ∀ q : ℝ × ℝ, 0 ≤ q.1 → 1 ≤ q.1 → B.ev le_rfl m (X.polar φ q) (N m (π (θ b, x.1) + (0, R x.2))) =
      B.antiForm φ (X.polar φ q) (L (punctExpr W (Nat.le_succ 2) φ y 1 D (π (θ b, x.1)).1 ((π (θ b, x.1)).2 + R x.2) q)) := fun b x q hq hq1 => by
    refine ((hNv m (π (θ b, x.1) + (0, R x.2)).1 (π (θ b, x.1) + (0, R x.2)).2).1 q hq).trans ?_
    rw [neckCut_eq_one (by rw [GWMemoir.norm_expPolar]; exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])), one_smul, Prod.fst_add, Prod.snd_add, add_zero]
  exact ⟨fun b x => N m (π (θ b, x.1) + (0, R x.2)), h1, CoreLocalAt.of_end hθ hy hφ D L hπ R ⟨1, one_pos, Eventually.of_forall fun b x _ q hq hq1 => h1 b x q hq hq1⟩⟩

end End

end SFT
