import SFT.PeriodMap
import SFT.SpecialCoordinatesExist

/-!
# The asymptotic operator of a periodic orbit

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §18.3.2: `(Q, λ, ω)` a stable Hamiltonian
structure, `J` an admissible complex multiplication on `ξ`, `([γ], T, k)` a periodic orbit, `φ` special
coordinates.

The loop `γ` satisfies `γ' = (T/k) R(γ)` (Definition 18.7).  The operator `y ↦ y' - T R(y)` of (42) vanishes at
the `k`-fold covered loop `t ↦ γ(k t)`; for `k = 1` this is `γ`.  The linearization at `t ↦ γ₀(k t)` along
`ℝ^{2n-2}` is `d/dt - k B^φ(k t)`, where `B^φ` belongs to the minimal period.

## Main definitions

* `asymLoop φ P`: the loop `t ↦ k B^φ(k t)`.
* **`asymOp φ P`** (Definition 18.15): `h ↦ -J₀ (h' - k B^φ(k t) h)` in `L²(S¹, ℝ^{2n-2})` with domain `H¹`.
* **`jSpectrum J P`**: `σ(γ, J)`; **`spectralInterval J P`** (Definition 18.19).
* **`IsAdmissibleWeight J P δ`**: `σ(γ, J) ∩ [-δ, δ] = ∅`.
* **`WeightSelector J`**, **`WeightSequence J`** (Definition 18.21).

## Main results

* **`lemma_18_14`**.
* **`prop_18_18`**: the operators for `φ` and `ψ` are unitarily conjugate, by
  `(W h)(t - c/k) = U_{(φ,ψ)}(k t) h(t)`, `c` the phase.
* **`jSpectrum_eq`**: `σ(γ, J)` does not depend on `φ`.
* **`remark_18_20`**: `([γ], T, k)` is non-degenerate if and only if `0 ∉ σ(L_φ)`.
* **`isNondegenerate_iff_jSpectrum`**: … if and only if `0 ∉ σ(γ, J)`.
* **`spectralInterval_spec`**, **`exists_admissibleWeight`**, **`exists_weightSequence`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped Manifold RealInnerProductSpace

/-- Smoothness `C^∞`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

section Cover

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {J₀ : ComplexStr F}

theorem IsSymmLoop.cover {B : C(S¹, F →L[ℝ] F)} (h : IsSymmLoop J₀ B) (k : ℕ) :
    IsSymmLoop J₀ (coverLoop k B) := fun x u v => by
  have e : ∀ w : F, coverLoop k B x w = (k : ℝ) • B (k • x) w := fun w => rfl
  rw [e, e, _root_.map_smul J₀.J, _root_.map_smul J₀.J, real_inner_smul_left, real_inner_smul_right, h]

/-- The loop `t ↦ U(k t)`. -/
def UnitaryLoop.cover (U : UnitaryLoop J₀) (k : ℕ) : UnitaryLoop J₀ where
  U := U.U.comp ⟨fun x => k • x, continuous_nsmul k⟩
  complex x v := U.complex (k • x) v
  isom x u v := U.isom (k • x) u v

/-- The relation of Proposition 18.18 for the `k`-fold covered loops; the phase is `c/k`. -/
theorem Conjugates.cover {U : UnitaryLoop J₀} {c : ℝ} {B₁ B₂ : C(S¹, F →L[ℝ] F)}
    (h : Conjugates U (c : S¹) B₁ B₂) {k : ℕ} (hk : 1 ≤ k) :
    Conjugates (U.cover k) ((c / k : ℝ) : S¹) (coverLoop k B₁) (coverLoop k B₂) := fun t => by
  have hk0 : (k : ℝ) ≠ 0 := by have : (0 : ℝ) < k := by exact_mod_cast hk
                               exact this.ne'
  have hco : ∀ s : ℝ, k • (s : S¹) = ((k * s : ℝ) : S¹) := fun s => by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  have h1 := HasDerivAt.scomp t (h (k * t)) ((hasDerivAt_id t).const_mul (k : ℝ))
  have e : (fun s : ℝ => (U.cover k).U (s : S¹)) =
      (fun s : ℝ => U.U (s : S¹)) ∘ fun s : ℝ => (k : ℝ) * id s := by
    funext s
    change U.U (k • (s : S¹)) = U.U ((k * s : ℝ) : S¹)
    rw [hco]
  rw [e]
  refine h1.congr_deriv ?_
  have e2 : k • ((t : S¹) - ((c / k : ℝ) : S¹)) = ((k * t : ℝ) : S¹) - (c : S¹) := by
    rw [smul_sub, hco, hco, mul_div_cancel₀ _ hk0]
  have e3 : (U.cover k).U (t : S¹) = U.U ((k * t : ℝ) : S¹) := by
    change U.U (k • (t : S¹)) = _; rw [hco]
  rw [coverLoop_apply, coverLoop_apply, e2, e3, hco, mul_one, smul_sub,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]

end Cover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n}

section Operator

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {J : H.CompatibleJ} {J₀ : ComplexStr F} (φ ψ : SpecialCoord J J₀) (P : PeriodicOrbit E Q)

/-- The loop `t ↦ k B^φ(k t)`, `B^φ` for the minimal period `T/k`. -/
def asymLoop : C(S¹, F →L[ℝ] F) := coverLoop P.k (φ.B P.minPeriod)

/-- **Definition 18.15**: the asymptotic operator `L_φ : L²(S¹) ⊃ H¹(S¹) → L²(S¹)`,
`h ↦ -J₀ (h' - k B^φ(k t) h)`, of `([γ], T, k)` in the special coordinates `φ`. -/
def asymOp : L2 F →ₗ.[ℝ] L2 F := loopOp J₀ (asymLoop φ P)

variable {φ ψ P}

/-- For `k = 1` the loop is `B^φ` for the period `T`. -/
theorem asymLoop_simple (hk : P.k = 1) : asymLoop φ P = φ.B P.T := by
  rw [asymLoop, PeriodicOrbit.minPeriod, hk, coverLoop_one, Nat.cast_one, div_one]

theorem isSymmLoop_asymLoop (hP : IsReebOrbit H P) (hφ : φ.IsFor P) :
    IsSymmLoop J₀ (asymLoop φ P) :=
  (SpecialCoord.B_symm (hφ.solves hP)).cover _

/-- **Lemma 18.14** for special coordinates `φ` of the periodic orbit `([γ], T, k)`:
(1) `B̂^φ(t)(h₁, Δ) = (0, B^φ(t) Δ)`; (2) `-J₀ B^φ(t)` is symmetric; (3) `L_φ` with domain `H¹` is
self-adjoint in `L²` and has a compact resolvent. -/
theorem lemma_18_14 (hP : IsReebOrbit H P) (hφ : φ.IsFor P) :
    (∀ (t h₁ : ℝ) (Δ : F), φ.Bhat P.minPeriod t (h₁, Δ) = (0, φ.B P.minPeriod (t : S¹) Δ)) ∧
    (∀ (x : S¹) (u v : F), ⟪-J₀.J (φ.B P.minPeriod x u), v⟫ = ⟪u, -J₀.J (φ.B P.minPeriod x v)⟫) ∧
    IsSelfAdjoint (asymOp φ P) ∧ (∃ μ, μ ∉ specSet (asymOp φ P)) ∧
    ∀ μ, μ ∉ specSet (asymOp φ P) → ∃ R : L2 F →L[ℝ] L2 F, IsCompactOperator R ∧
      (∀ f, ∃ hf : R f ∈ (asymOp φ P).domain, asymOp φ P ⟨R f, hf⟩ - μ • R f = f) ∧
      ∀ h : (asymOp φ P).domain, R (asymOp φ P h - μ • (h : L2 F)) = h :=
  ⟨SpecialCoord.Bhat_apply (hφ.solves hP) P.minPeriod_pos.ne',
    fun x u v => by rw [inner_neg_left, inner_neg_right, SpecialCoord.B_symm (hφ.solves hP) x u v],
    isSelfAdjoint_loopOp (isSymmLoop_asymLoop hP hφ),
    exists_not_mem_specSet (isSymmLoop_asymLoop hP hφ), fun _ hμ => exists_compact_resolvent hμ⟩

/-- `U'(t) + U(t) B^φ(t) = B^ψ(t - c) U(t)` for `U = U_{(φ,ψ)}`. -/
theorem conjugates_transLoop (hP : IsReebOrbit H P) (hφ : φ.IsFor P) {c : ℝ}
    (hc : SpecialCoord.IsPhase φ ψ c) :
    Conjugates (SpecialCoord.transLoop hc (hφ.solves hP) P.minPeriod_pos.ne') (c : S¹)
      (φ.B P.minPeriod) (ψ.B P.minPeriod) := fun t => by
  have := SpecialCoord.hasDerivAt_transU hc (hφ.solves hP) P.minPeriod_pos.ne' t
  rw [AddCircle.coe_sub] at this
  exact this

/-- **Proposition 18.18**: for special coordinates `φ`, `ψ` of `([γ], T, k)` with phase `c`, the unitary
map `W` of `L²(S¹)` with `(W h)(t - c/k) = U_{(φ,ψ)}(k t) h(t)` maps the domain of `L_φ` onto the domain of
`L_ψ`, and `L_ψ W = W L_φ`.  For `c = 0`, `k = 1` this is `L_ψ = U ∘ L_φ ∘ U⁻¹`. -/
theorem prop_18_18 (hP : IsReebOrbit H P) (hφ : φ.IsFor P) {c : ℝ} (hc : SpecialCoord.IsPhase φ ψ c) :
    ∃ W : L2 F ≃ₗᵢ[ℝ] L2 F,
      (∀ h : L2 F, ∀ᵐ x : S¹, W h (x - ((c / P.k : ℝ) : S¹)) =
        (SpecialCoord.transLoop hc (hφ.solves hP) P.minPeriod_pos.ne').U (P.k • x) (h x)) ∧
      ∀ h : L2 F, (W h ∈ (asymOp ψ P).domain ↔ h ∈ (asymOp φ P).domain) ∧
        ∀ (h₁ : h ∈ (asymOp φ P).domain) (h₂ : W h ∈ (asymOp ψ P).domain),
          asymOp ψ P ⟨W h, h₂⟩ = W (asymOp φ P ⟨h, h₁⟩) := by
  set U := SpecialCoord.transLoop hc (hφ.solves hP) P.minPeriod_pos.ne' with hU
  have h1 := (conjugates_transLoop hP hφ hc).cover P.one_le
  refine ⟨(U.cover P.k).op ((c / P.k : ℝ) : S¹), fun h => ?_, fun h => loopOp_conj h1 h⟩
  filter_upwards [UnitaryLoop.op_ae (U.cover P.k) ((c / P.k : ℝ) : S¹) h] with x hx
  rw [hx]; rfl

theorem specSet_asymOp_eq (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (hψ : ψ.IsFor P) :
    specSet (asymOp φ P) = specSet (asymOp ψ P) := by
  obtain ⟨c, hc⟩ := SpecialCoord.exists_phase hφ hψ
  exact specSet_conj ((conjugates_transLoop hP hφ hc).cover P.one_le)

/-- **Remark 18.20**: `([γ], T, k)` is non-degenerate if and only if `0 ∉ σ(L_φ)`. -/
theorem remark_18_20 [T2Space Q] (hP : IsReebOrbit H P) (hφ : φ.IsFor P) :
    P.IsNondegenerate H ↔ (0 : ℝ) ∉ specSet (asymOp φ P) := by
  obtain ⟨Φ, h0, hΦ⟩ := exists_fundamental (asymLoop φ P)
  rw [SpecialCoord.isNondegenerate_iff_special hP hφ h0 hΦ, asymOp, mem_specSet_iff]
  have h1 := exists_periodic_iff h0 hΦ
  simp only [zero_smul, add_zero]
  rw [h1]
  constructor
  · rintro h2 ⟨v, hv, hv'⟩; exact hv (h2 v hv')
  · intro h2 v hv
    by_contra hv0
    exact h2 ⟨v, hv0, hv⟩

end Operator

/-! ### The spectrum of a periodic orbit and the spectral interval -/

variable (J : H.CompatibleJ) (P : PeriodicOrbit E Q)

/-- Special coordinates with values in `S¹ × ℝ^{2n-2}` (Definition 18.12). -/
abbrev StdCoord (J : H.CompatibleJ) : Type _ := SpecialCoord J (stdCS (n - 1))

/-- **The `J`-spectrum** `σ(γ, J)` of a periodic orbit (Definition 18.19): `σ(L_φ)` for special
coordinates `φ`; by `jSpectrum_eq` it does not depend on `φ`.  Special coordinates exist by Lemma 18.13
(`lemma_18_13_std`). -/
def jSpectrum : Set ℝ := {μ | ∃ φ : StdCoord J, φ.IsFor P ∧ μ ∈ specSet (asymOp φ P)}

variable {J P}

/-- **`σ(γ, J) = σ(L_φ)` for all special coordinates `φ`.** -/
theorem jSpectrum_eq (hP : IsReebOrbit H P) {φ : StdCoord J} (hφ : φ.IsFor P) :
    jSpectrum J P = specSet (asymOp φ P) := by
  ext μ
  constructor
  · rintro ⟨ψ, hψ, h⟩; rwa [specSet_asymOp_eq hP hφ hψ]
  · exact fun h => ⟨φ, hφ, h⟩

/-- `σ(γ, J)` meets bounded intervals in finite sets. -/
theorem finite_jSpectrum (hP : IsReebOrbit H P) (a : ℝ) : (jSpectrum J P ∩ Icc (-a) a).Finite := by
  by_cases h : ∃ φ : StdCoord J, φ.IsFor P
  · obtain ⟨φ, hφ⟩ := h
    rw [jSpectrum_eq hP hφ]
    exact finite_specSet (isSymmLoop_asymLoop hP hφ) a
  · have : jSpectrum J P = ∅ := eq_empty_of_forall_notMem fun μ ⟨φ, hφ, _⟩ => h ⟨φ, hφ⟩
    rw [this, empty_inter]; exact finite_empty

theorem isClosed_jSpectrum (hP : IsReebOrbit H P) : IsClosed (jSpectrum J P) := by
  by_cases h : ∃ φ : StdCoord J, φ.IsFor P
  · obtain ⟨φ, hφ⟩ := h
    rw [jSpectrum_eq hP hφ]
    exact isClosed_specSet (isSymmLoop_asymLoop hP hφ)
  · have : jSpectrum J P = ∅ := eq_empty_of_forall_notMem fun μ ⟨φ, hφ, _⟩ => h ⟨φ, hφ⟩
    rw [this]; exact isClosed_empty

/-- **Remark 18.20**: `0 ∉ σ(γ, J)` for a non-degenerate periodic orbit. -/
theorem zero_notMem_jSpectrum [T2Space Q] (hP : IsReebOrbit H P) (h : P.IsNondegenerate H) :
    (0 : ℝ) ∉ jSpectrum J P := fun ⟨_, hφ, h0⟩ => (remark_18_20 hP hφ).1 h h0

/-- **Lemma 18.13** with values in `S¹ × ℝ^{2n-2}`. -/
theorem lemma_18_13_std [T2Space Q] (hP : IsReebOrbit H P) : lemma_18_13 J P (stdCS (n - 1)) :=
  lemma_18_13_holds J hP _ (GWMemoir.finrank_stdE (n - 1))

/-- **`P` is non-degenerate if and only if `0 ∉ σ(γ, J)`** (Remark 18.20). -/
theorem isNondegenerate_iff_jSpectrum [T2Space Q] (hP : IsReebOrbit H P) :
    P.IsNondegenerate H ↔ (0 : ℝ) ∉ jSpectrum J P := by
  obtain ⟨γ, hγ⟩ := P.reps_nonempty
  obtain ⟨φ, hφ⟩ := lemma_18_13_std (J := J) hP γ hγ
  rw [jSpectrum_eq hP ⟨γ, hγ, hφ⟩]
  exact remark_18_20 hP ⟨γ, hγ, hφ⟩

variable (J P) in
/-- **The `J`-spectral interval** (Definition 18.19), for `0 ∉ σ(γ, J)`: the largest interval around `0`
which does not meet `σ(γ, J)`. -/
def spectralInterval : Set ℝ := ordConnectedComponent (jSpectrum J P)ᶜ 0

/-- **Definition 18.19 and Remark 18.20**: for a non-degenerate periodic orbit the spectral interval is
an open interval containing `0` and disjoint from `σ(γ, J)`, and it contains every interval with these
properties. -/
theorem spectralInterval_spec [T2Space Q] (hP : IsReebOrbit H P) (h : P.IsNondegenerate H) :
    IsOpen (spectralInterval J P) ∧ (spectralInterval J P).OrdConnected ∧
    (0 : ℝ) ∈ spectralInterval J P ∧ jSpectrum J P ∩ spectralInterval J P = ∅ ∧
    ∀ I : Set ℝ, I.OrdConnected → (0 : ℝ) ∈ I → jSpectrum J P ∩ I = ∅ → I ⊆ spectralInterval J P := by
  refine ⟨?_, inferInstanceAs (ordConnectedComponent _ _).OrdConnected,
    self_mem_ordConnectedComponent.2 (zero_notMem_jSpectrum hP h), ?_, fun I hI h0 hd => ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    have := (isClosed_jSpectrum (J := J) hP).isOpen_compl.mem_nhds (ordConnectedComponent_subset hx)
    have h1 := ordConnectedComponent_mem_nhds.2 this
    rwa [← ordConnectedComponent_eq hx] at h1
  · exact eq_empty_of_forall_notMem fun x hx => ordConnectedComponent_subset hx.2 hx.1
  · have := hI
    exact subset_ordConnectedComponent h0 fun x hx hx' =>
      (eq_empty_iff_forall_notMem.1 hd) x ⟨hx', hx⟩

/-! ### Admissible weights -/

variable (J P) in
/-- `δ > 0` is **admissible** for `(γ, J)` if `σ(γ, J) ∩ [-δ, δ] = ∅`. -/
def IsAdmissibleWeight (δ : ℝ) : Prop := 0 < δ ∧ jSpectrum J P ∩ Icc (-δ) δ = ∅

theorem IsAdmissibleWeight.mono {δ δ' : ℝ} (h : IsAdmissibleWeight J P δ) (h0 : 0 < δ')
    (h1 : δ' ≤ δ) : IsAdmissibleWeight J P δ' :=
  ⟨h0, eq_empty_of_forall_notMem fun x hx => (eq_empty_iff_forall_notMem.1 h.2) x
    ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩

/-- **Spectral gap**: a non-degenerate periodic orbit has admissible weights below every positive
bound. -/
theorem exists_admissibleWeight [T2Space Q] (hP : IsReebOrbit H P) (h : P.IsNondegenerate H)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) : ∃ δ < δ₀, IsAdmissibleWeight J P δ := by
  by_cases h1 : ∃ φ : StdCoord J, φ.IsFor P
  · obtain ⟨φ, hφ⟩ := h1
    obtain ⟨δ, a1, a2, a3⟩ := exists_gap (isSymmLoop_asymLoop hP hφ) ((remark_18_20 hP hφ).1 h) hδ₀
    exact ⟨δ, a2, a1, by rw [jSpectrum_eq hP hφ]; exact a3⟩
  · have : jSpectrum J P = ∅ := eq_empty_of_forall_notMem fun μ ⟨φ, hφ, _⟩ => h1 ⟨φ, hφ⟩
    exact ⟨δ₀ / 2, by linarith, by linarith, by rw [this, empty_inter]⟩

/-- An admissible weight exists only for non-degenerate orbits. -/
theorem IsAdmissibleWeight.isNondegenerate [T2Space Q] (hP : IsReebOrbit H P) {δ : ℝ} (hδ : IsAdmissibleWeight J P δ) :
    P.IsNondegenerate H :=
  (isNondegenerate_iff_jSpectrum hP).2 fun h0 => (eq_empty_iff_forall_notMem.1 hδ.2) 0
    ⟨h0, by linarith [hδ.1], hδ.1.le⟩

variable (J) in
/-- **Definition 18.21**: a weight selector `δ : P* → (0, ∞)`: `δ(γ)` is admissible for `(γ, J)` and
`< 2π` for every periodic orbit `γ`, and `δ(∅) ∈ (0, 2π)`. -/
structure WeightSelector where
  /-- the weights -/
  δ : OrbitsStar H → ℝ
  pos : ∀ γ, 0 < δ γ
  lt : ∀ γ, δ γ < 2 * Real.pi
  admissible : ∀ P : orbits H, IsAdmissibleWeight J P.1 (δ (some P))

variable (J) in
/-- **Definition 18.21**: a weight sequence `0 < δ₀(γ) < δ₁(γ) < …`, `γ ∈ P*`. -/
structure WeightSequence where
  /-- the weight selectors `δ_m` -/
  δ : ℕ → WeightSelector J
  strictMono : ∀ γ, StrictMono fun m => (δ m).δ γ

variable (J) in
/-- **A non-degenerate stable Hamiltonian structure has weight selectors.** -/
theorem exists_weightSelector [T2Space Q] (h : H.IsNondegenerate) : Nonempty (WeightSelector J) := by
  have h1 : ∀ P : orbits H, ∃ δ < 2 * Real.pi, IsAdmissibleWeight J P.1 δ := fun P =>
    exists_admissibleWeight P.2 (h P.1 P.2) (by positivity)
  choose δ hδ hδ' using h1
  refine ⟨⟨fun γ => γ.elim 1 δ, fun γ => ?_, fun γ => ?_, hδ'⟩⟩
  · cases γ with
    | none => exact one_pos
    | some P => exact (hδ' P).1
  · cases γ with
    | none => change (1 : ℝ) < _; linarith [Real.pi_gt_three]
    | some P => exact hδ P

variable (J) in
/-- **A non-degenerate stable Hamiltonian structure has weight sequences**, bounded by a given weight
selector. -/
theorem exists_weightSequence [T2Space Q] (h : H.IsNondegenerate) : Nonempty (WeightSequence J) := by
  obtain ⟨d⟩ := exists_weightSelector J h
  have hc : ∀ m : ℕ, 0 < 1 - 1 / ((m : ℝ) + 2) ∧ 1 - 1 / ((m : ℝ) + 2) ≤ 1 := fun m => by
    have h1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h2 : 1 / ((m : ℝ) + 2) < 1 := by rw [div_lt_one h1]; linarith [m.cast_nonneg (α := ℝ)]
    exact ⟨by linarith, by linarith [one_div_pos.2 h1]⟩
  refine ⟨⟨fun m => ⟨fun γ => (1 - 1 / ((m : ℝ) + 2)) * d.δ γ, fun γ => mul_pos (hc m).1 (d.pos γ),
    fun γ => ?_, fun P => ?_⟩, fun γ => strictMono_nat_of_lt_succ fun m => ?_⟩⟩
  · exact (mul_le_of_le_one_left (d.pos γ).le (hc m).2).trans_lt (d.lt γ)
  · exact (d.admissible P).mono (mul_pos (hc m).1 (d.pos _))
      (mul_le_of_le_one_left (d.pos _).le (hc m).2)
  · refine mul_lt_mul_of_pos_right ?_ (d.pos γ)
    have h1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h2 : 1 / (((m + 1 : ℕ) : ℝ) + 2) < 1 / ((m : ℝ) + 2) :=
      one_div_lt_one_div_of_lt h1 (by push_cast; linarith)
    linarith

end SFT
