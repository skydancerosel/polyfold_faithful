import SFT.ReebFlow
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Periodic orbits of the Reeb vector field

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.2 and
Definition 15.3.

## Main definitions

* `EmbeddedLoop E Q`: smooth embeddings `γ : S¹ = ℝ/ℤ → Q`; `γ ∼ γ'` if `γ(t) = γ'(t + c)`.
* **`PeriodicOrbit E Q`** (Definition 18.6): `([γ], T, k)` with `T > 0`, `k ≥ 1`; `reps`: the set of
  reparametrizations `[γ]`; `minPeriod = T/k`; `prime = ([γ], T/k, 1)`.
* **`IsReebOrbit H P`** (Definition 18.7): `dγ/dt = (T/k) R(γ)`.
* `linReturn H P γ t : ξ_p → ξ_p`, `p = γ(t)`: the linearized return map `Tφ_T(p)`.
* **`PeriodicOrbit.IsNondegenerate`** (Definition 18.9), `StableHamiltonian.IsNondegenerate`,
  `orbits H`, `OrbitsStar H` (Definition 18.11).
* **`IsBad H P`** (Definition 15.3).

## Main results

* `linReturn_apply`: along a periodic orbit the flow `φ_T` is defined and differentiable near `p`, and
  `Tφ_T(p)` maps `ξ_p` into itself, preserving `ω`.
* `linReturn_conj`, `isNondegenerate_iff`, `isBad_iff`: independence of the point `p`.
* `linReturn_eq_pow`: the return map of `([γ], T, k)` is the `k`-th power of that of `([γ], T/k, 1)`.
* **`remark_18_8`**: a solution of `x' = R(x)` with `x(T) = x(0)`, `T > 0`, defines a periodic orbit.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology Module
open scoped Manifold

/-- Smoothness `C^∞`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]

/-! ## 1. Periodic orbits in a manifold -/

variable (E) in
/-- `γ : S¹ → Q` is a smooth embedding: smooth, injective, with nowhere vanishing derivative (`S¹` is
compact, so such a map is a homeomorphism onto its image).  Derivatives are taken on `ℝ`. -/
structure IsEmbeddedLoop (γ : S¹ → Q) : Prop where
  smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ fun t : ℝ => γ t
  inj : Injective γ
  immersion : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ t) t ≠ 0

variable (E Q) in
/-- The smooth embeddings `S¹ → Q`. -/
abbrev EmbeddedLoop : Type _ := {γ : S¹ → Q // IsEmbeddedLoop E γ}

variable (E Q) in
/-- `γ ∼ γ'` if `γ(t) = γ'(t + c)` for a constant `c ∈ S¹`. -/
instance loopSetoid : Setoid (EmbeddedLoop E Q) where
  r γ γ' := ∃ c : S¹, ∀ t, γ.1 t = γ'.1 (t + c)
  iseqv :=
    { refl := fun γ => ⟨0, fun t => by rw [add_zero]⟩
      symm := fun ⟨c, h⟩ => ⟨-c, fun t => by rw [h, neg_add_cancel_right]⟩
      trans := fun ⟨c, h⟩ ⟨c', h'⟩ => ⟨c + c', fun t => by rw [h, h', add_assoc]⟩ }

variable (E Q) in
/-- **Definition 18.6**: a periodic orbit `([γ], T, k)` in a manifold `Q`: `γ : S¹ → Q` is a smooth
embedding, `[γ]` its class up to rotation, `T > 0` the period, `k ≥ 1` the covering number. -/
structure PeriodicOrbit where
  /-- the class `[γ]` -/
  cls : Quotient (loopSetoid E Q)
  /-- the period -/
  T : ℝ
  /-- the covering number -/
  k : ℕ
  T_pos : 0 < T
  one_le : 1 ≤ k

namespace PeriodicOrbit

variable (P : PeriodicOrbit E Q)

/-- The orbit `([γ], T, k)`. -/
def mk' (γ : EmbeddedLoop E Q) (T : ℝ) (k : ℕ) (hT : 0 < T) (hk : 1 ≤ k) : PeriodicOrbit E Q :=
  ⟨⟦γ⟧, T, k, hT, hk⟩

/-- **The set of reparametrizations** `[γ]`. -/
def reps : Set (EmbeddedLoop E Q) := {γ | ⟦γ⟧ = P.cls}

theorem reps_nonempty : P.reps.Nonempty := Quotient.exists_rep P.cls

theorem mem_reps_iff {γ γ' : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) :
    γ' ∈ P.reps ↔ ∃ c : S¹, ∀ t, γ'.1 t = γ.1 (t + c) := by
  have h : γ' ∈ P.reps ↔ (⟦γ'⟧ : Quotient (loopSetoid E Q)) = ⟦γ⟧ := by
    rw [show (⟦γ⟧ : Quotient (loopSetoid E Q)) = P.cls from hγ]; rfl
  rw [h, Quotient.eq]; rfl

/-- **The minimal period** `T/k`. -/
def minPeriod : ℝ := P.T / P.k

theorem k_pos : (0 : ℝ) < P.k := by exact_mod_cast P.one_le

theorem minPeriod_pos : 0 < P.minPeriod := div_pos P.T_pos P.k_pos

theorem k_mul_minPeriod : P.k * P.minPeriod = P.T := mul_div_cancel₀ _ P.k_pos.ne'

/-- The underlying orbit `([γ], T/k, 1)` with covering number `1`. -/
def prime : PeriodicOrbit E Q := ⟨P.cls, P.minPeriod, 1, P.minPeriod_pos, le_rfl⟩

theorem prime_minPeriod : P.prime.minPeriod = P.minPeriod := by
  simp [minPeriod, prime]

theorem prime_reps : P.prime.reps = P.reps := rfl

end PeriodicOrbit

/-! ## 2. Periodic orbits of the Reeb vector field -/

variable [IsManifold 𝓘(ℝ, E) ∞ Q] [FiniteDimensional ℝ E] {n : ℕ} (H : StableHamiltonian E Q n)
  (P : PeriodicOrbit E Q)

/-- `dγ/dt = τ R(γ)`. -/
def SolvesReeb (γ : S¹ → Q) (τ : ℝ) : Prop :=
  IsCurveOn (fun q => τ • H.reeb q) (fun t : ℝ => γ t) univ

/-- **Definition 18.7**: `([γ], T, k)` is a periodic orbit of `(Q, λ, ω)` if
`dγ/dt = (T/k) R(γ)`. -/
def IsReebOrbit : Prop := ∀ γ ∈ P.reps, SolvesReeb H γ.1 P.minPeriod

variable {H P}

theorem SolvesReeb.rotate {γ : S¹ → Q} {τ : ℝ} (h : SolvesReeb H γ τ) (c : S¹) :
    SolvesReeb H (fun t => γ (t + c)) τ := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
  have := (isMIntegralCurveOn_comp_add (I := 𝓘(ℝ, E)) (γ := fun t : ℝ => γ t)
    (v := fun q => τ • H.reeb q) (dt := c) (s := univ)).2 h
  exact this

/-- It suffices to have the equation for one representative. -/
theorem isReebOrbit_of {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps)
    (h : SolvesReeb H γ.1 P.minPeriod) : IsReebOrbit H P := fun γ' hγ' => by
  obtain ⟨c, hc⟩ := (P.mem_reps_iff hγ).1 hγ'
  rw [show γ'.1 = fun t => γ.1 (t + c) from funext hc]
  exact h.rotate c

theorem IsReebOrbit.prime (h : IsReebOrbit H P) : IsReebOrbit H P.prime := fun γ hγ => by
  rw [P.prime_minPeriod]; exact h γ hγ

/-- `x(t) = γ(t/τ)` is a solution of `x' = R(x)`. -/
theorem SolvesReeb.curve {γ : S¹ → Q} {τ : ℝ} (h : SolvesReeb H γ τ) (hτ : 0 < τ) :
    IsCurveOn H.reeb (fun t : ℝ => γ ((t / τ : ℝ) : S¹)) univ := by
  have h1 := IsMIntegralCurveOn.comp_mul (I := 𝓘(ℝ, E)) (γ := fun t : ℝ => γ t)
    (v := fun q => τ • H.reeb q) (s := univ) h τ⁻¹
  intro t _
  have h2 := h1 t (mem_univ _)
  have e1 : ((fun t : ℝ => γ t) ∘ fun x => x * τ⁻¹) = fun t : ℝ => γ ((t / τ : ℝ) : S¹) := by
    funext t; simp [div_eq_mul_inv]
  rw [e1] at h2
  refine h2.congr_mfderiv ?_
  ext
  change (1 : ℝ) • τ⁻¹ • τ • H.reeb (γ ((t / τ : ℝ) : S¹)) =
    (1 : ℝ) • H.reeb (γ ((t / τ : ℝ) : S¹))
  rw [inv_smul_smul₀ hτ.ne']

variable [T2Space Q]

/-- **Along a periodic orbit the Reeb flow is defined and differentiable for every time `t ≥ 0`.** -/
theorem SolvesReeb.exists_flowGerm {γ : S¹ → Q} {τ : ℝ} (h : SolvesReeb H γ τ) (hτ : 0 < τ) (s : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ A, FlowGerm H t (γ (s : S¹)) (γ ((s + t / τ : ℝ) : S¹)) A := by
  obtain ⟨A, hA⟩ := SFT.exists_flowGerm H isOpen_univ (h.curve hτ) (a := s * τ) (b := s * τ + t)
    (by linarith) (subset_univ _)
  rw [add_sub_cancel_left] at hA
  have e1 : s * τ / τ = s := mul_div_cancel_right₀ _ hτ.ne'
  have e2 : (s * τ + t) / τ = s + t / τ := by rw [add_div, e1]
  rw [e1, e2] at hA
  exact ⟨A, hA⟩

/-! ## 3. The linearized return map -/

omit [T2Space Q] in
variable (H) in
/-- An endomorphism of `T_pQ`, restricted to `ξ_p` and projected to `ξ_p` along `R`. -/
def xiMap (p : Q) (A : E →L[ℝ] E) : H.xi p →ₗ[ℝ] H.xi p :=
  LinearMap.codRestrict (H.xi p)
    ((A.toLinearMap - (oneL E (H.lam p) ∘L A).toLinearMap.smulRight (H.reeb p)).comp
      (H.xi p).subtype) fun v => by
    have := H.sub_mem_xi p (A v)
    rw [← oneL_apply] at this
    exact this

omit [T2Space Q] in
theorem xiMap_apply {p : Q} {A : E →L[ℝ] E} (h : Preserves H p p A) (v : H.xi p) :
    (xiMap H p A v : E) = A v := by
  change A v - (oneL E (H.lam p) (A v)) • H.reeb p = A v
  rw [oneL_apply, h.lam, H.mem_xi.1 v.2, zero_smul, sub_zero]

variable (H P) in
/-- **The linearized return map** `Tφ_T(p) : ξ_p → ξ_p` at `p = γ(t)` (Definition 18.9). -/
def linReturn (γ : S¹ → Q) (t : S¹) : H.xi (γ t) →ₗ[ℝ] H.xi (γ t) :=
  xiMap H (γ t) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flowMap H.reeb P.T) (γ t))

/-- The germ of the return map of a periodic orbit. -/
theorem IsReebOrbit.exists_germ (h : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps)
    (t : S¹) : ∃ A, FlowGerm H P.T (γ.1 t) (γ.1 t) A := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  obtain ⟨A, hA⟩ := (h γ hγ).exists_flowGerm P.minPeriod_pos s P.T_pos.le
  refine ⟨A, ?_⟩
  have e : ((s + P.T / P.minPeriod : ℝ) : S¹) = (s : S¹) := by
    have : P.T / P.minPeriod = P.k := by
      rw [← P.k_mul_minPeriod, mul_div_cancel_right₀ _ P.minPeriod_pos.ne']
    rw [this, AddCircle.coe_add]
    have h2 : ((P.k : ℝ) : S¹) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨P.k, by simp⟩
    rw [h2, add_zero]
  rw [e] at hA
  exact hA

omit [T2Space Q] in
theorem linReturn_eq {γ : S¹ → Q} {t : S¹} {A : E →L[ℝ] E} (hA : FlowGerm H P.T (γ t) (γ t) A) :
    linReturn H P γ t = xiMap H (γ t) A := by
  rw [linReturn]
  exact congrArg (xiMap H (γ t)) hA.deriv.mfderiv

/-- **The return map is `Tφ_T(p)` and preserves `ω`**: along a periodic orbit `φ_T` is defined near
`p = γ(t)`, `φ_T(p) = p`, it is differentiable at `p`, and `Tφ_T(p)` maps `ξ_p` to `ξ_p`. -/
theorem linReturn_apply (h : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (t : S¹) :
    (∀ᶠ p in 𝓝 (γ.1 t), IsTraj H.reeb P.T p (flowMap H.reeb P.T p)) ∧
    flowMap H.reeb P.T (γ.1 t) = γ.1 t ∧
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (flowMap H.reeb P.T) (γ.1 t) ∧
    (∀ v, (linReturn H P γ.1 t v : E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flowMap H.reeb P.T) (γ.1 t) (v : E)) ∧
    ∀ u v, H.om (γ.1 t) ![(linReturn H P γ.1 t u : E), (linReturn H P γ.1 t v : E)] =
      H.om (γ.1 t) ![(u : E), (v : E)] := by
  obtain ⟨A, hA⟩ := h.exists_germ hγ t
  refine ⟨hA.traj, hA.map, hA.deriv.mdifferentiableAt, fun v => ?_, fun u v => ?_⟩
  · rw [linReturn_eq hA, xiMap_apply hA.preserves]
    exact (congrArg (fun L : E →L[ℝ] E => L v) hA.deriv.mfderiv).symm
  · rw [linReturn_eq hA, xiMap_apply hA.preserves, xiMap_apply hA.preserves, hA.preserves.om]

/-- The return maps at two points of the orbit are conjugate. -/
theorem linReturn_conj (h : IsReebOrbit H P) {γ γ' : EmbeddedLoop E Q} (hγ : γ ∈ P.reps)
    (hγ' : γ' ∈ P.reps) (t t' : S¹) : ∃ B : H.xi (γ.1 t) ≃ₗ[ℝ] H.xi (γ'.1 t'),
      linReturn H P γ'.1 t' = (B.toLinearMap.comp (linReturn H P γ.1 t)).comp
        B.symm.toLinearMap := by
  obtain ⟨A, hA⟩ := h.exists_germ hγ t
  obtain ⟨A', hA'⟩ := h.exists_germ hγ' t'
  -- the flow from `γ(t)` to `γ'(t')`
  obtain ⟨u, hu0, C, hC⟩ : ∃ u ≥ 0, ∃ C, FlowGerm H u (γ.1 t) (γ'.1 t') C := by
    obtain ⟨c, hc⟩ := (P.mem_reps_iff hγ).1 hγ'
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
    obtain ⟨s', hs'⟩ := QuotientAddGroup.mk_surjective (t' + c)
    obtain ⟨N, hN⟩ := exists_nat_ge (s - s')
    obtain ⟨C, hC⟩ := (h γ hγ).exists_flowGerm P.minPeriod_pos s
      (t := (s' - s + N) * P.minPeriod) (mul_nonneg (by linarith) P.minPeriod_pos.le)
    refine ⟨(s' - s + N) * P.minPeriod, mul_nonneg (by linarith) P.minPeriod_pos.le, C, ?_⟩
    rw [mul_div_cancel_right₀ _ P.minPeriod_pos.ne'] at hC
    have e : ((s + (s' - s + N) : ℝ) : S¹) = t' + c := by
      rw [show s + (s' - s + N) = s' + N by ring, AddCircle.coe_add]
      have h2 : ((N : ℝ) : S¹) = 0 := by rw [AddCircle.coe_eq_zero_iff]; exact ⟨N, by simp⟩
      rw [h2, add_zero]; exact hs'
    rw [e, ← hc] at hC
    exact hC
  have hcomm : A'.comp C = C.comp A := by
    have h1 := hC.trans hu0 P.T_pos.le hA'
    have h2 := hA.trans P.T_pos.le hu0 hC
    rw [add_comm] at h2
    exact h1.unique h2
  -- `C` as an isomorphism `ξ → ξ`
  let B₀ : H.xi (γ.1 t) →ₗ[ℝ] H.xi (γ'.1 t') :=
    LinearMap.codRestrict _ (C.toLinearMap.comp (H.xi (γ.1 t)).subtype) fun v => by
      rw [H.mem_xi]; exact (hC.preserves.lam v).trans (H.mem_xi.1 v.2)
  have hB₀ : Injective B₀ := fun u v huv =>
    Subtype.ext (hC.preserves.injective (congrArg Subtype.val huv))
  have hdim : ∀ p : Q, finrank ℝ (H.xi p) + 1 = finrank ℝ E := fun p => by
    have h1 := Submodule.finrank_add_eq_of_isCompl (H.isCompl_reeb_xi p)
    rw [finrank_span_singleton (fun h0 => by
      have := H.lam_reeb p
      rw [h0, ← oneL_apply, map_zero] at this
      exact zero_ne_one this)] at h1
    omega
  have hd : finrank ℝ (H.xi (γ.1 t)) = finrank ℝ (H.xi (γ'.1 t')) := by
    have h1 := hdim (γ.1 t); have h2 := hdim (γ'.1 t'); omega
  let B := LinearEquiv.ofInjectiveOfFinrankEq B₀ hB₀ hd
  refine ⟨B, LinearMap.ext fun v => ?_⟩
  obtain ⟨u, rfl⟩ := B.surjective v
  change linReturn H P γ'.1 t' (B u) = B (linReturn H P γ.1 t (B.symm (B u)))
  rw [B.symm_apply_apply]
  refine Subtype.ext ?_
  have h3 : ∀ u, (B u : E) = C u := fun u => rfl
  rw [h3, linReturn_eq hA, linReturn_eq hA', xiMap_apply hA.preserves, xiMap_apply hA'.preserves, h3]
  exact congrArg (fun L : E →L[ℝ] E => L u) hcomm

/-! ## 4. Non-degeneracy -/

omit [T2Space Q] in
variable (H P) in
/-- **Definition 18.9**: `([γ], T, k)` is non-degenerate if `1` is not in the spectrum of
`Tφ_T(p) : ξ_p → ξ_p` for `p ∈ γ(S¹)`; by `isNondegenerate_iff` one point `p` suffices. -/
def PeriodicOrbit.IsNondegenerate : Prop :=
  ∀ γ ∈ P.reps, ∀ t : S¹, (1 : ℝ) ∉ spectrum ℝ (linReturn H P γ.1 t)

theorem spectrum_linReturn (h : IsReebOrbit H P) {γ γ' : EmbeddedLoop E Q} (hγ : γ ∈ P.reps)
    (hγ' : γ' ∈ P.reps) (t t' : S¹) :
    spectrum ℝ (linReturn H P γ'.1 t') = spectrum ℝ (linReturn H P γ.1 t) := by
  obtain ⟨B, hB⟩ := linReturn_conj h hγ hγ' t t'
  have : linReturn H P γ'.1 t' = B.conjAlgEquiv ℝ (linReturn H P γ.1 t) := hB
  rw [this, AlgEquiv.spectrum_eq]

/-- **The definition does not depend on the choice of `p`** (Definition 18.9). -/
theorem isNondegenerate_iff (h : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (t : S¹) :
    P.IsNondegenerate H ↔ (1 : ℝ) ∉ spectrum ℝ (linReturn H P γ.1 t) :=
  ⟨fun h1 => h1 γ hγ t, fun h1 γ' hγ' t' => by rwa [spectrum_linReturn h hγ hγ' t t']⟩

omit [T2Space Q] in
variable (H) in
/-- **Definition 18.9**: `(λ, ω)` is non-degenerate if all its periodic orbits are non-degenerate. -/
def StableHamiltonian.IsNondegenerate : Prop :=
  ∀ P : PeriodicOrbit E Q, IsReebOrbit H P → P.IsNondegenerate H

omit [T2Space Q] in
variable (H) in
/-- **Definition 18.11**: `P(Q, λ, ω)`, the set of periodic orbits of `(Q, λ, ω)`. -/
def orbits : Set (PeriodicOrbit E Q) := {P | IsReebOrbit H P}

omit [T2Space Q] in
variable (H) in
/-- **Definition 18.11**: `P*(Q, λ, ω) = P(Q, λ, ω) ∪ {∅}`; `none` stands for `∅`. -/
abbrev OrbitsStar : Type _ := Option (orbits H)

/-! ## 5. Bad orbits -/

/-- The number of eigenvalues of an endomorphism in `(-1, 0)`, counted with (algebraic)
multiplicity. -/
def numNeg {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V] (A : V →ₗ[ℝ] V) : ℕ :=
  open Classical in (A.charpoly.roots.filter fun x => -1 < x ∧ x < 0).card

omit [T2Space Q] in
variable (H P) in
/-- **Definition 15.3**: `([γ], T, k)` is bad if `k` is even and the number `e` of eigenvalues in
`(-1, 0)`, with multiplicity, of the linearized return map of `([γ], T/k, 1)` is odd. -/
def IsBad : Prop :=
  Even P.k ∧ ∀ γ ∈ P.reps, ∀ t : S¹, Odd (numNeg (linReturn H P.prime γ.1 t))

theorem numNeg_linReturn (h : IsReebOrbit H P) {γ γ' : EmbeddedLoop E Q} (hγ : γ ∈ P.reps)
    (hγ' : γ' ∈ P.reps) (t t' : S¹) :
    numNeg (linReturn H P γ'.1 t') = numNeg (linReturn H P γ.1 t) := by
  obtain ⟨B, hB⟩ := linReturn_conj h hγ hγ' t t'
  have h1 : (linReturn H P γ'.1 t').charpoly = (linReturn H P γ.1 t).charpoly := by
    have : linReturn H P γ'.1 t' = B.conj (linReturn H P γ.1 t) := hB
    rw [this, LinearEquiv.charpoly_conj]
  rw [numNeg, numNeg, h1]

/-- The number `e` does not depend on the point. -/
theorem isBad_iff (h : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (t : S¹) :
    IsBad H P ↔ Even P.k ∧ Odd (numNeg (linReturn H P.prime γ.1 t)) :=
  ⟨fun h1 => ⟨h1.1, h1.2 γ hγ t⟩, fun h1 => ⟨h1.1, fun γ' hγ' t' => by
    rw [numNeg_linReturn h.prime (γ := γ) hγ hγ' t t']; exact h1.2⟩⟩

omit [T2Space Q] in
theorem xiMap_comp {p : Q} {A B : E →L[ℝ] E} (hA : Preserves H p p A) (hB : Preserves H p p B) :
    xiMap H p (A.comp B) = xiMap H p A * xiMap H p B := by
  have hAB : Preserves H p p (A.comp B) :=
    ⟨fun v => (hA.lam _).trans (hB.lam v), fun u v => (hA.om _ _).trans (hB.om u v)⟩
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [Module.End.mul_apply, xiMap_apply hAB, xiMap_apply hA, xiMap_apply hB]; rfl

/-- **The return map of `([γ], T, k)` is `A^k`**, `A` the return map of `([γ], T/k, 1)` (§15.3). -/
theorem linReturn_eq_pow (h : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (t : S¹) :
    linReturn H P γ.1 t = linReturn H P.prime γ.1 t ^ P.k := by
  obtain ⟨A, hA⟩ := h.prime.exists_germ (γ := γ) hγ t
  have key : ∀ m : ℕ, ∃ B, FlowGerm H ((m + 1 : ℕ) * P.minPeriod) (γ.1 t) (γ.1 t) B ∧
      xiMap H (γ.1 t) B = xiMap H (γ.1 t) A ^ (m + 1) := fun m => by
    induction m with
    | zero =>
      refine ⟨A, ?_, by rw [zero_add, pow_one]⟩
      rw [zero_add, Nat.cast_one, one_mul]; exact hA
    | succ m ih =>
      obtain ⟨B, hB, hB'⟩ := ih
      refine ⟨A.comp B, ?_, ?_⟩
      · have h1 := hB.trans (mul_nonneg (Nat.cast_nonneg _) P.minPeriod_pos.le)
          P.minPeriod_pos.le hA
        have e : ((m + 1 : ℕ) : ℝ) * P.minPeriod + P.minPeriod =
            ((m + 1 + 1 : ℕ) : ℝ) * P.minPeriod := by push_cast; ring
        rwa [e] at h1
      · rw [xiMap_comp hA.preserves hB.preserves, hB', ← pow_succ']
  obtain ⟨m, hm⟩ : ∃ m, P.k = m + 1 := ⟨P.k - 1, by have := P.one_le; omega⟩
  obtain ⟨B, hB, hB'⟩ := key m
  rw [← hm, P.k_mul_minPeriod] at hB
  rw [linReturn_eq hB, hB', linReturn_eq (P := P.prime) hA, hm]

/-! ## 6. Periodic solutions define periodic orbits -/

omit [FiniteDimensional ℝ E] [T2Space Q] in
/-- Integral curves of a smooth vector field are smooth. -/
theorem IsCurveOn.contMDiff [CompleteSpace E] {X : VField E Q} (hX : IsSmoothField X) {c : ℝ → Q}
    (hc : IsCurveOn X c univ) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c := fun t₀ => by
  have hcont : ContinuousAt c t₀ := (hc.continuousOn).continuousAt univ_mem
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hcont.eventually ((chartAt E (c t₀)).open_source.mem_nhds (mem_chart_source E (c t₀))))
  have hin : ∀ t ∈ Icc (t₀ - δ / 2) (t₀ + δ / 2), c t ∈ (chartAt E (c t₀)).source := fun t ht =>
    hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have h1 : ContDiffOn ℝ ∞ (fun t => extChartAt 𝓘(ℝ, E) (c t₀) (c t))
      (Icc (t₀ - δ / 2) (t₀ + δ / 2)) := by
    refine ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := (⊤ : ℕ∞))
      (f := fun _ => fieldChart X (c t₀)) (u := (extChartAt 𝓘(ℝ, E) (c t₀)).target) ?_
      (fun t ht => ((hc.hasDerivAt_chart univ_mem (hin t ht))).hasDerivWithinAt)
      fun t ht => extChartAt_mem_target (hin t ht)
    exact (hX (c t₀)).comp contDiff_snd.contDiffOn fun z hz => hz.2
  have hn : Icc (t₀ - δ / 2) (t₀ + δ / 2) ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  exact contMDiffAt_iff_target.2 ⟨hcont, (h1.contDiffAt hn).contMDiffAt⟩

omit [T2Space Q] in
variable (H) in
theorem reeb_ne_zero (q : Q) : H.reeb q ≠ 0 := fun h0 => by
  have := H.lam_reeb q
  rw [h0, ← oneL_apply, map_zero] at this
  exact zero_ne_one this

/-- **Remark 18.8**: let `x` be a solution of `x' = R(x)` with `x(T) = x(0)`, `T > 0`.  Then there is
`k ≥ 1` such that `T/k` is the minimal period of `x`, and `γ(t) = x(t T/k)` defines a periodic orbit
`([γ], T, k)` of `(Q, λ, ω)`. -/
theorem remark_18_8 (H : StableHamiltonian E Q n) {x : ℝ → Q} (hx : IsCurveOn H.reeb x univ) {T : ℝ}
    (hT : 0 < T) (hxT : x T = x 0) : ∃ P : PeriodicOrbit E Q, IsReebOrbit H P ∧ P.T = T ∧
      (∃ γ ∈ P.reps, ∀ t : ℝ, γ.1 t = x (t * (T / P.k))) ∧
      x (T / P.k) = x 0 ∧ ∀ t, 0 < t → t < T / P.k → x t ≠ x 0 := by
  have hv := H.isSmoothField_reeb.section.of_le (m := 1) (by norm_cast)
  have hx' : IsMIntegralCurve (I := 𝓘(ℝ, E)) (M := Q) x H.reeb :=
    isMIntegralCurve_iff_isMIntegralCurveOn.2 hx
  have hper : ∀ a b, x a = x b → Periodic x (a - b) := fun a b h =>
    hx'.periodic_of_eq (I := 𝓘(ℝ, E)) hv h
  -- the group of periods
  let G : AddSubgroup ℝ :=
    { carrier := {t | Periodic x t}
      add_mem' := fun h h' => h.add_period h'
      zero_mem' := fun t => by rw [add_zero]
      neg_mem' := fun h => h.neg }
  have hG : ∀ t, t ∈ G ↔ x t = x 0 := fun t =>
    ⟨fun h => by have := h 0; rwa [zero_add] at this, fun h => by
      have := hper t 0 h; rwa [sub_zero] at this⟩
  have hcyc : ∃ a, G = AddSubgroup.closure {a} := by
    refine G.dense_or_cyclic.resolve_left fun hd => ?_
    have hconst : x = fun _ => x 0 := Continuous.ext_on hd hx'.continuous continuous_const
      fun t ht => (hG t).1 ht
    have h1 := hx' 0
    rw [hconst] at h1
    have h2 := hasMFDerivAt_unique h1 (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (x 0) 0)
    have h3 : (1 : ℝ) • H.reeb (x 0) = 0 := congrArg (fun L : ℝ →L[ℝ] E => L 1) h2
    rw [one_smul] at h3
    exact reeb_ne_zero H _ h3
  obtain ⟨a, ha⟩ := hcyc
  have hmem : ∀ t, t ∈ G ↔ ∃ m : ℤ, m * |a| = t := fun t => by
    rw [ha, AddSubgroup.mem_closure_singleton]
    rcases abs_choice a with h | h <;> rw [h]
    · simp only [zsmul_eq_mul]
    · constructor
      · rintro ⟨m, hm⟩; exact ⟨-m, by rw [← hm]; push_cast; rw [zsmul_eq_mul]; ring⟩
      · rintro ⟨m, hm⟩; exact ⟨-m, by rw [← hm]; rw [neg_smul, zsmul_eq_mul]; ring⟩
  obtain ⟨m, hm⟩ := (hmem T).1 ((hG T).2 hxT)
  have ha0 : 0 < |a| := by
    refine (abs_nonneg a).lt_of_ne fun h => ?_
    rw [← h, mul_zero] at hm; exact hT.ne hm
  have hm0 : 0 < m := by
    by_contra h
    have : (m : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 h
    nlinarith
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0.le
  have hk : 1 ≤ k := by exact_mod_cast hm0
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hTk : T / k = |a| := by
    rw [← hm]; push_cast; rw [mul_div_cancel_left₀ _ hk'.ne']
  -- the loop
  have hp1 : Periodic (fun t : ℝ => x (t * |a|)) 1 := fun t => by
    have h1 : Periodic x |a| := (hmem |a|).2 ⟨1, by simp⟩
    change x ((t + 1) * |a|) = _
    rw [add_mul, one_mul, h1]
  let γ : S¹ → Q := hp1.lift
  have hγ : ∀ t : ℝ, γ (t : S¹) = x (t * |a|) := fun t => hp1.lift_coe t
  have hsol : SolvesReeb H γ |a| := by
    have h1 := IsMIntegralCurveOn.comp_mul (I := 𝓘(ℝ, E)) (γ := x) (v := H.reeb) (s := univ) hx |a|
    have e : (fun t : ℝ => γ t) = x ∘ fun t => t * |a| := funext hγ
    rw [SolvesReeb, e]
    exact h1
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ fun t : ℝ => γ t := by
    have e : (fun t : ℝ => γ t) = x ∘ fun t => t * |a| := funext hγ
    rw [e]
    exact (IsCurveOn.contMDiff H.isSmoothField_reeb hx).comp
      (contDiff_id.mul contDiff_const).contMDiff
  have hemb : IsEmbeddedLoop E γ :=
    { smooth := hsm
      inj := fun s t hst => by
        obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective s
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
        have h1 : x (s * |a|) = x (t * |a|) := (hγ s).symm.trans (hst.trans (hγ t))
        obtain ⟨j, hj⟩ := (hmem _).1 (show s * |a| - t * |a| ∈ G from hper _ _ h1)
        have h2 : s - t = j := by
          have : (s - t) * |a| = j * |a| := by rw [hj]; ring
          exact mul_right_cancel₀ ha0.ne' this
        have h3 : ((s - t : ℝ) : S¹) = 0 := by
          rw [AddCircle.coe_eq_zero_iff]; exact ⟨j, by simp [h2]⟩
        rw [AddCircle.coe_sub, sub_eq_zero] at h3
        exact h3
      immersion := fun t h0 => by
        have h1 := (hsol t (mem_univ _)).hasMFDerivAt univ_mem
        have h2 := h1.mfderiv.symm.trans h0
        have h3 : (1 : ℝ) • |a| • H.reeb (γ t) = 0 := congrArg (fun L : ℝ →L[ℝ] E => L 1) h2
        rw [one_smul] at h3
        exact (smul_ne_zero ha0.ne' (reeb_ne_zero H _)) h3 }
  refine ⟨PeriodicOrbit.mk' ⟨γ, hemb⟩ T k hT hk, isReebOrbit_of (γ := ⟨γ, hemb⟩) rfl ?_, rfl,
    ⟨⟨γ, hemb⟩, rfl, fun t => ?_⟩, ?_, fun t ht0 ht1 h => ?_⟩
  · change SolvesReeb H γ (T / k)
    rw [hTk]; exact hsol
  · change γ t = x (t * (T / k))
    rw [hTk, hγ]
  · change x (T / k) = x 0
    rw [hTk]; exact (hG _).1 ((hmem _).2 ⟨1, by simp⟩)
  · change t < T / k at ht1
    rw [hTk] at ht1
    obtain ⟨j, hj⟩ := (hmem t).1 ((hG t).2 h)
    have h1 : 0 < j := by
      by_contra h'
      have : (j : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 h'
      nlinarith
    have h2 : (1 : ℝ) ≤ j := by exact_mod_cast h1
    nlinarith

end SFT
