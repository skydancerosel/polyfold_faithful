import SFT.Fredholm.OrbitCylinderIndex

/-!
# Loops of symmetric maps in another unitary trivialization

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, 18.12–18.17, describe the asymptotic operator of a periodic orbit in special coordinates `φ` and its
change with `φ`.  A trivialization of `v^* ξ` along a cylinder is asymptotic to a trivialization over the orbit which differs from that of `φ` by a loop `β` in the
unitary group, and by a phase.  For a loop `S(t)` of symmetric maps, a phase `c` and `β` smooth:

* `SmLoop.phase S c`: `t ↦ S(t + c)`; `SmLoop.twist S β`: `t ↦ β(t)⁻¹ (S(t) β(t) + J₀ β'(t))`.  Then
  `(∂_s + J₀ ∂_t + S)(β h) = β (∂_s + J₀ ∂_t + S^β) h`.
* **`spec_twist`**, `spec_phase`: the spectra of the asymptotic operators do not change.
* **`cz_twist`**: `μ(S^β) = μ(S) - 2 μ_M(β)`.
* **`exists_arc_twOrbit`**: for a periodic orbit `P` with special coordinates `φ`, the loop `S_φ(t + θ/k)` twisted by `β` has the index `μ^φ(P) - 2 μ_M(β)`.

The formulation with loops `β` which do not come from special coordinates is ours; the computation is that of `SFT.cz_transform`.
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

namespace SFT

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : ComplexStr F}

/-- A smooth loop in the unitary group. -/
def UnitaryLoop.IsSmooth (β : UnitaryLoop J₀) : Prop := ContDiff ℝ ∞ fun t : ℝ => β.U (t : S¹)

/-- The derivative of the loop. -/
def UnitaryLoop.der (β : UnitaryLoop J₀) (t : ℝ) : F →L[ℝ] F := deriv (fun t : ℝ => β.U (t : S¹)) t

namespace UnitaryLoop

variable {β : UnitaryLoop J₀}

theorem der_add_one (t : ℝ) : β.der (t + 1) = β.der t := by
  have h : (fun t : ℝ => β.U ((t + 1 : ℝ) : S¹)) = fun t : ℝ => β.U (t : S¹) := funext fun t => by rw [AddCircle.coe_add_period]
  have h1 := deriv_comp_add_const (f := fun t : ℝ => β.U (t : S¹)) 1 t
  rw [der, der, ← h1, h]

theorem IsSmooth.hasDerivAt (h : β.IsSmooth) (t : ℝ) : HasDerivAt (fun t : ℝ => β.U (t : S¹)) (β.der t) t := (h.differentiable (by simp) t).hasDerivAt

theorem IsSmooth.contDiff_der (h : β.IsSmooth) : ContDiff ℝ ∞ β.der := (contDiff_infty_iff_deriv.1 h).2

theorem IsSmooth.inv (h : β.IsSmooth) : β.inv.IsSmooth :=
  (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := F) (F := F)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp h

/-- `⟨β' u, β v⟩ + ⟨β u, β' v⟩ = 0`. -/
theorem IsSmooth.inner_der (h : β.IsSmooth) (t : ℝ) (u v : F) : ⟪β.der t u, β.U (t : S¹) v⟫ = -⟪β.U (t : S¹) u, β.der t v⟫ := by
  have h1 := ((h.hasDerivAt t).clm_apply (hasDerivAt_const t u)).inner ℝ ((h.hasDerivAt t).clm_apply (hasDerivAt_const t v))
  simp only [β.isom, map_zero, add_zero] at h1
  have h2 := h1.unique (hasDerivAt_const t _)
  linarith

theorem IsSmooth.der_J (h : β.IsSmooth) (t : ℝ) (v : F) : β.der t (J₀.J v) = J₀.J (β.der t v) := by
  have h1 := (h.hasDerivAt t).clm_apply (hasDerivAt_const t (J₀.J v))
  have h2 := J₀.J.hasFDerivAt.comp_hasDerivAt t ((h.hasDerivAt t).clm_apply (hasDerivAt_const t v))
  have e : (fun t : ℝ => β.U (t : S¹) (J₀.J v)) = J₀.J ∘ fun t : ℝ => β.U (t : S¹) v := funext fun t => β.complex _ _
  rw [e] at h1
  simpa using h1.unique h2

/-- The constant loop. -/
def one (J₀ : ComplexStr F) : UnitaryLoop J₀ := ⟨ContinuousMap.const _ (ContinuousLinearMap.id ℝ F), fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem isSmooth_one : (one J₀).IsSmooth := contDiff_const

theorem der_one (t : ℝ) : (one J₀).der t = 0 := deriv_const t _

theorem maslov_one : maslov (spLoop (one J₀)) = 0 := by
  have h : spLoop (one J₀) = ContinuousMap.const _ (1 : Sp J₀) := ContinuousMap.ext fun t => Subtype.ext rfl
  rw [h, maslov_const]

theorem inner_inv (β : UnitaryLoop J₀) (x : S¹) (u v : F) : ⟪β.inv.U x u, v⟫ = ⟪u, β.U x v⟫ := ContinuousLinearMap.adjoint_inner_left _ _ _

end UnitaryLoop

namespace Fredholm.SmLoop

/-- A smooth periodic map as a loop. -/
def _root_.SFT.Fredholm.mkLoop {X : Type} [TopologicalSpace X] (f : ℝ → X) (hf : Continuous f) (hp : ∀ t, f (t + 1) = f t) : C(S¹, X) :=
  ⟨Periodic.lift (f := f) (c := 1) hp, continuous_coinduced_dom.2 hf⟩

theorem _root_.SFT.Fredholm.mkLoop_coe {X : Type} [TopologicalSpace X] {f : ℝ → X} (hf : Continuous f) (hp : ∀ t, f (t + 1) = f t) (t : ℝ) : mkLoop f hf hp (t : S¹) = f t := rfl

/-- `t ↦ S(t + c)`. -/
def phase (S : SmLoop F) (c : ℝ) : SmLoop F :=
  ⟨S.1.comp ⟨fun x => x + (c : S¹), continuous_id.add continuous_const⟩, fun x u v => S.2.1 (x + (c : S¹)) u v, S.2.2.comp (contDiff_id.add contDiff_const)⟩

theorem phase_coe (S : SmLoop F) (c t : ℝ) : (S.phase c).1 (t : S¹) = S.1 ((t + c : ℝ) : S¹) := rfl

/-- The function `β⁻¹ (S β + J₀ β')`. -/
def twFn (S : SmLoop F) (β : UnitaryLoop J₀) (t : ℝ) : F →L[ℝ] F :=
  (β.inv.U (t : S¹)).comp ((S.1 (t : S¹)).comp (β.U (t : S¹)) + J₀.J.comp (β.der t))

theorem contDiff_twFn (S : SmLoop F) {β : UnitaryLoop J₀} (h : β.IsSmooth) : ContDiff ℝ ∞ (S.twFn β) :=
  h.inv.clm_comp ((S.2.2.clm_comp h).add (contDiff_const.clm_comp h.contDiff_der))

/-- **`S^β = β⁻¹ (S β + J₀ β')`.** -/
def twist (S : SmLoop F) {β : UnitaryLoop J₀} (h : β.IsSmooth) : SmLoop F :=
  ⟨mkLoop (S.twFn β) (S.contDiff_twFn h).continuous fun t => by simp only [twFn, β.der_add_one, AddCircle.coe_add_period], fun x u v => by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    change ⟪S.twFn β t u, v⟫ = ⟪u, S.twFn β t v⟫
    have h1 : ⟪S.1 (t : S¹) (β.U (t : S¹) u), β.U (t : S¹) v⟫ = ⟪β.U (t : S¹) u, S.1 (t : S¹) (β.U (t : S¹) v)⟫ := S.2.1 _ _ _
    simp only [twFn, ContinuousLinearMap.comp_apply, _root_.add_apply]
    have h2 : ⟪J₀.J (β.der t u), β.U (t : S¹) v⟫ = ⟪β.U (t : S¹) u, J₀.J (β.der t v)⟫ := by
      rw [J₀.skew, ← β.complex, h.inner_der, neg_neg, h.der_J]
    rw [β.inner_inv, real_inner_comm _ u, β.inner_inv, real_inner_comm (β.U (t : S¹) u), inner_add_left, inner_add_right, h1, h2], S.contDiff_twFn h⟩

theorem twist_coe (S : SmLoop F) {β : UnitaryLoop J₀} (h : β.IsSmooth) (t : ℝ) (v : F) :
    (S.twist h).1 (t : S¹) v = β.inv.U (t : S¹) (S.1 (t : S¹) (β.U (t : S¹) v) + J₀.J (β.der t v)) := rfl

theorem jLoop_apply' (S : SmLoop F) (x : S¹) (v : F) : jLoop J₀ S.1 x v = J₀.J (S.1 x v) := rfl

/-- `β' = B β - β B^β`, `B = J₀ S`, `B^β = J₀ S^β`. -/
theorem hasDerivAt_twist (S : SmLoop F) {β : UnitaryLoop J₀} (h : β.IsSmooth) (t : ℝ) : HasDerivAt (fun t : ℝ => β.U (t : S¹))
    ((jLoop J₀ S.1 (t : S¹)).comp (β.U (t : S¹)) - (β.U (t : S¹)).comp (jLoop J₀ (S.twist h).1 (t : S¹))) t := by
  refine (h.hasDerivAt t).congr_deriv (ContinuousLinearMap.ext fun v => ?_)
  simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, jLoop_apply', twist_coe]
  rw [β.complex, β.apply_inv, map_add, J₀.sq]; abel

/-- **The spectrum does not depend on the trivialization.** -/
theorem spec_twist (S : SmLoop F) {β : UnitaryLoop J₀} (h : β.IsSmooth) : specSet (asymOp J₀ (S.twist h).1) = specSet (asymOp J₀ S.1) :=
  specSet_conj (U := β) (c := 0) fun t => by simpa only [sub_zero] using! S.hasDerivAt_twist h t

theorem spec_phase (S : SmLoop F) (c : ℝ) : specSet (asymOp J₀ (S.phase c).1) = specSet (asymOp J₀ S.1) :=
  specSet_conj (U := UnitaryLoop.one J₀) (c := ((-c : ℝ) : S¹)) fun t => by
    refine (hasDerivAt_const t _).congr_deriv (ContinuousLinearMap.ext fun v => ?_)
    have e : ((t : ℝ) : S¹) - ((-c : ℝ) : S¹) = (t : S¹) + (c : S¹) := by rw [AddCircle.coe_neg, sub_neg_eq_add]
    rw [e]; exact (sub_self _).symm

/-- **The change of the index**: `μ(S^β) = μ(S) - 2 μ_M(β)`. -/
theorem cz_twist (S : SmLoop F) {β : UnitaryLoop J₀} (h : β.IsSmooth) {Φ Ψ : SpArc J₀} (hΦ : IsFundamental (jLoop J₀ S.1) Φ)
    (hΨ : IsFundamental (jLoop J₀ (S.twist h).1) Ψ) : SFT.cz Ψ = SFT.cz Φ - 2 * maslov (spLoop β) := by
  have e : ∀ B : C(S¹, F →L[ℝ] F), coverLoop 1 B = B := fun B => ContinuousMap.ext fun x => by rw [coverLoop_apply]; simp
  have h1 := cz_transform (B := jLoop J₀ (S.twist h).1) (B' := jLoop J₀ S.1) (isSymmLoop_jLoop S.2.1) β (c := 0)
    (fun t => by simpa only [sub_zero] using! S.hasDerivAt_twist h t) 1 (Φ := Ψ) (Φ' := Φ) (by rwa [e]) (by rwa [e])
  rw [h1]; push_cast; ring

end Fredholm.SmLoop

namespace Fredholm

/-! ### Periodic orbits -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P : PeriodicOrbit E Q} {φ : SpecialCoord J J₀}

/-- **The loop at the end**: `S_φ(t + θ/k)`, `S_φ(t) = -k J₀ B(kt)`, twisted by `β`. -/
def twOrbit (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (θ : ℝ) {β : UnitaryLoop J₀} (h : β.IsSmooth) : SmLoop F :=
  ((orbitSmLoop hP hφ).phase (θ / P.k)).twist h

variable (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (θ : ℝ) {β : UnitaryLoop J₀} (h : β.IsSmooth)

theorem spec_twOrbit : specSet (asymOp J₀ (twOrbit hP hφ θ h).1) = specSet (SFT.asymOp φ P) := by
  rw [twOrbit, SmLoop.spec_twist, SmLoop.spec_phase, ← asymOp_skewLoop]; rfl

/-- **The index at the end**: `μ^φ(P) - 2 μ_M(β)`. -/
theorem exists_arc_twOrbit [T2Space Q] (hn : P.IsNondegenerate H) : ∃ Ψ : SpArc J₀, IsFundamental (jLoop J₀ (twOrbit hP hφ θ h).1) Ψ ∧
    cz Ψ = orbitIndex hP hφ hn - 2 * maslov (spLoop β) := by
  have h0 : (0 : ℝ) ∉ specSet (SFT.asymOp φ P) := (remark_18_20 hP hφ).1 hn
  have n1 : ((orbitSmLoop hP hφ).phase (θ / P.k)).Nd J₀ := by
    rw [SmLoop.Nd, SmLoop.spec_phase]; change (0 : ℝ) ∉ specSet (asymOp J₀ (skewLoop J₀ (asymLoop φ P))); rwa [asymOp_skewLoop]
  have n2 : (twOrbit hP hφ θ h).Nd J₀ := by rw [SmLoop.Nd, spec_twOrbit]; exact h0
  obtain ⟨Φ, hΦ⟩ := SmLoop.exists_arc n1
  obtain ⟨Ψ, hΨ⟩ := SmLoop.exists_arc n2
  have e : jLoop J₀ ((orbitSmLoop hP hφ).phase (θ / P.k)).1 = shiftArcLoop P.k (φ.B P.minPeriod) (-θ) := ContinuousMap.ext fun x => by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    have h1 : jLoop J₀ ((orbitSmLoop hP hφ).phase (θ / P.k)).1 (t : S¹) = jLoop J₀ (skewLoop J₀ (asymLoop φ P)) ((t + θ / P.k : ℝ) : S¹) := rfl
    refine h1.trans ?_
    rw [jLoop_skewLoop, asymLoop, coverLoop_coe]
    refine Eq.trans ?_ (shiftArcLoop_coe _ _ _ _).symm
    rw [mul_add, mul_div_cancel₀ _ P.k_pos.ne', sub_neg_eq_add]
  have h2 : orbitIndex hP hφ hn = cz Φ := cz_shift (φ.B_symm (hφ.solves hP)) P.k (-θ) (orbitArc_spec hP hφ hn) (e ▸ hΦ)
  exact ⟨Ψ, hΨ, by rw [h2]; exact SmLoop.cz_twist _ h hΦ hΨ⟩

end Fredholm

end SFT
