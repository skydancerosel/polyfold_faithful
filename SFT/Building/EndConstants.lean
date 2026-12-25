import SFT.Building.EndReading

/-!
# The constants at the punctures, and the tangent space of the space of maps

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Definitions 2.26, 2.28, 2.30, Theorem 11.3.

Near a building the maps have the parameters `n = (c, c', m, ϑ)` at every interface pair and `(c, m)` at every free puncture: at the lower point the constant of `a` is `c`
and the phase is `m`, at the upper point they are `c'` and `m + kϑ`. The linearized operator (`BuildingLinearized.lean`) has at every puncture the constants `(b, λ)`, with the
limit `(b, λ q'(t))`, where `q` is the loop to which the map converges.

* **`endConst`**: `(b, λ) = (c, ε · phase / k)` at every end, `ε` its sign: `b = c`, `λ = m / k` at the lower point and `b' = c'`, `λ' = -(m + kϑ) / k` at the upper point of
  an interface pair.
* **`hasDerivAt_stdMap`**: the derivative of the standard map `stdMap` in the parameters is `β(s) (b, λ q'(t))` at every end.
* **`endConstEquiv`**: `n ↦ (b, λ)` is a linear isomorphism from the parameters to the constants at all ends.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir Polyfold

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ}

/-- **The constants `(b, λ)` of the parameters `n` at the end `e`**: the change of the constant of `a`, and the shift along the orbit. -/
def endConst (n : NPar B) (e : PEnd B) : ℝ × ℝ := (e.cst n, e.sgn * e.phase n / covOf B e.pt)

/-- The lower point of an interface pair: `(c, m/k)`. -/
lemma endConst_lower (n : NPar B) (z : IfacePair B) : endConst n (.inl z) = ((n.1 z).1, (n.1 z).2.2.1 / covOf B z.1.1) := by
  simp [endConst, PEnd.cst, PEnd.sgn, PEnd.phase, PEnd.pt]

/-- The upper point of an interface pair: `(c', -(m + kϑ)/k)`. -/
lemma endConst_upper (n : NPar B) (z : IfacePair B) :
    endConst n (.inr (.inl z)) = ((n.1 z).2.1, -((n.1 z).2.2.1 + covOf B z.1.1 * (n.1 z).2.2.2) / covOf B z.1.2) := by
  simp [endConst, PEnd.cst, PEnd.sgn, PEnd.phase, PEnd.pt]

lemma covOf_ne_zero (z : (NodedSurface.sigma Y).S) : (covOf B z : ℝ) ≠ 0 := by
  have := one_le_covOf (B := B) z
  positivity

lemma _root_.SFT.PEnd.sgn_mul_self (e : PEnd B) : e.sgn * e.sgn = 1 := by
  rcases e.isEndSign with h | h <;> rw [h] <;> norm_num

lemma PEnd.cst_add (e : PEnd B) (n n' : NPar B) (τ : ℝ) : e.cst (n + τ • n') = e.cst n + τ * e.cst n' := by
  rcases e with z | z | z <;> simp [PEnd.cst]

lemma PEnd.phase_add (e : PEnd B) (n n' : NPar B) (τ : ℝ) : e.phase (n + τ • n') = e.phase n + τ * e.phase n' := by
  rcases e with z | z | z <;> (simp [PEnd.phase]; try ring)

/-- The derivative of `(ε T s + c, g(ε k t + m))` in `(c, m)`, for a smooth loop `g`: `(ċ, (ε ṁ / k) ∂_t g(ε k t + m))`. -/
theorem hasDerivAt_stdVal {ε T : ℝ} {k : ℕ} {g : AddCircle (1 : ℝ) → RN N} (hg : ContDiff ℝ ∞ fun t : ℝ => g (t : AddCircle (1 : ℝ))) (hε : ε * ε = 1) (hk : (k : ℝ) ≠ 0)
    (c m c' m' : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun τ => stdVal ε T k g (c + τ * c') (m + τ * m') p)
      (c', (ε * m' / k) • deriv (fun t : ℝ => g ((ε * k * t + m : ℝ) : AddCircle (1 : ℝ))) p.2) 0 := by
  have h1 := fun x : ℝ => (hg.differentiable (by simp) x).hasDerivAt
  have h2 : HasDerivAt (fun τ : ℝ => ε * T * p.1 + (c + τ * c')) c' 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const c').const_add c).const_add (ε * T * p.1)
  have h3 : HasDerivAt (fun τ : ℝ => ε * k * p.2 + (m + τ * m')) m' 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const m').const_add m).const_add (ε * k * p.2)
  have h4 := HasDerivAt.scomp (0 : ℝ) (h1 _) h3
  have h5 : HasDerivAt (fun t : ℝ => ε * k * t + m) (ε * k) p.2 := by
    simpa using ((hasDerivAt_id p.2).const_mul (ε * k)).add_const m
  have h6 := (HasDerivAt.scomp p.2 (h1 _) h5).deriv
  have h7 : deriv (fun t : ℝ => g ((ε * k * t + m : ℝ) : AddCircle (1 : ℝ))) p.2 = _ := h6
  rw [h7, smul_smul, show ε * m' / k * (ε * k) = m' by field_simp; rw [show ε ^ 2 = 1 by rw [sq]; exact hε, one_mul]]
  have h8 := h2.prodMk h4
  rw [zero_mul, add_zero] at h8
  exact h8

variable (𝔅 : BuildingDisks B) (L : BaseLoops B N)

/-- **The derivative of the standard map in the parameters**: at every end the field with the limit `(b, λ q'(t))`, `(b, λ) = endConst n'`, for the loop
`q(t) = γ(ε k t + phase)`. -/
theorem hasDerivAt_stdMap {δ₀ : OrbitsStar H → ℝ} {k : ℕ} (hB : B.IsBuilding k δ₀) (n n' : NPar B) (e : PEnd B) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    HasDerivAt (fun τ : ℝ => stdMap 𝔅 L (n + τ • n') ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) p))
      (Real.smoothTransition p.1 • ((endConst n' e).1, (endConst n' e).2 • deriv (fun t : ℝ => L.emb (L.γ e.pt ((e.sgn * covOf B e.pt * t + e.phase n : ℝ) : AddCircle (1 : ℝ)))) p.2)) 0 := by
  have h1 := (hasDerivAt_stdVal (T := perOf B e.pt) (L.contDiff hB e.pt_mem) e.sgn_mul_self (covOf_ne_zero (B := B) e.pt) (e.cst n) (e.phase n) (e.cst n') (e.phase n') p).const_smul (Real.smoothTransition p.1)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
  change stdMap 𝔅 L (n + τ • n') _ = Real.smoothTransition p.1 • stdVal _ _ _ _ _ _ p
  rw [stdMap_polar hB _ e hp, e.cst_add, e.phase_add]

/-- **The parameters and the constants at all ends are isomorphic.** -/
def endConstEquiv (hB : ∀ z : IfacePair B, covOf B z.1.2 = covOf B z.1.1) : NPar B ≃ₗ[ℝ] (PEnd B → ℝ × ℝ) where
  toFun := endConst
  map_add' n n' := funext fun e => by
    have h1 := e.cst_add n n' 1
    have h2 := e.phase_add n n' 1
    rw [one_smul, one_mul] at h1 h2
    exact Prod.ext h1 (by simp only [endConst, Pi.add_apply, Prod.snd_add, h2]; ring)
  map_smul' τ n := funext fun e => by
    have h1 := e.cst_add 0 n τ
    have h2 := e.phase_add 0 n τ
    have h3 : e.cst (0 : NPar B) = 0 := by rcases e with z | z | z <;> simp [PEnd.cst]
    have h4 : e.phase (0 : NPar B) = 0 := by rcases e with z | z | z <;> simp [PEnd.phase]
    rw [zero_add, h3, zero_add] at h1
    rw [zero_add, h4, zero_add] at h2
    exact Prod.ext h1 (by simp only [endConst, Pi.smul_apply, Prod.smul_snd, h2, smul_eq_mul, RingHom.id_apply]; ring)
  invFun w := (fun z => ((w (.inl z)).1, (w (.inr (.inl z))).1, covOf B z.1.1 * (w (.inl z)).2, -((w (.inr (.inl z))).2 + (w (.inl z)).2)),
    fun z => ((w (.inr (.inr z))).1, PEnd.sgn (.inr (.inr z)) * covOf B z.1 * (w (.inr (.inr z))).2))
  left_inv n := by
    refine Prod.ext (funext fun z => ?_) (funext fun z => ?_)
    · have h := covOf_ne_zero (B := B) z.1.1
      simp only [endConst_lower, endConst_upper, hB z]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
      · field_simp
      · field_simp; ring
    · have h := covOf_ne_zero (B := B) z.1
      have hs := PEnd.sgn_mul_self (B := B) (.inr (.inr z))
      refine Prod.ext rfl ?_
      simp only [endConst, PEnd.pt, PEnd.phase]
      calc _ = (PEnd.sgn (B := B) (.inr (.inr z)) * PEnd.sgn (B := B) (.inr (.inr z))) * (n.2 z).2 := by field_simp
        _ = _ := by rw [hs, one_mul]
  right_inv w := funext fun e => by
    rcases e with z | z | z
    · have h := covOf_ne_zero (B := B) z.1.1
      rw [endConst_lower]
      refine Prod.ext rfl ?_
      simp only; field_simp
    · have h := covOf_ne_zero (B := B) z.1.1
      rw [endConst_upper, hB z]
      refine Prod.ext rfl ?_
      simp only; field_simp; ring
    · have h := covOf_ne_zero (B := B) z.1
      have hs := PEnd.sgn_mul_self (B := B) (.inr (.inr z))
      refine Prod.ext rfl ?_
      simp only [endConst, PEnd.pt, PEnd.phase]
      calc _ = (PEnd.sgn (B := B) (.inr (.inr z)) * PEnd.sgn (B := B) (.inr (.inr z))) * (w (.inr (.inr z))).2 := by field_simp
        _ = _ := by rw [hs, one_mul]

/-- For a building the two orbits of an interface pair agree. -/
theorem BuildingData.IsBuilding.covOf_eq {δ₀ : OrbitsStar H → ℝ} {k : ℕ} (hB : B.IsBuilding k δ₀) (z : IfacePair B) : covOf B z.1.2 = covOf B z.1.1 := by
  rw [covOf, covOf, hB.orbit_iface _ _ z.2]

end SFT
