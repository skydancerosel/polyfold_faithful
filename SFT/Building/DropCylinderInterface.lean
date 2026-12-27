import SFT.Building.DropCylinderAngle
import SFT.Building.DropCylinder
import SFT.Orbit.GluingDomain

/-!
# Removing trivial cylinders, 12: the parameters at an interface

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 7 and 8 (gluing of orbit pairs), Notes II, Definitions 3.12 and 3.17, Lemma 3.18.

At an interface with the parameter `r` a pair of punctures over an orbit of period `T` with the asymptotic constants `c` (positive puncture below the interface) and `c'` (negative puncture above it) is glued with the length `R`, `T R = φ(r) + c' - c`, `φ` the exponential profile, and
the twist `ϑ`. The gluing constant is `e^{-2π(R + iϑ)}`. If trivial cylinders between several interfaces are removed, the constants are multiplied.

* `IsChainPar r ρ`: `φ(ρ) = ∑ φ(r_i)`, and `ρ = 0` if one `r_i = 0`. `exists_isChainPar`, `IsChainPar.unique`, `IsChainPar.le`, `IsChainPar.tendsto`: it exists, is unique, `ρ ≤ r_i`, and `ρ → 0` if one `r_i → 0`. It depends on the interfaces only, not on the pair of punctures.
* **`prod_gluingConst`**: the product of the gluing constants is a gluing constant with the parameter `ρ`, for the sum of the differences `c'_i - c_i`.
* **`chain_gluingConst`**: for a chain, `T R = φ(ρ) + c'_{k+1} - c_1 + ∑ e_j`, `e_j` the difference of the two constants on the `j`-th cylinder.
* `DiscAt.DropPar.eq_gluingConst`: the same for the constants of the glued surface in `SFT/Building/DropCylinder.lean`.
* **`BuildingData.IsOrbitCyl.const_eq`**: `e_j = 0` for an orbit cylinder, for all discs at its two punctures.

The gluing constants are smooth in the parameters. `ρ` is a continuous function of the `r_i` only; it is not claimed that it is differentiable at `r = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ## 1. The parameter of a chain -/

section ChainPar

variable {ι : Type} [Fintype ι]

/-- **The parameter `ρ` of a chain of interfaces with the parameters `r_i`**: `φ(ρ) = ∑ φ(r_i)`, and `ρ = 0` if and only if one of the `r_i` is `0`. -/
structure IsChainPar (r : ι → ℝ) (ρ : ℝ) : Prop where
  nonneg : 0 ≤ ρ
  eq_zero_iff : ρ = 0 ↔ ∃ i, r i = 0
  profile : 0 < ρ → expProfile ρ = ∑ i, expProfile (r i)

variable {r : ι → ℝ} {ρ : ℝ}

theorem IsChainPar.pos (h : IsChainPar r ρ) (h0 : ∀ i, 0 ≤ r i) (hρ : 0 < ρ) (i : ι) : 0 < r i :=
  (h0 i).lt_of_ne fun e => hρ.ne' (h.eq_zero_iff.2 ⟨i, e.symm⟩)

theorem exists_isChainPar (h0 : ∀ i, 0 ≤ r i) (h1 : ∀ i, r i < 1) : ∃ ρ, IsChainPar r ρ := by
  by_cases h : ∃ i, r i = 0
  · exact ⟨0, le_rfl, iff_of_true rfl h, fun h => absurd h (lt_irrefl _)⟩
  · have hp : ∀ i, 0 < r i := fun i => (h0 i).lt_of_ne fun e => h ⟨i, e.symm⟩
    have hs : 0 ≤ ∑ i, expProfile (r i) := Finset.sum_nonneg fun i _ => (expProfile_pos (hp i) (h1 i)).le
    have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
    have hl : 0 < Real.log (Real.exp 1 + ∑ i, expProfile (r i)) := Real.log_pos (by linarith)
    refine ⟨(Real.log (Real.exp 1 + ∑ i, expProfile (r i)))⁻¹, (inv_pos.2 hl).le, iff_of_false (inv_pos.2 hl).ne' h, fun _ => ?_⟩
    rw [expProfile, inv_inv, Real.exp_log (by linarith)]; ring

theorem IsChainPar.unique {ρ' : ℝ} (h : IsChainPar r ρ) (h' : IsChainPar r ρ') : ρ = ρ' := by
  rcases h.nonneg.eq_or_lt with e | e
  · rw [← e, h'.eq_zero_iff.2 (h.eq_zero_iff.1 e.symm)]
  · have e' : 0 < ρ' := h'.nonneg.lt_of_ne fun e1 => e.ne' (h.eq_zero_iff.2 (h'.eq_zero_iff.1 e1.symm))
    exact injOn_expProfile e e' ((h.profile e).trans (h'.profile e').symm)

/-- `ρ ≤ r_i`. -/
theorem IsChainPar.le (h : IsChainPar r ρ) (h0 : ∀ i, 0 ≤ r i) (h1 : ∀ i, r i < 1) (i : ι) : ρ ≤ r i := by
  rcases h.nonneg.eq_or_lt with e | e
  · rw [← e]; exact h0 i
  · have hp := h.pos h0 e
    refine le_of_not_gt fun h2 => ?_
    have h3 := (expProfile_lt_iff e (hp i)).2 h2
    rw [h.profile e] at h3
    exact h3.not_ge (Finset.single_le_sum (fun j _ => (expProfile_pos (hp j) (h1 j)).le) (Finset.mem_univ i))

/-- If the parameter of one interface converges to `0`, then also the parameter of the chain. -/
theorem IsChainPar.tendsto {N : Type} {l : Filter N} {r : N → ι → ℝ} {ρ : N → ℝ} (h : ∀ n, IsChainPar (r n) (ρ n)) (h0 : ∀ n i, 0 ≤ r n i) (h1 : ∀ n i, r n i < 1) {i : ι} (hi : Tendsto (fun n => r n i) l (𝓝 0)) :
    Tendsto ρ l (𝓝 0) :=
  squeeze_zero (fun n => (h n).nonneg) (fun n => (h n).le (h0 n) (h1 n) i) hi

/-! ## 2. The gluing constants -/

theorem expPolar_add' (p q : ℝ × ℝ) : expPolar (p + q) = expPolar p * expPolar q := by
  rw [expPolar, expPolar, expPolar, ← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem expPolar_sum (p : ι → ℝ × ℝ) : expPolar (∑ i, p i) = ∏ i, expPolar (p i) := by
  classical
  have key : ∀ s : Finset ι, expPolar (∑ i ∈ s, p i) = ∏ i ∈ s, expPolar (p i) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [expPolar]
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, expPolar_add', ih]
  exact key _

/-- Every number `≠ 0` in polar form. -/
theorem expPolar_log_inv {Λ : ℂ} (h : Λ ≠ 0) : expPolar (Real.log ‖Λ‖ / (2 * Real.pi), Complex.arg Λ / (2 * Real.pi)) = Λ⁻¹ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : Complex.exp ((Real.log ‖Λ‖ : ℂ) + Complex.arg Λ * Complex.I) = Λ := Complex.exp_log h
  rw [← h1, ← Complex.exp_neg, h1, expPolar]
  congr 1
  push_cast
  field_simp

variable {T : ℝ}

/-- **The gluing constant of `ρ_T(r, c) e^{-2πiϑ}`** is `e^{-2π(R + iϑ)}`, `T R = φ(r) + c`. -/
theorem gluingConst_orbitGluing (hT : 0 < T) {r c : ℝ} (hr : 0 < r) (h : (r, c) ∈ rhoDomain T) (ϑ : ℝ) : gluingConst (orbitGluing T r c ϑ) = expPolar ((expProfile r + c) / T, ϑ) := by
  obtain ⟨n, hn⟩ := glTwist_orbitGluing hr h ϑ
  have h1 : orbitGluing T r c ϑ ≠ 0 := fun e => hr.ne' ((orbitGluing_eq_zero_iff h ϑ).1 e)
  rw [gluingConst_eq h1, hn, expPolar_add_int, ← mul_glLength_orbitGluing hT hr h ϑ, mul_div_cancel_left₀ _ hT.ne']

/-- For `|Λ| ≥ 1` the parameters of the chain lie in the domain. -/
theorem IsChainPar.mem_rhoDomain [Nonempty ι] (hT : 0 < T) {c : ι → ℝ} (hr : ∀ i, (r i, c i) ∈ lengthDomain T) (h : IsChainPar r ρ) {Λ : ℂ} (hΛ : 1 ≤ ‖Λ‖) :
    (ρ, ∑ i, c i + T * Real.log ‖Λ‖ / (2 * Real.pi)) ∈ rhoDomain T := by
  rcases h.nonneg.eq_or_lt with e | e
  · rw [← e]; exact zero_mem_rhoDomain hT _
  · have hp := h.pos (fun i => (hr i).1) e
    refine mem_rhoDomain_of_nonneg hT e ?_
    have h1 : 0 ≤ ∑ i, (expProfile (r i) + c i) := Finset.sum_nonneg fun i _ => (expProfile_add_pos hT (hp i) (hr i)).le
    have h2 : 0 ≤ T * Real.log ‖Λ‖ / (2 * Real.pi) := div_nonneg (mul_nonneg hT.le (Real.log_nonneg hΛ)) (by positivity)
    rw [Finset.sum_add_distrib] at h1
    rw [h.profile e]; linarith

/-- **The product of the gluing constants of several interfaces**, divided by a number `Λ ≠ 0`, is the gluing constant with the parameter `ρ` of the chain, the sum of the differences of the asymptotic constants, and the sum of the twists. `Λ` stands for the change of the discs on the
cylinders between. -/
theorem prod_gluingConst (hT : 0 < T) {c ϑ : ι → ℝ} (hr : ∀ i, (r i, c i) ∈ rhoDomain T) (h0 : ∀ i, 0 ≤ r i) (h : IsChainPar r ρ) {Λ : ℂ} (hΛ : Λ ≠ 0) (hd : (ρ, ∑ i, c i + T * Real.log ‖Λ‖ / (2 * Real.pi)) ∈ rhoDomain T) :
    (∏ i, gluingConst (orbitGluing T (r i) (c i) (ϑ i))) / Λ = gluingConst (orbitGluing T ρ (∑ i, c i + T * Real.log ‖Λ‖ / (2 * Real.pi)) (∑ i, ϑ i + Complex.arg Λ / (2 * Real.pi))) := by
  rcases h.nonneg.eq_or_lt with e | e
  · obtain ⟨i, hi⟩ := h.eq_zero_iff.1 e.symm
    rw [← e, orbitGluing_zero, gluingConst_zero, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, orbitGluing_zero, gluingConst_zero]), zero_div]
  · have hp := h.pos h0 e
    rw [gluingConst_orbitGluing hT e hd, Finset.prod_congr rfl fun i _ => gluingConst_orbitGluing hT (hp i) (hr i) (ϑ i), ← expPolar_sum, div_eq_mul_inv, ← expPolar_log_inv hΛ, ← expPolar_add', h.profile e]
    congr 1
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.fst_sum]
      simp only
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      field_simp
      ring
    · rw [Prod.snd_add, Prod.snd_sum]

end ChainPar

/-! ## 3. Chains -/

/-- The sum of the differences over the interfaces is the difference over the ends and the differences on the cylinders between. -/
theorem sum_sub_chain (k : ℕ) (c c' : Fin (k + 1) → ℝ) : ∑ i, (c' i - c i) = c' (Fin.last k) - c 0 + ∑ j : Fin k, (c' j.castSucc - c j.succ) := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Fin.sum_univ_castSucc c', Fin.sum_univ_succ c]; ring

/-- **A chain of `k` trivial cylinders between `k + 1` interfaces** with the parameters `(r_i, (c_i, c'_i, m_i, ϑ_i))`. `Λ_j` is the factor of the discs on the `j`-th cylinder, `ψ_j ψ'_j = Λ_j` in place of `w · 1/w = 1`. The product of the gluing constants, divided by the `Λ_j`, is the gluing constant with
the parameters `(ρ, (c_0, c'_k + ∑ e_j, m, ∑ ϑ_i + ∑ arg Λ_j / 2π))`, `e_j = c'_j - c_{j+1} + T log |Λ_j| / 2π`: the difference of the two constants on the `j`-th cylinder, in the coordinates `w`, `1/w`. -/
theorem chain_gluingConst {T : ℝ} (hT : 0 < T) {k : ℕ} {r : Fin (k + 1) → ℝ} {P : Fin (k + 1) → W4} (hr : ∀ i, (r i, (P i).2.1 - (P i).1) ∈ lengthDomain T) {ρ : ℝ} (h : IsChainPar r ρ) {Λ : Fin k → ℂ} (hΛ : ∀ j, 1 ≤ ‖Λ j‖) (m : ℝ) :
    (∏ i, gluingConst (parGl T (r i, P i))) / ∏ j, Λ j = gluingConst (parGl T (ρ, ((P 0).1, (P (Fin.last k)).2.1 + ∑ j : Fin k, ((P j.castSucc).2.1 - (P j.succ).1 + T * Real.log ‖Λ j‖ / (2 * Real.pi)), m,
      ∑ i, (P i).2.2.2 + Complex.arg (∏ j, Λ j) / (2 * Real.pi)))) := by
  have h0 : ∀ j, Λ j ≠ 0 := fun j e => by have := hΛ j; rw [e, norm_zero] at this; linarith
  have h1 : 1 ≤ ‖∏ j, Λ j‖ := by rw [norm_prod]; simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin k => (1 : ℝ)) (fun _ _ => zero_le_one) fun j _ => hΛ j
  have h2 : Real.log ‖∏ j, Λ j‖ = ∑ j, Real.log ‖Λ j‖ := by rw [norm_prod, Real.log_prod fun j _ => (norm_ne_zero_iff.2 (h0 j))]
  have h3 := prod_gluingConst hT (c := fun i => (P i).2.1 - (P i).1) (ϑ := fun i => (P i).2.2.2) (fun i => lengthDomain_subset_rhoDomain hT (hr i)) (fun i => (hr i).1) h (Finset.prod_ne_zero_iff.2 fun j _ => h0 j) (h.mem_rhoDomain hT hr h1)
  refine h3.trans ?_
  unfold parGl
  congr 2
  simp only
  rw [sum_sub_chain k (fun i => (P i).1) fun i => (P i).2.1, h2, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
  ring

/-- **The constants of a surface which is glued with a chain of spheres**: with the discs `2ζ`, `2/ζ` of `SFT/Building/DropCylinder.lean`, `Λ_j = 4`. -/
theorem DiscAt.DropPar.eq_gluingConst {L : Type} {D : DiscAt L} {k : ℕ} {c : PlumbingPar (D.chain k).β.X} {c₀ : PlumbingPar D.β.X} (h : D.DropPar k c c₀) {y : nodalPts D.β.X} (hy : D.AtPair y) {T : ℝ} (hT : 0 < T) {r : Fin (k + 1) → ℝ} {P : Fin (k + 1) → W4}
    (hr : ∀ i, (r i, (P i).2.1 - (P i).1) ∈ lengthDomain T) (hc : (D.nodes k y).map c.at' = List.ofFn fun i => gluingConst (parGl T (r i, P i))) {ρ : ℝ} (hρ : IsChainPar r ρ) (m : ℝ) :
    c₀.at' y = gluingConst (parGl T (ρ, ((P 0).1, (P (Fin.last k)).2.1 + ∑ j : Fin k, ((P j.castSucc).2.1 - (P j.succ).1 + T * Real.log 4 / (2 * Real.pi)), m, ∑ i, (P i).2.2.2))) := by
  have h1 := chain_gluingConst hT hr hρ (Λ := fun _ : Fin k => 4) (fun _ => by norm_num) m
  have h2 : (∏ _j : Fin k, (4 : ℂ)) = 4 ^ k := by simp
  have h3 : Complex.arg ((4 : ℂ) ^ k) = 0 := by
    rw [show ((4 : ℂ) ^ k) = (((4 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.arg_ofReal_of_nonneg (by positivity)
  rw [h.eq_prod hy, hc, List.prod_ofFn, ← h2, h1, h2, h3, zero_div, add_zero, show ‖(4 : ℂ)‖ = 4 by norm_num]

/-! ## 4. The constants of an orbit cylinder -/

section OrbitCyl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {X : NodedSurface}
  {B : BuildingData H X} {z z' : X.S} {φ φ' χ χ' ψ ψ' : OpenPartialHomeomorph X.S ℂ}

/-- **The factor `Λ` of two discs `ψ`, `ψ'`** at the punctures of a cylinder with the coordinates `φ`, `φ' = 1/φ`: `ψ ψ' = Λ` in first order. -/
def NodedSurface.cylFactor (φ φ' ψ ψ' : OpenPartialHomeomorph X.S ℂ) : ℂ := (deriv (fun w => φ (ψ.symm w)) 0 * deriv (fun w => φ' (ψ'.symm w)) 0)⁻¹

/-- `Λ` depends on the discs only. -/
theorem NodedSurface.IsCylCoord.cylFactor_eq (h : X.IsCylCoord z z' φ φ') (h' : X.IsCylCoord z z' χ χ') (hψ : X.IsHolChart ψ z) (hψ' : X.IsHolChart ψ' z') : NodedSurface.cylFactor φ φ' ψ ψ' = NodedSurface.cylFactor χ χ' ψ ψ' := by
  obtain ⟨μ, hμ, h1, h2⟩ := h.change h'
  obtain ⟨v, hv⟩ := hψ.dφ_surjective 1
  obtain ⟨w, hw⟩ := hψ'.dφ_surjective 1
  have a1 := h.pos.dφ_change hψ v
  have a2 := h'.pos.dφ_change hψ v
  have b1 := h.neg.dφ_change hψ' w
  have b2 := h'.neg.dφ_change hψ' w
  rw [hv, mul_one] at a1 a2
  rw [hw, mul_one] at b1 b2
  rw [NodedSurface.cylFactor, NodedSurface.cylFactor, ← a1, ← a2, ← b1, ← b2, h1, h2]
  congr 1
  field_simp

/-- **The two asymptotic constants of an orbit cylinder agree**, up to the factor of the discs: `c₋ - c₊ + T log |Λ| / 2π = 0` for all discs `ψ`, `ψ'` at the positive and the negative puncture. So the numbers `e_j` in `chain_gluingConst` are `0` for orbit cylinders. -/
theorem BuildingData.IsOrbitCyl.const_eq [T2Space Q] (h : B.IsOrbitCyl z z') (hc : X.IsCylCoord z z' φ φ') (hψ : X.IsHolChart ψ z) (hψ' : X.IsHolChart ψ' z') {k k' : ℕ} (hk : 3 ≤ k) (hk' : 3 ≤ k') {δ δ' : ℝ} {P P' : PeriodicOrbit E Q} {c₁ c₂ : ℝ} {γ₁ γ₂ : EmbeddedLoop E Q}
    (hγ₁ : γ₁ ∈ P.reps) (hγ₂ : γ₂ ∈ P'.reps) (h₁ : X.EndRep k δ 1 P B.a B.u ψ c₁ γ₁) (h₂ : X.EndRep k' δ' (-1) P' B.a B.u ψ' c₂ γ₂) :
    P = P' ∧ c₂ - c₁ + P.T * Real.log ‖NodedSurface.cylFactor φ φ' ψ ψ'‖ / (2 * Real.pi) = 0 := by
  obtain ⟨φ₀, φ₀', hc₀, P₀, -, γ, hγ, c, h1⟩ := h
  have h0 : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℝ × ℝ → V}, (∀ p, F p = 0) → P1WiEnd 3 1 F := fun {V _ _ F} hF =>
    P1WiEnd.congr (EndClass.const zero_le_one (0 : V)) (s₁ := 0) fun p _ => by rw [hF, sub_zero]
  have r1 : X.EndRep 3 1 1 P₀.1 B.a B.u φ₀ c γ := ⟨h0 fun p => by rw [(h1 p).1]; ring, fun f _ => h0 fun p => by rw [(h1 p).2, one_mul, sub_self]⟩
  have r2 : X.EndRep 3 1 (-1) P₀.1 B.a B.u φ₀' c γ := ⟨h0 fun p => by rw [hc₀.polar_neg, (h1 _).1, Prod.fst_neg]; ring, fun f _ => h0 fun p => by
    rw [hc₀.polar_neg, (h1 _).2, Prod.snd_neg, show (P₀.1.k : ℝ) * -p.2 = -1 * P₀.1.k * p.2 by ring, sub_self]⟩
  have hp : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨x, hx, s1⟩ := r1.change (Or.inl rfl) (by norm_num) zero_le_one hp hc₀.pos hψ
  obtain ⟨y, hy, s2⟩ := r2.change (Or.inr rfl) (by norm_num) zero_le_one hp hc₀.neg hψ'
  obtain ⟨-, rfl, e1, -⟩ := h₁.unique hk le_rfl (Or.inl rfl) (Or.inl rfl) hγ₁ (loopRot_mem hγ _) s1
  obtain ⟨-, rfl, e2, -⟩ := h₂.unique hk' le_rfl (Or.inr rfl) (Or.inr rfl) hγ₂ (loopRot_mem hγ _) s2
  refine ⟨rfl, ?_⟩
  have h3 : ‖NodedSurface.cylFactor φ φ' ψ ψ'‖ = Real.exp (2 * Real.pi * (x.re + y.re)) := by
    rw [hc.cylFactor_eq hc₀ hψ hψ', NodedSurface.cylFactor, hx, hy, ← Complex.exp_add, ← Complex.exp_neg, Complex.norm_exp]
    congr 1
    simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.neg_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h3, Real.log_exp, e1, e2]
  have := Real.pi_pos
  field_simp
  ring

end OrbitCyl

end SFT
