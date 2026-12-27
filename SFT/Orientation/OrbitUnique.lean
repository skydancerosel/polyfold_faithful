import SFT.Orientation.EndCoord
import SFT.Orientation.MapOr

/-!
# The sign and the periodic orbit at a puncture are determined by the map

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.3 and §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.

* **`OrbitEndAt.unique`**: for a map `(a, u)` and a puncture, the sign and the periodic orbit do not depend on the holomorphic coordinate; the parametrizations of the orbit differ by `ε κ` times the angle between the coordinates.
* `OrbitEndAt.exists_angle`: if the parametrizations are the same, the angle is a multiple of `1 / κ`.
* `OrbitData.P_eq`, `OrbitData.ε_eq`: the same for all punctures; `OrbitData.Uses.exists_angle`: the angles between two systems of coordinates for which the parametrizations are the chosen ones.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} {x : X.S}
  {φ φ' : OpenPartialHomeomorph X.S ℂ} {ε ε' c c' : ℝ} {P P' : PeriodicOrbit E Q} {γ γ' : EmbeddedLoop E Q}

/-- **The sign and the periodic orbit at a puncture are determined by the map**; the parametrizations in the coordinates `φ`, `φ'` differ by `ε κ Im z`, `e^{-2πz}` the derivative of `φ ∘ φ'⁻¹`. -/
theorem OrbitEndAt.unique (h : OrbitEndAt W J a u x φ ε c P γ) (h' : OrbitEndAt W J a u x φ' ε' c' P' γ') :
    ε = ε' ∧ P = P' ∧ ∃ z : ℂ, deriv (fun w => φ (φ'.symm w)) 0 = Complex.exp (-2 * Real.pi * z) ∧ c' = c + ε * P.T * z.re ∧ γ' = loopRot γ ((ε * P.k * z.im : ℝ) : S¹) := by
  have h1 : X.EndRep 3 (W.w 0 x) ε P a u φ c γ := ⟨h.end_.a_cls 3 0, fun f hf => h.end_.u_cls f hf 3 0⟩
  have h2 : X.EndRep 3 (W.w 0 x) ε' P' a u φ' c' γ' := ⟨h'.end_.a_cls 3 0, fun f hf => h'.end_.u_cls f hf 3 0⟩
  obtain ⟨z, hz, h3⟩ := h1.change h.sign (by norm_num) (W.w_pos 0 x).le (W.lt 0 x) h.end_.hol h'.end_.hol
  obtain ⟨e1, e2, e3, e4⟩ := h3.unique le_rfl le_rfl h.sign h'.sign ((PeriodicOrbit.mem_reps_iff P h.mem).2 ⟨_, fun _ => rfl⟩) h'.mem h2
  exact ⟨e1, e2, z, hz, e3.symm, e4.symm⟩

/-- **If the parametrizations are the same, the angle between the coordinates is a multiple of `1 / κ`.** -/
theorem OrbitEndAt.exists_angle (h : OrbitEndAt W J a u x φ ε c P γ) (h' : OrbitEndAt W J a u x φ' ε' c' P' γ) : ∃ j : ℕ, Orientation.Angle φ φ' (j * (P.k : ℝ)⁻¹) := by
  obtain ⟨-, -, z, hz, -, e⟩ := h.unique h'
  have hk := P.k_pos
  have h1 : ((ε * P.k * z.im : ℝ) : S¹) = 0 := by
    have h2 := congrFun (congrArg Subtype.val e) 0
    have h3 : (0 : S¹) = 0 + ((ε * P.k * z.im : ℝ) : S¹) := γ.2.inj h2
    rwa [zero_add, eq_comm] at h3
  obtain ⟨N, hN⟩ := (AddCircle.coe_eq_zero_iff _).1 h1
  rw [zsmul_one] at hN
  obtain ⟨M, hM⟩ : ∃ M : ℤ, (M : ℝ) = P.k * z.im := by
    rcases h.sign with he | he
    · exact ⟨N, by rw [hN, he, one_mul]⟩
    · exact ⟨-N, by push_cast; rw [hN, he]; ring⟩
  have hk0 : (P.k : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.1 P.one_le)
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg M hk0)
  have h4 : (M : ℝ) = j + P.k * ((M / P.k : ℤ) : ℝ) := by
    have := Int.emod_add_mul_ediv M P.k
    rw [hj] at this
    exact_mod_cast this.symm
  have h5 : z.im = j * (P.k : ℝ)⁻¹ + ((M / P.k : ℤ) : ℝ) := by
    field_simp
    linarith
  refine ⟨j, Real.exp (-2 * Real.pi * z.re), Real.exp_pos _, ?_⟩
  rw [hz, Complex.ofReal_exp, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(M / P.k), ?_⟩
  conv_lhs => rw [← Complex.re_add_im z, h5]
  push_cast
  ring

namespace OrbitData

variable {𝒪 𝒪' : OrbitData W J a u}

/-- **The signs of the punctures are determined by the map.** -/
theorem ε_eq (𝒪 𝒪' : OrbitData W J a u) : 𝒪'.ε = 𝒪.ε := funext fun x => ((𝒪'.end_ x).unique (𝒪.end_ x)).1

/-- **The periodic orbits at the punctures are determined by the map.** -/
theorem P_eq (𝒪 𝒪' : OrbitData W J a u) : 𝒪'.P = 𝒪.P := funext fun x => ((𝒪'.end_ x).unique (𝒪.end_ x)).2.1

open SFT.Orientation in
/-- **The angles between two systems of coordinates** for which the parametrizations of the orbits are the chosen ones are multiples of `1 / κ_x`. -/
theorem Uses.exists_angle {d : WeightSelector J} {k m : ℕ} {𝔉 : OrbitFrames d k} (hU : 𝒪.Uses 𝔉 m) (hU' : 𝒪'.Uses 𝔉 m) : ∃ j : W.Γ → ℕ, ∀ x, Angle (𝒪.φ x) (𝒪'.φ x) (j x * ((𝒪.P x).k : ℝ)⁻¹) := by
  suffices h : ∀ x, ∃ j : ℕ, Angle (𝒪.φ x) (𝒪'.φ x) (j * ((𝒪.P x).k : ℝ)⁻¹) from ⟨fun x => (h x).choose, fun x => (h x).choose_spec⟩
  intro x
  have e : 𝒪'.γ x = 𝒪.γ x := by
    refine Subtype.ext ?_
    rw [← 𝒪'.hψ, ← 𝒪.hψ, hU'.ψ_eq, hU.ψ_eq]
    exact congrArg (fun P => (𝔉.ψ P).loop) (Subtype.ext (congrFun (P_eq 𝒪 𝒪') x))
  have h2 := 𝒪'.end_ x
  rw [e] at h2
  exact (𝒪.end_ x).exists_angle h2

end OrbitData

end SFT
