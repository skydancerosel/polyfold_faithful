import SFT.Building.PiecesNearHol

/-!
# Loops of a cylinder near the loop of an orbit or near a point

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.7 (the compactness part of the proof) and 10.2.3.

For a map `(a, u)` from a part of `ℝ × S¹` to `ℝ × Q`, read by `Φ : Q → V`:

* `LoopNearOrbit`: the loop at `s` is `C¹`-near the loop of a trivial cylinder over a periodic orbit with period at most `B`.
* `LoopNearPoint`: the loop at `s` is near a point, and the differential is small along it.
* `loopNearOrbit_trivial`, `loopNearPoint_const`: trivial cylinders and constant maps have these properties for every `ρ ≥ 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SFT.Orbit SFT.Fredholm SFT.Filler

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The loop at `s` is `C¹`-near the loop of a trivial cylinder** over an orbit with period at most `B`, for every representative of the orbit. -/
def LoopNearOrbit (H : StableHamiltonian E Q n) (Φ : Q → V) (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (B ρ s : ℝ) : Prop :=
  ∃ P : PeriodicOrbit E Q, IsReebOrbit H P ∧ P.T ≤ B ∧ ∃ b : Bool, ∀ γ ∈ P.reps, ∃ c : ℝ × ℝ, ∀ t,
    ‖((a (s, t), Φ (u (s, t))) : ℝ × V) - stdCyl b P Φ γ.1 c (s, t)‖ ≤ ρ ∧
      ‖fderiv ℝ (fun p => ((a p, Φ (u p)) : ℝ × V)) (s, t) - fderiv ℝ (stdCyl b P Φ γ.1 c) (s, t)‖ ≤ ρ

/-- **The loop at `s` is near a point**, and the differential of the map is small along it. -/
def LoopNearPoint (Φ : Q → V) (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (ρ s : ℝ) : Prop :=
  ∀ t, ‖((a (s, t), Φ (u (s, t))) : ℝ × V) - (a (s, 0), Φ (u (s, 0)))‖ ≤ ρ ∧ ‖fderiv ℝ (fun p => ((a p, Φ (u p)) : ℝ × V)) (s, t)‖ ≤ ρ

variable {H : StableHamiltonian E Q n} {Φ : Q → V}

/-- Trivial cylinders have the first property. -/
theorem loopNearOrbit_trivial {P : PeriodicOrbit E Q} (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (b : Bool) (a₀ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℝ) :
    LoopNearOrbit H Φ (fun p => sgn b * P.T * p.1 + a₀) (fun p => γ.1 ((sgn b * P.k * p.2 : ℝ) : S¹)) P.T ρ s := by
  refine ⟨P, hP, le_rfl, b, fun γ' hγ' => ?_⟩
  obtain ⟨c, hc⟩ := (P.mem_reps_iff hγ').1 hγ
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hk : sgn b * P.k ≠ 0 := mul_ne_zero (by cases b <;> simp [sgn]) P.k_pos.ne'
  have e : (fun p : ℝ × ℝ => ((sgn b * P.T * p.1 + a₀, Φ (γ.1 ((sgn b * P.k * p.2 : ℝ) : S¹))) : ℝ × V)) = stdCyl b P Φ γ'.1 (a₀, c / (sgn b * P.k)) := funext fun p => by
    refine Prod.ext rfl ?_
    change Φ (γ.1 _) = Φ (γ'.1 _)
    rw [hc, mul_add, mul_div_cancel₀ _ hk, AddCircle.coe_add]
  refine ⟨(a₀, c / (sgn b * P.k)), fun t => ⟨?_, ?_⟩⟩
  · have := congrFun e (s, t)
    simp only at this
    rw [this, sub_self, norm_zero]; exact hρ
  · rw [e, sub_self, norm_zero]; exact hρ

/-- Constant maps have the second property. -/
theorem loopNearPoint_const (a₀ : ℝ) (q : Q) {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℝ) : LoopNearPoint Φ (fun _ => a₀) (fun _ => q) ρ s := fun t => by
  refine ⟨?_, ?_⟩
  · rw [sub_self, norm_zero]; exact hρ
  · rw [fderiv_const_apply, norm_zero]; exact hρ

end SFT
