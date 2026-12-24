import GWMemoir.General.ConstantIntegralEvaluation
import GWMemoir.General.ConstantTransversalPosition

/-!
# The Gromov–Witten map of the class `0` in genus `0` with three marked points

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), §1.4, Theorem 1.12, pp. 9–10.

Let `(Q, ω)` be a closed symplectic manifold and `Ψ` the Gromov–Witten map of Theorem 1.12 for the class `0`, genus `0` and three marked points.
The solution set of `∂̄_J` is the space of constant maps `[S², e₀, e₁, e₂, q]`, `q ∈ Q`; the section `∂̄_J` is transversal to the zero section, so
that the multisection `λ = 0` is admitted, and the canonical orientation of the solution set, the complex orientation of the kernels, corresponds
under `ev₁` to the orientation of `Q` by a compatible `J`, which is the orientation by `ω`.

## Main results

* **`isGromovWittenIndex_constant`**: the index is `dim_ℝ Q`;
* **`IsGromovWittenMap.constant_eq_integral`**: `Ψ([α₁], [α₂], [α₃])([1]) = ∫_Q α₁ ∧ α₂ ∧ α₃`, where `Q` has the orientation by `ω`
  (`symplecticIntegral`);
* **`IsGromovWittenMap.constant_power_pos`**: `Ψ([1], [1], [ω^d])([1]) = ∫_Q ω^d > 0` for `2d = dim_ℝ Q`;
* **`IsGromovWittenMap.constant_ne_zero`**: `Ψ ≠ 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module CategoryTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.MPolyfold
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
  Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain LiftedChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q]

/-- **The index is `dim_ℝ Q`** for the class `0`, genus `0` and three marked points: `2 c₁(0) + (dim_ℝ Q - 6) + 6 = dim_ℝ Q`. -/
theorem isGromovWittenIndex_constant (om : SymplecticForm E Q) : IsGromovWittenIndex om 3 0 0 (finrank ℝ E) := fun J _ => by
  unfold IsExpectedIndex chernNumber
  simp only [LinearMap.zero_apply, Int.cast_natCast, Int.cast_zero, Nat.cast_ofNat]
  ring

/-- `1 ∧ 1 ∧ τ = τ`. -/
theorem smoothWedge_one_one {n : ℕ} (h : 0 + 0 + n = n) (τ : smoothForms 𝓘(ℝ, E) Q n) :
    (h ▸ smoothWedge (smoothWedge (smoothOne (E := E) (Q := Q)) smoothOne) τ : smoothForms 𝓘(ℝ, E) Q n) = τ := by
  have hc : ∀ {a b : ℕ} (e : a = b) (σ : smoothForms 𝓘(ℝ, E) Q a) (q : Q) (v : Fin b → E),
      valueAt (e ▸ σ : smoothForms 𝓘(ℝ, E) Q b).1 q v = valueAt σ.1 q (v ∘ finCongr e) := by
    rintro a _ rfl σ q v; rfl
  refine Subtype.ext (funext fun q => ContinuousAlternatingMap.ext fun v => ?_)
  refine (hc h _ q v).trans ?_
  have h2 : altWedge (altOne (M := E)) altOne = (altOne : E [⋀^Fin (0 + 0)]→ₗ[ℝ] ℝ) := altWedge_altOne _
  have h1 := congrArg (fun a => a v) (altWedge_altOne_left (valueAt τ.1 q).toAlternatingMap)
  change altWedge (altWedge altOne altOne) (valueAt τ.1 q).toAlternatingMap (v ∘ finCongr h) = _
  rw [h2]; exact h1

/-- `α₁ ∧ α₂ ∧ α₃ = τ` if `α₁ = α₂ = 1` and `α₃ = τ`. -/
theorem tripleWedge_one_one {n : ℕ} {a : Fin 3 → ℕ} (ha : ∑ i, a i = n) (α : ∀ i, smoothForms 𝓘(ℝ, E) Q (a i)) (h0 : a 0 = 0) (h1 : a 1 = 0) (h2 : a 2 = n)
    (τ : smoothForms 𝓘(ℝ, E) Q n) (e0 : h0 ▸ α 0 = smoothOne (E := E) (Q := Q)) (e1 : h1 ▸ α 1 = smoothOne (E := E) (Q := Q)) (e2 : h2 ▸ α 2 = τ) :
    tripleWedge ha α = τ := by
  unfold tripleWedge
  have key : ∀ {a0 a1 a2 : ℕ} (h0 : a0 = 0) (h1 : a1 = 0) (h2 : a2 = n) (x : smoothForms 𝓘(ℝ, E) Q a0) (y : smoothForms 𝓘(ℝ, E) Q a1) (z : smoothForms 𝓘(ℝ, E) Q a2)
      (h : a0 + a1 + a2 = n), h0 ▸ x = smoothOne (E := E) (Q := Q) → h1 ▸ y = smoothOne (E := E) (Q := Q) → h2 ▸ z = τ →
      (h ▸ smoothWedge (smoothWedge x y) z : smoothForms 𝓘(ℝ, E) Q n) = τ := by
    rintro _ _ _ rfl rfl rfl x y z h rfl rfl rfl
    exact smoothWedge_one_one h _
  exact key h0 h1 h2 _ _ _ _ e0 e1 e2

/-- The form `1` is closed. -/
theorem smoothOne_mem_closedForms : smoothOne ∈ closedForms 𝓘(ℝ, E) Q 0 := by
  refine LinearMap.mem_ker.2 (Subtype.ext (funext fun q => ?_))
  have e : ManifoldForm.chartForm 𝓘(ℝ, E) (chartAt E q) (smoothOne (E := E) (Q := Q)).1 =
      fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 := by
    funext y; ext v; rfl
  have h0 : ∀ (s : Set E) (x : E), extDerivWithin (fun _ : E => (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 : E [⋀^Fin 0]→L[ℝ] ℝ)) s x = 0 :=
    fun s x => by
      ext v
      simp [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine (ManifoldForm.extDeriv_apply _ q).trans ?_
  rw [e]
  exact h0 _ _

variable [Nontrivial E] {om : SymplecticForm E Q} {δ : ℕ → ℝ} {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} {hmono : StrictMono δ}
  {hlt : ∀ n, δ n < 2 * Real.pi} {h3 : 3 ≤ 2 * (0 : ℤ) + (3 : ℕ)}
  {Ψ : MultilinearMap ℝ (fun _ : Fin 3 => TotalDeRham 𝓘(ℝ, E) Q) (TotalScCohomology (moduliBarClass .logarithmic 0 3) →ₗ[ℝ] ℝ)}

set_option maxHeartbeats 3200000 in -- the section and its orientation are unfolded
/-- **The Gromov–Witten map of the class `0` in genus `0` with three marked points**: for the map `Ψ` of Theorem 1.12 and closed forms `α₁`, `α₂`,
`α₃` on `Q` with `deg α₁ + deg α₂ + deg α₃ = dim_ℝ Q`

`Ψ([α₁], [α₂], [α₃])([1]) = ∫_Q α₁ ∧ α₂ ∧ α₃`,

where `Q` has the orientation by `ω`, which is the orientation by every compatible almost complex structure. -/
theorem IsGromovWittenMap.constant_eq_integral (h : IsGromovWittenMap (om := om) h0 h1 hmono hlt 0 h3 0 Ψ) {d : ℕ} (hd : 2 * d = finrank ℝ E)
    {a : Fin 3 → ℕ} (ha : ∑ i, a i = 2 * d) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (a i)) :
    Ψ (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (a i) (α i)) (oneClass _) = symplecticIntegral om hd (tripleWedge ha fun i => (α i).1) := by
  obtain ⟨J, hJ⟩ := exists_isCompatible om
  obtain ⟨κ, -, A, hcov, hest, hA⟩ := exists_gwChoices (m := 3) (h0 := h0) (hmono := hmono) (hlt := hlt) hJ
  have hpos : 0 < finrank ℝ E := finrank_pos
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨M, hΛ, hc, hP⟩ := exists_canonicalPerturbation_zero hJ h0 h1 hmono hlt rfl rfl (gwPolyfoldData h0 hmono hlt) A hcov hest hA (k := 2 * e + 1) hd.symm
  have hexp : IsExpectedIndex 3 J 0 0 ((2 * e + 1 + 1 : ℕ) : ℤ) := by
    have h := isGromovWittenIndex_constant om J hJ
    rwa [← hd] at h
  have key := (h.integral J hJ κ A hcov hest hA (2 * e + 1) hexp).integral_eq_all _ hP a α 0 (closedOne _)
  refine key.symm.trans ?_
  refine integral_constant_of_orientation hJ h0 h1 hmono hlt h3 (gwPolyfoldData h0 hmono hlt) A hcov hest hA hd M hΛ hc ?_ ha α
  intro x K i y hy v hv
  refine (isPos_orTangent_zero hJ h0 h1 hmono hlt rfl rfl (gwPolyfoldData h0 hmono hlt) A hcov hest hA K hy 0 v).trans ?_
  refine Iff.trans ?_ (isPositiveBasis_symplecticOrientation_iff hJ _ (almostComplex_sq J _) hd _).symm
  exact ⟨fun h => h.2.2, fun h => ⟨hv, hd, h⟩⟩

/-- `Ψ([1], [1], [τ])([1]) = ∫_Q τ` for a form `τ` of top degree. -/
theorem IsGromovWittenMap.constant_one_one (h : IsGromovWittenMap (om := om) h0 h1 hmono hlt 0 h3 0 Ψ) {d : ℕ} (hd : 2 * d = finrank ℝ E)
    (τ : closedForms 𝓘(ℝ, E) Q (2 * d)) :
    Ψ ![totalDeRhamClass 𝓘(ℝ, E) Q 0 ⟨smoothOne, smoothOne_mem_closedForms⟩, totalDeRhamClass 𝓘(ℝ, E) Q 0 ⟨smoothOne, smoothOne_mem_closedForms⟩,
      totalDeRhamClass 𝓘(ℝ, E) Q (2 * d) τ] (oneClass _) = symplecticIntegral om hd τ.1 := by
  let a : Fin 3 → ℕ := ![0, 0, 2 * d]
  let α : ∀ i, closedForms 𝓘(ℝ, E) Q (a i) := Fin.cons (α := fun i => closedForms 𝓘(ℝ, E) Q (a i)) ⟨smoothOne, smoothOne_mem_closedForms⟩
    (Fin.cons (α := fun i : Fin 2 => closedForms 𝓘(ℝ, E) Q (a i.succ)) ⟨smoothOne, smoothOne_mem_closedForms⟩
      (Fin.cons (α := fun i : Fin 1 => closedForms 𝓘(ℝ, E) Q (a i.succ.succ)) τ fun i => i.elim0))
  have ha : ∑ i, a i = 2 * d := by simp [a, Fin.sum_univ_three]
  have h2 := h.constant_eq_integral hd ha α
  rw [tripleWedge_one_one ha (fun i => (α i).1) rfl rfl rfl τ.1 rfl rfl rfl] at h2
  rw [← h2]
  congr 2
  funext i
  fin_cases i <;> rfl

/-- **`Ψ([1], [1], [ω^d])([1]) = ∫_Q ω^d > 0`** for `2d = dim_ℝ Q`, `Q` not empty. -/
theorem IsGromovWittenMap.constant_power_pos [Nonempty Q] (h : IsGromovWittenMap (om := om) h0 h1 hmono hlt 0 h3 0 Ψ) {d : ℕ}
    (hd : 2 * d = finrank ℝ E) :
    0 < Ψ ![totalDeRhamClass 𝓘(ℝ, E) Q 0 ⟨smoothOne, smoothOne_mem_closedForms⟩, totalDeRhamClass 𝓘(ℝ, E) Q 0 ⟨smoothOne, smoothOne_mem_closedForms⟩,
      totalDeRhamClass 𝓘(ℝ, E) Q (2 * d) ⟨symplecticPower om d, mem_closedForms_of_top hd _⟩] (oneClass _) := by
  have hpos : 0 < finrank ℝ E := finrank_pos
  rw [h.constant_one_one hd]
  exact symplecticIntegral_power_pos om hd (by omega)

/-- **The Gromov–Witten map of the class `0` in genus `0` with three marked points is not `0`**, if `Q` is not empty. -/
theorem IsGromovWittenMap.constant_ne_zero [Nonempty Q] (h : IsGromovWittenMap (om := om) h0 h1 hmono hlt 0 h3 0 Ψ) : Ψ ≠ 0 := by
  obtain ⟨d, hd⟩ := exists_half_dim om
  rintro rfl
  exact lt_irrefl _ (h.constant_power_pos hd)

end GWMemoir.General
