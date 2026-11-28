import GWMemoir.GlueProp423Comp

/-!
# The compactness property from a uniform estimate

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, bullet (3) of
Proposition 4.23 (p. 118) and the end of the proof of Proposition 5.5 (pp. 158–160), in the
abstract form used at the nodal parameter.

The proof of Proposition 5.5 ends with a decomposition `h_k = h_{0,k} + h_{1,k} + c_k` of the
solutions: `h_{0,k}` solves the equation with the right-hand side `y_k → 0` and tends to `0` in
`E_m`, `h_{1,k}` solves it with the bounded right-hand side `z_k ∈ F_{m+1}` and is bounded in
`E_{m+1}`, and `c_k` is a bounded constant.  Here this is done for a sequence of sc-operators
`T_j` with a common finite-dimensional space of constants `c(V)` in their kernels:

* `eq_cst_of_estimate`, `surjective_of_estimate`: an estimate `‖x‖ ≤ C (‖u x‖ + ‖ℓ x‖)` with
  `ℓ ∘ c = id` gives `ker u = c(V)`; if `u` is Fredholm of index `dim V`, it is onto.
* `exists_estimate_of_surjective`: conversely, a surjective `u` with `ker u = c(V)` satisfies
  such an estimate (the open mapping theorem for `(u, ℓ)`).
* **`exists_subseq_of_uniform_estimate`**: if every `T_j` is Fredholm of index `dim V` on the
  levels `m` and `m + 1`, kills the constants, and satisfies the estimate on both levels with a
  constant independent of `j`, then `T_j h_j = y_j + z_j` with `h_j` bounded in `E_m`,
  `y_j → 0` in `F_m` and `z_j` bounded in `F_{m+1}` gives a convergent subsequence of `h_j`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter

noncomputable section

namespace GWMemoir

open Polyfold

section Estimate

variable {X Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **An estimate modulo the constants identifies the kernel**: `u x = 0` gives `x = c(ℓ x)`. -/
theorem eq_cst_of_estimate {u : X →L[ℝ] Y} {c : V →L[ℝ] X} {ℓ : X →L[ℝ] V}
    (hc : ∀ v, u (c v) = 0) (hℓ : ∀ v, ℓ (c v) = v) {C : ℝ}
    (hC : ∀ x, ‖x‖ ≤ C * (‖u x‖ + ‖ℓ x‖)) {x : X} (hx : u x = 0) : x = c (ℓ x) := by
  have h := hC (x - c (ℓ x))
  rw [map_sub, map_sub, hx, hc, hℓ, sub_self, sub_self, norm_zero, norm_zero, add_zero, mul_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- **A Fredholm operator of index `dim V` with an estimate modulo `c(V) ⊂ ker u` is onto.** -/
theorem surjective_of_estimate {u : X →L[ℝ] Y} (hu : u.IsFredholm)
    (hind : fredholmIndex u = Module.finrank ℝ V) {c : V →L[ℝ] X} {ℓ : X →L[ℝ] V}
    (hc : ∀ v, u (c v) = 0) (hℓ : ∀ v, ℓ (c v) = v) {C : ℝ}
    (hC : ∀ x, ‖x‖ ≤ C * (‖u x‖ + ‖ℓ x‖)) : Surjective u := by
  have hinj : Injective (c : V →ₗ[ℝ] X) := fun v w hvw => by
    have := congrArg ℓ hvw
    simp only [ContinuousLinearMap.coe_coe, hℓ] at this
    exact this
  have hker : LinearMap.ker (u : X →ₗ[ℝ] Y) = LinearMap.range (c : V →ₗ[ℝ] X) := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    refine ⟨fun hx => ⟨ℓ x, (eq_cst_of_estimate hc hℓ hC hx).symm⟩, ?_⟩
    rintro ⟨v, rfl⟩
    exact hc v
  have hfin : Module.finrank ℝ (LinearMap.ker (u : X →ₗ[ℝ] Y)) = Module.finrank ℝ V := by
    rw [hker, LinearMap.finrank_range_of_inj hinj]
  have hcoker : Module.finrank ℝ (Y ⧸ LinearMap.range (u : X →ₗ[ℝ] Y)) = 0 := by
    have h := hind
    unfold fredholmIndex linIndex at h
    rw [hfin] at h
    omega
  have := (IsFredholm.hasFiniteIndex hu).finite_coker
  have hsub : Subsingleton (Y ⧸ LinearMap.range (u : X →ₗ[ℝ] Y)) :=
    Module.finrank_zero_iff.1 hcoker
  have htop : LinearMap.range (u : X →ₗ[ℝ] Y) = ⊤ := Submodule.Quotient.subsingleton_iff.1 hsub
  intro y
  obtain ⟨x, hx⟩ := LinearMap.range_eq_top.1 htop y
  exact ⟨x, hx⟩

/-- **The estimate modulo the constants for an onto operator with kernel `c(V)`**: `(u, ℓ)` is a
bijection `X → Y × V`, so its inverse is bounded. -/
theorem exists_estimate_of_surjective {u : X →L[ℝ] Y} (hu : Surjective u) {c : V →L[ℝ] X}
    {ℓ : X →L[ℝ] V} (hc : ∀ v, u (c v) = 0) (hℓ : ∀ v, ℓ (c v) = v)
    (hker : ∀ x, u x = 0 → ∃ v, x = c v) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖x‖ ≤ C * (‖u x‖ + ‖ℓ x‖) := by
  set Φ : X →L[ℝ] Y × V := u.prod ℓ with hΦ
  have hinj : LinearMap.ker (Φ : X →ₗ[ℝ] Y × V) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h1 : u x = 0 := congrArg Prod.fst hx
    have h2 : ℓ x = 0 := congrArg Prod.snd hx
    obtain ⟨v, rfl⟩ := hker x h1
    rw [hℓ] at h2
    rw [h2, map_zero]
  have hsurj : LinearMap.range (Φ : X →ₗ[ℝ] Y × V) = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨y, v⟩
    obtain ⟨x₀, hx₀⟩ := hu y
    refine ⟨x₀ + c (v - ℓ x₀), ?_⟩
    simp only [hΦ, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply, map_add, hc,
      hℓ, hx₀]
    ext <;> simp
  set e := ContinuousLinearEquiv.ofBijective Φ hinj hsurj
  refine ⟨‖(e.symm : Y × V →L[ℝ] X)‖, norm_nonneg _, fun x => ?_⟩
  have hx : x = e.symm (Φ x) := by
    change x = e.symm (e x)
    rw [ContinuousLinearEquiv.symm_apply_apply]
  calc ‖x‖ = ‖(e.symm : Y × V →L[ℝ] X) (Φ x)‖ := by
        rw [ContinuousLinearEquiv.coe_coe, ← hx]
    _ ≤ ‖(e.symm : Y × V →L[ℝ] X)‖ * ‖Φ x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖(e.symm : Y × V →L[ℝ] X)‖ * (‖u x‖ + ‖ℓ x‖) := by
        gcongr
        rw [hΦ, ContinuousLinearMap.prod_apply, Prod.norm_def]
        exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

end Estimate

section Uniform

variable {E F : ScBanach} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- A sequence tending to `0` is bounded. -/
lemma exists_bound_of_tendsto_zero {Z : Type*} [NormedAddCommGroup Z] {y : ℕ → Z}
    (hy : Tendsto y atTop (𝓝 0)) : ∃ M : ℝ, ∀ j, ‖y j‖ ≤ M := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto y hy)
  exact ⟨M, fun j => hM _ ⟨j, rfl⟩⟩

/-- **The compactness property from a uniform estimate** (the decomposition at the end of the
proof of Proposition 5.5).  The operators `T_j` are Fredholm of index `dim V` on the levels `m`,
`m + 1`, they vanish on the constants `c₀(V) ⊂ E_m`, `c₁(V) ⊂ E_{m+1}`, and
`‖x‖ ≤ C (‖T_j x‖ + ‖ℓ x‖)` on both levels with `C` independent of `j`.  Then
`T_j h_j = y_j + z_j` with `h_j` bounded in `E_m`, `y_j → 0` in `F_m` and `z_j` bounded in
`F_{m+1}` gives a convergent subsequence: `h_j = v_j + w_j + c₀(e_j)` with `T_j v_j = y_j`,
`v_j → 0`, `T_j w_j = z_j`, `w_j` bounded in `E_{m+1}`, and `e_j` bounded in `V`. -/
theorem exists_subseq_of_uniform_estimate (T : ℕ → ScOperator E F) {m : ℕ}
    (c₀ : V →L[ℝ] E m) (c₁ : V →L[ℝ] E (m + 1)) (hc : ∀ v, E.incl m (c₁ v) = c₀ v)
    (ℓ : E m →L[ℝ] V) (hℓ : ∀ v, ℓ (c₀ v) = v) (hT : ∀ j v, T j m (c₀ v) = 0)
    (hF0 : ∀ j, (T j m).IsFredholm ∧ fredholmIndex (T j m) = Module.finrank ℝ V)
    (hF1 : ∀ j, (T j (m + 1)).IsFredholm ∧ fredholmIndex (T j (m + 1)) = Module.finrank ℝ V)
    {C : ℝ} (hC0 : ∀ j (x : E m), ‖x‖ ≤ C * (‖T j m x‖ + ‖ℓ x‖))
    (hC1 : ∀ j (x : E (m + 1)), ‖x‖ ≤ C * (‖T j (m + 1) x‖ + ‖ℓ (E.incl m x)‖))
    {h : ℕ → E m} {y : ℕ → F m} {z : ℕ → F (m + 1)} (hhb : ∃ M : ℝ, ∀ j, ‖h j‖ ≤ M)
    (hTh : ∀ j, T j m (h j) = y j + F.incl m (z j)) (hy : Tendsto y atTop (𝓝 0))
    (hz : ∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) :
    ∃ (h₀ : E m) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 h₀) := by
  -- the constants on level `m + 1`
  set ℓ₁ : E (m + 1) →L[ℝ] V := ℓ.comp (E.incl m)
  have hℓ₁ : ∀ v, ℓ₁ (c₁ v) = v := fun v => by
    simp only [ℓ₁, ContinuousLinearMap.comp_apply, hc, hℓ]
  have hT₁ : ∀ j v, T j (m + 1) (c₁ v) = 0 := fun j v => by
    apply F.incl_injective m
    rw [T j |>.incl_comm, hc, hT, map_zero]
  have hs0 : ∀ j, Surjective (T j m) := fun j =>
    surjective_of_estimate (hF0 j).1 (hF0 j).2 (hT j) hℓ (hC0 j)
  have hs1 : ∀ j, Surjective (T j (m + 1)) := fun j =>
    surjective_of_estimate (hF1 j).1 (hF1 j).2 (hT₁ j) hℓ₁ (hC1 j)
  -- the part solving `y`
  choose v hv using fun j => hs0 j (y j)
  set v' : ℕ → E m := fun j => v j - c₀ (ℓ (v j))
  have hv'T : ∀ j, T j m (v' j) = y j := fun j => by simp only [v', map_sub, hT, hv, sub_zero]
  have hv'ℓ : ∀ j, ℓ (v' j) = 0 := fun j => by simp only [v', map_sub, hℓ, sub_self]
  have hv'b : ∀ j, ‖v' j‖ ≤ C * ‖y j‖ := fun j => by
    have := hC0 j (v' j); rwa [hv'T, hv'ℓ, norm_zero, add_zero] at this
  have hv'0 : Tendsto v' atTop (𝓝 0) :=
    squeeze_zero_norm hv'b ((hy.norm.const_mul C).trans (by simp))
  -- the part solving `z`
  choose w hw using fun j => hs1 j (z j)
  set w' : ℕ → E (m + 1) := fun j => w j - c₁ (ℓ₁ (w j))
  have hw'T : ∀ j, T j (m + 1) (w' j) = z j := fun j => by
    simp only [w', map_sub, hT₁, hw, sub_zero]
  have hw'ℓ : ∀ j, ℓ (E.incl m (w' j)) = 0 := fun j => by
    have : ℓ₁ (w' j) = 0 := by simp only [w', map_sub, hℓ₁, sub_self]
    exact this
  obtain ⟨Mz, hMz⟩ := hz
  have hw'b : ∀ j, ‖w' j‖ ≤ max C 0 * Mz := fun j => by
    have h1 := hC1 j (w' j)
    rw [hw'T, hw'ℓ, norm_zero, add_zero] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hMz j) (le_max_right C 0)))
  -- the rest is a constant
  set g : ℕ → E m := fun j => h j - v' j - E.incl m (w' j)
  have hgT : ∀ j, T j m (g j) = 0 := fun j => by
    simp only [g, map_sub, hTh, hv'T, ← (T j).incl_comm, hw'T]
    abel
  have hg : ∀ j, g j = c₀ (ℓ (g j)) := fun j => eq_cst_of_estimate (hT j) hℓ (hC0 j) (hgT j)
  -- the bounds
  obtain ⟨Mh, hMh⟩ := hhb
  obtain ⟨My, hMy⟩ := exists_bound_of_tendsto_zero hy
  set Mg := Mh + max C 0 * My + ‖E.incl m‖ * (max C 0 * Mz)
  have hgb : ∀ j, ‖ℓ (g j)‖ ≤ ‖ℓ‖ * Mg := fun j => by
    refine (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine norm_sub_le_of_le (norm_sub_le_of_le (hMh j) ?_) ((E.incl m).le_opNorm_of_le (hw'b j))
    exact (hv'b j).trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hMy j) (le_max_right C 0)))
  -- the subsequences
  obtain ⟨e₀, -, φ, hφ, he⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall
    (x := (0 : V)) (r := ‖ℓ‖ * Mg)) (x := fun j => ℓ (g j))
    (fun j => by rw [mem_closedBall_zero_iff]; exact hgb j)
  obtain ⟨Kc, hKc, hsub⟩ := (E.incl_isCompactOperator m).image_closedBall_subset_compact
    (f := (E.incl m).toLinearMap) (max C 0 * Mz)
  have hmem : ∀ j, E.incl m (w' (φ j)) ∈ Kc := fun j =>
    hsub ⟨w' (φ j), by rw [Metric.mem_closedBall, dist_zero_right]; exact hw'b _, rfl⟩
  obtain ⟨w₀, -, ψ, hψ, hw₀⟩ := hKc.tendsto_subseq hmem
  refine ⟨c₀ e₀ + w₀, φ ∘ ψ, hφ.comp hψ, ?_⟩
  have hdec : ∀ j, h j = c₀ (ℓ (g j)) + v' j + E.incl m (w' j) := fun j => by
    rw [← hg j]; simp only [g]; abel
  have h1 : Tendsto (fun j => c₀ (ℓ (g (φ (ψ j))))) atTop (𝓝 (c₀ e₀)) :=
    (c₀.continuous.tendsto e₀).comp (he.comp hψ.tendsto_atTop)
  have h2 : Tendsto (fun j => v' (φ (ψ j))) atTop (𝓝 0) :=
    hv'0.comp (hφ.comp hψ).tendsto_atTop
  have h3 := (h1.add h2).add hw₀
  rw [add_zero] at h3
  refine h3.congr fun j => ?_
  simp only [Function.comp_apply, hdec]

end Uniform

end GWMemoir
