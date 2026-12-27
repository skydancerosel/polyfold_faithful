import SFT.Orientation.NeckGluedChart

/-!
# Stabilizations with prescribed conditions

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.4–6.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

In `IsGluing.map_stack_near` the second component of the conditions of the stabilization is prescribed: the levels of the two floors and the constraints. In `exists_glued_chart_read` all conditions are sums of values at points off the necks, and the forms vanish near the punctures of the pairs. Here such a stabilization is constructed.

* **`Stab.exists_good_join`**: let `φ : E → N'` be onto and `σ` a right inverse. If `(c, π)` is good at `T (1 - σ φ)`, then `(c, (L π, φ))` is good at `T` for a linear map `L`.
* `Stab.exists_join_op`: the operator `T (1 - σ φ)` as a Fredholm operator.
* **`exists_stab_offNecks_join`**: `exists_stab_offNecks` with prescribed sums of values `∑ g_x (value at x)` as second component.
* **`exists_good_centre_join`**: the same for the operator at the centre of a chart, in the form of the hypotheses of `exists_glued_chart_read`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold.CylinderSobolev SFT.Fredholm SFT.Glue

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

/-! ## 1. The algebra -/

section Join

variable {E F C W₀ N' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [FiniteDimensional ℝ W₀] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N']

/-- **A stabilization with the prescribed conditions `φ`.** Let `σ` be a right inverse of `φ`, and let `𝒯` be good at the operator `T (1 - σ φ)`. Then for a linear map `L` the forms of `𝒯` with the conditions `(L π, φ)` are good at `T`. -/
theorem Stab.exists_good_join {T T' : FredholmOp E F} (φ : E →L[ℝ] N') (σ : N' →L[ℝ] E) (hσ : ∀ n, φ (σ n) = n) (hT : ∀ e, T'.1 e = T.1 (e - σ (φ e))) {𝒯 : Stab E F C W₀} (h : 𝒯.Good T') :
    ∃ (N : ℕ) (L : W₀ →L[ℝ] (Fin N → ℝ)), (⟨𝒯.c, (L ∘L 𝒯.π).prod φ⟩ : Stab E F C ((Fin N → ℝ) × N')).Good T := by
  let A : (E × C) →ₗ[ℝ] F × N' := ((T.1.coprod 𝒯.c).prod (φ ∘L ContinuousLinearMap.fst ℝ E C) : (E × C) →L[ℝ] F × N')
  have hA : ∀ v, A v = (T.1 v.1 + 𝒯.c v.2, φ v.1) := fun _ => rfl
  let p : LinearMap.ker A →ₗ[ℝ] W₀ := (𝒯.π ∘L ContinuousLinearMap.fst ℝ E C : (E × C) →L[ℝ] W₀).toLinearMap ∘ₗ (LinearMap.ker A).subtype
  have hp : Injective p := (injective_iff_map_eq_zero _).2 fun z hz => by
    have a1 := (hA z.1).symm.trans z.2
    have a2 : T.1 z.1.1 + 𝒯.c z.1.2 = 0 := congrArg Prod.fst a1
    have a3 : φ z.1.1 = 0 := congrArg Prod.snd a1
    have a4 : T'.1 z.1.1 + 𝒯.c z.1.2 = 0 := by rw [hT, a3, map_zero, sub_zero, a2]
    exact Subtype.ext (h.1 (a₁ := z.1) (a₂ := 0) ((Prod.ext a4 hz : 𝒯.opL T'.1 z.1 = 0).trans (map_zero (𝒯.opL T'.1)).symm))
  have : FiniteDimensional ℝ (LinearMap.ker A) := FiniteDimensional.of_injective p hp
  obtain ⟨g, hg⟩ := p.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hp)
  let b := (finBasis ℝ (LinearMap.ker A)).equivFun
  let L : W₀ →L[ℝ] (Fin (finrank ℝ (LinearMap.ker A)) → ℝ) := LinearMap.toContinuousLinearMap (b.toLinearMap ∘ₗ g)
  have hL : ∀ z : LinearMap.ker A, L (𝒯.π z.1.1) = b z := fun z => congrArg b (LinearMap.congr_fun hg z)
  refine ⟨_, L, (injective_iff_map_eq_zero _).2 fun v hv => ?_, fun y => ?_⟩
  · have a1 : T.1 v.1 + 𝒯.c v.2 = 0 := congrArg Prod.fst hv
    have a2 : L (𝒯.π v.1) = 0 := congrArg (fun q => q.2.1) hv
    have a3 : φ v.1 = 0 := congrArg (fun q => q.2.2) hv
    have a4 : v ∈ LinearMap.ker A := (hA v).trans (Prod.ext a1 a3)
    exact congrArg Subtype.val (b.map_eq_zero_iff.1 ((hL ⟨v, a4⟩).symm.trans a2))
  · obtain ⟨u, hu⟩ := h.2 (y.1 - T.1 (σ y.2.2), 0)
    have a1 : T'.1 u.1 + 𝒯.c u.2 = y.1 - T.1 (σ y.2.2) := congrArg Prod.fst hu
    let v : E × C := (u.1 - σ (φ u.1) + σ y.2.2, u.2)
    let z := b.symm (y.2.1 - L (𝒯.π v.1))
    have a2 := (hA z.1).symm.trans z.2
    have a3 : T.1 z.1.1 + 𝒯.c z.1.2 = 0 := congrArg Prod.fst a2
    have a4 : φ z.1.1 = 0 := congrArg Prod.snd a2
    have a5 : L (𝒯.π z.1.1) = y.2.1 - L (𝒯.π v.1) := (hL z).trans (b.apply_symm_apply _)
    refine ⟨v + z.1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · change T.1 (v.1 + z.1.1) + 𝒯.c (v.2 + z.1.2) = y.1
      rw [T.1.map_add, 𝒯.c.map_add, add_add_add_comm, a3, add_zero]
      change T.1 (u.1 - σ (φ u.1) + σ y.2.2) + 𝒯.c u.2 = y.1
      rw [map_add, ← hT, add_right_comm, a1, sub_add_cancel]
    · change L (𝒯.π (v.1 + z.1.1)) = y.2.1
      rw [map_add, map_add, a5, add_sub_cancel]
    · change φ (v.1 + z.1.1) = y.2.2
      rw [map_add, a4, add_zero]
      change φ (u.1 - σ (φ u.1) + σ y.2.2) = y.2.2
      rw [map_add, map_sub, hσ, hσ, sub_self, zero_add]

/-- **The operator `T (1 - σ φ)`**: for `φ` onto there is a Fredholm operator `T'` such that every stabilization which is good at `T'` gives one with the prescribed conditions `φ` which is good at `T`, with the same forms. -/
theorem Stab.exists_join_op (T : FredholmOp E F) (φ : E →L[ℝ] N') (hφ : Surjective φ) : ∃ T' : FredholmOp E F, ∀ {n N₁ : ℕ} {𝒯 : Stab E F (Fin n → ℝ) (Fin N₁ → ℝ)}, 𝒯.Good T' →
    ∃ (N : ℕ) (L : (Fin N₁ → ℝ) →L[ℝ] (Fin N → ℝ)), (⟨𝒯.c, (L ∘L 𝒯.π).prod φ⟩ : Stab E F (Fin n → ℝ) ((Fin N → ℝ) × N')).Good T := by
  obtain ⟨σ₀, hσ₀⟩ := (φ : E →ₗ[ℝ] N').exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hφ)
  let σ : N' →L[ℝ] E := LinearMap.toContinuousLinearMap σ₀
  have hk : IsCompactOperator ((-(T.1 ∘L σ)) ∘L φ : E →L[ℝ] F) := (isCompactOperator_of_locallyCompactSpace_rng (-(T.1 ∘L σ))).comp_clm φ
  exact ⟨⟨T.1 + (-(T.1 ∘L σ)) ∘L φ, isFredholm_add_isCompactOperator T.2 hk⟩, fun h => Stab.exists_good_join φ σ (fun n => LinearMap.congr_fun hσ₀ n) (fun v => by rw [map_sub, sub_eq_add_neg]; rfl) h⟩

/-- A linear map of coordinates which are values of linear functions is a sum of values. -/
theorem clm_eq_sum_single {n N : ℕ} (L : (Fin n → ℝ) →L[ℝ] (Fin N → ℝ)) {w : Fin n → ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Fin n → V →L[ℝ] ℝ} {x : Fin n → V} (hw : ∀ j, w j = f j (x j)) :
    L w = ∑ j, ((ContinuousLinearMap.toSpanSingleton ℝ (L (Pi.single j 1))) ∘L f j) (x j) := by
  have h1 : w = ∑ j, w j • (Pi.single j 1 : Fin n → ℝ) := by
    refine (Finset.univ_sum_single w).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, hw]; rfl

end Join

/-! ## 2. The operator on the surface with the constants -/

section Surface

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame NeckSurf

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {𝒩 : Type} {V : 𝒩 → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)] {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {ℓ m : ℕ}
  {hB : B.IsMatched} {hℓ : 2 ≤ ℓ} {S : ∀ i, SmLoop (V i)} [∀ i, FiniteDimensional ℝ (kerLoops (J i) (S i).1)] [Fintype 𝒩]

set_option maxHeartbeats 1000000 in
/-- **A stabilization with data off the necks and with prescribed conditions.** Let `g_x` be linear functions of the values at finitely many points `y₀ x` off the punctures, such that `(k, ξ) ↦ ∑ g_x (ξ + b₀ k)(y₀ x)` is onto. There is a good stabilization by forms which vanish on the ends `s > r₀` of the pairs and by sums of values at points off these ends, whose conditions have this map as second component. -/
theorem exists_stab_offNecks_join (hΓ : ∀ b i, (Φ b i).x ∈ W.Γ) (hU : ∀ b i, (Φ b i).x ∈ (Φ b i).U) (T₀ : FredholmOp (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ((B.sp ℓ hℓ) m)) (b₀ : X.S → Csts J S →ₗ[ℝ] F)
    (h₂ : ∃ r₁ : ℝ, ∀ k i, ∀ p : ℝ × ℝ, r₁ < p.1 → expPolar p ∈ (Φ true i).φ.target → b₀ (X.polar (Φ true i).φ p) k = (Φ true i).Λ (X.polar (Φ true i).φ p) ((k i).1 (p.2 : S¹)))
    {N' : Type} [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N'] {ι₀ : Type} [Fintype ι₀] {y₀ : ι₀ → X.S} (hy₀ : ∀ x, y₀ x ∉ W.pts) (g : ι₀ → F →L[ℝ] N')
    (hg : Surjective fun v : Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m => ∑ x, g x (sev hB (hℓ.trans (Nat.le_succ ℓ)) m (y₀ x) v.2 + b₀ (y₀ x) v.1)) :
    ∃ (n N N₁ : ℕ) (𝒮 : Stab (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ((B.sp ℓ hℓ) m) (Fin n → ℝ) ((Fin N → ℝ) × N')) (r₀ : ℝ) (y : Fin N₁ → X.S) (f : Fin N₁ → F →L[ℝ] (Fin N → ℝ)), 𝒮.Good T₀ ∧
      (∀ a b i, ∀ z ∈ cap (Φ b i) r₀, B.ev hℓ m z (𝒮.c a) = 0) ∧ (∀ j, y j ∉ W.pts ∧ ∀ b i, y j ∉ cap (Φ b i) r₀) ∧ (∀ x b i, y₀ x ∉ cap (Φ b i) r₀) ∧
      ∀ k ξ, 𝒮.π (k, ξ) = (∑ j, f j (sev hB (hℓ.trans (Nat.le_succ ℓ)) m (y j) ξ + b₀ (y j) k), ∑ x, g x (sev hB (hℓ.trans (Nat.le_succ ℓ)) m (y₀ x) ξ + b₀ (y₀ x) k)) := by
  classical
  let Y := Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m
  let φ : Y →L[ℝ] N' := ∑ x, g x ∘L ((sev hB (hℓ.trans (Nat.le_succ ℓ)) m (y₀ x)) ∘L ContinuousLinearMap.snd ℝ _ _ + (LinearMap.toContinuousLinearMap (b₀ (y₀ x))) ∘L ContinuousLinearMap.fst ℝ _ _)
  have hφ : ∀ v : Y, φ v = ∑ x, g x (sev hB (hℓ.trans (Nat.le_succ ℓ)) m (y₀ x) v.2 + b₀ (y₀ x) v.1) := fun v => by
    change (∑ x, _ : Y →L[ℝ] N') v = _
    rw [_root_.sum_apply]; rfl
  obtain ⟨T', hT'⟩ := Stab.exists_join_op T₀ φ fun n => (hg n).imp fun v hv => (hφ v).trans hv
  obtain ⟨n, N₁, 𝒯, r₁, y, f, s1, s2, s3, s4⟩ := exists_stab_offNecks hΓ hU T' b₀ h₂
  obtain ⟨N, L, hL⟩ := hT' s1
  choose r' hr' using fun (x : ι₀) (b : Bool) (i : 𝒩) => (Φ b i).exists_cap_subset (U := {y₀ x}ᶜ) (isOpen_compl_singleton.mem_nhds fun e => hy₀ x (e ▸ Or.inl (hΓ b i)))
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x b i, r' x b i ≤ M := by
    obtain ⟨M, hM⟩ := (finite_range fun c : ι₀ × Bool × 𝒩 => r' c.1 c.2.1 c.2.2).bddAbove
    exact ⟨M, fun x b i => hM ⟨(x, b, i), rfl⟩⟩
  refine ⟨n, N, N₁, _, max r₁ M, y, fun j => (ContinuousLinearMap.toSpanSingleton ℝ (L (Pi.single j 1))) ∘L f j, hL, fun a b i z hz => s2 a b i z (cap_anti (le_max_left _ _) hz), fun j => ⟨(s3 j).1, fun b i hc => (s3 j).2 b i (cap_anti (le_max_left _ _) hc)⟩,
    fun x b i hc => hr' x b i _ ((hM x b i).trans (le_max_right _ _)) hc rfl, fun k ξ => Prod.ext ?_ (hφ (k, ξ))⟩
  exact clm_eq_sum_single L (s4 k ξ)

end Surface

/-! ## 3. The operator at the centre of a chart -/

section Centre

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame NeckSurf BuildingDisks NodedSurface SFT.Filler ChartData BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {X : ChartData δ}
  {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {M : ℕ} {e : Fin M ≃ Pr X.B} {T : ∀ j, PairFrameAt 𝒜 h j} {m ℓ : ℕ}

/-- **A stabilization at the centre with prescribed conditions**, in the form of the hypotheses of `exists_glued_chart_read`: the conditions are sums of values at points off the necks, and their second component is the given sum `∑ g_x (value at y₀ x)`. -/
theorem exists_good_centre_join (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hℓ : 2 ≤ ℓ) (c₀ : Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] (((mapBundle 𝒜 h.free).sp ℓ hℓ) m)) (b₀ : (NodedSurface.sigma X.Y).S → Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →ₗ[ℝ] ℝ × (Fin X.N → ℝ)) {R₀ : ℝ}
    (hb : ∀ k b i, ∀ p : ℝ × ℝ, R₀ - 6 < p.1 → expPolar p ∈ (nbF e T b i).φ.target → b₀ ((NodedSurface.sigma X.Y).polar (nbF e T b i).φ p) k = (nbF e T b i).Λ ((NodedSurface.sigma X.Y).polar (nbF e T b i).φ p) ((k i).1 (tt b p.2 : S¹)))
    {N' : Type} [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N'] {ι₀ : Type} [Fintype ι₀] {y₀ : ι₀ → (NodedSurface.sigma X.Y).S} (hy₀ : ∀ x, y₀ x ∉ (endSystem δ X.hB).free.pts) (g : ι₀ → ℝ × (Fin X.N → ℝ) →L[ℝ] N')
    (hg : Surjective fun v : Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) × ((sec (isMatched_mapBundle 𝒜 h.free) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) => ∑ x, g x (sev (isMatched_mapBundle 𝒜 h.free) (hℓ.trans (Nat.le_succ ℓ)) m (y₀ x) v.2 + b₀ (y₀ x) v.1)) :
    ∃ (n₁ n₂ n₃ : ℕ) (𝒮 : Stab (Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) × ((sec (isMatched_mapBundle 𝒜 h.free) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)) (((mapBundle 𝒜 h.free).sp ℓ hℓ) m) (Fin n₁ → ℝ) ((Fin n₂ → ℝ) × N')) (r₀ : ℝ)
      (y : Fin n₃ ⊕ ι₀ → (NodedSurface.sigma X.Y).S) (f : Fin n₃ ⊕ ι₀ → ℝ × (Fin X.N → ℝ) →L[ℝ] (Fin n₂ → ℝ) × N'),
      𝒮.Good (colsOp c₀ (crF m (isMatched_mapBundle 𝒜 h.free) hℓ (isZeroOrder_mapTerm 𝒜 h.free) (hasFrame_centre h hB))) ∧ (∀ x b i, ∀ z ∈ cap (nbF e T b i) r₀, (mapBundle 𝒜 h.free).ev hℓ m z (𝒮.c x) = 0) ∧
      (∀ j, y j ∉ (endSystem δ X.hB).free.pts ∧ ∀ b i, y j ∉ cap (nbF e T b i) r₀) ∧ (∀ k ξ, 𝒮.π (k, ξ) = ∑ j, f j (sev (isMatched_mapBundle 𝒜 h.free) (hℓ.trans (Nat.le_succ ℓ)) m (y j) ξ + b₀ (y j) k)) ∧
      (∀ x, y (.inr x) = y₀ x) ∧ (∀ j v, (f (.inl j) v).2 = 0) ∧ (∀ x v, f (.inr x) v = (0, g x v)) ∧ ∀ k ξ, (𝒮.π (k, ξ)).2 = ∑ x, g x (sev (isMatched_mapBundle 𝒜 h.free) (hℓ.trans (Nat.le_succ ℓ)) m (y₀ x) ξ + b₀ (y₀ x) k) := by
  have H := framePairs_nbF e T m
  obtain ⟨n₁, n₂, n₃, 𝒮, r₀, y, f, s1, s2, s3, s4, s5⟩ := exists_stab_offNecks_join (S := fun i => (T (e i)).S) (fun b i => by cases b; exacts [H.mem₂ i, H.mem₁ i]) (fun b i => by cases b; exacts [H.nhd₂ i, H.nhd₁ i])
    (colsOp c₀ (crF m (isMatched_mapBundle 𝒜 h.free) hℓ (isZeroOrder_mapTerm 𝒜 h.free) (hasFrame_centre h hB))) b₀ ⟨R₀ - 6, fun k i p hp ht => hb k true i p hp ht⟩ hy₀ g hg
  refine ⟨n₁, n₂, n₃, 𝒮, r₀, Sum.elim y y₀, Sum.elim (fun j => .inl ℝ _ _ ∘L f j) (fun x => .inr ℝ _ _ ∘L g x), s1, s2, ?_, fun k ξ => ?_, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun k ξ => by rw [s5]⟩
  · rintro (j | x)
    exacts [s3 j, ⟨hy₀ x, s4 x⟩]
  · rw [s5, Fintype.sum_sum_type]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum]
      exact ((congrArg (_ + ·) (Finset.sum_const_zero)).trans (add_zero _)).symm
    · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
      exact ((congrArg (· + _) (Finset.sum_const_zero)).trans (zero_add _)).symm

end Centre

end SFT.Orientation
