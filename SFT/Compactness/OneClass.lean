import SFT.Compactness.LoopNear
import SFT.Compactness.PointCylinder
import SFT.Building.FiltrationOrbits

/-!
# One orbit along a cylinder of small area

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.7 and 10.2.3.  Each loop of a long cylinder of small area is near a periodic orbit or near a point.  There are finitely many periodic orbits with bounded period and
their loops have a positive distance from each other and from the points, so the orbit is the same for all loops of the cylinder.

* `eq_of_loops_eq`: the loops `t ↦ γ(± k t + φ)` of two orbits with signs are different.
* `exists_loop_distance`, `exists_loop_diameter`: hence they have a positive distance, uniformly in the phases, and are not short.
* `exists_separation`: one distance for all orbits with period at most `B`.
* **`exists_one_class`**: if each loop of a cylinder with bounded gradient is near an orbit or near a point, it is the same orbit, with the same sign, for all loops, or all loops are near points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT.Compactness

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P P' : PeriodicOrbit E Q}

/-! ## 1. Loops of different orbits -/

omit [FiniteDimensional ℝ E] [T2Space Q] [IsManifold 𝓘(ℝ, E) ∞ Q] in
/-- The loop `t ↦ γ(σ k t + φ)` is a trajectory. -/
theorem loop_eq_traj (P : PeriodicOrbit E Q) (γ : S¹ → Q) (σ φ t : ℝ) : γ (((σ * P.k * t : ℝ) : S¹) + (φ : S¹)) = P.traj γ (σ * P.T * t + φ * P.minPeriod) := by
  have h := P.minPeriod_pos.ne'
  rw [PeriodicOrbit.traj, ← AddCircle.coe_add, ← P.k_mul_minPeriod]
  congr 2
  field_simp

/-- The derivative of a trajectory with speed `σ`. -/
theorem hasMFDerivAt_traj (h : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (σ τ t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => P.traj γ.1 (σ * t + τ)) t ((ContinuousLinearMap.toSpanSingleton ℝ (H.reeb (P.traj γ.1 (σ * t + τ)))).comp (σ • ContinuousLinearMap.id ℝ ℝ)) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (P.traj γ.1) (σ * t + τ) (ContinuousLinearMap.toSpanSingleton ℝ (H.reeb (P.traj γ.1 (σ * t + τ)))) := (h.traj hγ (σ * t + τ) (mem_univ _)).hasMFDerivAt univ_mem
  have h2 : HasFDerivAt (fun t : ℝ => σ * t + τ) (σ • ContinuousLinearMap.id ℝ ℝ) t := ((hasFDerivAt_id t).const_mul σ).add_const τ
  exact HasMFDerivAt.comp (g := P.traj γ.1) (f := fun t : ℝ => σ * t + τ) t h1 h2.hasMFDerivAt

/-- **The loops of two orbits with signs are different.** -/
theorem eq_of_loops_eq (h : IsReebOrbit H P) (h' : IsReebOrbit H P') {γ γ' : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (hγ' : γ' ∈ P'.reps) {b b' : Bool} {φ φ' : ℝ}
    (he : ∀ t : ℝ, γ.1 (((sgn b * P.k * t : ℝ) : S¹) + (φ : S¹)) = γ'.1 (((sgn b' * P'.k * t : ℝ) : S¹) + (φ' : S¹))) : P' = P ∧ b' = b := by
  simp only [loop_eq_traj] at he
  set τ := φ * P.minPeriod
  set τ' := φ' * P'.minPeriod
  have h1 := hasMFDerivAt_traj h hγ (sgn b * P.T) τ 0
  have h2 := hasMFDerivAt_traj h' hγ' (sgn b' * P'.T) τ' 0
  rw [← funext he] at h2
  have h3 := congrArg (fun L : ℝ →L[ℝ] E => L 1) (hasMFDerivAt_unique h1 h2)
  have e : H.reeb (P'.traj γ'.1 (sgn b' * P'.T * 0 + τ')) = (H.reeb (P.traj γ.1 (sgn b * P.T * 0 + τ)) : E) := by rw [he 0]
  have h4 : (sgn b * P.T) • (H.reeb (P.traj γ.1 (sgn b * P.T * 0 + τ)) : E) = (sgn b' * P'.T) • (H.reeb (P.traj γ.1 (sgn b * P.T * 0 + τ)) : E) := by
    have h5 : ((sgn b * P.T) * 1) • (H.reeb (P.traj γ.1 (sgn b * P.T * 0 + τ)) : E) = ((sgn b' * P'.T) * 1) • (H.reeb (P'.traj γ'.1 (sgn b' * P'.T * 0 + τ')) : E) := h3
    rwa [mul_one, mul_one, e] at h5
  have h5 : sgn b * P.T = sgn b' * P'.T := by
    have h6 := congrArg (oneL E (H.lam (P.traj γ.1 (sgn b * P.T * 0 + τ)))) h4
    rwa [map_smul, map_smul, oneL_apply, H.lam_reeb, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h6
  have hT := P.T_pos
  have hT' := P'.T_pos
  have hb : b' = b := by
    cases b <;> cases b' <;> simp only [sgn, if_true, Bool.false_eq_true, if_false] at h5 ⊢ <;> linarith
  subst hb
  have hs : sgn b' ≠ 0 := by cases b' <;> simp [sgn]
  have h7 : P'.T = P.T := (mul_left_cancel₀ hs h5).symm
  refine ⟨eq_of_common_point h h' hγ hγ' (σ := sgn b' * P'.T * (-τ / (sgn b' * P.T)) + τ') ?_ h7, rfl⟩
  rw [← he, mul_div_cancel₀ _ (mul_ne_zero hs hT.ne'), neg_add_cancel, P.traj_zero]

variable {V : Type} [NormedAddCommGroup V] {Φ : Q → V}

omit [FiniteDimensional ℝ E] [T2Space Q] [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem continuous_loop' (γ : EmbeddedLoop E Q) : Continuous γ.1 := by
  have h1 : Continuous fun t : ℝ => γ.1 (t : S¹) := γ.2.smooth.continuous
  exact (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 h1

/-- Compactness of the phases: if each pair of phases has a time at which a continuous function is positive, there is a common lower bound. -/
theorem exists_pos_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace X] {f : X → ℝ → ℝ} (hf : ∀ t, Continuous fun x => f x t) (h : ∀ x, ∃ t, 0 < f x t) : ∃ η, 0 < η ∧ ∀ x, ∃ t, η < f x t := by
  have key : ∃ η, 0 < η ∧ ∀ x ∈ (univ : Set X), ∃ t, η < f x t := by
    refine isCompact_univ.induction_on (p := fun s => ∃ η, 0 < η ∧ ∀ x ∈ s, ∃ t, η < f x t) ⟨1, one_pos, by simp⟩ (fun s s' hs ⟨η, h1, h2⟩ => ⟨η, h1, fun x hx => h2 x (hs hx)⟩) ?_ fun x _ => ?_
    · rintro s s' ⟨η, h1, h2⟩ ⟨η', h1', h2'⟩
      refine ⟨min η η', lt_min h1 h1', fun x hx => ?_⟩
      rcases hx with hx | hx
      · obtain ⟨t, ht⟩ := h2 x hx; exact ⟨t, (min_le_left _ _).trans_lt ht⟩
      · obtain ⟨t, ht⟩ := h2' x hx; exact ⟨t, (min_le_right _ _).trans_lt ht⟩
    · obtain ⟨t, ht⟩ := h x
      exact ⟨{y | f x t / 2 < f y t}, mem_nhdsWithin_of_mem_nhds (((hf t).isOpen_preimage _ isOpen_Ioi).mem_nhds (half_lt_self ht)), f x t / 2, half_pos ht, fun y hy => ⟨t, hy⟩⟩
  obtain ⟨η, h1, h2⟩ := key
  exact ⟨η, h1, fun x => h2 x (mem_univ x)⟩

/-- **The distance of the loops of two orbits** is positive, uniformly in the phases. -/
theorem exists_loop_distance (h : IsReebOrbit H P) (h' : IsReebOrbit H P') {γ γ' : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (hγ' : γ' ∈ P'.reps) (hΦ : Continuous Φ) (hi : Injective Φ) {b b' : Bool} (hne : ¬(P' = P ∧ b' = b)) :
    ∃ η, 0 < η ∧ ∀ φ φ' : S¹, ∃ t : ℝ, η < ‖Φ (γ.1 (((sgn b * P.k * t : ℝ) : S¹) + φ)) - Φ (γ'.1 (((sgn b' * P'.k * t : ℝ) : S¹) + φ'))‖ := by
  have hc := continuous_loop' γ
  have hc' := continuous_loop' γ'
  obtain ⟨η, h1, h2⟩ := exists_pos_of_compact (X := S¹ × S¹) (f := fun x t => ‖Φ (γ.1 (((sgn b * P.k * t : ℝ) : S¹) + x.1)) - Φ (γ'.1 (((sgn b' * P'.k * t : ℝ) : S¹) + x.2))‖) (fun t => by fun_prop) fun ⟨φ, φ'⟩ => by
    by_contra! h3
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective φ
    obtain ⟨φ', rfl⟩ := QuotientAddGroup.mk_surjective φ'
    exact hne (eq_of_loops_eq h h' hγ hγ' fun t => hi (sub_eq_zero.1 (norm_le_zero_iff.1 (h3 t))))
  exact ⟨η, h1, fun φ φ' => h2 (φ, φ')⟩

omit [FiniteDimensional ℝ E] [T2Space Q] [IsManifold 𝓘(ℝ, E) ∞ Q] in
/-- **The loops of an orbit are not short**, uniformly in the phase. -/
theorem exists_loop_diameter (P : PeriodicOrbit E Q) (γ : EmbeddedLoop E Q) (hΦ : Continuous Φ) (hi : Injective Φ) (b : Bool) : ∃ η, 0 < η ∧ ∀ φ : S¹, ∃ t : ℝ, η < ‖Φ (γ.1 (((sgn b * P.k * t : ℝ) : S¹) + φ)) - Φ (γ.1 φ)‖ := by
  have hc := continuous_loop' γ
  refine exists_pos_of_compact (fun t => by fun_prop) fun φ => ?_
  have hs : sgn b ≠ 0 := by cases b <;> simp [sgn]
  have hk := P.k_pos.ne'
  refine ⟨1 / 2 / (sgn b * P.k), norm_pos_iff.2 (sub_ne_zero.2 fun h1 => ?_)⟩
  have h2 := γ.2.inj (hi h1)
  rw [mul_div_cancel₀ _ (mul_ne_zero hs hk), add_eq_right, AddCircle.coe_eq_zero_iff] at h2
  obtain ⟨m, hm⟩ := h2
  have h3 : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; simp at hm; linarith
  have h4 := Int.cast_injective h3
  omega

/-! ## 2. One class -/

/-- A chosen representative of a periodic orbit. -/
def rep (P : PeriodicOrbit E Q) : EmbeddedLoop E Q := P.reps_nonempty.some

omit [FiniteDimensional ℝ E] [T2Space Q] [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem rep_mem (P : PeriodicOrbit E Q) : rep P ∈ P.reps := P.reps_nonempty.some_mem

/-- **The orbits with period at most `B` are separated**, with their signs, from each other and from the points. -/
theorem exists_separation [CompactSpace Q] (hN : H.IsNondegenerate) (hΦ : Continuous Φ) (hi : Injective Φ) (B : ℝ) : ∃ η, 0 < η ∧
    (∀ P P' : PeriodicOrbit E Q, IsReebOrbit H P → IsReebOrbit H P' → P.T ≤ B → P'.T ≤ B → ∀ (b b' : Bool) (φ φ' : S¹),
      (∀ t : ℝ, ‖Φ ((rep P).1 (((sgn b * P.k * t : ℝ) : S¹) + φ)) - Φ ((rep P').1 (((sgn b' * P'.k * t : ℝ) : S¹) + φ'))‖ ≤ η) → P' = P ∧ b' = b) ∧
    ∀ P : PeriodicOrbit E Q, IsReebOrbit H P → P.T ≤ B → ∀ (b : Bool) (φ : S¹), ∃ t : ℝ, η < ‖Φ ((rep P).1 (((sgn b * P.k * t : ℝ) : S¹) + φ)) - Φ ((rep P).1 φ)‖ := by
  have hfin := finite_orbits_le hN B
  have hB : (univ : Set Bool).Finite := finite_univ
  have h1 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ x ∈ ({P : orbits H | P.1.T ≤ B} ×ˢ (univ : Set Bool)) ×ˢ ({P : orbits H | P.1.T ≤ B} ×ˢ (univ : Set Bool)), ∀ φ φ' : S¹,
      (∀ t : ℝ, ‖Φ ((rep x.1.1.1).1 (((sgn x.1.2 * x.1.1.1.k * t : ℝ) : S¹) + φ)) - Φ ((rep x.2.1.1).1 (((sgn x.2.2 * x.2.1.1.k * t : ℝ) : S¹) + φ'))‖ ≤ η) → x.2.1.1 = x.1.1.1 ∧ x.2.2 = x.1.2 := by
    refine (eventually_all_finite ((hfin.prod hB).prod (hfin.prod hB))).2 fun x _ => ?_
    by_cases hx : x.2.1.1 = x.1.1.1 ∧ x.2.2 = x.1.2
    · exact Eventually.of_forall fun _ _ _ _ => hx
    · obtain ⟨η, h0, h2⟩ := exists_loop_distance x.1.1.2 x.2.1.2 (rep_mem _) (rep_mem _) hΦ hi hx
      filter_upwards [Ioc_mem_nhdsGT h0] with ε hε φ φ' h3
      obtain ⟨t, ht⟩ := h2 φ φ'
      exact absurd ((h3 t).trans hε.2) (not_le.2 ht)
  have h2 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ x ∈ {P : orbits H | P.1.T ≤ B} ×ˢ (univ : Set Bool), ∀ φ : S¹, ∃ t : ℝ, η < ‖Φ ((rep x.1.1).1 (((sgn x.2 * x.1.1.k * t : ℝ) : S¹) + φ)) - Φ ((rep x.1.1).1 φ)‖ := by
    refine (eventually_all_finite (hfin.prod hB)).2 fun x _ => ?_
    obtain ⟨η, h0, h2⟩ := exists_loop_diameter x.1.1 (rep x.1.1) hΦ hi x.2
    filter_upwards [Ioc_mem_nhdsGT h0] with ε hε φ
    obtain ⟨t, ht⟩ := h2 φ
    exact ⟨t, hε.2.trans_lt ht⟩
  obtain ⟨η, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  exact ⟨η, h5, fun P P' hP hP' hT hT' b b' => h3 ((⟨P, hP⟩, b), (⟨P', hP'⟩, b')) ⟨⟨hT, mem_univ _⟩, hT', mem_univ _⟩, fun P hP hT b => h4 (⟨P, hP⟩, b) ⟨hT, mem_univ _⟩⟩

omit [FiniteDimensional ℝ E] [T2Space Q] [IsManifold 𝓘(ℝ, E) ∞ Q] in
/-- The second component of the remainder at a trivial cylinder. -/
theorem norm_snd_sub_le {b : Bool} {γ : S¹ → Q} {c : ℝ × ℝ} {x : ℝ} {v : V} {s t ρ : ℝ} (h : ‖((x, v) : ℝ × V) - stdCyl b P Φ γ c (s, t)‖ ≤ ρ) :
    ‖v - Φ (γ (((sgn b * P.k * t : ℝ) : S¹) + ((sgn b * P.k * c.2 : ℝ) : S¹)))‖ ≤ ρ := by
  refine le_trans (le_of_eq ?_) ((norm_snd_le _).trans h)
  rw [← AddCircle.coe_add, ← mul_add]; rfl

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **One class along a cylinder.** Let `B` be a bound for the gradient and for the periods. There is `ρ₀ > 0` such that, if each loop of a cylinder is `ρ`-near a periodic orbit or a point, with `ρ ≤ ρ₀`, then all loops are `ρ`-near one orbit, with one sign, or all are near points. -/
theorem exists_one_class [CompactSpace Q] (hN : H.IsNondegenerate) (hΦ : Continuous Φ) (hi : Injective Φ) (B : ℝ) : ∃ ρ₀, 0 < ρ₀ ∧ ∀ ρ ≤ ρ₀, ∀ (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (I : Set ℝ), IsOpen I → IsPreconnected I →
    (∀ p ∈ I ×ˢ (univ : Set ℝ), DifferentiableAt ℝ (fun p => ((a p, Φ (u p)) : ℝ × V)) p) → (∀ p ∈ I ×ˢ (univ : Set ℝ), ‖fderiv ℝ (fun p => ((a p, Φ (u p)) : ℝ × V)) p‖ ≤ B) →
      (∀ s ∈ I, LoopNearOrbit H Φ a u B ρ s ∨ LoopNearPoint Φ a u ρ s) →
        (∃ P : PeriodicOrbit E Q, IsReebOrbit H P ∧ P.T ≤ B ∧ ∃ b : Bool, ∀ γ ∈ P.reps, EmbNear b P Φ γ.1 I a u ρ) ∨ ∀ s ∈ I, LoopNearPoint Φ a u ρ s := by
  obtain ⟨η, hη, sep, dia⟩ := exists_separation (H := H) hN hΦ hi B
  refine ⟨η / 8, by positivity, fun ρ hρ a u I hI hIc hd hg hc => ?_⟩
  set F : ℝ × ℝ → ℝ × V := fun p => (a p, Φ (u p)) with hF
  set K : ℝ → PeriodicOrbit E Q → Bool → Prop := fun s P b => IsReebOrbit H P ∧ P.T ≤ B ∧ ∀ γ ∈ P.reps, ∃ c : ℝ × ℝ, ∀ t, ‖F (s, t) - stdCyl b P Φ γ.1 c (s, t)‖ ≤ ρ with hK
  have hc' : ∀ s ∈ I, (∃ P b, K s P b) ∨ LoopNearPoint Φ a u ρ s := fun s hs => (hc s hs).imp_left fun ⟨P, h1, h2, b, h3⟩ => ⟨P, b, h1, h2, fun γ hγ => ⟨(h3 γ hγ).choose, fun t => ((h3 γ hγ).choose_spec t).1⟩⟩
  -- a loop near an orbit is not near a loop which is near a point
  have excl : ∀ s s' P b, (∀ t, ‖F (s', t) - F (s, t)‖ ≤ η / 8) → K s P b → ¬LoopNearPoint Φ a u ρ s' := fun s s' P b hn h h' => by
    obtain ⟨c, h1⟩ := h.2.2 _ (rep_mem P)
    obtain ⟨t, ht⟩ := dia P h.1 h.2.1 b ((sgn b * P.k * c.2 : ℝ) : S¹)
    have h2 := norm_snd_sub_le (h1 t)
    have h3 := norm_snd_sub_le (h1 0)
    rw [mul_zero, AddCircle.coe_zero, zero_add] at h3
    have h4 : ‖Φ (u (s', t)) - Φ (u (s, t))‖ ≤ η / 8 := (norm_snd_le _).trans (hn t)
    have h5 : ‖Φ (u (s', 0)) - Φ (u (s, 0))‖ ≤ η / 8 := (norm_snd_le _).trans (hn 0)
    have h6 : ‖Φ (u (s', t)) - Φ (u (s', 0))‖ ≤ ρ := (norm_snd_le _).trans (h' t).1
    rw [norm_sub_rev] at h2 h4
    set w := Φ ((rep P).1 ((sgn b * P.k * c.2 : ℝ) : S¹))
    have h7 := norm_sub_le_norm_sub_add_norm_sub (Φ ((rep P).1 (((sgn b * P.k * t : ℝ) : S¹) + ((sgn b * P.k * c.2 : ℝ) : S¹)))) (Φ (u (s, t))) w
    have h8 := norm_sub_le_norm_sub_add_norm_sub (Φ (u (s, t))) (Φ (u (s', t))) w
    have h9 := norm_sub_le_norm_sub_add_norm_sub (Φ (u (s', t))) (Φ (u (s', 0))) w
    have h10 := norm_sub_le_norm_sub_add_norm_sub (Φ (u (s', 0))) (Φ (u (s, 0))) w
    linarith
  -- two near loops have the same class
  have step : ∀ s ∈ I, ∀ s' ∈ I, (∀ t, ‖F (s', t) - F (s, t)‖ ≤ η / 8) → (∀ P b, K s P b → K s' P b) ∧ (LoopNearPoint Φ a u ρ s → LoopNearPoint Φ a u ρ s') := fun s hs s' hs' hn => by
    refine ⟨fun P b h => ?_, fun h => ?_⟩
    · obtain ⟨c, h1⟩ := h.2.2 _ (rep_mem P)
      rcases hc' s' hs' with ⟨P', b', h'⟩ | h'
      · obtain ⟨c', h1'⟩ := h'.2.2 _ (rep_mem P')
        obtain ⟨rfl, rfl⟩ := sep P P' h.1 h'.1 h.2.1 h'.2.1 b b' _ _ fun t => by
          have h2 := norm_snd_sub_le (h1 t)
          have h3 := norm_snd_sub_le (h1' t)
          have h4 : ‖Φ (u (s', t)) - Φ (u (s, t))‖ ≤ η / 8 := (norm_snd_le _).trans (hn t)
          rw [norm_sub_rev] at h2 h4
          refine (norm_sub_le_norm_sub_add_norm_sub _ (Φ (u (s, t))) _).trans ?_
          have h5 := norm_sub_le_norm_sub_add_norm_sub (Φ (u (s, t))) (Φ (u (s', t))) (Φ ((rep P').1 (((sgn b' * P'.k * t : ℝ) : S¹) + ((sgn b' * P'.k * c'.2 : ℝ) : S¹))))
          linarith
        exact h'
      · exact absurd h' (excl s s' P b hn h)
    · exact (hc' s' hs').resolve_left fun ⟨P, b, h'⟩ => excl s' s P b (fun t => by rw [norm_sub_rev]; exact hn t) h' h
  -- loops at near heights are near
  have hcont : ∀ s ∈ I, ∀ᶠ s' in 𝓝[I] s, ∀ t, ‖F (s', t) - F (s, t)‖ ≤ η / 8 := fun s hs => by
    obtain ⟨r, hr, hrI⟩ := Metric.mem_nhds_iff.1 (hI.mem_nhds hs)
    have hB : 0 ≤ B := (norm_nonneg _).trans (hg (s, 0) ⟨hs, mem_univ _⟩)
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [ball_mem_nhds s (lt_min hr (show 0 < η / 8 / (B + 1) by positivity))] with s' hs' t
    have h1 : ∀ x ∈ ball s r, HasDerivAt (fun x : ℝ => F (x, t)) (fderiv ℝ F (x, t) (1, 0)) x := fun x hx => (hd (x, t) ⟨hrI hx, mem_univ _⟩).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
    have h2 := (convex_ball s r).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => F (x, t)) (C := B) (fun x hx => (h1 x hx).hasDerivWithinAt) (fun x hx => by
      refine ((fderiv ℝ F (x, t)).le_opNorm _).trans ?_
      rw [Prod.norm_mk, norm_zero, norm_one, max_eq_left zero_le_one, mul_one]; exact hg _ ⟨hrI hx, mem_univ _⟩) (mem_ball_self hr) (ball_subset_ball (min_le_left _ _) hs')
    refine h2.trans ?_
    have h3 : ‖s' - s‖ < η / 8 / (B + 1) := by rw [← dist_eq_norm]; exact (mem_ball.1 hs').trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h3
    nlinarith [norm_nonneg (s' - s)]
  -- the class is the same for all loops
  have all : ∀ s ∈ I, ∀ s' ∈ I, (∀ P b, K s P b → K s' P b) ∧ (LoopNearPoint Φ a u ρ s → LoopNearPoint Φ a u ρ s') := fun s hs s' hs' =>
    hIc.induction₂' (fun s s' => (∀ P b, K s P b → K s' P b) ∧ (LoopNearPoint Φ a u ρ s → LoopNearPoint Φ a u ρ s'))
      (fun x hx => by
        filter_upwards [hcont x hx, self_mem_nhdsWithin] with y hy hyI
        exact ⟨step x hx y hyI hy, step y hyI x hx fun t => by rw [norm_sub_rev]; exact hy t⟩)
      (fun x y z _ _ _ h1 h2 => ⟨fun P b h => h2.1 P b (h1.1 P b h), fun h => h2.2 (h1.2 h)⟩) hs hs'
  rcases I.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · exact Or.inr fun s hs => absurd hs (notMem_empty s)
  rcases hc' s₀ hs₀ with ⟨P, b, h⟩ | h
  · exact Or.inl ⟨P, h.1, h.2.1, b, fun γ hγ s hs => ((all s₀ hs₀ s hs).1 P b h).2.2 γ hγ⟩
  · exact Or.inr fun s hs => (all s₀ hs₀ s hs).2 h

end SFT.Compactness
