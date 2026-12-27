import SFT.Building.OrbitsCountable

/-!
# Periodic orbits of bounded period

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.4 and 13; Definition 18.7. On a closed manifold `Q` with a non-degenerate stable Hamiltonian structure the periodic orbits
`([γ], T, k)` with period `T ≤ C` are finitely many.

* `flGood_all`: on a closed manifold the flow of a smooth vector field is defined and smooth for all times.
* `exists_no_return`: near every point the Reeb flow does not return for small positive times.
* **`finite_orbits_le`**: the finiteness.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped Manifold ContDiff

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {n : ℕ} {H : StableHamiltonian E Q n}

/-- **The flow on a closed manifold** is defined and smooth for all times. -/
theorem flGood_all [CompactSpace Q] {X : VField E Q} (hX : IsSmoothField X) (t : ℝ) (p : Q) : FlGood X (t, p) := by
  have key : ∃ δ > 0, ∀ p ∈ (univ : Set Q), ∀ t : ℝ, |t| < δ → FlGood X (t, p) := by
    refine isCompact_univ.induction_on (p := fun S : Set Q => ∃ δ > 0, ∀ p ∈ S, ∀ t : ℝ, |t| < δ → FlGood X (t, p)) ⟨1, one_pos, fun p hp => hp.elim⟩ ?_ ?_ ?_
    · rintro S S' hS ⟨δ, h1, h2⟩
      exact ⟨δ, h1, fun p hp => h2 p (hS hp)⟩
    · rintro S S' ⟨δ, h1, h2⟩ ⟨δ', h1', h2'⟩
      exact ⟨min δ δ', lt_min h1 h1', fun p hp t ht => hp.elim (fun h => h2 p h t (ht.trans_le (min_le_left _ _))) fun h => h2' p h t (ht.trans_le (min_le_right _ _))⟩
    · intro p _
      obtain ⟨δ, h1, h2⟩ := exists_flGood hX p
      exact ⟨_, mem_nhdsWithin_of_mem_nhds h2, δ, h1, fun p hp => hp⟩
  obtain ⟨δ, hδ, h⟩ := key
  obtain ⟨N, hN⟩ := exists_nat_gt (|t| / δ)
  have hN0 : (0 : ℝ) < N := (div_nonneg (abs_nonneg t) hδ.le).trans_lt hN
  have h1 : |t / N| < δ := by
    rw [abs_div, abs_of_pos hN0, div_lt_iff₀ hN0]
    rwa [div_lt_iff₀ hδ, mul_comm] at hN
  have h2 : ∀ i : ℕ, FlGood X (i * (t / N), p) := fun i => by
    induction i with
    | zero => rw [Nat.cast_zero, zero_mul]; exact h p trivial 0 (by rwa [abs_zero])
    | succ i ih => rw [Nat.cast_succ, add_mul, one_mul]; exact ih.trans hX (h _ trivial _ h1)
  have h3 := h2 N
  rwa [mul_div_cancel₀ _ hN0.ne'] at h3

theorem continuous_fl [CompactSpace Q] {X : VField E Q} (hX : IsSmoothField X) : Continuous (fl X) :=
  continuous_iff_continuousAt.2 fun z => (flGood_all hX z.1 z.2).self_of_nhds.2.continuousAt

/-- The integral curves of a closed manifold. -/
theorem isCurveOn_fl [CompactSpace Q] {X : VField E Q} (hX : IsSmoothField X) (p : Q) : IsCurveOn X (fun t => fl X (t, p)) univ := fun t _ =>
  ((flGood_all hX t p).self_of_nhds.1.hasMFDerivAt hX).hasMFDerivWithinAt

/-- **The Reeb flow does not return for small times.** -/
theorem exists_no_return [CompactSpace Q] (q : Q) : ∃ η > 0, ∀ᶠ p in 𝓝 q, ∀ s ∈ Ioo (0 : ℝ) η, fl H.reeb (s, p) ≠ p := by
  have hX := H.isSmoothField_reeb
  set c : ℝ → Q := fun t => fl H.reeb (t, q) with hcdef
  have hc : IsCurveOn H.reeb c univ := isCurveOn_fl hX q
  have hc0 : c 0 = q := by
    obtain ⟨d, a, b, -, -, -, -, h0, h1⟩ := (flGood_all hX 0 q).self_of_nhds.1
    exact h1.symm.trans h0
  set χ := extChartAt 𝓘(ℝ, E) (c 0) with hχ
  set y₀ := χ (c 0) with hy₀
  set ℓ : E →L[ℝ] ℝ := oneL E (H.lam (c 0)) with hℓ
  have hℓR : ℓ (H.reeb (c 0)) = 1 := by rw [hℓ, oneL_apply, H.lam_reeb]
  have hF := (contDiffAt_flChart hc (T := 0) (mem_chart_source E _)).hasStrictFDerivAt (by simp)
  have hG := ℓ.hasStrictFDerivAt.comp ((0 : ℝ), y₀) hF
  have h1 := hG.isLittleO.def (show (0 : ℝ) < 1 / 2 by norm_num)
  have h2 : Tendsto (fun z : ℝ × Q => (((z.1, χ z.2), ((0 : ℝ), χ z.2)) : (ℝ × E) × (ℝ × E))) (𝓝 (0, c 0)) (𝓝 (((0 : ℝ), y₀), ((0 : ℝ), y₀))) := by
    have h3 : ContinuousAt (fun z : ℝ × Q => χ z.2) (0, c 0) := ContinuousAt.comp (f := Prod.snd) (g := χ) (continuousAt_extChartAt (c 0)) continuousAt_snd
    exact ((continuousAt_fst.prodMk h3).prodMk (continuousAt_const.prodMk h3)).tendsto
  have h3 := (h2.eventually h1).and ((continuous_snd.tendsto ((0 : ℝ), c 0)).eventually ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (c 0)).mem_nhds (mem_extChartAt_source (c 0))))
  rw [nhds_prod_eq] at h3
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.1 h3
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨η, hη, ?_⟩
  rw [← hc0]
  filter_upwards [hV] with p hp s hs hret
  obtain ⟨h4, h5⟩ := hUV (mk_mem_prod (hηU (by rw [mem_ball_zero_iff, Real.norm_of_nonneg hs.1.le]; exact hs.2)) hp)
  have h0 : fl H.reeb (0, p) = p := by
    obtain ⟨d, a, b, -, -, -, -, h0, h1⟩ := (flGood_all hX 0 p).self_of_nhds.1
    exact h1.symm.trans h0
  have h6 : flChart H (c 0) (s, χ p) = flChart H (c 0) (0, χ p) := by
    change χ (fl H.reeb (s, χ.symm (χ p))) = χ (fl H.reeb (0, χ.symm (χ p)))
    rw [χ.left_inv h5, hret, h0]
  simp only [h6, sub_self, zero_sub, norm_neg] at h4
  have h7 : ((s, χ p) : ℝ × E) - (0, χ p) = s • ((1 : ℝ), (0 : E)) := by simp
  rw [h7, map_smul, ContinuousLinearMap.comp_apply, fderiv_flChart_time hc rfl, hℓR, norm_smul, norm_smul, Prod.norm_mk, norm_zero, norm_one, max_eq_left zero_le_one, mul_one] at h4
  have h8 : 0 < ‖s‖ := norm_pos_iff.2 hs.1.ne'
  linarith

/-- **Finitely many periodic orbits of bounded period**, on a closed manifold with a non-degenerate stable Hamiltonian structure. -/
theorem finite_orbits_le [CompactSpace Q] (hN : H.IsNondegenerate) (C : ℝ) : {P : orbits H | P.1.T ≤ C}.Finite := by
  have hX := H.isSmoothField_reeb
  choose γ hγ using fun P : orbits H => P.1.reps_nonempty
  let F : orbits H → Q × ℝ := fun P => ((γ P).1 0, P.1.T)
  have hF : Injective F := fun P P' h => Subtype.ext ((IsReebOrbit.isolated P'.2 (hN P'.1 P'.2) (hγ P')).self_of_nhds P.1 P.2 _ (hγ P) (congrArg Prod.fst h) (congrArg Prod.snd h))
  have hret : ∀ P, fl H.reeb ((F P).2, (F P).1) = (F P).1 := fun P => by
    have h1 := P.2.traj (hγ P)
    have h2 := fl_curve hX h1 0 P.1.T
    rw [P.1.traj_zero, P.1.traj_add_T, P.1.traj_zero] at h2
    exact h2
  by_contra hinf
  have h1 : (F '' {P : orbits H | P.1.T ≤ C}).Infinite := (not_finite.1 hinf).image hF.injOn
  obtain ⟨⟨q, T⟩, hz, hacc⟩ := h1.exists_accPt_of_subset_isCompact ((isCompact_univ (X := Q)).prod (isCompact_Icc (a := (0 : ℝ)) (b := C))) (by
    rintro _ ⟨P, hP, rfl⟩
    exact ⟨trivial, P.1.T_pos.le, hP⟩)
  rw [accPt_iff_frequently] at hacc
  -- the limit is a closed trajectory
  have hq : fl H.reeb (T, q) = q := by
    have hcl : IsClosed {z : Q × ℝ | fl H.reeb (z.2, z.1) = z.1} := isClosed_eq ((continuous_fl hX).comp (continuous_snd.prodMk continuous_fst)) continuous_fst
    have h2 : ∃ᶠ z in 𝓝 (q, T), z ∈ {z : Q × ℝ | fl H.reeb (z.2, z.1) = z.1} := hacc.mono (by
      rintro _ ⟨-, P, -, rfl⟩
      exact hret P)
    exact hcl.closure_eq.subset (mem_closure_iff_frequently.2 h2)
  rcases (show (0 : ℝ) ≤ T from hz.2.1).eq_or_lt with h0 | h0
  · subst h0
    obtain ⟨η, hη, h2⟩ := exists_no_return (H := H) q
    have h3 : ∀ᶠ z : Q × ℝ in 𝓝 (q, 0), (∀ s ∈ Ioo (0 : ℝ) η, fl H.reeb (s, z.1) ≠ z.1) ∧ z.2 < η :=
      ((continuous_fst.tendsto (q, (0 : ℝ))).eventually h2).and ((continuous_snd.tendsto (q, (0 : ℝ))).eventually (gt_mem_nhds hη))
    obtain ⟨_, ⟨-, P, -, rfl⟩, h4, h5⟩ := (hacc.and_eventually h3).exists
    exact h4 _ ⟨P.1.T_pos, h5⟩ (hret P)
  · have h00 : fl H.reeb (0, q) = q := by
      obtain ⟨d, a, b, -, -, -, -, h0, h1⟩ := (flGood_all hX 0 q).self_of_nhds.1
      exact h1.symm.trans h0
    obtain ⟨P, hP, hPT, ⟨γ', hγ', h2⟩, -⟩ := remark_18_8 H (isCurveOn_fl hX q) h0 (by rw [hq, h00])
    have h3 : γ'.1 0 = q := by
      have := h2 0
      rw [zero_mul, h00] at this
      exact this
    have h4 := hP.isolated (hN P hP) hγ'
    rw [h3, hPT] at h4
    -- all orbits near the limit are `P`, but the limit is an accumulation point
    have h8 : ∀ᶠ z in 𝓝 (q, T), z ≠ F ⟨P, hP⟩ ∨ z = (q, T) := by
      by_cases h : F ⟨P, hP⟩ = (q, T)
      · exact Eventually.of_forall fun z => (em (z = (q, T))).elim Or.inr fun h' => Or.inl (h ▸ h')
      · filter_upwards [isOpen_ne.mem_nhds (Ne.symm h)] with z hz using Or.inl hz
    obtain ⟨_, ⟨h9, P'', -, rfl⟩, h10, h11⟩ := (hacc.and_eventually (h4.and h8)).exists
    have h12 : P'' = ⟨P, hP⟩ := Subtype.ext (h10 P''.1 P''.2 _ (hγ P'') rfl rfl)
    subst h12
    exact h11.elim (fun h => h rfl) h9

end SFT
