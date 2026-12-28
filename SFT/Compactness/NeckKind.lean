import SFT.Compactness.NeckSmallArea
import SFT.Compactness.NeckLoss
import SFT.Building.InterleaveAngles

/-!
# The kind of a neck at a nodal point or a puncture of a building

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 7.1, 7.2 and 10.2.3.  The proofs are ours.

Let a holomorphic building have the form of a model near a point `z`, in a holomorphic coordinate centred at `z`.

* **`kind_of_notMem`**: if `z` is not a puncture, the model is a constant map, with the values of the building at `z`.
* **`kind_of_mem`**: if `z` is a puncture, the model is the trivial cylinder over the orbit of `z`, with the sign of the puncture.
* **`exists_angle_iface`**: at an interface the phases of the two models differ by the matching angle.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT.Compactness

variable {N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {Φ : Q → RN N} {X : NodedSurface} {B : BuildingData H X} {φ : OpenPartialHomeomorph X.S ℂ} {z : X.S} {κ : EndKind H} {S C ρ c m : ℝ} {q : Q}

theorem EndKind.slope_ne_zero (P : orbits H) (b : Bool) : EndKind.slope (some (P, b)) ≠ 0 := by
  have := P.1.T_pos
  cases b <;> simp [EndKind.slope, sgn_true, sgn_false, this.ne']

theorem tendsto_expPolar_zero : Tendsto (fun s : ℝ => expPolar (s, 0)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : (fun s : ℝ => ‖expPolar (s, 0)‖) = fun s => Real.exp (-(2 * Real.pi * s)) := funext fun s => by rw [GWMemoir.norm_expPolar]; congr 1; ring
  rw [h1]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))

theorem tendsto_polar (hφ : X.IsHolChart φ z) : Tendsto (fun s : ℝ => X.polar φ (s, 0)) atTop (𝓝[≠] z) := by
  have h0 : φ.symm 0 = z := by rw [← hφ.2.1, φ.left_inv hφ.1]
  have h1 : (0 : ℂ) ∈ φ.target := hφ.2.1 ▸ φ.map_source hφ.1
  have h2 := (φ.continuousAt_symm h1).tendsto.comp tendsto_expPolar_zero
  rw [h0] at h2
  refine tendsto_nhdsWithin_iff.2 ⟨h2, ?_⟩
  filter_upwards [tendsto_expPolar_zero.eventually (φ.open_target.mem_nhds h1)] with s hs h3
  have h4 : expPolar (s, 0) = 0 := by rw [← φ.right_inv hs, ← hφ.2.1]; exact congrArg φ h3
  exact SFT.expPolar_ne_zero _ h4

/-- Along the ray `t = 0` the difference from the model tends to `0`. -/
theorem tendsto_ray {F G : ℝ × ℝ → SFT.Tgt N} (hρ : 0 < ρ) (h : DecaysOn S C ρ False 0 fun p => F p - G p) : Tendsto (fun s : ℝ => F (s, 0) - G (s, 0)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => C * Real.exp (-(ρ * s))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hρ)).const_mul C
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_gt_atTop S] with s hs
  have := h.bound 0 (by norm_num) (s, 0) hs fun h => h.elim
  rwa [norm_iteratedFDeriv_zero] at this

/-- **At a point which is not a puncture the model is constant**, with the values of the building. -/
theorem kind_of_notMem (hB : B.IsCurveBuilding J) (hΦ : IsProperEmbedding E Φ) (hφ : X.IsHolChart φ z) (hz : z ∉ B.punct) (hρ : 0 < ρ) (h : DecaysOn S C ρ False 0 fun p => neckRead Φ B.a B.u φ.symm p - neckModel Φ κ c m q p) :
    κ = none ∧ c = B.a z ∧ q = B.u z := by
  have h1 := tendsto_ray hρ h
  have h2 : Tendsto (fun s : ℝ => neckRead Φ B.a B.u φ.symm (s, 0)) atTop (𝓝 (B.a z, Φ (B.u z))) := by
    have h3 := (tendsto_polar hφ).mono_right nhdsWithin_le_nhds
    exact ((hB.smooth_a z hz).continuousAt.tendsto.comp h3).prodMk_nhds ((hΦ.contMDiff.continuous.tendsto _).comp ((hB.smooth_u z hz).continuousAt.tendsto.comp h3))
  have h4 : Tendsto (fun s : ℝ => neckModel Φ κ c m q (s, 0)) atTop (𝓝 (B.a z, Φ (B.u z))) := by
    have := h2.sub h1
    rw [sub_zero] at this
    exact this.congr fun s => by rw [sub_sub_cancel]
  rcases κ with _ | ⟨P, b⟩
  · have h5 : ((c, Φ q) : SFT.Tgt N) = (B.a z, Φ (B.u z)) := tendsto_nhds_unique tendsto_const_nhds h4
    exact ⟨rfl, congrArg Prod.fst h5, hΦ.injective (congrArg Prod.snd h5)⟩
  · exfalso
    have h5 : Tendsto (fun s : ℝ => EndKind.slope (some (P, b)) * s + c) atTop (𝓝 (B.a z)) := ((continuous_fst.tendsto _).comp h4).congr fun s => neckModel_fst _ _ _ _ _
    have h6 := (h5.sub_const c).norm
    have h7 : Tendsto (fun s : ℝ => ‖EndKind.slope (some (P, b)) * s + c - c‖) atTop atTop := by
      have : (fun s : ℝ => ‖EndKind.slope (some (P, b)) * s + c - c‖) = fun s => |EndKind.slope (some (P, b))| * |s| := funext fun s => by rw [add_sub_cancel_right, Real.norm_eq_abs, abs_mul]
      rw [this]
      exact tendsto_abs_atTop_atTop.const_mul_atTop (abs_pos.2 (EndKind.slope_ne_zero P b))
    exact not_tendsto_nhds_of_tendsto_atTop h7 _ h6

/-- **At a puncture the model is the trivial cylinder over the orbit**, with the sign of the puncture. -/
theorem kind_of_mem (hB : B.IsCurveBuilding J) (hn : 2 ≤ n) (hΦ : IsProperEmbedding E Φ) (δ : WeightSelector J) (hφ : X.IsHolChart φ z) {P : orbits H} {b : Bool} (hE : PubEnd X H b P.1 B.a B.u z) {μ : orbits H → Bool → ℝ} {μ₀ : ℝ} (h0 : 0 < μ₀) (hμ : ∀ P b, δ.δ (some P) < μ P b)
    (h : DecaysOn S C (κ.rate μ μ₀) False 0 fun p => neckRead Φ B.a B.u φ.symm p - neckModel Φ κ c m q p) : κ = some (P, b) := by
  have hv := hB.eventually_cylHol z
  have ha := hv.mono fun y hy => hy.smooth_a.continuousAt
  have hu := hv.mono fun y hy => hy.smooth_u.continuousAt
  have h1 := hE.hasEnd hn P.2 hv (δ.admissible P) (δ.lt _)
  rcases κ with _ | ⟨P', b'⟩
  · exfalso
    have h2 := (tendsto_atTop_of_hasEnd (isEndSign_sgn b) le_rfl (δ.pos _).le ha hu h1).comp (tendsto_polar hφ)
    have h3 : Tendsto (fun s : ℝ => B.a (X.polar φ (s, 0)) - c) atTop (𝓝 0) := (continuous_fst.tendsto _).comp (tendsto_ray h0 h)
    have h4 := (h3.add_const c).const_mul (sgn b)
    refine not_tendsto_nhds_of_tendsto_atTop h2 _ (h4.congr fun s => ?_)
    rw [sub_add_cancel]; rfl
  · have h2 := endRep_of_decay hΦ (δ.pos (some P')).le (hμ P' b') h
    have h3 := h2.hasEnd (isEndSign_sgn b') le_rfl hφ (loopRot_mem (rep_mem P'.1) _)
    have h4 := h1.unique le_rfl (δ.pos _).le (δ.lt _) (δ.pos _).le (δ.lt _) (isEndSign_sgn b) (isEndSign_sgn b') ha hu h3
    have h5 : P = P' := Subtype.ext h4.2
    have h6 : b = b' := by
      have := h4.1
      cases b <;> cases b' <;> simp [sgn_true, sgn_false] at this ⊢ <;> norm_num at this
    rw [h5, h6]

/-- A number of the circle in the form `e^{-2πiϑ}`, `ϑ ∈ [0, 1]`. -/
theorem exists_expPolar_circle {w : ℂ} (hw : ‖w‖ = 1) : ∃ ϑ ∈ Icc (0 : ℝ) 1, expPolar (0, ϑ) = w := by
  obtain ⟨⟨s, t⟩, hp⟩ := exists_expPolar (norm_pos_iff.1 (by rw [hw]; exact one_pos))
  have hs : s = 0 := by
    have h1 : Real.exp (-2 * Real.pi * s) = 1 := by rw [← hw, ← hp, GWMemoir.norm_expPolar]
    rw [Real.exp_eq_one_iff] at h1
    have := Real.pi_pos
    rcases mul_eq_zero.1 h1 with h | h
    · linarith
    · exact h
  subst hs
  refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
  rw [← hp, expPolar, expPolar, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨⌊t⌋, ?_⟩
  rw [← Int.self_sub_floor]; push_cast; ring

/-- **At an interface the phases of the two models differ by the matching angle.** -/
theorem exists_angle_iface (hB : B.IsCurveBuilding J) (hΦ : IsProperEmbedding E Φ) (δ : WeightSelector J) {z' : X.S} {φ' : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ z) (hφ' : X.IsHolChart φ' z') (hz : B.IsIface z z') {P : orbits H} {μ : orbits H → Bool → ℝ} (hμ : ∀ P b, δ.δ (some P) < μ P b)
    {S' C' c' m' : ℝ} {q' : Q} (h : DecaysOn S C (μ P true) False 0 fun p => neckRead Φ B.a B.u φ.symm p - neckModel Φ (some (P, true)) c m q p)
    (h' : DecaysOn S' C' (μ P false) False 0 fun p => neckRead Φ B.a B.u φ'.symm p - neckModel Φ (some (P, false)) c' m' q' p) :
    ∃ ϑ ∈ Icc (0 : ℝ) 1, (m' : S¹) = ((m + EndKind.wind (some (P, true)) * ϑ : ℝ) : S¹) ∧ ∃ r : Circle, (r : ℂ) = expPolar (0, ϑ) ∧ AngleNum X (B.angle z z') φ φ' z z' r := by
  obtain ⟨r, hr⟩ := exists_angleNum (hB.angle_iface _ _ hz) hφ hφ'
  obtain ⟨ϑ, hϑ, e⟩ := exists_expPolar_circle (Circle.norm_coe r)
  refine ⟨ϑ, hϑ, ?_, r, e.symm, hr⟩
  obtain ⟨v, hv⟩ := hφ.dφ_surjective 1
  obtain ⟨w, hw⟩ := hφ'.dφ_surjective r
  obtain ⟨q₁, h1, h2⟩ := hB.angle_match _ _ (v, w) ((hr v w).2 ⟨1, one_pos, by rw [hv, hw, one_mul, Complex.ofReal_one, one_mul]⟩)
  have g1 := endRep_of_decay hΦ (δ.pos (some P)).le (hμ P true) h
  have g2 := endRep_of_decay hΦ (δ.pos (some P)).le (hμ P false) h'
  have k1 := (g1.isDirLimit_iff (isEndSign_sgn true) le_rfl (δ.lt _) hφ one_pos (θ := 0) (by rw [hv]; simp)).1 h1
  have k2 := (g2.isDirLimit_iff (isEndSign_sgn false) le_rfl (δ.lt _) hφ' one_pos (θ := ϑ) (by rw [hw, ← e, expPolar, Complex.ofReal_one, one_mul]; congr 1; push_cast; ring)).1 h2
  rw [k1, loopRot_apply, loopRot_apply] at k2
  have k3 := (rep P.1).2.inj k2
  rw [← AddCircle.coe_add, ← AddCircle.coe_add] at k3
  have e1 : EndKind.wind (some (P, true)) = (P.1.k : ℤ) := by simp [EndKind.wind, sgnK]
  rw [e1]
  have k4 : (m' : S¹) = ((sgn false * P.1.k * ϑ + m' : ℝ) : S¹) - ((sgn false * P.1.k * ϑ : ℝ) : S¹) := by rw [← AddCircle.coe_sub]; congr 1; ring
  rw [k4, ← k3, ← AddCircle.coe_sub, sgn_false, sgn_true]
  congr 1; push_cast; ring

end SFT.Compactness
