import SFT.Building.PubLimNecks
import SFT.Building.NeckEnds

/-!
# The periodic orbits at the punctures of the limit

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 7.3 and 10.2.  `B_n → B` in the sense of `PubLim`, with a bound of the areas.

* `PubLim.Setup.neck_mem`, `PubLim.Setup.point_mem`: the necks at a puncture are mapped near the periodic orbit, in the coordinates.
* `PubLim.Setup.end_orbit`: half-cylinders of `B_n` which converge locally to an end with orbit `R` have orbit `R`.
* `PubLim.Setup.end_notMem`: they cannot be punctured discs around a point where the map of `B_n` is smooth.
* **`PubLim.Setup.orbit_near`**: the periodic orbits at the punctures of `B_n` are those of `B`.
* **`PubLim.Setup.glue`**: an interface pair of `B` between two floors which lie in the same floor of `B_n` is glued.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General NodalSurface SmallDiskStructure SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {m : ℕ} {H : StableHamiltonian E Q m} {J : H.CompatibleJ}
  {X : NodalSurface 0} {Z : ℕ → NodalSurface 0} {B : BuildingData H (NodedSurface.ofNodal X)} {Bn : ∀ n, BuildingData H (NodedSurface.ofNodal (Z n))}

theorem tendsto_expPolar_zero : Tendsto (fun s : ℝ => expPolar (s, 0)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [GWMemoir.norm_expPolar]
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]))

theorem exists_exp_lt {κ : ℝ} (hκ : 0 < κ) : ∃ S : ℝ, 0 < S ∧ ∀ s, S ≤ s → Real.exp (-2 * Real.pi * s) < κ := by
  have h1 : Tendsto (fun s : ℝ => Real.exp (-2 * Real.pi * s)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]))
  obtain ⟨S, hS⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hκ))
  exact ⟨max S 1, lt_max_of_lt_right one_pos, fun s hs => hS s ((le_max_left _ _).trans hs)⟩

/-- **A smooth function at a point**, in polar coordinates: `∂_s` is small far out. -/
theorem exists_ds_small {f : ℂ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) : ∃ S : ℝ, ∀ s, S ≤ s → ∀ t : ℝ, |fderiv ℝ (fun p : ℝ × ℝ => f (expPolar p)) (s, t) (1, 0)| ≤ 1 := by
  have h1 : ContinuousAt (fderiv ℝ f) 0 := (hf.fderiv_right (m := 0) (by simp)).continuousAt
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖fderiv ℝ f z‖ < ‖fderiv ℝ f 0‖ + 1 := h1.norm.eventually (gt_mem_nhds (lt_add_one _))
  have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℝ f z := ((hf.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
  obtain ⟨κ, hκ, h4⟩ := Metric.nhds_basis_ball.mem_iff.1 (h2.and h3)
  set K := ‖fderiv ℝ f 0‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have hpi := Real.pi_pos
  obtain ⟨S, -, hS⟩ := exists_exp_lt (lt_min hκ (show 0 < 1 / (K * (2 * Real.pi)) by positivity))
  refine ⟨S, fun s hs t => ?_⟩
  have h5 := hS s hs
  obtain ⟨h6, h7⟩ := h4 (show expPolar (s, t) ∈ ball (0 : ℂ) κ by rw [mem_ball_zero_iff, GWMemoir.norm_expPolar]; exact h5.trans_le (min_le_left _ _))
  have h8 : HasFDerivAt (fun p : ℝ × ℝ => f (expPolar p)) ((fderiv ℝ f (expPolar (s, t))).comp (expPolar (s, t) • areaPLin)) (s, t) := h7.hasFDerivAt.comp (s, t) (areaP_hasFDerivAt_expPolar (s, t))
  rw [h8.fderiv, ContinuousLinearMap.comp_apply, _root_.smul_apply]
  have h9 : ‖expPolar (s, t) • areaPLin (1, 0)‖ = Real.exp (-2 * Real.pi * s) * (2 * Real.pi) := by
    rw [norm_smul, GWMemoir.norm_expPolar, areaPLin_apply]
    congr 1
    simp [abs_of_pos hpi]
  rw [← Real.norm_eq_abs]
  refine ((fderiv ℝ f (expPolar (s, t))).le_opNorm _).trans ?_
  rw [h9]
  have h10 : Real.exp (-2 * Real.pi * s) ≤ 1 / (K * (2 * Real.pi)) := (h5.trans_le (min_le_right _ _)).le
  calc ‖fderiv ℝ f (expPolar (s, t))‖ * (Real.exp (-2 * Real.pi * s) * (2 * Real.pi)) ≤ K * (1 / (K * (2 * Real.pi)) * (2 * Real.pi)) := by gcongr
    _ = 1 := by field_simp

namespace PubLim

variable {P : PubLim (Zn := fun n => NodedSurface.ofNodal (Z n)) B Bn} {𝒟 : SmallDiskStructure X} {F : Set X.S} {l : SphereScale} {𝒰 : Ultrafilter ℕ}

namespace Setup

variable (S : P.Setup J 𝒟 F l 𝒰) [T2Space Q] [CompactSpace Q]
include S

/-! ## 1. The values near the periodic orbit -/

/-- **The neck at a puncture is mapped near the periodic orbit**, in the coordinate. -/
theorem neck_mem (hm : 2 ≤ m) (δ : WeightSequence J) (D : P.Deg 𝒟 F 𝒰) {x : General.nodalPts X} (hx : x.1 ∈ B.punct) {R : orbits H} (hR : B.orbit x.1 = some R) {γ : EmbeddedLoop E Q} (hγ : γ ∈ R.1.reps) {U : Set Q} (hU : IsOpen U)
    (hγU : ∀ t, γ.1 t ∈ U) : ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n in 𝒰, ∀ p : ℝ × ℝ, σ ≤ p.1 → (D.inp.c x n = 0 ∨ ‖D.inp.c x n‖ ≤ Real.exp (-2 * Real.pi * σ) * Real.exp (-2 * Real.pi * p.1)) → (Bn n).u ((D.inp.W x n).symm (expPolar p)) ∈ U := by
  obtain ⟨κ, hκ, hκ1, h1⟩ := S.exists_nbhd_mem hm δ hx hR hγ hU (range_subset_iff.2 hγU)
  have hκ4 : 0 < κ / 4 := by positivity
  obtain ⟨σ, hσ, h2⟩ := exists_exp_lt hκ4
  have C := D.neck x
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [h1, C.side.sup _ hκ4 (by linarith), C.side.target, S.neck_free C] with n a1 a2 a3 a4 p hp hc
  have hE := Real.exp_pos (-2 * Real.pi * p.1)
  have h3 : D.inp.c x n = 0 ∨ ‖D.inp.c x n‖ < κ / 4 * Real.exp (-2 * Real.pi * p.1) := hc.imp_right fun h => h.trans_lt (mul_lt_mul_of_pos_right (h2 σ le_rfl) hE)
  have h4 : expPolar p ∈ neckTarget (D.inp.c x n) := expPolar_mem (hσ.trans_le hp) (h3.imp_right fun h => h.trans_le (mul_le_of_le_one_left hE.le (by linarith)))
  have h5 : expPolar p ∈ (D.inp.W x n).target := by rw [a3]; exact h4
  refine a1 _ (PubMap.nbhd_mono (by linarith) (a2 _ ((D.inp.W x n).map_target h5) ?_ ?_)) (a4 _ h4 (expPolar_ne_zero p)).1 <;> rw [(D.inp.W x n).right_inv h5, GWMemoir.norm_expPolar]
  · exact h2 _ hp
  · exact h3

/-- **The punctured disc at a free puncture is mapped near the periodic orbit**, in the coordinate. -/
theorem point_mem (hm : 2 ≤ m) (δ : WeightSequence J) (D : P.Deg 𝒟 F 𝒰) {q : X.S} (hq : q ∉ General.nodalPts X) (hx : q ∈ B.punct) {R : orbits H} (hR : B.orbit q = some R) {γ : EmbeddedLoop E Q} (hγ : γ ∈ R.1.reps) {U : Set Q} (hU : IsOpen U)
    (hγU : ∀ t, γ.1 t ∈ U) : ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n in 𝒰, ∀ p : ℝ × ℝ, σ ≤ p.1 → (Bn n).u ((D.inp.coords q n).symm (expPolar p)) ∈ U := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := D.coord q hq
  obtain ⟨κ, hκ, hκ1, h6⟩ := S.exists_free_mem hm δ hx (P1soHolChart.isHolChart h1 h2 h3) (fun z h0 hz => ⟨(h5 z (by linarith)).1, fun h => (B.punct_subset_special h).elim (fun h => (h5 z (by linarith)).2 (norm_pos_iff.1 h0) (S.free_sub h)) (h5 z (by linarith)).1⟩)
    hR hγ hU (range_subset_iff.2 hγU)
  have hκ4 : 0 < κ / 4 := by positivity
  obtain ⟨σ, hσ, h7⟩ := exists_exp_lt hκ4
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [h6, (D.coords q hq).sup _ hκ4 (by linarith), (D.coords q hq).target, D.centre q hq] with n a1 a2 a3 a4 p hp
  have h8 : expPolar p ∈ (D.inp.coords q n).target := by rw [a3]; exact expPolar_mem (hσ.trans_le hp) (Or.inl rfl)
  have h9 := (D.inp.coords q n).right_inv h8
  rcases a2 _ ((D.inp.coords q n).map_target h8) (by rw [h9, GWMemoir.norm_expPolar]; exact h7 _ hp) (Or.inl rfl) with ⟨z, hz, h10⟩ | ⟨_, h10⟩
  · rw [← h10]; exact a1 z hz.1 (by linarith [hz.2])
  · refine absurd ?_ (expPolar_ne_zero p)
    rw [← h9, ← h10]; exact a4.2

/-! ## 2. Half-cylinders -/

section End

variable {W : ∀ n, OpenPartialHomeomorph (Z n).S ℂ} {σ : ℕ → ℝ} {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → Q}
  (C : CylLim 𝒰 J (fun n p => (Bn n).a ((W n).symm (expPolar p))) (fun n p => (Bn n).u ((W n).symm (expPolar p))) σ a u)
  (hW : ∀ᶠ n in 𝒰, P1soHolChart (Z n) (W n)) (hWt : ∀ᶠ n in 𝒰, (W n).target = neckTarget 0)
  (hp : ∀ᶠ n in 𝒰, ∀ z ∈ neckTarget 0, z ≠ 0 → (W n).symm z ∉ (Bn n).punct ∧ (W n).symm z ∉ General.nodalPts (Z n))
  {A : ℝ} (hA : ∀ n, (NodedSurface.ofNodal (Z n)).surfaceIntegral (pullOm H.om (Bn n).u) ≤ A)
  {R : orbits H} {γ : EmbeddedLoop E Q} {b : Bool} (hγ : γ ∈ R.1.reps) (hE : EndLimit b R.1 γ.1 a u)
  (hd : ∀ U : Set Q, IsOpen U → (∀ t, γ.1 t ∈ U) → ∃ S : ℝ, ∀ᶠ n in 𝒰, ∀ p : ℝ × ℝ, S ≤ p.1 → (Bn n).u ((W n).symm (expPolar p)) ∈ U)
include hW hWt hp hA

theorem end_cyl (hm : 2 ≤ m) (δ : WeightSequence J) : ∀ᶠ n in 𝒰, IsJCyl J (Ioi 0) (fun p => (Bn n).a ((W n).symm (expPolar p))) (fun p => (Bn n).u ((W n).symm (expPolar p))) ∧
    ∀ s₁ s₂ τ, 0 < s₁ → ∫ q in Icc s₁ s₂ ×ˢ Icc τ (τ + 1), cylOm H (fun p => (Bn n).u ((W n).symm (expPolar p))) q ≤ A := by
  filter_upwards [hW, hWt, hp] with n a1 a2 a3
  have h1 : ∀ p : ℝ × ℝ, p.1 ∈ Ioi (0 : ℝ) → expPolar p ∈ neckTarget 0 := fun p h => expPolar_mem h (Or.inl rfl)
  have h2 : ∀ p : ℝ × ℝ, p.1 ∈ Ioi (0 : ℝ) → expPolar p ∈ (W n).target ∧ (W n).symm (expPolar p) ∉ (Bn n).punct := fun p h => ⟨by rw [a2]; exact h1 p h, (a3 _ (h1 p h) (expPolar_ne_zero p)).1⟩
  exact ⟨(S.pub_n n).isJCyl_neck a1 h2, fun s₁ s₂ τ h => ((S.pub_n n).area_neck_le a1 h2 hm δ (fun p h => (a3 _ (h1 p h) (expPolar_ne_zero p)).2) (fun s hs => h.trans hs.1) τ).trans (hA n)⟩

include C hγ hE hd

/-- **The ends of `B_n` converge to trivial cylinders over `R`**, with one rate and one constant. -/
theorem end_decay (hm : 2 ≤ m) (δ : WeightSequence J) {N : ℕ} {Φ : Q → RN N} (hΦ : IsProperEmbedding E Φ) (hy : ∀ᶠ n in 𝒰, (W n).symm 0 ∈ (Bn n).punct) :
    (∀ᶠ n in 𝒰, ∃ b' R' γ', (Bn n).orbit ((W n).symm 0) = some R' ∧ γ' ∈ R'.1.reps ∧ EndLimit b' R'.1 γ'.1 (fun p => (Bn n).a ((W n).symm (expPolar p))) (fun p => (Bn n).u ((W n).symm (expPolar p)))) ∧
    ∃ μ, (δ.δ 0).δ R < μ ∧ ∃ S₁ M : ℝ, ∀ᶠ n in 𝒰, ∃ c k : ℝ, DecaysOn S₁ M μ False 0 fun p => (((Bn n).a ((W n).symm (expPolar p)), Φ ((Bn n).u ((W n).symm (expPolar p)))) : Tgt N) - stdEnd (loopR (Φ ∘ γ.1)) (sgn b * R.1.T) (sgnK b R.1.k) c k p := by
  have hcyl := S.end_cyl hW hWt hp hA hm δ
  obtain ⟨C₀, hC₀, hfar⟩ := exists_ds_bound_far (J := J) hm δ
  obtain ⟨L, s₀, hs₀, hL⟩ := C.exists_ds hE hΦ
  -- the ends of `B_n`
  have hend : ∀ᶠ n in 𝒰, ∃ b' R' γ', (Bn n).orbit ((W n).symm 0) = some R' ∧ γ' ∈ R'.1.reps ∧ EndLimit b' R'.1 γ'.1 (fun p => (Bn n).a ((W n).symm (expPolar p))) (fun p => (Bn n).u ((W n).symm (expPolar p))) := by
    filter_upwards [hy, hW, hWt] with n a1 a2 a3
    have h0 : (0 : ℂ) ∈ (W n).target := by rw [a3]; exact ⟨by simp, Or.inl rfl⟩
    obtain ⟨b', hb'⟩ := BuildingData.IsPubBuilding.exists_isSign a1
    obtain ⟨R', h1, γ', h2, h3⟩ := (S.pub_n n).exists_orbit hm δ hb' (P1soHolChart.isHolChart a2 ((W n).map_target h0) ((W n).right_inv h0))
    exact ⟨b', R', γ', h1, h2, h3⟩
  refine ⟨hend, C.exists_decay_end hm δ hγ hE hΦ (hcyl.mono fun n h => h.1) (hcyl.mono fun n h => h.2) (L₀ := L + C₀ * A + 2) (by
    filter_upwards [hcyl, hend, hL s₀ le_rfl] with n a1 ⟨b', R', γ', h1, h2, h3⟩ a3
    exact (hfar b' R' γ' _ _ A L s₀ h2 a1.1 h3 a1.2 hs₀ a3).frequently) hd⟩

/-- **The orbit at the punctures of `B_n`.** -/
theorem end_orbit (hm : 2 ≤ m) (δ : WeightSequence J) (hy : ∀ᶠ n in 𝒰, (W n).symm 0 ∈ (Bn n).punct) : ∀ᶠ n in 𝒰, (Bn n).orbit ((W n).symm 0) = some R := by
  obtain ⟨N, Φ, hΦ⟩ := (inferInstance : HasProperEmbedding E Q).exists_emb
  have hcyl := S.end_cyl hW hWt hp hA hm δ
  obtain ⟨hend, μ, hμ, S₁, M, hdec⟩ := S.end_decay C hW hWt hp hA hγ hE hd hm δ hΦ hy
  filter_upwards [hcyl, hend, hdec] with n a1 ⟨b', R', γ', h1, h2, h3⟩ ⟨c, k, h4⟩
  obtain ⟨μ', hμ', c', k', S', M', h5⟩ := exists_rate (S₁ := 1) hm R'.2 h2 a1.1 h3 (fun s₁ s₂ τ h => a1.2 s₁ s₂ τ (one_pos.trans_le h)) hΦ ((δ.δ 0).admissible R') ((δ.δ 0).lt _)
  have h6 : R.1 = R'.1 := orbit_eq_of_decay (X := NodedSurface.ofNodal (Z n)) (φ := W n) (x := (W n).symm 0) (a := (Bn n).a) (u := (Bn n).u) hΦ hγ h2 ((δ.δ 0).pos _).le hμ ((δ.δ 0).pos _).le hμ' h4 h5
  rw [h1, Subtype.ext h6]

/-- **The map of `B_n` cannot be smooth at the centres.** -/
theorem end_notMem (hm : 2 ≤ m) (δ : WeightSequence J) : ¬ ∀ᶠ n in 𝒰, (W n).symm 0 ∉ (Bn n).punct := fun hy => by
  obtain ⟨N, Φ, hΦ⟩ := (inferInstance : HasProperEmbedding E Q).exists_emb
  have hcyl := S.end_cyl hW hWt hp hA hm δ
  have hsm : ∀ᶠ n in 𝒰, ContDiffAt ℝ ∞ (fun z => (Bn n).a ((W n).symm z)) 0 := by
    filter_upwards [hy, hW, hWt] with n a1 a2 a3
    have h0 : (0 : ℂ) ∈ (W n).target := by rw [a3]; exact ⟨by simp, Or.inl rfl⟩
    exact contMDiffAt_iff_contDiffAt.1 (((S.pub_n n).smooth_a _ a1).comp (0 : ℂ) (a2.smooth_symm 0 h0))
  obtain ⟨μ, hμ, S₁, M, hdec⟩ := C.exists_decay_end hm δ hγ hE hΦ (hcyl.mono fun n h => h.1) (hcyl.mono fun n h => h.2) (L₀ := 1) (by
    filter_upwards [hsm] with n a1
    obtain ⟨s₁, hs₁⟩ := exists_ds_small a1
    exact ((eventually_ge_atTop s₁).mono fun s hs => hs₁ s hs).frequently) hd
  obtain ⟨n, a1, c, k, h4⟩ := (hsm.and hdec).exists
  have h5 := a1.continuousAt.tendsto.comp tendsto_expPolar_zero
  have h6 : ∀ᶠ s : ℝ in atTop, |(Bn n).a ((W n).symm (expPolar (s, 0))) - (sgn b * R.1.T * s + c)| ≤ 1 := by
    filter_upwards [eventually_gt_atTop S₁, (tendsto_exp_neg (((δ.δ 0).pos _).trans hμ) M).eventually (gt_mem_nhds one_pos)] with s h7 h8
    have h9 := h4.bound 0 (by norm_num) (s, 0) h7 False.elim
    rw [norm_iteratedFDeriv_zero] at h9
    exact ((Real.norm_eq_abs _).symm.trans_le (norm_fst_le (E := ℝ) (F := RN N) _)).trans (h9.trans h8.le)
  have h7 : ∀ᶠ s : ℝ in atTop, |(Bn n).a ((W n).symm (expPolar (s, 0))) - (Bn n).a ((W n).symm 0)| < 1 := by
    have := Metric.tendsto_nhds.1 h5 1 one_pos
    exact this
  have hT := R.1.T_pos
  have hsT : |sgn b * R.1.T| = R.1.T := by cases b <;> simp [sgn_true, sgn_false, abs_of_pos hT]
  obtain ⟨s, h8, h9, h10, h11⟩ := (h6.and (h7.and ((eventually_ge_atTop ((|(Bn n).a ((W n).symm 0) - c| + 3) / R.1.T)).and (eventually_ge_atTop 0)))).exists
  rw [div_le_iff₀ hT] at h10
  have h12 : |sgn b * R.1.T * s| = s * R.1.T := by rw [abs_mul, hsT, abs_of_nonneg h11, mul_comm]
  have h13 : sgn b * R.1.T * s = ((Bn n).a ((W n).symm 0) - c) - ((Bn n).a ((W n).symm (expPolar (s, 0))) - (sgn b * R.1.T * s + c)) + ((Bn n).a ((W n).symm (expPolar (s, 0))) - (Bn n).a ((W n).symm 0)) := by ring
  have h14 := (abs_add_le _ _).trans (add_le_add (abs_sub ((Bn n).a ((W n).symm 0) - c) ((Bn n).a ((W n).symm (expPolar (s, 0))) - (sgn b * R.1.T * s + c))) h9.le)
  rw [← h13, h12] at h14
  linarith

end End

/-! ## 3. The orbits and the interfaces -/

theorem isHolChart_disc (x : General.nodalPts X) : (NodedSurface.ofNodal X).IsHolChart (𝒟.chart x) x.1 := P1soHolChart.isHolChart ⟨(𝒟.hol x).smooth, (𝒟.hol x).smooth_symm, (𝒟.hol x).holo⟩ (𝒟.mem x) (𝒟.zero x)

/-- **The periodic orbits at the punctures of `B_n` are those of `B`.** -/
theorem orbit_near (hm : 2 ≤ m) (δ : WeightSequence J) (D : P.Deg 𝒟 F 𝒰) {A : ℝ} (hA : ∀ n, (NodedSurface.ofNodal (Z n)).surfaceIntegral (pullOm H.om (Bn n).u) ≤ A) {t : ∀ n, (Z n).S} {x : X.S} (h : Near D.inp.degeneration t x)
    (ht : ∀ᶠ n in 𝒰, t n ∈ (Bn n).punct) : ∀ᶠ n in 𝒰, (Bn n).orbit (t n) = B.orbit x := by
  have hx := S.mem_punct_of_near D h ht
  obtain ⟨b, hb⟩ := BuildingData.IsPubBuilding.exists_isSign hx
  obtain ⟨-, h1⟩ := S.punct_near D h ht
  rcases h1 with ⟨hxn, h1⟩ | ⟨hxn, h1⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := D.coord x hxn
    obtain ⟨R, hR, γ, hγ, hE⟩ := S.pub.exists_orbit hm δ hb (P1soHolChart.isHolChart a1 a2 a3)
    have h0 : ∀ᶠ n in 𝒰, (D.inp.coords x n).symm 0 = t n := by
      filter_upwards [D.centre x hxn, h1] with n b1 b2
      rw [b2, ← b1.2]; exact (D.inp.coords x n).left_inv b1.1
    have h2 := S.end_orbit (S.cylLim_point D hxn) (D.coords x hxn).hol (D.coords x hxn).target (S.point_free D hxn) hA hγ hE
      (fun U hU hγU => let ⟨σ, _, h⟩ := S.point_mem hm δ D hxn hx hR hγ hU hγU; ⟨σ, h⟩) hm δ (by filter_upwards [h0, ht] with n b1 b2; rw [b1]; exact b2)
    filter_upwards [h0, h2] with n b1 b2
    rw [← b1, b2, hR]
  · let x' : General.nodalPts X := ⟨x, hxn⟩
    have C := D.neck x'
    obtain ⟨R, hR, γ, hγ, hE⟩ := S.pub.exists_orbit hm δ hb (S.isHolChart_disc x')
    obtain ⟨hgl, hc⟩ := C.glued.resolve_left fun h => by obtain ⟨n, b1, b2⟩ := (h.and h1).exists; exact b2.1 b1.1
    have h0 : ∀ᶠ n in 𝒰, (D.inp.W x' n).symm 0 = t n := by
      filter_upwards [hgl, h1] with n b1 b2
      rw [b2.2]; exact b1.2.1
    have h2 := S.end_orbit (S.cylLim_neck D x') C.side.hol (C.side.target.mono fun n hn => by rw [hn, hc n]) ((S.neck_free C).mono fun n hn => by rwa [hc n] at hn) hA hγ hE
      (fun U hU hγU => let ⟨σ, _, h⟩ := S.neck_mem hm δ D (x := x') hx hR hγ hU hγU; ⟨σ, h.mono fun n hn p hp => hn p hp (Or.inl (hc n))⟩) hm δ (by filter_upwards [h0, ht] with n b1 b2; rw [b1]; exact b2)
    filter_upwards [h0, h2] with n b1 b2
    rw [← b1, b2, hR]

/-- **An interface pair between two floors of `B` which lie in the same floor of `B_n` is glued.** -/
theorem glue (hm : 2 ≤ m) (δ : WeightSequence J) (D : P.Deg 𝒟 F 𝒰) {A : ℝ} (hA : ∀ n, (NodedSurface.ofNodal (Z n)).surfaceIntegral (pullOm H.om (Bn n).u) ≤ A) {x : General.nodalPts X} (hi : B.IsIface x.1 (partner x).1)
    (hg : P.g (B.floor x.1 + 1) = P.g (B.floor x.1)) : ∀ᶠ n in 𝒰, P.gl n x.1 (partner x).1 ∧ D.inp.c x n ≠ 0 := by
  have C := D.neck x
  refine C.glued.resolve_right fun ⟨hgl, hc⟩ => ?_
  have hx : x.1 ∈ B.punct := Or.inl (Or.inr ⟨_, hi⟩)
  obtain ⟨b, hb⟩ := BuildingData.IsPubBuilding.exists_isSign hx
  obtain ⟨R, hR, γ, hγ, hE⟩ := S.pub.exists_orbit hm δ hb (S.isHolChart_disc x)
  refine S.end_notMem (S.cylLim_neck D x) C.side.hol (C.side.target.mono fun n hn => by rw [hn, hc n]) ((S.neck_free C).mono fun n hn => by rwa [hc n] at hn) hA hγ hE
      (fun U hU hγU => let ⟨σ, _, h⟩ := S.neck_mem hm δ D (x := x) hx hR hγ hU hγU; ⟨σ, h.mono fun n hn p hp => hn p hp (Or.inl (hc n))⟩) hm δ (hgl.mono fun n hn => ?_)
  obtain ⟨h1, h2, h3⟩ := hn
  rw [h2]
  have h1' : ¬ P.gl n (partner x).1 (partner (partner x)).1 := by rw [partner_partner]; exact fun h' => h1 ((S.map n).gl_symm _ _ h')
  have e1 := (S.map n).floor_pt S.w (S.floor_eq n) S.pub.floor_const (S.pub_n n).floor_const h1
  have e2 := (S.map n).floor_pt S.w (S.floor_eq n) S.pub.floor_const (S.pub_n n).floor_const h1'
  exact (S.pub_n n).notMem_punct (y := P.pt n (partner x).1) ⟨((S.map n).nodes_iff _).2 ⟨_, _, pair_mem x, h1, rfl⟩, by rw [e1, e2, hi.2, hg]⟩

end Setup

end PubLim

end SFT
