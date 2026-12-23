import GWMemoir.P1Hf5
import GWMemoir.P1Hs1

/-!
# The charts at a twisted nodal centre: small radii

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9.  The radius
conditions `P1hfOK` hold for every twist `T` for which the twisted centre `V` has area `∫ ω` on the
main sphere and `0` on the ghost sphere, `dV` is injective at the slice point `e₁`, and
`V(e₁) ≠ V(e₀), V(e₂)`, as soon as the radii are small.

* **`p1hf_exists_sep`**: a Möbius map with `m(e₀) = e₀` which moves `e₂` little and almost
  preserves a map `v` of area `∫ ω` moves `e₁` little.  A sequence without this property converges
  to a Möbius map `φ` with `v ∘ φ = v` and two fixed points, so `φ = 1`; or it converges to a
  constant off a point, and then `v` is constant.
* **`p1hf_exists_nod`**: a Möbius map which identifies the marked points of two glued spheres moves
  `e₂` little.
* **`p1hf_exists_sig`**: for `W` close to the identity in `C¹` near `e₁`, `y ↦ M_{T(y)}(W(y))`
  takes the value `V(e₁)` near `e₁` only at `e₁`.
* **`p1hf_ok_small`**: the radius conditions for small radii; `P1hfRad.mono`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "𝕊" => p1jcSph jStd

/-! ## 1. Points away from the node -/

lemma P1hfFar.mono {ρ ρ' : ℝ} {z : S2} (h : P1hfFar ρ z) (hle : ρ' ≤ ρ) : P1hfFar ρ' z :=
  h.imp id hle.trans

/-- A point `≠ e₂` stays away from `e₂`. -/
lemma p1hf_far_nhds {z : S2} (hz : z ≠ pt 2) : ∃ c > 0, ∀ᶠ y in 𝓝 z, P1hfFar c y := by
  by_cases h : z = -pt 2
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [(p1hf_isOpen_far 1).mem_nhds (show z ∈ _ from Or.inl h)] with y hy
    exact hy.imp id le_of_lt
  · have h0 : 0 < ‖nodeU_chart z‖ := by
      rw [norm_pos_iff]
      exact fun h0 => hz ((nodeSa_chi_eq_zero_iff h).1 h0)
    refine ⟨‖nodeU_chart z‖ / 2, by positivity, ?_⟩
    filter_upwards [(p1hf_isOpen_far (‖nodeU_chart z‖ / 2)).mem_nhds
      (show z ∈ _ from Or.inr (by linarith))] with y hy
    exact hy.imp id le_of_lt

lemma p1hf_far_tendsto {l : Ultrafilter ℕ} {ρ : ℕ → ℝ} (hρ : Tendsto ρ l (𝓝 0)) {y : ℕ → S2}
    {z : S2} (hy : Tendsto y l (𝓝 z)) (hz : z ≠ pt 2) :
    ∀ᶠ n in (l : Filter ℕ), P1hfFar (ρ n) (y n) := by
  obtain ⟨c, hc, h⟩ := p1hf_far_nhds hz
  filter_upwards [hy.eventually h, hρ.eventually (gt_mem_nhds hc)] with n h1 h2
  exact h1.mono h2.le

/-! ## 2. Möbius maps which almost preserve a map of degree one -/

section Sep

variable {v : S2 → S2} (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v)
  (hA : (𝕊).area omS2 v (pt 0) = p1soA)

include hv hA in
lemma p1hf_sm_reg : P1jcReg 𝕊 3 1 v := by
  have hcl : P1soClass sphere3 v := (p1hs_class_iff (pt 0)).2 hA
  let K := p1hsAt hv hcl nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
  have e : p1hsU K.C 0 = v := p1hsU_zero K.C
  have h1 := p1hsU_isHlocNear K.C 0
  rw [e] at h1
  exact ⟨hv.continuous, fun p hp => absurd hp (Set.notMem_empty p), fun x _ => h1 x⟩

include hv hA in
/-- **A Möbius map with a fixed point which preserves a map of area `∫ ω` is the identity.** -/
theorem p1hf_mob_id (φ : HolAutS2) (hφ : ∀ y, v (φ.φ y) = v y) {a : S2} (ha : φ.φ a = a) (y : S2) :
    φ.φ y = y := by
  have hK : ∀ a b : S2, p1soK 𝕊 a = p1soK 𝕊 b := fun a b =>
    p1soK_eq'.2 ((PreconnectedSpace.connectedComponent_eq_univ (X := S2) a).trans
      (PreconnectedSpace.connectedComponent_eq_univ (X := S2) b).symm)
  have hp : P1soPar 𝕊 (pt 0 : S2) fun z : S2 => z :=
    p1soG_par (k := 0) (ψ := (NodalSurface.Iso.refl 𝕊).φ) (NodalSurface.Iso.refl 𝕊).holo 0
  exact p1hc_fix_one (p1hfIso φ) hp le_rfl one_pos (by nlinarith [Real.pi_gt_three])
    (p1hf_sm_reg hv hA) hφ hA (hK a _) ha y (hK y _)

include hA in
lemma p1hf_not_const (c : S2) : ¬ ∀ z, v z = c := fun h => by
  have := p1so_area_const (X := 𝕊) (u := v) (pt 0) fun y _ => (h y).trans (h (pt 0)).symm
  exact p1soA_pos.ne' (hA.symm.trans this)

include hv hA in
/-- **Separation**: a Möbius map which fixes `e₀`, moves `e₂` by at most `ρ` and moves `e₁` by more
than `ε` changes `v` by at least `2κ` at some point away from the node. -/
theorem p1hf_exists_sep {ε : ℝ} (hε : 0 < ε) :
    ∃ t > 0, ∀ ρ, 0 < ρ → ρ ≤ t → ∀ m : HolAutS2, m.φ (pt 0) = pt 0 →
      dist (m.φ (pt 2)) (pt 2) ≤ ρ → dist (m.ψ (pt 2)) (pt 2) ≤ ρ → ε < dist (m.φ (pt 1)) (pt 1) →
      ∃ z, P1hfFar ρ z ∧ P1hfFar ρ (m.φ z) ∧ 2 * t ≤ dist (v (m.φ z)) (v z) := by
  by_contra hcon
  push Not at hcon
  choose ρ hρ0 hρ m hm0 hm2 hm2' hm1 hd using fun n : ℕ =>
    hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hl
  have hρt : Tendsto ρ l (𝓝 0) := squeeze_zero (fun n => (hρ0 n).le) hρ ht
  have hsm : ∀ {f : ℕ → S2}, (∀ n, dist (f n) (pt 2) ≤ ρ n) → Tendsto f l (𝓝 (pt 2)) :=
    fun h => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) h hρt)
  have h2 : Tendsto (fun n => (m n).φ (pt 2)) l (𝓝 (pt 2)) := hsm hm2
  have h0 : Tendsto (fun n => (m n).φ (pt 0)) l (𝓝 (pt 0)) := by
    simp only [hm0]; exact tendsto_const_nhds
  -- the limit of the values
  have key : ∀ (y : ℕ → S2) (z w : S2), Tendsto y l (𝓝 z) → z ≠ pt 2 →
      Tendsto (fun n => (m n).φ (y n)) l (𝓝 w) → w ≠ pt 2 → v w = v z := by
    intro y z w hy hz hw hw2
    have e1 : ∀ᶠ n in (l : Filter ℕ),
        dist (v ((m n).φ (y n))) (v (y n)) ≤ 2 * (1 / ((n : ℝ) + 1)) := by
      filter_upwards [p1hf_far_tendsto hρt hy hz, p1hf_far_tendsto hρt hw hw2] with n a1 a2
      exact (hd n _ a1 a2).le
    have e2 : Tendsto (fun n => dist (v ((m n).φ (y n))) (v (y n))) l (𝓝 (dist (v w) (v z))) :=
      ((hv.continuous.tendsto w).comp hw).dist ((hv.continuous.tendsto z).comp hy)
    have e3 : dist (v w) (v z) ≤ 2 * 0 := le_of_tendsto_of_tendsto e2 (ht.const_mul 2) e1
    exact dist_le_zero.1 (by simpa using e3)
  rcases p1pq_dich l m with ⟨φ, hφ⟩ | ⟨a, b, hab⟩
  · have f2 : φ.φ (pt 2) = pt 2 := tendsto_nhds_unique (hφ _ _ tendsto_const_nhds) h2
    have hid := p1hf_mob_id hv hA φ (fun y => by
      by_cases hy : y = pt 2
      · rw [hy, f2]
      · exact key _ y _ tendsto_const_nhds hy (hφ _ _ tendsto_const_nhds) fun e =>
          hy (p1prop_aut_injective φ (e.trans f2.symm))) f2
    have e1 : Tendsto (fun n => dist ((m n).φ (pt 1)) (pt 1)) l (𝓝 (dist (φ.φ (pt 1)) (pt 1))) :=
      (hφ _ _ tendsto_const_nhds).dist tendsto_const_nhds
    have e2 := ge_of_tendsto e1 (Eventually.of_forall fun n => (hm1 n).le)
    rw [hid, dist_self] at e2
    linarith
  · have h02 : pt 0 ≠ pt 2 := pt0_ne_pt2
    have h0a : pt 0 ≠ a → b = pt 0 := fun h => tendsto_nhds_unique (hab _ _ tendsto_const_nhds h) h0
    have h2a : pt 2 ≠ a → b = pt 2 := fun h => tendsto_nhds_unique (hab _ _ tendsto_const_nhds h) h2
    by_cases ha : a = pt 2
    · have hb : b = pt 0 := h0a (by rw [ha]; exact h02)
      subst ha hb
      exact p1hf_not_const hA (v (pt 0)) fun z => p1pq_const_of hv.continuous {pt 2} (fun z hz => by
        have hz' : z ≠ pt 2 := by simpa using hz
        exact (key _ z _ tendsto_const_nhds hz' (hab _ _ tendsto_const_nhds hz') h02).symm) z
    · have hb : b = pt 2 := h2a (Ne.symm ha)
      have ha0 : a = pt 0 := by
        by_contra hne
        exact h02 ((h0a (Ne.symm hne)).symm.trans hb)
      subst ha0 hb
      have hs := hab.symm
      exact p1hf_not_const hA (v (pt 0)) fun z => p1pq_const_of hv.continuous {pt 2} (fun z hz => by
        have hz' : z ≠ pt 2 := by simpa using hz
        have h3 : Tendsto (fun n => (m n).ψ z) l (𝓝 (pt 0)) := hs _ _ tendsto_const_nhds hz'
        refine key _ _ z h3 h02 ?_ hz'
        simp only [HolAutS2.right]
        exact tendsto_const_nhds) z

end Sep

/-! ## 3. The marked points of the glued spheres -/

lemma p1hf_c_tendsto {l : Ultrafilter ℕ} {a : ℕ → ℂ} (ha0 : ∀ n, a n ≠ 0)
    (ha : Tendsto a l (𝓝 0)) : Tendsto (fun n => nodeSa_c (a n)) l (𝓝 0) := p1pq_c_zero' ha0 ha

lemma p1hf_inv_tendsto {l : Ultrafilter ℕ} {c : ℕ → ℂ} (hc0 : ∀ n, c n ≠ 0)
    (hc : Tendsto c l (𝓝 0)) :
    Tendsto (fun n => nodeU_chart.symm (c n)⁻¹) l (𝓝 (-pt 2)) := by
  have h1 := ((t4kJ 0).continuous.tendsto _).comp (p1pq_chi_symm_tendsto hc)
  rw [p1ts_J_zero] at h1
  refine h1.congr fun n => ?_
  change t4kJ 0 (nodeU_chart.symm (c n)) = _
  rw [p1ts_J_chi (hc0 n), one_div]

/-- **A Möbius map which fixes `e₀` and carries the marked points `χ⁻¹(c)`, `χ⁻¹(-ic)` of one glued
sphere to those of another moves `e₂` little**, if both gluing parameters are small. -/
theorem p1hf_exists_nod {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ s > 0, ∀ a a' : ℂ, a ≠ 0 → ‖a‖ < s → a' ≠ 0 → ‖a'‖ < s → ∀ m : HolAutS2,
      m.φ (pt 0) = pt 0 → m.φ (nodeU_chart.symm (nodeSa_c a)) = nodeU_chart.symm (nodeSa_c a') →
      m.φ (nodeU_chart.symm (nodeSa_c a * -Complex.I)) =
        nodeU_chart.symm (nodeSa_c a' * -Complex.I) →
      dist (m.φ (pt 2)) (pt 2) ≤ ρ := by
  by_contra hcon
  push Not at hcon
  choose a a' ha0 ha ha0' ha' m h0 h1 h2 hd using fun n : ℕ =>
    hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have hat : Tendsto a l (𝓝 0) := squeeze_zero_norm (fun n => (ha n).le) ht
  have hat' : Tendsto a' l (𝓝 0) := squeeze_zero_norm (fun n => (ha' n).le) ht
  have hc := p1hf_c_tendsto ha0 hat
  have hc' := p1hf_c_tendsto ha0' hat'
  have hne : ∀ n, nodeSa_c (a n) ≠ 0 := fun n => nodeSa_c_ne_zero _
  have hne' : ∀ n, nodeSa_c (a' n) ≠ 0 := fun n => nodeSa_c_ne_zero _
  -- the rescaled maps
  let Ψ : ℕ → HolAutS2 := fun n => p1MAutComp (p1propScAut _ (hne n))
    (p1MAutComp (m n) (p1propScAut _ (inv_ne_zero (hne' n))))
  have hΨ : ∀ n (y : S2), (Ψ n).φ y = sdlJ_scale (nodeSa_c (a' n))⁻¹ (inv_ne_zero (hne' n))
      ((m n).φ (sdlJ_scale (nodeSa_c (a n)) (hne n) y)) := fun n y => rfl
  have e1 : ∀ n, (Ψ n).φ (nodeU_chart.symm 1) = nodeU_chart.symm 1 := fun n => by
    rw [hΨ, sdlJ_scale_chi, mul_one, h1, sdlJ_scale_chi, inv_mul_cancel₀ (hne' n)]
  have e2 : ∀ n, (Ψ n).φ (nodeU_chart.symm (-Complex.I)) = nodeU_chart.symm (-Complex.I) :=
    fun n => by
      rw [hΨ, sdlJ_scale_chi, h2, sdlJ_scale_chi, inv_mul_cancel_left₀ (hne' n)]
  have e3 : ∀ n, (Ψ n).φ (nodeU_chart.symm (nodeSa_c (a n))⁻¹) =
      nodeU_chart.symm (nodeSa_c (a' n))⁻¹ := fun n => by
    rw [hΨ, sdlJ_scale_chi, mul_inv_cancel₀ (hne n), nodeSa_chi_symm_one, h0,
      ← nodeSa_chi_symm_one, sdlJ_scale_chi, mul_one]
  have hinj : Injective (![nodeU_chart.symm 1, nodeU_chart.symm (-Complex.I), -pt 2] :
      Fin 3 → S2) := by
    refine p1so_inj3 (fun e => ?_) (nodeSa_chi_symm_ne _) (nodeSa_chi_symm_ne _)
    have := congrArg Complex.re (p1cd_chi_symm_inj e)
    simp at this
  obtain ⟨φ, hφ, hφ3⟩ := p1pq_cv_three (Φ := Ψ) (l := l)
    (x := fun n => ![nodeU_chart.symm 1, nodeU_chart.symm (-Complex.I),
      nodeU_chart.symm (nodeSa_c (a n))⁻¹]) hinj hinj
    (fun i => by
      fin_cases i
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact p1hf_inv_tendsto hne hc)
    (fun i => by
      fin_cases i
      · exact tendsto_const_nhds.congr fun n => (e1 n).symm
      · exact tendsto_const_nhds.congr fun n => (e2 n).symm
      · exact (p1hf_inv_tendsto hne' hc').congr fun n => (e3 n).symm)
  have hq : φ.φ (pt 2) ≠ -pt 2 := fun e =>
    nodeSa_pt2_ne_neg (p1prop_aut_injective φ (e.trans (hφ3 2).symm))
  have h4 : Tendsto (fun n => (Ψ n).φ (pt 2)) l (𝓝 (φ.φ (pt 2))) := hφ _ _ tendsto_const_nhds
  have h5 : Tendsto (fun n => nodeU_chart ((Ψ n).φ (pt 2))) l (𝓝 (nodeU_chart (φ.φ (pt 2)))) :=
    (nodeU_chart.continuousAt ((nodeSa_mem_chi_source_iff _).2 hq)).tendsto.comp h4
  have h6 := p1pq_chi_symm_tendsto (hc'.mul h5)
  rw [zero_mul, nodeSa_chi_symm_zero] at h6
  have h7 : Tendsto (fun n => (m n).φ (pt 2)) l (𝓝 (pt 2)) := by
    refine h6.congr' ?_
    filter_upwards [h4.eventually (isOpen_ne.mem_nhds hq)] with n hn
    rw [← sdlJ_scale_chi (hne' n), nodeSa_chi_symm_chi hn, hΨ, p1cls_scale_pt2,
      nodeTwo_scale_scale (hne' n) (inv_ne_zero (hne' n)),
      nodeTwo_scale_congr _ one_ne_zero (mul_inv_cancel₀ (hne' n))]
    by_cases hq' : (m n).φ (pt 2) = -pt 2
    · rw [hq', nodeTwo_scale_neg]
    · rw [← nodeSa_chi_symm_chi hq', sdlJ_scale_chi, one_mul]
  have h8 := ge_of_tendsto (h7.dist tendsto_const_nhds) (Eventually.of_forall fun n => (hd n).le)
  rw [dist_self] at h8
  linarith

/-! ## 4. The value at the slice point -/

section Sig

local notation "ψm" => extChartAt 𝓘(ℝ, E2) (-(pt 2 : S2))

variable (T : P1hdTw twoSpheres)

/-- `(p, q) ↦ M_{T(ψ⁻¹p)}(ψ⁻¹q)`, in the chart `ψ` at `-e₂`, with values in `ℝ³`. -/
def p1hfFc (p : E2 × E2) : E3 := (p1Mob (T.c (Sum.inl ((ψm).symm p.1))) ((ψm).symm p.2) : E3)

lemma p1hfFc_smooth : ContDiff ℝ ∞ (p1hfFc T) := by
  have hψ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (ψm).symm := fun x => p1ngA_contMDiffAt_symm x
  have h1 : ContMDiff 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2) ∞ fun p : E2 × E2 => (ψm).symm p.1 :=
    hψ.comp contDiff_fst.contMDiff
  have h2 : ContMDiff 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2) ∞ fun p : E2 × E2 => (ψm).symm p.2 :=
    hψ.comp contDiff_snd.contMDiff
  have h3 : ContMDiff 𝓘(ℝ, E2 × E2) p1I3 ∞ fun p : E2 × E2 => T.c (Sum.inl ((ψm).symm p.1)) :=
    (p1hf_smooth_inl T).comp h1
  have hco : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (Subtype.val : S2 → E3) := contMDiff_coe_sphere (n := 2)
  exact (hco.comp (contMDiff_p1Mob.comp (h3.prodMk h2))).contDiff

/-- An injective derivative bounds the distance of the values from below near the point. -/
lemma p1hf_lower {G : E2 → E3} {x₁ : E2} {L : E2 →L[ℝ] E3} (hG : HasFDerivAt G L x₁)
    (hL : Injective L) : ∃ c > 0, ∀ᶠ x in 𝓝 x₁, c * ‖x - x₁‖ ≤ ‖G x - G x₁‖ := by
  obtain ⟨K, hK, hKL⟩ := (L : E2 →ₗ[ℝ] E3).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL)
  have hK' : (0 : ℝ) < K := hK
  refine ⟨1 / (2 * K), by positivity, ?_⟩
  filter_upwards [hG.isLittleO.def (show (0 : ℝ) < 1 / (2 * K) by positivity)] with x hx
  have h1 : ‖x - x₁‖ ≤ K * ‖L (x - x₁)‖ := by
    have := hKL.le_mul_dist (x - x₁) 0
    simpa [dist_zero_right] using this
  have h2 : 1 / (K : ℝ) * ‖x - x₁‖ ≤ ‖L (x - x₁)‖ := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hK']
    linarith
  have h3 := norm_sub_norm_le (L (x - x₁)) (L (x - x₁) - (G x - G x₁))
  rw [sub_sub_cancel] at h3
  have h4 := norm_sub_rev (L (x - x₁)) (G x - G x₁)
  have h5 : 1 / (K : ℝ) * ‖x - x₁‖ = 1 / (2 * K) * ‖x - x₁‖ + 1 / (2 * K) * ‖x - x₁‖ := by
    field_simp; ring
  linarith

variable {T} in
/-- The derivative of `p ↦ V(ψ⁻¹p)` at the slice point is injective. -/
lemma p1hf_diag_inj
    (hinj : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z)) (pt 1))) :
    ∃ L : E2 →L[ℝ] E3, HasFDerivAt (fun p : E2 => p1hfFc T (p, p)) L (ψm (pt 1 : S2)) ∧
      Injective L := by
  set x₁ : E2 := ψm (pt 1 : S2) with hx₁
  have hx1 : (ψm).symm x₁ = pt 1 := p1ngA_symm_psi p1np_pt1_ne_pt2
  have hd : DifferentiableAt ℝ (fun p : E2 => p1hfFc T (p, p)) x₁ :=
    (((p1hfFc_smooth T).comp (contDiff_id.prodMk contDiff_id)).differentiable (by simp)) x₁
  refine ⟨_, hd.hasFDerivAt, ?_⟩
  have hv : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z)) (pt 1) :=
    (contMDiffAt_inl_iff.1 (p1hfV_smooth T (Sum.inl (pt 1)))).mdifferentiableAt (by simp)
  have hψ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm).symm x₁ :=
    (p1ngA_contMDiffAt_symm x₁).mdifferentiableAt (by simp)
  have hψ' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm) (pt 1 : S2) :=
    (p1ngA_contMDiffAt_psi p1np_pt1_ne_pt2).mdifferentiableAt (by simp)
  have hco : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3)
      (p1hfV T (Sum.inl (pt 1))) :=
    ((contMDiff_coe_sphere (n := 2) (m := ∞)) _).mdifferentiableAt (by simp)
  -- the chart is a local inverse
  have i1 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm).symm x₁) := by
    have hψ1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm) ((ψm).symm x₁) := by rw [hx1]; exact hψ'
    have e := mfderiv_comp x₁ hψ1 hψ
    have e' : (ψm) ∘ (ψm).symm = (id : E2 → E2) := funext p1ngA_psi_symm
    rw [e', mfderiv_id] at e
    intro a b hab
    have h1 := congrArg (fun L : E2 →L[ℝ] E2 => L a) e
    have h2 := congrArg (fun L : E2 →L[ℝ] E2 => L b) e
    exact h1.trans ((congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm) ((ψm).symm x₁)) hab).trans h2.symm)
  have hv1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z))
      ((ψm).symm x₁) := by rw [hx1]; exact hv
  have hco1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3)
      (((fun z : S2 => p1hfV T (Sum.inl z)) ∘ (ψm).symm) x₁) := by
    change MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3)
      (p1hfV T (Sum.inl ((ψm).symm x₁)))
    rw [hx1]; exact hco
  have i2 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z))
      ((ψm).symm x₁)) := by rw [hx1]; exact hinj
  have e1 := mfderiv_comp x₁ hv1 hψ
  have e2 := mfderiv_comp x₁ hco1 (hv1.comp x₁ hψ)
  have e3 : (Subtype.val : S2 → E3) ∘ ((fun z : S2 => p1hfV T (Sum.inl z)) ∘ (ψm).symm) =
      fun p : E2 => p1hfFc T (p, p) := rfl
  rw [e3, mfderiv_eq_fderiv] at e2
  intro a b hab
  have h1 := congrArg (fun L : E2 →L[ℝ] E3 => L a) e2
  have h2 := congrArg (fun L : E2 →L[ℝ] E3 => L b) e2
  have h3 := (h1.symm.trans hab).trans h2
  have h4 := mfderiv_coe_sphere_injective (n := 2) _ h3
  have h5 := congrArg (fun L : E2 →L[ℝ] E2 => L a) e1
  have h6 := congrArg (fun L : E2 →L[ℝ] E2 => L b) e1
  exact i1 (i2 ((h5.symm.trans h4).trans h6))

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **The slice point is determined by the value**: for small sections the map
`y ↦ M_{T(y)}(exp_{u₀}(η)(y))` takes the value `V(e₁)` near `e₁` only at `e₁`. -/
theorem p1hf_exists_sig (hs0 : ∀ j, 0 ≤ A.s0 j) {T : P1hdTw twoSpheres}
    (hinj : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z)) (pt 1))) :
    ∃ ε > 0, ∃ r > 0, ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r → ∀ z : S2, dist z (pt 1) ≤ ε →
      p1hfMap0 T (p1NEta hA δ h0 hmono hD x) (Sum.inl z) = p1hfV T (Sum.inl (pt 1)) →
      z = pt 1 := by
  obtain ⟨L, hL, hLi⟩ := p1hf_diag_inj hinj
  set x₁ : E2 := ψm (pt 1 : S2) with hx₁
  have hx1 : (ψm).symm x₁ = pt 1 := p1ngA_symm_psi p1np_pt1_ne_pt2
  have hn1 : ‖x₁‖ = 2 := p1np_norm_psi_pt1
  obtain ⟨c, hc, hlow⟩ := p1hf_lower hL hLi
  obtain ⟨K, U, hU, hLip⟩ := ((p1hfFc_smooth T).contDiffAt (x := (x₁, x₁))).of_le
    (show (1 : WithTop ℕ∞) ≤ ∞ by simp) |>.exists_lipschitzOnWith
  obtain ⟨t, ht, htU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨t', ht', hlow'⟩ := Metric.eventually_nhds_iff.1 hlow
  have hK0 : (0 : ℝ) ≤ K := K.2
  set ε₁ : ℝ := min 1 (c / (2 * (K + 1))) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min one_pos (by positivity)
  have hKε : K * ε₁ < c := by
    have h1 : ε₁ ≤ c / (2 * (K + 1)) := min_le_right _ _
    have h2 : K * ε₁ ≤ K * (c / (2 * (K + 1))) := mul_le_mul_of_nonneg_left h1 hK0
    have h3 : K * (c / (2 * (K + 1))) < c := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  obtain ⟨r, hr, hfar⟩ := p1np_exists_far4 hA δ h0 hmono hs0 hε₁0
  -- the neighbourhood of `e₁`
  have hcψ : ContinuousAt (ψm) (pt 1 : S2) := (p1ngA_contMDiffAt_psi p1np_pt1_ne_pt2).continuousAt
  have hnb : ∀ᶠ z in 𝓝 (pt 1 : S2), dist (ψm z) x₁ < min (min (t / 2) t') 1 ∧ z ≠ pt 2 :=
    (hcψ.eventually (ball_mem_nhds _ (lt_min (lt_min (half_pos ht) ht') one_pos))).and
      (isOpen_ne.mem_nhds p1np_pt1_ne_pt2)
  obtain ⟨ε, hε, hεz⟩ := Metric.eventually_nhds_iff.1 hnb
  refine ⟨ε / 2, half_pos hε, r, hr, fun x hx z hz hval => ?_⟩
  obtain ⟨hzd, hz2⟩ := hεz (hz.trans_lt (by linarith))
  obtain ⟨hcs, -, hrep, hσ⟩ := p1NEta_spec hA δ h0 hmono hD x
  have hf := hfar _ x.1 hcs hrep hx
  set η := p1NEta hA δ h0 hmono hD x with hη
  set W : S2 → S2 := fun y : S2 => p1NPre p1NLoc η (Sum.inl y) with hW
  have hW1 : W (pt 1) = pt 1 := by
    change p1NLoc.ex ⟨p1NFold (Sum.inl (pt 1)), η (Sum.inl (pt 1))⟩ = pt 1
    rw [hσ]
    exact p1NLoc.ex_zero _
  set p : E2 := ψm z with hp
  have hpz : (ψm).symm p = z := p1ngA_symm_psi hz2
  have hd1 : ‖p - x₁‖ < min (min (t / 2) t') 1 := by rw [← dist_eq_norm]; exact hzd
  have hd2 := hd1.trans_le (min_le_right _ _)
  have hd3 := hd1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hd4 := hd1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hps : p ∈ closedBall (0 : E2) 4 := by
    rw [mem_closedBall_zero_iff]
    have := norm_le_norm_add_norm_sub' p x₁
    linarith
  have hx₁s : x₁ ∈ closedBall (0 : E2) 4 := by rw [mem_closedBall_zero_iff]; linarith
  have hV1 : p1ngV W x₁ = x₁ := by
    change ψm (W ((ψm).symm x₁)) = _
    rw [hx1, hW1]
  -- `V - id` is Lipschitz with a small constant
  have hder : ∀ y ∈ closedBall (0 : E2) 4,
      HasFDerivWithinAt (fun y => p1ngV W y - y)
        (fderiv ℝ (p1ngV W) y - ContinuousLinearMap.id ℝ E2) (closedBall (0 : E2) 4) y :=
    fun y hy => (((hf y (mem_closedBall_zero_iff.1 hy)).2.2.1.hasFDerivAt).sub
      (hasFDerivAt_id y)).hasFDerivWithinAt
  have hbd : ∀ y ∈ closedBall (0 : E2) 4,
      ‖fderiv ℝ (p1ngV W) y - ContinuousLinearMap.id ℝ E2‖ ≤ ε₁ :=
    fun y hy => (hf y (mem_closedBall_zero_iff.1 hy)).2.2.2.le
  have hVL := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd
    (convex_closedBall (0 : E2) 4) hx₁s hps
  simp only [hV1, sub_self, sub_zero] at hVL
  -- the values in the chart
  have hWz : (ψm).symm (p1ngV W p) = W z := by
    change (ψm).symm (ψm (W ((ψm).symm p))) = _
    rw [hpz]
    refine p1ngA_symm_psi ?_
    have := (hf p (mem_closedBall_zero_iff.1 hps)).1
    rw [hpz] at this
    exact this
  have hF1 : p1hfFc T (p, p1ngV W p) = p1hfFc T (x₁, x₁) := by
    change (p1Mob (T.c (Sum.inl ((ψm).symm p))) ((ψm).symm (p1ngV W p)) : E3) =
      (p1Mob (T.c (Sum.inl ((ψm).symm x₁))) ((ψm).symm x₁) : E3)
    rw [hWz, hpz, hx1]
    exact congrArg Subtype.val hval
  have hε₁1 : ε₁ ≤ 1 := min_le_left _ _
  have hm1 : (p, p) ∈ U := htU (by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm]
    exact ⟨by linarith, by linarith⟩)
  have hm2 : (p, p1ngV W p) ∈ U := htU (by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    refine ⟨by linarith, ?_⟩
    have h1 : p1ngV W p - x₁ = (p1ngV W p - p) + (p - x₁) := by abel
    change ‖p1ngV W p - x₁‖ < t
    rw [h1]
    have h2 := norm_add_le (p1ngV W p - p) (p - x₁)
    nlinarith [norm_nonneg (p - x₁)])
  have h1 := hlow' (show dist p x₁ < t' by rw [dist_eq_norm]; exact hd4)
  have h2 := hLip.dist_le_mul _ hm1 _ hm2
  rw [hF1, dist_eq_norm, Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _),
    norm_sub_rev p] at h2
  have h3 : c * ‖p - x₁‖ ≤ K * ε₁ * ‖p - x₁‖ := by
    refine (h1.trans h2).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hVL hK0
  have h4 : ‖p - x₁‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖p - x₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    exact absurd (le_of_mul_le_mul_right h3 hpos) (not_le.2 hKε)
  have h5 : p = x₁ := sub_eq_zero.1 (norm_eq_zero.1 h4)
  rw [← hpz, h5, hx1]

end Sig

/-! ## 5. The modulus of continuity of the twist -/

/-- `M_{T(y)}` is uniformly continuous, uniformly in `y`. -/
theorem p1hf_exists_mod (T : P1hdTw twoSpheres) {κ : ℝ} (hκ : 0 < κ) :
    ∃ e > 0, ∀ (y : twoSpheres.S) (w w' : S2), dist w w' < e →
      dist (p1Mob (T.c y) w) (p1Mob (T.c y) w') < κ := by
  have key : ∀ c : S2 → p1Conf3, Continuous c → ∃ e > 0, ∀ y w w' : S2, dist w w' < e →
      dist (p1Mob (c y) w) (p1Mob (c y) w') < κ := fun c hc => by
    have h1 : Continuous ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
        fun q : S2 × S2 => ((c q.1, q.2) : p1Conf3 × S2)) :=
      contMDiff_p1Mob.continuous.comp ((hc.comp continuous_fst).prodMk continuous_snd)
    obtain ⟨e, he, h⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous h1) κ hκ
    refine ⟨e, he, fun y w w' hw => h (a := (y, w)) (b := (y, w')) ?_⟩
    rw [Prod.dist_eq, dist_self]
    exact max_lt he hw
  obtain ⟨e₁, he₁, h₁⟩ := key _ (p1hf_smooth_inl T).continuous
  obtain ⟨e₂, he₂, h₂⟩ := key _ (p1hf_smooth_inr T).continuous
  refine ⟨min e₁ e₂, lt_min he₁ he₂, ?_⟩
  rintro (y | y) w w' hw
  · exact h₁ y w w' (hw.trans_le (min_le_left _ _))
  · exact h₂ y w w' (hw.trans_le (min_le_right _ _))

/-! ## 6. The radius conditions for small radii -/

section Small

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}

/-- **The radius conditions pass to smaller radii.** -/
theorem P1hfRad.mono {D : P1hfDat} {κ e ε : ℝ} (h : P1hfRad hA δ h0 hmono hD D κ e ε) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hr' : r ≤ D.r) (hs' : s ≤ D.s) :
    P1hfRad hA δ h0 hmono hD { D with r := r, pos := hr, s := s, spos := hs } κ e ε where
  rad := h.rad.mono hr hr'
  wt := h.wt
  cls_main := h.cls_main
  cls_ghost := h.cls_ghost
  inj := h.inj
  val0 := h.val0
  val2 := h.val2
  len := h.len
  flat := h.flat
  thin a ha0 ha := h.thin a ha0 (ha.trans_le hs')
  κpos := h.κpos
  κle := h.κle
  mod := h.mod
  clo0 x hx := h.clo0 x (hx.trans_le hr')
  clo hβ a ha0 ha x hx := h.clo hβ a ha0 (ha.trans_le hs') x (hx.trans_le hr')
  far := h.far
  sig x hx := h.sig x (hx.trans_le hr')
  sep := h.sep
  nod a a' ha0 ha ha0' ha' := h.nod a a' ha0 (ha.trans_le hs') ha0' (ha'.trans_le hs')

theorem P1hfOK.mono {D : P1hfDat} (h : P1hfOK hA δ h0 hmono hD D) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) (hr' : r ≤ D.r) (hs' : s ≤ D.s) :
    P1hfOK hA δ h0 hmono hD { D with r := r, pos := hr, s := s, spos := hs } :=
  let ⟨κ, e, ε, h⟩ := h
  ⟨κ, e, ε, h.mono hr hs hr' hs'⟩

variable (hA δ h0 hmono hD) in
/-- **The radius conditions hold for small radii**, for every twist `T` for which the twisted centre
`V` has area `∫ ω` on the main sphere and `0` on the ghost sphere, `dV` is injective at `e₁`, and
`V(e₁) ≠ V(e₀), V(e₂)`. -/
theorem p1hf_ok_small (hs0 : ∀ j, 1 ≤ A.s0 j) (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi)
    (T : P1hdTw twoSpheres) (lab : Fin 3)
    (hm : twoSpheres.area omS2 (p1hfV T) (Sum.inl (pt 0)) = p1soA)
    (hg : twoSpheres.area omS2 (p1hfV T) (Sum.inr (pt 0)) = 0)
    (hinj : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z)) (pt 1)))
    (hv0 : p1hfV T (Sum.inl (pt 1)) ≠ p1hfV T (Sum.inl (pt 0)))
    (hv2 : p1hfV T (Sum.inl (pt 1)) ≠ p1hfV T (Sum.inl (pt 2))) :
    ∃ (s₁ : ℝ) (r₀ : ℝ) (_ : 0 < r₀), ∀ (r s : ℝ) (hr : 0 < r) (hs : 0 < s), r ≤ r₀ → s ≤ r₀ →
      P1hfOK hA δ h0 hmono hD
        { A := T, lab := lab, r := r, pos := hr, s := s, spos := hs, s₁ := s₁ } := by
  have hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun z : S2 => p1hfV T (Sum.inl z) := fun z =>
    contMDiffAt_inl_iff.1 (p1hfV_smooth T (Sum.inl z))
  have hA1 : (𝕊).area omS2 (fun z : S2 => p1hfV T (Sum.inl z)) (pt 0) = p1soA := by
    rw [← p1hf_area_inl (fun y => (p1hfV_smooth T y).of_le (by simp)) (pt 0)]
    exact hm
  obtain ⟨r₁, h₁⟩ := p1nf_exists_rad hA δ h0 hmono hD hs0 hδ0 hδ p1Std
  obtain ⟨ε', hε', r₂, hr₂, hsig⟩ := p1hf_exists_sig hA δ h0 hmono hD
    (fun j => zero_le_one.trans (hs0 j)) hinj
  -- the disc at `e₁` stays away from the node
  obtain ⟨c, hc, hfar⟩ := p1hf_far_nhds p1np_pt1_ne_pt2
  obtain ⟨ε'', hε'', hfar'⟩ := Metric.eventually_nhds_iff.1 hfar
  set ε := min ε' (ε'' / 2) with hεdef
  have hε : 0 < ε := lt_min hε' (half_pos hε'')
  obtain ⟨t, ht, hsep⟩ := p1hf_exists_sep hv hA1 hε
  obtain ⟨ρ₁, hρ₁⟩ := p1hf_exists_flat T
  -- the length `s₁`
  set ρ₂ := min (min ρ₁ c) t with hρ₂
  have hρ₂0 : 0 < ρ₂ := lt_min (lt_min hρ₁.pos hc) ht
  obtain ⟨s₁, hs₁, hs₁ρ⟩ : ∃ s₁, 0 ≤ s₁ ∧ p1hfRho s₁ ≤ ρ₂ := by
    refine ⟨max 0 (-Real.log ρ₂), le_max_left _ _, ?_⟩
    rw [p1hfRho, ← Real.le_log_iff_exp_le hρ₂0]
    have h1 := le_max_right 0 (-Real.log ρ₂)
    have h2 := le_max_left 0 (-Real.log ρ₂)
    nlinarith [Real.pi_gt_three]
  have hρ : 0 < p1hfRho s₁ := p1hfRho_pos s₁
  set κ := min t 1 with hκdef
  have hκ : 0 < κ := lt_min ht one_pos
  obtain ⟨e, he, hmod⟩ := p1hf_exists_mod T hκ
  obtain ⟨r₃, hr₃, hclo0⟩ := p1c7_eta_close hA δ h0 hmono hD p1NLoc he
  obtain ⟨r₄, hr₄, hclo⟩ := p1c8_eta_gl_close hA δ h0 hmono hD (half_pos he)
  obtain ⟨s₂, hs₂, hnod⟩ := p1hf_exists_nod hρ
  obtain ⟨s₃, hs₃, hlen⟩ := Neck.Trans257.germ257_len_ge (2 * (s₁ + 1))
  refine ⟨s₁, min (min (min r₁ r₂) (min r₃ r₄)) (min s₂ s₃),
    lt_min (lt_min (lt_min h₁.pos hr₂) (lt_min hr₃ hr₄)) (lt_min hs₂ hs₃),
    fun r s hr hs hrr hss => ⟨κ, e, ε, ?_⟩⟩
  have b1 : r ≤ r₁ :=
    hrr.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have b2 : r ≤ r₂ :=
    hrr.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have b3 : r ≤ r₃ :=
    hrr.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have b4 : r ≤ r₄ :=
    hrr.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have c4 : s ≤ r₄ :=
    hss.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have c2 : s ≤ s₂ := hss.trans ((min_le_right _ _).trans (min_le_left _ _))
  have c3 : s ≤ s₃ := hss.trans ((min_le_right _ _).trans (min_le_right _ _))
  exact
    { rad := h₁.mono hr b1
      wt := hδ
      cls_main := hm
      cls_ghost := hg
      inj := hinj
      val0 := hv0
      val2 := hv2
      len := hs₁
      flat := hρ₁.mono hρ (hs₁ρ.trans ((min_le_left _ _).trans (min_le_left _ _)))
      thin := fun a ha0 ha => by
        have := hlen a ha0 (ha.trans_le c3)
        linarith
      κpos := hκ
      κle := min_le_right _ _
      mod := hmod
      clo0 := fun x hx y => hclo0 x (hx.trans_le b3) y
      clo := fun hβ a ha0 ha x hx y => hclo hβ a ha0 (ha.trans_le c4) x (hx.trans_le b4) y
      far := fun z hz => (hfar' (hz.trans_lt ((min_le_right _ _).trans_lt (by linarith)))).mono
        (hs₁ρ.trans ((min_le_left _ _).trans (min_le_right _ _)))
      sig := fun x hx z hz => hsig x (hx.trans_le b2) z (hz.trans (min_le_left _ _))
      sep := fun m m0 m2 m2' m1 => by
        obtain ⟨z, a1, a2, a3⟩ := hsep _ hρ (hs₁ρ.trans (min_le_right _ _)) m m0 m2 m2' m1
        exact ⟨z, a1, a2, (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two).trans a3⟩
      nod := fun a a' ha0 ha ha0' ha' m m0 m1 m2 =>
        hnod a a' ha0 (ha.trans_le c2) ha0' (ha'.trans_le c2) m m0 m1 m2 }

end Small

end GWMemoir
