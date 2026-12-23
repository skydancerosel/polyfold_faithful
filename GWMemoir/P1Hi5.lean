import GWMemoir.P1Hi4

/-!
# Charts of a uniform size along the centres of a stable map: one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and Theorem
3.13.  Let `u` be a stable map with one node, of class `(3, δ₀)`, on two spheres.  The conditions
`P1hfOK` of a chart at a twisted centre `T · u₀` hold for small radii; here the radius of the sections is
bounded below for all centres `T · u₀` with `u = T · ex_{u₀}(η)`, `T` with values in a compact set and
`η` small.

* **`p1hi_mob_id`**, **`p1hi_exists_sep`**: the separation property of `GWMemoir.p1hf_exists_sep` for a
  map of class `(3, δ₀)`; `p1hi_sep_near`: it passes to the maps nearby;
* **`p1hi_sig`**: the slice condition with constants which depend on `T` only through a compact set
  and through a lower bound for `|u(z) - u(e₁)|`; `p1hi_dinj`: such a bound makes the derivative
  injective;
* **`p1hi_ok_unif`**: the uniform radius.  The bound of the gluing parameter depends on `T`;
* **`p1hi_in_chart`**: if `u = B · ex_{u₀}(η_x)` for some twist `B` and some `x`, there is a chart
  whose image contains `u`, over `a = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "ψm" => extChartAt 𝓘(ℝ, E2) (-(pt 2 : S2))

/-! ## 1. Separation at a stable map -/

section Sep

variable {u : S22 → S2} {d : ℝ} (hreg : P1jcReg twoSpheres 3 d u) (hd : 0 < d)
  (hd' : d ≤ 2 * Real.pi) (hmain : twoSpheres.area omS2 u (Sum.inl (pt 0)) = p1soA)

include hreg hd hd' hmain in
/-- **A Möbius map which fixes the marked point and the node of the main sphere and preserves the
map `u` there is the identity.** -/
theorem p1hi_mob_id (φ : HolAutS2) (hφ : ∀ y, u (Sum.inl (φ.φ y)) = u (Sum.inl y))
    (h0 : φ.φ (pt 0) = pt 0) (h2 : φ.φ (pt 2) = pt 2) (y : S2) : φ.φ y = y := by
  have hq0 : φ.φ (pt 1) ≠ pt 0 := fun h => p1hd_pt_ne (by decide)
    (p1prop_aut_injective φ (h.trans h0.symm))
  have hq2 : φ.φ (pt 1) ≠ pt 2 := fun h => p1hd_pt_ne (by decide)
    (p1prop_aut_injective φ (h.trans h2.symm))
  have e : ∀ y, p1nnMu (φ.φ (pt 1)) hq0 hq2 y = φ.φ y := fun y =>
    (congrFun (p1Mob_unique (p1nnConf (φ.φ (pt 1)) hq0 hq2) φ (fun i => by
      fin_cases i
      · exact h0
      · rfl
      · exact h2)) y).symm
  have hreg' : P1jcReg (p1NDom0 0) 3 d u := ⟨hreg.1, hreg.2, hreg.3⟩
  have h := p1hc_fix_one (p1nnDom 0 (φ.φ (pt 1)) hq0 hq2) (p1hf_par_main 0) le_rfl hd hd' hreg'
    (fun y => by
      rcases y with y | y
      · change u (Sum.inl (p1nnMu _ hq0 hq2 y)) = _
        rw [e, hφ]
      · rfl) hmain (a := (Sum.inl (pt 0) : S22)) rfl (congrArg Sum.inl ((e _).trans h0))
    (Sum.inl y : S22) (p1soK_eq'.2 (p1hf_inl_comp y (pt 0)))
  exact (e y).symm.trans (Sum.inl_injective h)

include hmain in
lemma p1hi_not_const (c : S2) : ¬ ∀ z : S2, u (Sum.inl z) = c := fun h => by
  have h1 := p1so_area_const (X := twoSpheres) (u := u) (Sum.inl (pt 0)) fun y hy => by
    have h1 : y ∈ connectedComponent (Sum.inl (pt 0) : S22) := hy
    rw [connectedComponent_inl] at h1
    obtain ⟨z, rfl⟩ := h1
    exact (h z).trans (h (pt 0)).symm
  exact p1soA_pos.ne' (hmain.symm.trans h1)

include hreg hd hd' hmain in
/-- **Separation at a stable map**: a Möbius map which fixes `e₀`, moves `e₂` by at most `ρ` and
moves `e₁` by more than `ε` changes `u` on the main sphere by at least `2t` at some point away from
the node. -/
theorem p1hi_exists_sep {ε : ℝ} (hε : 0 < ε) :
    ∃ t > 0, ∀ ρ, 0 < ρ → ρ ≤ t → ∀ m : HolAutS2, m.φ (pt 0) = pt 0 →
      dist (m.φ (pt 2)) (pt 2) ≤ ρ → dist (m.ψ (pt 2)) (pt 2) ≤ ρ → ε < dist (m.φ (pt 1)) (pt 1) →
      ∃ z, P1hfFar ρ z ∧ P1hfFar ρ (m.φ z) ∧
        2 * t ≤ dist (u (Sum.inl (m.φ z))) (u (Sum.inl z)) := by
  have hvc : Continuous fun z : S2 => u (Sum.inl z) := hreg.continuous.comp continuous_inl
  set v : S2 → S2 := fun z => u (Sum.inl z) with hv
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
  have key : ∀ (y : ℕ → S2) (z w : S2), Tendsto y l (𝓝 z) → z ≠ pt 2 →
      Tendsto (fun n => (m n).φ (y n)) l (𝓝 w) → w ≠ pt 2 → v w = v z := by
    intro y z w hy hz hw hw2
    have e1 : ∀ᶠ n in (l : Filter ℕ),
        dist (v ((m n).φ (y n))) (v (y n)) ≤ 2 * (1 / ((n : ℝ) + 1)) := by
      filter_upwards [p1hf_far_tendsto hρt hy hz, p1hf_far_tendsto hρt hw hw2] with n a1 a2
      exact (hd n _ a1 a2).le
    have e2 : Tendsto (fun n => dist (v ((m n).φ (y n))) (v (y n))) l (𝓝 (dist (v w) (v z))) :=
      ((hvc.tendsto w).comp hw).dist ((hvc.tendsto z).comp hy)
    have e3 : dist (v w) (v z) ≤ 2 * 0 := le_of_tendsto_of_tendsto e2 (ht.const_mul 2) e1
    exact dist_le_zero.1 (by simpa using e3)
  have hnc : ∀ c, ¬ ∀ z, v z = c := p1hi_not_const hmain
  rcases p1pq_dich l m with ⟨φ, hφ⟩ | ⟨a, b, hab⟩
  · have f2 : φ.φ (pt 2) = pt 2 := tendsto_nhds_unique (hφ _ _ tendsto_const_nhds) h2
    have f0 : φ.φ (pt 0) = pt 0 := tendsto_nhds_unique (hφ _ _ tendsto_const_nhds) h0
    have hid := p1hi_mob_id hreg ‹0 < d› hd' hmain φ (fun y => by
      by_cases hy : y = pt 2
      · rw [hy, f2]
      · exact key _ y _ tendsto_const_nhds hy (hφ _ _ tendsto_const_nhds) fun e =>
          hy (p1prop_aut_injective φ (e.trans f2.symm))) f0 f2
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
      exact hnc (v (pt 0)) fun z => p1pq_const_of hvc {pt 2} (fun z hz => by
        have hz' : z ≠ pt 2 := by simpa using hz
        exact (key _ z _ tendsto_const_nhds hz' (hab _ _ tendsto_const_nhds hz') h02).symm) z
    · have hb : b = pt 2 := h2a (Ne.symm ha)
      have ha0 : a = pt 0 := by
        by_contra hne
        exact h02 ((h0a (Ne.symm hne)).symm.trans hb)
      subst ha0 hb
      have hs := hab.symm
      exact hnc (v (pt 0)) fun z => p1pq_const_of hvc {pt 2} (fun z hz => by
        have hz' : z ≠ pt 2 := by simpa using hz
        have h3 : Tendsto (fun n => (m n).ψ z) l (𝓝 (pt 0)) := hs _ _ tendsto_const_nhds hz'
        refine key _ _ z h3 h02 ?_ hz'
        simp only [HolAutS2.right]
        exact tendsto_const_nhds) z

/-- Separation passes to maps nearby. -/
lemma p1hi_sep_near {u v : S22 → S2} {t ρ : ℝ} {m : HolAutS2} (h : ∀ y, dist (v y) (u y) ≤ t / 2)
    (hs : ∃ z, P1hfFar ρ z ∧ P1hfFar ρ (m.φ z) ∧
      2 * t ≤ dist (u (Sum.inl (m.φ z))) (u (Sum.inl z))) :
    ∃ z, P1hfFar ρ z ∧ P1hfFar ρ (m.φ z) ∧
      2 * (t / 2) ≤ dist (v (Sum.inl (m.φ z))) (v (Sum.inl z)) := by
  obtain ⟨z, h1, h2, h3⟩ := hs
  refine ⟨z, h1, h2, ?_⟩
  have h4 := h (Sum.inl (m.φ z))
  have h5 := h (Sum.inl z)
  rw [dist_comm] at h4
  have := dist_triangle4 (u (Sum.inl (m.φ z))) (v (Sum.inl (m.φ z))) (v (Sum.inl z)) (u (Sum.inl z))
  linarith

end Sep

/-! ## 2. The slice point -/

section Slice

lemma p1hi_x1 : (ψm).symm (ψm (pt 1 : S2)) = pt 1 := p1ngA_symm_psi p1np_pt1_ne_pt2

/-- **A lower bound for the distance of the values makes the derivative injective.** -/
theorem p1hi_dinj {g : S2 → S2} (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (pt 1)) {c : ℝ}
    (hc : 0 < c) (h : ∀ᶠ p in 𝓝 (ψm (pt 1 : S2)), c * ‖p - ψm (pt 1 : S2)‖ ≤
      ‖((g ((ψm).symm p) : S2) : E3) - (g (pt 1) : S2)‖) :
    Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (pt 1)) := by
  set x₁ : E2 := ψm (pt 1 : S2) with hx₁
  have hx1 : (ψm).symm x₁ = pt 1 := p1hi_x1
  have hψ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm).symm x₁ :=
    (p1ngA_contMDiffAt_symm x₁).mdifferentiableAt (by simp)
  have hψ' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm) (pt 1 : S2) :=
    (p1ngA_contMDiffAt_psi p1np_pt1_ne_pt2).mdifferentiableAt (by simp)
  rw [injective_iff_map_eq_zero]
  intro v hv
  set w : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm) (pt 1 : S2) v with hw
  -- `Dψ⁻¹ w = v`
  have h1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm).symm x₁ w = v := by
    have e := mfderiv_comp (pt 1 : S2) (show MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm).symm
      (ψm (pt 1 : S2)) from hψ) hψ'
    have e' : (ψm).symm ∘ (ψm) =ᶠ[𝓝 (pt 1 : S2)] id := by
      filter_upwards [isOpen_ne.mem_nhds p1np_pt1_ne_pt2] with z hz
      exact p1ngA_symm_psi hz
    rw [e'.mfderiv_eq, mfderiv_id] at e
    exact (congrArg (fun L : E2 →L[ℝ] E2 => L v) e).symm
  have hg1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g ((ψm).symm x₁) := by rw [hx1]; exact hg
  have hco : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) ((g ∘ (ψm).symm) x₁) :=
    ((contMDiff_coe_sphere (n := 2) (m := ∞)) _).mdifferentiableAt (by simp)
  have e1 := mfderiv_comp x₁ hg1 hψ
  have e2 := mfderiv_comp x₁ hco (hg1.comp x₁ hψ)
  have hG : HasFDerivAt (fun p : E2 => ((g ((ψm).symm p) : S2) : E3))
      (fderiv ℝ (fun p : E2 => ((g ((ψm).symm p) : S2) : E3)) x₁) x₁ :=
    (mdifferentiableAt_iff_differentiableAt.1 (hco.comp x₁ (hg1.comp x₁ hψ))).hasFDerivAt
  set L := fderiv ℝ (fun p : E2 => ((g ((ψm).symm p) : S2) : E3)) x₁ with hL
  have e3 : (Subtype.val : S2 → E3) ∘ (g ∘ (ψm).symm) =
      fun p : E2 => ((g ((ψm).symm p) : S2) : E3) := rfl
  rw [e3, mfderiv_eq_fderiv] at e2
  have hLw : L w = 0 := by
    have k1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g ∘ (ψm).symm) x₁ w = 0 := by
      have k2 := congrArg (fun L : E2 →L[ℝ] E2 => L w) e1
      refine k2.trans ?_
      change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g ((ψm).symm x₁)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm).symm x₁ w) = 0
      rw [h1, hx1]; exact hv
    have k3 := congrArg (fun L : E2 →L[ℝ] E3 => L w) e2
    refine k3.trans ?_
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) _
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g ∘ (ψm).symm) x₁ w) = 0
    rw [k1]; exact map_zero _
  -- `w = 0`
  have hw0 : w = 0 := by
    by_contra hne
    have hpos : 0 < ‖w‖ := norm_pos_iff.2 hne
    have h2 := h.and (hG.isLittleO.def (show 0 < c / 2 by positivity))
    have h3 : Tendsto (fun s : ℝ => x₁ + s • w) (𝓝[>] 0) (𝓝 x₁) := by
      have : Tendsto (fun s : ℝ => x₁ + s • w) (𝓝 0) (𝓝 (x₁ + (0 : ℝ) • w)) :=
        (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨s, ⟨h4, h5⟩, hs⟩ := ((h3.eventually h2).and self_mem_nhdsWithin).exists
    have hs' : 0 < s := hs
    rw [add_sub_cancel_left] at h4 h5
    rw [map_smul, hLw, smul_zero, sub_zero, hx1] at h5
    rw [norm_smul, Real.norm_of_nonneg hs'.le] at h4 h5
    have h6 : 0 < c * (s * ‖w‖) := by positivity
    have h7 := h4.trans h5
    linarith
  rw [← h1, hw0]; exact map_zero _

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **The sections of small norm in the chart `ψ` near `e₁`**: `W = ex_{u₀}(η_x)` differs from the
identity by at most `ε₁|p - ψ(e₁)|`. -/
theorem p1hi_near_id (hs0 : ∀ j, 0 ≤ A.s0 j) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ r > 0, ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r → ∀ p ∈ ball (ψm (pt 1 : S2)) 1,
      ∃ q : E2, (ψm).symm q = p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inl ((ψm).symm p)) ∧
        ‖q - p‖ ≤ ε₁ * ‖p - ψm (pt 1 : S2)‖ := by
  set x₁ : E2 := ψm (pt 1 : S2) with hx₁
  have hx1 : (ψm).symm x₁ = pt 1 := p1hi_x1
  have hn1 : ‖x₁‖ = 2 := p1np_norm_psi_pt1
  obtain ⟨r, hr, hfar⟩ := p1np_exists_far4 hA δ h0 hmono hs0 hε₁
  refine ⟨r, hr, fun x hx p hp => ?_⟩
  obtain ⟨hcs, -, hrep, hσ⟩ := p1NEta_spec hA δ h0 hmono hD x
  have hf := hfar _ x.1 hcs hrep hx
  set η := p1NEta hA δ h0 hmono hD x with hη
  set W : S2 → S2 := fun y : S2 => p1NPre p1NLoc η (Sum.inl y) with hW
  have hW1 : W (pt 1) = pt 1 := by
    change p1NLoc.ex ⟨p1NFold (Sum.inl (pt 1)), η (Sum.inl (pt 1))⟩ = pt 1
    rw [hσ]
    exact p1NLoc.ex_zero _
  have hps : p ∈ closedBall (0 : E2) 4 := by
    rw [mem_closedBall_zero_iff]
    have := norm_le_norm_add_norm_sub' p x₁
    rw [mem_ball, dist_eq_norm] at hp
    linarith
  have hx₁s : x₁ ∈ closedBall (0 : E2) 4 := by rw [mem_closedBall_zero_iff]; linarith
  have hV1 : p1ngV W x₁ = x₁ := by
    change ψm (W ((ψm).symm x₁)) = _
    rw [hx1, hW1]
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
  refine ⟨p1ngV W p, ?_, hVL⟩
  change (ψm).symm (ψm (W ((ψm).symm p))) = _
  exact p1ngA_symm_psi (hf p (mem_closedBall_zero_iff.1 hps)).1

/-- All the maps of a chart have the value of the centre at the slice point. -/
lemma p1hi_map0_e1 (T : P1hdTw twoSpheres) (x : (p1NEuSc hA δ h0 hmono hD) 0) :
    p1hfMap0 T (p1NEta hA δ h0 hmono hD x) (Sum.inl (pt 1)) = p1hfV T (Sum.inl (pt 1)) := by
  change p1Mob _ (p1NLoc.ex ⟨p1NFold (Sum.inl (pt 1)), _⟩) = _
  rw [(p1NEta_spec hA δ h0 hmono hD x).2.2.2]
  exact congrArg (p1Mob _) (p1NLoc.ex_zero _)

/-- **The slice condition with uniform constants.**  Let `K` be a compact set of triples and `c > 0`,
`t > 0`.  There are `ε > 0` and `r > 0` such that for every twist `T` with values in `K` for which
some map `T · ex_{u₀}(η_{x₀})`, `‖x₀‖ < r`, satisfies the lower bound with `c`, `t` near `e₁`: the
derivative of the centre `V` is injective at `e₁`, and all the maps `T · ex_{u₀}(η_x)`, `‖x‖ < r`, take
the value `V(e₁)` near `e₁` only at `e₁`. -/
theorem p1hi_sig (hs0 : ∀ j, 0 ≤ A.s0 j) {K : Set p1Conf3} (hK : IsCompact K) {c t : ℝ} (hc : 0 < c)
    (ht : 0 < t) : ∃ ε > 0, ∃ r > 0, ∀ T : P1hdTw twoSpheres, (∀ z, T.c z ∈ K) →
      ∀ x₀ : (p1NEuSc hA δ h0 hmono hD) 0, ‖x₀‖ < r →
      (∀ p ∈ ball (ψm (pt 1 : S2)) t, c * ‖p - ψm (pt 1 : S2)‖ ≤
        ‖((p1hfMap0 T (p1NEta hA δ h0 hmono hD x₀) (Sum.inl ((ψm).symm p)) : S2) : E3) -
          (p1hfMap0 T (p1NEta hA δ h0 hmono hD x₀) (Sum.inl (pt 1)) : S2)‖) →
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z)) (pt 1)) ∧
      ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r → ∀ z : S2, dist z (pt 1) ≤ ε →
        p1hfMap0 T (p1NEta hA δ h0 hmono hD x) (Sum.inl z) = p1hfV T (Sum.inl (pt 1)) →
        z = pt 1 := by
  set x₁ : E2 := ψm (pt 1 : S2) with hx₁
  have hx1 : (ψm).symm x₁ = pt 1 := p1hi_x1
  obtain ⟨L, hL0, t', ht', hL⟩ := p1hi_lip hK x₁
  set ε₁ : ℝ := min 1 (c / (4 * (L + 1))) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min one_pos (by positivity)
  have hε₁1 : ε₁ ≤ 1 := min_le_left _ _
  have hLε : L * ε₁ ≤ c / 4 := by
    have h2 : L * ε₁ ≤ L * (c / (4 * (L + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL0
    refine h2.trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨r, hr, hnear⟩ := p1hi_near_id hA δ h0 hmono hD hs0 hε₁0
  -- the difference of a map and the centre
  have key : ∀ T : P1hdTw twoSpheres, (∀ z, T.c z ∈ K) → ∀ x : (p1NEuSc hA δ h0 hmono hD) 0,
      ‖x‖ < r → ∀ p ∈ ball x₁ (min 1 (t' / 2)),
      ‖((p1hfMap0 T (p1NEta hA δ h0 hmono hD x) (Sum.inl ((ψm).symm p)) : S2) : E3) -
        (p1hfV T (Sum.inl ((ψm).symm p)) : S2)‖ ≤ c / 4 * ‖p - x₁‖ := by
    intro T hT x hx p hp
    obtain ⟨q, hq, hqp⟩ := hnear x hx p (ball_subset_ball (min_le_left _ _) hp)
    have hp' := ball_subset_ball (min_le_right _ _) hp
    rw [mem_ball, dist_eq_norm] at hp'
    have h1 := hL (T.c (Sum.inl ((ψm).symm p))) (hT _) q (by
      rw [mem_ball, dist_eq_norm]
      have h2 : q - x₁ = (q - p) + (p - x₁) := by abel
      rw [h2]
      have h3 := norm_add_le (q - p) (p - x₁)
      nlinarith [norm_nonneg (p - x₁)]) p (by rw [mem_ball, dist_eq_norm]; linarith)
    rw [hq] at h1
    refine le_trans h1 ?_
    calc L * ‖q - p‖ ≤ L * (ε₁ * ‖p - x₁‖) := mul_le_mul_of_nonneg_left hqp hL0
      _ = L * ε₁ * ‖p - x₁‖ := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hLε (norm_nonneg _)
  set s := min (min 1 (t' / 2)) t with hs
  have hs0' : 0 < s := lt_min (lt_min one_pos (half_pos ht')) ht
  have hcψ : ContinuousAt (ψm) (pt 1 : S2) := (p1ngA_contMDiffAt_psi p1np_pt1_ne_pt2).continuousAt
  obtain ⟨ε, hε, hεz⟩ := Metric.eventually_nhds_iff.1
    ((hcψ.eventually (ball_mem_nhds _ hs0')).and (isOpen_ne.mem_nhds p1np_pt1_ne_pt2))
  refine ⟨ε / 2, half_pos hε, r, hr, fun T hT x₀ hx₀ hlow => ⟨?_, fun x hx z hz hval => ?_⟩⟩
  · refine p1hi_dinj ((contMDiffAt_inl_iff.1 (p1hfV_smooth T (Sum.inl (pt 1)))).mdifferentiableAt
      (by simp)) (half_pos hc) ?_
    filter_upwards [ball_mem_nhds x₁ hs0'] with p hp
    have h1 := hlow p (ball_subset_ball (min_le_right _ _) hp)
    have h2 := key T hT x₀ hx₀ p (ball_subset_ball (min_le_left _ _) hp)
    rw [p1hi_map0_e1] at h1
    have h3 := norm_sub_le_norm_sub_add_norm_sub
      ((p1hfMap0 T (p1NEta hA δ h0 hmono hD x₀) (Sum.inl ((ψm).symm p)) : S2) : E3)
      ((p1hfV T (Sum.inl ((ψm).symm p)) : S2) : E3) ((p1hfV T (Sum.inl (pt 1)) : S2) : E3)
    have h4 := norm_nonneg (p - x₁)
    nlinarith
  · obtain ⟨hzd, hz2⟩ := hεz (hz.trans_lt (by linarith))
    set p : E2 := ψm z with hp
    have hpz : (ψm).symm p = z := p1ngA_symm_psi hz2
    have hp' : p ∈ ball x₁ s := hzd
    have h1 := hlow p (ball_subset_ball (min_le_right _ _) hp')
    have h2 := key T hT x₀ hx₀ p (ball_subset_ball (min_le_left _ _) hp')
    have h5 := key T hT x hx p (ball_subset_ball (min_le_left _ _) hp')
    rw [p1hi_map0_e1] at h1
    rw [hpz] at h1 h2 h5
    rw [hval, norm_sub_rev] at h5
    have h3 := norm_sub_le_norm_sub_add_norm_sub
      ((p1hfMap0 T (p1NEta hA δ h0 hmono hD x₀) (Sum.inl z) : S2) : E3)
      ((p1hfV T (Sum.inl z) : S2) : E3) ((p1hfV T (Sum.inl (pt 1)) : S2) : E3)
    have h4 : ‖p - x₁‖ = 0 := by
      have := norm_nonneg (p - x₁)
      nlinarith
    rw [← hpz, sub_eq_zero.1 (norm_eq_zero.1 h4), hx1]

end Slice

/-! ## 3. Charts of a uniform size -/

section Size

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **The radius of the charts is bounded below along the centres of a stable map.**  Let `u` be a map
of class `(3, δ₀)` on two spheres, of areas `∫ ω` and `0`, with a lower bound `c|p - ψ(e₁)|` for the
distance of its values from `u(e₁)` near `e₁`, and `u(e₁) ≠ u(e₀), u(e₂)`; let `K` be a compact set of
triples.  There is `r₀ > 0` such that for every twist `T` with values in `K` with
`u = T · ex_{u₀}(η_{x₀})`, `‖x₀‖ < r₀`, the conditions `P1hfOK` of a chart at the centre `T · u₀` hold
for all radii `r ≤ r₀` of the sections, and all small bounds `s` of the gluing parameter. -/
theorem p1hi_ok_unif (hs0 : ∀ j, 1 ≤ A.s0 j) (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi)
    {u : S22 → S2} (hreg : P1jcReg twoSpheres 3 (δ 0) u)
    (hmain : twoSpheres.area omS2 u (Sum.inl (pt 0)) = p1soA)
    (hghost : twoSpheres.area omS2 u (Sum.inr (pt 0)) = 0) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hlow : ∀ p ∈ ball (ψm (pt 1 : S2)) t, c * ‖p - ψm (pt 1 : S2)‖ ≤
      ‖((u (Sum.inl ((ψm).symm p)) : S2) : E3) - (u (Sum.inl (pt 1)) : S2)‖)
    (hv0 : u (Sum.inl (pt 1)) ≠ u (Sum.inl (pt 0))) (hv2 : u (Sum.inl (pt 1)) ≠ u (Sum.inl (pt 2)))
    {K : Set p1Conf3} (hK : IsCompact K) :
    ∃ r₀ > 0, ∀ T : P1hdTw twoSpheres, (∀ z, T.c z ∈ K) →
      ∀ x₀ : (p1NEuSc hA δ h0 hmono hD) 0, ‖x₀‖ < r₀ →
      p1hfMap0 T (p1NEta hA δ h0 hmono hD x₀) = u → ∀ lab : Fin 3,
      ∃ (s₁ s₀ : ℝ) (_ : 0 < s₀), ∀ (r s : ℝ) (hr : 0 < r) (hs : 0 < s), r ≤ r₀ → s ≤ s₀ →
        P1hfOK hA δ h0 hmono hD
          { A := T, lab := lab, r := r, pos := hr, s := s, spos := hs, s₁ := s₁ } := by
  obtain ⟨r₁, h₁⟩ := p1nf_exists_rad hA δ h0 hmono hD hs0 hδ0 hδ p1Std
  obtain ⟨ε', hε', r₂, hr₂, hsig⟩ := p1hi_sig hA δ h0 hmono hD
    (fun j => zero_le_one.trans (hs0 j)) hK hc ht
  obtain ⟨cf, hcf, hfar⟩ := p1hf_far_nhds p1np_pt1_ne_pt2
  obtain ⟨ε'', hε'', hfar'⟩ := Metric.eventually_nhds_iff.1 hfar
  set ε := min ε' (ε'' / 2) with hεdef
  have hε : 0 < ε := lt_min hε' (half_pos hε'')
  obtain ⟨t₀, ht₀, hsep⟩ := p1hi_exists_sep hreg hδ0 hδ.le hmain hε
  set κ := min (t₀ / 2) (min 1 (min (dist (u (Sum.inl (pt 1))) (u (Sum.inl (pt 0))))
    (dist (u (Sum.inl (pt 1))) (u (Sum.inl (pt 2)))))) with hκdef
  have hκ : 0 < κ := lt_min (half_pos ht₀) (lt_min one_pos (lt_min (dist_pos.2 hv0)
    (dist_pos.2 hv2)))
  have hκt : κ ≤ t₀ / 2 := min_le_left _ _
  have hκ1 : κ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hκ0 : κ ≤ dist (u (Sum.inl (pt 1))) (u (Sum.inl (pt 0))) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ2 : κ ≤ dist (u (Sum.inl (pt 1))) (u (Sum.inl (pt 2))) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨e, he, hmod⟩ := p1hi_mod hK hκ
  obtain ⟨r₃, hr₃, hclo0⟩ := p1c7_eta_close hA δ h0 hmono hD p1NLoc he
  obtain ⟨r₄, hr₄, hclo⟩ := p1c8_eta_gl_close hA δ h0 hmono hD (half_pos he)
  refine ⟨min (min r₁ r₂) (min r₃ r₄), lt_min (lt_min h₁.pos hr₂) (lt_min hr₃ hr₄),
    fun T hT x₀ hx₀ hu lab => ?_⟩
  have hx1 : ‖x₀‖ < r₂ := hx₀.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hx2 : ‖x₀‖ < r₃ := hx₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  -- the centre is near `u`
  have hnear : ∀ y : S22, dist (u y) (p1hfV T y) < κ := fun y => by
    rw [← hu]; exact hmod _ (hT y) _ _ (hclo0 x₀ hx2 y)
  have he1 : p1hfV T (Sum.inl (pt 1)) = u (Sum.inl (pt 1)) := by
    rw [← hu]; exact (p1hi_map0_e1 hA δ h0 hmono hD T x₀).symm
  have harea : ∀ z : twoSpheres.S, twoSpheres.area omS2 u z = twoSpheres.area omS2 (p1hfV T) z :=
    fun z => p1hf_area_near hreg hδ0 hδ.le z (fun y => (p1hfV_smooth T y).of_le (by simp))
      (fun y _ => (hnear y).trans_le hκ1) fun y hy z' hz' => p1hf_nodal_eq _ z y z' hy hz'
  obtain ⟨hinj, hsig'⟩ := hsig T hT x₀ hx1 (by rw [hu]; exact hlow)
  obtain ⟨ρ₁, hρ₁⟩ := p1hf_exists_flat T
  set ρ₂ := min (min ρ₁ cf) t₀ with hρ₂
  have hρ₂0 : 0 < ρ₂ := lt_min (lt_min hρ₁.pos hcf) ht₀
  obtain ⟨s₁, hs₁, hs₁ρ⟩ : ∃ s₁, 0 ≤ s₁ ∧ p1hfRho s₁ ≤ ρ₂ := by
    refine ⟨max 0 (-Real.log ρ₂), le_max_left _ _, ?_⟩
    rw [p1hfRho, ← Real.le_log_iff_exp_le hρ₂0]
    have h1 := le_max_right 0 (-Real.log ρ₂)
    have h2 := le_max_left 0 (-Real.log ρ₂)
    nlinarith [Real.pi_gt_three]
  have hρ : 0 < p1hfRho s₁ := p1hfRho_pos s₁
  obtain ⟨s₂, hs₂, hnod⟩ := p1hf_exists_nod hρ
  obtain ⟨s₃, hs₃, hlen⟩ := Neck.Trans257.germ257_len_ge (2 * (s₁ + 1))
  refine ⟨s₁, min r₄ (min s₂ s₃), lt_min hr₄ (lt_min hs₂ hs₃),
    fun r s hr hs hrr hss => ⟨κ, e, ε, ?_⟩⟩
  have b1 : r ≤ r₁ := hrr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have b2 : r ≤ r₂ := hrr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have b3 : r ≤ r₃ := hrr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have b4 : r ≤ r₄ := hrr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have c4 : s ≤ r₄ := hss.trans (min_le_left _ _)
  have c2 : s ≤ s₂ := hss.trans ((min_le_right _ _).trans (min_le_left _ _))
  have c3 : s ≤ s₃ := hss.trans ((min_le_right _ _).trans (min_le_right _ _))
  exact
    { rad := h₁.mono hr b1
      wt := hδ
      cls_main := (harea _).symm.trans hmain
      cls_ghost := (harea _).symm.trans hghost
      inj := hinj
      val0 := fun h => by
        have h2 := hnear (Sum.inl (pt 0))
        rw [← h, he1, dist_comm] at h2
        exact absurd h2 (not_lt.2 hκ0)
      val2 := fun h => by
        have h2 := hnear (Sum.inl (pt 2))
        rw [← h, he1, dist_comm] at h2
        exact absurd h2 (not_lt.2 hκ2)
      len := hs₁
      flat := hρ₁.mono hρ (hs₁ρ.trans ((min_le_left _ _).trans (min_le_left _ _)))
      thin := fun a ha0 ha => by
        have := hlen a ha0 (ha.trans_le c3)
        linarith
      κpos := hκ
      κle := hκ1
      mod := fun y w w' hw => hmod _ (hT y) w w' hw
      clo0 := fun x hx y => hclo0 x (hx.trans_le b3) y
      clo := fun hβ a ha0 ha x hx y => hclo hβ a ha0 (ha.trans_le c4) x (hx.trans_le b4) y
      far := fun z hz => (hfar' (hz.trans_lt ((min_le_right _ _).trans_lt (by linarith)))).mono
        (hs₁ρ.trans ((min_le_left _ _).trans (min_le_right _ _)))
      sig := fun x hx z hz => hsig' x (hx.trans_le b2) z (hz.trans (min_le_left _ _))
      sep := fun m m0 m2 m2' m1 => by
        obtain ⟨z, a1, a2, a3⟩ := p1hi_sep_near (v := p1hfV T)
          (fun y => by rw [dist_comm]; exact (hnear y).le.trans hκt)
          (hsep _ hρ (hs₁ρ.trans (min_le_right _ _)) m m0 m2 m2' m1)
        exact ⟨z, a1, a2, (mul_le_mul_of_nonneg_left hκt zero_le_two).trans a3⟩
      nod := fun a a' ha0 ha ha0' ha' m m0 m1 m2 =>
        hnod a a' ha0 (ha.trans_le c2) ha0' (ha'.trans_le c2) m m0 m1 m2 }

variable (hG : GlueCharts A)

include hG in
/-- **Every map in the image of some twist lies in a chart.**  Let `u` be as in `p1hi_ok_unif` with
`u = B · ex_{u₀}(η_x)` for a twist `B` and a point `x` of `E_{u₀}` of any size.  For every position of
the marked points and every bound `b > 0` there are a chart `D` with the radius conditions `P1hfOK` and a
point `y`, `‖y‖ < r_D`, with `u = D.A · ex_{u₀}(η_y)`. -/
theorem p1hi_in_chart (hS : P1NSigDisc A) (hs0 : ∀ j, 1 ≤ A.s0 j) (hδ0 : 0 < δ 0)
    (hδ : δ 0 < 2 * Real.pi) {u : S22 → S2} (hreg : P1jcReg twoSpheres 3 (δ 0) u)
    (hmain : twoSpheres.area omS2 u (Sum.inl (pt 0)) = p1soA)
    (hghost : twoSpheres.area omS2 u (Sum.inr (pt 0)) = 0) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hlow : ∀ p ∈ ball (ψm (pt 1 : S2)) t, c * ‖p - ψm (pt 1 : S2)‖ ≤
      ‖((u (Sum.inl ((ψm).symm p)) : S2) : E3) - (u (Sum.inl (pt 1)) : S2)‖)
    (hv0 : u (Sum.inl (pt 1)) ≠ u (Sum.inl (pt 0))) (hv2 : u (Sum.inl (pt 1)) ≠ u (Sum.inl (pt 2)))
    (B : P1hdTw twoSpheres) (x : (p1NEuSc hA δ h0 hmono hD) 0)
    (hB : p1hfMap0 B (p1NEta hA δ h0 hmono hD x) = u) (lab : Fin 3) {b : ℝ} (hb : 0 < b) :
    ∃ (D : P1hfDat) (y : (p1NEuSc hA δ h0 hmono hD) 0), P1hfOK hA δ h0 hmono hD D ∧ D.lab = lab ∧
      D.r ≤ b ∧ D.s ≤ b ∧ ‖y‖ < D.r ∧ p1hfMap0 D.A (p1NEta hA δ h0 hmono hD y) = u := by
  obtain ⟨K, hK, h1⟩ := p1hi_recentre_two hA hG δ h0 hmono hD hS B x
  obtain ⟨r₀, hr₀, h2⟩ := p1hi_ok_unif hA δ h0 hmono hD hs0 hδ0 hδ hreg hmain hghost hc ht hlow
    hv0 hv2 hK
  obtain ⟨T, y, hy, hT, he⟩ := h1 (min r₀ b) (lt_min hr₀ hb)
  obtain ⟨s₁, s₀, hs, h3⟩ := h2 T hT y (hy.trans_le (min_le_left _ _)) (he.trans hB) lab
  exact ⟨_, y, h3 (min r₀ b) (min s₀ b) (lt_min hr₀ hb) (lt_min hs hb) (min_le_left _ _)
    (min_le_left _ _), rfl, min_le_right _ _, min_le_right _ _, hy, he.trans hB⟩

end Size

end GWMemoir
