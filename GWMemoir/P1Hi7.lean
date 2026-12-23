import GWMemoir.P1Hi6
import GWMemoir.P1Hg5
import GWMemoir.P1Hh8

/-!
# Separation and slice conditions with constants of the limit map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and Theorem
3.13, for the domains where the main sphere carries the node `e₂` and no marked point.  The slice
points are `e₀` and `e₁`.  The constants of the radius conditions are obtained here from a fixed map
`f` of the main sphere, the restriction of a stable map, and not from a centre nearby.

* `P1hiRig f`: `f` is continuous, not constant, and no Möbius map with the fixed point `e₂` other
  than the identity preserves it; **`p1hi_rig_two`**, **`p1hi_rig_chain`**: this holds for the
  restriction to the main sphere of a map of class `(3, δ₀)` and area `∫ ω`;
* **`P1hiRig.sep0`**: a Möbius map which moves `e₀` or `e₁` changes `f` by a fixed amount;
  **`P1hiRig.osc`**: `f` is not near a constant off a finite set;
* `P1hiNearId`: maps near the identity in the chart `ψ`, with the value `q` at `q`;
  **`p1hi_sig_abs`**: the slice condition, with constants which depend on a compact set of triples
  and on a lower bound for the distance of the values.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "ψm" => extChartAt 𝓘(ℝ, E2) (-(pt 2 : S2))
local notation "𝕊" => p1jcSph jStd

/-! ## 1. Rigid maps of the main sphere -/

/-- **Maps of the main sphere without Möbius symmetries which fix `e₂`.** -/
structure P1hiRig (f : S2 → S2) : Prop where
  cont : Continuous f
  mob : ∀ φ : HolAutS2, φ.φ (pt 2) = pt 2 → (∀ y, f (φ.φ y) = f y) → ∀ y, φ.φ y = y
  nc : ∀ c, ¬ ∀ z, f z = c

/-- A Möbius map with `φ(e₂) = e₂` is `M_c` with `c₂ = e₂`. -/
lemma p1hi_mob_conf (φ : HolAutS2) (h2 : φ.φ (pt 2) = pt 2) :
    ∃ c : p1Conf3, p1Mob c (pt 2) = pt 2 ∧ ∀ y, p1Mob c y = φ.φ y := by
  have i : ∀ {a b : S2}, a ≠ b → φ.φ a ≠ φ.φ b := fun h e => h (p1prop_aut_injective φ e)
  let c : p1Conf3 := ⟨(φ.φ (pt 0), φ.φ (pt 1), φ.φ (pt 2)), i (p1hd_pt_ne (by decide)),
    i pt0_ne_pt2, i p1hi_ne12⟩
  have h := congrFun (p1Mob_unique c φ fun i => by fin_cases i <;> rfl)
  exact ⟨c, (h (pt 2)).symm.trans h2, fun y => (h y).symm⟩

/-- **The map on the main sphere of a map on two spheres.** -/
theorem p1hi_rig_two {u : S22 → S2} {d : ℝ} (hreg : P1jcReg twoSpheres 3 d u) (hd : 0 < d)
    (hd' : d ≤ 2 * Real.pi) (hmain : twoSpheres.area omS2 u (Sum.inl (pt 0)) = p1soA) :
    P1hiRig fun z : S2 => u (Sum.inl z) where
  cont := hreg.continuous.comp continuous_inl
  mob φ h2 hφ y := by
    obtain ⟨c, hc, e⟩ := p1hi_mob_conf φ h2
    obtain ⟨l, t, ht, hl⟩ := p1hg_exists_lam (κ := 2) two_ne_zero (by norm_num)
    have hl2 := hl 2 (mem_closedBall_self ht.le)
    have hreg' : P1jcReg (p1TripDom0F l 2 hl2) 3 d u := ⟨hreg.1, hreg.2, hreg.3⟩
    have h := p1hc_fix_one (p1hgDom hl2 c hc) (p1hg_par_main hl2) le_rfl hd hd' hreg'
      (fun y => by
        rcases y with y | y
        · change u (Sum.inl (p1Mob c y)) = _
          rw [e, hφ]
        · rfl) hmain (a := (Sum.inl (pt 2) : S22)) (p1soK_eq'.2 (p1hf_inl_comp (pt 2) (pt 0)))
      (congrArg Sum.inl hc) (Sum.inl y : S22) (p1soK_eq'.2 (p1hf_inl_comp y (pt 0)))
    exact (e y).symm.trans (Sum.inl_injective h)
  nc := p1hi_not_const hmain

/-- **The map on the main sphere of a map on the chain of three spheres.** -/
theorem p1hi_rig_chain {u : chain3.X.S → S2} {d : ℝ} (hreg : P1jcReg chain3.X 3 d u) (hd : 0 < d)
    (hd' : d ≤ 2 * Real.pi)
    (hmain : chain3.X.area omS2 u (NTSph.comp chain3.k 0 (pt 0)) = p1soA) :
    P1hiRig fun z : S2 => u (NTSph.comp chain3.k 0 z) where
  cont := hreg.continuous.comp (NTSph.continuous_comp _ 0)
  mob φ h2 hφ y := by
    have hreg' : P1jcReg (chain3Dom (Equiv.refl _)) 3 d u := ⟨hreg.1, hreg.2, hreg.3⟩
    have hK : ∀ y, p1soK (chain3Dom (Equiv.refl _)) (NTSph.comp chain3.k 0 y) =
        p1soK (chain3Dom (Equiv.refl _)) (NTSph.comp chain3.k 0 (pt 0)) := fun y =>
      p1soK_eq'.2 (p1hh_comp_congr 0 y (pt 0))
    have hpar : P1soPar (chain3Dom (Equiv.refl _)) (NTSph.comp chain3.k 0 (pt 0))
        (NTSph.comp chain3.k 0) :=
      p1soG_par (k := chain3.k) (ψ := (NodalSurface.Iso.refl (chain3Dom (Equiv.refl _))).φ)
        (NodalSurface.Iso.refl (chain3Dom (Equiv.refl _))).holo 0
    have h := p1hc_fix_one (p1clsChainIso (Equiv.refl _) φ h2) hpar le_rfl hd hd' hreg'
      (fun y => by
        obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) y
        change u (p1clsChainD φ _) = _
        rw [p1clsChainD_comp]
        by_cases hv : v = 0
        · subst hv; rw [if_pos rfl]; exact hφ z
        · rw [if_neg hv]) hmain (a := NTSph.comp chain3.k 0 (pt 2)) (hK _) (by
        change p1clsChainD φ _ = _
        rw [p1clsChainD_comp, if_pos rfl, h2]) (NTSph.comp chain3.k 0 y) (hK _)
    have h' : p1clsChainD φ (NTSph.comp chain3.k 0 y) = NTSph.comp chain3.k 0 y := h
    rw [p1clsChainD_comp, if_pos rfl] at h'
    exact (NTSph.comp_inj.1 h').2
  nc c h := by
    have h1 := p1so_area_const (X := chain3.X) (u := u) (NTSph.comp chain3.k 0 (pt 0)) fun y hy => by
      rw [ntoc_connectedComponent_eq (T := chain3) 0 (pt 0)] at hy
      obtain ⟨z, rfl⟩ := hy
      exact (h z).trans (h (pt 0)).symm
    exact p1soA_pos.ne' (hmain.symm.trans h1)

namespace P1hiRig

variable {f : S2 → S2} (h : P1hiRig f)

include h in
/-- **Separation**: a Möbius map with `m(e₂) = e₂` which moves `e₀` or `e₁` by at least `ε` changes
`f` by at least `2τ` at some point. -/
theorem sep0 {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ m : HolAutS2, m.φ (pt 2) = pt 2 →
      (ε ≤ dist (m.φ (pt 0)) (pt 0) ∨ ε ≤ dist (m.φ (pt 1)) (pt 1)) →
      ∃ z, 2 * τ ≤ dist (f (m.φ z)) (f z) := by
  by_contra hcon
  push Not at hcon
  choose m hm2 hm hd using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have key : ∀ (y : ℕ → S2) (z w : S2), Tendsto y l (𝓝 z) →
      Tendsto (fun n => (m n).φ (y n)) l (𝓝 w) → f w = f z := by
    intro y z w hy hw
    have e2 : Tendsto (fun n => dist (f ((m n).φ (y n))) (f (y n))) l (𝓝 (dist (f w) (f z))) :=
      ((h.cont.tendsto w).comp hw).dist ((h.cont.tendsto z).comp hy)
    have e3 : dist (f w) (f z) ≤ 2 * 0 :=
      le_of_tendsto_of_tendsto e2 (ht.const_mul 2) (Eventually.of_forall fun n => (hd n _).le)
    exact dist_le_zero.1 (by simpa using e3)
  rcases p1pq_dich l m with ⟨φ, hφ⟩ | ⟨a, b, hab⟩
  · have f2 : φ.φ (pt 2) = pt 2 := tendsto_nhds_unique (hφ _ _ tendsto_const_nhds) (by
      simp only [hm2]; exact tendsto_const_nhds)
    have hid := h.mob φ f2 fun y => key _ y _ tendsto_const_nhds (hφ _ _ tendsto_const_nhds)
    have e1 : ∀ p : S2, ∀ᶠ n in (l : Filter ℕ), dist ((m n).φ p) p < ε := fun p => by
      have h3 : Tendsto (fun n => dist ((m n).φ p) p) l (𝓝 (dist (φ.φ p) p)) :=
        (hφ _ _ tendsto_const_nhds).dist tendsto_const_nhds
      rw [hid, dist_self] at h3
      exact h3.eventually (gt_mem_nhds hε)
    obtain ⟨n, h3, h4⟩ := ((e1 (pt 0)).and (e1 (pt 1))).exists
    rcases hm n with h | h
    · exact absurd h3 (not_lt.2 h)
    · exact absurd h4 (not_lt.2 h)
  · exact h.nc (f b) (p1pq_const_of h.cont {a} fun z hz =>
      (key _ z _ tendsto_const_nhds (hab _ _ tendsto_const_nhds (by simpa using hz))).symm)

include h in
/-- **The oscillation**: off every finite set some value of `f` has distance at least `τ` from a
given point. -/
theorem osc : ∃ τ > 0, ∀ (c : S2) (F : Finset S2), ∃ z ∉ F, τ ≤ dist (f z) c := by
  obtain ⟨p, hp⟩ : ∃ p, f p ≠ f (pt 0) := by
    by_contra hc
    push Not at hc
    exact h.nc _ hc
  have hd : 0 < dist (f p) (f (pt 0)) := dist_pos.2 hp
  refine ⟨dist (f p) (f (pt 0)) / 4, by positivity, fun c F => ?_⟩
  by_contra hcon
  push Not at hcon
  have : Nontrivial S2 := ⟨⟨pt 0, pt 2, pt0_ne_pt2⟩⟩
  have hD : Dense ((F : Set S2)ᶜ) := by
    have := (dense_univ (X := S2)).sdiff_finset F
    rwa [← compl_eq_univ_sdiff] at this
  have hc : IsClosed {z | dist (f z) c ≤ dist (f p) (f (pt 0)) / 4} :=
    isClosed_le (h.cont.dist continuous_const) continuous_const
  have hall : ∀ z, dist (f z) c ≤ dist (f p) (f (pt 0)) / 4 := fun z =>
    closure_minimal (s := ((F : Set S2)ᶜ)) (fun z hz => (hcon z fun hz' => hz hz').le) hc (hD z)
  have h1 := dist_triangle_right (f p) (f (pt 0)) c
  linarith [hall p, hall (pt 0)]

end P1hiRig

/-! ## 2. The slice condition -/

section Slice

variable {q : S2} (hq : q ≠ pt 2)

include hq in
/-- **A lower bound for the distance of the values makes the derivative injective.** -/
theorem p1hi_dinj_at {g : S2 → S2} (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g q) {c : ℝ}
    (hc : 0 < c) (h : ∀ᶠ p in 𝓝 (ψm q), c * ‖p - ψm q‖ ≤
      ‖((g ((ψm).symm p) : S2) : E3) - (g q : S2)‖) :
    Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g q) := by
  set x₁ : E2 := ψm q with hx₁
  have hx1 : (ψm).symm x₁ = q := p1ngA_symm_psi hq
  have hψ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm).symm x₁ :=
    (p1ngA_contMDiffAt_symm x₁).mdifferentiableAt (by simp)
  have hψ' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm) q :=
    (p1ngA_contMDiffAt_psi hq).mdifferentiableAt (by simp)
  rw [injective_iff_map_eq_zero]
  intro v hv
  set w : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm) q v with hw
  have h1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm).symm x₁ w = v := by
    have e := mfderiv_comp q (show MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm).symm (ψm q) from hψ) hψ'
    have e' : (ψm).symm ∘ (ψm) =ᶠ[𝓝 q] id := by
      filter_upwards [isOpen_ne.mem_nhds hq] with z hz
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

include hq in
/-- **The lower bound at a point where the derivative is injective.** -/
theorem p1hi_exists_lower_at {g : S2 → S2} (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g q)
    (hinj : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g q)) :
    ∃ c > 0, ∃ t > 0, ∀ p ∈ ball (ψm q) t, c * ‖p - ψm q‖ ≤
      ‖((g ((ψm).symm p) : S2) : E3) - (g q : S2)‖ := by
  set x₁ : E2 := ψm q with hx₁
  have hx1 : (ψm).symm x₁ = q := p1ngA_symm_psi hq
  have hψ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm).symm x₁ :=
    (p1ngA_contMDiffAt_symm x₁).mdifferentiableAt (by simp)
  have hψ1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm) ((ψm).symm x₁) := by
    rw [hx1]; exact (p1ngA_contMDiffAt_psi hq).mdifferentiableAt (by simp)
  have i1 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm).symm x₁) := by
    have e := mfderiv_comp x₁ hψ1 hψ
    have e' : (ψm) ∘ (ψm).symm = (id : E2 → E2) := funext p1ngA_psi_symm
    rw [e', mfderiv_id] at e
    intro a b hab
    have h1 := congrArg (fun L : E2 →L[ℝ] E2 => L a) e
    have h2 := congrArg (fun L : E2 →L[ℝ] E2 => L b) e
    exact h1.trans ((congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm) ((ψm).symm x₁)) hab).trans h2.symm)
  have hg1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g ((ψm).symm x₁) := by rw [hx1]; exact hg
  have hco : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) ((g ∘ (ψm).symm) x₁) :=
    ((contMDiff_coe_sphere (n := 2) (m := ∞)) _).mdifferentiableAt (by simp)
  have i2 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g ((ψm).symm x₁)) := by rw [hx1]; exact hinj
  have e1 := mfderiv_comp x₁ hg1 hψ
  have e2 := mfderiv_comp x₁ hco (hg1.comp x₁ hψ)
  have hG : HasFDerivAt (fun p : E2 => ((g ((ψm).symm p) : S2) : E3))
      (fderiv ℝ (fun p : E2 => ((g ((ψm).symm p) : S2) : E3)) x₁) x₁ :=
    (mdifferentiableAt_iff_differentiableAt.1 (hco.comp x₁ (hg1.comp x₁ hψ))).hasFDerivAt
  have e3 : (Subtype.val : S2 → E3) ∘ (g ∘ (ψm).symm) =
      fun p : E2 => ((g ((ψm).symm p) : S2) : E3) := rfl
  rw [e3, mfderiv_eq_fderiv] at e2
  have hL : Injective (fderiv ℝ (fun p : E2 => ((g ((ψm).symm p) : S2) : E3)) x₁) := by
    intro a b hab
    have h1 := congrArg (fun L : E2 →L[ℝ] E3 => L a) e2
    have h2 := congrArg (fun L : E2 →L[ℝ] E3 => L b) e2
    have h3 := (h1.symm.trans hab).trans h2
    have h4 := injective_mvfderiv_subtypeVal_sphere (n := 2) _ h3
    have h5 := congrArg (fun L : E2 →L[ℝ] E2 => L a) e1
    have h6 := congrArg (fun L : E2 →L[ℝ] E2 => L b) e1
    exact i1 (i2 ((h5.symm.trans h4).trans h6))
  obtain ⟨c, hc, h⟩ := p1hf_lower hG hL
  obtain ⟨t, ht, h'⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine ⟨c, hc, t, ht, fun p hp => ?_⟩
  have h1 := h' p hp
  rwa [hx1] at h1

/-- **Maps near the identity** in the chart `ψ` on the unit disc about `ψ(q)`, with a bound which
vanishes at `q`. -/
def P1hiNearId (q : S2) (ε₁ : ℝ) (W : S2 → S2) : Prop :=
  ∀ p ∈ ball (ψm q) 1, ∃ p' : E2, (ψm).symm p' = W ((ψm).symm p) ∧ ‖p' - p‖ ≤ ε₁ * ‖p - ψm q‖

include hq in
lemma P1hiNearId.base {ε₁ : ℝ} {W : S2 → S2} (h : P1hiNearId q ε₁ W) : W q = q := by
  obtain ⟨p', h1, h2⟩ := h _ (mem_ball_self one_pos)
  rw [sub_self, norm_zero, mul_zero] at h2
  rw [p1ngA_symm_psi hq] at h1
  rw [← h1, sub_eq_zero.1 (norm_le_zero_iff.1 h2), p1ngA_symm_psi hq]

/-- **Maps with a small derivative of `W - id`** in the chart `ψ` are near the identity. -/
theorem p1hi_near_of {W : S2 → S2} (hn : ‖ψm q‖ ≤ 2) (hW1 : W q = q) (hq : q ≠ pt 2) {ε₁ : ℝ}
    (hf : ∀ x : E2, ‖x‖ ≤ 4 → W ((ψm).symm x) ≠ pt 2 ∧ ‖p1ngV W x - x‖ < ε₁ ∧
      DifferentiableAt ℝ (p1ngV W) x ∧ ‖fderiv ℝ (p1ngV W) x - ContinuousLinearMap.id ℝ E2‖ < ε₁) :
    P1hiNearId q ε₁ W := by
  intro p hp
  set x₁ : E2 := ψm q with hx₁
  have hx1 : (ψm).symm x₁ = q := p1ngA_symm_psi hq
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

include hq in
/-- **The slice condition with uniform constants.**  Let `K` be a compact set of triples and `c > 0`,
`t > 0`.  There are `ε > 0`, `ε₁ > 0` such that for every smooth family `C` of triples in `K` for
which some map `z ↦ M_{C(z)}(W₀(z))`, `W₀` near the identity with `ε₁`, satisfies the lower bound
with `c`, `t` at `q`: the derivative of `z ↦ M_{C(z)}(z)` is injective at `q`, and all the maps
`z ↦ M_{C(z)}(W(z))` with `W` near the identity take the value `M_{C(q)}(q)` near `q` only at `q`. -/
theorem p1hi_sig_abs {K : Set p1Conf3} (hK : IsCompact K) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    ∃ ε > 0, ∃ ε₁ > 0, ∀ C : S2 → p1Conf3, ContMDiff 𝓘(ℝ, E2) p1I3 ∞ C → (∀ z, C z ∈ K) →
      ∀ W₀ : S2 → S2, P1hiNearId q ε₁ W₀ →
      (∀ p ∈ ball (ψm q) t, c * ‖p - ψm q‖ ≤
        ‖((p1Mob (C ((ψm).symm p)) (W₀ ((ψm).symm p)) : S2) : E3) - (p1Mob (C q) q : S2)‖) →
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1Mob (C z) z) q) ∧
      ∀ W : S2 → S2, P1hiNearId q ε₁ W → ∀ z : S2, dist z q ≤ ε →
        p1Mob (C z) (W z) = p1Mob (C q) q → z = q := by
  set x₁ : E2 := ψm q with hx₁
  have hx1 : (ψm).symm x₁ = q := p1ngA_symm_psi hq
  obtain ⟨L, hL0, t', ht', hL⟩ := p1hi_lip hK x₁
  set ε₁ : ℝ := min 1 (c / (4 * (L + 1))) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min one_pos (by positivity)
  have hε₁1 : ε₁ ≤ 1 := min_le_left _ _
  have hLε : L * ε₁ ≤ c / 4 := by
    have h2 : L * ε₁ ≤ L * (c / (4 * (L + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL0
    refine h2.trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have key : ∀ C : S2 → p1Conf3, (∀ z, C z ∈ K) → ∀ W : S2 → S2, P1hiNearId q ε₁ W →
      ∀ p ∈ ball x₁ (min 1 (t' / 2)),
      ‖((p1Mob (C ((ψm).symm p)) (W ((ψm).symm p)) : S2) : E3) -
        (p1Mob (C ((ψm).symm p)) ((ψm).symm p) : S2)‖ ≤ c / 4 * ‖p - x₁‖ := by
    intro C hC W hW p hp
    obtain ⟨p', hq', hqp⟩ := hW p (ball_subset_ball (min_le_left _ _) hp)
    have hp' := ball_subset_ball (min_le_right _ _) hp
    rw [mem_ball, dist_eq_norm] at hp'
    have h1 := hL (C ((ψm).symm p)) (hC _) p' (by
      rw [mem_ball, dist_eq_norm]
      have h2 : p' - x₁ = (p' - p) + (p - x₁) := by abel
      rw [h2]
      have h3 := norm_add_le (p' - p) (p - x₁)
      nlinarith [norm_nonneg (p - x₁)]) p (by rw [mem_ball, dist_eq_norm]; linarith)
    rw [hq'] at h1
    refine le_trans h1 ?_
    calc L * ‖p' - p‖ ≤ L * (ε₁ * ‖p - x₁‖) := mul_le_mul_of_nonneg_left hqp hL0
      _ = L * ε₁ * ‖p - x₁‖ := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hLε (norm_nonneg _)
  set s := min (min 1 (t' / 2)) t with hs
  have hs0' : 0 < s := lt_min (lt_min one_pos (half_pos ht')) ht
  have hcψ : ContinuousAt (ψm) q := (p1ngA_contMDiffAt_psi hq).continuousAt
  obtain ⟨ε, hε, hεz⟩ := Metric.eventually_nhds_iff.1
    ((hcψ.eventually (ball_mem_nhds _ hs0')).and (isOpen_ne.mem_nhds hq))
  refine ⟨ε / 2, half_pos hε, ε₁, hε₁0, fun C hCs hC W₀ hW₀ hlow =>
    ⟨?_, fun W hW z hz hval => ?_⟩⟩
  · have hsm : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun z : S2 => p1Mob (C z) z) q :=
      p1hd_mob_smoothAt (hCs q) contMDiffAt_id
    refine p1hi_dinj_at hq (hsm.mdifferentiableAt (by simp)) (half_pos hc) ?_
    filter_upwards [ball_mem_nhds x₁ hs0'] with p hp
    have h1 := hlow p (ball_subset_ball (min_le_right _ _) hp)
    have h2 := key C hC W₀ hW₀ p (ball_subset_ball (min_le_left _ _) hp)
    have h3 := norm_sub_le_norm_sub_add_norm_sub
      ((p1Mob (C ((ψm).symm p)) (W₀ ((ψm).symm p)) : S2) : E3)
      ((p1Mob (C ((ψm).symm p)) ((ψm).symm p) : S2) : E3) ((p1Mob (C q) q : S2) : E3)
    have h4 := norm_nonneg (p - x₁)
    nlinarith
  · obtain ⟨hzd, hz2⟩ := hεz (hz.trans_lt (by linarith))
    set p : E2 := ψm z with hp
    have hpz : (ψm).symm p = z := p1ngA_symm_psi hz2
    have hp' : p ∈ ball x₁ s := hzd
    have h1 := hlow p (ball_subset_ball (min_le_right _ _) hp')
    have h2 := key C hC W₀ hW₀ p (ball_subset_ball (min_le_left _ _) hp')
    have h5 := key C hC W hW p (ball_subset_ball (min_le_left _ _) hp')
    rw [hpz] at h1 h2 h5
    rw [hval, norm_sub_rev] at h5
    have h3 := norm_sub_le_norm_sub_add_norm_sub ((p1Mob (C z) (W₀ z) : S2) : E3)
      ((p1Mob (C z) z : S2) : E3) ((p1Mob (C q) q : S2) : E3)
    have h4 : ‖p - x₁‖ = 0 := by
      have := norm_nonneg (p - x₁)
      nlinarith
    rw [← hpz, sub_eq_zero.1 (norm_eq_zero.1 h4), hx1]

end Slice

end GWMemoir
