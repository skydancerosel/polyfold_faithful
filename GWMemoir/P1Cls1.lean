import GWMemoir.P1Hol
import GWMemoir.P1CptCover

/-!
# Classification of the solutions of `Z̄_{0,3}(ℙ¹, [ℙ¹])`: holomorphic maps `S² → S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
genus `0`, three marked points and the class `[ℙ¹]` of `Q = S² = ℙ¹`, `J = jStd`: the
component-wise part of the classification of the solutions used for Gromov compactness.  On a
solution every component `u_C : S² → S²` is `jStd`-holomorphic; of degree `1 = 1 + 0 + …` one
component is a Möbius map and the others are constant.  On the objects of the charts the
components are `C⁰`-close to the centre of the chart (a Möbius map on the main sphere, a constant
on the ghosts), and in this regime the two statements below hold without degree theory.

## Main results

* **`p1cls_const_of_ne`**: a `jStd`-holomorphic map `h : S² → S²`, differentiable at every point,
  that misses one point of `S²` is constant (in a stereographic chart avoiding the missed point,
  `h` is a bounded holomorphic function on `S²`, read in the two charts of the domain as two
  bounded entire functions; Liouville);
* `p1cls_mobInv_close`: `M_p⁻¹` is uniformly close to the identity for `p` close to
  `(e₀, e₁, e₂)` (compactness of `S²`);
* **`p1cls_mob_near_id`**: there is `ε > 0` such that every holomorphic differentiable `h` with
  `d(h(y), y) < ε` for all `y` is the Möbius map `M_p`, `p = (h(e₀), h(e₁), h(e₂)) ∈ Conf₃`
  (`M_p⁻¹ ∘ h` fixes `e₀, e₁, e₂` and is close to the identity, `p1_hol_eq_id`);
* **`p1cls_mob_near`**: the same near any holomorphic automorphism `Φ` of `S²`: there is
  `ε > 0` such that a holomorphic `h` with `d(h(y), Φ(y)) < ε` is `M_p`,
  `p = (h(e₀), h(e₁), h(e₂))`;
* `p1cls_const_of_ne_hyps`, `p1cls_mob_near_hyps`: the hypotheses are met by the constant maps
  and by `Φ` itself.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Metric Filter

noncomputable section

namespace GWMemoir

/-! ## 1. A holomorphic map missing a point is constant -/

section Const

/-- The source of the chart `σ_s`: `s y₂ ≠ 1`. -/
lemma p1cls_mem_source {s : ℝ} (hs : s ^ 2 = 1) {y : S2} :
    y ∈ (holChart s hs).source ↔ s * (y : E3) 2 ≠ 1 := Iff.rfl

/-- `σ₁` is defined off `e₂`. -/
lemma p1cls_mem_source_one {y : S2} (hy : y ≠ pt 2) :
    y ∈ (holChart 1 (by norm_num)).source := by
  rw [p1cls_mem_source, one_mul]
  intro h
  apply hy
  have hs := S2_sq y
  have h0 : (y : E3) 0 = 0 := by nlinarith
  have h1 : (y : E3) 1 = 0 := by nlinarith
  apply Subtype.ext
  ext i
  fin_cases i
  · simp [pt, h0]
  · simp [pt, h1]
  · simp [pt, h]

/-- Every point of `S²` is in the source of `σ₁` or of `σ₋₁`. -/
lemma p1cls_mem_source_or (y : S2) :
    y ∈ (holChart 1 (by norm_num)).source ∨ y ∈ (holChart (-1) (by norm_num)).source := by
  rw [p1cls_mem_source, p1cls_mem_source]
  by_cases h : (1 : ℝ) * (y : E3) 2 = 1
  · right; intro h'; linarith
  · left; exact h

/-- `e₀` is in the source of both charts. -/
lemma p1cls_pt0_mem_source {s : ℝ} (hs : s ^ 2 = 1) : pt 0 ∈ (holChart s hs).source := by
  rw [p1cls_mem_source]
  simp [pt]

/-- **A holomorphic map missing `e₂` is constant on the source of each chart.** -/
lemma p1cls_const_on_source {g : S2 → S2}
    (hd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y)
    (hcr : sphere3.dbar jStd g = 0) (hg : ∀ y, g y ≠ pt 2) {s : ℝ} (hs : s ^ 2 = 1)
    {y y' : S2} (hy : y ∈ (holChart s hs).source) (hy' : y' ∈ (holChart s hs).source) :
    g y = g y' := by
  set σ := holChart 1 (by norm_num : (1 : ℝ) ^ 2 = 1)
  set τ := holChart s hs
  set F : ℂ → ℂ := fun z => σ (g (τ.symm z)) with hF
  have hmem : ∀ x, g x ∈ σ.source := fun x => p1cls_mem_source_one (hg x)
  have hdiff : Differentiable ℂ F := fun z =>
    p1h_differentiableAt_chart hs (by norm_num) (hd _) (hmem _) (p1h_holo_of_dbar hcr _)
  have hcont : Continuous fun x => σ (g x) := by
    have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
    exact σ.continuousOn.comp_continuous hgc hmem
  have hb : Bornology.IsBounded (range F) := by
    refine (isCompact_range hcont).isBounded.subset ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨τ.symm z, rfl⟩
  have e := hdiff.apply_eq_apply_of_bounded hb (τ y) (τ y')
  simp only [hF, τ.left_inv hy, τ.left_inv hy'] at e
  exact σ.injOn (hmem y) (hmem y') e

/-- **A holomorphic map missing `e₂` is constant.** -/
lemma p1cls_const_of_ne_pt2 {g : S2 → S2}
    (hd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y)
    (hcr : sphere3.dbar jStd g = 0) (hg : ∀ y, g y ≠ pt 2) (y : S2) : g y = g (pt 0) := by
  rcases p1cls_mem_source_or y with h | h
  · exact p1cls_const_on_source hd hcr hg _ h (p1cls_pt0_mem_source _)
  · exact p1cls_const_on_source hd hcr hg _ h (p1cls_pt0_mem_source _)

/-- A configuration with last point `q`. -/
lemma p1cls_exists_conf (q : S2) : ∃ p : p1Conf3, p.1.2.2 = q := by
  obtain ⟨i, j, hij, hi, hj⟩ := p1cpt_anchor2_exists q
  exact ⟨⟨(pt i, pt j, q), fun e => hij (pt_injective e), hi, hj⟩, rfl⟩

/-- **A holomorphic map `S² → S²` missing a point is constant** (degree `0`): `h` differentiable
at every point, `∂̄_{jStd} h = 0`, `h(y) ≠ p₀` for all `y`; then `h(y) = h(y')`. -/
theorem p1cls_const_of_ne {h : S2 → S2} (hd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y)
    (hcr : sphere3.dbar jStd h = 0) {p₀ : S2} (hp : ∀ y, h y ≠ p₀) (y y' : S2) :
    h y = h y' := by
  obtain ⟨p, hp2⟩ := p1cls_exists_conf p₀
  set Φ := (p1MobAut p).symm
  have hΦ : Φ.φ = p1MobInv p := rfl
  have hd' : ∀ x, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Φ.φ ∘ h) x := fun x =>
    ((Φ.smooth_φ _).mdifferentiableAt (by simp)).comp x (hd x)
  have hcr' : sphere3.dbar jStd (Φ.φ ∘ h) = 0 := by
    funext x
    have e := Φ.dbar_aut h x
    rw [hcr] at e
    exact e.trans (ContinuousLinearMap.comp_zero _)
  have hg' : ∀ x, (Φ.φ ∘ h) x ≠ pt 2 := by
    intro x e
    apply hp x
    have e2 : p1MobInv p (h x) = p1MobInv p (p1Pt p 2) := by
      rw [p1MobInv_eval]; exact e
    have := congrArg (p1Mob p) e2
    rwa [p1Mob_p1MobInv, p1Mob_p1MobInv, p1Pt_two, hp2] at this
  have e1 := p1cls_const_of_ne_pt2 hd' hcr' hg' y
  have e2 := p1cls_const_of_ne_pt2 hd' hcr' hg' y'
  have e : p1MobInv p (h y) = p1MobInv p (h y') := by
    simp only [comp_apply, hΦ] at e1 e2; rw [e1, e2]
  have := congrArg (p1Mob p) e
  rwa [p1Mob_p1MobInv, p1Mob_p1MobInv] at this

/-- A constant map is holomorphic. -/
lemma p1cls_dbar_const (q : S2) : sphere3.dbar jStd (fun _ : sphere3.S => q) = 0 := by
  funext y
  have hT : sphere3.Tu (E := E2) (fun _ : sphere3.S => q) y = 0 := by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun _ : S2 => q) y = 0
    exact mfderiv_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2))
  unfold NodalSurface.dbar
  rw [hT]
  ext v
  simp

/-- **The hypotheses of `p1cls_const_of_ne` are met** by every constant map `q`, missing `-q`. -/
theorem p1cls_const_of_ne_hyps (q : S2) :
    (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun _ : S2 => q) y) ∧
      sphere3.dbar jStd (fun _ : S2 => q) = 0 ∧ ∀ y : S2, (fun _ : S2 => q) y ≠ -q := by
  refine ⟨fun _ => mdifferentiableAt_const, ?_, fun _ e => ?_⟩
  · exact p1cls_dbar_const q
  · have h1 : (q : E3) = -(q : E3) := congrArg Subtype.val e
    have h2 : (q : E3) = 0 := by
      have : (2 : ℝ) • (q : E3) = 0 := by rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
      exact (smul_eq_zero.1 this).resolve_left (by norm_num)
    have := norm_eq_of_mem_sphere q
    rw [h2, norm_zero] at this
    exact zero_ne_one this

end Const

/-! ## 2. A holomorphic map close to a Möbius map is a Möbius map -/

section Mob

/-- `M_{(e₀, e₁, e₂)}⁻¹ = id`. -/
lemma p1cls_mobInv_std (x : S2) : p1MobInv p1Std x = x := by
  have h := p1Mob_std (p1MobInv p1Std x)
  rw [p1Mob_p1MobInv] at h
  exact h.symm

/-- **`M_p⁻¹` is uniformly close to the identity for `p` near `(e₀, e₁, e₂)`**: for every
`ε > 0` there is `r > 0` with `d(M_p⁻¹(x), x) < ε` for all `x` once `d(p, (e₀, e₁, e₂)) < r`. -/
theorem p1cls_mobInv_close {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ p : p1Conf3, dist p p1Std < r → ∀ x : S2, dist (p1MobInv p x) x < ε := by
  have hc : Continuous fun q : p1Conf3 × S2 => dist (p1MobInv q.1 q.2) q.2 :=
    (contMDiff_p1MobInv.continuous).dist continuous_snd
  have hev : ∀ᶠ p in 𝓝 p1Std, ∀ x ∈ (univ : Set S2), dist (p1MobInv p x) x < ε := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    have h0 : dist (p1MobInv p1Std x) x = 0 := by rw [p1cls_mobInv_std, dist_self]
    have := hc.continuousAt (x := (p1Std, x))
    exact this.eventually (gt_mem_nhds (by show dist (p1MobInv p1Std x) x < ε; rw [h0]; exact hε))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨r, hr, fun p hp x => hball hp x (mem_univ x)⟩

/-- `d(e_i, e_j) ≥ 1` for `i ≠ j`. -/
lemma p1cls_dist_pt {i j : Fin 3} (hij : i ≠ j) : 1 ≤ dist (pt i) (pt j) := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq]
  have : (1 : ℝ) ≤ ∑ k, dist ((pt i : E3) k) ((pt j : E3) k) ^ 2 := by
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [pt, Real.dist_eq]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ _ := Real.sqrt_le_sqrt this

/-- Points within `1/2` of `e₀, e₁, e₂` are distinct. -/
lemma p1cls_conf_of_close {a b c : S2} (ha : dist a (pt 0) < 1 / 2) (hb : dist b (pt 1) < 1 / 2)
    (hc : dist c (pt 2) < 1 / 2) : (a, b, c) ∈ p1Conf3 := by
  have h01 := p1cls_dist_pt (by decide : (0 : Fin 3) ≠ 1)
  have h02 := p1cls_dist_pt (by decide : (0 : Fin 3) ≠ 2)
  have h12 := p1cls_dist_pt (by decide : (1 : Fin 3) ≠ 2)
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · change a = b at e
    rw [e] at ha
    linarith [dist_triangle_left (pt 0) (pt 1) b]
  · change a = c at e
    rw [e] at ha
    linarith [dist_triangle_left (pt 0) (pt 2) c]
  · change b = c at e
    rw [e] at hb
    linarith [dist_triangle_left (pt 1) (pt 2) c]

/-- The triple of values `(h(e₀), h(e₁), h(e₂))`. -/
def p1clsTrip (h : S2 → S2) : S2 × S2 × S2 := (h (pt 0), h (pt 1), h (pt 2))

/-- **A holomorphic map close to the identity is a Möbius map**: there is `ε > 0` such that
every `h : S² → S²`, differentiable at every point, with `∂̄_{jStd} h = 0` and
`d(h(y), y) < ε` for all `y`, has `p = (h(e₀), h(e₁), h(e₂)) ∈ Conf₃` and `h = M_p`. -/
theorem p1cls_mob_near_id : ∃ ε > 0, ∀ h : S2 → S2,
    (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y) → sphere3.dbar jStd h = 0 →
    (∀ y, dist (h y) y < ε) →
      ∃ hp : p1clsTrip h ∈ p1Conf3, h = p1Mob ⟨p1clsTrip h, hp⟩ := by
  have hE := p1HolEps_pos
  obtain ⟨r, hr, hclose⟩ := p1cls_mobInv_close (half_pos hE)
  refine ⟨min (min r (1 / 2)) (p1HolEps / 2), lt_min (lt_min hr (by norm_num)) (half_pos hE),
    fun h hd hcr hcl => ?_⟩
  have hcl' : ∀ y, dist (h y) y < min r (1 / 2) := fun y =>
    (hcl y).trans_le (min_le_left _ _)
  have hcl2 : ∀ y, dist (h y) y < p1HolEps / 2 := fun y => (hcl y).trans_le (min_le_right _ _)
  have hp : p1clsTrip h ∈ p1Conf3 :=
    p1cls_conf_of_close ((hcl' _).trans_le (min_le_right _ _))
      ((hcl' _).trans_le (min_le_right _ _)) ((hcl' _).trans_le (min_le_right _ _))
  refine ⟨hp, ?_⟩
  set p : p1Conf3 := ⟨p1clsTrip h, hp⟩
  have hpd : dist p p1Std < r := by
    have e : dist p p1Std = dist (p1clsTrip h) (pt 0, pt 1, pt 2) := rfl
    rw [e, Prod.dist_eq, Prod.dist_eq]
    exact max_lt ((hcl' _).trans_le (min_le_left _ _))
      (max_lt ((hcl' _).trans_le (min_le_left _ _)) ((hcl' _).trans_le (min_le_left _ _)))
  set Φ := (p1MobAut p).symm
  have hΦ : Φ.φ = p1MobInv p := rfl
  set g : S2 → S2 := p1MobInv p ∘ h with hg
  have hdg : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y := fun y =>
    ((contMDiff_p1MobInv_left p _).mdifferentiableAt (by simp)).comp y (hd y)
  have hcrg : sphere3.dbar jStd g = 0 := by
    funext x
    have e := Φ.dbar_aut h x
    rw [hcr] at e
    exact e.trans (ContinuousLinearMap.comp_zero _)
  have hcg : ∀ y : S2, ‖(g y : E3) - (y : E3)‖ < p1HolEps := by
    intro y
    have h1 := hclose p hpd (h y)
    have h2 := hcl2 y
    have : dist (g y) y < p1HolEps := by
      calc dist (g y) y ≤ dist (g y) (h y) + dist (h y) y := dist_triangle _ _ _
        _ < p1HolEps / 2 + p1HolEps / 2 := add_lt_add h1 h2
        _ = p1HolEps := by ring
    rwa [Subtype.dist_eq, dist_eq_norm] at this
  have hfix : ∀ i, g (pt i) = pt i := by
    intro i
    have e : h (pt i) = p1Pt p i := by fin_cases i <;> rfl
    rw [hg, comp_apply, e, p1MobInv_eval]
  have hid := p1_hol_eq_id hdg hcrg hcg hfix
  funext y
  have e := congrFun hid y
  rw [hg, comp_apply] at e
  have := congrArg (p1Mob p) e
  rwa [p1Mob_p1MobInv] at this

/-- `h = M_p` with `p ∈ Conf₃` forces `p = (h(e₀), h(e₁), h(e₂))`. -/
lemma p1cls_trip_of_eq {h : S2 → S2} {p : p1Conf3} (e : h = p1Mob p) : p1clsTrip h = p.1 := by
  subst e
  simp only [p1clsTrip, p1Mob_eval]
  rfl

/-- **A holomorphic map close to a holomorphic automorphism is a Möbius map**: for every
holomorphic automorphism `Φ` of `S²` there is `ε > 0` such that every `h : S² → S²`,
differentiable at every point, with `∂̄_{jStd} h = 0` and `d(h(y), Φ(y)) < ε` for all `y`, has
`p = (h(e₀), h(e₁), h(e₂)) ∈ Conf₃` and `h = M_p`. -/
theorem p1cls_mob_near (Φ : HolAutS2) : ∃ ε > 0, ∀ h : S2 → S2,
    (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y) → sphere3.dbar jStd h = 0 →
    (∀ y, dist (h y) (Φ.φ y) < ε) →
      ∃ hp : p1clsTrip h ∈ p1Conf3, h = p1Mob ⟨p1clsTrip h, hp⟩ := by
  obtain ⟨ε₀, hε₀, H⟩ := p1cls_mob_near_id
  have huc : UniformContinuous Φ.ψ :=
    CompactSpace.uniformContinuous_of_continuous Φ.smooth_ψ.continuous
  obtain ⟨ε, hε, hu⟩ := Metric.uniformContinuous_iff.1 huc ε₀ hε₀
  refine ⟨ε, hε, fun h hd hcr hcl => ?_⟩
  set g : S2 → S2 := Φ.ψ ∘ h with hg
  have hdg : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y := fun y =>
    ((Φ.smooth_ψ _).mdifferentiableAt (by simp)).comp y (hd y)
  have hcrg : sphere3.dbar jStd g = 0 := by
    funext x
    have e := Φ.symm.dbar_aut h x
    rw [hcr] at e
    exact e.trans (ContinuousLinearMap.comp_zero _)
  have hcg : ∀ y, dist (g y) y < ε₀ := fun y => by
    have := hu (hcl y)
    rwa [Φ.left] at this
  obtain ⟨hq, eq⟩ := H g hdg hcrg hcg
  set q : p1Conf3 := ⟨p1clsTrip g, hq⟩
  -- `h = Φ ∘ M_q`, a holomorphic automorphism; its values at `eᵢ` are the triple of `h`
  set Ψ := p1MAutComp (p1MobAut q) Φ
  have hΨ : ∀ y, Ψ.φ y = h y := fun y => by
    change Φ.φ (p1Mob q y) = h y
    rw [← eq, hg, comp_apply, Φ.right]
  have hinj : Injective Ψ.φ := Function.LeftInverse.injective Ψ.left
  have hp : p1clsTrip h ∈ p1Conf3 := by
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · exact absurd (pt_injective (hinj (((hΨ _).trans e).trans (hΨ _).symm))) (by decide)
    · exact absurd (pt_injective (hinj (((hΨ _).trans e).trans (hΨ _).symm))) (by decide)
    · exact absurd (pt_injective (hinj (((hΨ _).trans e).trans (hΨ _).symm))) (by decide)
  refine ⟨hp, ?_⟩
  have := p1Mob_unique ⟨p1clsTrip h, hp⟩ Ψ fun i => by
    rw [hΨ]; fin_cases i <;> rfl
  funext y
  rw [← hΨ, this]

/-- **The hypotheses of `p1cls_mob_near` are met** by `Φ` itself, which is `M_p` for
`p = (Φ(e₀), Φ(e₁), Φ(e₂))`. -/
theorem p1cls_mob_near_hyps (Φ : HolAutS2) :
    (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.φ y) ∧ sphere3.dbar jStd Φ.φ = 0 ∧
      ∀ ε > (0 : ℝ), ∀ y, dist (Φ.φ y) (Φ.φ y) < ε := by
  refine ⟨fun y => (Φ.smooth_φ y).mdifferentiableAt (by simp), ?_, fun ε hε y => by
    rwa [dist_self]⟩
  funext x
  have e := Φ.dbar_aut (id : sphere3.S → S2) x
  have h0 : sphere3.dbar jStd (id : sphere3.S → S2) x = 0 := congrFun dbar_ncMU x
  rw [h0] at e
  exact e.trans (ContinuousLinearMap.comp_zero _)

end Mob

end GWMemoir
