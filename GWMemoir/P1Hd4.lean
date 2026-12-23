import GWMemoir.P1Hd3

/-!
# Minimal rotations, and the area under Möbius maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9.

* `p1hdMinL p q`: the minimal rotation carrying `p` to `q`, `q ≠ -p`; `p1hd_min_isRot`;
  **`p1hd_min_family`**: for smooth `p, q : S² → S²`, nowhere antipodal, a smooth family of
  rotations `c` with `M_{c(y)}(p(y)) = q(y)`, given by an explicit formula in `p(y)`, `q(y)`, and
  equal to the identity where `p = q`.
* `p1hd_area_off`: a map which misses a point has area `0`; **`p1hd_area_mob`**,
  **`p1hd_area_dom`**: the area is unchanged by a Möbius map of the target or of the domain.
* `p1hd_exists_rot`: rotations act transitively; **`p1hd_lift_rot_at`**: `p1hd_lift_rot` at an
  arbitrary point.
-/

set_option maxSynthPendingDepth 3

open scoped ContDiff Topology Manifold
open Set Function Filter Metric MeasureTheory

noncomputable section
namespace GWMemoir

/-- **The minimal rotation** carrying `p` to `q`, `q ≠ -p`. -/
def p1hdMinL (p q : E3) : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 - ((1 + inner ℝ p q)⁻¹ • innerSL ℝ (p + q)).smulRight (p + q) +
    ((2 : ℝ) • innerSL ℝ p).smulRight q

lemma p1hdMinL_apply (p q v : E3) : p1hdMinL p q v =
    v - ((1 + inner ℝ p q)⁻¹ * inner ℝ (p + q) v) • (p + q) + (2 * inner ℝ p v) • q := by
  simp [p1hdMinL, inner_add_left, mul_add]

lemma p1hdMinL_self {p : E3} (hp : inner ℝ p p = 1) :
    p1hdMinL p p = ContinuousLinearMap.id ℝ E3 := by
  ext1 v
  rw [p1hdMinL_apply, hp, inner_add_left]
  change _ = v
  module

/-- It is a rotation carrying `p` to `q`. -/
theorem p1hd_min_isRot {p q : E3} (hp : inner ℝ p p = 1) (hq : inner ℝ q q = 1)
    (hd : 1 + inner ℝ p q ≠ 0) :
    p1hdMinL p q p = q ∧ ∃ R : E3 ≃ₗᵢ[ℝ] E3, IsRot R ∧ ∀ w, R w = p1hdMinL p q w := by
  have he : (1 + inner ℝ p q) * (1 + inner ℝ p q)⁻¹ = 1 := mul_inv_cancel₀ hd
  have h0 : p1hdMinL p q p = q := by
    rw [p1hdMinL_apply, inner_add_left, hp, real_inner_comm p q, mul_comm, he]
    module
  refine ⟨h0, ?_⟩
  obtain ⟨a, ha, hpa⟩ := p1hd_exists_normal hp
  obtain ⟨h1, h2, h3, h4, h5⟩ := p1hd_cross_basis hp ha hpa
  have hperp : ∀ v, inner ℝ p v = 0 → p1hdMinL p q v =
      v - (inner ℝ v q * (1 + inner ℝ p q)⁻¹) • (p + q) := fun v hv => by
    rw [p1hdMinL_apply, inner_add_left, hv, real_inner_comm v q]
    module
  obtain ⟨s1, s2⟩ := p1hd_step hp hq ha hpa hd
  rw [← hperp a hpa] at s1 s2
  have hb : p1hdMinL p q (crossL p a) = crossL q (p1hdMinL p q a) := by
    have k1 := p1hd_expand hp ha hpa q
    have k2 := p1hd_inner_expand hp ha hpa q q
    rw [hq] at k2
    have k3 : crossL q p = inner ℝ (crossL p a) q • a - inner ℝ a q • crossL p a := by
      conv_lhs => rw [k1]
      simp only [map_add, map_smul, add_apply, smul_apply, p1hd_cross_self]
      rw [p1hd_cross_skew a p, p1hd_cross_skew (crossL p a) p, h1]
      module
    have k4 : crossL q a = inner ℝ p q • crossL p a - inner ℝ (crossL p a) q • p := by
      conv_lhs => rw [k1]
      simp only [map_add, map_smul, add_apply, smul_apply, p1hd_cross_self]
      rw [p1hd_cross_skew (crossL p a) a, h2]
      module
    rw [hperp _ h4, hperp _ hpa, map_sub, map_smul, map_add, p1hd_cross_self, k3, k4]
    generalize (1 + inner ℝ p q)⁻¹ = e at he
    set x := inner ℝ a q
    set y := inner ℝ (crossL p a) q
    set z := inner ℝ p q
    rw [k1]
    set b := crossL p a
    have m1 : y * e * z = y - y * e := by linear_combination y * he
    have m2 : 1 - y * e * y = z + x * e * x := by linear_combination e * k2 - (1 - z) * he
    have e1 : b - (y * e) • (p + (x • a + y • b + z • p)) =
      (1 - y * e * y) • b - (y * e + y * e * z) • p - (y * e * x) • a := by module
    have e2 : z • b - y • p - (x * e) • (y • a - x • b + 0) =
      (z + x * e * x) • b - y • p - (y * e * x) • a := by module
    rw [e1, e2, m1, m2]
    module
  obtain ⟨R, hR, hRw⟩ := p1hd_frm_isRot hp ha hpa hq s1 s2
  refine ⟨R, hR, fun w => ?_⟩
  rw [hRw, p1hdFrm_apply, ← hb]
  conv_rhs => rw [p1hd_expand hp ha hpa w, map_add, map_add, map_smul, map_smul, map_smul, h0]

lemma p1hdMinL_smooth {p q : E3} (hd : 1 + inner ℝ p q ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : E3 × E3 => p1hdMinL x.1 x.2) (p, q) := by
  have a : ContDiffAt ℝ ∞ (fun x : E3 × E3 => x.1) (p, q) := contDiffAt_fst
  have b : ContDiffAt ℝ ∞ (fun x : E3 × E3 => x.2) (p, q) := contDiffAt_snd
  have ab := a.add b
  have i1 : ContDiffAt ℝ ∞ (fun x : E3 × E3 => innerSL ℝ (x.1 + x.2)) (p, q) :=
    (innerSL ℝ).contDiff.contDiffAt.comp _ ab
  have i2 : ContDiffAt ℝ ∞ (fun x : E3 × E3 => innerSL ℝ x.1) (p, q) :=
    (innerSL ℝ).contDiff.contDiffAt.comp _ a
  have i3 : ContDiffAt ℝ ∞ (fun x : E3 × E3 => (1 + inner ℝ x.1 x.2)⁻¹) (p, q) :=
    (contDiffAt_const.add (a.inner ℝ b)).inv hd
  have i4 : ContDiffAt ℝ ∞ (fun x : E3 × E3 => (1 + inner ℝ x.1 x.2)⁻¹ • innerSL ℝ (x.1 + x.2))
    (p, q) := i3.smul i1
  have i5 : ContDiffAt ℝ ∞ (fun x : E3 × E3 => (2 : ℝ) • innerSL ℝ x.1) (p, q) :=
    i2.const_smul (2 : ℝ)
  exact (contDiffAt_const.sub (i4.smulRight ab)).add (i5.smulRight b)

/-- The triple of the minimal rotation carrying `p` to `q`; it is smooth in `(p, q)`. -/
theorem p1hd_min_family {p q : S2 → S2} (hp : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ p)
    (hq : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ q) (hd : ∀ y, 1 + inner ℝ (p y : E3) (q y) ≠ 0) :
    ∃ c : S2 → p1Conf3, ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c ∧ (∀ y, P1hdIsRot (c y)) ∧
      (∀ y, p1Mob (c y) (p y) = q y) ∧
      (∀ y w, ((p1Mob (c y) w : S2) : E3) = p1hdMinL (p y) (q y) w) ∧
      ∀ y, p y = q y → c y = p1Std := by
  have h1 : ∀ y : S2, inner ℝ (y : E3) y = 1 := fun y => by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have hp' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ fun y => (p y : E3) :=
    (contMDiff_coe_sphere (n := 2)).comp hp
  have hq' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ fun y => (q y : E3) :=
    (contMDiff_coe_sphere (n := 2)).comp hq
  have hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun y => p1hdMinL (p y) (q y) := fun y => by
    have k := p1hdMinL_smooth (hd y)
    exact k.contMDiffAt.comp (f := fun y => ((p y : E3), (q y : E3))) y
      ((hp' y).prodMk_space (hq' y))
  obtain ⟨c, hc, hcr, hcT⟩ := p1hd_exists_conf hs fun y => (p1hd_min_isRot (h1 _) (h1 _) (hd y)).2
  refine ⟨c, hc, hcr, fun y => Subtype.ext ?_, hcT, fun y hy => p1Mob_inj fun w =>
    Subtype.ext ?_⟩
  · rw [hcT, (p1hd_min_isRot (h1 _) (h1 _) (hd y)).1]
  · rw [hcT, hy, p1hdMinL_self (h1 _), p1Mob_std]; rfl

/-- A map with values off a point has area zero. -/
theorem p1hd_area_off {w : S2 → S2} (hw : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ w) {q : S2}
    (h : ∀ y, w y ≠ -q) (x : S2) : sphere3.area omS2 w x = 0 := by
  have hsrc : (extChartAt 𝓘(ℝ, E2) q).source = {-q}ᶜ := by
    rw [extChartAt_source]
    exact stereographic'_source (n := 2) (-q)
  set e := extChartAt 𝓘(ℝ, E2) q with he
  have hVs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun y => e (w y) := fun y =>
    (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E2)) (n := ∞) (x := q) (by
      rw [← extChartAt_source 𝓘(ℝ, E2), hsrc]; exact h y)).comp y (hw y)
  obtain ⟨R, hR⟩ := (isCompact_range hVs.continuous).isBounded.subset_ball 0
  have h1 := p1na_area_eq_zero_of_chart (X := sphere3) omS2 q (c := (0 : E2)) (R := R)
    (by rw [S2_target]; exact subset_univ _) (P := ∅) (V := fun y => e (w y))
    ⟨hVs.continuous, fun y _ => (hVs y).of_le (by simp),
      fun _ h => absurd h (Finset.notMem_empty _)⟩ (fun y => hR ⟨y, rfl⟩) x
  have h2 : (fun y : S2 => e.symm (e (w y))) = w := funext fun y =>
    e.left_inv (by rw [hsrc]; exact h y)
  rw [← h2]
  exact h1

/-- **The area under a Möbius map of the target.** -/
theorem p1hd_area_mob {u : S2 → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (c : p1Conf3)
    (x : S2) : sphere3.area omS2 (fun y => p1Mob c (u y)) x = sphere3.area omS2 u x := by
  let U : P1jcUnif jStd := ⟨p1MAutDiffeo (p1MobAut c), fun q v => (p1Mob_holo c q v).symm⟩
  exact U.area p1jc_tame_jStd (X := sphere3) (u := u)
    (p1hd_adm fun y => p1hd_mob_smoothAt contMDiffAt_const (hu y)) x

/-- **The area under a Möbius map of the domain.** -/
theorem p1hd_area_dom {u : S2 → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (c : p1Conf3)
    (x : S2) : sphere3.area omS2 (fun y => u (p1Mob c y)) x = sphere3.area omS2 u x := by
  have hφ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1Mob c) := contMDiff_p1Mob_left c
  have h1 : sphere3.area omS2 (fun y => u (p1Mob c y)) x =
      p1jcT sphere3 univ (p1Mob c) (p1jcH u) := by
    have h0 : sphere3.area omS2 (fun y => u (p1Mob c y)) x =
        p1jcT sphere3 (connectedComponent (α := sphere3.S) x) (p1Mob c) (p1jcH u) := by
      refine (p1na_area_eq (X := sphere3) omS2 (fun y => u (p1Mob c y)) x).trans ?_
      refine congrArg (fun F => sphere3.surfaceIntegral
        ((connectedComponent (α := sphere3.S) x).indicator F)) (funext fun y => ?_)
      ext a b
      have h2 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => u (p1Mob c y)) y : E2 →L[ℝ] E2) =
          (p1jcD u (p1Mob c y)).comp (p1jcD (p1Mob c) y) :=
        mfderiv_comp (I' := 𝓘(ℝ, E2)) y ((hu _).mdifferentiableAt (by simp))
          ((hφ y).mdifferentiableAt (by simp))
      refine Eq.trans ?_ (p1jc_H_eq hu (p1Mob c y) (p1jcD (p1Mob c) y a) (p1jcD (p1Mob c) y b))
      change omS2.form (u (p1Mob c y))
        ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => u (p1Mob c y)) y : E2 →L[ℝ] E2) a)
        ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => u (p1Mob c y)) y : E2 →L[ℝ] E2) b) = _
      rw [h2]; rfl
    exact h0.trans (congrArg (fun D => p1jcT sphere3 D (p1Mob c) (p1jcH u)) (p1hd_comp_univ x))
  have hT : ∀ (v : S2 → S2), p1jcT sphere3 univ v (fun _ => 1) = sphere3.area omS2 v x := fun v =>
    (congrArg (fun D => p1jcT sphere3 D v fun _ => 1) (p1hd_comp_univ x).symm).trans
      (p1jc_T_one sphere3 v x)
  have h3 := p1jc_T_compare (p1jc_H_smooth hu) (p1hd_adm hφ) (p1hd_adm contMDiff_id)
    (C := univ) isOpen_univ isClosed_univ (D := univ) isOpen_univ isClosed_univ
  have h4 : sphere3.area omS2 (p1Mob c) x = sphere3.area omS2 (id : S2 → S2) x :=
    p1hd_area_mob contMDiff_id c x
  have h5 : 0 < sphere3.area omS2 (id : S2 → S2) x := by
    rw [p1hd_area_pt id x (pt 0)]; exact p1soA_pos
  have e1 := hT (p1Mob c)
  have e2 := hT id
  have e3 := p1hd_area_T hu x
  rw [h1]
  rw [e3]
  refine mul_right_cancel₀ h5.ne' ?_
  rw [← e2]
  refine h3.trans ?_
  rw [e1, h4, ← e2]

/-- Rotations act transitively. -/
theorem p1hd_exists_rot (p q : S2) : ∃ c : p1Conf3, P1hdIsRot c ∧ p1Mob c p = q := by
  have h1 : ∀ y : S2, inner ℝ (y : E3) y = 1 := fun y => by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  obtain ⟨a, ha, hpa⟩ := p1hd_exists_normal (h1 p)
  obtain ⟨b, hb, hqb⟩ := p1hd_exists_normal (h1 q)
  obtain ⟨R, hR, hRw⟩ := p1hd_frm_isRot (h1 p) ha hpa (h1 q) hb hqb
  refine ⟨p1hdConf R, ⟨R, hR, p1Mob_p1hdConf hR⟩, Subtype.ext ?_⟩
  rw [p1Mob_p1hdConf hR, rotS_coe, hRw, p1hdFrm_V (h1 p) ha hpa]

/-- `p1hd_lift_rot` at an arbitrary point. -/
theorem p1hd_lift_rot_at {u v : S2 → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v) {p : S2} (huv : ∀ᶠ y in 𝓝 p, u y = v y)
    (ha : sphere3.area omS2 u (pt 0) = sphere3.area omS2 v (pt 0)) :
    ∃ c : S2 → p1Conf3, ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c ∧ (∀ y, P1hdIsRot (c y)) ∧
      (∀ y, p1Mob (c y) (v y) = u y) ∧ ∀ᶠ y in 𝓝 p, c y = p1Std := by
  obtain ⟨κ, -, hκ⟩ := p1hd_exists_rot (pt 2) p
  have hκs := contMDiff_p1Mob_left κ
  have hκi := contMDiff_p1MobInv_left κ
  have h1 : ∀ᶠ y in 𝓝 (pt 2 : S2), u (p1Mob κ y) = v (p1Mob κ y) :=
    hκs.continuous.continuousAt.eventually (by rw [hκ]; exact huv)
  obtain ⟨c, hc, hcr, hcu, hc2⟩ := p1hd_lift_rot (hu.comp hκs) (hv.comp hκs) h1
    ((p1hd_area_dom hu κ _).trans (ha.trans (p1hd_area_dom hv κ _).symm))
  have hκ' : p1MobInv κ p = pt 2 := by rw [← hκ, p1MobInv_p1Mob]
  refine ⟨fun y => c (p1MobInv κ y), hc.comp hκi, fun y => hcr _, fun y => ?_, ?_⟩
  · have := hcu (p1MobInv κ y)
    simpa only [comp_apply, p1Mob_p1MobInv] using this
  · exact hκi.continuous.continuousAt.eventually (by rw [hκ']; exact hc2)
end GWMemoir
