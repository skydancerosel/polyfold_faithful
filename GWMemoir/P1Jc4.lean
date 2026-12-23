import GWMemoir.P1Jc3
import GWMemoir.P1Sol9

/-!
# The sphere with an almost complex structure tamed by `ω`

`ω = omS2` is the area form of the round sphere, `J` a smooth almost complex structure on `S²`.

* `P1jcTame J`: `ω(v, J v) > 0` for `v ≠ 0`; `p1jc_tame_jStd`, `p1jc_compatible_jStd`: `jStd` has this
  property, and is compatible with `ω`.
* `p1jcSph J`: the closed surface `(S², J)`; `p1jc_areaSgn`: the orientation sign of a chart from an
  alternating form; **`p1jc_surfaceIntegral`**: the surface integral over `(S², J)` is the same
  for all tamed `J`; `p1jc_area_id`: the area of `(S², J)` is `p1soA`.
* **`p1jc_area_inj`**: a holomorphic map to `(S², jStd)`, injective on a component, has area `p1soA`
  there.
* `p1jcH g`: the density of `g*ω` for smooth `g : S² → S²`; `p1jc_H_smooth`, **`p1jc_H_eq`**.
-/

set_option maxSynthPendingDepth 3

open Set Function MeasureTheory Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace GWMemoir

/-! ## 1. The sphere with an almost complex structure -/

section Sph

/-- `J` is tamed by `ω`: `ω(v, J v) > 0` for `v ≠ 0`. -/
def P1jcTame (J : AlmostComplexStructure E2 S2) : Prop :=
  ∀ q v, v ≠ 0 → 0 < omS2.form q v (J.J q v)

/-- `(S², J)` as a surface without marked points and nodes. -/
abbrev p1jcSph (J : AlmostComplexStructure E2 S2) : NodalSurface 0 where
  S := S2
  j := J
  marked := ⟨Fin.elim0, fun i => i.elim0⟩
  nodes := ∅
  finite_nodes := finite_empty
  not_diag := by simp
  disjoint := by simp
  marked_not_nodal := by simp
  connected := connectedSpace_quot _

lemma p1jc_omS2_apply (q : S2) (v w : E2) :
    omS2.form q v w = inner ℝ (crossL (q : E3) (incD q v)) (incD q w) := rfl

lemma p1jc_incD_j (q : S2) (v : E2) : incD q (jStdMap q v) = crossL (q : E3) (incD q v) :=
  incD_retrD_of_perp q (inner_crossL_self _ _)

/-- **`jStd` is compatible with `ω`.** -/
theorem p1jc_tame_jStd : P1jcTame jStd := fun q v hv => by
  change 0 < omS2.form q v (jStdMap q v)
  rw [p1jc_omS2_apply, p1jc_incD_j, real_inner_self_eq_norm_sq]
  refine pow_pos (norm_pos_iff.2 fun h => hv ?_) 2
  have h1 := crossL_crossL (q : E3) (incD q v)
  rw [h, map_zero, inner_incD, zero_smul, zero_sub, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere] at h1
  have h2 : incD q v = 0 := by simpa using h1.symm
  rw [← retrD_incD q v, h2, map_zero]

theorem p1jc_compatible_jStd : IsCompatible omS2 jStd := by
  refine ⟨fun q v w => ?_, p1jc_tame_jStd⟩
  change omS2.form q (jStdMap q v) (jStdMap q w) = _
  have h1 := crossL_crossL (q : E3) (incD q v)
  rw [inner_incD, zero_smul, zero_sub, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere] at h1
  have h2 := omS2.antisymm q (jStdMap q v) (jStdMap q w)
  rw [p1jc_omS2_apply, p1jc_incD_j, p1jc_incD_j, h1] at *
  have h3 : inner ℝ (incD q v) (crossL (q : E3) (incD q w)) =
      omS2.form q w v := by rw [p1jc_omS2_apply, real_inner_comm]
  have h4 := omS2.antisymm q v w
  simp only [one_pow, one_smul, inner_neg_left]
  rw [h3, h4]

/-- **The orientation sign** of `j` in a chart is that of any alternating form `B` with
`B(v, j v) > 0`. -/
lemma p1jc_areaSgn {m : ℕ} (X : NodalSurface m) (i : X.S) {y : E2}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target) (B : E2 →L[ℝ] E2 →L[ℝ] ℝ) (h0 : ∀ v, B v v = 0)
    (hB : ∀ v, v ≠ 0 → 0 < B v (X.j.J (X.areaPt i y) v)) :
    X.areaSgn i y = SignType.sign (B (X.areaT i y (areaE 0)) (X.areaT i y (areaE 1))) := by
  set q := X.areaPt i y with hq
  have hi : q ∈ (extChartAt 𝓘(ℝ, E2) i).source := NodalSurface.areaPt_mem hy
  have hxx := mem_extChartAt_source (I := 𝓘(ℝ, E2)) q
  obtain ⟨w, hw⟩ : ∃ w, w = X.areaJ i y (areaE 0) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = X.areaT i y (areaE 0) := ⟨_, rfl⟩
  -- `J v = T w`
  have h1 : X.areaT i y w = X.j.J q v := by
    rw [hw, hv]
    simp only [NodalSurface.areaJ, NodalSurface.areaT, ContinuousLinearMap.comp_apply]
    rw [tangentCoordChange_comp ⟨⟨hxx, hi⟩, hxx⟩, tangentCoordChange_self hxx]
  have hvne : v ≠ 0 := fun h => by
    have h2 : tangentCoordChange 𝓘(ℝ, E2) q i q v = areaE 0 := by
      rw [hv]
      simp only [NodalSurface.areaT]
      rw [tangentCoordChange_comp ⟨⟨hi, hxx⟩, hi⟩, tangentCoordChange_self hi]
    rw [h, map_zero] at h2
    have := congrArg (fun e : E2 => e 0) h2
    simp [areaE] at this
  have hw2 : w = w 0 • areaE 0 + w 1 • areaE 1 := by
    ext i; fin_cases i <;> simp [areaE]
  have hpos := hB v hvne
  rw [← h1, hw2, map_add, map_smul, map_smul, map_add, map_smul, map_smul, ← hv, h0, smul_zero,
    zero_add, smul_eq_mul] at hpos
  rw [NodalSurface.areaSgn, ← hw, ← hv]
  generalize B v (X.areaT i y (areaE 1)) = b at hpos ⊢
  congr 1
  rcases lt_trichotomy (w 1) 0 with h | h | h
  · have : b < 0 := by nlinarith
    rw [sign_neg h, sign_neg this]
  · rw [h, zero_mul] at hpos; exact absurd hpos (lt_irrefl _)
  · have : 0 < b := by nlinarith
    rw [sign_pos h, sign_pos this]

lemma p1jc_omS2_self (q : S2) (v : E2) : omS2.form q v v = 0 := by
  have := omS2.antisymm q v v; linarith

/-- **The surface integral over `S²` is the same for all tamed structures.** -/
theorem p1jc_surfaceIntegral {J J' : AlmostComplexStructure E2 S2} (hJ : P1jcTame J)
    (hJ' : P1jcTame J') (σ : S2 → E2 →L[ℝ] E2 →L[ℝ] ℝ) :
    (p1jcSph J).surfaceIntegral σ = (p1jcSph J').surfaceIntegral σ := by
  have h : ∀ (i : S2) (τ : S2 → E2 →L[ℝ] E2 →L[ℝ] ℝ),
      (p1jcSph J).chartIntegral i τ = (p1jcSph J').chartIntegral i τ := fun i τ => by
    rw [NodalSurface.chartIntegral_eq_areaDens, NodalSurface.chartIntegral_eq_areaDens]
    refine setIntegral_congr_fun (isOpen_extChartAt_target i).measurableSet fun y hy => ?_
    have e := (p1jc_areaSgn (p1jcSph J) i hy _ (p1jc_omS2_self _) (hJ _)).trans
      (p1jc_areaSgn (p1jcSph J') i hy _ (p1jc_omS2_self _) (hJ' _)).symm
    exact congrArg (· * _) e
  unfold NodalSurface.surfaceIntegral
  exact finsum_congr fun i => h i _

/-- `(S², jStd)` with and without marked points: the area is the same. -/
lemma p1jc_area_sphere3 (u : S2 → S2) (x : S2) :
    (p1jcSph jStd).area omS2 u x = sphere3.area omS2 u x := rfl

/-- **The area of `S²`, seen on `(S², J)`, is `p1soA`.** -/
theorem p1jc_area_id {J : AlmostComplexStructure E2 S2} (hJ : P1jcTame J) (x : S2) :
    (p1jcSph J).area omS2 (id : S2 → S2) x = p1soA := by
  have h1 : (p1jcSph J).area omS2 (id : S2 → S2) x = (p1jcSph jStd).area omS2 (id : S2 → S2) x :=
    p1jc_surfaceIntegral hJ p1jc_tame_jStd _
  rw [h1, p1jc_area_sphere3]
  have hc : ∀ x : S2, connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ
  exact p1so_area_congr_comp (X := sphere3) ((hc x).trans (hc (pt 0)).symm)

end Sph

/-! ## 2. The area of an injective holomorphic map -/

/-- **A holomorphic map which is injective and not constant on a component has area `p1soA`
there.** -/
theorem p1jc_area_inj {m : ℕ} {X : NodalSurface m} {u : X.S → S2} (hu : P1soHol X u) (x : X.S)
    (hi : InjOn u (connectedComponent x)) : X.area omS2 u x = p1soA := by
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  set C := connectedComponent x with hC
  have hCo : IsOpen C := isOpen_connectedComponent
  have hN : ∀ y ∈ C, P1soNC X u y := fun y hy => by
    refine (p1so_local hu y).resolve_left fun h => ?_
    have : (𝓝[≠] y).NeBot := p1so_neBot X y
    obtain ⟨y', h2, h3⟩ := (Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds
      (inter_mem h (hCo.mem_nhds hy))) (self_mem_nhdsWithin (s := ({y}ᶜ : Set X.S)))).exists
    exact h3 (hi h2.2 hy h2.1)
  have him : u '' C = univ := p1so_surj hu x hN
  let _ : MeasurableSpace X.S := borel X.S
  have : BorelSpace X.S := ⟨rfl⟩
  obtain ⟨ρ, s, hsupp, hρ1, hsum⟩ := p1na_surfaceIntegral_eq_sum X
  have e1 := p1so_Nu_component hu ρ s hsupp hsum x
  have e2 := p1so_Nu_inj hu ρ s hsupp hρ1 hCo hi hN (B := univ) MeasurableSet.univ
  rw [preimage_univ, inter_univ, inter_univ, him, e1, p1so_sig_univ] at e2
  have hge := p1so_area_ge hu x hN
  have hA := p1soA_pos
  exact (ENNReal.ofReal_eq_ofReal_iff (hA.le.trans hge) hA.le).1 e2

/-! ## 3. The pull-back of `ω` by a smooth map of the sphere -/

section Density

/-- `g : S² → S²` extended to `ℝ³ \ 0`, with values in `ℝ³`. -/
def p1jcExt (g : S2 → S2) (x : E3) : E3 := (g (retr x) : E3)

lemma p1jc_ext_smooth {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) (q : S2) :
    ContDiffAt ℝ ∞ (p1jcExt g) (q : E3) :=
  contMDiffAt_iff_contDiffAt.1 ((contMDiff_coe_sphere (n := 2) (g (retr (q : E3)))).comp (q : E3)
    ((hg _).comp (q : E3) (contMDiffAt_retr q)))

/-- `dg` in the coordinates of the tangent spaces. -/
def p1jcD (g : S2 → S2) (q : S2) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g q

lemma p1jc_ext_fderiv {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) (q : S2) (v : E2) :
    fderiv ℝ (p1jcExt g) (q : E3) (incD q v) =
      incD (g q) (p1jcD g q v) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (p1jcExt g) (q : E3) (fderiv ℝ (p1jcExt g) (q : E3)) :=
    ((p1jc_ext_smooth hg q).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) q (incD q) :=
    ((contMDiff_coe_sphere (m := ∞) (n := 2) q).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := HasMFDerivAt.comp q h1 h2
  have h4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (g q) (incD (g q)) :=
    ((contMDiff_coe_sphere (m := ∞) (n := 2) (g q)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h5 := HasMFDerivAt.comp q h4 ((hg q).mdifferentiableAt (by simp)).hasMFDerivAt
  have e : p1jcExt g ∘ (Subtype.val : S2 → E3) = (Subtype.val : S2 → E3) ∘ g := by
    funext q; simp only [Function.comp, p1jcExt, retr_coe]
  rw [e] at h3
  exact congrArg (fun T : E2 →L[ℝ] E3 => T v) (hasMFDerivAt_unique h3 h5)

/-- The form `(a, b) ↦ ⟨G(x) × dG(a), dG(b)⟩` on `ℝ³`, `G` the extension of `g`. -/
def p1jcB (g : S2 → S2) (x a b : E3) : ℝ :=
  inner ℝ (crossL (p1jcExt g x) (fderiv ℝ (p1jcExt g) x a)) (fderiv ℝ (p1jcExt g) x b)

/-- **The density of `g*ω` with respect to `ω`.** -/
def p1jcH (g : S2 → S2) (q : S2) : ℝ :=
  p1jcB g q (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) * (q : E3) 0 +
    p1jcB g q (EuclideanSpace.single 2 1) (EuclideanSpace.single 0 1) * (q : E3) 1 +
    p1jcB g q (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) * (q : E3) 2

lemma p1jc_H_smooth {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (p1jcH g) := fun q => by
  have h1 := p1jc_ext_smooth hg q
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (p1jcExt g)) (q : E3) := h1.fderiv_right (m := ∞) (by simp)
  have h3 : ∀ a b : E3, ContDiffAt ℝ ∞ (fun x => p1jcB g x a b) (q : E3) := fun a b =>
    ((crossL.contDiff.contDiffAt.comp (q : E3) h1).clm_apply (h2.clm_apply contDiffAt_const)).inner ℝ
      (h2.clm_apply contDiffAt_const)
  have h4 : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun x : E3 => x i) (q : E3) := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt
  exact ((((h3 _ _).mul (h4 0)).add ((h3 _ _).mul (h4 1))).add
    ((h3 _ _).mul (h4 2))).contMDiffAt.comp q (contMDiff_coe_sphere (n := 2) q)

/-- `ω(dg v, dg w) = h(q) ω(v, w)`. -/
theorem p1jc_H_eq {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) (q : S2) (v w : E2) :
    omS2.form (g q) (p1jcD g q v) (p1jcD g q w) =
      p1jcH g q * omS2.form q v w := by
  rw [p1jc_omS2_apply, p1jc_omS2_apply, ← p1jc_ext_fderiv hg, ← p1jc_ext_fderiv hg]
  have hq : p1jcExt g (q : E3) = (g q : E3) := by rw [p1jcExt, retr_coe]
  rw [← hq]
  change p1jcB g q (incD q v) (incD q w) = _
  have hk := p1jc_cross_coord (p1jc_sphere_coord q) (p1jc_incD_coord q v) (p1jc_incD_coord q w)
  set a := incD q v
  set b := incD q w
  have hs : ∀ a : E3, a = a 0 • EuclideanSpace.single 0 1 + a 1 • EuclideanSpace.single 1 1 +
      a 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := fun a => by
    ext i; fin_cases i <;> simp
  have halt : ∀ a b, p1jcB g q a b = -p1jcB g q b a := fun a b => by
    simp only [p1jcB]
    rw [inner_E3, inner_E3]
    simp only [crossL_apply, cross_apply]
    simp
    ring
  have hself : ∀ a, p1jcB g q a a = 0 := fun a => by have := halt a a; linarith
  have hadd : ∀ a a' b, p1jcB g q (a + a') b = p1jcB g q a b + p1jcB g q a' b := fun a a' b => by
    simp only [p1jcB, map_add, inner_add_left]
  have hsm : ∀ (c : ℝ) a b, p1jcB g q (c • a) b = c * p1jcB g q a b := fun c a b => by
    simp only [p1jcB, map_smul, real_inner_smul_left]
  have hadd' : ∀ a b b', p1jcB g q a (b + b') = p1jcB g q a b + p1jcB g q a b' := fun a b b' => by
    simp only [p1jcB, map_add, inner_add_right]
  have hsm' : ∀ (c : ℝ) a b, p1jcB g q a (c • b) = c * p1jcB g q a b := fun c a b => by
    simp only [p1jcB, map_smul, real_inner_smul_right]
  conv_lhs => rw [hs a, hs b]
  simp only [hadd, hadd', hsm, hsm', hself]
  rw [halt (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1),
    halt (EuclideanSpace.single 2 1) (EuclideanSpace.single 1 1),
    halt (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1), p1jcH]
  linear_combination p1jcB g q (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) * hk.1 +
    p1jcB g q (EuclideanSpace.single 2 1) (EuclideanSpace.single 0 1) * hk.2.1 +
    p1jcB g q (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) * hk.2.2

end Density

end GWMemoir
