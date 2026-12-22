import GWMemoir.NodeBelKPar
import GWMemoir.P1NAreaPos

/-!
# Isothermal coordinates: holomorphic charts for a smooth almost complex structure on a surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.2 (p. 3): a noded
Riemann surface `(S, j, M, D)` is given by a closed smooth surface `S` with a smooth almost complex
structure `j`.  That `(S, j)` is a Riemann surface, i.e. that there are `j`-holomorphic charts, is
the theorem on isothermal coordinates (Korn, Lichtenstein; Newlander–Nirenberg in real dimension
`2`).  It is proved here from the normalized solutions of the Beltrami equation with small smooth
coefficient of compact support (`nodeBel_psi_reg_partial`, `nodeBel_psi_beltrami_partial`).

At a point let the structure read in a chart be `κ`, with `κ(0) = i` after a real linear change of
coordinates.  Its Beltrami coefficient `μ` is smooth near `0` with `μ(0) = 0`, so
`μ_t(z) = χ(z) μ(tz)` is small in every `C^m` for `t` small (`nodeBelK_Cm_lip`).  The solution `ψ`
for `μ_t` is a `C^k` homeomorphism of `ℂ` with invertible differential and `z ↦ ψ(z/t)` is
holomorphic for `κ` on the disc of radius `t`.  The transition maps between two such charts are
holomorphic, so each of them is `C^∞`.

## Main results

* `p1so_beltrami_local`: the `C^k` holomorphic chart at `0` for a structure with `κ(0) = i`;
* `p1so_isothermal_plane`: a smooth holomorphic chart at every point of an open set of `ℝ²` with a
  smooth field of complex structures;
* `p1so_contDiffOn_areaJ`: `j` read in a chart of the surface is smooth;
* `P1soHolChart`: a smooth holomorphic chart of `(S, j)`; **`p1so_exists_holChart`**: there is one
  at every point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal SchwartzMap
open Set Function Filter Metric MeasureTheory
open Complex (I)

noncomputable section

namespace GWMemoir

/-! ## 1. The chart at a point where the structure is `i` -/

/-- A cut-off times a function smooth near its support is smooth. -/
lemma p1so_contDiff_cut {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {g : E → F}
    {V : Set E} (hV : IsOpen V) (hg : ContDiffOn ℝ ∞ g V) (hs : tsupport f ⊆ V) :
    ContDiff ℝ ∞ fun z => f z • g z := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ V
  · exact hf.contDiffAt.smul (hg.contDiffAt (hV.mem_nhds hz))
  · have h0 : (fun z => f z • g z) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hs h)] with y hy
      rw [hy]; simp
    exact contDiffAt_const.congr_of_eventuallyEq h0

lemma p1so_one_ne : I ≠ -I := fun h => by
  have := congrArg Complex.im h
  norm_num at this

/-- **A `C^k` holomorphic chart at `0`** for a smooth field `κ` of complex structures on an open
`U ∋ 0` of `ℂ` with `κ(0) = i`. -/
theorem p1so_beltrami_local {κ : ℂ → ℂ →L[ℝ] ℂ} {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hκ : ContDiffOn ℝ ∞ κ U) (hsq : ∀ z ∈ U, ∀ v, κ z (κ z v) = -v) (hκ0 : κ 0 = nodeBel_Jc)
    (k : ℕ) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, (0 : ℂ) ∈ e.source ∧ e.source ⊆ U ∧
      (∀ z ∈ e.source, ContDiffAt ℝ k e z) ∧ (∀ z ∈ e.source, (fderiv ℝ e z).IsInvertible) ∧
      ∀ z ∈ e.source, ∀ v, fderiv ℝ e z (κ z v) = I * fderiv ℝ e z v := by
  -- the Beltrami coefficient near `0`
  set V : Set ℂ := U ∩ (fun z => κ z 1) ⁻¹' {-I}ᶜ with hVdef
  have hκ1 : ContDiffOn ℝ ∞ (fun z => κ z 1) U := hκ.clm_apply contDiffOn_const
  have hV : IsOpen V := hκ1.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  have h0V : (0 : ℂ) ∈ V := ⟨h0, by
    change κ 0 1 ≠ -I
    rw [hκ0, nodeBel_Jc_apply, mul_one]; exact p1so_one_ne⟩
  set m : ℂ → ℂ := fun z => nodeBel_muK (κ z) with hm
  have hmV : ContDiffOn ℝ ∞ m V := by
    have h1 : ContDiffOn ℝ ∞ (fun z => κ z 1) V := hκ1.mono inter_subset_left
    have h2 : ContDiffOn ℝ ∞ (fun z => I - Complex.conjCLE (κ z 1)) V :=
      contDiffOn_const.sub (Complex.conjCLE.contDiff.comp_contDiffOn h1)
    have e : m = fun z => (κ z 1 - I) * (I - Complex.conjCLE (κ z 1))⁻¹ := by
      funext z; simp [hm, nodeBel_muK, div_eq_mul_inv]
    rw [e]
    exact (h1.sub contDiffOn_const).mul
      (h2.inv fun z hz => by simpa using nodeBel_conj_ne hz.2)
  have hm0 : m 0 = 0 := by rw [hm]; dsimp only; rw [hκ0, nodeBel_muK_Jc]
  obtain ⟨r, hr, hrV⟩ : ∃ r > 0, closedBall (0 : ℂ) r ⊆ V := by
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hV 0 h0V
    exact ⟨r / 2, by positivity, (closedBall_subset_ball (by linarith)).trans h⟩
  let f : ContDiffBump (0 : ℂ) := ⟨r / 2, r, by positivity, by linarith⟩
  set μt : ℂ → ℂ := fun z => f z • m z with hμt
  have hμs : ContDiff ℝ ∞ μt :=
    p1so_contDiff_cut f.contDiff hV hmV (by rw [f.tsupport_eq]; exact hrV)
  have hμ0 : μt 0 = 0 := by simp only [hμt, hm0, smul_zero]
  have hμeq : ∀ z, ‖z‖ ≤ r / 2 → μt z = m z := fun z hz => by
    have : f z = 1 := f.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff])
    simp only [hμt, this, one_smul]
  let χ : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩
  -- the family `χ(z) μ(tz)`
  set F : ℝ × ℂ → ℂ := fun p => χ p.2 • μt (p.1 • p.2) with hF
  have hFs : ContDiff ℝ ∞ F :=
    (χ.contDiff.comp contDiff_snd).smul (hμs.comp (contDiff_fst.smul contDiff_snd))
  have hF0 : ∀ t z, 2 < ‖z‖ → F (t, z) = 0 := fun t z hz => by
    have : χ z = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact hz.le)
    simp only [hF, this, zero_smul]
  have hsupp : ∀ t, tsupport (fun z => F (t, z)) ⊆ closedBall 0 2 := fun t =>
    closure_minimal (fun z hz => by
      by_contra h
      rw [mem_closedBall_zero_iff, not_le] at h
      exact hz (hF0 t z h)) isClosed_closedBall
  have hcpt : ∀ t, HasCompactSupport (fun z => F (t, z)) := fun t =>
    (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset (isClosed_tsupport _) (hsupp t)
  have hsl : ∀ t : ℝ, ContDiff ℝ ∞ (fun z : ℂ => F (t, z)) := fun t =>
    hFs.comp (contDiff_const.prodMk contDiff_id)
  let μ : ℝ → 𝓢(ℂ, ℂ) := fun t => (hcpt t).toSchwartzMap (hsl t)
  have hμc : ∀ t, ⇑(μ t) = fun z => F (t, z) := fun t => rfl
  have hμz : μ 0 = 0 := SchwartzMap.ext fun z => by
    rw [hμc]; simp only [hF, zero_smul, hμ0, smul_zero]; rfl
  -- the constants
  obtain ⟨hs1, hs2, hs3, -⟩ := nodeBel_psi_reg_witness k
  obtain ⟨δ₁, hδ₁, H₁⟩ := nodeBel_psi_reg_partial hs1 hs2 hs3 2
  obtain ⟨δ₂, hδ₂, -, H₂⟩ := nodeBel_small_nbhd_partial hs3 2
  obtain ⟨C, hC, HC⟩ := nodeBelK_Cm_lip hFs hF0 (k + 6)
  obtain ⟨t, ht0, ht1, htr, htC1, htC2⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ r / 2 ∧ C * t < δ₁ ∧
      C * t < δ₂ := by
    have hq : 0 < min δ₁ δ₂ / (C + 1) := div_pos (lt_min hδ₁ hδ₂) (by linarith)
    refine ⟨min (min 1 (r / 2)) (min δ₁ δ₂ / (C + 1)), lt_min (lt_min one_pos (by positivity)) hq,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
    all_goals
      set t := min (min 1 (r / 2)) (min δ₁ δ₂ / (C + 1)) with ht
      have h1 : 0 < t := lt_min (lt_min one_pos (by positivity)) hq
      have h2 : t * (C + 1) ≤ min δ₁ δ₂ := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
      have h3 := min_le_left δ₁ δ₂
      have h4 := min_le_right δ₁ δ₂
      nlinarith
  have hCm : nodeBel_Cm (k + 6) (μ t) ≤ C * t := by
    have h := HC (μ t) (μ 0) t 0 ⟨by linarith, ht1⟩ ⟨by norm_num, by norm_num⟩ (hμc t) (hμc 0)
    rwa [hμz, sub_zero, sub_zero, abs_of_pos ht0] at h
  have hts : tsupport (μ t) ⊆ closedBall 0 2 := hsupp t
  obtain ⟨hψ, e, he, -, hinv, -⟩ := H₁ (μ t) hts (hCm.trans_lt htC1)
  obtain ⟨-, -, hB⟩ := nodeBel_psi_beltrami_partial hs1
    (nodeBel_hasCompactSupport_of_tsupport hts) (H₂ (μ t) hts (hCm.trans_lt htC2))
  set ψ := nodeBel_psi ((k + 3 : ℕ) : ℝ≥0) (μ t) with hψdef
  have hB' : ∀ z, nodeBel_dbarF ψ z = μ t z * nodeBel_delF ψ z := hB
  have hti : t⁻¹ ≠ 0 := inv_ne_zero ht0.ne'
  let E : ℂ ≃ₜ ℂ := (Homeomorph.smulOfNeZero t⁻¹ hti).trans e
  have hE : ⇑E = fun z => ψ (t⁻¹ • z) := by
    funext z; change e (t⁻¹ • z) = _; rw [he]
  let L : ℂ →L[ℝ] ℂ := t⁻¹ • ContinuousLinearMap.id ℝ ℂ
  have hEs : ContDiff ℝ k E := by
    rw [hE]; exact hψ.comp (contDiff_const_smul t⁻¹)
  have hψ1 : Differentiable ℝ ψ := by
    intro z
    have := (hinv z)
    by_contra hd
    rw [fderiv_zero_of_not_differentiableAt hd] at this
    obtain ⟨A, hA⟩ := this
    have h1 := congrArg (fun T : ℂ →L[ℝ] ℂ => T 1) hA
    have h2 : A 1 = 0 := h1
    exact one_ne_zero (A.injective (h2.trans (map_zero A).symm))
  refine ⟨E.toOpenPartialHomeomorph.restrOpen (ball 0 t) isOpen_ball, ⟨mem_univ _, by simpa⟩,
    ?_, fun z _ => ?_, fun z _ => ?_, fun z hz v => ?_⟩
  · rintro z ⟨-, hz⟩
    exact (hrV (by
      rw [mem_ball_zero_iff] at hz
      rw [mem_closedBall_zero_iff]; linarith)).1
  · exact hEs.contDiffAt
  all_goals
    have hfd : HasFDerivAt E ((fderiv ℝ ψ (t⁻¹ • z)).comp L) z := by
      rw [hE]; exact (hψ1 _).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul t⁻¹)
  · change (fderiv ℝ E z).IsInvertible
    rw [hfd.fderiv]
    exact (hinv _).comp ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 t⁻¹ hti), rfl⟩
  · change fderiv ℝ E z (κ z v) = I * fderiv ℝ E z v
    have hz' : ‖z‖ < t := by simpa using hz.2
    have hzV : z ∈ V := hrV (by rw [mem_closedBall_zero_iff]; linarith)
    rw [hfd.fderiv]
    have h1 := hB' (t⁻¹ • z)
    have h2 : μ t (t⁻¹ • z) = nodeBel_muK (κ z) := by
      have hw : ‖t⁻¹ • z‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, inv_mul_le_one₀ ht0]; exact hz'.le
      have h3 : χ (t⁻¹ • z) = 1 := χ.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff])
      rw [hμc]
      simp only [hF, h3, one_smul, smul_smul, mul_inv_cancel₀ ht0.ne']
      exact hμeq z (by linarith)
    rw [h2] at h1
    have h4 := (nodeBel_hol_iff (hsq z hzV.1) hzV.2 (fderiv ℝ ψ (t⁻¹ • z))).2 h1 v
    change fderiv ℝ ψ (t⁻¹ • z) (t⁻¹ • κ z v) = I * fderiv ℝ ψ (t⁻¹ • z) (t⁻¹ • v)
    rw [map_smul, map_smul, h4, mul_smul_comm]

/-! ## 2. Smooth holomorphic charts on open sets of `ℝ²` -/

/-- **A complex coordinate for a complex structure on `ℝ²`**: a real linear isomorphism
`c : ℝ² → ℂ` with `c ∘ k = i c`. -/
theorem p1so_exists_lin {k : E2 →L[ℝ] E2} (hk : ∀ v, k (k v) = -v) :
    ∃ c : E2 ≃L[ℝ] ℂ, ∀ v, c (k v) = I * c v := by
  set e₀ : E2 := EuclideanSpace.single 0 1 with he₀
  have he : e₀ ≠ 0 := fun h => by
    have := congrArg (fun w : E2 => w 0) h
    simp [he₀] at this
  let L : ℂ →ₗ[ℝ] E2 :=
    { toFun := fun w => w.re • e₀ + w.im • k e₀
      map_add' := fun a b => by simp only [Complex.add_re, Complex.add_im, add_smul]; abel
      map_smul' := fun r a => by
        simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, mul_smul, smul_add,
          RingHom.id_apply] }
  have hLI : ∀ w, L (I * w) = k (L w) := fun w => by
    change (I * w).re • e₀ + (I * w).im • k e₀ = k (w.re • e₀ + w.im • k e₀)
    rw [map_add, map_smul, map_smul, hk]
    simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub,
      Complex.mul_im, zero_add, neg_smul, smul_neg]
    abel
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun w hw => ?_
    have h1 : w.re • e₀ + w.im • k e₀ = 0 := hw
    have h2 : w.re • k e₀ - w.im • e₀ = 0 := by
      have := congrArg k h1
      rw [map_add, map_smul, map_smul, hk, map_zero, smul_neg] at this
      rw [← this]; abel
    have h3 : (w.re ^ 2 + w.im ^ 2) • e₀ = 0 := by
      have : (w.re ^ 2 + w.im ^ 2) • e₀ = w.re • (w.re • e₀ + w.im • k e₀) -
          w.im • (w.re • k e₀ - w.im • e₀) := by module
      rw [this, h1, h2, smul_zero, smul_zero, sub_zero]
    have h4 := (smul_eq_zero.1 h3).resolve_right he
    have h5 : w.re = 0 := by nlinarith [sq_nonneg w.re, sq_nonneg w.im]
    have h6 : w.im = 0 := by nlinarith [sq_nonneg w.re, sq_nonneg w.im]
    exact Complex.ext h5 h6
  have hfr : Module.finrank ℝ ℂ = Module.finrank ℝ E2 := by
    rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  let c := (LinearEquiv.ofInjectiveOfFinrankEq L hinj hfr).toContinuousLinearEquiv
  have hc : ∀ w, c w = L w := fun w => rfl
  refine ⟨c.symm, fun v => ?_⟩
  apply c.injective
  rw [c.apply_symm_apply, hc, hLI, ← hc, c.apply_symm_apply]

section Plane

variable {k : E2 → E2 →L[ℝ] E2} {U : Set E2}

/-- A holomorphic chart of class `C^n` for the field `k` of complex structures on `U`. -/
structure P1soIsoK (k : E2 → E2 →L[ℝ] E2) (U : Set E2) (n : WithTop ℕ∞)
    (e : OpenPartialHomeomorph E2 ℂ) : Prop where
  sub : e.source ⊆ U
  smooth : ∀ y ∈ e.source, ContDiffAt ℝ n e y
  inv : ∀ y ∈ e.source, (fderiv ℝ e y).IsInvertible
  holo : ∀ y ∈ e.source, ∀ v, fderiv ℝ e y (k y v) = I * fderiv ℝ e y v

/-- A chart at `y₀` of class `C^n`, `n` finite. -/
theorem p1so_isoK (hU : IsOpen U) (hk : ContDiffOn ℝ ∞ k U)
    (hsq : ∀ y ∈ U, ∀ v, k y (k y v) = -v) {y₀ : E2} (hy₀ : y₀ ∈ U) (n : ℕ) :
    ∃ e, P1soIsoK k U n e ∧ y₀ ∈ e.source ∧ e y₀ = 0 := by
  obtain ⟨c, hc⟩ := p1so_exists_lin (hsq y₀ hy₀)
  let g : ℂ → E2 := fun z => y₀ + c.symm z
  have hg : ContDiff ℝ ∞ g := contDiff_const.add c.symm.contDiff
  let κ : ℂ → ℂ →L[ℝ] ℂ := fun z => (c : E2 →L[ℝ] ℂ) ∘L k (g z) ∘L (c.symm : ℂ →L[ℝ] E2)
  have hκ : ContDiffOn ℝ ∞ κ (g ⁻¹' U) :=
    contDiffOn_const.clm_comp ((hk.comp hg.contDiffOn fun z hz => hz).clm_comp contDiffOn_const)
  have hκv : ∀ z v, κ z v = c (k (g z) (c.symm v)) := fun z v => rfl
  have hg0 : g 0 = y₀ := by simp [g]
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := p1so_beltrami_local (hU.preimage hg.continuous)
    (show (0 : ℂ) ∈ g ⁻¹' U by rw [mem_preimage, hg0]; exact hy₀) hκ
    (fun z hz v => by
      rw [hκv, hκv, c.symm_apply_apply, hsq _ hz, map_neg, c.apply_symm_apply])
    (by
      ext1 v
      rw [hκv, hg0, hc, c.apply_symm_apply, nodeBel_Jc_apply]) n
  let A : E2 ≃ₜ ℂ := (Homeomorph.subRight y₀).trans c.toHomeomorph
  have hA : ∀ y, A y = c (y - y₀) := fun y => rfl
  have hgA : ∀ y, g (A y) = y := fun y => by simp [g, hA]
  let e' : OpenPartialHomeomorph E2 ℂ :=
    (A.toOpenPartialHomeomorph.trans e).trans (Homeomorph.subRight (e 0)).toOpenPartialHomeomorph
  have he' : ∀ y, e' y = e (A y) - e 0 := fun y => rfl
  have hs : ∀ y, y ∈ e'.source ↔ A y ∈ e.source := fun y => by
    simp [e']
  have hAd : ∀ y, HasFDerivAt A (c : E2 →L[ℝ] ℂ) y := fun y =>
    c.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const y₀)
  have hd : ∀ y ∈ e'.source, HasFDerivAt e' ((fderiv ℝ e (A y)).comp (c : E2 →L[ℝ] ℂ)) y := by
    intro y hy
    have hdiff : DifferentiableAt ℝ e (A y) := by
      by_contra hd
      have := h4 _ ((hs y).1 hy)
      rw [fderiv_zero_of_not_differentiableAt hd] at this
      obtain ⟨T, hT⟩ := this
      have h1 : T 1 = 0 := congrArg (fun T : ℂ →L[ℝ] ℂ => T 1) hT
      exact one_ne_zero (T.injective (h1.trans (map_zero T).symm))
    exact (hdiff.hasFDerivAt.comp y (hAd y)).sub_const (e 0)
  refine ⟨e', ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy v => ?_⟩, ?_, ?_⟩
  · have := h2 ((hs y).1 hy)
    rwa [mem_preimage, hgA] at this
  · have hAs : ContDiff ℝ n A := c.contDiff.comp (contDiff_id.sub contDiff_const)
    exact ((h3 _ ((hs y).1 hy)).comp y hAs.contDiffAt).sub contDiffAt_const
  · rw [(hd y hy).fderiv]
    exact (h4 _ ((hs y).1 hy)).comp ⟨c, rfl⟩
  · rw [(hd y hy).fderiv]
    have := h5 _ ((hs y).1 hy) (c v)
    rw [hκv, hgA, c.symm_apply_apply] at this
    exact this
  · rw [hs, hA, sub_self, map_zero]; exact h1
  · rw [he', hA, sub_self, map_zero, sub_self]

/-- **The transition between two holomorphic charts is holomorphic**, so a chart is as smooth as
any other chart at the same point. -/
theorem P1soIsoK.smooth_of {e e' : OpenPartialHomeomorph E2 ℂ} {n n' : WithTop ℕ∞}
    (h : P1soIsoK k U n e) (hn : n ≠ 0) (h' : P1soIsoK k U n' e') (hn' : n' ≠ 0) {y : E2}
    (hy : y ∈ e.source) (hy' : y ∈ e'.source) : ContDiffAt ℝ n' e y := by
  set W : Set ℂ := e'.target ∩ e'.symm ⁻¹' e.source with hW
  have hWo : IsOpen W := e'.symm.isOpen_inter_preimage e.open_source
  set g : ℂ → ℂ := fun z => e (e'.symm z) with hg
  have hgd : DifferentiableOn ℂ g W := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have hz' : e'.symm z ∈ e'.source := e'.map_target hz.1
    obtain ⟨T, hT⟩ := h'.inv _ hz'
    have hd' : HasFDerivAt e' (T : E2 →L[ℝ] ℂ) (e'.symm z) := by
      rw [hT]; exact ((h'.smooth _ hz').differentiableAt hn').hasFDerivAt
    have hd1 := e'.hasFDerivAt_symm hz.1 hd'
    have hd2 : HasFDerivAt g ((fderiv ℝ e (e'.symm z)).comp (T.symm : ℂ →L[ℝ] E2)) z :=
      ((h.smooth _ hz.2).differentiableAt hn).hasFDerivAt.comp z hd1
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hd2.differentiableAt, ?_⟩
    rw [hd2.fderiv]
    have h1 : T.symm I = k (e'.symm z) (T.symm 1) := by
      apply T.injective
      have := h'.holo _ hz' (T.symm 1)
      rw [← hT] at this
      rw [T.apply_symm_apply]
      refine Eq.trans ?_ this.symm
      change I = I * T (T.symm 1)
      rw [T.apply_symm_apply, mul_one]
    change fderiv ℝ e (e'.symm z) (T.symm I) = I • fderiv ℝ e (e'.symm z) (T.symm 1)
    rw [h1, h.holo _ hz.2, smul_eq_mul]
  have hyW : e' y ∈ W := ⟨e'.map_source hy', by
    rw [mem_preimage, e'.left_inv hy']; exact hy⟩
  have hgs : ContDiffAt ℝ n' g (e' y) :=
    ((hgd.contDiffOn hWo).contDiffAt (hWo.mem_nhds hyW)).restrict_scalars ℝ
  have h2 : ContDiffAt ℝ n' (fun x => g (e' x)) y := hgs.comp y (h'.smooth y hy')
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [e'.open_source.mem_nhds hy'] with x hx
  simp only [hg, e'.left_inv hx]

/-- **Isothermal coordinates on an open set of `ℝ²`**: for a smooth field `k` of complex
structures on an open set `U` there is at every point `y₀ ∈ U` a smooth holomorphic chart. -/
theorem p1so_isothermal_plane (hU : IsOpen U) (hk : ContDiffOn ℝ ∞ k U)
    (hsq : ∀ y ∈ U, ∀ v, k y (k y v) = -v) {y₀ : E2} (hy₀ : y₀ ∈ U) :
    ∃ e, P1soIsoK k U ∞ e ∧ y₀ ∈ e.source ∧ e y₀ = 0 := by
  obtain ⟨e, he, h1, h2⟩ := p1so_isoK hU hk hsq hy₀ 1
  refine ⟨e, ⟨he.sub, fun y hy => contDiffAt_infty.2 fun n => ?_, he.inv, he.holo⟩, h1, h2⟩
  obtain ⟨e', he', h1', -⟩ := p1so_isoK hU hk hsq (he.sub hy) (n + 1)
  have := he.smooth_of (by simp) he' (by simp) hy h1'
  exact this.of_le (by exact_mod_cast Nat.le_succ n)

end Plane

/-! ## 3. The structure of a surface read in a chart -/

section Surface

variable {m : ℕ} (X : NodalSurface m)

/-- A change of tangent coordinates is the differential of the change of charts, smooth in the
chart. -/
lemma p1so_contDiffAt_tcc (i j : X.S) {y₀ : E2} (hy : y₀ ∈ (extChartAt 𝓘(ℝ, E2) i).target)
    (hj : X.areaPt i y₀ ∈ (extChartAt 𝓘(ℝ, E2) j).source) :
    ContDiffAt ℝ ∞ (fun y => tangentCoordChange 𝓘(ℝ, E2) i j (X.areaPt i y)) y₀ := by
  set τ := extChartAt 𝓘(ℝ, E2) j ∘ (extChartAt 𝓘(ℝ, E2) i).symm with hτ
  have hτs : ContDiffAt ℝ ∞ τ y₀ := by
    have h := contDiffWithinAt_ext_coord_change (I := 𝓘(ℝ, E2)) (n := ∞) j i (y := y₀)
      ⟨hy, hj⟩
    rwa [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ τ) y₀ := hτs.fderiv_right (by simp)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_target i).mem_nhds hy] with y hy'
  rw [tangentCoordChange_def, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
    NodalSurface.extChartAt_areaPt hy']

/-- **`j` read in a chart is smooth.** -/
theorem p1so_contDiffOn_areaJ (i : X.S) :
    ContDiffOn ℝ ∞ (X.areaJ i) (extChartAt 𝓘(ℝ, E2) i).target := by
  intro y₀ hy₀
  refine ContDiffAt.contDiffWithinAt ?_
  set x₁ := X.areaPt i y₀ with hx₁
  have hx₁i : x₁ ∈ (extChartAt 𝓘(ℝ, E2) i).source := NodalSurface.areaPt_mem hy₀
  have hx₁₁ := mem_extChartAt_source (I := 𝓘(ℝ, E2)) x₁
  have hpt : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (X.areaPt i) y₀ :=
    (contMDiffOn_extChartAt_symm (n := ∞) i).contMDiffAt ((isOpen_extChartAt_target i).mem_nhds hy₀)
  have hC := p1so_contDiffAt_tcc X i x₁ hy₀ hx₁₁
  have hB : ContDiffAt ℝ ∞ (fun y => inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id X.j.J x₁
      (X.areaPt i y)) y₀ := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (X.j.smooth x₁).comp y₀ hpt
  have hy₁ : extChartAt 𝓘(ℝ, E2) x₁ x₁ ∈ (extChartAt 𝓘(ℝ, E2) x₁).target :=
    mem_extChartAt_target x₁
  have hφ : ContDiffAt ℝ ∞ (fun y => extChartAt 𝓘(ℝ, E2) x₁ (X.areaPt i y)) y₀ := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (contMDiffAt_extChartAt (n := ∞) (x := x₁)).comp y₀ hpt
  have hA : ContDiffAt ℝ ∞ (fun y => tangentCoordChange 𝓘(ℝ, E2) x₁ i (X.areaPt i y)) y₀ := by
    have h1 := p1so_contDiffAt_tcc X x₁ i hy₁
      (by rw [NodalSurface.areaPt_extChartAt hx₁₁]; exact hx₁i)
    have h2 := ContDiffAt.comp (g := fun y => tangentCoordChange 𝓘(ℝ, E2) x₁ i (X.areaPt x₁ y))
      (f := fun y => extChartAt 𝓘(ℝ, E2) x₁ (X.areaPt i y)) y₀ h1 hφ
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hpt.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source x₁).mem_nhds hx₁₁)] with y hy
    simp only [Function.comp_apply]
    rw [NodalSurface.areaPt_extChartAt hy]
  refine (hA.clm_comp (hB.clm_comp hC)).congr_of_eventuallyEq ?_
  filter_upwards [hpt.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source x₁).mem_nhds hx₁₁), (isOpen_extChartAt_target i).mem_nhds hy₀]
    with y hy hyt
  have hyi : X.areaPt i y ∈ (extChartAt 𝓘(ℝ, E2) i).source := NodalSurface.areaPt_mem hyt
  have hxx := mem_extChartAt_source (I := 𝓘(ℝ, E2)) (X.areaPt i y)
  have hy : X.areaPt i y ∈ (extChartAt 𝓘(ℝ, E2) x₁).source := hy
  rw [inTangentCoordinates_eq _ _ _ (by simpa [← extChartAt_source (I := 𝓘(ℝ, E2))] using hy)
      (by simpa [← extChartAt_source (I := 𝓘(ℝ, E2))] using hy)]
  ext1 v
  change X.areaJ i y v = tangentCoordChange 𝓘(ℝ, E2) x₁ i (X.areaPt i y)
    (tangentCoordChange 𝓘(ℝ, E2) (X.areaPt i y) x₁ (X.areaPt i y)
      (X.j.J (X.areaPt i y) (tangentCoordChange 𝓘(ℝ, E2) x₁ (X.areaPt i y) (X.areaPt i y)
        (tangentCoordChange 𝓘(ℝ, E2) i x₁ (X.areaPt i y) v))))
  rw [tangentCoordChange_comp ⟨⟨hyi, hy⟩, hxx⟩, tangentCoordChange_comp ⟨⟨hxx, hy⟩, hyi⟩]
  rfl

/-! ## 4. Smooth holomorphic charts of a surface -/

/-- **A smooth holomorphic chart of `(S, j)`**: a partial homeomorphism `φ` onto an open set of
`ℂ`, smooth with smooth inverse, with `dφ ∘ j = i dφ`. -/
structure P1soHolChart (φ : OpenPartialHomeomorph X.S ℂ) : Prop where
  smooth : ∀ y ∈ φ.source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ φ y
  smooth_symm : ∀ z ∈ φ.target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ φ.symm z
  holo : ∀ y ∈ φ.source, ∀ v, X.areaMD φ y (X.j.J y v) = I * X.areaMD φ y v

variable {X}

lemma P1soHolChart.isHolChart {φ : OpenPartialHomeomorph X.S ℂ} (h : P1soHolChart X φ) {x : X.S}
    (hx : x ∈ φ.source) (h0 : φ x = 0) : X.IsHolChart φ x :=
  ⟨hx, h0, fun y hy => ⟨(h.smooth y hy).mdifferentiableAt (by simp), h.holo y hy⟩⟩

variable (X)

/-- **Isothermal coordinates**: at every point of a noded Riemann surface there is a smooth
holomorphic chart. -/
theorem p1so_exists_holChart (x : X.S) :
    ∃ φ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X φ ∧ x ∈ φ.source ∧ φ x = 0 := by
  obtain ⟨e, he, h1, h2⟩ := p1so_isothermal_plane (isOpen_extChartAt_target x)
    (p1so_contDiffOn_areaJ X x) (fun y hy v => NodalSurface.areaJ_sq hy v)
    (mem_extChartAt_target (I := 𝓘(ℝ, E2)) x)
  have hcs : ∀ y, y ∈ (chartAt E2 x).source ↔ y ∈ (extChartAt 𝓘(ℝ, E2) x).source := fun y => by
    rw [extChartAt_source]
  let φ : OpenPartialHomeomorph X.S ℂ := (chartAt E2 x).trans e
  have hφ : ∀ y, φ y = e (extChartAt 𝓘(ℝ, E2) x y) := fun y => rfl
  have hφs : ∀ z, φ.symm z = X.areaPt x (e.symm z) := fun y => rfl
  have hs : ∀ y, y ∈ φ.source ↔
      y ∈ (extChartAt 𝓘(ℝ, E2) x).source ∧ extChartAt 𝓘(ℝ, E2) x y ∈ e.source := fun y => by
    rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, hcs]; rfl
  have hsm : ∀ y ∈ φ.source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ φ y := fun y hy => by
    obtain ⟨hy1, hy2⟩ := (hs y).1 hy
    exact (he.smooth _ hy2).contMDiffAt.comp y (contMDiffAt_extChartAt' ((hcs y).2 hy1))
  refine ⟨φ, ⟨hsm, fun z hz => ?_, fun y hy v => ?_⟩, ?_, ?_⟩
  · have hz1 : z ∈ e.target := by
      have := hz
      rw [OpenPartialHomeomorph.trans_target] at this
      exact this.1
    have hz2 : e.symm z ∈ e.source := e.map_target hz1
    obtain ⟨T, hT⟩ := he.inv _ hz2
    have hsy : ContDiffAt ℝ ∞ e.symm z := e.contDiffAt_symm (f₀' := T) hz1
      (by rw [hT]; exact ((he.smooth _ hz2).differentiableAt (by simp)).hasFDerivAt)
      (he.smooth _ hz2)
    exact ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (he.sub hz2))).comp z hsy.contMDiffAt
  · obtain ⟨hy1, hy2⟩ := (hs y).1 hy
    set w := extChartAt 𝓘(ℝ, E2) x y with hw
    have hwt : w ∈ (extChartAt 𝓘(ℝ, E2) x).target := (extChartAt 𝓘(ℝ, E2) x).map_source hy1
    have hpt : X.areaPt x w = y := NodalSurface.areaPt_extChartAt hy1
    have hd := NodalSurface.hasFDerivAt_comp_areaPt (X := X) (g := φ) hwt
      (by rw [hpt]; exact (hsm y hy).mdifferentiableAt (by simp))
    have hev : (φ ∘ X.areaPt x) =ᶠ[𝓝 w] e := by
      filter_upwards [(isOpen_extChartAt_target x).mem_nhds hwt] with w' hw'
      rw [Function.comp_apply, hφ, NodalSurface.extChartAt_areaPt hw']
    have hd' := (hd.congr_of_eventuallyEq hev.symm).fderiv
    have key : ∀ a, X.areaMD φ y a = fderiv ℝ e w
        (tangentCoordChange 𝓘(ℝ, E2) (X.areaPt x w) x (X.areaPt x w) a) := fun a => by
      rw [hd', ContinuousLinearMap.comp_apply, (p1na_areaT_inv X hwt a).1, hpt]
    rw [key, key, ← he.holo w hy2]
    congr 1
    rw [NodalSurface.areaJ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      (p1na_areaT_inv X hwt v).1, hpt]
  · rw [hs]; exact ⟨mem_extChartAt_source x, h1⟩
  · rw [hφ, h2]

end Surface

end GWMemoir
