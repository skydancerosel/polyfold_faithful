import SFT.Orbit.PointedDisk
import Mathlib.Analysis.Complex.Schwarz

/-!
# Disks in Riemann surfaces are pointed disks

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Appendix B.1: "`(D_x, x)` and `(D_y, y)`
are biholomorphic to `(𝔻, 0)`.  These biholomorphic maps are not unique but any two of them differ
by a rotation."

`S` is a Riemann surface (a manifold modelled on `ℂ` with holomorphic transition maps), `K ⊂ S` a
compact disk and `x` an interior point of it.

* `IsBihol K x h`: the homeomorphism `h : K → 𝔻` is a **biholomorphic map `(K, x) → (𝔻, 0)`**: it
  maps `x` to `0`, the interior of `K` onto the open disc, `h` and `h⁻¹` are holomorphic in the
  interior, and smooth up to the boundary.  By the Riemann mapping theorem with smooth boundary
  such a map exists for every compact disk-like `K` with smooth boundary; the existence is part of
  the text's notion of a disk-like surface, and it is the hypothesis of `ofSurface`.
* `IsBihol.exists_rot`: two such maps differ by a rotation (Schwarz lemma and continuity at the
  boundary).
* **`PointedDisk.ofSurface`**: the `PointedDisk` of `(K, x)`; its tangent space is `T_xS`, its maps
  `unif` are the biholomorphic maps above, and `diff h` is their differential at `x`.
* `stdDisk`: the example `K = 𝔻 ⊂ ℂ`, `x = 0`.
-/

set_option autoImplicit false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace SFT

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {K : Set S}

/-- `h : K → 𝔻`, extended by `0`. -/
def extF (h : K ≃ₜ Disc) (s : S) : ℂ := by
  classical exact if hs : s ∈ K then (h ⟨s, hs⟩ : ℂ) else 0

/-- `h⁻¹ : 𝔻 → K`, extended by the constant `x`. -/
def extG (h : K ≃ₜ Disc) (x : K) (z : ℂ) : S := by
  classical exact if hz : z ∈ Disc then (h.symm ⟨z, hz⟩ : S) else x

omit [ChartedSpace ℂ S] in
lemma extF_coe (h : K ≃ₜ Disc) (s : K) : extF h s = h s := by
  simp [extF]

omit [ChartedSpace ℂ S] in
lemma extG_coe (h : K ≃ₜ Disc) (x : K) (z : Disc) : extG h x z = h.symm z := by
  have := z.2
  simp only [extG]; rw [dif_pos this]

/-- **A biholomorphic map `(K, x) → (𝔻, 0)`** of a compact disk `K` in the Riemann surface `S`: a
homeomorphism, holomorphic with holomorphic inverse in the interior, and smooth with smooth inverse
up to the boundary. -/
structure IsBihol (x : K) (h : K ≃ₜ Disc) : Prop where
  map_pt : h x = Disc.zero
  mem_interior : ∀ s : K, (s : S) ∈ interior K ↔ ‖(h s : ℂ)‖ < 1
  holo : ∀ s ∈ interior K, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (extF h) s
  holo_symm : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (extG h x) z
  smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (extF h) K
  smooth_symm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (extG h x) (closedBall 0 1)

omit [ChartedSpace ℂ S] in
lemma extF_rot (h : K ≃ₜ Disc) (θ : GWMemoir.Neck.S1) :
    extF (h.trans (rotD θ)) = fun s => cis θ * extF h s := by
  funext s
  by_cases hs : s ∈ K
  · exact (extF_coe _ ⟨s, hs⟩).trans (congrArg (cis θ * ·) (extF_coe h ⟨s, hs⟩).symm)
  · simp [extF, hs]

omit [ChartedSpace ℂ S] in
lemma extG_rot (h : K ≃ₜ Disc) (x : K) (θ : GWMemoir.Neck.S1) :
    extG (h.trans (rotD θ)) x = fun z => extG h x (cis (-θ) * z) := by
  funext z
  by_cases hz : z ∈ Disc
  · exact (extG_coe _ x ⟨z, hz⟩).trans (extG_coe h x ((rotD θ).symm ⟨z, hz⟩)).symm
  · have hz' : cis (-θ) * z ∉ Disc := by simpa using hz
    simp only [extG]
    rw [dif_neg hz, dif_neg hz']

namespace IsBihol

variable {x : K} {h h' : K ≃ₜ Disc}

/-- The composition with a rotation is again biholomorphic. -/
theorem rot (hh : IsBihol x h) (θ : GWMemoir.Neck.S1) : IsBihol x (h.trans (rotD θ)) where
  map_pt := by
    refine Subtype.ext ?_
    rw [Homeomorph.trans_apply, hh.map_pt, coe_rotD, Disc.coe_zero, mul_zero]
  mem_interior s := by
    rw [hh.mem_interior, Homeomorph.trans_apply, coe_rotD, norm_mul, norm_cis, one_mul]
  holo s hs := by
    rw [extF_rot]
    have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : ℂ => cis θ * z) (extF h s) :=
      (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => cis θ * z) _).mdifferentiableAt
    exact h1.comp s (hh.holo s hs)
  holo_symm z hz := by
    rw [extG_rot]
    have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : ℂ => cis (-θ) * z) z :=
      (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => cis (-θ) * z) _).mdifferentiableAt
    exact (hh.holo_symm _ (by simpa using hz)).comp z h1
  smooth := by
    rw [extF_rot]
    have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => cis θ * z) :=
      (by fun_prop : ContDiff ℝ ∞ (fun z : ℂ => cis θ * z)).contMDiff
    exact h1.comp_contMDiffOn hh.smooth
  smooth_symm := by
    rw [extG_rot]
    have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => cis (-θ) * z) :=
      (by fun_prop : ContDiff ℝ ∞ (fun z : ℂ => cis (-θ) * z)).contMDiff
    exact hh.smooth_symm.comp h1.contMDiffOn fun z hz => by simpa using hz

lemma extG_mem_interior (hh : IsBihol x h) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    extG h x z ∈ interior K := by
  rw [extG_coe h x ⟨z, ball_subset_closedBall hz⟩, hh.mem_interior, Homeomorph.apply_symm_apply]
  simpa using hz

/-- The transition map `h' ∘ h⁻¹` on the open disc. -/
def trans (h h' : K ≃ₜ Disc) (x : K) (z : ℂ) : ℂ := extF h' (extG h x z)

omit [ChartedSpace ℂ S] in
lemma trans_coe (z : Disc) : trans h h' x z = h' (h.symm z) := by
  rw [trans, extG_coe, extF_coe]

lemma differentiableOn_trans (hh : IsBihol x h) (hh' : IsBihol x h') :
    DifferentiableOn ℂ (trans h h' x) (ball 0 1) := fun z hz =>
  (mdifferentiableAt_iff_differentiableAt.1
    ((hh'.holo _ (hh.extG_mem_interior hz)).comp z (hh.holo_symm z hz))).differentiableWithinAt

omit [ChartedSpace ℂ S] in
lemma mapsTo_trans : MapsTo (trans h h' x) (ball 0 1) (closedBall 0 1) := fun z hz => by
  have := trans_coe (h := h) (h' := h') (x := x) ⟨z, ball_subset_closedBall hz⟩
  change trans h h' x z = _ at this
  rw [this]; exact (h' _).2

lemma trans_zero (hh : IsBihol x h) (hh' : IsBihol x h') : trans h h' x 0 = 0 := by
  have h1 : h.symm Disc.zero = x := by rw [← hh.map_pt, h.symm_apply_apply]
  have := trans_coe (h := h) (h' := h') (x := x) Disc.zero
  rw [h1, hh'.map_pt] at this
  exact this

lemma norm_le (hh : IsBihol x h) (hh' : IsBihol x h') {z : Disc} (hz : ‖(z : ℂ)‖ < 1) :
    ‖(h' (h.symm z) : ℂ)‖ ≤ ‖(z : ℂ)‖ := by
  rw [← trans_coe (x := x)]
  exact Complex.norm_le_norm_of_mapsTo_ball (differentiableOn_trans hh hh') mapsTo_trans
    (trans_zero hh hh') hz

lemma norm_eq (hh : IsBihol x h) (hh' : IsBihol x h') {z : Disc} (hz : ‖(z : ℂ)‖ < 1) :
    ‖(h' (h.symm z) : ℂ)‖ = ‖(z : ℂ)‖ := by
  refine le_antisymm (norm_le hh hh' hz) ?_
  have h1 := norm_le hh' hh (z := h' (h.symm z)) ((norm_le hh hh' hz).trans_lt hz)
  rwa [h'.symm_apply_apply, h.apply_symm_apply] at h1

/-- The open disc is dense in `𝔻`. -/
lemma dense_ball : Dense {z : Disc | ‖(z : ℂ)‖ < 1} := by
  intro z
  have hc : ∀ r ∈ Ico (0 : ℝ) 1, (r : ℂ) * z ∈ Disc := fun r hr => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
    nlinarith [norm_disc_le z, norm_nonneg (z : ℂ), hr.2, hr.1]
  rw [closure_subtype]
  have h1 : Tendsto (fun r : ℝ => (r : ℂ) * z) (𝓝[<] 1) (𝓝 (z : ℂ)) := by
    have : ContinuousAt (fun r : ℝ => (r : ℂ) * z) 1 := by fun_prop
    have h2 := this.tendsto
    simp only [Complex.ofReal_one, one_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  refine ⟨⟨_, hc r hr⟩, ?_, rfl⟩
  change ‖(r : ℂ) * z‖ < 1
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
  nlinarith [norm_disc_le z, norm_nonneg (z : ℂ), hr.2, hr.1]

/-- **Two biholomorphic maps `(K, x) → (𝔻, 0)` differ by a rotation** (Appendix B.1). -/
theorem exists_rot (hh : IsBihol x h) (hh' : IsBihol x h') : ∃ θ, h' = h.trans (rotD θ) := by
  have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real]; norm_num
  have hne : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
  have h0 := trans_zero hh hh'
  have hs : ∃ z₀ ∈ ball (0 : ℂ) 1, ‖dslope (trans h h' x) 0 z₀‖ = 1 / 1 := by
    refine ⟨_, hhalf, ?_⟩
    have h1 := norm_eq hh hh' (z := ⟨_, ball_subset_closedBall hhalf⟩) (by simpa using hhalf)
    rw [← trans_coe (x := x)] at h1
    change ‖trans h h' x ((1 / 2 : ℝ) : ℂ)‖ = ‖((1 / 2 : ℝ) : ℂ)‖ at h1
    rw [dslope_of_ne _ hne, slope_def_module, h0, sub_zero, sub_zero, norm_smul, norm_inv, h1,
      div_one, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  obtain ⟨C, hC, hE⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
    (differentiableOn_trans hh hh') (by rw [h0]; exact mapsTo_trans) hs
  obtain ⟨θ, rfl⟩ := exists_cis (hC.trans (div_one 1))
  refine ⟨θ, ?_⟩
  have key : (fun z : Disc => h' (h.symm z)) = rotD θ := by
    refine Continuous.ext_on dense_ball (h'.continuous.comp h.symm.continuous)
      (rotD θ).continuous fun z hz => Subtype.ext ?_
    have h2 := hE (mem_ball_zero_iff.2 hz)
    rw [trans_coe] at h2
    refine h2.trans ?_
    simp only [h0, coe_rotD, sub_zero, zero_add, smul_eq_mul]
    ring
  ext s
  have := congrFun key (h s)
  simp only [h.symm_apply_apply] at this
  rw [this]; rfl

/-- The point `x` is an interior point of `K`. -/
lemma pt_mem_interior (hh : IsBihol x h) : (x : S) ∈ interior K := by
  rw [hh.mem_interior, hh.map_pt]; simp

lemma extF_pt (hh : IsBihol x h) : extF h x = 0 := by rw [extF_coe, hh.map_pt]; rfl

lemma extG_zero (hh : IsBihol x h) : extG h x 0 = x := by
  have := extG_coe h x Disc.zero
  rw [← hh.map_pt, h.symm_apply_apply, hh.map_pt] at this
  exact this

/-- The differential at `x` of a biholomorphic map `(K, x) → (𝔻, 0)`. -/
def dF (x : K) (h : K ≃ₜ Disc) : TangentSpace 𝓘(ℂ, ℂ) (x : S) →L[ℂ] ℂ :=
  mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (extF h) x

/-- The differential at `0` of the inverse. -/
def dG (x : K) (h : K ≃ₜ Disc) : ℂ →L[ℂ] TangentSpace 𝓘(ℂ, ℂ) (x : S) :=
  mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (extG h x) 0

lemma dF_dG (hh : IsBihol x h) (w : ℂ) : dF x h (dG x h w) = w := by
  have hb : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h1 := hh.holo_symm 0 hb
  have h2 := hh.holo (extG h x 0) (hh.extG_mem_interior hb)
  have h3 := mfderiv_comp (0 : ℂ) h2 h1
  have h4 : (extF h ∘ extG h x) =ᶠ[𝓝 0] id := by
    filter_upwards [isOpen_ball.mem_nhds hb] with z hz
    have := trans_coe (h := h) (h' := h) (x := x) ⟨z, ball_subset_closedBall hz⟩
    rw [h.apply_symm_apply] at this
    exact this
  rw [h4.mfderiv_eq, mfderiv_id] at h3
  have h5 := congrArg (fun L : ℂ →L[ℂ] ℂ => L w) h3
  rw [hh.extG_zero] at h5
  exact h5.symm

lemma dG_dF (hh : IsBihol x h) (v : TangentSpace 𝓘(ℂ, ℂ) (x : S)) : dG x h (dF x h v) = v := by
  have hb : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h1 := hh.holo x hh.pt_mem_interior
  have h2 := hh.holo_symm (extF h x) (by rw [hh.extF_pt]; exact hb)
  have h3 := mfderiv_comp (x : S) h2 h1
  have h4 : (extG h x ∘ extF h) =ᶠ[𝓝 (x : S)] id := by
    filter_upwards [isOpen_interior.mem_nhds hh.pt_mem_interior] with s hs
    have hs' : s ∈ K := interior_subset hs
    change extG h x (extF h s) = s
    rw [show extF h s = h ⟨s, hs'⟩ from extF_coe h ⟨s, hs'⟩, extG_coe, h.symm_apply_apply]
  rw [h4.mfderiv_eq, mfderiv_id] at h3
  have h5 := congrArg (fun L : TangentSpace 𝓘(ℂ, ℂ) (x : S) →L[ℂ] TangentSpace 𝓘(ℂ, ℂ) (x : S) =>
    L v) h3
  rw [hh.extF_pt] at h5
  exact h5.symm

lemma dF_rot (hh : IsBihol x h) (θ : GWMemoir.Neck.S1) (v : TangentSpace 𝓘(ℂ, ℂ) (x : S)) :
    dF x (h.trans (rotD θ)) v = cis θ * dF x h v := by
  have h1 := (hh.holo x hh.pt_mem_interior).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : ℂ => cis θ * z) (extF h x)
      (cis θ • ContinuousLinearMap.id ℂ ℂ) :=
    ((hasFDerivAt_id (𝕜 := ℂ) (extF h (x : S))).const_mul (cis θ)).hasMFDerivAt
  have h3 := (h2.comp (x : S) h1).mfderiv
  rw [dF, extF_rot]
  exact congrArg (fun L : TangentSpace 𝓘(ℂ, ℂ) (x : S) →L[ℂ] ℂ => L v) h3

/-- The differential at `x` of a biholomorphic map as a linear isomorphism `T_xS → ℂ`. -/
def dEquivOf (hh : IsBihol x h) : TangentSpace 𝓘(ℂ, ℂ) (x : S) ≃ₗ[ℂ] ℂ :=
  { (dF x h : TangentSpace 𝓘(ℂ, ℂ) (x : S) →ₗ[ℂ] ℂ) with
    invFun := dG x h
    left_inv := hh.dG_dF
    right_inv := hh.dF_dG }

/-- The identification of `T_xS` with `ℂ` by the preferred chart; only used as a dummy value. -/
def tanRefl (x : K) : TangentSpace 𝓘(ℂ, ℂ) (x : S) ≃ₗ[ℂ] ℂ := LinearEquiv.refl ℂ ℂ

open Classical in
/-- The differential at `x` as a linear isomorphism `T_xS → ℂ`; a dummy value for the
homeomorphisms which are not biholomorphic. -/
def dEquiv (x : K) (h : K ≃ₜ Disc) : TangentSpace 𝓘(ℂ, ℂ) (x : S) ≃ₗ[ℂ] ℂ :=
  if hh : IsBihol x h then hh.dEquivOf else tanRefl x

lemma dEquiv_apply (hh : IsBihol x h) (v : TangentSpace 𝓘(ℂ, ℂ) (x : S)) :
    dEquiv x h v = dF x h v := by
  rw [dEquiv, dif_pos hh]; rfl

end IsBihol

/-- **The pointed disk of a compact disk `K` with interior point `x` in a Riemann surface `S`.**
The hypothesis is that `K` is disk-like: there is a biholomorphic map `(K, x) → (𝔻, 0)`. -/
def PointedDisk.ofSurface (x : K) (hne : ∃ h, IsBihol x h) : PointedDisk where
  Pt := K
  pt := x
  Tan := TangentSpace 𝓘(ℂ, ℂ) (x : S)
  unif := {h | IsBihol x h}
  diff := IsBihol.dEquiv x
  nonempty_unif := hne
  map_pt _ hh := hh.map_pt
  rot_mem _ hh θ := hh.rot θ
  exists_rot _ hh _ hh' := hh.exists_rot hh'
  diff_rot h hh θ v := by
    rw [IsBihol.dEquiv_apply (hh.rot θ), IsBihol.dEquiv_apply hh, IsBihol.dF_rot hh]

/-- The identity is a biholomorphic map `(𝔻, 0) → (𝔻, 0)`. -/
theorem isBihol_refl : IsBihol (S := ℂ) (K := Disc) Disc.zero (Homeomorph.refl Disc) := by
  have hF : EqOn (extF (S := ℂ) (K := Disc) (Homeomorph.refl Disc)) id Disc :=
    fun s hs => extF_coe (S := ℂ) (K := Disc) (Homeomorph.refl Disc) ⟨s, hs⟩
  have hG : EqOn (extG (S := ℂ) (K := Disc) (Homeomorph.refl Disc) Disc.zero) id Disc :=
    fun s hs => extG_coe (S := ℂ) (K := Disc) (Homeomorph.refl Disc) Disc.zero ⟨s, hs⟩
  have hi : interior Disc = ball (0 : ℂ) 1 := interior_closedBall _ one_ne_zero
  have hn : ∀ s ∈ ball (0 : ℂ) 1, Disc ∈ 𝓝 s := fun s hs =>
    mem_of_superset (isOpen_ball.mem_nhds hs) ball_subset_closedBall
  exact
  { map_pt := rfl
    mem_interior := fun s => by rw [hi, mem_ball_zero_iff]; rfl
    holo := fun s hs => by
      rw [hi] at hs
      exact mdifferentiableAt_id.congr_of_eventuallyEq (hF.eventuallyEq_of_mem (hn s hs))
    holo_symm := fun s hs =>
      mdifferentiableAt_id.congr_of_eventuallyEq (hG.eventuallyEq_of_mem (hn s hs))
    smooth := contMDiffOn_id.congr hF
    smooth_symm := contMDiffOn_id.congr hG }

/-- **The standard disk** `(𝔻, 0)`, `𝔻 ⊂ ℂ`. -/
def stdDisk : PointedDisk :=
  PointedDisk.ofSurface (S := ℂ) (K := Disc) Disc.zero ⟨_, isBihol_refl⟩

end SFT
