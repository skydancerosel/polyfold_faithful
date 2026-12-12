import GWMemoir.P1NLocAdd

/-!
# The local addition `p1NLoc` of `S²` and the radial local addition

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.6 (3) (p. 65)
and (4.2) (p. 102), for `Q = S²`.

The charts of `Z_{0,3}(ℙ¹)` at smooth domains use the radial local addition
`ex₀(q, v) = (q + v)/‖q + v‖` (`ncM_localAddition`), those at the nodal centres the local addition
`ex = p1NLoc` of `GWMemoir.P1NLocAdd`.  The two are related by the fibrewise change of
coordinates `τ_q = (ex₀)_q⁻¹ ∘ ex_q` (`lacTau`), defined where `ex(q, v)` lies in the open
hemisphere of `q`.

* **`p1NLoc_hemi`**: there is `δ > 0` with `ex(q, v)` in the hemisphere of `q` for all `q` and
  `|v| < δ` (the length of `T ι(v)` in `ℝ³`); `p1NLoc_ex_eq_radial`: there
  `ex(q, v) = ex₀(q, τ_q v)`.
* `p1NLocHem`, the set of `(q, v)` with `ex(q, v)` in the hemisphere of `q`, is open and contains
  the zero section, and `(q, v) ↦ T ι(τ_q v)` is smooth on it (**`contMDiffOn_p1NLoc_tau`**),
  with `T ι(τ_q v) = ⟪q, y⟫⁻¹ y - q`, `y = ex(q, v)`.
* Where `⟪x, e₂⟫ ≤ 1/4` the centre is `x` and `ex(x, v) = σ_x⁻¹(v)`
  (**`p1NLoc_ex_far`**: `(4 v + (4 - |v|²) x)/(|v|² + 4)`); it lies in the hemisphere of `x`
  exactly for `|v| < 2` (`p1NLoc_far_mem_hemi`), and there
  `τ_x(v) = 4 v/(4 - |v|²)` (**`lacTau_p1NLoc_far`**): the two local additions differ by a
  radial reparametrization of the fibre.
* Where `⟪x, e₂⟫ ≥ 1/2` (which contains the disc `|φ| < 1` of the chart at `e₂`), `ex` is the
  addition of the chart at `e₂` (`p1NLoc_chart`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. A uniform hemisphere bound -/

/-- **`ex(q, v)` lies in the hemisphere of `q` for `|v| < δ`**, uniformly in `q`. -/
theorem p1NLoc_hemi :
    ∃ δ > 0, ∀ (q : S2) (v : E2), ‖incD q v‖ < δ → p1NLoc.ex ⟨q, v⟩ ∈ ncM_hemi q := by
  set F : S2 × E3 → ℝ := fun r => inner ℝ (r.1 : E3) (p1lG (p1lCen r.1) r.1 r.2) with hF
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun r => ?_
    have h1 : ContinuousAt (fun q : E3 × E3 × E3 => p1lG q.1 q.2.1 q.2.2)
        (p1lCen r.1, (r.1 : E3), r.2) :=
      (contDiffAt_p1lG (q := (p1lCen r.1, (r.1 : E3), r.2)) (p1lCen_ne r.1)).continuousAt
    have hv : ContinuousAt (fun r : S2 × E3 => ((r.1 : S2) : E3)) r :=
      (continuous_subtype_val.comp continuous_fst).continuousAt
    have hc : ContinuousAt (fun r : S2 × E3 => p1lCen r.1) r :=
      ContinuousAt.comp (g := p1lCen) (f := fun r : S2 × E3 => ((r.1 : S2) : E3))
        (contDiffAt_p1lCen r.1).continuousAt hv
    have h2 : ContinuousAt (fun r : S2 × E3 => (p1lCen r.1, ((r.1 : S2) : E3), r.2)) r :=
      hc.prodMk (hv.prodMk continuous_snd.continuousAt)
    have h3 : ContinuousAt (fun r : S2 × E3 => p1lG (p1lCen r.1) r.1 r.2) r :=
      ContinuousAt.comp (g := fun q : E3 × E3 × E3 => p1lG q.1 q.2.1 q.2.2)
        (f := fun r : S2 × E3 => (p1lCen r.1, ((r.1 : S2) : E3), r.2)) h1 h2
    exact hv.inner h3
  have hopen : IsOpen {r : S2 × E3 | 0 < F r} := isOpen_lt continuous_const hFc
  have hsub : (univ : Set S2) ×ˢ ({0} : Set E3) ⊆ {r : S2 × E3 | 0 < F r} := by
    rintro ⟨q, u⟩ ⟨-, hu⟩
    have hu' : u = 0 := hu
    change 0 < inner ℝ (q : E3) (p1lG (p1lCen q) q u)
    rw [hu', p1lG_zero, p1lSinv_p1lS (norm_p1lCen q) (norm_eq_of_mem_sphere q) (p1lCen_ne q),
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q]
    norm_num
  obtain ⟨U, V, -, hV, hU, h0, hUV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hopen hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV 0 (h0 rfl)
  refine ⟨δ, hδ, fun q v hv => ?_⟩
  have hm : ((q, incD q v) : S2 × E3) ∈ U ×ˢ V :=
    ⟨hU trivial, hball (by simpa [Metric.mem_ball] using hv)⟩
  have := hUV hm
  change 0 < inner ℝ (q : E3) ((p1NLoc.ex ⟨q, v⟩ : S2) : E3)
  rw [p1NLoc_ex_coe]
  exact this

/-- `ex(q, v) = ex₀(q, τ_q v)` where `ex(q, v)` lies in the hemisphere of `q`. -/
theorem p1NLoc_ex_eq_radial {q : S2} {v : E2} (hv : p1NLoc.ex ⟨q, v⟩ ∈ ncM_hemi q) :
    p1NLoc.ex ⟨q, v⟩ = ncM_localAddition.ex ⟨q, lacTau p1NLoc q v⟩ :=
  (ex_lacTau hv).symm

/-! ## 2. Smoothness of the change of coordinates -/

/-- The set of `(q, v)` with `ex(q, v)` in the hemisphere of `q`. -/
def p1NLocHem : Set (TangentBundle 𝓘(ℝ, E2) S2) := {p | p1NLoc.ex p ∈ ncM_hemi p.proj}

lemma p1NLocHem_iff (p : TangentBundle 𝓘(ℝ, E2) S2) :
    p ∈ p1NLocHem ↔ 0 < inner ℝ ((p.proj : S2) : E3) (p1NLocE p) := by
  change 0 < inner ℝ ((p.proj : S2) : E3) ((p1NLocEx p : S2) : E3) ↔ _
  rw [p1NLocEx_coe]

theorem isOpen_p1NLocHem : IsOpen p1NLocHem := by
  have h : p1NLocHem = {p | 0 < inner ℝ ((p.proj : S2) : E3) (p1NLocE p)} :=
    Set.ext p1NLocHem_iff
  rw [h]
  exact isOpen_lt continuous_const
    (contMDiff_p1l_proj.continuous.inner contMDiff_p1NLocE.continuous)

theorem zero_mem_p1NLocHem (q : S2) : (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E2) S2) ∈ p1NLocHem :=
  ex_zero_mem_hemi p1NLoc q

/-- `T ι(τ_q v) = ⟪q, y⟫⁻¹ y - q`, `y = ex(q, v)`. -/
theorem incD_lacTau_p1NLoc {p : TangentBundle 𝓘(ℝ, E2) S2} (hp : p ∈ p1NLocHem) :
    incD p.proj (lacTau p1NLoc p.proj p.2) =
      (inner ℝ ((p.proj : S2) : E3) (p1NLocE p))⁻¹ • p1NLocE p - (p.proj : E3) := by
  have h := incD_lacTau (L := p1NLoc) (q := p.proj) (v := p.2) hp
  rw [h]
  change (inner ℝ ((p.proj : S2) : E3) ((p1NLocEx p : S2) : E3))⁻¹ • ((p1NLocEx p : S2) : E3) - _
    = _
  rw [p1NLocEx_coe]

/-- **`(q, v) ↦ T ι(τ_q v)` is smooth** on `p1NLocHem`. -/
theorem contMDiffOn_p1NLoc_tau :
    ContMDiffOn 𝓘(ℝ, E2).tangent 𝓘(ℝ, E3) ∞
      (fun p : TangentBundle 𝓘(ℝ, E2) S2 => incD p.proj (lacTau p1NLoc p.proj p.2))
      p1NLocHem := by
  have h1 : ContMDiffOn 𝓘(ℝ, E2).tangent 𝓘(ℝ, E3) ∞
      (fun p : TangentBundle 𝓘(ℝ, E2) S2 =>
        (inner ℝ ((p.proj : S2) : E3) (p1NLocE p))⁻¹ • p1NLocE p - (p.proj : E3)) p1NLocHem := by
    intro p hp
    have hne : inner ℝ ((p.proj : S2) : E3) (p1NLocE p) ≠ 0 := ((p1NLocHem_iff p).1 hp).ne'
    have hg : ContDiffAt ℝ ∞ (fun q : E3 × E3 => (inner ℝ q.1 q.2)⁻¹ • q.2 - q.1)
        (((p.proj : S2) : E3), p1NLocE p) :=
      (((contDiffAt_fst.inner ℝ contDiffAt_snd).inv hne).smul contDiffAt_snd).sub contDiffAt_fst
    have hf : ContMDiffAt 𝓘(ℝ, E2).tangent 𝓘(ℝ, E3 × E3) ∞
        (fun p : TangentBundle 𝓘(ℝ, E2) S2 => (((p.proj : S2) : E3), p1NLocE p)) p :=
      (contMDiff_p1l_proj p).prodMk_space (contMDiff_p1NLocE p)
    exact (ContMDiffAt.comp (g := fun q : E3 × E3 => (inner ℝ q.1 q.2)⁻¹ • q.2 - q.1)
      (f := fun p : TangentBundle 𝓘(ℝ, E2) S2 => (((p.proj : S2) : E3), p1NLocE p)) p
      hg.contMDiffAt hf).contMDiffWithinAt
  exact h1.congr fun p hp => incD_lacTau_p1NLoc hp

/-! ## 3. Away from `e₂` -/

/-- `dσ_c⁻¹(0) = id`. -/
theorem hasFDerivAt_p1lSinv_zero (c : E3) :
    HasFDerivAt (p1lSinv c) (ContinuousLinearMap.id ℝ E3) 0 := by
  have hn : HasFDerivAt (fun w : E3 => ‖w‖ ^ 2) (0 : E3 →L[ℝ] ℝ) 0 := by
    have h := (hasStrictFDerivAt_norm_sq (0 : E3)).hasFDerivAt
    simpa using h
  have ha : HasFDerivAt (fun w : E3 => (‖w‖ ^ 2 + 4)⁻¹) (0 : E3 →L[ℝ] ℝ) 0 := by
    have h4 : ‖(0 : E3)‖ ^ 2 + 4 ≠ 0 := by norm_num
    have h := (hasDerivAt_inv h4).comp_hasFDerivAt (0 : E3) (hn.add_const (4 : ℝ))
    rw [smul_zero] at h
    exact h
  have hb : HasFDerivAt (fun w : E3 => (4 : ℝ) • w + (4 - ‖w‖ ^ 2) • c)
      ((4 : ℝ) • ContinuousLinearMap.id ℝ E3) 0 := by
    have h1 : HasFDerivAt (fun w : E3 => (4 : ℝ) • w) ((4 : ℝ) • ContinuousLinearMap.id ℝ E3) 0 :=
      (hasFDerivAt_id (0 : E3)).const_smul (4 : ℝ)
    have h2 : HasFDerivAt (fun w : E3 => (4 - ‖w‖ ^ 2) • c) (0 : E3 →L[ℝ] E3) 0 := by
      have h := (hn.const_sub (4 : ℝ)).smul_const c
      simpa using h
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact h3
  have h := ha.smul hb
  have e : ((‖(0 : E3)‖ ^ 2 + 4)⁻¹ • ((4 : ℝ) • ContinuousLinearMap.id ℝ E3) +
      (0 : E3 →L[ℝ] ℝ).smulRight ((4 : ℝ) • (0 : E3) + (4 - ‖(0 : E3)‖ ^ 2) • c)) =
      ContinuousLinearMap.id ℝ E3 := by
    ext u i
    simp
  rw [e] at h
  exact h

lemma p1lS_self {x : E3} (hx : ‖x‖ = 1) : p1lS x x = 0 := by
  rw [p1lS, real_inner_self_eq_norm_sq, hx]
  simp

/-- `dσ_x(x) u = u` for `u` tangent to `S²` at `x`. -/
theorem p1lT_self (x : S2) (v : E2) : p1lT x x (incD x v) = incD x v := by
  have hx := norm_eq_of_mem_sphere x
  have hne : 1 + inner ℝ (x : E3) (x : E3) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have h := fderiv_p1lSinv_p1lT hx x hne v
  rw [p1lS_self hx, (hasFDerivAt_p1lSinv_zero (x : E3)).fderiv] at h
  exact h

/-- **Where `⟪x, e₂⟫ ≤ 1/4`, `ex(x, v) = σ_x⁻¹(v)`.** -/
theorem p1NLoc_ex_far {x : S2} (hx : inner ℝ (x : E3) ((pt 2 : S2) : E3) ≤ 1 / 4) (v : E2) :
    ((p1NLoc.ex ⟨x, v⟩ : S2) : E3) = p1lSinv x (incD x v) := by
  rw [p1NLoc_ex_coe, p1lCen_eq_self hx, p1lG, p1lS_self (norm_eq_of_mem_sphere x), zero_add,
    p1lT_self]

/-- There `ex(x, v)` lies in the hemisphere of `x` exactly for `|v| < 2`. -/
theorem p1NLoc_far_mem_hemi {x : S2} (hx : inner ℝ (x : E3) ((pt 2 : S2) : E3) ≤ 1 / 4)
    (v : E2) : p1NLoc.ex ⟨x, v⟩ ∈ ncM_hemi x ↔ ‖incD x v‖ < 2 := by
  change 0 < inner ℝ (x : E3) ((p1NLoc.ex ⟨x, v⟩ : S2) : E3) ↔ _
  rw [p1NLoc_ex_far hx, inner_p1lSinv (norm_eq_of_mem_sphere x) (inner_incD x v),
    div_pos_iff_of_pos_right (p1l_den_pos _)]
  constructor <;> intro h <;> nlinarith [norm_nonneg (incD x v)]

/-- **There `τ_x(v) = 4 v/(4 - |v|²)`** for `|v| < 2`. -/
theorem lacTau_p1NLoc_far {x : S2} (hx : inner ℝ (x : E3) ((pt 2 : S2) : E3) ≤ 1 / 4)
    {v : E2} (hv : ‖incD x v‖ < 2) :
    lacTau p1NLoc x v = (4 / (4 - ‖incD x v‖ ^ 2)) • v := by
  have hh := (p1NLoc_far_mem_hemi hx v).2 hv
  have hpos : 0 < 4 - ‖incD x v‖ ^ 2 := by nlinarith [norm_nonneg (incD x v)]
  have hd := p1l_den_pos (incD x v)
  have h := incD_lacTau (L := p1NLoc) hh
  rw [p1NLoc_ex_far hx, inner_p1lSinv (norm_eq_of_mem_sphere x) (inner_incD x v)] at h
  have e : incD x (lacTau p1NLoc x v) = incD x ((4 / (4 - ‖incD x v‖ ^ 2)) • v) := by
    rw [h, map_smul, p1lSinv]
    match_scalars
    · field_simp
    · field_simp
      ring
  have := congrArg (retrD x) e
  rwa [retrD_incD, retrD_incD] at this

end GWMemoir
