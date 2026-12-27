import SFT.Building.FilledFredholmCentre
import SFT.Hamiltonian.ConstVarValue

/-!
# The derivative of the Cauchy–Riemann section along the glued maps

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1, 11.2 and §18.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), Section 3.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.7.

Let `c(t)` be a curve of points of a chart at a building, with `p = c(0)`, for which the gluing parameters, the numbers `r` and the variation of the complex structure do not change. Then all maps are defined on the glued surface of `p`. If the length or the twist of a neck
changes, the derivative of the maps is not one section along the glued map; these directions are not treated here.

* `cxT`: the complex linear projection `(a, b) ↦ ½ (P a + K b)` to the fibre over a point.
* **`exists_deriv_upC`**: the derivative of `½ (R + K(w) S)`, after this projection. It is not assumed that the value at `t = 0` is zero.
* `VDer`: families of maps for which the derivative in `t` and the differential in the point commute.
* `FixCurve`: the curves; `gVel`: the derivative `Ẇ` of the glued maps, on the glued surface. **`gVel_core`**, **`gVel_neck`**: its values on the core and on the necks.
* **`FixCurve.vder_glW`**: `Ẇ` is the derivative of the glued maps, and `d Ẇ` that of the differentials, also on the necks; **`FixCurve.aP_gVel`**: `Ẇ` is tangent.
* **`FixCurve.gam_deriv_sec`**: the projection to the fibre at `p` of the derivative of the Cauchy–Riemann section is `(∂̄ + A) Ẇ`, with the operator of the glued map.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck (IsCutoff glLength glTwist)
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT.Orientation

open SFT SFT.Filler SmallDiskStructure BuildingDisks NodedSurface EndSystem EndBundle ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-! ## 1. The algebra at a point -/

section Point

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)

/-- The complex linear projection `(a, b) ↦ ½ (P a + K b)` of `(ℝ × ℝᴺ) ⊗ ℂ` onto the fibre over `q`. -/
def cxT (q : ι → ℝ) : Cx (ι → ℝ) →L[ℝ] Cx (ι → ℝ) :=
  upC 𝒜.aP 𝒜.aK q ∘L ((1 / 2 : ℝ) • (𝒜.aP q ∘L ContinuousLinearMap.fst ℝ _ _ + 𝒜.aK q ∘L ContinuousLinearMap.snd ℝ _ _))

theorem cxT_apply (q : ι → ℝ) (z : Cx (ι → ℝ)) : cxT 𝒜 q z = upC 𝒜.aP 𝒜.aK q ((1 / 2 : ℝ) • (𝒜.aP q z.1 + 𝒜.aK q z.2)) := rfl

theorem cxT_upC (q : Q) (z : ℝ × (ι → ℝ)) : cxT 𝒜 (Φ q) (upC 𝒜.aP 𝒜.aK (Φ q) z) = upC 𝒜.aP 𝒜.aK (Φ q) z := by
  have h1 : (1 / 2 : ℝ) • (𝒜.aP (Φ q) (upC 𝒜.aP 𝒜.aK (Φ q) z).1 + 𝒜.aK (Φ q) (upC 𝒜.aP 𝒜.aK (Φ q) z).2) = 𝒜.aP (Φ q) z := by
    rw [upC_apply, 𝒜.aP_aP, map_neg, 𝒜.aK_aK]; module
  rw [cxT_apply, h1, upC_apply, upC_apply, 𝒜.aP_aP, 𝒜.aK_aP]

/-- **The derivative of `½ (R + K(w) S)`, read in the fibre over `w`, after the projection onto the fibre over `w(0)`.** -/
theorem exists_deriv_upC {q : Q} {w : ℝ → ι → ℝ} {R S : ℝ → ℝ × (ι → ℝ)} {η R' S' : ℝ × (ι → ℝ)} (hw : HasDerivAt w η.2 0) (h0 : w 0 = Φ q) (hη : 𝒜.aP (Φ q) η = η)
    (hR : HasDerivAt R R' 0) (hS : HasDerivAt S S' 0) (hR0 : 𝒜.aP (Φ q) (R 0) = R 0) (hS0 : 𝒜.aP (Φ q) (S 0) = S 0) :
    ∃ D' : Cx (ι → ℝ), HasDerivAt (fun t => upC 𝒜.aP 𝒜.aK (w t) ((1 / 2 : ℝ) • (R t + 𝒜.aK (w t) (S t)))) D' 0 ∧
      cxT 𝒜 (Φ q) D' = upC 𝒜.aP 𝒜.aK (Φ q) ((1 / 2 : ℝ) • (𝒜.aP (Φ q) R' + 𝒜.aK (Φ q) S') + 𝒜.zB (Φ q) (R 0, S 0) η) := by
  set β : ℝ × (ι → ℝ) := (1 / 2 : ℝ) • (R 0 + 𝒜.aK (Φ q) (S 0)) with hβd
  have hβ : 𝒜.aP (Φ q) β = β := by rw [hβd, map_smul, map_add, hR0, 𝒜.aP_aK]
  have hK : HasDerivAt (fun t => 𝒜.aK (w t)) (fderiv ℝ 𝒜.aK (Φ q) η.2) 0 := by
    have := (𝒜.contDiff_aK.differentiable (by simp) (w 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hw
    rwa [h0] at this
  have hP : HasDerivAt (fun t => 𝒜.aP (w t)) (fderiv ℝ 𝒜.aP (Φ q) η.2) 0 := by
    have := (𝒜.hasFDerivAt_aP (w 0)).comp_hasDerivAt (0 : ℝ) hw
    rwa [h0] at this
  have hz := (hR.add (hK.clm_apply hS)).const_smul (1 / 2 : ℝ)
  set G : ℝ × (ι → ℝ) := (1 / 2 : ℝ) • (R' + (fderiv ℝ 𝒜.aK (Φ q) η.2 (S 0) + 𝒜.aK (Φ q) S')) with hG
  refine ⟨(fderiv ℝ 𝒜.aP (Φ q) η.2 β, -fderiv ℝ 𝒜.aK (Φ q) η.2 β) + upC 𝒜.aP 𝒜.aK (Φ q) G, ?_, ?_⟩
  · refine ((hP.clm_apply hz).prodMk (hK.clm_apply hz).neg).congr_deriv ?_
    simp only [Pi.add_apply, Pi.smul_apply, h0, ← hβd, ← hG, upC_apply, Prod.mk_add_mk, neg_add]
  · have e1 : 𝒜.aP (Φ q) (fderiv ℝ 𝒜.aP (Φ q) η.2 β) = 0 := by
      have := 𝒜.aP_dP hη hβ
      rwa [𝒜.dP_apply] at this
    have e2 : 𝒜.zB (Φ q) (R 0, S 0) η = _ := zB_eq_add 𝒜 hS0 (β := β) (by rw [← 𝒜.aK_of hS0, hβd]; module) hη
    have e4 : 𝒜.aK (Φ q) (fderiv ℝ 𝒜.aK (Φ q) η.2 β) = 𝒜.aK (Φ q) (𝒜.zA (Φ q) β η) := by rw [zA_eq_dK 𝒜 hβ hη, 𝒜.aK_aP]
    have e5 : cxT 𝒜 (Φ q) (fderiv ℝ 𝒜.aP (Φ q) η.2 β, -fderiv ℝ 𝒜.aK (Φ q) η.2 β) = upC 𝒜.aP 𝒜.aK (Φ q) (-(1 / 2 : ℝ) • 𝒜.aK (Φ q) (𝒜.zA (Φ q) β η)) := by
      rw [cxT_apply, e1, map_neg, e4, zero_add, smul_neg, neg_smul]
    have e6 : upC 𝒜.aP 𝒜.aK (Φ q) G = upC 𝒜.aP 𝒜.aK (Φ q) (𝒜.aP (Φ q) G) := by rw [upC_apply, upC_apply, 𝒜.aP_aP, 𝒜.aK_aP]
    have e7 : 𝒜.aP (Φ q) G = (1 / 2 : ℝ) • (𝒜.aP (Φ q) R' + 𝒜.aK (Φ q) S') + (1 / 2 : ℝ) • 𝒜.zA (Φ q) (S 0) η := by
      rw [hG, zA_eq_dK 𝒜 hS0 hη, map_smul, map_add, map_add, 𝒜.aP_aK]; module
    rw [map_add, cxT_upC, e5, e6, e7, e2, ← map_add]
    congr 1; module

end Point

/-! ## 2. Families of maps with commuting derivatives -/

section Mixed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The differential at `y`. -/
abbrev dAt (f : M → F) (y : M) : E2 →L[ℝ] F := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, F) f y

/-- **`ξ` is the derivative of the maps `V_t` at `t = 0`, at the point `y`, and the derivative of `d_y V_t` is `d_y ξ`.** -/
structure VDer (V : ℝ → M → F) (ξ : M → F) (y : M) : Prop where
  diff : ∀ᶠ t in 𝓝 0, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) (V t) y
  mdiff : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ξ y
  val : HasDerivAt (fun t => V t y) (ξ y) 0
  der : ∀ e, HasDerivAt (fun t => dAt (V t) y e) (dAt ξ y e) 0

variable {V : ℝ → M → F} {ξ : M → F} {y : M}

theorem VDer.congr (h : VDer V ξ y) {V' : ℝ → M → F} {ξ' : M → F} (hV : ∀ᶠ t in 𝓝 0, V' t =ᶠ[𝓝 y] V t) (hξ : ξ' =ᶠ[𝓝 y] ξ) : VDer V' ξ' y where
  diff := by filter_upwards [h.diff, hV] with t h1 h2 using h1.congr_of_eventuallyEq h2
  mdiff := h.mdiff.congr_of_eventuallyEq hξ
  val := by rw [hξ.eq_of_nhds]; exact h.val.congr_of_eventuallyEq (hV.mono fun t h => h.eq_of_nhds)
  der e := by
    rw [show dAt ξ' y = dAt ξ y from hξ.mfderiv_eq]
    exact (h.der e).congr_of_eventuallyEq (hV.mono fun t h => congrArg (fun T : E2 →L[ℝ] F => T e) h.mfderiv_eq)

theorem VDer.comp {M' : Type*} [TopologicalSpace M'] [ChartedSpace E2 M'] {τ : M' → M} {x : M'} (h : VDer V ξ (τ x)) (hτ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) τ x) :
    VDer (fun t => V t ∘ τ) (ξ ∘ τ) x where
  diff := h.diff.mono fun t h => h.comp x hτ
  mdiff := h.mdiff.comp x hτ
  val := h.val
  der e := by
    have h1 : ∀ {f : M → F}, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) f (τ x) → dAt (f ∘ τ) x e = dAt f (τ x) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) τ x : E2 →L[ℝ] E2) e) := fun hf =>
      congrArg (fun T : E2 →L[ℝ] F => T e) (mfderiv_comp x hf hτ)
    rw [h1 h.mdiff]
    exact (h.der _).congr_of_eventuallyEq (h.diff.mono fun t h => h1 h)

theorem hasMFDerivAt_pair {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : M → F} {g : M → G} {f' : E2 →L[ℝ] F} {g' : E2 →L[ℝ] G} (hf : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, F) f y f') (hg : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, G) g y g') :
    HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, F × G) (fun z => (f z, g z)) y (f'.prod g') := ⟨hf.1.prodMk hg.1, HasFDerivWithinAt.prodMk (f₁' := f') (f₂' := g') hf.2 hg.2⟩

/-- The derivative of `θ f + (1 - θ) g`. -/
theorem hasMFDerivAt_mix {θ : M → ℝ} {f g : M → F} (hθ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) θ y) (hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) f y) (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) g y) :
    HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, F) (fun z => θ z • f z + (1 - θ z) • g z) y
      (θ y • dAt f y + (1 - θ y) • dAt g y + (dAt θ y).smulRight (f y - g y) : E2 →L[ℝ] F) := by
  have h1 : HasFDerivAt (fun p : ℝ × F × F => p.1 • p.2.1 + (1 - p.1) • p.2.2)
      (θ y • (ContinuousLinearMap.fst ℝ F F ∘L ContinuousLinearMap.snd ℝ ℝ (F × F)) + (1 - θ y) • (ContinuousLinearMap.snd ℝ F F ∘L ContinuousLinearMap.snd ℝ ℝ (F × F)) +
        (ContinuousLinearMap.fst ℝ ℝ (F × F)).smulRight (f y - g y)) (θ y, f y, g y) := by
    have a1 : HasFDerivAt (fun p : ℝ × F × F => p.1) (ContinuousLinearMap.fst ℝ ℝ (F × F)) (θ y, f y, g y) := hasFDerivAt_fst
    have a2 : HasFDerivAt (fun p : ℝ × F × F => p.2.1) (ContinuousLinearMap.fst ℝ F F ∘L ContinuousLinearMap.snd ℝ ℝ (F × F)) (θ y, f y, g y) := (ContinuousLinearMap.fst ℝ F F ∘L ContinuousLinearMap.snd ℝ ℝ (F × F)).hasFDerivAt
    have a3 : HasFDerivAt (fun p : ℝ × F × F => p.2.2) (ContinuousLinearMap.snd ℝ F F ∘L ContinuousLinearMap.snd ℝ ℝ (F × F)) (θ y, f y, g y) := (ContinuousLinearMap.snd ℝ F F ∘L ContinuousLinearMap.snd ℝ ℝ (F × F)).hasFDerivAt
    refine ((a1.smul a2).add ((a1.const_sub 1).smul a3)).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, _root_.neg_apply, smul_sub, neg_smul]
    abel
  have h2 := hasMFDerivAt_pair (f' := dAt θ y) hθ.hasMFDerivAt (hasMFDerivAt_pair (f' := dAt f y) (g' := dAt g y) hf.hasMFDerivAt hg.hasMFDerivAt)
  exact (h1.hasMFDerivAt.comp y h2).congr_mfderiv (ContinuousLinearMap.ext fun e => rfl)

theorem VDer.mix {U : ℝ → M → F} {ζ : M → F} {θ : M → ℝ} (hθ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) θ y) (h : VDer V ξ y) (h' : VDer U ζ y) :
    VDer (fun t z => θ z • V t z + (1 - θ z) • U t z) (fun z => θ z • ξ z + (1 - θ z) • ζ z) y where
  diff := by filter_upwards [h.diff, h'.diff] with t h1 h2 using (hasMFDerivAt_mix hθ h1 h2).mdifferentiableAt
  mdiff := (hasMFDerivAt_mix hθ h.mdiff h'.mdiff).mdifferentiableAt
  val := (h.val.const_smul _).add (h'.val.const_smul _)
  der e := by
    have h3 := (((h.der e).const_smul (θ y)).add ((h'.der e).const_smul (1 - θ y))).add ((h.val.sub h'.val).const_smul (dAt θ y e))
    have h4 : dAt (fun z => θ z • ξ z + (1 - θ z) • ζ z) y = _ := (hasMFDerivAt_mix hθ h.mdiff h'.mdiff).mfderiv
    rw [h4]
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [h.diff, h'.diff] with t h1 h2
    exact congrArg (fun T : E2 →L[ℝ] F => T e) (hasMFDerivAt_mix hθ h1 h2).mfderiv

theorem hasMFDerivAt_addConst {f : M → F} {f' : E2 →L[ℝ] F} (hf : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, F) f y f') (k : F) : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, F) (fun z => f z + k) y f' :=
  ⟨hf.1.add continuousAt_const, HasFDerivWithinAt.add_const (f' := f') k hf.2⟩

theorem VDer.addConst (h : VDer V ξ y) (k : F) : VDer (fun t z => V t z + k) ξ y where
  diff := h.diff.mono fun t h => (hasMFDerivAt_addConst (f' := dAt (V t) y) h.hasMFDerivAt k).mdifferentiableAt
  mdiff := h.mdiff
  val := h.val.add_const k
  der e := (h.der e).congr_of_eventuallyEq (h.diff.mono fun t h => congrArg (fun T : E2 →L[ℝ] F => T e) (hasMFDerivAt_addConst (f' := dAt (V t) y) h.hasMFDerivAt k).mfderiv)

end Mixed

/-! ## 3. The interpolation on the necks -/

/-- **`preVec` near a point** is the map itself, or the interpolation with a function `θ` and the change `τ` to the other end; `θ` and `τ` do not depend on the map. -/
theorem exists_local_preVec {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {c : PlumbingPar X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {β : ℝ → ℝ} (hβ : IsCutoff β) (hc : LongNecks c) {p : X.S} (hp : p ∈ 𝒟.dom c)
    :
    (∀ᶠ q in 𝓝 p, ∀ U : X.S → F, preVec 𝒟 c β U q = U q) ∨ ∃ (x : nodalPts X) (θ : X.S → ℝ) (τ : X.S → X.S), 𝒟.RelAt c x p (τ p) ∧ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) θ p ∧ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) τ p ∧
      ∀ᶠ q in 𝓝 p, ∀ U : X.S → F, preVec 𝒟 c β U q = θ q • U q + (1 - θ q) • U (τ q) := by
  by_cases h : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1
  · obtain ⟨x, h0, hx⟩ := h
    have hr := relAt_trans h0 hx ((mem_dom_iff (disk_subset_cdisk _ _ hx)).1 hp h0)
    have h5 : ContDiffAt ℝ ∞ (fun z => weight β (c.at' x) z) (𝒟.chart x p) :=
      hβ.smooth.contDiffAt.comp (𝒟.chart x p) ((contDiffAt_radius hr.chart_ne_zero).sub contDiffAt_const)
    refine Or.inr ⟨x, fun q => weight β (c.at' x) (𝒟.chart x q), 𝒟.trans c x, hr, ?_, (contMDiffAt_trans hr).mdifferentiableAt (by simp), ?_⟩
    · exact (h5.contMDiffAt.comp p (contMDiffAt_chart hx.1)).mdifferentiableAt (by simp)
    · filter_upwards [(𝒟.isOpen_disk x 1).mem_nhds hx] with q hq U using preVec_of_mem h0 hq
  · push Not at h
    refine Or.inl ((eventually_radius_le hc h).mono fun p' hp' U => ?_)
    by_cases hx : ∃ x, c.at' x ≠ 0 ∧ p' ∈ 𝒟.disk x 1
    · obtain ⟨x, h0, hx⟩ := hx
      rw [preVec_of_mem h0 hx, weight_eq_one hβ (hp' x h0 hx), sub_self, zero_smul, add_zero, one_smul]
    · exact preVec_of_notMem fun x h0 hp => hx ⟨x, h0, hp⟩

theorem map_preVec {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {c : PlumbingPar X} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {β : ℝ → ℝ} (T : F →L[ℝ] G) (U : X.S → F) (p : X.S) :
    T (preVec 𝒟 c β U p) = preVec 𝒟 c β (fun q => T (U q)) p := by
  unfold preVec
  split_ifs with h
  · rw [map_add, map_smul, map_smul]
  · rfl

/-! ## 4. The derivative of the glued maps -/

variable {δ : WeightSequence J} (X : ChartData δ)

/-- **A curve of points of the chart with fixed domain**: the gluing parameters, the numbers `r` and the variation of the complex structure do not change near `t = 0`; `w` is the derivative of the maps in the space of maps. -/
structure FixCurve (c : ℝ → X.Sp 0) (w : (ZSp δ X.hB X.N) 0) : Prop where
  mem : ∀ᶠ t in 𝓝 0, c t ∈ X.O
  gl : ∀ᶠ t in 𝓝 0, glPar (c t).1 = glPar (c 0).1
  r : ∀ᶠ t in 𝓝 0, (c t).1.1 = (c 0).1.1
  v : ∀ᶠ t in 𝓝 0, (c t).2 = (c 0).2
  der : HasDerivAt (fun t => (c t).1.2.2) w 0

/-- **The derivative `Ẇ` of the glued maps**, a map on the glued surface of `p`: the interpolation with the weights `β`, `1 - β` on the necks of the field of `w` along the map of `p`. -/
def gVel (p : X.Sp 0) (w : (ZSp δ X.hB X.N) 0) (ζ : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S) : ℝ × (Fin X.N → ℝ) :=
  vecGlue (X.𝓕.𝔅.𝒟 ζ.1) (gluePar p.1 ζ.1) X.β (fun q => fldA X.𝓕.𝔅 X.L p.1.2.2 w ⟨ζ.1, q⟩) ζ.2

variable {X}

theorem gVel_pr {p : X.Sp 0} (w : (ZSp δ X.hB X.N) 0) {y : X.Srf.S} (hy : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) :
    gVel X p w (ChartData.pr p y) = preVec (X.𝓕.𝔅.𝒟 y.1) (gluePar p.1 y.1) X.β (fun q => fldA X.𝓕.𝔅 X.L p.1.2.2 w ⟨y.1, q⟩) y.2 := vecGlue_proj X.hβ hy

/-- **On the core `Ẇ` is the field of `w`.** -/
theorem gVel_core {p : X.Sp 0} (w : (ZSp δ X.hB X.N) 0) {y : X.Srf.S} (hy : y ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1)) : gVel X p w (ChartData.pr p y) = fldA X.𝓕.𝔅 X.L p.1.2.2 w y :=
  vecGlue_core X.hβ fun x h0 h => hy x h0 (disk_subset_cdisk _ _ h)

/-- **On the necks `Ẇ` is `β(s - R/2) ξ(s, t) + β(-(s - R/2)) ξ(R - s, ϑ - t)`**, `ξ` the field of `w`, in the polar coordinates of the discs of `x` and of its partner. -/
theorem gVel_neck {p : X.Sp 0} (hp : p ∈ X.O) (w : (ZSp δ X.hB X.N) 0) {b : X.I} (x : nodalPts (X.Y b)) {a : ℂ} (ha : a = glPar p.1 s((⟨b, x.1⟩ : X.Srf.S), ⟨b, (partner x).1⟩)) (h0 : a ≠ 0) {z : ℝ × ℝ} (hz : 0 ≤ z.1) (hz' : z.1 < glLength a) :
    gVel X p w (ChartData.pr p ⟨b, (X.𝓕.𝔅.𝒟 b).pt x (expPolar z)⟩) = X.β (z.1 - glLength a / 2) • fldA X.𝓕.𝔅 X.L p.1.2.2 w ⟨b, (X.𝓕.𝔅.𝒟 b).pt x (expPolar z)⟩ +
      X.β (-(z.1 - glLength a / 2)) • fldA X.𝓕.𝔅 X.L p.1.2.2 w ⟨b, (X.𝓕.𝔅.𝒟 b).pt (partner x) (expPolar (glLength a - z.1, glTwist a - z.2))⟩ :=
  vecGlue_polar (U := fun q => fldA X.𝓕.𝔅 X.L p.1.2.2 w ⟨b, q⟩) X.hβ ((gluePar_at (mem_glueDom hp) b x).trans (congrArg gluingConst ha.symm)) h0 (ha ▸ norm_glPar_lt (mem_glueDom hp) _) hz hz'

/-- The maps on the floors, with the shifts of the floors. -/
def shW (p : X.Sp 0) (y : X.Srf.S) : ℝ × (Fin X.N → ℝ) := (cvT X.N).symm (shiftedMap X.𝓕.𝔅 X.L p.1 y)

theorem glW_eq {p : X.Sp 0} {y : X.Srf.S} (hy : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) :
    glW X p y = preVec (X.𝓕.𝔅.𝒟 y.1) (gluePar p.1 y.1) X.β (fun q => shW p ⟨y.1, q⟩) y.2 :=
  (congrArg (cvT X.N).symm (glueMap_proj X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) X.hβ p.1 hy)).trans (map_preVec (cvT X.N).symm.toContinuousLinearMap _ _)

namespace FixCurve

variable {c : ℝ → X.Sp 0} {w : (ZSp δ X.hB X.N) 0} (hc : FixCurve X c w)
include hc

theorem vder_shW {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) : VDer (fun t => shW (c t)) (fldA X.𝓕.𝔅 X.L (c 0).1.2.2 w) y := by
  let _ := X.hB.fintypeFree
  have hyp : y ∉ X.B.punct := fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  have h0 := (hasFDerivAt_mapOf (𝔅 := X.𝓕.𝔅) (L := X.L) (hB := X.hB) (c 0).1.2.2 hyp).comp_hasDerivAt (0 : ℝ) hc.der
  have h1 : VDer (fun t z => (cvT X.N).symm (mapOf δ X.𝓕.𝔅 X.L X.hB (c t).1.2.2 z)) (fldA X.𝓕.𝔅 X.L (c 0).1.2.2 w) y :=
    { diff := Eventually.of_forall fun t => ((cvT X.N).symm.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ × RN X.N)) y (mdiff_mapOf X.𝓕.𝔅 X.L X.hB (c t).1.2.2 hy).hasMFDerivAt).mdifferentiableAt
      mdiff := mdiff_fldA X.𝓕.𝔅 X.L (c 0).1.2.2 w hy
      val := (cvT X.N).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h0
      der := fun e => by
        obtain ⟨T, hT, hT'⟩ := hasFDerivAt_d_mapOf X.𝓕.𝔅 X.L (c 0).1.2.2 hy e
        have := hT.comp_hasDerivAt (0 : ℝ) hc.der
        rwa [hT'] at this }
  refine (h1.addConst (gluedShift (c 0).1.1 (flo X.hB y), 0)).congr ?_ EventuallyEq.rfl
  filter_upwards [hc.r] with t ht
  filter_upwards [flo_near X.hB y, X.hB.finite_punct.isClosed.isOpen_compl.mem_nhds hyp] with z h2 h3
  change (cvT X.N).symm _ = _
  rw [shiftedMap_apply X.𝓕.𝔅 X.L _ h3, h2, ht]
  exact Prod.ext rfl (add_zero _).symm

/-- **The glued maps along the curve**: `Ẇ` is their derivative, also on the necks, and the derivative of the differentials is the differential of `Ẇ`. -/
theorem vder_glW {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (hd : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (c 0).1)) :
    VDer (fun t => glW X (c t)) (fun z => gVel X (c 0) w (ChartData.pr (c 0) z)) y := by
  have hx := mem_glueDom hc.mem.self_of_nhds
  obtain ⟨b, q⟩ := y
  have hmk : ∀ q : (X.Y b).S, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun q : (X.Y b).S => (⟨b, q⟩ : X.Srf.S)) q := fun q =>
    (contMDiff_sigmaMk (M := fun c => (X.Y c).S) (J₀ := 𝓘(ℝ, E2)) (n := ∞) b).contMDiffAt.mdifferentiableAt (by simp)
  have hS : ∀ q : (X.Y b).S, (⟨b, q⟩ : X.Srf.S) ∉ (endSystem δ X.hB).pts → VDer (fun t q => shW (c t) (⟨b, q⟩ : X.Srf.S)) (fun q => fldA X.𝓕.𝔅 X.L (c 0).1.2.2 w ⟨b, q⟩) q := fun q hq =>
    (hc.vder_shW hq).comp (hmk q)
  have hgl : ∀ᶠ t in 𝓝 0, gluePar (c t).1 = gluePar (c 0).1 := hc.gl.mono fun t ht => funext fun b => Subtype.ext (funext fun p => by
    change (if ‖glPar (c t).1 _‖ < 1 then gluingConst (glPar (c t).1 _) else 0) = _
    rw [ht]; rfl)
  have hdo : ∀ᶠ q' in 𝓝 q, (⟨b, q'⟩ : X.Srf.S) ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (c 0).1) :=
    (hmk q).continuousAt.eventually ((MultiDisks.isOpen_dom (𝒟 := X.𝓕.𝔅.𝒟) (a := gluePar (c 0).1)).mem_nhds hd)
  have hgW : ∀ {t}, gluePar (c t).1 = gluePar (c 0).1 → ∀ {q' : (X.Y b).S}, (⟨b, q'⟩ : X.Srf.S) ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (c 0).1) →
      glW X (c t) ⟨b, q'⟩ = preVec (X.𝓕.𝔅.𝒟 b) (gluePar (c 0).1 b) X.β (fun q => shW (c t) ⟨b, q⟩) q' := fun {t} ht {q'} h => by
    have h1 := glW_eq (p := c t) (y := ⟨b, q'⟩) (by rw [ht]; exact h)
    rw [ht] at h1; exact h1
  -- the statement on the piece
  have key : VDer (fun t q => glW X (c t) (⟨b, q⟩ : X.Srf.S)) (fun q => gVel X (c 0) w (ChartData.pr (c 0) ⟨b, q⟩)) q := by
    rcases exists_local_preVec (F := ℝ × (Fin X.N → ℝ)) X.hβ (longNecks_gluePar hx b) hd with h | ⟨x, θ, τ, hr, h1, h2, h⟩
    · refine (hS q hy).congr ?_ ?_
      · filter_upwards [hgl] with t ht
        filter_upwards [h, hdo] with q' a1 a2
        exact (hgW ht a2).trans (a1 _)
      · filter_upwards [h, hdo] with q' a1 a2
        exact (gVel_pr w a2).trans (a1 _)
    · have h3 : (⟨b, τ q⟩ : X.Srf.S) ∉ (endSystem δ X.hB).pts := fun h => disk_notMem_punct X.𝓕.𝔅 hr.2.2.1 hr.symm.chart_ne_zero ((mem_pts_iff X.hB).1 h)
      refine (VDer.mix h1 (hS q hy) ((hS (τ q) h3).comp h2)).congr ?_ ?_
      · filter_upwards [hgl] with t ht
        filter_upwards [h, hdo] with q' a1 a2
        exact (hgW ht a2).trans (a1 _)
      · filter_upwards [h, hdo] with q' a1 a2
        exact (gVel_pr w a2).trans (a1 _)
  -- on the union of the pieces
  have h4 : pieceRetr X.Y b ⟨b, q⟩ = q := pieceRetr_mk b q
  have h5 := VDer.comp (τ := pieceRetr X.Y b) (x := (⟨b, q⟩ : X.Srf.S)) (by rw [h4]; exact key) ((contMDiff_pieceRetr b).contMDiffAt.mdifferentiableAt (by simp))
  have h6 : ∀ᶠ z in 𝓝 (⟨b, q⟩ : X.Srf.S), z = ⟨b, pieceRetr X.Y b z⟩ := by
    filter_upwards [(isOpen_range_sigmaMk (σ := fun c => (X.Y c).S) (i := b)).mem_nhds ⟨q, rfl⟩] with z ⟨p, hp⟩
    rw [← hp]; exact congrArg (fun p : (X.Y b).S => (⟨b, p⟩ : X.Srf.S)) (pieceRetr_mk b p).symm
  refine h5.congr (Eventually.of_forall fun t => ?_) ?_
  · filter_upwards [h6] with z hz using congrArg (glW X (c t)) hz
  · filter_upwards [h6] with z hz using congrArg (fun z => gVel X (c 0) w (ChartData.pr (c 0) z)) hz

end FixCurve

/-! ## 5. The derivative of the Cauchy–Riemann section -/

/-- The derivative of a curve in `ℝ × Φ(Q)` is tangent. -/
theorem aP_of_hasDerivAt {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {f : ℝ → ℝ × (ι → ℝ)} {η : ℝ × (ι → ℝ)} (hf : HasDerivAt f η 0) (h : ∀ᶠ t in 𝓝 0, (f t).2 ∈ range Φ) {q : Q} (hq : Φ q = (f 0).2) :
    𝒜.aP (Φ q) η = η := by
  obtain ⟨ℛ, O, h1, -, -, h4, -, -, h7⟩ := exists_tanRetr 𝒜.emb
  have k0 : HasDerivAt (fun t => (f t).2) η.2 0 := (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf
  have k1 : HasDerivAt (fun t => ℛ (f t).2) (fderiv ℝ ℛ (Φ q) η.2) 0 := by
    have := (h1.differentiable (by simp) (f 0).2).hasFDerivAt.comp_hasDerivAt (0 : ℝ) k0
    rwa [← hq] at this
  have k2 : (fun t => ℛ (f t).2) =ᶠ[𝓝 0] fun t => (f t).2 := h.mono fun t ⟨q', hq'⟩ => by
    change ℛ (f t).2 = (f t).2
    rw [← hq', h4]
  obtain ⟨v, hv⟩ := h7 q η.2
  have e : η = Ambient.tv Φ q η.1 v := Prod.ext rfl ((k0.unique (k1.congr_of_eventuallyEq k2.symm)).trans hv)
  rw [e, 𝒜.aP_tv]

/-- The values of `∂̄ + A` off the points of the end system. -/
theorem cr_apply_off {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {Y : NodedSurface} {𝒲 : EndSystem Y} {a : Y.S → ℝ} {u : Y.S → Q} (h : 𝒲.IsSmoothCylMap J.Jtilde a u) (η : Y.S → ℝ × (ι → ℝ)) {y : Y.S} (hy : y ∉ 𝒲.pts) (v : E2) :
    (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) η y v = (1 / 2 : ℝ) • (𝒜.aP (Φ (u y)) (Y.d η y v) + 𝒜.aK (Φ (u y)) (Y.d η y (Y.j.J y v))) + 𝒜.zB (Φ (u y)) (Y.d (ambMap Φ a u) y v, Y.d (ambMap Φ a u) y (Y.j.J y v)) (η y) := by
  rw [cr_off _ _ hy, _root_.add_apply, dbar_apply _ _ hy, mapBundle_P, mapBundle_K, mapTerm_apply]

/-- Points of `mid` are points of `S°`. -/
theorem mem_dom_of_mid {p : X.Sp 0} (hp : p ∈ X.O) {y : X.Srf.S} (hym : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1)) : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) :=
  below_eq_dom X.𝓕.𝔅 X.hB (mem_hatDom hp) ▸ Necks.NeckGluing.mid_subset (hatPar_mem (mem_hatDom hp)) hym

/-- The images of the points off the points with weights are such points of the glued building. -/
theorem pr_notMem (D : X.FormData) {p : X.Sp 0} (hp : p ∈ X.O) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (hym : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1)) : ChartData.pr p y ∉ ((ChartData.glued p hp).ends δ).pts := fun h => by
  obtain ⟨h1, h2⟩ := proj_notMem (β := X.β) X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) (mem_hatDom hp) (D.good p hp) (isBuilding hp) hy hym
  exact ((isBuilding hp).mem_pts _ |>.1 h).elim h1 h2

/-- The values of the glued map lie in `ℝ × Q`. -/
theorem emC_glued {p : X.Sp 0} (hp : p ∈ X.O) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (hym : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1)) :
    emC X.L ((ChartData.glued p hp).data.u (ChartData.pr p y)) = (glW X p y).2 :=
  congrArg (crdN X.N) (emb_glueQ (X.𝓕.agrees_parO p) (wAt_mem hp y hy (mid_subset_kept X.𝓕.𝔅 X.hB (mem_hatDom hp) hym)))

/-- **The values of the projection to the fibre** of the bundle model, for a form `s'` with `ρ_a s' = s'`. -/
theorem evF_gam (D : X.FormData) {p : X.Sp 0} (hp : p ∈ X.O) {s' : X.Fm 0} (hs : hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar p.1) 0 s' = s') {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (hym : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1)) (v : E2) :
    evF 0 y (D.model.gam p s') v = D.Pr (X.L.emb ((ChartData.glued p hp).data.u (ChartData.pr p y))) (evF 0 y s' v) := by
  have h1 : X.retr p = p := X.retr.apply_eq_self_of_mem_retract hp
  have hyk := mid_subset_kept X.𝓕.𝔅 X.hB (mem_hatDom hp) hym
  have h2 : p.1 ∈ tgtDom X.hβ X.𝓕.𝔅 X.R X.hB := tgtDom_of_mem hp
  have h3 := ev_bundleRet X.hβ (isBundleBase_tgt X.hβ X.R fun c => (SmallDiskStructure.agreesOn_j : (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j)) D.isCxProj.isProjFamily (x := p.1) h2 s' (y := y) hy
  have h4 : (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB) p.1 = p.1 := tgt_eq hp
  rw [show (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB).toFun p.1 = p.1 from h4, hs] at h3
  have h5 : D.model.gam p s' = (bundleRet X.hβ (isBundleBase_tgt X.hβ X.R fun c => (SmallDiskStructure.agreesOn_j : (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j)) D.isCxProj.isProjFamily (p.1, s')).2 := by
    rw [D.model.gam_apply (D.model.mem_U hp)]
    change (bundleRet X.hβ _ D.isCxProj.isProjFamily ((X.retr p).1, s')).2 = _
    rw [h1]
  rw [h5, h3 hyk, ContinuousLinearMap.comp_apply]
  exact congrArg (fun q => D.Pr q (evF 0 y s' v)) (emb_glueQ (X.𝓕.agrees_parO p) (wAt_mem hp y hy hyk)).symm

namespace FixCurve

variable {c : ℝ → X.Sp 0} {w : (ZSp δ X.hB X.N) 0} (hc : FixCurve X c w)
include hc

theorem mem_mid {y : X.Srf.S} (hym : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar (c 0).1)) : ∀ᶠ t in 𝓝 0, y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar (c t).1) :=
  hc.gl.mono fun t ht => by rw [show hatPar (c t).1 = hatPar (c 0).1 from funext fun p => congrFun ht p.1]; exact hym

/-- **`Ẇ` is tangent**: it is a section of the bundle along the glued map. -/
theorem aP_gVel (𝒜 : Ambient J (emC X.L)) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (hym : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar (c 0).1)) :
    𝒜.aP (emC X.L ((ChartData.glued (c 0) hc.mem.self_of_nhds).data.u (ChartData.pr (c 0) y))) (gVel X (c 0) w (ChartData.pr (c 0) y)) = gVel X (c 0) w (ChartData.pr (c 0) y) := by
  refine aP_of_hasDerivAt 𝒜 (hc.vder_glW hy (mem_dom_of_mid hc.mem.self_of_nhds hym)).val ?_ (emC_glued hc.mem.self_of_nhds hy hym)
  filter_upwards [hc.mem, hc.mem_mid hym] with t h1 h2 using ⟨_, emC_glued h1 hy h2⟩

/-- **The derivative of the Cauchy–Riemann section along a curve with fixed domain**, after the projection to the fibre: it is the operator `∂̄ + A` of the glued map, applied to the derivative `Ẇ` of the glued maps, at all points of the glued surface off the
punctures and the nodal points, the necks included. The projection is `½ (P a + K b)`; the section need not vanish. -/
theorem gam_deriv_sec (K : X.CRData) (𝒜 : Ambient J (emC X.L)) (D₁ : X.FormData) (hD₁ : ∀ q z, crdL X.N (D₁.Pr (X.L.emb q) z) = cxT 𝒜 (emC X.L q) (crdL X.N z)) {s' : X.Fm 0} (hs : HasDerivAt (fun t => K.s (c t)) s' 0)
    {𝒲 : EndSystem (ChartData.glued (c 0) hc.mem.self_of_nhds).dom} (h' : 𝒲.IsSmoothCylMap J.Jtilde (ChartData.glued (c 0) hc.mem.self_of_nhds).data.a (ChartData.glued (c 0) hc.mem.self_of_nhds).data.u)
    {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (hym : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar (c 0).1)) (hy' : ChartData.pr (c 0) y ∉ 𝒲.pts) (e : E2) :
    crdL X.N (evF 0 y (D₁.model.gam (c 0) s') (chP X (c 0) y e)) = upC 𝒜.aP 𝒜.aK (glW X (c 0) y).2
      ((mapBundle 𝒜 h').cr (mapTerm 𝒜 (ChartData.glued (c 0) hc.mem.self_of_nhds).data.a (ChartData.glued (c 0) hc.mem.self_of_nhds).data.u) (gVel X (c 0) w) (ChartData.pr (c 0) y)
        (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar (c 0).1) (X.𝓕.agrees_parO (c 0)) y e)) := by
  have hp := hc.mem.self_of_nhds
  have hd := mem_dom_of_mid hp hym
  have hV := hc.vder_glW hy hd
  set 𝒴 := (ChartData.glued (c 0) hp).dom
  set a := (ChartData.glued (c 0) hp).data.a
  set u := (ChartData.glued (c 0) hp).data.u
  set π := ChartData.pr (c 0) with hπ
  set Dπ := MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar (c 0).1) (X.𝓕.agrees_parO (c 0)) y with hDπ
  have hq : emC X.L (u (π y)) = (glW X (c 0) y).2 := emC_glued hp hy hym
  -- the complex structures do not change
  have hj : ∀ᶠ t in 𝓝 0, (MultiDisks.withK (X.str (c t))).j = (MultiDisks.withK (X.str (c 0))).j := by
    filter_upwards [hc.mem, hc.v] with t h1 h2
    rw [withK_str h1, withK_str hp, h2]
  -- the differentials on the glued surface
  have hcomp : ∀ {f : 𝒴.S → ℝ × (Fin X.N → ℝ)}, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) f (π y) → ∀ v, X.Srf.d (f ∘ π) y v = 𝒴.d f (π y) (Dπ v) := fun hf v =>
    MultiDisks.mfderiv_comp_proj (X.𝓕.agrees_parO (c 0)) hd hf v
  have hJ : ∀ v, Dπ (jP X (c 0) y v) = 𝒴.j.J (π y) (Dπ v) := fun v => MultiDisks.D_J (X.𝓕.agrees_parO (c 0)) hd v
  have ha := (h'.smooth _ hy').1.mdifferentiableAt (by simp)
  have hu := (h'.smooth _ hy').2.mdifferentiableAt (by simp)
  have hU : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) (ambMap (emC X.L) a u) (π y) :=
    (hasMFDerivAt_pair (f' := dAt a (π y)) (g' := dAt (fun z => emC X.L (u z)) (π y)) ha.hasMFDerivAt ((𝒜.emb.contMDiff.mdifferentiable (by simp) _).comp _ hu).hasMFDerivAt).mdifferentiableAt
  have hW : glW X (c 0) =ᶠ[𝓝 y] ambMap (emC X.L) a u ∘ π := by
    filter_upwards [(Necks.isOpen_below (Necks.NeckGluing.mid_pos (hatPar_mem (mem_hatDom hp)))).mem_nhds hym, (endSystem δ X.hB).finite_pts.isClosed.isOpen_compl.mem_nhds hy] with z h8 h9
    exact Prod.ext rfl (emC_glued hp h9 h8).symm
  have hR : ∀ v, X.Srf.d (glW X (c 0)) y v = 𝒴.d (ambMap (emC X.L) a u) (π y) (Dπ v) := fun v =>
    (congrArg (fun T : E2 →L[ℝ] ℝ × (Fin X.N → ℝ) => T v) hW.mfderiv_eq).trans (hcomp hU v)
  have hη : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) (gVel X (c 0) w) (π y) := (MultiDisks.mdifferentiableAt_iff_comp_proj (X.𝓕.agrees_parO (c 0)) hd).2 hV.mdiff
  -- the derivative of the values
  obtain ⟨D', h1, h2⟩ := exists_deriv_upC 𝒜 (q := u (π y)) (w := fun t => (glW X (c t) y).2) (η := gVel X (c 0) w (π y)) ((ContinuousLinearMap.snd ℝ ℝ (Fin X.N → ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hV.val) hq.symm
    (hc.aP_gVel 𝒜 hy hym) (hV.der e) (hV.der (jP X (c 0) y e)) (by
      change 𝒜.aP _ (X.Srf.d (glW X (c 0)) y _) = X.Srf.d (glW X (c 0)) y _
      rw [hR]; exact aP_d_ambMap 𝒜 ha hu _) (by
      change 𝒜.aP _ (X.Srf.d (glW X (c 0)) y _) = X.Srf.d (glW X (c 0)) y _
      rw [hR]; exact aP_d_ambMap 𝒜 ha hu _)
  have h3 : crdL X.N (evF 0 y s' (chP X (c 0) y e)) = D' := by
    have k1 := ((crdL X.N).toContinuousLinearMap ∘L ContinuousLinearMap.apply ℝ (Cx (RN X.N)) (chP X (c 0) y e) ∘L evF (hB := X.hB) (N := X.N) (δ := δ) 0 y).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hs
    refine k1.unique (h1.congr_of_eventuallyEq ?_)
    filter_upwards [hc.mem, hc.mem_mid hym, hj] with t k2 k3 k4
    have k5 := crdL_evF K 𝒜 k2 hy k3 e
    unfold chP jP at k5
    rw [k4] at k5
    exact k5
  -- `ρ_a s' = s'`
  have h4 : hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar (c 0).1) 0 s' = s' := by
    refine ((hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar (c 0).1) 0).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hs).unique (hs.congr_of_eventuallyEq ?_)
    filter_upwards [hc.mem, hc.gl] with t k1 k2
    have k3 := ((K.mem_fib_iff ⟨c t, k1⟩ (K.s (c t))).1 (K.mem_fib ⟨c t, k1⟩)).1
    rwa [show hatPar (c t).1 = hatPar (c 0).1 from funext fun p => congrFun k2 p.1] at k3
  rw [evF_gam D₁ hp h4 hy hym, hD₁, h3, h2, ← hq]
  have b1 := hcomp hη e
  have b2 := (hcomp hη (jP X (c 0) y e)).trans (congrArg (𝒴.d (gVel X (c 0) w) (π y)) (hJ e))
  have b3 := hR e
  have b4 := (hR (jP X (c 0) y e)).trans (congrArg (𝒴.d (ambMap (emC X.L) a u) (π y)) (hJ e))
  exact congrArg _ ((congrArg₂ (· + ·) (congrArg ((1 / 2 : ℝ) • ·) (congrArg₂ (· + ·) (congrArg (𝒜.aP _) b1) (congrArg (𝒜.aK _) b2))) (congrArg₂ (fun r s => 𝒜.zB _ (r, s) _) b3 b4)).trans (cr_apply_off 𝒜 h' (gVel X (c 0) w) hy' (Dπ e)).symm)

end FixCurve

end SFT.Orientation
