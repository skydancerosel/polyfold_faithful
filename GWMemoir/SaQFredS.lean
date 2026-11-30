import GWMemoir.NodeSaSphere
import GWMemoir.CokernelSphere

/-!
# `∂̄_J` along `Ψ_a = M_{c(a)} ∘ Φ_a` on the core of the glued surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces
`S_a`, pp. 13, 20) and §1.3 (the Cauchy–Riemann operator, p. 8), at the nodal pair of
`twoSpheres`, for `0 < |a| < 1/2`.

## Reading

`GWMemoir.NodeSaSphere` identifies `S_a = (S \ (D_x ∪ D_y)) ∪ Z_a` with `(S², j)` through
`Ψ_a = M_{c(a)} ∘ Φ_a`, holomorphic by its chart expressions (`nodeSa_Phi_charts`,
`nodeSa_mob_charts`).  On the core of the first sphere `Ψ_a` is `M_{c(a)}`; on the core of the
second sphere it is `y ↦ M_{c(a)}(χ⁻¹(c(a) σ₁(y)))` (`saQS_g`).  Both are maps `S² → S²`, read
here with `mfderiv` in the standard charts `χ = σ₋₁` and `σ₁`: if `f = σ_{s'}⁻¹ ∘ F ∘ σ_s` near
`y` with `F'(σ_s(y)) ≠ 0`, then `Tf(y) ∘ j = j ∘ Tf(y)` and `Tf(y)` is invertible
(`saQS_holInv_of_chart`).  The core is open in `S²` (`saQS_isOpen_core`).

If `v ∘ Ψ_a = w` on the core (`v = w_a ∘ Ψ_a⁻¹`, read on `S²`), the chain rule and
`Tf ∘ j = j ∘ Tf` give `∂̄_J(w)(y) = ∂̄_J(v)(Ψ_a(y)) ∘ TΨ_a(y)`, so `∂̄_J(w)(y) = 0` if and only
if `∂̄_J(v)(Ψ_a(y)) = 0`.  On the core, the glued map `w_a` is `exp_q ∘ η` (`nodeQ_glued_centre`),
and `GWMemoir.SaQFredA` reads the section there with `∂̄_J(exp_q ∘ η)` on `S`.

## Main results

* **`saQS_Psi_holInv`**: on the core of both spheres `Ψ_a` is `j`-holomorphic with an invertible
  derivative, except at the two points `-e₂`, `e₁` of the core of the first sphere, where
  `M_{c(a)}` reaches or leaves `∞`.
* **`saQS_dbar_core1`**, **`saQS_dbar_core2`**: `∂̄_J(w)(y) = ∂̄_J(w_a ∘ Ψ_a⁻¹)(Ψ_a(y)) ∘ TΨ_a(y)`
  on the core, and the two vanish together.
* **`saQS_witness`**: `a = 1/4`, the point `e₀` of the core, `Q = S²`, `J = j`, `v = id`.

## What this file leaves open

* The points `-e₂` and `e₁` of the core of the first sphere, which need the charts `χ → σ₁` and
  `σ₁ → χ` of `M_c` (`nodeSa_mob_charts`, second and third parts).
* `Ψ_a` on `Z_a` and the reading of the neck blocks there.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Holomorphic maps of `S²` read in the charts -/

section Hol

/-- `f` is `j`-holomorphic at `y`, with an invertible derivative. -/
def saQS_HolInv (f : S2 → S2) (y : S2) : Prop :=
  MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y ∧
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y).comp (jStdMap y) =
      (jStdMap (f y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y) ∧
    Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y)

/-- **Holomorphy from a chart expression**: if `f = σ_{s'}⁻¹ ∘ F ∘ σ_s` near `y` and
`F'(σ_s(y)) ≠ 0`, then `f` is `j`-holomorphic at `y` with an invertible derivative. -/
theorem saQS_holInv_of_chart {s s' : ℝ} (hs : s ^ 2 = 1) (hs' : s' ^ 2 = 1) {f : S2 → S2}
    {y : S2} (hy : y ∈ (holChart s hs).source) {F : ℂ → ℂ} {F' : ℂ}
    (hF : HasDerivAt F F' (holChart s hs y)) (hF0 : F' ≠ 0)
    (hf : f =ᶠ[𝓝 y] fun y' => (holChart s' hs').symm (F (holChart s hs y'))) :
    saQS_HolInv f y := by
  set z := holChart s hs y
  have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (holChart s hs) y (DsigS s hs y) :=
    (holChart_holo s hs y hy).1.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F z
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) F').restrictScalars ℝ) :=
    (hF.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (holChart s' hs').symm (F z)
      (DtauS s' hs' (F z)) :=
    (mdifferentiable_holChart_symm s' hs' (F z)).hasMFDerivAt
  have hc := (h3.comp y (h2.comp y h1)).congr_of_eventuallyEq hf
  have hfy : f y = (holChart s' hs').symm (F z) := hf.eq_of_nhds
  refine ⟨hc.mdifferentiableAt, ?_, ?_⟩
  · rw [hc.mfderiv, hfy]
    ext u
    change DtauS s' hs' (F z) (DsigS s hs y (jStdMap y u) * F') =
      jStdMap _ (DtauS s' hs' (F z) (DsigS s hs y u * F'))
    rw [DsigS_j s hs y hy, mul_assoc, DtauS_I]
  · rw [hc.mfderiv]
    have hyz : (holChart s hs).symm z = y := (holChart s hs).left_inv hy
    have i1 := injective_DsigS s hs z
    have s1 : Surjective (DsigS s hs ((holChart s hs).symm z)) := fun v =>
      ⟨_, DsigS_DtauS s hs z v⟩
    rw [hyz] at i1 s1
    have hτ : Bijective (DtauS s' hs' (F z)) :=
      ⟨fun u v h => by rw [← DsigS_DtauS s' hs' (F z) u, h, DsigS_DtauS],
        fun v => ⟨_, DtauS_DsigS s' hs' (F z) v⟩⟩
    have hL : Bijective fun v : ℂ => v * F' :=
      ⟨fun u v h => mul_right_cancel₀ hF0 h, fun v => ⟨v / F', div_mul_cancel₀ v hF0⟩⟩
    exact hτ.comp (hL.comp ⟨i1, s1⟩)

/-- `M_c` has a nonzero complex derivative at every `z ≠ i`. -/
lemma saQS_M_deriv {c : ℂ} (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) {z : ℂ} (hz : z ≠ Complex.I) :
    ∃ F', HasDerivAt (nodeSa_M c) F' z ∧ F' ≠ 0 := by
  have hd : (1 - c) * (z - Complex.I) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (Ne.symm hc1)) (sub_ne_zero.2 hz)
  have h := (((hasDerivAt_id' z).sub_const c).const_mul (1 - Complex.I)).div
    (((hasDerivAt_id' z).sub_const Complex.I).const_mul (1 - c)) hd
  refine ⟨_, h, div_ne_zero (fun h0 => ?_) (pow_ne_zero 2 hd)⟩
  have hne : (1 - Complex.I) * (1 - c) * (c - Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero nodeSa_one_sub_I_ne (sub_ne_zero.2 (Ne.symm hc1)))
      (sub_ne_zero.2 hcI)
  exact hne (by linear_combination h0)

/-- **`M_c` is holomorphic with an invertible derivative** away from `-e₂` and `e₁`. -/
theorem saQS_mob_holInv {c : ℂ} (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) {p : S2}
    (hp : p ≠ -pt 2) (hp1 : p ≠ pt 1) : saQS_HolInv (nodeSa_mob c) p := by
  have hs : p ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff p).2 hp
  have hz : nodeU_chart p ≠ Complex.I := fun h => hp1 ((nodeSa_chi_eq_I_iff hp).1 h)
  obtain ⟨F', hF, hF0⟩ := saQS_M_deriv hc1 hcI hz
  refine saQS_holInv_of_chart (s' := -1) _ (by norm_num) hs hF hF0 ?_
  filter_upwards [(isOpen_ne.inter isOpen_ne).mem_nhds
    (show p ∈ {y : S2 | y ≠ -pt 2} ∩ {y | y ≠ pt 1} from ⟨hp, hp1⟩)] with y hy
  exact nodeSa_mob_of hy.1 hy.2

/-- `Ψ_a` on the core of the second sphere: `y ↦ M_c(χ⁻¹(c σ₁(y)))`. -/
def saQS_g (c : ℂ) (y : S2) : S2 := nodeSa_mob c (nodeU_chart.symm (c * sig y))

/-- **`y ↦ M_c(χ⁻¹(c σ₁(y)))` is holomorphic with an invertible derivative** where `|c σ₁| < 1`;
in the charts `σ₁`, `χ` it is `ζ ↦ M_c(c ζ)`. -/
theorem saQS_g_holInv {c : ℂ} (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) (hc0 : c ≠ 0) {p : S2}
    (hps : p ∈ sig.source) (hn : ‖c * sig p‖ < 1) : saQS_HolInv (saQS_g c) p := by
  have hI : ∀ ζ : ℂ, ‖ζ‖ < 1 → ζ ≠ Complex.I := fun ζ h e => by
    rw [e, Complex.norm_I] at h; exact lt_irrefl _ h
  obtain ⟨F', hF, hF0⟩ := saQS_M_deriv hc1 hcI (hI _ hn)
  have hG : HasDerivAt (fun ζ => nodeSa_M c (c * ζ)) (F' * c) (sig p) := by
    have h := hF.comp (sig p) ((hasDerivAt_id' (sig p)).const_mul c)
    rw [mul_one] at h
    exact h
  refine saQS_holInv_of_chart (s' := -1) _ (by norm_num) hps hG (mul_ne_zero hF0 hc0) ?_
  filter_upwards [(continuousAt_const.mul (sig.continuousAt hps)).norm.eventually_lt
    continuousAt_const hn] with y hy
  change ‖c * sig y‖ < 1 at hy
  change nodeSa_mob c (nodeU_chart.symm (c * sig y)) =
    nodeU_chart.symm (nodeSa_M c (c * sig y))
  have h1 : nodeU_chart.symm (c * sig y) ≠ pt 1 := fun h =>
    hI _ hy (by rw [← nodeSa_chi_chi_symm (c * sig y), h, nodeU_chart_pt1])
  rw [nodeSa_mob_of (nodeSa_chi_symm_ne _) h1, nodeSa_chi_chi_symm]

/-- The core `|χ| > e^{-2π}` (with `-e₂`) is open in `S²`. -/
lemma saQS_isOpen_core : IsOpen {y : S2 | ¬ nodeSa_disc y} := by
  have e : {y : S2 | nodeSa_disc y} =
      nodeU_chart.symm '' Metric.closedBall 0 (Real.exp (-2 * Real.pi)) := by
    ext y
    constructor
    · intro h
      exact ⟨nodeU_chart y, by simpa using h.2, nodeSa_chi_symm_chi h.1⟩
    · rintro ⟨z, hz, rfl⟩
      exact nodeSa_disc_of_chi (by simpa using hz)
  have hc : IsClosed {y : S2 | nodeSa_disc y} := by
    rw [e]
    exact ((isCompact_closedBall _ _).image (contMDiff_holChart_symm _ _).continuous).isClosed
  exact hc.isOpen_compl

lemma saQS_len_nonneg {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : 0 ≤ glLength a := by
  unfold glLength expProfile
  rw [sub_nonneg]
  exact Real.exp_le_exp.2 ((one_le_inv₀ (norm_pos_iff.2 ha0)).2 (by linarith))

/-- **`Ψ_a` on the core**: on the core of the first sphere `Ψ_a = M_{c(a)}`, `j`-holomorphic with
an invertible derivative away from `-e₂`, `e₁`; on the core of the second sphere
`Ψ_a = saQS_g c(a)`, `j`-holomorphic with an invertible derivative everywhere. -/
theorem saQS_Psi_holInv {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    (∀ p (hp : ¬ nodeSa_disc p),
      nodeSa_Psi a (Sum.inl (nodeSa_core1 p hp)) = nodeSa_mob (nodeSa_c a) p ∧
        (p ≠ -pt 2 → p ≠ pt 1 → saQS_HolInv (nodeSa_mob (nodeSa_c a)) p)) ∧
    ∀ p (hp : ¬ nodeSa_disc p),
      nodeSa_Psi a (Sum.inl (nodeSa_core2 p hp)) = saQS_g (nodeSa_c a) p ∧
        saQS_HolInv (saQS_g (nodeSa_c a)) p := by
  refine ⟨fun p hp => ⟨rfl, saQS_mob_holInv (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha)⟩,
    fun p hp => ⟨rfl, ?_⟩⟩
  have hps : p ∈ sig.source := (mem_sig_source_iff p).2 fun h => hp (h ▸ nodeSa_disc_pt2)
  have hle : Real.exp (-2 * Real.pi * (glLength a + 1)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, saQS_len_nonneg ha0 ha])
  exact saQS_g_holInv (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha) (nodeSa_c_ne_zero a) hps
    ((nodeSa_norm_core2 a hp).trans_le hle)

end Hol

/-! ## 2. `∂̄_J` along `Ψ_a` -/

section Dbar

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

lemma saQS_dbar_alg (Jy : E →L[ℝ] E) (Tv : E2 →L[ℝ] E) (Tf j1 j2 : E2 →L[ℝ] E2)
    (hj : Tf.comp j1 = j2.comp Tf) :
    (1 / 2 : ℝ) • (Tv.comp Tf + Jy.comp ((Tv.comp Tf).comp j1)) =
      ((1 / 2 : ℝ) • (Tv + Jy.comp (Tv.comp j2))).comp Tf := by
  rw [ContinuousLinearMap.comp_assoc Tv Tf j1, hj]
  simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_assoc]

lemma saQS_comp_eq_zero_iff {L : E2 →L[ℝ] E} {T : E2 →L[ℝ] E2} (hT : Surjective T) :
    L.comp T = 0 ↔ L = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, ContinuousLinearMap.zero_comp]⟩
  ext u
  obtain ⟨x, rfl⟩ := hT u
  simpa using DFunLike.congr_fun h x

variable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (J : AlmostComplexStructure E Q)
  {w : twoSpheres.S → Q} {v : S2 → Q}

/-- **`∂̄_J` along `Ψ_a` on the core of the first sphere**: if `v ∘ Ψ_a = w` on the core (so
`v = w ∘ Ψ_a⁻¹` on `Ψ_a(core)`), then at a core point `y ≠ -e₂, e₁` with `v` differentiable at
`Ψ_a(y)`, `∂̄_J(w)(y) = ∂̄_J(v)(Ψ_a(y)) ∘ TΨ_a(y)`, and the two vanish together. -/
theorem saQS_dbar_core1
    (hvw : ∀ p hp, v (nodeSa_Psi a (Sum.inl (nodeSa_core1 p hp))) = w (Sum.inl p)) {p : S2}
    (hp : ¬ nodeSa_disc p) (hp2 : p ≠ -pt 2) (hp1 : p ≠ pt 1)
    (hv : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) v (nodeSa_Psi a (Sum.inl (nodeSa_core1 p hp)))) :
    twoSpheres.dbar J w (Sum.inl p) =
        ((nodeSa_surf a ha0 ha).dbar J v (nodeSa_Psi a (Sum.inl (nodeSa_core1 p hp)))).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSa_mob (nodeSa_c a)) p) ∧
      (twoSpheres.dbar J w (Sum.inl p) = 0 ↔
        (nodeSa_surf a ha0 ha).dbar J v (nodeSa_Psi a (Sum.inl (nodeSa_core1 p hp))) = 0) := by
  obtain ⟨hf, hj, hb⟩ := (saQS_Psi_holInv ha0 ha).1 p hp |>.2 hp2 hp1
  have hw : (w ∘ Sum.inl) =ᶠ[𝓝 p] v ∘ nodeSa_mob (nodeSa_c a) := by
    filter_upwards [saQS_isOpen_core.mem_nhds hp] with y hy using (hvw y hy).symm
  have hT : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w (Sum.inl p) =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) v (nodeSa_mob (nodeSa_c a) p)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSa_mob (nodeSa_c a)) p) := by
    have e := mfderiv_inl (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E)) (M' := S2) w p
    erw [e]
    erw [hw.mfderiv_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E))]
    exact mfderiv_comp p hv hf
  have hD : twoSpheres.dbar J w (Sum.inl p) =
      ((nodeSa_surf a ha0 ha).dbar J v (nodeSa_Psi a (Sum.inl (nodeSa_core1 p hp)))).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSa_mob (nodeSa_c a)) p) := by
    unfold NodalSurface.dbar NodalSurface.Tu
    rw [hT, show w (Sum.inl p) = v (nodeSa_mob (nodeSa_c a) p) from hw.eq_of_nhds]
    exact saQS_dbar_alg (E := E) _ _ _ _ _ hj
  exact ⟨hD, by rw [hD]; exact saQS_comp_eq_zero_iff hb.2⟩

/-- **`∂̄_J` along `Ψ_a` on the core of the second sphere**: as `saQS_dbar_core1`, at every core
point of the second sphere. -/
theorem saQS_dbar_core2
    (hvw : ∀ p hp, v (nodeSa_Psi a (Sum.inl (nodeSa_core2 p hp))) = w (Sum.inr p)) {p : S2}
    (hp : ¬ nodeSa_disc p)
    (hv : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) v (nodeSa_Psi a (Sum.inl (nodeSa_core2 p hp)))) :
    twoSpheres.dbar J w (Sum.inr p) =
        ((nodeSa_surf a ha0 ha).dbar J v (nodeSa_Psi a (Sum.inl (nodeSa_core2 p hp)))).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (saQS_g (nodeSa_c a)) p) ∧
      (twoSpheres.dbar J w (Sum.inr p) = 0 ↔
        (nodeSa_surf a ha0 ha).dbar J v (nodeSa_Psi a (Sum.inl (nodeSa_core2 p hp))) = 0) := by
  obtain ⟨hf, hj, hb⟩ := ((saQS_Psi_holInv ha0 ha).2 p hp).2
  have hw : (w ∘ Sum.inr) =ᶠ[𝓝 p] v ∘ saQS_g (nodeSa_c a) := by
    filter_upwards [saQS_isOpen_core.mem_nhds hp] with y hy using (hvw y hy).symm
  have hT : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w (Sum.inr p) =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) v (saQS_g (nodeSa_c a) p)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (saQS_g (nodeSa_c a)) p) := by
    have e := mfderiv_inr (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E)) (M := S2) w p
    erw [e]
    erw [hw.mfderiv_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E))]
    exact mfderiv_comp p hv hf
  have hD : twoSpheres.dbar J w (Sum.inr p) =
      ((nodeSa_surf a ha0 ha).dbar J v (nodeSa_Psi a (Sum.inl (nodeSa_core2 p hp)))).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (saQS_g (nodeSa_c a)) p) := by
    unfold NodalSurface.dbar NodalSurface.Tu
    rw [hT, show w (Sum.inr p) = v (saQS_g (nodeSa_c a) p) from hw.eq_of_nhds]
    exact saQS_dbar_alg (E := E) _ _ _ _ _ hj
  exact ⟨hD, by rw [hD]; exact saQS_comp_eq_zero_iff hb.2⟩

end Dbar

/-! ## 3. The witness -/

/-- **Witness with `a ≠ 0`**: `a = 1/4`, the core point `e₀` of the first sphere, `Q = S²` with
`J = j`, `v = id` and `w = v ∘ Ψ_a` on the core satisfy the hypotheses of `saQS_dbar_core1`. -/
theorem saQS_witness :
    ∃ (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (p : S2) (hp : ¬ nodeSa_disc p),
      p ≠ -pt 2 ∧ p ≠ pt 1 ∧
      twoSpheres.dbar jStd (Sum.elim (nodeSa_mob (nodeSa_c a)) (saQS_g (nodeSa_c a)) :
          twoSpheres.S → S2) (Sum.inl p) =
        ((nodeSa_surf a ha0 ha).dbar jStd id (nodeSa_Psi a (Sum.inl (nodeSa_core1 p hp)))).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSa_mob (nodeSa_c a)) p) := by
  have ha0 : ((1 / 4 : ℝ) : ℂ) ≠ 0 := by norm_num
  have ha : ‖((1 / 4 : ℝ) : ℂ)‖ < 1 / 2 := by rw [Complex.norm_real]; norm_num
  have hp2 : pt 0 ≠ -pt 2 := pt_ne_neg 0
  have hp1 : pt 0 ≠ pt 1 := pt_injective.ne (by decide)
  have hp : ¬ nodeSa_disc (pt 0) := (nodeSa_not_disc_iff _).2 (Or.inr ⟨hp2, by
    rw [nodeU_chart_pt0, norm_one]; exact Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])⟩)
  exact ⟨_, ha0, ha, pt 0, hp, hp2, hp1,
    (saQS_dbar_core1 ha0 ha jStd (w := Sum.elim (nodeSa_mob _) (saQS_g _)) (v := id)
      (fun _ _ => rfl) hp hp2 hp1 mdifferentiableAt_id).1⟩

end GWMemoir
