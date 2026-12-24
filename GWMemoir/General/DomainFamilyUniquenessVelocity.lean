import GWMemoir.General.DomainFamilyUniquenessLifts

/-!
# The velocity field of a sequence of isomorphisms near the identity

This file is part of the proof of Theorem 2.13 of H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold
Theory I: The Polyfolds of Gromov–Witten Theory*.  Let `φ_n : (S_{c_n}, J(v_n)) → (S_{c'_n}, J(v'_n))` be isomorphisms
which converge to the identity away from the nodal points, `v_n, v'_n → 0`.  If the distances of the lifts of `φ_n` to
the identity and `|v'_n - v_n|` are bounded by `C ε_n` and `(v'_n - v_n) / ε_n → e`, then the difference quotients converge
to a smooth vector field `V` on `S`, which vanishes on `Z`, with `∂̄V = ½ i DJ(0)e`.  Thus `e = 0` and `V = 0` if the family
`J` represents `H¹(S, j, Z)`.

## Main definitions and results

* `tendsto_quot`: difference quotients under a change of coordinates; `Intertwines.readC`: holomorphic maps in charts.
* `IsoSeq.FamilyData`, `IsoSeq.BoundAt`: the data and the bounds.
* `IsoSeq.FamilyData.exists_local_velocity`, `exists_velocity_vector`: the velocity near a point which is not nodal.
* **`IsoSeq.FamilyData.velocity_eq_zero`**: the velocity field vanishes.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface SmallDiskStructure

/-! ## 1. Difference quotients and changes of coordinates -/

/-- The limit of difference quotients under a strictly differentiable map. -/
lemma tendsto_quot {α V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {l : Filter α} {τ : V → W} {T : V →L[ℝ] W} {x : V} (h : HasStrictFDerivAt τ T x) {a b : α → V} {ε : α → ℝ} {u : V}
    (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 x)) (hu : Tendsto (fun i => (ε i)⁻¹ • (a i - b i)) l (𝓝 u)) :
    Tendsto (fun i => (ε i)⁻¹ • (τ (a i) - τ (b i))) l (𝓝 (T u)) := by
  have h1 := h.isLittleO.comp_tendsto (ha.prodMk_nhds hb)
  have h2 := (Asymptotics.isBigO_refl (fun i => (ε i)⁻¹) l).smul_isLittleO h1
  have h3 := (Asymptotics.isLittleO_one_iff ℝ).1 (h2.trans_isBigO (hu.isBigO_one ℝ))
  have h4 := h3.add ((T.continuous.tendsto u).comp hu)
  rw [zero_add] at h4
  refine h4.congr fun i => ?_
  have h5 : T ((ε i)⁻¹ • (a i - b i)) = (ε i)⁻¹ • T (a i - b i) := map_smul _ _ _
  simp only [comp_apply]
  rw [h5, ← smul_add, sub_add_cancel]

/-- A holomorphic map in complex charts. -/
lemma Intertwines.readC {M N : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
    [TopologicalSpace N] [ChartedSpace E2 N] [IsManifold 𝓘(ℝ, E2) ∞ N] {K : AlmostComplexStructure E2 N}
    {κ : AlmostComplexStructure E2 M} {θ : N → M} {ψ : OpenPartialHomeomorph N ℂ} {φ : OpenPartialHomeomorph M ℂ}
    (hψ : SmoothChart ψ) (hφ : SmoothChart φ) {z : ℂ} (hz : z ∈ ψ.target) (hz' : θ (ψ.symm z) ∈ φ.source)
    (h : Intertwines K κ θ (ψ.symm z)) : ∃ T : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => φ (θ (ψ.symm z))) T z ∧
      ∀ w, T (readE ψ K.J z w) = readE φ κ.J (φ (θ (ψ.symm z))) (T w) := by
  obtain ⟨T, h1, h2⟩ := h
  have hy := ψ.map_target hz
  have h3 := hψ.hasMFDerivAt_symm hy
  rw [ψ.right_inv hz] at h3
  refine ⟨(dc φ (θ (ψ.symm z))).comp (T.comp (dci ψ (ψ.symm z))),
    hasMFDerivAt_iff_hasFDerivAt.1 ((hφ.hasMFDerivAt hz').comp z (h1.comp z h3)), fun v => ?_⟩
  simp only [ContinuousLinearMap.comp_apply]
  rw [readE_apply hz', hφ.dci_dc hz', ← h2, readE]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hψ.dci_dc hy]

variable {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {ι : Type} {A : IsoSeq 𝒟 ι}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace IsoSeq

/-- **The data of the uniqueness statement**: isomorphisms `(S_{c_n}, J(v_n)) → (S_{c'_n}, J(v'_n))` close to the
identity, with `v_n, v'_n → 0`. -/
structure FamilyData (A : IsoSeq 𝒟 ι) (J : E → AlmostComplexStructure E2 X.S) (v v' : ι → E) (𝒰 : Ultrafilter ι) :
    Prop where
  near : A.NearId 𝒰
  hk : ∀ n, A.k n = J (v n)
  hk' : ∀ n, A.k' n = J (v' n)
  hv : Tendsto v 𝒰 (𝓝 0)
  hv' : Tendsto v' 𝒰 (𝓝 0)
  base : J 0 = X.j
  smooth : ∀ᶠ v in 𝓝 (0 : E), SmoothJ J v

/-- The distance of the lifts to the identity is at most `C ε_n` near `p`, in some holomorphic chart. -/
def BoundAt (A : IsoSeq 𝒟 ι) (J : E → AlmostComplexStructure E2 X.S) (𝒰 : Ultrafilter ι) (ε : ι → ℝ) (p : X.S) : Prop :=
  ∃ χ : OpenPartialHomeomorph X.S ℂ, HolChart (J 0) χ ∧ p ∈ χ.source ∧ ∃ C, ∀ᶠ z : ι × X.S in (𝒰 : Filter ι) ×ˢ 𝓝 p,
    ‖χ (A.lift z.1 z.2) - χ z.2‖ ≤ C * ε z.1

variable {J : E → AlmostComplexStructure E2 X.S} {v v' : ι → E} {𝒰 : Ultrafilter ι} {ε : ι → ℝ} {p : X.S}
  {χ ψ : OpenPartialHomeomorph X.S ℂ} {e : E}

/-- The bound holds in every chart. -/
lemma BoundAt.change (hA : A.NearId 𝒰) (hp : p ∉ nodalPts X) (h : A.BoundAt J 𝒰 ε p) (hψ : SmoothChart ψ)
    (hpψ : p ∈ ψ.source) : ∃ C, ∀ᶠ z : ι × X.S in (𝒰 : Filter ι) ×ˢ 𝓝 p,
      ‖ψ (A.lift z.1 z.2) - ψ z.2‖ ≤ C * ε z.1 := by
  obtain ⟨χ, hχ, hpχ, C, hC⟩ := h
  obtain ⟨Λ, N, hN, hΛ⟩ := ((hχ.smoothChart.contDiffAt_change hψ hpχ hpψ).of_le (m := 1) (by simp)).exists_lipschitzOnWith
  have h1 : ∀ᶠ y in 𝓝 p, y ∈ χ.source ∧ χ y ∈ N :=
    Filter.Eventually.and (show ∀ᶠ y in 𝓝 p, y ∈ χ.source from χ.open_source.mem_nhds hpχ)
      ((χ.continuousAt hpχ).eventually hN)
  refine ⟨Λ * C, ?_⟩
  filter_upwards [hC, (hA.tendsto_lift hp).eventually h1, tendsto_snd.eventually h1] with z a1 ⟨a2, a3⟩ ⟨a4, a5⟩
  have h2 := hΛ.norm_sub_le a3 a5
  simp only [χ.left_inv a2, χ.left_inv a4] at h2
  exact h2.trans ((mul_le_mul_of_nonneg_left a1 (NNReal.coe_nonneg Λ)).trans (le_of_eq (by ring)))

namespace FamilyData

/-- The reading of the derivative of the family. -/
lemma fderiv_read (h : FamilyData A J v v' 𝒰) (hχ : HolChart (J 0) χ) {z : ℂ} (hz : z ∈ χ.target) :
    HasStrictFDerivAt (fun v => readE χ (J v).J z) (fderiv ℝ (fun v => readE χ (J v).J z) 0) 0 ∧
      fderiv ℝ (fun v => readE χ (J v).J z) 0 e = readE χ (KSfield J h.smooth.self_of_nhds e).val z := by
  have h1 := contDiffAt_readE_family (J := J) hχ h.smooth.self_of_nhds hz
  have h2 : ContDiffAt ℝ ∞ (fun v => readE χ (J v).J z) 0 :=
    ContDiffAt.comp (0 : E) (g := fun p : E × ℂ => readE χ (J p.1).J p.2) h1 (contDiffAt_id.prodMk contDiffAt_const)
  refine ⟨h2.hasStrictFDerivAt (by simp), ?_⟩
  rw [← fderiv_readE_family hχ h.smooth.self_of_nhds hz e 0]
  have h3 := HasFDerivAt.comp (0 : E) (g := fun p : E × ℂ => readE χ (J p.1).J p.2) (f := fun v : E => (v, z))
    (h1.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : E) z)
  have h4 : HasFDerivAt (fun v => readE χ (J v).J z) _ (0 : E) := h3
  rw [h4.fderiv]; rfl

variable (h : FamilyData A J v v' 𝒰) (hε : Tendsto ε 𝒰 (𝓝 0)) (hε0 : ∀ᶠ i in 𝒰, 0 < ε i)
  (he : Tendsto (fun i => (ε i)⁻¹ • (v' i - v i)) 𝒰 (𝓝 e))

include h hε hε0 he in
/-- **The velocity in a chart.** -/
theorem exists_local_velocity (n : ℕ) (hp : p ∉ nodalPts X) (hb : A.BoundAt J 𝒰 ε p) (hχ : HolChart (J 0) χ)
    (hpχ : p ∈ χ.source) : ∃ u : ℂ → ℂ, ContDiffAt ℝ (n + 1 : ℕ) u (χ p) ∧
      (∀ᶠ y in 𝓝 p, Tendsto (fun z : ι × X.S => (ε z.1)⁻¹ • (χ (A.lift z.1 z.2) - χ z.2)) ((𝒰 : Filter ι) ×ˢ 𝓝 y)
        (𝓝 (u (χ y)))) ∧
      ∀ w, fderiv ℝ u (χ p) (Complex.I * w) - Complex.I * fderiv ℝ u (χ p) w =
        readE χ (KSfield J h.smooth.self_of_nhds e).val (χ p) w := by
  have hz₀ := χ.map_source hpχ
  obtain ⟨C, hC⟩ := hb.change h.near hp hχ.smoothChart hpχ
  have ht : Tendsto (fun q : ι × ℂ => (q.1, χ.symm q.2)) ((𝒰 : Filter ι) ×ˢ 𝓝 (χ p)) ((𝒰 : Filter ι) ×ˢ 𝓝 p) := by
    have := χ.continuousAt_symm hz₀
    rw [ContinuousAt, χ.left_inv hpχ] at this
    exact tendsto_id.prodMap this
  have htar : ∀ᶠ q : ι × ℂ in (𝒰 : Filter ι) ×ˢ 𝓝 (χ p), q.2 ∈ χ.target :=
    tendsto_snd.eventually (χ.open_target.mem_nhds hz₀)
  obtain ⟨u, hu, ⟨r, hr, hur⟩, heq⟩ := exists_velocity n (K := fun q : E × ℂ => readE χ (J q.1).J q.2) (z₀ := χ p)
    (contDiffAt_readE_family hχ h.smooth.self_of_nhds hz₀)
    (by
      filter_upwards [(continuousAt_snd (p := ((0 : E), χ p))).eventually (χ.open_target.mem_nhds hz₀)] with q hq
      exact (SmoothField.contDiffOn (A := (J q.1).J) (J q.1).smooth hχ.smoothChart).contDiffAt (χ.open_target.mem_nhds hq))
    (by
      filter_upwards [(continuousAt_snd (p := ((0 : E), χ p))).eventually (χ.open_target.mem_nhds hz₀)] with q hq a
      exact readE_sq hχ.smoothChart hq a)
    (by
      filter_upwards [χ.open_target.mem_nhds hz₀] with z hz
      change readE χ (J 0).J z = _
      rw [readE_j hχ hz]; ext1; simp [nodeBel_Jc_apply, mulI_apply])
    (f := fun i z => χ (A.lift i (χ.symm z))) h.hv h.hv' hε hε0 he (C := C)
    (by
      filter_upwards [ht.eventually hC, htar] with q a1 a2
      simp only [χ.right_inv a2] at a1; exact a1)
    (by
      filter_upwards [ht.eventually (h.near.eventually_intertwines hp),
        ht.eventually ((h.near.tendsto_lift hp).eventually (χ.open_source.mem_nhds hpχ)), htar] with q a1 a2 a3
      rw [h.hk, h.hk'] at a1
      exact a1.readC hχ.smoothChart hχ.smoothChart a3 a2)
  refine ⟨u, hu, ?_, fun w => by rw [heq, (h.fderiv_read hχ hz₀).2]⟩
  -- the convergence in the chart
  have hcu : ∀ᶠ z in 𝓝 (χ p), ContinuousAt u z :=
    (hu.eventually (by exact_mod_cast ENat.natCast_ne_coe_top (n + 1))).mono fun z hz => hz.continuousAt
  obtain ⟨r', hr', hcu'⟩ := Metric.eventually_nhds_iff_ball.1 hcu
  set r₀ := min r r' with hr₀
  have hcc := (hur.mono (ball_subset_ball (min_le_left r r'))).tendstoLocallyUniformlyOn isOpen_ball
    fun z hz => (hcu' z (ball_subset_ball (min_le_right r r') hz)).continuousWithinAt
  filter_upwards [χ.open_source.mem_nhds hpχ, (χ.continuousAt hpχ).eventually (ball_mem_nhds _ (lt_min hr hr'))]
    with y hy hyb
  have a1 : Tendsto (fun q : ι × ℂ => (ε q.1)⁻¹ • (χ (A.lift q.1 (χ.symm q.2)) - q.2)) ((𝒰 : Filter ι) ×ˢ 𝓝 (χ y))
      (𝓝 (u (χ y))) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨t, ht, h1⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 hcc (η / 2) (half_pos hη) (χ y) hyb
    rw [isOpen_ball.nhdsWithin_eq hyb] at ht
    have h2 := (hcu' _ (ball_subset_ball (min_le_right r r') hyb)).eventually (ball_mem_nhds _ (half_pos hη))
    refine eventually_prod_iff.2 ⟨_, h1, _, h2.and ht, fun a b hb => ?_⟩
    have h3 := a _ hb.2
    have h4 : dist _ _ < η / 2 := hb.1
    exact (dist_triangle_left _ _ (u b)).trans_lt ((add_lt_add h3 h4).trans_eq (add_halves η))
  have a2 : Tendsto (fun z : ι × X.S => (z.1, χ z.2)) ((𝒰 : Filter ι) ×ˢ 𝓝 y) ((𝒰 : Filter ι) ×ˢ 𝓝 (χ y)) :=
    tendsto_id.prodMap (χ.continuousAt hy)
  refine (a1.comp a2).congr' ?_
  filter_upwards [tendsto_snd.eventually (χ.open_source.mem_nhds hy)] with z hz
  simp only [comp_apply, χ.left_inv hz]

include h hε hε0 he in
/-- **The velocity** at a point which is not nodal is a tangent vector. -/
theorem exists_velocity_vector (hp : p ∉ nodalPts X) (hb : A.BoundAt J 𝒰 ε p) : ∃ u : E2,
    ∀ ψ : OpenPartialHomeomorph X.S ℂ, SmoothChart ψ → p ∈ ψ.source →
      Tendsto (fun z : ι × X.S => (ε z.1)⁻¹ • (ψ (A.lift z.1 z.2) - ψ z.2)) ((𝒰 : Filter ι) ×ˢ 𝓝 p) (𝓝 (dc ψ p u)) := by
  obtain ⟨χ, hχ, hpχ⟩ := exists_holChart X (J 0) p
  obtain ⟨u, -, h1, -⟩ := h.exists_local_velocity hε hε0 he 0 hp hb hχ hpχ
  have h2 := h1.self_of_nhds
  refine ⟨dci χ p (u (χ p)), fun ψ hψ hpψ => ?_⟩
  have h3 := (hχ.smoothChart.contDiffAt_change hψ hpχ hpψ).hasStrictFDerivAt (by simp)
  rw [(hχ.smoothChart.hasFDerivAt_change hψ hpχ hpψ).fderiv] at h3
  have h4 := tendsto_quot h3 ((χ.continuousAt hpχ).tendsto.comp (h.near.tendsto_lift hp))
    ((χ.continuousAt hpχ).tendsto.comp tendsto_snd) h2
  refine h4.congr' ?_
  filter_upwards [(h.near.tendsto_lift hp).eventually (χ.open_source.mem_nhds hpχ),
    tendsto_snd.eventually (χ.open_source.mem_nhds hpχ)] with z a1 a2
  simp only [comp_apply, χ.left_inv a1, χ.left_inv a2]

/-! ## 2. The velocity field -/

include h hε hε0 he in
/-- **The velocity field vanishes** if the family represents `H¹`: the difference quotients converge to a smooth
vector field `V`, zero on `Z`, with `∂̄V = ½ i DJ(0)e`; so `e = 0` and `V = 0`. -/
theorem velocity_eq_zero {Z : Set X.S} (hrep : Represents Z (ksHalf J h.smooth.self_of_nhds))
    (hb : ∀ p, p ∉ nodalPts X → A.BoundAt J 𝒰 ε p)
    (hdisc : ∀ x : nodalPts X, ∃ ρ > 0, ρ < 1 ∧ ∃ C, ∀ y ∈ 𝒟.disk x ρ, y ≠ x.1 → ∀ᶠ z : ι × X.S in (𝒰 : Filter ι) ×ˢ 𝓝 y,
      ‖𝒟.chart x (A.lift z.1 z.2) - 𝒟.chart x z.2‖ ≤ C * ε z.1 * ‖𝒟.chart x z.2‖)
    (hfix : ∀ z ∈ Z, z ∉ nodalPts X → ∀ᶠ n in 𝒰, A.lift n z = z) :
    e = 0 ∧ ∀ p, p ∉ nodalPts X → ∀ ψ : OpenPartialHomeomorph X.S ℂ, SmoothChart ψ → p ∈ ψ.source →
      Tendsto (fun z : ι × X.S => (ε z.1)⁻¹ • (ψ (A.lift z.1 z.2) - ψ z.2)) ((𝒰 : Filter ι) ×ˢ 𝓝 p) (𝓝 0) := by
  classical
  have hJ0 := h.smooth.self_of_nhds
  have hex : ∀ p, ∃ u : E2, (p ∈ nodalPts X → u = 0) ∧ (p ∉ nodalPts X →
      ∀ ψ : OpenPartialHomeomorph X.S ℂ, SmoothChart ψ → p ∈ ψ.source →
        Tendsto (fun z : ι × X.S => (ε z.1)⁻¹ • (ψ (A.lift z.1 z.2) - ψ z.2)) ((𝒰 : Filter ι) ×ˢ 𝓝 p)
          (𝓝 (dc ψ p u))) := fun p => by
    by_cases hp : p ∈ nodalPts X
    · exact ⟨0, fun _ => rfl, fun h => absurd hp h⟩
    · obtain ⟨u, hu⟩ := h.exists_velocity_vector hε hε0 he hp (hb p hp)
      exact ⟨u, fun h => absurd h hp, fun _ => hu⟩
  choose V hV0 hV using hex
  -- the field in a chart, near a point which is not nodal
  have hread : ∀ p, p ∉ nodalPts X → ∀ χ : OpenPartialHomeomorph X.S ℂ, HolChart (J 0) χ → p ∈ χ.source →
      ContDiffAt ℝ ∞ (readV χ V) (χ p) ∧ ∀ w, fderiv ℝ (readV χ V) (χ p) (Complex.I * w) -
        Complex.I * fderiv ℝ (readV χ V) (χ p) w = readE χ (KSfield J hJ0 e).val (χ p) w := by
    intro p hp χ hχ hpχ
    have key : ∀ n : ℕ, ContDiffAt ℝ (n + 1 : ℕ) (readV χ V) (χ p) ∧ ∀ w, fderiv ℝ (readV χ V) (χ p) (Complex.I * w) -
        Complex.I * fderiv ℝ (readV χ V) (χ p) w = readE χ (KSfield J hJ0 e).val (χ p) w := fun n => by
      obtain ⟨u, h1, h2, h3⟩ := h.exists_local_velocity hε hε0 he n hp (hb p hp) hχ hpχ
      have h4 : readV χ V =ᶠ[𝓝 (χ p)] u := by
        filter_upwards [SmoothChart.eventually_symm hpχ (h2.and (show ∀ᶠ y in 𝓝 p, y ∉ nodalPts X from
          (finite_nodalPts X).isClosed.isOpen_compl.mem_nhds hp))]
          with z ⟨a1, a2, a3⟩
        have a4 := hV _ a3 χ hχ.smoothChart (χ.map_target a1)
        rw [χ.right_inv a1] at a2
        exact tendsto_nhds_unique a4 a2
      exact ⟨h1.congr_of_eventuallyEq h4, by rw [h4.fderiv_eq]; exact h3⟩
    refine ⟨contDiffAt_infty.2 fun n => ((key n).1).of_le (by norm_cast; omega), (key 0).2⟩
  -- the derivative of the family vanishes in the discs
  have hKS : ∀ (x : nodalPts X) (y : X.S), y ∈ 𝒟.cdisk x 1 → (KSfield J hJ0 e).val y = 0 := fun x y hy => by
    have a1 := (SmoothFamilyAt.contDiffAt hJ0 y).hasStrictFDerivAt (by simp)
    have a2 := tendsto_quot a1 h.hv' h.hv he
    have a3 : ∀ i, (J (v' i)).J y = (J (v i)).J y := fun i => by
      have b1 := A.hk i x y hy
      have b2 := A.hk' i x y hy
      rw [h.hk] at b1; rw [h.hk'] at b2
      rw [b1, b2]
    simp only [a3, sub_self, smul_zero] at a2
    exact (tendsto_nhds_unique tendsto_const_nhds a2).symm
  have hholx : ∀ x : nodalPts X, HolChart (J 0) (𝒟.chart x) := fun x => by
    rw [h.base]; exact ⟨(𝒟.hol x).smooth, (𝒟.hol x).smooth_symm, (𝒟.hol x).holo⟩
  -- the field at a nodal point
  have hnode : ∀ x : nodalPts X, ContDiffAt ℝ ∞ (readV (𝒟.chart x) V) 0 ∧ ∀ w,
      fderiv ℝ (readV (𝒟.chart x) V) 0 (Complex.I * w) - Complex.I * fderiv ℝ (readV (𝒟.chart x) V) 0 w = 0 := by
    intro x
    obtain ⟨ρ, hρ, hρ1, C, hC⟩ := hdisc x
    have h0 : readV (𝒟.chart x) V 0 = 0 := by
      have : (𝒟.chart x).symm 0 = x.1 := pt_zero x
      rw [readV, this, hV0 _ x.2, map_zero]
    have hpt : ∀ w : ℂ, ‖w‖ < ρ → w ≠ 0 → 𝒟.pt x w ∈ 𝒟.disk x ρ ∧ 𝒟.pt x w ≠ x.1 ∧ 𝒟.pt x w ∉ nodalPts X :=
      fun w hw hw0 => by
        have hw1 := hw.trans hρ1
        have a1 : 𝒟.pt x w ≠ x.1 := fun hx => hw0 (by
          have := congrArg (𝒟.chart x) hx
          rwa [chart_pt hw1.le, 𝒟.zero] at this)
        exact ⟨pt_mem_disk hw1.le hw, a1, fun hn => a1 (congrArg Subtype.val
          (eq_of_nodal_mem (𝒟 := 𝒟) (y := ⟨_, hn⟩) (x := x) (pt_mem_cdisk hw1.le hw1.le)))⟩
    have hbd : ∀ w : ℂ, ‖w‖ < ρ → ‖readV (𝒟.chart x) V w‖ ≤ C * ‖w‖ := fun w hw => by
      by_cases hw0 : w = 0
      · rw [hw0, h0]; simp
      obtain ⟨a1, a2, a3⟩ := hpt w hw hw0
      have hw1 := (hw.trans hρ1).le
      have a4 := (hV _ a3 (𝒟.chart x) (hholx x).smoothChart a1.1).norm
      have a5 : Tendsto (fun z : ι × X.S => C * ‖𝒟.chart x z.2‖) ((𝒰 : Filter ι) ×ˢ 𝓝 (𝒟.pt x w)) (𝓝 (C * ‖w‖)) := by
        have := ((((𝒟.chart x).continuousAt a1.1).tendsto.comp (tendsto_snd (f := (𝒰 : Filter ι)))).norm).const_mul C
        rwa [chart_pt hw1] at this
      refine le_of_tendsto_of_tendsto a4 a5 ?_
      filter_upwards [hC _ a1 a2, tendsto_fst.eventually hε0] with z b1 b2
      rw [norm_smul, norm_inv, Real.norm_of_nonneg b2.le, inv_mul_le_iff₀ b2]
      exact b1.trans (le_of_eq (by ring))
    have hhol : ∀ w : ℂ, ‖w‖ < ρ → w ≠ 0 → DifferentiableAt ℂ (readV (𝒟.chart x) V) w := fun w hw hw0 => by
      obtain ⟨a1, a2, a3⟩ := hpt w hw hw0
      have hw1 := (hw.trans hρ1).le
      obtain ⟨b1, b2⟩ := hread _ a3 _ (hholx x) a1.1
      rw [chart_pt hw1] at b1 b2
      refine (hasDerivAt_of_comm (b1.differentiableAt (by simp)).hasFDerivAt
        (ContinuousLinearMap.ext fun u => ?_)).differentiableAt
      have b3 := b2 u
      have b4 : readE (𝒟.chart x) (KSfield J hJ0 e).val w = 0 := by
        rw [readE, show (𝒟.chart x).symm w = 𝒟.pt x w from rfl, hKS x _ (pt_mem_cdisk hw1 hw1)]
        simp
      rw [b4] at b3
      exact sub_eq_zero.1 b3
    have hct : ContinuousAt (readV (𝒟.chart x) V) 0 := by
      rw [ContinuousAt, h0]
      have a1 : Tendsto (fun w : ℂ => C * ‖w‖) (𝓝 0) (𝓝 0) := by
        have : Continuous fun w : ℂ => C * ‖w‖ := by fun_prop
        simpa using this.tendsto 0
      refine squeeze_zero_norm' ?_ a1
      filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with w hw using hbd w (mem_ball_zero_iff.1 hw)
    have han := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt (c := (0 : ℂ))
      (eventually_nhdsWithin_iff.2 (by
        filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with w hw hw0 using hhol w (mem_ball_zero_iff.1 hw) hw0)) hct
    refine ⟨(han.contDiffAt (n := ∞)).restrict_scalars ℝ, fun w => ?_⟩
    rw [(han.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    change fderiv ℂ (readV (𝒟.chart x) V) 0 (Complex.I * w) - Complex.I * fderiv ℂ (readV (𝒟.chart x) V) 0 w = 0
    rw [← smul_eq_mul, map_smul, smul_eq_mul, sub_self]
  -- the field and its equation
  have hall : ∀ x, ∃ χ : OpenPartialHomeomorph X.S ℂ, HolChart (J 0) χ ∧ x ∈ χ.source ∧
      ContDiffAt ℝ ∞ (readV χ V) (χ x) ∧ ∀ w, fderiv ℝ (readV χ V) (χ x) (Complex.I * w) -
        Complex.I * fderiv ℝ (readV χ V) (χ x) w = readE χ (KSfield J hJ0 e).val (χ x) w := fun x => by
    by_cases hx : x ∈ nodalPts X
    · have a0 : 𝒟.chart ⟨x, hx⟩ x = 0 := 𝒟.zero ⟨x, hx⟩
      have a1 : x ∈ (𝒟.chart ⟨x, hx⟩).source := 𝒟.mem ⟨x, hx⟩
      refine ⟨𝒟.chart ⟨x, hx⟩, hholx _, a1, by rw [a0]; exact (hnode ⟨x, hx⟩).1, fun w => ?_⟩
      rw [readE_apply a1, hKS ⟨x, hx⟩ x (self_mem_cdisk ⟨x, hx⟩ zero_le_one), a0, (hnode ⟨x, hx⟩).2 w]
      simp
    · obtain ⟨χ, hχ, hxχ⟩ := exists_holChart X (J 0) x
      exact ⟨χ, hχ, hxχ, hread x hx χ hχ hxχ⟩
  have hVs : SmoothVectorField V := smoothVectorField_of_read fun x => by
    obtain ⟨χ, h1, h2, h3, -⟩ := hall x
    exact ⟨χ, h1.smoothChart, h2, h3⟩
  have hVZ : V ∈ Gamma0 Z := ⟨hVs, fun z hz => by
    by_cases hn : z ∈ nodalPts X
    · exact hV0 z hn
    · obtain ⟨χ, hχ, hzχ⟩ := exists_holChart X (J 0) z
      have a1 := (hV z hn χ hχ.smoothChart hzχ).comp ((tendsto_id (x := (𝒰 : Filter ι))).prodMk
        (tendsto_const_nhds (x := z)))
      have a2 : Tendsto (fun _ : ι => (0 : ℂ)) 𝒰 (𝓝 (dc χ z (V z))) := a1.congr' (by
        filter_upwards [hfix z hz hn] with n hn'
        simp only [comp_apply, id, hn', sub_self, smul_zero])
      have a3 := tendsto_nhds_unique a2 tendsto_const_nhds
      have a4 := hχ.smoothChart.dci_dc hzχ (V z)
      rw [a3, map_zero] at a4; exact a4.symm⟩
  have hdb : IsDbar (J 0) V (ksHalf J hJ0 (-e)).val := isDbar_of_coeff hVs _ fun x => by
    obtain ⟨χ, h1, h2, -, h4⟩ := hall x
    refine ⟨χ, h1, h2, ?_⟩
    have a1 := h4 1
    rw [mul_one] at a1
    rw [coeff, readE_ksHalf h1 hJ0 _ (χ.map_source h2)]
    have a2 : readE χ (KSfield J hJ0 (-e)).val (χ x) 1 = -readE χ (KSfield J hJ0 e).val (χ x) 1 := by
      rw [readE_apply h2, readE_apply h2, KSfield_apply, KSfield_apply, map_neg]; simp
    change (1 / 2 : ℝ) • (_ + Complex.I * fderiv ℝ (readV χ V) (χ x) Complex.I) = -((2⁻¹ : ℝ) • (Complex.I * readE χ (KSfield J hJ0 (-e)).val (χ x) 1))
    rw [a2, ← a1, Complex.real_smul, Complex.real_smul]
    push_cast
    linear_combination ((1 / 2) * fderiv ℝ (readV χ V) (χ x) 1) * Complex.I_mul_I
  have he0 : e = 0 := neg_eq_zero.1 (hrep.inj _ ⟨V, hVZ, hdb⟩)
  refine ⟨he0, fun p hp ψ hψ hpψ => ?_⟩
  have hVV : V = 0 := hrep.ker V hVZ (by
    have : ksHalf J hJ0 (-e) = 0 := by rw [he0, neg_zero, map_zero]
    rw [this] at hdb; exact hdb)
  have := hV p hp ψ hψ hpψ
  rwa [hVV, Pi.zero_apply, map_zero] at this

end FamilyData

end IsoSeq

end GWMemoir.General
