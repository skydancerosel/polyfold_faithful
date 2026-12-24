import GWMemoir.General.OrientationContinuity
import GWMemoir.General.OrientationTangent

/-!
# The orientations of the constraints near a stable map

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), Definitions 3.1 and 3.6, Appendix 5.11.

Let `D` be good data at a stable map `α = (S, j, M, D, u)` with the stabilization `Σ`, and let
`w_p = exp_u(η)`, `p = (a, v, η)`.  The constraint `H_{u(z)} = T_{u(z)}M_{u(z)}`, `z ∈ Σ`, is mapped by the
derivative of `exp_{u(z)}` at `η(z)` to the tangent space of the submanifold `M_{u(z)}` at `w_p(z)`, and `w_p` is
transversal to it.  The complex structures of the constraints, chosen at the centre, therefore define the
orientations for which `H_{u(z)} ⊕ T_z S → T_{w_p(z)}Q`, `(h, x) ↦ T exp (h) + T_z w_p (x)`, preserves the
orientations, for all `p` near the centre.

* **`preservesRay_of_path`**: for a continuous path of isomorphisms and of complex structures the condition to
  preserve the orientations does not depend on the point of the path;
* `rd_expMap_smul`, **`rd_dAt_expMap_smul`**: in the chart `ψ_{u(z)}` the maps `exp_u(tη)` and their
  differentials at `z` are affine in `t`;
* `GoodData.constrMap`, `GoodData.injective_constrMap`: the map `(h, x) ↦ T exp (h) + T_z w_p (x)`;
* `GoodData.strAt_J_constr`: the structure `j(v)` is equal to `j` at the points of `Σ`;
* **`GoodData.exists_constraintFamily`**: the orientations of the constraints near the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real unitInterval
open Set Function Filter Module
open Polyfold

noncomputable section

namespace GWMemoir.General

open HolAtlas

/-! ## 1. Paths of isomorphisms and of complex structures -/

section Path

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']

private lemma eventually_preservesRay_iff_det {T : Type*} [TopologicalSpace T] {J : Module.End ℝ V}
    (hJ : J * J = -1) {J' : T → V' →L[ℝ] V'}
    (hJ' : ∀ t, ((J' t : V' →ₗ[ℝ] V') : Module.End ℝ V') * (J' t : V' →ₗ[ℝ] V') = -1)
    (hJc : Continuous J') (A : T → V ≃ₗ[ℝ] V') (t₀ : T) {g : V ≃ₗ[ℝ] V'} (hg : ∀ v, g (J v) = J' t₀ (g v)) :
    ∀ᶠ t in 𝓝 t₀, (PreservesRay hJ (hJ' t) (A t) ↔
      0 < LinearMap.det (((A t).trans g.symm : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V)) := by
  have hsq : ∀ t v, J' t (J' t v) = -v := fun t v => p1orc_J_J (hJ' t) v
  let M : T → V' →L[ℝ] V' := fun t => intertwiner (J' t₀) 1 (J' t)
  have hM : Continuous M := (continuous_intertwiner (J' t₀)).comp (continuous_const.prodMk hJc)
  have hd : Continuous fun t => (M t).det := ContinuousLinearMap.continuous_det.comp hM
  have h0 : (M t₀).det = 1 := by
    change (intertwiner (J' t₀) 1 (J' t₀)).det = 1
    rw [intertwiner_self]; exact LinearMap.det_id
  have h1 : ∀ᶠ t in 𝓝 t₀, 0 < (M t).det :=
    hd.continuousAt.eventually_const_lt (by change 0 < (M t₀).det; rw [h0]; exact one_pos)
  filter_upwards [h1] with t ht
  have ht' : LinearMap.det (M t : V' →ₗ[ℝ] V') ≠ 0 := ht.ne'
  let e : V' ≃ₗ[ℝ] V' := LinearMap.equivOfDetNeZero _ ht'
  have he : ∀ v, e v = M t v := fun v => rfl
  have hge : ∀ v, (g.trans e) (J v) = J' t ((g.trans e) v) := fun v => by
    change e (g (J v)) = J' t (e (g v))
    rw [hg, he, he]
    exact intertwiner_one (hsq t₀) (hsq t) (g v)
  rw [preservesRay_iff_det hge]
  have h2 : (((A t).trans g.symm : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) =
      ((g.symm : V' →ₗ[ℝ] V) ∘ₗ (e : V' →ₗ[ℝ] V') ∘ₗ (g.symm.symm : V →ₗ[ℝ] V')) *
        (((A t).trans (g.trans e).symm : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) := by
    refine LinearMap.ext fun v => ?_
    change g.symm (A t v) = g.symm (e (g ((g.trans e).symm (A t v))))
    exact congrArg g.symm ((g.trans e).apply_symm_apply (A t v)).symm
  rw [h2, map_mul, LinearMap.det_conj]
  exact (mul_pos_iff_of_pos_left ht).symm

/-- **The orientations along a path**: let `A_t : V → V'` be a continuous path of isomorphisms, and `J'_t` a
continuous path of complex structures of `V'`.  If `A_0` preserves the orientations, so does `A_1`. -/
theorem preservesRay_of_path {J : Module.End ℝ V} (hJ : J * J = -1) {J' : I → V' →L[ℝ] V'}
    (hJ' : ∀ t, ((J' t : V' →ₗ[ℝ] V') : Module.End ℝ V') * (J' t : V' →ₗ[ℝ] V') = -1) (hJc : Continuous J')
    (A : I → V ≃ₗ[ℝ] V') {A' : I → V →L[ℝ] V'} (hA : ∀ t v, A t v = A' t v) (hAc : Continuous A')
    (h0 : PreservesRay hJ (hJ' 0) (A 0)) : PreservesRay hJ (hJ' 1) (A 1) := by
  have h : IsLocallyConstant fun t => PreservesRay hJ (hJ' t) (A t) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
    obtain ⟨g, hg⟩ := exists_complexEquiv hJ (hJ' t₀) (A t₀).finrank_eq
    let G : V' →L[ℝ] V := LinearMap.toContinuousLinearMap (g.symm : V' →ₗ[ℝ] V)
    have e : ∀ t, LinearMap.det (((A t).trans g.symm : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) = (G ∘L A' t).det :=
      fun t => congrArg LinearMap.det (LinearMap.ext fun v => congrArg g.symm (hA t v))
    have hc : Continuous fun t => LinearMap.det (((A t).trans g.symm : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) := by
      simp only [e]
      exact ContinuousLinearMap.continuous_det.comp (continuous_const.clm_comp hAc)
    have hne : ∀ t, LinearMap.det (((A t).trans g.symm : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) ≠ 0 := fun t => by
      rw [← LinearEquiv.coe_det]; exact Units.ne_zero _
    have h1 := eventually_preservesRay_iff_det hJ hJ' hJc A t₀ hg
    have h2 : ∀ᶠ t in 𝓝 t₀, (0 < LinearMap.det (((A t).trans g.symm : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) ↔
        0 < LinearMap.det (((A t₀).trans g.symm : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V)) := by
      rcases lt_or_gt_of_ne (hne t₀) with h | h
      · filter_upwards [hc.continuousAt.eventually_lt_const h] with t ht
        exact ⟨fun h' => absurd h' ht.not_gt, fun h' => absurd h' h.not_gt⟩
      · filter_upwards [hc.continuousAt.eventually_const_lt h] with t ht
        exact ⟨fun _ => h, fun _ => ht⟩
    filter_upwards [h1, h2] with t a1 a2
    exact propext ((a1.trans a2).trans h1.self_of_nhds.symm)
  exact (h.apply_eq_of_preconnectedSpace 0 1).mp h0

end Path

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 2. The maps `exp_u(tη)` in a chart in which `exp` is the addition -/

section Chart

variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {η : Section E X} {L : LocalAddition E Q}
  {ψ : OpenPartialHomeomorph Q E} {z : X.S}

private lemma mdiffAt_of_injective {w : X.S → Q} (h : Injective (dAt w z : E2 →L[ℝ] E)) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) w z := by
  by_contra hn
  have h0 : (dAt w z : E2 →L[ℝ] E) = 0 := mfderiv_zero_of_not_mdifferentiableAt hn
  obtain ⟨x, hx⟩ := exists_ne (0 : E2)
  exact hx (h (by rw [h0]; rfl))

variable (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (honto : ψ.target = univ)
  (hL : ∀ x : TangentBundle 𝓘(ℝ, E) Q, x.proj ∈ ψ.source → ‖ψ x.proj‖ < 4 → L.ex x = chartAdd ψ x)

include honto hL in
/-- In the chart, `exp_u(η)` is `ψ(u) + Tψ η`. -/
lemma rd_expMap {y : X.S} (hy : u y ∈ ψ.source) (hy' : ‖ψ (u y)‖ < 4) (ζ : Section E X) :
    expMap L u ζ y ∈ ψ.source ∧ ψ (expMap L u ζ y) = ψ (u y) + rd ψ (u y) (ζ y) := by
  have h1 : expMap L u ζ y = ψ.symm (ψ (u y) + rd ψ (u y) (ζ y)) := hL (vecAt u ζ y) hy hy'
  have ht : ψ (u y) + rd ψ (u y) (ζ y) ∈ ψ.target := by rw [honto]; trivial
  rw [h1]
  exact ⟨ψ.map_target ht, ψ.right_inv ht⟩

include hψ honto hL in
/-- **`Tψ ∘ d(exp_{u(z)})(η(z)) = Tψ(u(z))`.** -/
lemma rd_dex {y : X.S} (hy : u y ∈ ψ.source) (hy' : ‖ψ (u y)‖ < 4) (ζ : Section E X) (h : E) :
    rd ψ (expMap L u ζ y) (L.dex (u y) (ζ y) h) = rd ψ (u y) h := by
  have h1 := dex_of_chartAdd L hψ honto (p := u y) (v := (ζ y : E)) (Eventually.of_forall fun w => hL ⟨u y, w⟩ hy hy')
  rw [h1]
  exact rd_rdInv hψ (rd_expMap honto hL hy hy' ζ).1 _

variable (hz : u z ∈ ψ.source) (hz' : ‖ψ (u z)‖ < 4) (hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u z)
  (h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (expMap L u η) z)

include hψ honto hL hz hz' hu h1 in
/-- **In the chart the differential of `exp_u(tη)` at `z` is affine in `t`.** -/
theorem rd_dAt_expMap_smul (t : ℝ)
    (ht : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (expMap L u (t • η)) z) (x : E2) :
    rd ψ (expMap L u (t • η) z) ((dAt (expMap L u (t • η)) z : E2 →L[ℝ] E) x) =
      ((1 - t) • (dAt (fun y => ψ (u y)) z : E2 →L[ℝ] E) +
        t • (dAt (fun y => ψ (expMap L u η y)) z : E2 →L[ℝ] E)) x := by
  have hs := isSmoothChart_of_mem_maximalAtlas hψ
  have a1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y => ψ (u y)) z := (hs.mdiff hz).comp z hu
  have a2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y => ψ (expMap L u η y)) z :=
    (hs.mdiff (rd_expMap honto hL hz hz' η).1).comp z h1
  have hev : (fun y => ψ (expMap L u (t • η) y)) =ᶠ[𝓝 z]
      fun y => (1 - t) • ψ (u y) + t • ψ (expMap L u η y) := by
    have c1 : ∀ᶠ y in 𝓝 z, u y ∈ ψ.source := hu.continuousAt.eventually_mem (ψ.open_source.mem_nhds hz)
    have c2 : ∀ᶠ y in 𝓝 z, ‖ψ (u y)‖ < 4 := a1.continuousAt.norm.eventually_lt_const hz'
    filter_upwards [c1, c2] with y b1 b2
    rw [(rd_expMap honto hL b1 b2 (t • η)).2, (rd_expMap honto hL b1 b2 η).2]
    have : rd ψ (u y) ((t • η) y) = t • rd ψ (u y) (η y) := map_smul (rd ψ (u y)) t (η y)
    rw [this]; module
  have e1 : (dAt (fun y => ψ (expMap L u (t • η) y)) z : E2 →L[ℝ] E) =
      (rd ψ (expMap L u (t • η) z)).comp (dAt (expMap L u (t • η)) z) :=
    dAt_comp (hs.mdiff (rd_expMap honto hL hz hz' _).1) ht
  have e2 : (dAt (fun y => (1 - t) • ψ (u y) + t • ψ (expMap L u η y)) z : E2 →L[ℝ] E) =
      (1 - t) • (dAt (fun y => ψ (u y)) z : E2 →L[ℝ] E) + t • (dAt (fun y => ψ (expMap L u η y)) z : E2 →L[ℝ] E) :=
    ((a1.hasMFDerivAt.const_smul (1 - t)).add (a2.hasMFDerivAt.const_smul t)).mfderiv
  rw [← e2, ← dAt_congr hev, e1]; rfl

end Chart

/-! ## 3. The orientations of the constraints -/

namespace GoodData

variable {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} (D : GoodData α)

/-- The map `(h, x) ↦ T(exp_{u(z)})(η(z)) h + T_z w x`, `w = exp_u(η)`, on `H_{u(z)} ⊕ T_z S`. -/
def constrMap (ζ : Section E α.dom) (i : Fin D.constr.ns) : (↥(D.constr.H i) × E2) →ₗ[ℝ] E :=
  ((D.L.dex (α.u (D.constr.pt i)) (ζ (D.constr.pt i)) : E →ₗ[ℝ] E) ∘ₗ (D.constr.H i).subtype).coprod
    ((dAt (expMap D.L α.u ζ) (D.constr.pt i) : E2 →L[ℝ] E) : E2 →ₗ[ℝ] E)

lemma constrMap_apply (ζ : Section E α.dom) (i : Fin D.constr.ns) (h : ↥(D.constr.H i)) (x : E2) :
    D.constrMap ζ i (h, x) = D.L.dex (α.u (D.constr.pt i)) (ζ (D.constr.pt i)) (h : E) +
      (dAt (expMap D.L α.u ζ) (D.constr.pt i) : E2 →L[ℝ] E) x := by
  simp [constrMap]

/-- The chart `ψ_{u(z)}` at the points of `Σ`. -/
private lemma chart_facts (i : Fin D.constr.ns) :
    (D.T.chart (α.u (D.constr.pt i)) ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) ∧
    (D.T.chart (α.u (D.constr.pt i))).target = univ ∧
    (∀ x : TangentBundle 𝓘(ℝ, E) Q, x.proj ∈ (D.T.chart (α.u (D.constr.pt i))).source →
      ‖D.T.chart (α.u (D.constr.pt i)) x.proj‖ < 4 → D.L.ex x = chartAdd (D.T.chart (α.u (D.constr.pt i))) x) ∧
    α.u (D.constr.pt i) ∈ (D.T.chart (α.u (D.constr.pt i))).source ∧
    ‖D.T.chart (α.u (D.constr.pt i)) (α.u (D.constr.pt i))‖ < 4 := by
  have hm := TargetCharts.value_mem (D.constr_pt_mem i)
  have hs := D.T.smooth _ hm
  refine ⟨OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ hs.smooth hs.smooth_symm, D.T.target_univ _ hm,
    D.ex_eq _ hm, D.T.mem_source _ hm, ?_⟩
  rw [D.T.center _ hm, norm_zero]; norm_num

/-- **The transversality**: the map `(h, x) ↦ T exp (h) + T_z w (x)` is injective if `w = exp_u(η)` is transversal to
the submanifolds `M_{u(z)}` in the sense of Definition 3.6. -/
theorem injective_constrMap {ζ : Section E α.dom} {i : Fin D.constr.ns} {r : ℝ} (hr : 0 ≤ r)
    (hs : IsSliceDisc D.T (D.κ (D.constr.pt i)) (D.constr.pt i) (expMap D.L α.u ζ) r) :
    Injective (D.constrMap ζ i) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := D.chart_facts i
  have hz := D.constr_pt_mem i
  have hzd : D.constr.pt i ∈ chartDisc (D.κ (D.constr.pt i)) r :=
    ⟨0, Metric.mem_closedBall_self hr, by
      rw [← D.κ_zero _ hz]; exact (D.κ _).left_inv (D.κ_mem _ hz)⟩
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨h, x⟩ := v
  rw [constrMap_apply] at hv
  have hd := rd_dex c1 c2 c3 c4 c5 ζ (h : E)
  have h1 : D.L.dex (α.u (D.constr.pt i)) (ζ (D.constr.pt i)) (h : E) ∈
      D.T.tangent (α.u (D.constr.pt i)) (expMap D.L α.u ζ (D.constr.pt i)) := by
    have h2 : rd (D.T.chart (α.u (D.constr.pt i))) (α.u (D.constr.pt i)) (h : E) ∈
      D.T.subspace (α.u (D.constr.pt i)) := h.2
    exact (hd ▸ h2 : rd (D.T.chart (α.u (D.constr.pt i))) (expMap D.L α.u ζ (D.constr.pt i))
      (D.L.dex (α.u (D.constr.pt i)) (ζ (D.constr.pt i)) (h : E)) ∈ D.T.subspace (α.u (D.constr.pt i)))
  have h3 : (dAt (expMap D.L α.u ζ) (D.constr.pt i) : E2 →L[ℝ] E) x = 0 := by
    refine Submodule.disjoint_def.1 (hs.transversal _ hzd).disjoint _ ⟨x, rfl⟩ ?_
    change (dAt (expMap D.L α.u ζ) (D.constr.pt i) : E2 →L[ℝ] E) x ∈ _
    rw [eq_neg_of_add_eq_zero_right hv]
    exact Submodule.neg_mem _ h1
  have hx : x = 0 := hs.immersion _ hzd (by rw [h3, map_zero])
  rw [h3, add_zero] at hv
  rw [hv, map_zero] at hd
  have hh : (h : E) = 0 := rd_injective c1 c4 (by rw [← hd, map_zero])
  exact Prod.ext (Subtype.ext hh) hx

/-- `j(v)` is equal to `j` at the points of `Σ`. -/
lemma strAt_J_constr {p : D.ParSp 0} (hp : p ∈ D.fillDom) (i : Fin D.constr.ns) :
    (D.strAt p).J (D.constr.pt i) = α.dom.j.J (D.constr.pt i) := by
  obtain ⟨U, -, h1, h2⟩ := D.family.𝔡.constant
  exact h2 _ (D.v_mem_of_fillDom hp) _ (h1 (Or.inl (mem_iUnion.2 ⟨(), Or.inr (D.constr_pt_mem i)⟩)))

/-- The points of the family with `tη ∈ U` for `t ∈ [0, 1]` contain a neighbourhood of the centre. -/
lemma exists_open_segment : ∃ S : Set (D.ParSp 0), IsOpen S ∧ 0 ∈ S ∧ S ⊆ D.fillDom ∧
    ∀ p ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, t • D.incE p.2.2 ∈ D.U := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 D.isOpen_U 0 D.zero_mem_U
  have hc : Continuous fun p : D.ParSp 0 => D.incE p.2.2 :=
    D.incE.continuous.comp (continuous_snd.comp continuous_snd)
  refine ⟨D.fillDom ∩ (fun p : D.ParSp 0 => D.incE p.2.2) ⁻¹' Metric.ball 0 ε,
    D.isOpen_fillDom.inter (Metric.isOpen_ball.preimage hc), ⟨D.zero_mem_fillDom, ?_⟩, inter_subset_left,
    fun p hp t ht => hb ?_⟩
  · change D.incE 0 ∈ Metric.ball 0 ε
    rw [map_zero]; exact Metric.mem_ball_self hε
  · have h1 : ‖D.incE p.2.2‖ < ε := mem_ball_zero_iff.1 hp.2
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt h1

/-- **The orientations of the constraints near the centre.**  For a tame almost complex structure `J` the
constraints `H_{u(z)}`, `z ∈ Σ`, have complex structures for which the isomorphisms
`H_{u(z)} ⊕ T_z S → T_{w_p(z)}Q`, `(h, x) ↦ T(exp_{u(z)})(η(z)) h + T_z w_p x`, `w_p = exp_u(η)`, preserve the
orientations given by `j(v)` and `J`, for all points `p = (a, v, η)` in a neighbourhood of the centre. -/
theorem exists_constraintFamily {J : AlmostComplexStructure E Q} (hJ : IsTame om J) :
    ∃ (JH : ∀ i : Fin D.constr.ns, Module.End ℝ ↥(D.constr.H i)) (hH : ∀ i, JH i * JH i = -1)
      (S : Set (D.ParSp 0)), IsOpen S ∧ 0 ∈ S ∧ S ⊆ D.fillDom ∧ ∀ p ∈ S, ∀ i,
        ∃ N : (↥(D.constr.H i) × E2) ≃ₗ[ℝ] E,
          (∀ h x, N (h, x) = D.L.dex (α.u (D.constr.pt i)) (D.secOf p (D.constr.pt i)) (h : E) +
            (dAt (expMap D.L α.u (D.secOf p)) (D.constr.pt i) : E2 →L[ℝ] E) x) ∧
          PreservesRay (prodJ_sq (hH i) (almostComplex_sq (D.strAt p) (D.constr.pt i)))
            (almostComplex_sq J (expMap D.L α.u (D.secOf p) (D.constr.pt i))) N := by
  choose N₀ hN₀ JH hH hray using fun i => D.exists_constraintStructures hJ i
  obtain ⟨S, hSo, hS0, hSd, hSU⟩ := D.exists_open_segment
  refine ⟨JH, hH, S, hSo, hS0, hSd, fun p hp i => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5⟩ := D.chart_facts i
  set z := D.constr.pt i with hzdef
  have hz : z ∈ D.stabSet := D.constr_pt_mem i
  set ψ := D.T.chart (α.u z) with hψdef
  set η : Section E α.dom := D.secOf p with hη
  have hr : 0 ≤ D.r := (D.r'_pos.trans D.r'_lt).le
  have hzd : z ∈ chartDisc (D.κ z) D.r :=
    ⟨0, Metric.mem_closedBall_self hr, by
      rw [← D.κ_zero _ hz]; exact (D.κ _).left_inv (D.κ_mem _ hz)⟩
  -- the maps `exp_u(tη)` are transversal to the submanifold
  have hdisc : ∀ t : I, IsSliceDisc D.T (D.κ z) z (expMap D.L α.u ((t : ℝ) • η)) D.r := fun t => by
    have h1 := (D.slice_U _ (hSU p hp t t.2) z hz).1
    rwa [map_smul] at h1
  have hη1 : ((1 : I) : ℝ) • η = η := one_smul ℝ η
  have hinj : ∀ t : I, Injective (D.constrMap ((t : ℝ) • η) i) := fun t => D.injective_constrMap hr (hdisc t)
  have hm : ∀ t : I, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (expMap D.L α.u ((t : ℝ) • η)) z := fun t =>
    mdiffAt_of_injective ((hdisc t).immersion z hzd)
  have hm1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (expMap D.L α.u η) z := by
    have := hm 1; rwa [hη1] at this
  have hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) α.u z := mdiffAt_of_injective (D.stab.symplectic z hz).1
  -- the isomorphisms, and their readings in the chart
  let N : I → (↥(D.constr.H i) × E2) ≃ₗ[ℝ] E := fun t =>
    LinearMap.linearEquivOfInjective (D.constrMap ((t : ℝ) • η) i) (hinj t) (N₀ i).finrank_eq
  have hN : ∀ t v, N t v = D.constrMap ((t : ℝ) • η) i v := fun t v => rfl
  let R : ∀ q : Q, q ∈ ψ.source → E ≃ₗ[ℝ] E := fun q hq =>
    { (rd ψ q : E →ₗ[ℝ] E) with
      invFun := rdInv ψ q
      left_inv := rdInv_rd c1 hq
      right_inv := rd_rdInv c1 hq }
  have hR : ∀ q hq v, R q hq v = rd ψ q v := fun q hq v => rfl
  have hsrc : ∀ t : I, expMap D.L α.u ((t : ℝ) • η) z ∈ ψ.source := fun t => (rd_expMap c2 c3 c4 c5 _).1
  have hval : ∀ t : I, ψ (expMap D.L α.u ((t : ℝ) • η) z) = ψ (α.u z) + (t : ℝ) • rd ψ (α.u z) (η z) := fun t => by
    rw [(rd_expMap c2 c3 c4 c5 _).2]
    exact congrArg (ψ (α.u z) + ·) (map_smul (rd ψ (α.u z)) (t : ℝ) (η z))
  have hRJ : ∀ q (hq : q ∈ ψ.source) v, R q hq (J.J q v) = readJ J ψ (ψ q) (R q hq v) := fun q hq v => by
    change rd ψ q (J.J q v) = readJ J ψ (ψ q) (rd ψ q v)
    rw [readJ_apply hq]
    exact congrArg (fun w => rd ψ q (J.J q w)) (rdInv_rd c1 hq v).symm
  have hsqR : ∀ q, q ∈ ψ.source → ((readJ J ψ (ψ q) : E →ₗ[ℝ] E) : Module.End ℝ E) *
      (readJ J ψ (ψ q) : E →ₗ[ℝ] E) = -1 := fun q hq => LinearMap.ext fun v => readJ_readJ J c1 hq v
  have hRp : ∀ q (hq : q ∈ ψ.source), PreservesRay (almostComplex_sq J q) (hsqR q hq) (R q hq) := fun q hq =>
    PreservesRay.of_linear _ _ _ (hRJ q hq)
  -- the path
  let a : E2 →L[ℝ] E := dAt (fun y => ψ (α.u y)) z
  let b : E2 →L[ℝ] E := dAt (fun y => ψ (expMap D.L α.u η y)) z
  let B : I → (↥(D.constr.H i) × E2) →L[ℝ] E := fun t =>
    ((rd ψ (α.u z)).comp (D.constr.H i).subtypeL).coprod ((1 - (t : ℝ)) • a + (t : ℝ) • b)
  let J' : I → E →L[ℝ] E := fun t => readJ J ψ (ψ (α.u z) + (t : ℝ) • rd ψ (α.u z) (η z))
  have hJ' : ∀ t, ((J' t : E →ₗ[ℝ] E) : Module.End ℝ E) * (J' t : E →ₗ[ℝ] E) = -1 := fun t => by
    have := hsqR _ (hsrc t)
    rwa [hval] at this
  have hJc : Continuous J' := by
    have h1 : Continuous (readJ J ψ) := continuous_iff_continuousAt.2 fun x =>
      (contDiffAt_readJ J c1 (by rw [c2]; trivial)).continuousAt
    exact h1.comp (continuous_const.add (continuous_subtype_val.smul continuous_const))
  let A : I → (↥(D.constr.H i) × E2) ≃ₗ[ℝ] E := fun t => (N t).trans (R _ (hsrc t))
  have hAB : ∀ t v, A t v = B t v := fun t v => by
    obtain ⟨h, x⟩ := v
    change rd ψ _ (N t (h, x)) = _
    rw [hN, constrMap_apply, map_add]
    have e1 := rd_dex c1 c2 c3 c4 c5 ((t : ℝ) • η) (h : E)
    have e2 := rd_dAt_expMap_smul c1 c2 c3 c4 c5 hu hm1 (t : ℝ) (hm t) x
    refine (congrArg₂ (· + ·) e1 e2).trans ?_
    simp [B, a, b]
  have hBc : Continuous B := by
    have h1 : Continuous fun t : I => (1 - (t : ℝ)) • a + (t : ℝ) • b :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    exact (ContinuousLinearMap.coprodEquivL (S := ℝ)).continuous.comp (continuous_const.prodMk h1)
  -- the centre
  have hstart : PreservesRay (prodJ_sq (hH i) (almostComplex_sq α.dom.j z)) (hJ' 0) (A 0) := by
    have h1 := (hray i).trans (hRp (α.u z) c4)
    have e : A 0 = (N₀ i).trans (R (α.u z) c4) := LinearEquiv.ext fun v => by
      obtain ⟨h, x⟩ := v
      rw [hAB]
      change _ = rd ψ (α.u z) (N₀ i (h, x))
      rw [hN₀, map_add]
      have e2 : a = (rd ψ (α.u z)).comp (dAt α.u z) :=
        dAt_comp ((isSmoothChart_of_mem_maximalAtlas c1).mdiff c4) hu
      simp [B, e2]
      rfl
    rw [e]
    have e3 : readJ J ψ (ψ (α.u z)) = J' 0 := by simp [J']
    simp only [← e3]
    exact h1
  have hend := preservesRay_of_path _ hJ' hJc A hAB hBc hstart
  -- the end of the path
  have h2 : PreservesRay (prodJ_sq (hH i) (almostComplex_sq α.dom.j z))
      (almostComplex_sq J (expMap D.L α.u (((1 : I) : ℝ) • η) z)) (N 1) := by
    have e3 : readJ J ψ (ψ (expMap D.L α.u (((1 : I) : ℝ) • η) z)) = J' 1 :=
      congrArg (readJ J ψ) (hval 1)
    have h3 := hRp _ (hsrc 1)
    simp only [e3] at h3
    have h4 := hend.trans h3.symm
    have e4 : (A 1).trans (R _ (hsrc 1)).symm = N 1 := LinearEquiv.ext fun v =>
      (R _ (hsrc 1)).symm_apply_apply (N 1 v)
    rwa [e4] at h4
  have e5 : (D.strAt p).J z = α.dom.j.J z := D.strAt_J_constr (hSd hp) i
  simp only [hη1] at h2
  refine ⟨N 1, fun h x => ?_, ?_⟩
  · rw [hN, constrMap_apply, hη1]
  · simp only [e5]; exact h2

end GoodData

end GWMemoir.General
