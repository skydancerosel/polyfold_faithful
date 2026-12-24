import SFT.Building.AreaTarget
import SFT.Building.Building
import SFT.Building.Collapse
import SFT.Building.OrbitsCountable

/-!
# The area is invariant under homotopies, and vanishes for trivial cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §3.1: "the integral `∫_C u*ω` depends only on the homotopy class
of `u`", for maps which at the punctures are asymptotic to periodic orbits. `ω` is the closed form of a stable Hamiltonian structure
on a compact manifold `Q`.

* `IsEndMap H X k P N u`: `u` is `C¹` off the finite sets `P`, `N`, of class `(k, d)`, `d > 0`, at the points of `N`, and asymptotic
  to periodic orbits at the points of `P`. The map `u` of a building is of this type: `BuildingData.IsBuilding.isEndMap`.
* `OrbitEnd H h z`: the maps `h t` accumulate at the puncture `z` on a periodic orbit only, uniformly in the parameter `t`. The
  uniform convergence to parametrizations of an orbit, as in the definition of a trivial cylinder, is a special case.
* **`integral_eq_of_orbit_homotopy`**: `∫_C u₀*ω = ∫_C u₁*ω` for an open and closed set `C` and a continuous homotopy over
  `C ∖ P` with `OrbitEnd` at the punctures. The orbit of the homotopy may a priori be different from those of `u₀`, `u₁`.
* **`integral_eq_zero_of_orbit_homotopy`**: `∫_C u*ω = 0` if the homotopy ends at a map with values in a periodic orbit.
* **`BuildingData.area_eq_zero_of_isTrivialCyl`**, `IsBuilding.area_eq_zero_of_isTrivialCyl`: `A(C) = 0` for trivial cylinders.

These four results are for compact Hausdorff `Q` (without boundary), which is the case of the Lectures. Compactness is used only for a
proper embedding of `Q` into a Euclidean space; the reduction `exists_reduction` holds for every properly embedded `Q`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q]
  [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {X : NodedSurface} {k : ℕ}

/-! ## 1. Periodic orbits are equal or disjoint -/

theorem range_eq_of_solvesReeb [T2Space Q] {γ γ' : S¹ → Q} {τ τ' : ℝ} (hτ : 0 < τ) (hτ' : 0 < τ') (h : SolvesReeb H γ τ)
    (h' : SolvesReeb H γ' τ') {s s' : S¹} (hs : γ s = γ' s') : range γ ⊆ range γ' := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective s'
  rintro _ ⟨t, rfl⟩
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hX := H.isSmoothField_reeb
  have h1 := fl_curve hX (h.curve hτ) (τ * a) (τ * c - τ * a)
  have h2 := fl_curve hX (h'.curve hτ') (τ' * b) (τ * c - τ * a)
  rw [add_sub_cancel, mul_div_cancel_left₀ _ hτ.ne', mul_div_cancel_left₀ _ hτ.ne'] at h1
  rw [mul_div_cancel_left₀ _ hτ'.ne'] at h2
  have hs' : γ (a : S¹) = γ' (b : S¹) := hs
  rw [hs', h2] at h1
  exact ⟨_, h1⟩

/-- A loop which parametrizes a periodic orbit of the Reeb vector field. -/
def IsReebLoop (H : StableHamiltonian E Q n) (γ : EmbeddedLoop E Q) : Prop := ∃ τ : ℝ, 0 < τ ∧ SolvesReeb H γ.1 τ

theorem IsReebOrbit.isReebLoop {R : PeriodicOrbit E Q} (h : IsReebOrbit H R) {γ : EmbeddedLoop E Q} (hγ : γ ∈ R.reps) :
    IsReebLoop H γ := ⟨_, R.minPeriod_pos, h γ hγ⟩

theorem loopsApart_of_isReebLoop [T2Space Q] {Γ : Set (EmbeddedLoop E Q)} (h : ∀ γ ∈ Γ, IsReebLoop H γ) : LoopsApart E Γ := by
  intro γ hγ γ' hγ'
  obtain ⟨τ, hτ, a1⟩ := h γ hγ
  obtain ⟨τ', hτ', a2⟩ := h γ' hγ'
  by_cases hd : Disjoint (range γ.1) (range γ'.1)
  · exact Or.inr hd
  · obtain ⟨_, ⟨s, rfl⟩, ⟨s', hs⟩⟩ := not_disjoint_iff.1 hd
    exact Or.inl ((range_eq_of_solvesReeb hτ hτ' a1 a2 hs.symm).antisymm (range_eq_of_solvesReeb hτ' hτ a2 a1 hs))

/-! ## 2. Ends -/

section Polar

variable [T2Space Q] [Nonempty X.S] {δ : ℝ} {u : X.S → Q} {x : X.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {e : Q → V} {K : Set Q}

omit [T2Space Q] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [Nonempty X.S] [IsManifold 𝓘(ℝ, E) ∞ Q] [ChartedSpace E Q] in
theorem eventually_image_mem (he : Continuous e) (hK : ∀ U, IsOpen U → K ⊆ U → ∀ᶠ y in 𝓝[≠] x, u y ∈ U) (U : Set V)
    (hU : IsOpen U) (hKU : e '' K ⊆ U) : ∀ᶠ y in 𝓝[≠] x, e (u y) ∈ U :=
  hK _ (hU.preimage he) fun q hq => hKU ⟨q, hq, rfl⟩

omit [Nonempty X.S] in
/-- `u` accumulates at a puncture on the periodic orbit only. -/
theorem eventually_mem_of_hasEnd {ε : ℝ} {R : PeriodicOrbit E Q} {a : X.S → ℝ} (hε : IsEndSign ε) (hk : 3 ≤ k) (hδ : 0 < δ)
    (ha : ∀ᶠ y in 𝓝[≠] x, ContinuousAt a y) (hu : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y)
    (h : X.HasEnd k δ ε R a u x) : ∃ γ ∈ R.reps, ∀ U, IsOpen U → range γ.1 ⊆ U → ∀ᶠ y in 𝓝[≠] x, u y ∈ U := by
  have : Nonempty X.S := ⟨x⟩
  obtain ⟨φ, hφ, c, γ, hγ, hr⟩ := h.exists_rep hε hδ.le ha (hu.mono fun y hy => hy.continuousAt)
  refine ⟨γ, hγ, fun U hU hγU => ?_⟩
  obtain ⟨s, hs⟩ := hr.eventually_mem hk (W := fun _ => U) (hU.preimage continuous_snd) (fun _ => rfl) fun t => hγU ⟨_, rfl⟩
  have h1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), u (φ.symm w) ∈ U := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ)
      (Real.exp_pos (-2 * Real.pi * s)))] with w hw hwr
    rw [mem_ball_zero_iff] at hwr
    have := hs _ (areaPPre_fst_gt hw hwr).le
    rwa [NodedSurface.polar, expPolar_areaPPre hw] at this
  have hφt : Tendsto φ (𝓝[≠] x) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (φ.continuousAt hφ.1).tendsto
      rw [hφ.2.1] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (φ.open_source.mem_nhds hφ.1)] with y hy hys h0
      exact hy (φ.injOn hys hφ.1 (h0.trans hφ.2.1.symm))
  filter_upwards [hφt.eventually h1, nhdsWithin_le_nhds (φ.open_source.mem_nhds hφ.1)] with y h2 h3
  have h4 : u (φ.symm (φ y)) ∈ U := h2
  exact (φ.left_inv h3) ▸ h4

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] in
/-- **The end at a puncture**, read in `V`. -/
theorem polarEnd_of_hasEnd {ε : ℝ} {R : PeriodicOrbit E Q} {a : X.S → ℝ} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e)
    (hε : IsEndSign ε) (hk : 3 ≤ k) (hδ : 0 < δ)
    (ha : ∀ᶠ y in 𝓝[≠] x, ContinuousAt a y) (hu : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y)
    (h : X.HasEnd k δ ε R a u x) (hK : ∀ U, IsOpen U → K ⊆ U → ∀ᶠ y in 𝓝[≠] x, u y ∈ U) :
    PolarEnd X.conn (fun y => e (u y)) (e '' K) x := by
  obtain ⟨φ, hφ, c, γ, hγ, hr⟩ := h.exists_rep hε hδ.le ha (hu.mono fun y hy => hy.continuousAt)
  refine ⟨φ, hφ.holChart, hφ.1, hφ.2.1, hu.mono fun y hy => ((he.of_le (by simp)) _).comp y hy,
    eventually_image_mem he.continuous hK, polBd_of_clm fun ℓ => ?_⟩
  have hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun q => ℓ (e q) := ℓ.contDiff.contMDiff.comp he
  have hg : ContDiff ℝ ∞ fun t : ℝ => ℓ (e (γ.1 ((ε * R.k * t : ℝ) : AddCircle (1 : ℝ)))) := NodedSurface.contDiff_loop γ _ hf'
  have hper : Function.Periodic (deriv fun t : ℝ => ℓ (e (γ.1 ((ε * R.k * t : ℝ) : AddCircle (1 : ℝ))))) 1 := by
    intro t
    rw [← deriv_comp_add_const]
    congr 1
    funext t
    rw [hε.coe_add_one]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hg.continuous_deriv (by simp)).continuousOn
  refine polBd_of_end hk hδ (hφ.contDiffAt_read hu hf') (hg.of_le (by simp)) (M := M) (fun t => ?_) (hr.u_cls _ hf')
  obtain ⟨t', ht', he⟩ := hper.exists_mem_Ico₀ one_pos t
  rw [he]
  exact hM t' ⟨ht'.1, ht'.2.le⟩

omit [FiniteDimensional ℝ V] [T2Space Q] in
/-- **The end at a point where `u` is of class `(k, δ)`**, read in `V`. -/
theorem polarEnd_of_class (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e) (hk : 3 ≤ k) (hδ : 0 < δ) (hu0 : ContinuousAt u x)
    (hu : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y) (h : X.IsClassNear (F := E) k δ u x) (hK : u x ∈ K) :
    PolarEnd X.conn (fun y => e (u y)) (e '' K) x := by
  obtain ⟨φ, s₀, ⟨hφ, hs₀⟩, h1, h2⟩ := h
  set q := u x with hq
  set ψ := extChartAt 𝓘(ℝ, E) q with hψ
  have hut : Tendsto (fun w => u (φ.symm w)) (𝓝[≠] 0) (𝓝 q) :=
    hu0.tendsto.comp (hφ.tendsto_symm.mono_right nhdsWithin_le_nhds)
  have h0t : (0 : ℂ) ∈ φ.target := by rw [← hφ.2.1]; exact φ.map_source hφ.1
  have hsrc : ∀ᶠ w in 𝓝[≠] (0 : ℂ), u (φ.symm w) ∈ ψ.source := hut.eventually (extChartAt_source_mem_nhds q)
  have hv1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContDiffAt ℝ 1 (fun w => ψ (u (φ.symm w))) w := by
    filter_upwards [hφ.tendsto_symm.eventually hu, nhdsWithin_le_nhds (φ.open_target.mem_nhds h0t), hsrc]
      with w h3 h4 h5
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := ψ) (f := fun w => u (φ.symm w)) w
      (contMDiffAt_extChartAt' (n := 1) ((extChartAt_source 𝓘(ℝ, E) q) ▸ h5))
      (h3.comp w ((hφ.holChart.smooth_symm w h4).of_le (by simp))))
  have hv : PolBd fun w => ψ (u (φ.symm w)) := by
    refine polBd_of_clm fun ℓ => ?_
    have h3 : PolBd fun w => ℓ (ψ (u (φ.symm w)) - ψ q) := by
      refine polBd_of_end hk hδ (g := fun _ => 0) (M := 0) (hv1.mono fun w hw => ?_) contDiff_const (by simp) ?_
      · exact ℓ.contDiff.contDiffAt.comp w (hw.sub contDiffAt_const)
      · obtain ⟨s₁, hs₁⟩ := hφ.continuousAt_read (hu.mono fun y hy => hy.continuousAt)
        refine end_of_memH hδ.le (s₀ := s₀) (s₁ := max s₀ s₁) ?_ (fun p hp => ?_) fun s t _ => ?_
        · refine (congrArg (MemH k δ) (funext fun p => ?_)).mp (h2 ℓ)
          rw [sub_zero]; rfl
        · refine (ℓ.continuous.continuousAt.comp ((ContinuousAt.comp (g := ψ) ?_ (hs₁ p ((le_max_right _ _).trans hp))).sub
            continuousAt_const)).sub continuousAt_const
          exact continuousAt_extChartAt' (h1 p ((le_max_left _ _).trans hp))
        · simp only [expPolar_add_one]
    obtain ⟨γ, C, a1, a2, a3⟩ := h3
    refine ⟨γ, C, a1, a2, ?_⟩
    have e : (fun w => ℓ (ψ (u (φ.symm w)))) = fun w => ℓ (ψ (u (φ.symm w)) - ψ q) + ℓ (ψ q) := by
      funext w; rw [map_sub, sub_add_cancel]
    filter_upwards [a3] with w hw
    rw [e, fderiv_add_const]
    exact ⟨hw.1.add contDiffAt_const, hw.2⟩
  refine ⟨φ, hφ.holChart, hφ.1, hφ.2.1, hu.mono fun y hy => ((he.of_le (by simp)) _).comp y hy,
    eventually_image_mem he.continuous fun U hU hKU => nhdsWithin_le_nhds (hu0.eventually (hU.mem_nhds (hKU hK))), ?_⟩
  have hT : ContDiffAt ℝ 1 (fun v => e (ψ.symm v)) (ψ q) := by
    refine contMDiffAt_iff_contDiffAt.1 (((he _).comp _ ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      (extChartAt_target_mem_nhds q))).of_le (by simp))
  refine (hv.comp ((continuousAt_extChartAt q).tendsto.comp hut) hT).congr ?_
  filter_upwards [hsrc] with w hw
  exact congrArg e (ψ.left_inv hw)

end Polar

/-! ## 3. Maps with ends -/

/-- `u` is `C¹` off the finite sets `P` and `N`; of class `(k, d)` for some `d > 0` at the points of `N ∖ P`; and asymptotic to
periodic orbits of the Reeb vector field at the points of `P`. -/
structure IsEndMap (H : StableHamiltonian E Q n) (X : NodedSurface) (k : ℕ) (P N : Set X.S) (u : X.S → Q) : Prop where
  finite_P : P.Finite
  finite_N : N.Finite
  smooth : ∀ x ∉ P, x ∉ N → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u x
  node : ∀ x ∉ P, x ∈ N → ContinuousAt u x ∧ ∃ d, 0 < d ∧ X.IsClassNear (F := E) k d u x
  ends : ∀ x ∈ P, ∃ (ε d : ℝ) (R : PeriodicOrbit E Q) (a : X.S → ℝ), IsEndSign ε ∧ 0 < d ∧ IsReebOrbit H R ∧
    (∀ᶠ y in 𝓝[≠] x, ContinuousAt a y) ∧ X.HasEnd k d ε R a u x

section EndMap

variable {P N : Set X.S} {u : X.S → Q}

theorem eventually_notMem {A : Set X.S} (hA : A.Finite) (x : X.S) : ∀ᶠ y in 𝓝[≠] x, y ∉ A := by
  have := (hA.subset (sdiff_subset (t := {x}))).isClosed.isOpen_compl.mem_nhds (show x ∈ (A \ {x})ᶜ from fun h => h.2 rfl)
  filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with y a1 a2 a3 using a1 ⟨a3, a2⟩

theorem IsEndMap.eventually_smooth (h : IsEndMap H X k P N u) (x : X.S) :
    ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y := by
  filter_upwards [eventually_notMem h.finite_P x, eventually_notMem h.finite_N x] with y h1 h2 using h.smooth y h1 h2

theorem IsEndMap.continuousAt (h : IsEndMap H X k P N u) {x : X.S} (hx : x ∉ P) : ContinuousAt u x := by
  by_cases hN : x ∈ N
  · exact (h.node x hx hN).1
  · exact (h.smooth x hx hN).continuousAt

/-- The map of a building. -/
theorem BuildingData.IsBuilding.isEndMap {B : BuildingData H X} {δ : OrbitsStar H → ℝ} (h : B.IsBuilding k δ) (hk : 3 ≤ k)
    (hδ : ∀ o, 0 < δ o) : IsEndMap H X k B.punct X.nodalPts B.u where
  finite_P := h.finite_punct
  finite_N := X.finite_nodalPts
  smooth x hx hn := h.contMDiffAt_u hk hx hn
  node x hx hn := by
    obtain ⟨y, hy⟩ := h.exists_isNode hx hn
    exact ⟨(h.continuousAt hx).2, _, hδ none, (h.nodal x y hy).2.1⟩
  ends x hx := by
    have ha : ∀ᶠ y in 𝓝[≠] x, ContinuousAt B.a y := (h.eventually_punct x).mono fun y hy => (h.continuousAt hy.1).1
    obtain ⟨R, hR⟩ := h.exists_orbit hx
    rcases hx with hx | hx
    · exact ⟨1, _, R.1, B.a, Or.inl rfl, hδ _, R.2, ha, h.end_pos x hx R hR⟩
    · exact ⟨-1, _, R.1, B.a, Or.inr rfl, hδ _, R.2, ha, h.end_neg x hx R hR⟩

/-- The integrals of `u*ω` converge. -/
theorem IsEndMap.integrable [T2Space Q] (h : IsEndMap H X k P N u) (hk : 3 ≤ k) : X.Integrable (pullOm H.om u) := by
  refine integrable_of_densBd fun x => ?_
  by_cases hx : x ∈ P
  · obtain ⟨ε, d, R, a, hε, hd, -, ha, h2⟩ := h.ends x hx
    exact NodedSurface.densBd_end H.smooth_om hε hk hd ha (h.eventually_smooth x) h2
  · by_cases hn : x ∈ N
    · obtain ⟨h1, d, hd, h2⟩ := h.node x hx hn
      exact NodedSurface.densBd_class H.smooth_om hk hd h1 (h.eventually_smooth x) h2
    · exact NodedSurface.densBd_smooth H.smooth_om (h.smooth x hx hn)

/-- The orbits at the ends. -/
theorem IsEndMap.exists_loop [T2Space Q] (h : IsEndMap H X k P N u) (hk : 3 ≤ k) {x : X.S} (hx : x ∈ P) :
    ∃ γ : EmbeddedLoop E Q, IsReebLoop H γ ∧ ∀ U, IsOpen U → range γ.1 ⊆ U → ∀ᶠ y in 𝓝[≠] x, u y ∈ U := by
  obtain ⟨ε, d, R, a, hε, hd, hR, ha, h2⟩ := h.ends x hx
  have : Nonempty X.S := ⟨x⟩
  obtain ⟨γ, hγ, h3⟩ := eventually_mem_of_hasEnd hε hk hd ha (h.eventually_smooth x) h2
  exact ⟨γ, hR.isReebLoop hγ, h3⟩

/-- **All ends of `u`, read in `V`.** -/
theorem IsEndMap.polarEnd [T2Space Q] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {e : Q → V}
    (h : IsEndMap H X k P N u) (hk : 3 ≤ k) (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e) {K : Set Q}
    (hP : ∀ x ∈ P, ∀ U, IsOpen U → K ⊆ U → ∀ᶠ y in 𝓝[≠] x, u y ∈ U) (hN : ∀ x ∈ N, x ∉ P → u x ∈ K) [Nonempty X.S] {x : X.S} (hx : x ∈ P ∪ N) :
    PolarEnd X.conn (fun y => e (u y)) (e '' K) x := by
  by_cases hxP : x ∈ P
  · obtain ⟨ε, d, R, a, hε, hd, hR, ha, h2⟩ := h.ends x hxP
    exact polarEnd_of_hasEnd he hε hk hd ha (h.eventually_smooth x) h2 (hP x hxP)
  · have hxN := hx.resolve_left hxP
    obtain ⟨h1, d, hd, h2⟩ := h.node x hxP hxN
    exact polarEnd_of_class he hk hd h1 (h.eventually_smooth x) h2 (hN x hxN hxP)

open Classical in
/-- `u` on `C`, and constant off `C`. -/
def cutMap (C : Set X.S) (q₀ : Q) (u : X.S → Q) (y : X.S) : Q := if y ∈ C then u y else q₀

variable {C : Set X.S} {q₀ : Q}

omit [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem cutMap_eventuallyEq (hC : IsClopen C) {x : X.S} (hx : x ∈ C) : cutMap C q₀ u =ᶠ[𝓝 x] u := by
  filter_upwards [hC.isOpen.mem_nhds hx] with y hy using if_pos hy

omit [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem cutMap_eventuallyEq_const (hC : IsClopen C) {x : X.S} (hx : x ∉ C) : cutMap C q₀ u =ᶠ[𝓝 x] fun _ => q₀ := by
  filter_upwards [hC.compl.isOpen.mem_nhds hx] with y hy using if_neg hy

/-- The restriction to an open and closed set, extended by a constant. -/
theorem IsEndMap.cutMap (h : IsEndMap H X k P N u) (hC : IsClopen C) :
    IsEndMap H X k (P ∩ C) (N ∩ C) (SFT.cutMap C q₀ u) where
  finite_P := h.finite_P.subset inter_subset_left
  finite_N := h.finite_N.subset inter_subset_left
  smooth x hx hn := by
    by_cases hxC : x ∈ C
    · exact (h.smooth x (fun a => hx ⟨a, hxC⟩) fun a => hn ⟨a, hxC⟩).congr_of_eventuallyEq (cutMap_eventuallyEq hC hxC)
    · exact contMDiffAt_const.congr_of_eventuallyEq (cutMap_eventuallyEq_const hC hxC)
  node x hx hn := by
    obtain ⟨h1, d, hd, h2⟩ := h.node x (fun a => hx ⟨a, hn.2⟩) hn.1
    exact ⟨h1.congr (cutMap_eventuallyEq hC hn.2).symm, d, hd, h2.congr_near hd.le (cutMap_eventuallyEq hC hn.2)⟩
  ends x hx := by
    obtain ⟨ε, d, R, a, hε, hd, hR, ha, h2⟩ := h.ends x hx.1
    exact ⟨ε, d, R, a, hε, hd, hR, ha, h2.congr hd.le (Eventually.of_forall fun _ => rfl)
      (nhdsWithin_le_nhds (cutMap_eventuallyEq hC hx.2))⟩

omit [FiniteDimensional ℝ E] in
theorem pullOm_cutMap (hC : IsClopen C) : pullOm H.om (cutMap C q₀ u) = C.indicator (pullOm H.om u) := by
  funext y
  by_cases hy : y ∈ C
  · rw [indicator_of_mem hy, pullOm_congr (cutMap_eventuallyEq hC hy)]
  · rw [indicator_of_notMem hy, pullOm_congr (cutMap_eventuallyEq_const hC hy)]
    exact pullOm_eq_zero mfderiv_const

end EndMap

/-! ## 4. Homotopy invariance -/

/-- At `z` the maps `h t` accumulate on one periodic orbit of the Reeb vector field only, uniformly in `t`. -/
def OrbitEnd (H : StableHamiltonian E Q n) (h : unitInterval → X.S → Q) (z : X.S) : Prop :=
  ∃ γ : EmbeddedLoop E Q, IsReebLoop H γ ∧ ∀ U, IsOpen U → range γ.1 ⊆ U → ∀ᶠ y in 𝓝[≠] z, ∀ t, h t y ∈ U

section Homotopy

variable [T2Space Q] [CompactSpace Q] {P N N' C : Set X.S} {u₀ u₁ : X.S → Q} {h : unitInterval → X.S → Q}

omit [CompactSpace Q] in
/-- The reduction for a map with ends, for a set of loops and points which contains the ends and the values at the points of `M`. -/
theorem IsEndMap.reduce {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {e : Q → V} {K : Set Q}
    {O U : Set V} {τ : V → V →L[ℝ] V →L[ℝ] ℝ} (hr : IsReduction H.om e K O U τ) (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e) (hk : 3 ≤ k)
    {u : X.S → Q} (h : IsEndMap H X k P N u) (hP : ∀ x ∈ P, ∀ U, IsOpen U → K ⊆ U → ∀ᶠ y in 𝓝[≠] x, u y ∈ U) {M : Set X.S}
    (hNM : N ⊆ M) (hM : ∀ x ∈ M, x ∉ P → u x ∈ K) [Nonempty X.S] :
    X.surfaceIntegral (pullOm H.om u) = X.conn.surfaceIntegral (formPull (X := X.conn) τ fun y => e (u y)) ∧
      ∀ z ∉ P, C1Or (X := X.conn) (e '' K) M (fun y => e (u y)) z := by
  refine ⟨(hr.integral X.conn u (h.finite_P.union h.finite_N).toFinset finite_empty (fun p hp => ?_) (fun x hx => ?_)
    (h.integrable hk ‹_›)).2, fun z hz => ⟨fun hn => ?_, fun hn => ?_⟩⟩
  · rw [union_empty]; exact h.polarEnd hk he hP (fun x hx => hM x (hNM hx)) ((Set.Finite.mem_toFinset _).1 hp)
  · have hx' : x ∉ P ∪ N := fun a => hx ((Set.Finite.mem_toFinset _).2 a)
    exact h.smooth x (fun a => hx' (Or.inl a)) fun a => hx' (Or.inr a)
  · exact ((he.of_le (by simp)) _).comp z (h.smooth z hz fun a => hn (hNM a))
  · exact ⟨⟨_, hM z hn hz, rfl⟩, he.continuous.continuousAt.comp (h.continuousAt hz)⟩

/-- **Homotopy invariance** for the whole surface. -/
theorem integral_eq_of_orbit_homotopy_univ (hk : 3 ≤ k) (h₀ : IsEndMap H X k P N u₀) (h₁ : IsEndMap H X k P N' u₁)
    (hc : ContinuousOn (uncurry h) (univ ×ˢ Pᶜ)) (hend : ∀ z ∈ P, OrbitEnd H h z) (hh0 : ∀ z ∉ P, h 0 z = u₀ z)
    (hh1 : ∀ z ∉ P, h 1 z = u₁ z) : X.surfaceIntegral (pullOm H.om u₀) = X.surfaceIntegral (pullOm H.om u₁) := by
  rcases isEmpty_or_nonempty X.S with hX | ⟨⟨x₀⟩⟩
  · rw [NodedSurface.surfaceIntegral_of_isEmpty hX, NodedSurface.surfaceIntegral_of_isEmpty hX]
  have : Nonempty X.S := ⟨x₀⟩
  have : Nonempty Q := ⟨u₀ x₀⟩
  obtain ⟨m, e, he, he', he''⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := Q)
  have hE : IsProperEmbedding E e := IsProperEmbedding.of_compactSpace he he'.injective he''
  have hPf : Finite P := h₀.finite_P
  choose γ₂ a1 a2 using hend
  choose γ₀ b1 b2 using fun x hx => h₀.exists_loop hk (x := x) hx
  choose γ₁ c1 c2 using fun x hx => h₁.exists_loop hk (x := x) hx
  set Γ : Set (EmbeddedLoop E Q) := (range fun x : P => γ₀ x x.2) ∪ (range fun x : P => γ₁ x x.2) ∪ range fun x : P => γ₂ x x.2
  set F : Set Q := u₀ '' (N ∪ N') ∪ u₁ '' (N ∪ N')
  have hM := h₀.finite_N.union h₁.finite_N
  have hΓ : Γ.Finite := ((finite_range _).union (finite_range _)).union (finite_range _)
  have hF : F.Finite := (hM.image _).union (hM.image _)
  have hd : LoopsApart E Γ := loopsApart_of_isReebLoop (H := H) (by
    rintro _ ((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩)
    exacts [b1 _ _, c1 _ _, a1 _ _])
  obtain ⟨O, U, τ, hr⟩ := exists_reduction H.smooth_om H.closed hE hΓ hd hF
  have hsub : ∀ γ ∈ Γ, range γ.1 ⊆ loopSet Γ F := fun γ hγ =>
    (subset_biUnion_of_mem (u := fun γ : EmbeddedLoop E Q => range γ.1) hγ).trans subset_union_left
  obtain ⟨d0, d0'⟩ := h₀.reduce hr he hk (fun x hx U hU hKU => b2 x hx U hU
    ((hsub _ (Or.inl (Or.inl ⟨⟨x, hx⟩, rfl⟩))).trans hKU)) (M := N ∪ N') subset_union_left fun x hx _ => Or.inr (Or.inl ⟨x, hx, rfl⟩)
  obtain ⟨d1, d1'⟩ := h₁.reduce hr he hk (fun x hx U hU hKU => c2 x hx U hU
    ((hsub _ (Or.inl (Or.inr ⟨⟨x, hx⟩, rfl⟩))).trans hKU)) (M := N ∪ N') subset_union_right fun x hx _ => Or.inr (Or.inr ⟨x, hx, rfl⟩)
  rw [d0, d1]
  exact integral_eq_of_ends (X := X.conn) (H := fun t y => e (h t y)) hr.isOpen hr.smooth hr.anti hr.closed hr.isOpen' hr.zero
    (HasCollar.image_loopSet hE hΓ hd hF).1 hr.subset h₀.finite_P hM d0' (he.continuous.comp_continuousOn hc) (fun t z _ => hr.mem _)
    (fun z hz W hW hKW => a2 z hz _ (hW.preimage he.continuous) fun q hq => hKW ⟨q, hsub _ (Or.inr ⟨⟨z, hz⟩, rfl⟩) hq, rfl⟩)
    (fun z hz => congrArg e (hh0 z hz)) d1' fun z hz => congrArg e (hh1 z hz)

/-- The integral vanishes if the homotopy ends at a map with values in a periodic orbit; the whole surface. -/
theorem integral_eq_zero_of_orbit_homotopy_univ (hk : 3 ≤ k) (h₀ : IsEndMap H X k P N u₀)
    (hc : ContinuousOn (uncurry h) (univ ×ˢ Pᶜ)) (hend : ∀ z ∈ P, OrbitEnd H h z) (hh0 : ∀ z ∉ P, h 0 z = u₀ z)
    {γ : EmbeddedLoop E Q} (hγ : IsReebLoop H γ) (hh1 : ∀ z ∉ P, h 1 z ∈ range γ.1) : X.surfaceIntegral (pullOm H.om u₀) = 0 := by
  rcases isEmpty_or_nonempty X.S with hX | ⟨⟨x₀⟩⟩
  · rw [NodedSurface.surfaceIntegral_of_isEmpty hX]
  have : Nonempty X.S := ⟨x₀⟩
  have : Nonempty Q := ⟨u₀ x₀⟩
  obtain ⟨m, e, he, he', he''⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := Q)
  have hE : IsProperEmbedding E e := IsProperEmbedding.of_compactSpace he he'.injective he''
  have hPf : Finite P := h₀.finite_P
  choose γ₂ a1 a2 using hend
  choose γ₀ b1 b2 using fun x hx => h₀.exists_loop hk (x := x) hx
  set Γ : Set (EmbeddedLoop E Q) := (range fun x : P => γ₀ x x.2) ∪ {γ} ∪ range fun x : P => γ₂ x x.2
  set F : Set Q := u₀ '' N
  have hΓ : Γ.Finite := ((finite_range _).union (finite_singleton _)).union (finite_range _)
  have hF : F.Finite := h₀.finite_N.image _
  have hd : LoopsApart E Γ := loopsApart_of_isReebLoop (H := H) (by
    rintro _ ((⟨x, rfl⟩ | rfl) | ⟨x, rfl⟩)
    exacts [b1 _ _, hγ, a1 _ _])
  obtain ⟨O, U, τ, hr⟩ := exists_reduction H.smooth_om H.closed hE hΓ hd hF
  have hsub : ∀ γ ∈ Γ, range γ.1 ⊆ loopSet Γ F := fun γ hγ =>
    (subset_biUnion_of_mem (u := fun γ : EmbeddedLoop E Q => range γ.1) hγ).trans subset_union_left
  obtain ⟨d0, d0'⟩ := h₀.reduce hr he hk (fun x hx U hU hKU => b2 x hx U hU
    ((hsub _ (Or.inl (Or.inl ⟨⟨x, hx⟩, rfl⟩))).trans hKU)) (M := N) Subset.rfl fun x hx _ => Or.inr ⟨x, hx, rfl⟩
  rw [d0]
  exact integral_eq_zero_of_ends (X := X.conn) (H := fun t y => e (h t y)) hr.isOpen hr.smooth hr.anti hr.closed hr.isOpen' hr.zero
    (HasCollar.image_loopSet hE hΓ hd hF).1 hr.subset h₀.finite_P h₀.finite_N d0' (he.continuous.comp_continuousOn hc)
    (fun t z _ => hr.mem _)
    (fun z hz W hW hKW => a2 z hz _ (hW.preimage he.continuous) fun q hq => hKW ⟨q, hsub _ (Or.inr ⟨⟨z, hz⟩, rfl⟩) hq, rfl⟩)
    (fun z hz => congrArg e (hh0 z hz)) fun z hz => ⟨_, hsub γ (Or.inl (Or.inr rfl)) (hh1 z hz), rfl⟩

/-! ## 5. Open and closed subsets -/

omit [T2Space Q] [CompactSpace Q] in
theorem continuousOn_cutMap (hC : IsClopen C) (hc : ContinuousOn (uncurry h) (univ ×ˢ (C \ P))) (q₀ : Q) :
    ContinuousOn (uncurry fun t => cutMap C q₀ (h t)) (univ ×ˢ (P ∩ C)ᶜ) := by
  rintro ⟨t, z⟩ ⟨-, hz⟩
  by_cases hzC : z ∈ C
  · have h1 : (uncurry fun t => cutMap C q₀ (h t)) (t, z) = uncurry h (t, z) := if_pos hzC
    have h2 := hc (t, z) ⟨mem_univ _, hzC, fun a => hz ⟨a, hzC⟩⟩
    have h3 : ContinuousWithinAt (uncurry fun t => cutMap C q₀ (h t)) (univ ×ˢ (C \ P)) (t, z) :=
      h2.congr (fun p hp => if_pos hp.2.1) h1
    refine h3.mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((isOpen_univ.prod hC.isOpen).mem_nhds (⟨mem_univ _, hzC⟩ : (t, z) ∈ (univ ×ˢ C : Set (unitInterval × X.S))))]
      with p hp hp'
    exact ⟨mem_univ _, hp'.2, fun a => hp.2 ⟨a, hp'.2⟩⟩
  · refine (continuousAt_const (y := q₀)).congr ?_ |>.continuousWithinAt
    filter_upwards [(isOpen_univ.prod hC.compl.isOpen).mem_nhds (⟨mem_univ _, hzC⟩ : (t, z) ∈ (univ ×ˢ Cᶜ : Set (unitInterval × X.S)))]
      with p hp using (if_neg hp.2).symm

omit [T2Space Q] [CompactSpace Q] in
theorem OrbitEnd.cutMap (hC : IsClopen C) {z : X.S} (hz : z ∈ C) (q₀ : Q) (he : OrbitEnd H h z) :
    OrbitEnd H (fun t => SFT.cutMap C q₀ (h t)) z := by
  obtain ⟨γ, h1, h2⟩ := he
  refine ⟨γ, h1, fun U hU hγU => ?_⟩
  filter_upwards [h2 U hU hγU, nhdsWithin_le_nhds (hC.isOpen.mem_nhds hz)] with y a1 a2 t
  simp only [SFT.cutMap, if_pos a2]; exact a1 t

/-- **Homotopy invariance of the area.** `C` is an open and closed set, for example a component; the homotopy is continuous on
`C ∖ P`, and at the punctures in `C` it accumulates on periodic orbits, uniformly in the parameter. -/
theorem integral_eq_of_orbit_homotopy (hk : 3 ≤ k) (hC : IsClopen C) (h₀ : IsEndMap H X k P N u₀) (h₁ : IsEndMap H X k P N' u₁)
    (hc : ContinuousOn (uncurry h) (univ ×ˢ (C \ P))) (hend : ∀ z ∈ P ∩ C, OrbitEnd H h z)
    (hh0 : ∀ z ∈ C \ P, h 0 z = u₀ z) (hh1 : ∀ z ∈ C \ P, h 1 z = u₁ z) :
    X.surfaceIntegral (C.indicator (pullOm H.om u₀)) = X.surfaceIntegral (C.indicator (pullOm H.om u₁)) := by
  rcases isEmpty_or_nonempty X.S with hX | ⟨⟨x₀⟩⟩
  · rw [NodedSurface.surfaceIntegral_of_isEmpty hX, NodedSurface.surfaceIntegral_of_isEmpty hX]
  have aux : ∀ (t : unitInterval) (u : X.S → Q), (∀ z ∈ C \ P, h t z = u z) →
      ∀ z ∉ P ∩ C, cutMap C (u₀ x₀) (h t) z = cutMap C (u₀ x₀) u z := fun t u hu z hz => by
    by_cases hzC : z ∈ C
    · simp only [cutMap, if_pos hzC]; exact hu z ⟨hzC, fun a => hz ⟨a, hzC⟩⟩
    · simp only [cutMap, if_neg hzC]
  rw [← pullOm_cutMap hC (q₀ := u₀ x₀), ← pullOm_cutMap hC (q₀ := u₀ x₀)]
  exact integral_eq_of_orbit_homotopy_univ hk (h₀.cutMap hC) (h₁.cutMap hC) (continuousOn_cutMap hC hc _)
    (fun z hz => (hend z hz).cutMap hC hz.2 _) (aux 0 u₀ hh0) (aux 1 u₁ hh1)

/-- **The integral vanishes** if the homotopy ends at a map with values in a periodic orbit. -/
theorem integral_eq_zero_of_orbit_homotopy (hk : 3 ≤ k) (hC : IsClopen C) (h₀ : IsEndMap H X k P N u₀)
    (hc : ContinuousOn (uncurry h) (univ ×ˢ (C \ P))) (hend : ∀ z ∈ P ∩ C, OrbitEnd H h z)
    (hh0 : ∀ z ∈ C \ P, h 0 z = u₀ z) {γ : EmbeddedLoop E Q} (hγ : IsReebLoop H γ) (hh1 : ∀ z ∈ C \ P, h 1 z ∈ range γ.1) :
    X.surfaceIntegral (C.indicator (pullOm H.om u₀)) = 0 := by
  rw [← pullOm_cutMap hC (q₀ := γ.1 0)]
  refine integral_eq_zero_of_orbit_homotopy_univ (h := fun t => cutMap C (γ.1 0) (h t)) hk (h₀.cutMap hC) (continuousOn_cutMap hC hc _)
    (fun z hz => (hend z hz).cutMap hC hz.2 _) (fun z hz => ?_) hγ fun z hz => ?_
  · by_cases hzC : z ∈ C
    · simp only [cutMap, if_pos hzC]; exact hh0 z ⟨hzC, fun a => hz ⟨a, hzC⟩⟩
    · simp only [cutMap, if_neg hzC]
  · by_cases hzC : z ∈ C
    · simp only [cutMap, if_pos hzC]; exact hh1 z ⟨hzC, fun a => hz ⟨a, hzC⟩⟩
    · simp only [cutMap, if_neg hzC]; exact ⟨0, rfl⟩

end Homotopy

/-! ## 6. Trivial cylinders -/

section Trivial

variable [T2Space Q] [CompactSpace Q] {B : BuildingData H X}

omit [T2Space Q] [CompactSpace Q] in
/-- **The homotopy of a trivial cylinder**, on the component without the two punctures: it ends at a map with values in the orbit, and
accumulates at the punctures on the orbit only. -/
theorem BuildingData.IsTrivialCyl.exists_homotopy {x : X.S} (ht : B.IsTrivialCyl x) :
    ∃ (z z' : X.S) (R : orbits H) (γ : EmbeddedLoop E Q) (f : unitInterval → X.S → Q), z ∈ B.posAll ∧ z' ∈ B.negAll ∧ z ≠ z' ∧
      B.special ∩ connectedComponent x = {z, z'} ∧ B.punct ∩ connectedComponent x = {z, z'} ∧ B.orbit z = some R ∧ B.orbit z' = some R ∧
      γ ∈ R.1.reps ∧ ContinuousOn (uncurry f) (univ ×ˢ (connectedComponent x \ B.punct)) ∧
      (∀ y ∈ B.punct ∩ connectedComponent x, ∀ U, IsOpen U → range γ.1 ⊆ U → ∀ᶠ w in 𝓝[≠] y, ∀ t, f t w ∈ U) ∧
      (∀ y ∈ connectedComponent x \ B.punct, f 0 y = B.u y) ∧ ∀ y ∈ connectedComponent x \ B.punct, f 1 y ∈ range γ.1 := by
  classical
  obtain ⟨-, z, hz, z', hz', hne, hsp, ho, R, hR, γ, hγ, g, h, θ, θ', g1, g2, h1, h2, h3, h4⟩ := ht
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have hC : IsClopen (connectedComponent x) := isClopen_connectedComponent
  have hzC : z ∈ connectedComponent x := (hsp.symm ▸ mem_insert z _ : z ∈ B.special ∩ connectedComponent x).2
  have hzC' : z' ∈ connectedComponent x := (hsp.symm ▸ mem_insert_of_mem z rfl : z' ∈ B.special ∩ connectedComponent x).2
  have hPC : B.punct ∩ connectedComponent x = {z, z'} := by
    refine Subset.antisymm (hsp ▸ inter_subset_inter_left _ BuildingData.punct_subset_special) ?_
    rintro y (rfl | rfl)
    exacts [⟨Or.inl hz, hzC⟩, ⟨Or.inr hz', hzC'⟩]
  have hCP : connectedComponent x \ B.punct = connectedComponent x \ {z, z'} := by rw [← hPC, sdiff_inter_self_eq_sdiff]
  -- the homotopy on the component
  set f : unitInterval → X.S → Q := fun t y => if hy : y ∈ connectedComponent x \ {z, z'} then h (t.1, (g.symm ⟨y, hy⟩).1.1, (g.symm ⟨y, hy⟩).2) else γ.1 0
    with hf
  have hfe : ∀ t y (hy : y ∈ connectedComponent x \ {z, z'}), f t y = h (t.1, (g.symm ⟨y, hy⟩).1.1, (g.symm ⟨y, hy⟩).2) := fun t y hy => dif_pos hy
  have hIcc : ∀ s : Ioo (-1 : ℝ) 1, s.1 ∈ Icc (-1 : ℝ) 1 := fun s => ⟨s.2.1.le, s.2.2.le⟩
  refine ⟨z, z', R, γ, f, hz, hz', hne, hsp, hPC, hR, ho ▸ hR, hγ, ?_, ?_, ?_, ?_⟩
  · rw [hCP]
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have a1 : Continuous fun p : (univ ×ˢ (connectedComponent x \ {z, z'}) : Set (unitInterval × X.S)) => g.symm ⟨p.1.2, p.2.2⟩ :=
      g.symm.continuous.comp (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)
    have a2 : Continuous fun p : (univ ×ˢ (connectedComponent x \ {z, z'}) : Set (unitInterval × X.S)) =>
        ((p.1.1.1, (g.symm ⟨p.1.2, p.2.2⟩).1.1, (g.symm ⟨p.1.2, p.2.2⟩).2) : ℝ × ℝ × S¹) := by fun_prop
    exact (h1.comp_continuous a2 fun p => ⟨p.1.1.2, hIcc _, mem_univ _⟩).congr fun p => (hfe _ _ p.2.2).symm
  · -- the ends
    rw [hPC]
    intro y hy U hU hγU
    set S : Set (ℝ × ℝ × S¹) := Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ univ
    have b1 : IsCompact (S ∩ h ⁻¹' Uᶜ) :=
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ)).of_isClosed_subset
        (h1.preimage_isClosed_of_isClosed (isClosed_Icc.prod (isClosed_Icc.prod isClosed_univ)) hU.isClosed_compl) inter_subset_left
    set T : Set (ℝ × S¹) := Prod.snd '' (S ∩ h ⁻¹' Uᶜ)
    have b2 : IsCompact T := b1.image continuous_snd
    have b3 : ∀ p ∈ T, p.1 ∈ Ioo (-1 : ℝ) 1 := by
      rintro _ ⟨⟨τ, s, t⟩, ⟨⟨c1, c2, -⟩, c3⟩, rfl⟩
      refine ⟨lt_of_le_of_ne c2.1 fun c => c3 (hγU ?_), lt_of_le_of_ne c2.2 fun c => c3 (hγU ?_)⟩
      · change -1 = s at c; subst c; rw [(h4 τ c1 t).2]; exact ⟨_, rfl⟩
      · change s = 1 at c; subst c; rw [(h4 τ c1 t).1]; exact ⟨_, rfl⟩
    -- the image in the surface is compact
    have b4 : IsCompact ((fun p : Ioo (-1 : ℝ) 1 × S¹ => (g p : X.S)) '' {p | ((p.1 : ℝ), p.2) ∈ T}) := by
      refine IsCompact.image ?_ (continuous_subtype_val.comp g.continuous)
      have c1 : IsInducing fun p : Ioo (-1 : ℝ) 1 × S¹ => ((p.1 : ℝ), p.2) := IsInducing.subtypeVal.prodMap IsInducing.id
      refine c1.isCompact_preimage_iff ?_ |>.2 b2
      rintro ⟨s, t⟩ hst; exact ⟨(⟨s, b3 _ hst⟩, t), rfl⟩
    have b5 : y ∉ (fun p : Ioo (-1 : ℝ) 1 × S¹ => (g p : X.S)) '' {p | ((p.1 : ℝ), p.2) ∈ T} := by
      rintro ⟨p, -, rfl⟩; exact (g p).2.2 hy
    have hyC : y ∈ connectedComponent x := by rcases hy with rfl | rfl <;> assumption
    have hfin : ({z, z'} : Set X.S).Finite := toFinite _
    filter_upwards [nhdsWithin_le_nhds (b4.isClosed.isOpen_compl.mem_nhds b5), nhdsWithin_le_nhds (hC.isOpen.mem_nhds hyC),
      eventually_notMem hfin y] with w c1 c2 c3 t
    rw [hfe t w ⟨c2, c3⟩]
    by_contra c4
    refine c1 ⟨g.symm ⟨w, c2, c3⟩, ⟨_, ⟨⟨t.2, hIcc _, mem_univ _⟩, c4⟩, rfl⟩, ?_⟩
    simp only [Homeomorph.apply_symm_apply]
  · rw [hCP]
    intro y hy
    rw [hfe 0 y hy]
    refine (h2 _).trans ?_
    exact congrArg (fun p : ↥(connectedComponent x \ {z, z'}) => B.u p) (g.apply_symm_apply ⟨y, hy⟩)
  · rw [hCP]
    intro y hy
    rw [hfe 1 y hy]
    exact ⟨_, (h3 _).symm⟩

/-- **The area of a trivial cylinder is `0`**, for every map with ends at the punctures. -/
theorem BuildingData.area_eq_zero_of_isTrivialCyl (hk : 3 ≤ k) (hB : IsEndMap H X k B.punct X.nodalPts B.u) {x : X.S}
    (ht : B.IsTrivialCyl x) : B.area x = 0 := by
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  obtain ⟨z, z', R, γ, f, -, -, -, -, -, -, -, hγ, h1, h2, h3, h4⟩ := ht.exists_homotopy
  have hr : IsReebLoop H γ := IsReebOrbit.isReebLoop R.2 hγ
  exact integral_eq_zero_of_orbit_homotopy hk isClopen_connectedComponent hB h1 (fun z hz => ⟨γ, hr, h2 z hz⟩) h3 hr h4

/-- **`A(C) = 0` for the trivial cylinders of a building.** -/
theorem BuildingData.IsBuilding.area_eq_zero_of_isTrivialCyl {δ : OrbitsStar H → ℝ} (h : B.IsBuilding k δ) (hk : 3 ≤ k)
    (hδ : ∀ o, 0 < δ o) {x : X.S} (ht : B.IsTrivialCyl x) : B.area x = 0 :=
  BuildingData.area_eq_zero_of_isTrivialCyl hk (h.isEndMap hk hδ) ht

end Trivial

end SFT
