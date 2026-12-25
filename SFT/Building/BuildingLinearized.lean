import SFT.Building.MapAsymptotic
import SFT.Building.BuildingForms

/-!
# The linearized operator of a building is sc-Fredholm

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lemma 18.13, Definitions 18.19 and 18.21, §6.3 and Lectures 11.1 to 11.3.

* **`IsBuilding.isSmoothCylMap`**, **`hasOrbitEnds`**: a building which is of class `(3 + m, δ_m)` for all `m` is smooth off its punctures and nodal points,
  and at each puncture asymptotic to `(ε T s + c, γ(ε k t))`, with the same `γ` and `c` for all classes.
* `PunctChoice.fields`: the constants at all punctures, `(b_x, λ_x)`.
* **`isScFredholm_map`**, **`Building.isScFredholm_linearized`**: the linearized operator with asymptotic constants is sc-Fredholm.
* **`mem_forms_map_iff`**: the space of values is the space of the `(0,1)`-forms along the building of `BuildingForms.lean`.
* **`exists_linearized_height_two`**: an example of height two with an interface pair.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap DomBy)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {X : NodedSurface} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}

/-! ## 1. Buildings of all classes -/

/-- A map into a manifold which is of all classes `H^k_loc` is smooth. -/
theorem contMDiffAt_of_hloc {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {R : Type} [TopologicalSpace R] [ChartedSpace F R]
    [IsManifold 𝓘(ℝ, F) ∞ R] {u : X.S → R} {y : X.S} (hu : ∀ᶠ z in 𝓝 y, ContinuousAt u z) (h : ∀ k : ℕ, ∃ k' ≥ k, X.IsHlocNear (F := F) k' u y) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ u y := by
  have hs : ∀ᶠ z in 𝓝 y, u z ∈ (extChartAt 𝓘(ℝ, F) (u y)).source := hu.self_of_nhds.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, F)) (u y))
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (fun z => extChartAt 𝓘(ℝ, F) (u y) (u z)) y := by
    let T : F ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)) := toEuclidean
    have h0 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ F))) ∞ (fun z => T (extChartAt 𝓘(ℝ, F) (u y) (u z))) y := by
      refine GWMemoir.General.contMDiffAt_of_classes ?_ fun k => ?_
      · filter_upwards [hu, hs] with z h1 h2
        exact T.continuous.continuousAt.comp ((continuousAt_extChartAt' (I := 𝓘(ℝ, F)) h2).comp h1)
      · obtain ⟨k', hk, h2⟩ := h k
        exact ⟨k', hk, NodedSurface.hloc_clm (h2.sobInvHloc hu) (T : F →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)))⟩
    refine (T.symm.contDiff.contMDiff.contMDiffAt.comp y h0).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    exact (T.symm_apply_apply _).symm
  have h2 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (extChartAt 𝓘(ℝ, F) (u y)).symm (extChartAt 𝓘(ℝ, F) (u y) (u y)) :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, F)) (n := ∞) (u y)).contMDiffAt (extChartAt_target_mem_nhds (u y))
  refine (h2.comp y h1).congr_of_eventuallyEq ?_
  filter_upwards [hs] with z hz
  exact ((extChartAt 𝓘(ℝ, F) (u y)).left_inv hz).symm

/-- A class for all levels of an increasing sequence of weights gives all classes for all weights. -/
theorem p1WiEnd_all {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {w : ℕ → ℝ} (hw : StrictMono w) {F : ℝ × ℝ → V}
    (h : ∀ m, P1WiEnd (2 + m + 1) (w m) F) (k m : ℕ) (h0 : 0 ≤ w m) : P1WiEnd k (w m) F :=
  endClass_weight h0 (hw.monotone (le_max_right k m)) ((h (max k m)).mono (by have := le_max_left k m; omega))

namespace BuildingData

variable {B : BuildingData H X} {d : WeightSequence J}

/-- **The end of a building of all classes at a puncture**: the orbit, the sign, the constant and the parametrization are the same for all classes. -/
theorem IsBuilding.orbitEndAt [T2Space Q] (hB : ∀ m, B.IsBuilding (2 + m + 1) (d.δ m).δ) (h : B.punct.Finite) {x : X.S} (hx : x ∈ B.punct) :
    ∃ φ ε c P γ, OrbitEndAt (B.ends d h) J B.a B.u x φ ε c P γ := by
  obtain ⟨P, hP⟩ := (hB 0).exists_orbit hx
  obtain ⟨ε, hε, hE⟩ : ∃ ε, IsEndSign ε ∧ ∀ m, X.HasEnd (2 + m + 1) ((d.δ m).δ (some P)) ε P.1 B.a B.u x := by
    rcases hx with hp | hp
    · exact ⟨1, Or.inl rfl, fun m => (hB m).end_pos x hp P hP⟩
    · exact ⟨-1, Or.inr rfl, fun m => (hB m).end_neg x hp P hP⟩
  have ha : ∀ᶠ y in 𝓝[≠] x, ContinuousAt B.a y ∧ ContinuousAt B.u y := ((hB 0).eventually_punct x).mono fun y hy => (hB 0).continuousAt hy.1
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  have hr : ∀ m, ∃ c, ∃ γ ∈ P.1.reps, X.EndRep (2 + m + 1) ((d.δ m).δ (some P)) ε P.1 B.a B.u φ c γ := fun m =>
    (hE m).read hε (by omega) ((d.δ m).pos _).le ((d.δ m).lt _) (ha.mono fun _ h => h.1) (ha.mono fun _ h => h.2) hφ
  obtain ⟨c, γ, hγ, h0⟩ := hr 0
  have hall : ∀ m, X.EndRep (2 + m + 1) ((d.δ m).δ (some P)) ε P.1 B.a B.u φ c γ := fun m => by
    obtain ⟨c', γ', hγ', h1⟩ := hr m
    obtain ⟨-, -, rfl, rfl⟩ := h0.unique (by omega) (by omega) hε hε hγ hγ' h1
    exact h1
  have hw : ∀ m, (B.ends d h).w m x = (d.δ m).δ (some P) := fun m => congrArg _ hP
  have hmul : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => ε * P.1.k * t := ContDiff.contMDiff (contDiff_const.mul contDiff_id)
  refine ⟨φ, ε, c, P.1, γ, hε, P.2, hγ, fun m => by rw [hw]; exact (d.δ m).admissible P, hφ, γ.2.smooth.comp hmul, fun t => by rw [hε.coe_add_one], fun t => ?_,
    fun k m => ?_, fun f hf k m => ?_⟩
  · have e1 := (P.2 γ hγ (ε * P.1.k * t) (mem_univ _)).hasMFDerivAt univ_mem
    have e2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => ε * P.1.k * t) t ((1 : ℝ →L[ℝ] ℝ).smulRight (ε * (P.1.k : ℝ))) := by
      have := ((hasDerivAt_id t).const_mul (ε * (P.1.k : ℝ))).hasFDerivAt
      rw [mul_one] at this
      exact this.hasMFDerivAt
    have e3 := (e1.comp t e2).mfderiv
    have e4 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ.1 ((ε * P.1.k * t : ℝ) : S¹)) t : ℝ →L[ℝ] E) 1 =
        (ε * P.1.T) • H.reeb (γ.1 ((ε * P.1.k * t : ℝ) : S¹)) := by
      refine (congrArg (fun T : ℝ →L[ℝ] E => T 1) e3).trans ?_
      change ((1 : ℝ) • (ε * P.1.k : ℝ)) • P.1.minPeriod • H.reeb (γ.1 ((ε * P.1.k * t : ℝ) : S¹)) = _
      rw [one_smul, smul_smul, mul_assoc, P.1.k_mul_minPeriod]
    have e5 := J.toCylJ.apply_reeb (γ.1 ((ε * P.1.k * t : ℝ) : S¹))
    rw [e4, show ((0 : ℝ), (ε * P.1.T) • H.reeb (γ.1 ((ε * P.1.k * t : ℝ) : S¹))) = (ε * P.1.T) • ((0 : ℝ), H.reeb (γ.1 ((ε * P.1.k * t : ℝ) : S¹))) by
      simp, map_smul]
    refine (congrArg (fun v => ((ε * P.1.T, 0) : ℝ × E) + (ε * P.1.T) • v) e5).trans ?_
    ext <;> simp
  · rw [hw]; exact p1WiEnd_all (w := fun m => (d.δ m).δ (some P)) (d.strictMono _) (fun m => (hall m).a_cls) k m ((d.δ m).pos _).le
  · rw [hw]; exact p1WiEnd_all (w := fun m => (d.δ m).δ (some P)) (d.strictMono _) (fun m => (hall m).u_cls f hf) k m ((d.δ m).pos _).le

/-- **A building of all classes** is smooth off the punctures and the nodal points, and asymptotic to holomorphic cylinders. -/
theorem IsBuilding.isSmoothCylMap [T2Space Q] (hB : ∀ m, B.IsBuilding (2 + m + 1) (d.δ m).δ) (h : B.punct.Finite) :
    (B.ends d h).IsSmoothCylMap J.Jtilde B.a B.u where
  smooth y hy := by
    have h1 := fun m => (hB m).isCylMap (by omega) h
    have hc := (EndSystem.eventually_notMem hy).mono (h1 0).cont
    exact ⟨contMDiffAt_of_hloc (hc.mono fun _ h => h.1) fun k => ⟨2 + k + 1, by omega, ((h1 k).loc y hy).1⟩,
      contMDiffAt_of_hloc (hc.mono fun _ h => h.2) fun k => ⟨2 + k + 1, by omega, ((h1 k).loc y hy).2⟩⟩
  punct x hx := by
    obtain ⟨φ, ε, c, P, γ, h1⟩ := IsBuilding.orbitEndAt hB h hx
    exact ⟨φ, _, c, _, h1.end_⟩
  node x hx hp := by
    obtain ⟨y, hy⟩ := (hB 0).exists_isNode hp ((((hB 0).mem_pts h).1 hx).resolve_left hp)
    have hw : ∀ m, (B.ends d h).w m x = (d.δ m).δ none := fun m => congrArg _ (((hB 0).orbit_none x).2 hp)
    have hc : ∀ᶠ y in 𝓝 x, ContinuousAt B.a y ∧ ContinuousAt B.u y := ((hB 0).eventually_nhds hp).mono fun y hy => (hB 0).continuousAt hy.1
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    refine ⟨φ, B.a x, hφ, contMDiff_const, fun _ => rfl, fun t => ?_, fun k m => ?_, fun f hf k m => ?_⟩
    · have e1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun _ : ℝ => B.u x) t : ℝ →L[ℝ] E) = 0 := mfderiv_const
      rw [e1, _root_.zero_apply]
      change ((0 : ℝ × E) + J.Jtilde (B.u x) 0) = 0
      rw [map_zero, add_zero]
    · rw [hw]
      refine p1WiEnd_all (w := fun m => (d.δ m).δ none) (d.strictMono _) (fun m => ?_) k m ((d.δ m).pos _).le
      obtain ⟨φ', hφ', h3⟩ := (NodedSurface.isClassNear_iff_exists ((d.δ m).pos _).le (hc.mono fun _ h => h.1)).1 ((hB m).nodal x y hy).1
      have h4 := NodedSurface.endClass_change hφ' hφ h3
      rw [EndClass] at h4
      simpa only [zero_mul, zero_add] using h4
    · rw [hw]
      refine p1WiEnd_all (w := fun m => (d.δ m).δ none) (d.strictMono _) (fun m => ?_) k m ((d.δ m).pos _).le
      obtain ⟨φ', hφ', h3⟩ := endClass_read_comp (by omega) ((d.δ m).pos _).le (hc.mono fun _ h => h.2) ((hB m).nodal x y hy).2.1 hf
      have h4 := NodedSurface.endClass_change (f := fun y => f (B.u y)) hφ' hφ h3
      rwa [EndClass] at h4
  pair x y hxy := by
    have hx : x ∉ B.punct := hxy.2 x (Sym2.mem_mk_left _ _)
    have h1 : B.floor x = B.floor y := by
      rcases (hB 0).floor_node x y hxy.1 with h1 | h1 | h1
      · exact h1
      · exact absurd (Or.inl (Or.inr ⟨y, h1⟩)) hx
      · exact absurd (Or.inr (Or.inr ⟨y, h1⟩)) hx
    exact ((hB 0).nodal x y ⟨hxy.1, h1⟩).2.2.2

/-- **All its ends at the punctures are over periodic orbits, with admissible weights.** -/
theorem IsBuilding.hasOrbitEnds [T2Space Q] (hB : ∀ m, B.IsBuilding (2 + m + 1) (d.δ m).δ) (h : B.punct.Finite) : HasOrbitEnds (B.ends d h) J B.a B.u :=
  fun _ hx => IsBuilding.orbitEndAt hB h hx

end BuildingData

/-! ## 2. The constants at all punctures, and the theorem -/

section Map

variable {W : EndSystem X} (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q}

/-- **The constants at all punctures**: `(b_x, λ_x)`, `x ∈ Γ`, gives the vector field with the limit `(b_x, λ_x (Φ ∘ q_x)'(t))` at `x`: the change `b_x` of the
constant of `a`, and the shift by `λ_x` in the direction of the orbit. -/
def PunctChoice.fields (D : PunctChoice W J a u) [Fintype W.Γ] (h : W.IsSmoothCylMap J.Jtilde a u) :
    (mapBundle 𝒜 h).EndFields (mapTerm 𝒜 a u) (W.Γ → ℝ × ℝ) := EndSystem.EndBundle.EndFields.pi fun x => (D x).fields 𝒜 h (Or.inl x.2)

/-- The limit of the vector field of the constants `z` at the puncture `x`. -/
theorem PunctChoice.fields_near (D : PunctChoice W J a u) [Fintype W.Γ] (h : W.IsSmoothCylMap J.Jtilde a u) (z : W.Γ → ℝ × ℝ) (x : W.Γ) :
    ∀ᶠ y in 𝓝 x.1, (D.fields 𝒜 h).X z y = (D x).field 𝒜 (z x) y := by
  have h1 : ∀ x' : W.Γ, x' ≠ x → ∀ᶠ y in 𝓝 x.1, (D x').field 𝒜 (z x') y = 0 := fun x' hne =>
    ((D x').off x.1 (Or.inl x.2) fun h' => hne (Subtype.ext h'.symm)).mono fun y hy => by rw [PunctData.field, hy, zero_smul]
  have h2 : ∀ᶠ y in 𝓝 x.1, ∀ x' : W.Γ, x' ≠ x → (D x').field 𝒜 (z x') y = 0 := by
    refine eventually_all.2 fun x' => ?_
    by_cases hne : x' = x
    · exact Eventually.of_forall fun y h' => absurd hne h'
    · exact (h1 x' hne).mono fun y hy _ => hy
  filter_upwards [h2] with y hy
  have e : (D.fields 𝒜 h).X z y = ∑ x', (D x').field 𝒜 (z x') y := by
    change ((∑ i, ((D i).fields 𝒜 h (Or.inl i.2)).X ∘ₗ LinearMap.proj i : (W.Γ → ℝ × ℝ) →ₗ[ℝ] X.S → ℝ × (ι → ℝ)) z) y = _
    simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rfl
  rw [e, Finset.sum_eq_single x (fun x' _ hne => hy x' hne) fun h' => absurd (Finset.mem_univ _) h']

/-- **The linearized operator of a map with ends at periodic orbits is sc-Fredholm**, with any finite-dimensional space `C` of constants, `R : C → (ℝ × ℝ)^Γ`;
its index does not depend on the level. -/
theorem isScFredholm_map [T2Space Q] (h : W.IsSmoothCylMap J.Jtilde a u) (ho : HasOrbitEnds W J a u) [Fintype W.Γ] (D : PunctChoice W J a u) {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] (R : C →ₗ[ℝ] W.Γ → ℝ × ℝ) :
    Polyfold.IsScFredholm (((D.fields 𝒜 h).compLin R).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ) ∧
      ∀ m, (((D.fields 𝒜 h).compLin R).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m).IsFredholm ∧
        fredholmIndex (((D.fields 𝒜 h).compLin R).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m) =
          fredholmIndex (((D.fields 𝒜 h).compLin R).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ 0) :=
  EndSystem.EndBundle.EndFields.isScFredholm_of_ends _ _ _ hℓ (isAsymptotic_mapBundle 𝒜 h ho)

/-! ## 3. The forms along the map -/

/-- A smooth map with cylindrical ends is of all classes. -/
theorem EndSystem.IsSmoothCylMap.isCylMap (h : W.IsSmoothCylMap J.Jtilde a u) (k m : ℕ) : W.IsCylMap J.Jtilde k m a u where
  cont y hy := ⟨(h.smooth y hy).1.continuousAt, (h.smooth y hy).2.continuousAt⟩
  loc y hy := by
    have hn := EndSystem.eventually_notMem hy
    have key : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {R : Type} [TopologicalSpace R] [ChartedSpace F R]
        [IsManifold 𝓘(ℝ, F) ∞ R] {f : X.S → R}, (∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f z) → X.IsHlocNear (F := F) k f y := by
      intro F _ _ _ R _ _ _ f hf
      refine (NodedSurface.isHlocNear_iff (hf.mono fun z hz => hz.continuousAt)).2 (hloc_of_contMDiff k ?_)
      filter_upwards [hf, hf.self_of_nhds.continuousAt.eventually ((isOpen_extChartAt_source (I := 𝓘(ℝ, F)) (f y)).mem_nhds (mem_extChartAt_source (f y)))]
        with z h1 h2
      exact (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at h2)).comp z h1
    exact ⟨key (hn.mono fun z hz => (h.smooth z hz).1), key (hn.mono fun z hz => (h.smooth z hz).2)⟩
  end_ x hx := by
    obtain ⟨φ, A, c, q, h1⟩ := h.exists_end hx
    exact ⟨φ, h1.hol, A, c, q, h1.smooth, h1.per, h1.eq, h1.a_cls k m, fun f hf => h1.u_cls f hf k m⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [DecidableEq ι] in
lemma hatV_eq_tv (q : Q) (v : ℝ × E) : hatV E Φ q v = Ambient.tv Φ q v.1 v.2 := hatV_apply _ _ _

/-- **The space of values of the operator is the space of the `(0,1)`-forms along the map**: `ξ ↦ T(id × Φ) ξ`. -/
theorem mem_forms_map_iff (h : W.IsSmoothCylMap J.Jtilde a u) {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) {ξ : X.S → E2 →L[ℝ] ℝ × E} :
    (fun y => hatV E Φ (u y) ∘L ξ y) ∈ (mapBundle 𝒜 h).forms ℓ m ↔ ξ ∈ W.along J.Jtilde u ℓ m := by
  have hu := (h.isCylMap (max 3 (ℓ + m)) m).target
  have hk : 3 ≤ max 3 (ℓ + m) := le_max_left _ _
  have hkk : ℓ + m ≤ max 3 (ℓ + m) := le_max_right _ _
  have eA : ∀ (q : Q) (v : ℝ × E), 𝒜.A (Φ q) (hatV E Φ q v) = hatV E Φ q (J.Jtilde q v) := fun q v => by
    rw [hatV_eq_tv, hatV_eq_tv]; exact 𝒜.A_tv v.1 v.2
  have eP : ∀ (q : Q) (v : ℝ × E), 𝒜.aP (Φ q) (hatV E Φ q v) = hatV E Φ q v := fun q v => by rw [hatV_eq_tv]; exact 𝒜.aP_tv v.1 v.2
  have eK : ∀ (q : Q) (v : ℝ × E), 𝒜.aK (Φ q) (hatV E Φ q v) = hatV E Φ q (J.Jtilde q v) := fun q v => by rw [𝒜.aK_of (eP q v), eA]
  have h0 : ξ ∈ W.along J.Jtilde u ℓ m ↔ cxRead Φ J.Jtilde u ξ ∈ (W.cxBundle (ι → ℝ)).forms ℓ m :=
    EndSystem.mem_along_iff (J := J.Jtilde) 𝒜.emb J.toCylJ.smooth J.toCylJ.sq hk hℓ hkk hu
  rw [h0]
  constructor
  · intro hξ
    let M : (ι → ℝ) → ℝ × (ι → ℝ) →L[ℝ] Cx (ι → ℝ) := fun v => (𝒜.aP v).prod (-𝒜.aK v)
    have hM : ContDiff ℝ ∞ M := by
      have h1 : M = fun v => ContinuousLinearMap.inl ℝ (ℝ × (ι → ℝ)) (ℝ × (ι → ℝ)) ∘L 𝒜.aP v - ContinuousLinearMap.inr ℝ (ℝ × (ι → ℝ)) (ℝ × (ι → ℝ)) ∘L 𝒜.aK v :=
        funext fun v => ContinuousLinearMap.ext fun w => by
          simp only [M, _root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, _root_.neg_apply, ContinuousLinearMap.inl_apply,
            ContinuousLinearMap.inr_apply, Prod.mk_sub_mk, sub_zero, zero_sub]
      rw [h1]
      exact (contDiff_const.clm_comp 𝒜.contDiff_aP).sub (contDiff_const.clm_comp 𝒜.contDiff_aK)
    have h2 := (hu.coeff hk 𝒜.emb.contMDiff hM).comp_mem_forms (B' := W.cxBundle (ι → ℝ)) hk hℓ hkk (fun y _ v => ?_) hξ
    · convert h2 using 1
      refine funext fun y => ContinuousLinearMap.ext fun v => ?_
      rw [cxRead_apply, embC_apply]
      exact Prod.ext (eP _ _).symm (congrArg Neg.neg (eK _ _).symm)
    · change (𝒜.aP (Φ (u y)) (𝒜.aK (Φ (u y)) v), -𝒜.aK (Φ (u y)) (𝒜.aK (Φ (u y)) v)) = mulI (ι → ℝ) (𝒜.aP (Φ (u y)) v, -𝒜.aK (Φ (u y)) v)
      rw [𝒜.aP_aK, 𝒜.aK_aK, mulI_apply, neg_neg, neg_neg]
  · intro hξ
    let M : (ι → ℝ) → Cx (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) := fun v => (1 / 2 : ℝ) • (𝒜.aP v ∘L ContinuousLinearMap.fst ℝ (ℝ × (ι → ℝ)) (ℝ × (ι → ℝ)) +
      𝒜.aK v ∘L ContinuousLinearMap.snd ℝ (ℝ × (ι → ℝ)) (ℝ × (ι → ℝ)))
    have hM : ContDiff ℝ ∞ M := ((𝒜.contDiff_aP.clm_comp contDiff_const).add (𝒜.contDiff_aK.clm_comp contDiff_const)).const_smul (1 / 2 : ℝ)
    have eM : ∀ v (z : Cx (ι → ℝ)), M v z = (1 / 2 : ℝ) • (𝒜.aP v z.1 + 𝒜.aK v z.2) := fun v z => rfl
    have h2 := (hu.coeff hk 𝒜.emb.contMDiff hM).comp_mem_forms (B := W.cxBundle (ι → ℝ)) (B' := mapBundle 𝒜 h) hk hℓ hkk (fun y _ v => ?_) hξ
    · convert h2 using 1
      refine funext fun y => ContinuousLinearMap.ext fun v => ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, eM, cxRead_apply, embC_apply, map_neg, eP, eK,
        show J.Jtilde (u y) (J.Jtilde (u y) (ξ y v)) = -ξ y v from J.toCylJ.sq _ _, map_neg, neg_neg, ← two_smul ℝ, smul_smul]
      norm_num
    · change M (Φ (u y)) (mulI (ι → ℝ) v) = 𝒜.aK (Φ (u y)) (M (Φ (u y)) v)
      rw [eM, eM, mulI_apply, map_smul, map_add, 𝒜.aK_aP, 𝒜.aK_aK, map_neg, add_comm]

/-- All elements of the space of values are of this kind, for exactly one form `ξ`. -/
theorem existsUnique_form (h : W.IsSmoothCylMap J.Jtilde a u) {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) {η : X.S → E2 →L[ℝ] ℝ × (ι → ℝ)} (hη : η ∈ (mapBundle 𝒜 h).forms ℓ m) :
    ∃! ξ, ξ ∈ W.along J.Jtilde u ℓ m ∧ (fun y => hatV E Φ (u y) ∘L ξ y) = η := by
  have hinj : ∀ q, Injective (hatV E Φ q) := fun q v w hvw => by
    rw [hatV_eq_tv, hatV_eq_tv] at hvw
    obtain ⟨h1, h2⟩ := Prod.mk.inj (show (v.1, tanMap E Φ q v.2) = (w.1, tanMap E Φ q w.2) from hvw)
    exact Prod.ext h1 (𝒜.injective_tan q h2)
  have key : ∀ y, ∃ e : E2 →L[ℝ] ℝ × E, hatV E Φ (u y) ∘L e = η y := fun y => by
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (hatV E Φ (u y) : ℝ × E →ₗ[ℝ] ℝ × (ι → ℝ)) (LinearMap.ker_eq_bot.2 (hinj _))
    refine ⟨LinearMap.toContinuousLinearMap (g ∘ₗ (η y : E2 →ₗ[ℝ] ℝ × (ι → ℝ))), ContinuousLinearMap.ext fun v => ?_⟩
    obtain ⟨w, hw⟩ : ∃ w : ℝ × E, η y v = hatV E Φ (u y) w := by
      by_cases hy : y ∈ W.pts
      · exact ⟨0, by rw [hη.1.zero y hy, map_zero]; rfl⟩
      · obtain ⟨b, w, hw⟩ := 𝒜.exists_tv_of (hη.1.proj hy v)
        exact ⟨(b, w), by rw [hatV_eq_tv]; exact hw⟩
    change hatV E Φ (u y) (g (η y v)) = η y v
    rw [hw]
    exact congrArg _ (LinearMap.congr_fun hg w)
  choose ξ hξ using key
  refine ⟨ξ, ⟨(mem_forms_map_iff 𝒜 h hℓ).1 (by rw [show (fun y => hatV E Φ (u y) ∘L ξ y) = η from funext hξ]; exact hη), funext hξ⟩, fun ξ' h' => ?_⟩
  refine funext fun y => ContinuousLinearMap.ext fun v => hinj (u y) ?_
  exact congrArg (fun T : E2 →L[ℝ] ℝ × (ι → ℝ) => T v) ((congrFun h'.2 y).trans (hξ y).symm)

end Map

/-! ## 4. Buildings -/

namespace Building

variable [T2Space Q] {d : WeightSequence J} {α : Building H 3 (d.δ 0).δ}

theorem isSmoothCylMap (hl : ∀ m, α.IsLevel d m) : (α.ends d).IsSmoothCylMap J.Jtilde α.data.a α.data.u := BuildingData.IsBuilding.isSmoothCylMap hl _

theorem hasOrbitEnds (hl : ∀ m, α.IsLevel d m) : HasOrbitEnds (α.ends d) J α.data.a α.data.u := BuildingData.IsBuilding.hasOrbitEnds hl _

/-- **The linearized operator of a building of all classes has asymptotic forms at all punctures**; the weights of any sequence as in Definition 18.21 are
admissible. -/
theorem isAsymptotic (𝒜 : Ambient J Φ) (hl : ∀ m, α.IsLevel d m) :
    (mapBundle 𝒜 (isSmoothCylMap hl)).IsAsymptotic (mapTerm 𝒜 α.data.a α.data.u) := isAsymptotic_mapBundle 𝒜 _ (hasOrbitEnds hl)

/-- **The linearized operator of a building is sc-Fredholm.** The building `α`, of any height and on any noded surface, is of class `(3 + m, δ_m)` for all `m`.
The operator is `(z, h) ↦ ½ (P∇(h + X_z) + K∇(h + X_z) j) + A (h + X_z)`, where `X_z` has the limit `(b_x, λ_x (Φ ∘ q_x)'(t))`, `(b, λ) = R z`, at the
puncture `x`; `R = id` gives all constants. The index does not depend on the level. -/
theorem isScFredholm_linearized (𝒜 : Ambient J Φ) (hl : ∀ m, α.IsLevel d m) [Fintype (α.ends d).Γ] (D : PunctChoice (α.ends d) J α.data.a α.data.u) {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] (R : C →ₗ[ℝ] (α.ends d).Γ → ℝ × ℝ) :
    Polyfold.IsScFredholm (((D.fields 𝒜 (isSmoothCylMap hl)).compLin R).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ) ∧
      ∀ m, (((D.fields 𝒜 (isSmoothCylMap hl)).compLin R).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m).IsFredholm ∧
        fredholmIndex (((D.fields 𝒜 (isSmoothCylMap hl)).compLin R).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m) =
          fredholmIndex (((D.fields 𝒜 (isSmoothCylMap hl)).compLin R).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ 0) :=
  isScFredholm_map 𝒜 _ (hasOrbitEnds hl) D hℓ R

end Building

/-! ## 5. An example -/

open Ellipsoid in
/-- **An example**: over `S³`, with the non-degenerate structure of an ellipsoid with irrational `b`, a building of height two with an interface pair over an
orbit with covering number `2`. Its linearized operator, with all constants at the punctures, is sc-Fredholm. -/
theorem exists_linearized_height_two {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (d : WeightSequence (ellCJ hb)) (α : Building (ellSH hb) 3 (d.δ 0).δ) (P : orbits (ellSH hb)) (z z' : α.dom.S) (N : ℕ) (Φ : S3 → Fin N → ℝ)
      (𝒜 : Ambient (ellCJ hb) Φ) (h : (α.ends d).IsSmoothCylMap (ellCJ hb).Jtilde α.data.a α.data.u) (_ : Fintype (α.ends d).Γ)
      (D : PunctChoice (α.ends d) (ellCJ hb) α.data.a α.data.u),
      α.data.top = 1 ∧ α.data.IsIface z z' ∧ P.1.k = 2 ∧ α.data.orbit z = some P ∧ α.data.orbit z' = some P ∧ (∀ m, α.IsLevel d m) ∧
        Polyfold.IsScFredholm ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) le_rfl) := by
  obtain ⟨d⟩ := exists_weightSequence (ellCJ hb) (isNondegenerate_ell hb hirr)
  let P : orbits (ellSH hb) := ⟨circOrb hb 2 one_le_two, isReebOrbit_circle hb 2 one_le_two⟩
  let γ : EmbeddedLoop R3 S3 := ⟨circ b, isEmbeddedLoop_circ hb⟩
  have hγ : γ ∈ P.1.reps := rfl
  let α : Building (ellSH hb) 3 (d.δ 0).δ := towerBuilding (γ.1 0) 1 hγ le_rfl _
  have hl : ∀ m, α.IsLevel d m := fun m => isBuilding_tower (γ.1 0) 1 hγ (by omega) (d.δ m).δ
  have h1 : α.data.orbit (cp 0 zeroS) = some P := tower_orbit P γ (γ.1 0) 1 ((tower_punct P γ (γ.1 0) 1 _).2 ⟨0, Or.inl rfl⟩)
  have h2 : α.data.orbit (cp 1 inftyS) = some P := tower_orbit P γ (γ.1 0) 1 ((tower_punct P γ (γ.1 0) 1 _).2 ⟨1, Or.inr rfl⟩)
  obtain ⟨N, Φ, hΦ⟩ := HasProperEmbedding.exists_emb (E := R3) (Q := S3)
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient (ellCJ hb) (hΦ.linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ))
  have h := Building.isSmoothCylMap hl
  obtain ⟨D⟩ := nonempty_punctChoice h
  let i : Fintype (α.ends d).Γ := (α.ends d).finite.fintype
  exact ⟨d, α, P, cp 0 zeroS, cp 1 inftyS, N, _, 𝒜, h, i, D, rfl, (tower_iface P γ (γ.1 0) 1 _ _).2 ⟨0, rfl, rfl⟩, rfl, h1, h2, hl,
    (EndSystem.EndBundle.EndFields.isScFredholm_of_ends _ _ _ le_rfl (Building.isAsymptotic 𝒜 hl)).1⟩

end SFT
