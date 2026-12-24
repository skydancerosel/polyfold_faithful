import GWMemoir.General.DomainFamilyDiscMaps

/-!
# Twisting the necks

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, pp. 19–20: the freezing of the gluing parameters.

Let `c₀` be a plumbing parameter on a noded surface `S` with a small disk structure.  For `c` near `c₀` there
is a diffeomorphism `Φ_c` of `S`, the identity outside of the discs at the pairs with `c₀ ≠ 0`, which carries
the gluing relation `z_x z_y = c₀` to the relation `z_x z_y = c`.

## Main results

* `Intertwines.comp`, `Intertwines.cancel`, `intertwines_pull`: calculus of holomorphic maps.
* `TwistFamily`, **`exists_twistFamily`**: the diffeomorphisms `Φ_c`.
* `PlumbingPar.frozen`: the parameter `c` at the pairs with `c₀ ≠ 0`, and `0` at the others;
  **`TwistFamily.carries`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure

/-! ## 1. Holomorphic maps -/

section Intertwine

variable {M N R : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
  [TopologicalSpace N] [ChartedSpace E2 N] [IsManifold 𝓘(ℝ, E2) ∞ N]
  [TopologicalSpace R] [ChartedSpace E2 R] [IsManifold 𝓘(ℝ, E2) ∞ R]
  {K : AlmostComplexStructure E2 N} {κ : AlmostComplexStructure E2 M} {μ : AlmostComplexStructure E2 R}
  {θ : N → M} {χ : M → R} {y : N}

/-- An injective differential. -/
def Immersive (θ : N → M) (y : N) : Prop :=
  ∃ T : E2 →L[ℝ] E2, HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) θ y T ∧ Injective T

lemma Immersive.congr {θ' : N → M} (h : Immersive θ y) (e : θ' =ᶠ[𝓝 y] θ) : Immersive θ' y := by
  obtain ⟨T, h1, h2⟩ := h
  exact ⟨T, h1.congr_of_eventuallyEq e, h2⟩

lemma Immersive.comp (h' : Immersive χ (θ y)) (h : Immersive θ y) : Immersive (fun z => χ (θ z)) y := by
  obtain ⟨T, h1, h2⟩ := h
  obtain ⟨S, h3, h4⟩ := h'
  exact ⟨S.comp T, h3.comp y h1, h4.comp h2⟩

lemma immersive_id : Immersive (fun z : N => z) y :=
  ⟨ContinuousLinearMap.id ℝ E2, hasMFDerivAt_id y, fun _ _ h => h⟩

lemma immersive_diffeo (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) N M ∞) : Immersive g y :=
  ⟨mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y, (g.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt,
    (g.mfderivToContinuousLinearEquiv (by simp) y).injective⟩

/-- A map with a left inverse is immersive. -/
lemma Immersive.of_comp (hθ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) θ y)
    (hχ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) χ (θ y)) (h : Immersive (fun z => χ (θ z)) y) :
    Immersive θ y := by
  obtain ⟨T, h1, h2⟩ := h
  refine ⟨mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) θ y, hθ.hasMFDerivAt, fun v w hvw => h2 ?_⟩
  have h3 := hasMFDerivAt_unique h1 (hχ.hasMFDerivAt.comp y hθ.hasMFDerivAt)
  have h4 : ∀ u : E2, T u = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) χ (θ y) : E2 →L[ℝ] E2)
      ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) θ y : E2 →L[ℝ] E2) u) := fun u =>
    congrArg (fun S : E2 →L[ℝ] E2 => S u) h3
  rw [h4, h4]
  exact congrArg _ hvw

lemma Intertwines.mdifferentiableAt (h : Intertwines K κ θ y) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) θ y := by
  obtain ⟨T, h1, -⟩ := h; exact h1.mdifferentiableAt

lemma intertwines_id : Intertwines K K (fun z => z) y :=
  ⟨ContinuousLinearMap.id ℝ E2, hasMFDerivAt_id y, fun _ => rfl⟩

lemma Intertwines.comp (h' : Intertwines κ μ χ (θ y)) (h : Intertwines K κ θ y) :
    Intertwines K μ (fun z => χ (θ z)) y := by
  obtain ⟨T, h1, h2⟩ := h
  obtain ⟨S, h3, h4⟩ := h'
  exact ⟨S.comp T, h3.comp y h1, fun v => by
    rw [ContinuousLinearMap.comp_apply, h2, h4]; rfl⟩

/-- If `χ ∘ θ` and `χ` are holomorphic, `χ` immersive, then `θ` is holomorphic. -/
lemma Intertwines.cancel (h : Intertwines K μ (fun z => χ (θ z)) y) (h' : Intertwines κ μ χ (θ y))
    (hi : Immersive χ (θ y)) (hθ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) θ y) : Intertwines K κ θ y := by
  obtain ⟨T, h1, h2⟩ := h
  obtain ⟨S, h3, h4⟩ := h'
  obtain ⟨S', h5, h6⟩ := hi
  have e1 : S' = S := hasMFDerivAt_unique h5 h3
  rw [e1] at h6
  let D : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) θ y
  have h7 : ∀ u, T u = S (D u) := fun u =>
    congrArg (fun S : E2 →L[ℝ] E2 => S u) (hasMFDerivAt_unique h1 (h3.comp y hθ.hasMFDerivAt))
  refine ⟨D, hθ.hasMFDerivAt, fun v => h6 ?_⟩
  rw [← h7, h2, h4, h7]

/-- The structure pulled back by a diffeomorphism. -/
lemma intertwines_pull (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) N M ∞) (κ : AlmostComplexStructure E2 M) (y : N) :
    Intertwines (pushJ g.symm κ) κ g y := by
  have hg := (g.contMDiffAt (x := y)).mdifferentiableAt (n := ∞) (by simp)
  have hg' := (g.symm.contMDiffAt (x := g y)).mdifferentiableAt (n := ∞) (by simp)
  refine ⟨mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y, hg.hasMFDerivAt, fun v => ?_⟩
  let A : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y
  let B : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.symm (g y)
  have h1 : ∀ w, A (B w) = w := fun w => by
    have a1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (g.symm (g y)) A := by
      rw [g.symm_apply_apply]; exact hg.hasMFDerivAt
    have a2 := a1.comp (g y) hg'.hasMFDerivAt
    have a4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g ∘ g.symm) (g y)
        (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E2) (g y))) :=
      (hasMFDerivAt_id (g y)).congr_of_eventuallyEq (Eventually.of_forall fun q => g.apply_symm_apply q)
    exact congrArg (fun T : E2 →L[ℝ] E2 => T w) (hasMFDerivAt_unique a2 a4)
  change A (B (κ.J (g y) (A v))) = κ.J (g y) (A v)
  exact h1 _

/-- The structure on the source is determined by a holomorphic immersion. -/
lemma Intertwines.unique {K' : AlmostComplexStructure E2 N} (h : Intertwines K κ θ y)
    (h' : Intertwines K' κ θ y) (hi : Immersive θ y) : K.J y = K'.J y := by
  obtain ⟨T, h1, h2⟩ := h
  obtain ⟨S, h3, h4⟩ := h'
  obtain ⟨R, h5, h6⟩ := hi
  obtain rfl : R = T := hasMFDerivAt_unique h5 h1
  obtain rfl : R = S := hasMFDerivAt_unique h5 h3
  ext1 v
  exact h6 ((h2 v).trans (h4 v).symm)

/-- The structure on the target is determined by a holomorphic immersion. -/
lemma Intertwines.unique_target {κ' : AlmostComplexStructure E2 M} (h : Intertwines K κ θ y)
    (h' : Intertwines K κ' θ y) (hi : Immersive θ y) : κ.J (θ y) = κ'.J (θ y) := by
  obtain ⟨T, h1, h2⟩ := h
  obtain ⟨S, h3, h4⟩ := h'
  obtain ⟨R, h5, h6⟩ := hi
  obtain rfl : R = T := hasMFDerivAt_unique h5 h1
  obtain rfl : R = S := hasMFDerivAt_unique h5 h3
  ext1 v
  obtain ⟨w, rfl⟩ := (LinearMap.injective_iff_surjective (f := (R : E2 →ₗ[ℝ] E2))).1 h6 v
  exact (h2 w).symm.trans (h4 w)

/-- Structures which agree at the point. -/
lemma Intertwines.congr_source {K' : AlmostComplexStructure E2 N} (h : Intertwines K κ θ y)
    (e : K'.J y = K.J y) : Intertwines K' κ θ y := by
  obtain ⟨T, h1, h2⟩ := h
  exact ⟨T, h1, fun v => by rw [e]; exact h2 v⟩

lemma Intertwines.congr_target {κ' : AlmostComplexStructure E2 M} (h : Intertwines K κ θ y)
    (e : κ'.J (θ y) = κ.J (θ y)) : Intertwines K κ' θ y := by
  obtain ⟨T, h1, h2⟩ := h
  exact ⟨T, h1, fun v => by rw [e]; exact h2 v⟩

end Intertwine

/-! ## 2. The diffeomorphisms -/

variable {m : ℕ} {X : NodalSurface m}

/-- **The twists of the necks.**  The parameter `w` stands for the values `c(e)` of a plumbing parameter. -/
structure TwistFamily (𝒟 : SmallDiskStructure X) (c₀ : PlumbingPar X) where
  Φ : (X.nodes → ℂ) → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞
  V : Set (X.nodes → ℂ)
  isOpen : IsOpen V
  mem : c₀.1 ∈ V
  smooth : ∀ w ∈ V, ∀ p, ContMDiffAt (𝓘(ℝ, X.nodes → ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
    (fun q : (X.nodes → ℂ) × X.S => Φ q.1 q.2) (w, p)
  ne : ∀ w ∈ V, ∀ x : nodalPts X, c₀.at' x ≠ 0 → w (nodeOf x) ≠ 0
  disc : ∀ w ∈ V, ∀ (x : nodalPts X) (p : X.S), c₀.at' x ≠ 0 → p ∈ 𝒟.cdisk x 1 →
    Φ w p ∈ 𝒟.cdisk x 1 ∧
      𝒟.chart x (Φ w p) = twistMap ‖c₀.at' x‖ (Complex.log (w (nodeOf x) / c₀.at' x)) (𝒟.chart x p)
  off : ∀ w p, (∀ x, c₀.at' x ≠ 0 → p ∉ 𝒟.cdisk x 1) → Φ w p = p
  base : ∀ p, Φ c₀.1 p = p

/-- **Existence of the twists.** -/
theorem exists_twistFamily (𝒟 : SmallDiskStructure X) (c₀ : PlumbingPar X) : Nonempty (TwistFamily 𝒟 c₀) := by
  classical
  let ι := {x : nodalPts X // c₀.at' x ≠ 0}
  let φ : ι → OpenPartialHomeomorph X.S ℂ := fun i => 𝒟.chart i.1
  have hφs : ∀ i, SmoothChart (φ i) := fun i => ⟨(𝒟.hol i.1).smooth, (𝒟.hol i.1).smooth_symm⟩
  have hd : DisjointDiscs φ := ⟨fun i => 𝒟.target i.1, fun i j p h1 h2 h3 h4 =>
    Subtype.ext (eq_of_mem (𝒟 := 𝒟) (p := p) ⟨h1, h2⟩ ⟨h3, h4⟩)⟩
  have hr0 : ∀ i : ι, 0 < ‖c₀.at' i.1‖ := fun i => norm_pos_iff.2 i.2
  have hr1 : ∀ i : ι, ‖c₀.at' i.1‖ < 1 := fun i => c₀.norm_lt i.1
  have hex : ∀ i : ι, ∃ e : ℂ → ℂ ≃ₜ ℂ, (∀ᶠ ℓ in 𝓝 0, ∀ z, e ℓ z = twistMap ‖c₀.at' i.1‖ ℓ z) ∧
      (∀ p, ContDiff ℝ ∞ (e p)) ∧ (∀ p, ContDiff ℝ ∞ (e p).symm) ∧ ∀ p z, 1 ≤ ‖z‖ → e p z = z := fun i => by
    obtain ⟨e, h1, h2⟩ := exists_homeomorph_family (P := ℂ)
      (g := fun q => twistMap ‖c₀.at' i.1‖ q.1 q.2 - q.2) (p₀ := 0)
      ((contDiff_twistMap (hr1 i) (hr0 i)).sub contDiff_snd)
      (fun z => by simp only [twistMap_zero, sub_self])
      (fun p z hz => by simp only [twistMap_of_one_le (hr1 i) (hr0 i) p hz, sub_self])
    exact ⟨e, h1.mono fun ℓ h z => by rw [h z]; ring, h2⟩
  choose e he1 he2 he3 he4 using hex
  let ell : ι → (X.nodes → ℂ) → ℂ := fun i w => Complex.log (w (nodeOf i.1) / c₀.at' i.1)
  have hell0 : ∀ i, ell i c₀.1 = 0 := fun i => by
    change Complex.log (c₀.at' i.1 / c₀.at' i.1) = 0
    rw [div_self i.2, Complex.log_one]
  -- the conditions on the parameter
  have hs : ∀ i : ι, ∀ᶠ w in 𝓝 c₀.1, w (nodeOf i.1) ≠ 0 ∧ w (nodeOf i.1) / c₀.at' i.1 ∈ Complex.slitPlane :=
    fun i => by
      have h1 : Continuous fun w : X.nodes → ℂ => w (nodeOf i.1) := continuous_apply _
      have h2 : Continuous fun w : X.nodes → ℂ => w (nodeOf i.1) / c₀.at' i.1 := h1.div_const _
      refine (h1.continuousAt.eventually (isOpen_ne.mem_nhds i.2)).and
        (h2.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds ?_))
      change c₀.at' i.1 / c₀.at' i.1 ∈ _
      rw [div_self i.2]; exact Complex.one_mem_slitPlane
  have hsm : ∀ (i : ι) (w : X.nodes → ℂ), w (nodeOf i.1) / c₀.at' i.1 ∈ Complex.slitPlane → ContDiffAt ℝ ∞ (ell i) w :=
    fun i w hw => by
      have h1 : ContDiffAt ℝ ∞ (fun w : X.nodes → ℂ => w (nodeOf i.1) / c₀.at' i.1) w :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X.nodes => ℂ)
          (nodeOf i.1)).contDiff.contDiffAt.div_const _
      exact ((Complex.contDiffAt_log (n := ∞) hw).restrict_scalars ℝ).comp w h1
  have hall : ∀ᶠ w in 𝓝 c₀.1, ∀ i : ι, (w (nodeOf i.1) ≠ 0 ∧ w (nodeOf i.1) / c₀.at' i.1 ∈ Complex.slitPlane) ∧
      ∀ z, e i (ell i w) z = twistMap ‖c₀.at' i.1‖ (ell i w) z := by
    refine eventually_all.2 fun i => (hs i).and ?_
    have h1 : ContinuousAt (ell i) c₀.1 := (hsm i _ (hs i).self_of_nhds.2).continuousAt
    rw [ContinuousAt, hell0] at h1
    exact h1.eventually (he1 i)
  obtain ⟨V, hV, hVo, hV0⟩ := _root_.eventually_nhds_iff.1 hall
  refine ⟨⟨fun w => discDiffeo hd hφs (fun i => e i (ell i w)) (fun i => he4 i _) (fun i => he2 i _)
    (fun i => he3 i _), V, hVo, hV0, fun w hw p => ?_, fun w hw x hx => (hV w hw ⟨x, hx⟩).1.1,
    fun w hw x p hx hp => ?_, fun w p hp => ?_, fun p => ?_⟩⟩
  · refine contMDiffAt_discsMap hd hφs (e := fun w i => e i (ell i w)) (fun w i => he4 i _)
      (fun w i z => norm_le_of_support (he4 i _)) (fun i z => ?_) p
    have h1 : ContDiffAt ℝ ∞ (fun q : (X.nodes → ℂ) × ℂ => twistMap ‖c₀.at' i.1‖ (ell i q.1) q.2) (w, z) :=
      ContDiffAt.comp (w, z) (g := fun q : ℂ × ℂ => twistMap ‖c₀.at' i.1‖ q.1 q.2)
        (f := fun q : (X.nodes → ℂ) × ℂ => (ell i q.1, q.2))
        (contDiff_twistMap (hr1 i) (hr0 i)).contDiffAt
        ((ContDiffAt.comp (w, z) (g := ell i) (f := Prod.fst) (hsm i w (hV w hw i).1.2)
          contDiffAt_fst).prodMk contDiffAt_snd)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_fst (p := (w, z))).eventually (hVo.mem_nhds hw)] with q hq
    exact (hV _ hq i).2 _
  · have h1 := discsMap_mem hd (e := fun i => e i (ell i w)) (fun i => he4 i _) (i := ⟨x, hx⟩) (p := p)
      hp.1 hp.2
    refine ⟨⟨h1.1, ?_⟩, ?_⟩
    · exact (congrArg norm h1.2).trans_le (norm_le_of_support (he4 ⟨x, hx⟩ _) hp.2)
    · exact h1.2.trans ((hV w hw ⟨x, hx⟩).2 _)
  · exact discsMap_of_notMem (φ := φ) (fun i => e i (ell i w)) fun i hi => hp i.1 i.2 hi
  · change discsMap φ (fun i => e i (ell i c₀.1)) p = p
    by_cases h : ∃ i : ι, p ∈ (φ i).source ∧ ‖φ i p‖ ≤ 1
    · obtain ⟨i, h1, h2⟩ := h
      rw [discsMap_of_mem hd _ h1 h2, (hV _ hV0 i).2, hell0, twistMap_zero, (φ i).left_inv h1]
    · exact discsMap_of_notMem (φ := φ) _ fun i hi => h ⟨i, hi⟩

/-- The parameter `c` at the pairs with `c₀ ≠ 0`, and `0` at the others. -/
def PlumbingPar.frozen (c₀ c : PlumbingPar X) : PlumbingPar X :=
  open Classical in ⟨fun e => if c₀.1 e = 0 then 0 else c.1 e, fun e => by
    beta_reduce
    split_ifs
    · simp
    · exact c.2 e⟩

lemma PlumbingPar.frozen_of_ne {c₀ c : PlumbingPar X} {x : nodalPts X} (h : c₀.at' x ≠ 0) :
    (c₀.frozen c).at' x = c.at' x := if_neg h

lemma PlumbingPar.frozen_of_eq {c₀ c : PlumbingPar X} {x : nodalPts X} (h : c₀.at' x = 0) :
    (c₀.frozen c).at' x = 0 := if_pos h

namespace TwistFamily

variable {𝒟 : SmallDiskStructure X} {c₀ : PlumbingPar X} (T : TwistFamily 𝒟 c₀)

/-- The set of the parameters, as a subset of the plumbing parameters. -/
lemma eventually_mem : ∀ᶠ c : PlumbingPar X in 𝓝 c₀, c.1 ∈ T.V :=
  continuous_subtype_val.continuousAt.eventually (T.isOpen.mem_nhds T.mem)

variable {T}
variable {w : X.nodes → ℂ} (hw : w ∈ T.V) {x : nodalPts X} {p q : X.S}

include hw in
/-- The discs at the frozen pairs are preserved. -/
lemma mem_cdisk_iff (hx : c₀.at' x ≠ 0) : T.Φ w p ∈ 𝒟.cdisk x 1 ↔ p ∈ 𝒟.cdisk x 1 := by
  refine ⟨fun h => ?_, fun h => (T.disc w hw x p hx h).1⟩
  by_cases h1 : ∃ y, c₀.at' y ≠ 0 ∧ p ∈ 𝒟.cdisk y 1
  · obtain ⟨y, h2, h3⟩ := h1
    have := eq_of_mem h (T.disc w hw y p h2 h3).1
    rwa [this]
  · push Not at h1
    rwa [T.off w p h1] at h

include hw in
/-- The discs at the other pairs do not move. -/
lemma apply_unfrozen (hx : c₀.at' x = 0) (hp : p ∈ 𝒟.cdisk x 1) : T.Φ w p = p :=
  T.off w p fun y hy h => hy (by rwa [eq_of_mem h hp])

include hw in
lemma mem_cdisk_iff_unfrozen (hx : c₀.at' x = 0) : T.Φ w p ∈ 𝒟.cdisk x 1 ↔ p ∈ 𝒟.cdisk x 1 := by
  refine ⟨fun h => ?_, fun h => by rwa [apply_unfrozen hw hx h]⟩
  have h1 : T.Φ w p = p := T.off w p fun y hy h2 =>
    hy (by rwa [eq_of_mem ((mem_cdisk_iff hw hy).2 h2) h])
  rwa [h1] at h

section Disc

variable (hx : c₀.at' x ≠ 0)

include hw hx

lemma twist_exp : c₀.at' x * Complex.exp (Complex.log (w (nodeOf x) / c₀.at' x)) = w (nodeOf x) := by
  rw [Complex.exp_log (div_ne_zero (T.ne w hw x hx) hx), mul_div_cancel₀ _ hx]

/-- The small disc `|z_x| ≤ |c₀|` is mapped onto the disc `|z_x| ≤ |c|`. -/
lemma mem_small_cdisk_iff :
    T.Φ w p ∈ 𝒟.cdisk x ‖w (nodeOf x)‖ ↔ p ∈ 𝒟.cdisk x ‖c₀.at' x‖ := by
  have hr1 := c₀.norm_lt x
  have hexp : ‖c₀.at' x‖ * ‖Complex.exp (Complex.log (w (nodeOf x) / c₀.at' x))‖ = ‖w (nodeOf x)‖ := by
    rw [← norm_mul, twist_exp hw hx]
  constructor
  · intro h
    -- the point is the image of a point of the small disc
    set ζ := 𝒟.chart x (T.Φ w p) with hζ
    set ζ' := ζ * (Complex.exp (Complex.log (w (nodeOf x) / c₀.at' x)))⁻¹ with hζ'
    have h0 : 0 < ‖Complex.exp (Complex.log (w (nodeOf x) / c₀.at' x))‖ :=
      norm_pos_iff.2 (Complex.exp_ne_zero _)
    have h1 : ‖ζ'‖ ≤ ‖c₀.at' x‖ := by
      rw [hζ', norm_mul, norm_inv, mul_inv_le_iff₀ h0, hexp]; exact h.2
    have h2 := T.disc w hw x (𝒟.pt x ζ') hx (pt_mem_cdisk (h1.trans hr1.le) (h1.trans hr1.le))
    rw [chart_pt (h1.trans hr1.le), twistMap_of_le hr1 _ h1, hζ', inv_mul_cancel_right₀ (Complex.exp_ne_zero _)] at h2
    have h3 : T.Φ w (𝒟.pt x ζ') = T.Φ w p := chart_injOn x h2.1.1 h.1 h2.2
    rw [← (T.Φ w).injective h3]
    exact pt_mem_cdisk (h1.trans hr1.le) h1
  · intro h
    have h1 := T.disc w hw x p hx (cdisk_mono hr1.le h)
    refine ⟨h1.1.1, ?_⟩
    rw [h1.2, twistMap_of_le hr1 _ h.2, norm_mul, ← hexp]
    exact mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)

/-- The open discs are preserved. -/
lemma mem_disk_iff : T.Φ w p ∈ 𝒟.disk x 1 ↔ p ∈ 𝒟.disk x 1 := by
  have key : ∀ p, p ∈ 𝒟.cdisk x 1 → ‖𝒟.chart x p‖ = 1 → T.Φ w p = p := fun p hp h => by
    have h1 := T.disc w hw x p hx hp
    rw [twistMap_of_one_le (c₀.norm_lt x) (norm_pos_iff.2 hx) _ h.ge] at h1
    exact chart_injOn x h1.1.1 hp.1 h1.2
  constructor
  · intro h
    have h1 := (mem_cdisk_iff hw hx).1 (disk_subset_cdisk x 1 h)
    refine ⟨h1.1, lt_of_le_of_ne h1.2 fun h2 => ?_⟩
    rw [key p h1 h2] at h
    exact h.2.ne h2
  · intro h
    have h1 := (T.disc w hw x p hx (disk_subset_cdisk x 1 h)).1
    refine ⟨h1.1, lt_of_le_of_ne h1.2 fun h2 => ?_⟩
    have h3 : T.Φ w p = p := (T.Φ w).injective (key _ h1 h2)
    rw [h3] at h2
    exact h.2.ne h2

end Disc

/-- **The twist carries the relation for `c₀` to the relation for `c`** at the frozen pairs. -/
lemma relAt_iff {c : PlumbingPar X} (hc : c.1 ∈ T.V) (hx : c₀.at' x ≠ 0) :
    𝒟.RelAt c x (T.Φ c.1 p) (T.Φ c.1 q) ↔ 𝒟.RelAt c₀ x p q := by
  have hx' : c₀.at' (partner x) ≠ 0 := by rwa [c₀.at_partner]
  have hr1 := c₀.norm_lt x
  have hr0 := norm_pos_iff.2 hx
  have fwd : ∀ p q, 𝒟.RelAt c₀ x p q → 𝒟.RelAt c x (T.Φ c.1 p) (T.Φ c.1 q) := by
    intro p q h
    refine ⟨T.ne _ hc x hx, (mem_disk_iff hc hx).2 h.2.1, (mem_disk_iff hc hx').2 h.2.2.1, ?_⟩
    rw [(T.disc _ hc x p hx (disk_subset_cdisk _ _ h.2.1)).2,
      (T.disc _ hc (partner x) q hx' (disk_subset_cdisk _ _ h.2.2.1)).2, c₀.at_partner, nodeOf_partner,
      twistMap_mul hr1 hr0 _ (by rw [h.2.2.2]), h.2.2.2]
    exact twist_exp hc hx
  refine ⟨fun h => ?_, fwd p q⟩
  have hp := (mem_disk_iff hc hx).1 h.2.1
  have h1 : p ∉ 𝒟.cdisk x ‖c₀.at' x‖ := fun h1 => by
    have h2 := (mem_small_cdisk_iff hc hx).2 h1
    exact not_lt.2 h2.2 h.lt_norm
  have h2 : ‖c₀.at' x‖ < ‖𝒟.chart x p‖ := not_le.1 fun h3 => h1 ⟨hp.1, h3⟩
  have h3 := relAt_trans hx hp h2
  have h4 := fwd _ _ h3
  have h5 : T.Φ c.1 (𝒟.trans c₀ x p) = T.Φ c.1 q := by rw [h4.eq_trans, h.eq_trans]
  rwa [(T.Φ c.1).injective h5] at h3

/-- **The diffeomorphism `Φ_c` carries the gluing relation of `c₀` to the one of `c`**, at the frozen
pairs. -/
theorem carries {c : PlumbingPar X} (hc : c.1 ∈ T.V) :
    GluingRel.Carries (𝒟.plumb c₀) (𝒟.plumb (c₀.frozen c)) (T.Φ c.1) where
  dom p := by
    change (∀ x, _ → _) ↔ (∀ x, _ → _)
    refine forall_congr' fun x => ?_
    by_cases hx : c₀.at' x = 0
    · rw [PlumbingPar.frozen_of_eq hx, hx]
      exact ⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
    · rw [PlumbingPar.frozen_of_ne hx]
      have h1 : c.at' x ≠ 0 := T.ne _ hc x hx
      have h2 := mem_small_cdisk_iff hc hx (p := p)
      exact ⟨fun h _ h3 => h h1 (h2.2 h3), fun h _ h3 => h hx (h2.1 h3)⟩
  rel p q := by
    constructor
    · rintro ⟨x, h⟩
      have hx : c₀.at' x ≠ 0 := fun h0 => h.1 (PlumbingPar.frozen_of_eq h0)
      refine ⟨x, (relAt_iff hc hx).1 ?_⟩
      obtain ⟨-, h2, h3, h4⟩ := h
      rw [PlumbingPar.frozen_of_ne hx] at h4
      exact ⟨T.ne _ hc x hx, h2, h3, h4⟩
    · rintro ⟨x, h⟩
      obtain ⟨h1, h2, h3, h4⟩ := (relAt_iff hc h.1).2 h
      exact ⟨x, by rwa [PlumbingPar.frozen_of_ne h.1], h2, h3, by rwa [PlumbingPar.frozen_of_ne h.1]⟩

end TwistFamily

end GWMemoir.General
