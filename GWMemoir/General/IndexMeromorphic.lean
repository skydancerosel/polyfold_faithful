import GWMemoir.General.IndexGermOrder
import GWMemoir.P1Sol6

/-!
# A meromorphic trivialization of a holomorphic bundle on a closed surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11): the
global part of the comparison of a holomorphic bundle with the trivial one.

* `FrameSystem.polar`: the sections with poles of order `k` at the points of `T`.
* **`FrameSystem.exists_polar_section`**: if the cokernel of `D` is finite-dimensional, then for some
  `N` there is, for every vector `c`, a holomorphic section off `T` with leading term
  `w^(-N) c` at every point of `T`.
* `MeroFrame 𝔤 T' M Q d`: a meromorphic trivialization `M` of the system, with germs `Q` and orders
  `d`; **`FrameSystem.exists_meroFrame`**: it exists when `T` meets every component.
* `constSys T`: the trivial bundle; **`MeroFrame.index_eq`**: the index of the system is the index of
  the trivial bundle plus the sum of the orders.
* `exists_finset_meets`: a finite set which meets every component.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Polyfold

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [CompleteSpace W]

namespace FrameSystem

variable {𝔤 : FrameSystem X W}

/-! ## 1. Holomorphic sections -/

/-- A section with `D η = 0` is `(g y) h` with `h` holomorphic. -/
lemma hol_germ {η : X.S → W} (hη : η ∈ 𝔤.sec) (h0 : 𝔤.dfun η = 0) (y : X.S) :
    ∃ h : X.S → W, HolAtW h y ∧ ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → η z = 𝔤.g y z (h z) := by
  obtain ⟨f, hf, h1⟩ := hη.2 y
  refine ⟨f, holAtW_of_dbar_zero' (ctr_hol y) (mem_ctr y) hf ?_, h1⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [dfun_eq hf h1, eventually_mem_ctr y, 𝔤.unit y, eventually_notMem_of_ne 𝔤.T y]
    with z h2 h3 h4 h5 h6
  have hz := h5 h6
  have h7 := h2 hz
  rw [h0, Pi.zero_apply] at h7
  have h8 := (smul_eq_zero.1 h7.symm).resolve_left (cf_ne_zero h3)
  rw [← ringInverse_mul_apply (h4 hz) (surfaceDbar (ctr y) f z), h8, map_zero]

/-! ## 2. Sections with poles -/

open Classical in
variable (𝔤) in
/-- The factor `w^(-k)` at the points of `T`, and `1` elsewhere. -/
def polarFactor (k : ℕ) (y z : X.S) : ℂ := if y ∈ 𝔤.T then (ctr y z ^ k)⁻¹ else 1

lemma polarFactor_ne_zero (k : ℕ) (y : X.S) :
    ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → 𝔤.polarFactor k y z ≠ 0 := by
  by_cases hy : y ∈ 𝔤.T
  · filter_upwards [ctr_ne_zero_off hy] with z h1 h2
    rw [polarFactor, if_pos hy]
    exact inv_ne_zero (pow_ne_zero k (h1 h2))
  · exact Eventually.of_forall fun z _ => by rw [polarFactor, if_neg hy]; exact one_ne_zero

lemma polarFactor_of_notMem {k : ℕ} {y : X.S} (hy : y ∉ 𝔤.T) (z : X.S) : 𝔤.polarFactor k y z = 1 :=
  if_neg hy

lemma polarFactor_of_mem {k : ℕ} {y : X.S} (hy : y ∈ 𝔤.T) (z : X.S) :
    𝔤.polarFactor k y z = (ctr y z ^ k)⁻¹ := if_pos hy

lemma holAtW_polarFactor (k : ℕ) (y : X.S) :
    ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → HolAtW (𝔤.polarFactor k y) z := by
  by_cases hy : y ∈ 𝔤.T
  · filter_upwards [ctr_ne_zero_off hy, eventually_mem_ctr y] with z h1 h3 h2
    have h4 : AnalyticAt ℂ (fun w : ℂ => (w ^ k)⁻¹) (ctr y z) :=
      (analyticAt_id.pow k).inv (pow_ne_zero k (h1 h2))
    exact (holAtW_comp_ctr h3 h4).congr
      (Eventually.of_forall fun x => (polarFactor_of_mem hy x).symm)
  · exact Eventually.of_forall fun z _ => (HolAtW.const (1 : ℂ)).congr
      (Eventually.of_forall fun x => (polarFactor_of_notMem hy x).symm)

variable (𝔤) in
/-- **The system whose sections may have poles of order `k` at the points of `T`.** -/
def polar (k : ℕ) : FrameSystem X W where
  T := 𝔤.T
  g y z := 𝔤.polarFactor k y z • 𝔤.g y z
  unit y := by
    filter_upwards [𝔤.unit y, 𝔤.polarFactor_ne_zero k y] with z h1 h2 h3
    exact (h1 h3).smul (Units.mk0 _ (h2 h3))
  hol y := by
    filter_upwards [𝔤.hol y, 𝔤.holAtW_polarFactor k y] with z h1 h2 h3
    refine ((h2 h3).smul (h1 h3)).congr (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [polarFactor_of_notMem h3 x, one_smul, mul_smul_comm]

lemma polar_dfun (k : ℕ) (η : X.S → W) : (𝔤.polar k).dfun η = 𝔤.dfun η := by
  funext z
  by_cases hz : z ∈ 𝔤.T
  · rw [dfun_of_mem hz]; exact dfun_of_mem hz
  · have h : ∀ x, (𝔤.polar k).g z x = 𝔤.g z x := fun x => by
      change 𝔤.polarFactor k z x • 𝔤.g z x = _
      rw [polarFactor_of_notMem hz, one_smul]
    rw [dfun, dfun, if_neg hz, if_neg (by exact hz)]
    simp only [h]

lemma polar_mono {j k : ℕ} (hjk : j ≤ k) {η : X.S → W} (h : η ∈ (𝔤.polar j).sec) :
    η ∈ (𝔤.polar k).sec := by
  refine ⟨h.1, fun y => ?_⟩
  obtain ⟨f, hf, h1⟩ := h.2 y
  by_cases hy : y ∈ 𝔤.T
  · refine ⟨fun z => ctr y z ^ (k - j) • f z,
      (holAtW_comp_ctr (Q := fun w => w ^ (k - j)) (mem_ctr y)
        (analyticAt_id.pow _)).smoothNear.smulC hf, ?_⟩
    filter_upwards [h1, ctr_ne_zero_off hy] with z h2 h3 hz
    rw [h2 hz]
    change 𝔤.polarFactor j y z • 𝔤.g y z (f z) =
      𝔤.polarFactor k y z • 𝔤.g y z (ctr y z ^ (k - j) • f z)
    rw [polarFactor_of_mem hy, polarFactor_of_mem hy, map_smul, smul_smul]
    congr 1
    have h4 := h3 hz
    rw [← div_eq_inv_mul, eq_div_iff (pow_ne_zero k h4), inv_mul_eq_iff_eq_mul₀ (pow_ne_zero j h4),
      ← pow_add, Nat.add_sub_cancel' hjk]
  · refine ⟨f, hf, h1.mono fun z h2 hz => (h2 hz).trans ?_⟩
    change 𝔤.polarFactor j y z • 𝔤.g y z (f z) = 𝔤.polarFactor k y z • 𝔤.g y z (f z)
    rw [polarFactor_of_notMem hy, polarFactor_of_notMem hy]

lemma sec_subset_polar (k : ℕ) {η : X.S → W} (h : η ∈ 𝔤.sec) : η ∈ (𝔤.polar k).sec := by
  refine polar_mono (Nat.zero_le k) ⟨h.1, fun y => ?_⟩
  obtain ⟨f, hf, h1⟩ := h.2 y
  refine ⟨f, hf, h1.mono fun z h2 hz => (h2 hz).trans ?_⟩
  change _ = 𝔤.polarFactor 0 y z • 𝔤.g y z (f z)
  rw [polarFactor, pow_zero, inv_one, ite_self, one_smul]

variable (𝔤) in
/-- The forms `D η` without poles, for `η` with poles of order `k`. -/
def polarRange (k : ℕ) : Submodule ℂ 𝔤.frm where
  carrier := {θ | ∃ η ∈ (𝔤.polar k).sec, 𝔤.dfun η = θ.1}
  zero_mem' := ⟨0, Submodule.zero_mem _, by
    have := congrArg Subtype.val (map_zero 𝔤.D)
    exact this⟩
  add_mem' := by
    rintro θ θ' ⟨η, h, h1⟩ ⟨η', h', h1'⟩
    refine ⟨η + η', Submodule.add_mem _ h h', ?_⟩
    have := congrArg Subtype.val (map_add (𝔤.polar k).D ⟨η, h⟩ ⟨η', h'⟩)
    change (𝔤.polar k).dfun (η + η') = (𝔤.polar k).dfun η + (𝔤.polar k).dfun η' at this
    rw [polar_dfun, polar_dfun, polar_dfun, h1, h1'] at this
    exact this
  smul_mem' := by
    rintro c θ ⟨η, h, h1⟩
    refine ⟨c • η, Submodule.smul_mem _ c h, ?_⟩
    have := congrArg Subtype.val (map_smul (𝔤.polar k).D c ⟨η, h⟩)
    change (𝔤.polar k).dfun (c • η) = c • (𝔤.polar k).dfun η at this
    rw [polar_dfun, polar_dfun, h1] at this
    exact this

/-- The spaces `polarRange k` stabilize. -/
lemma exists_polarRange_stable [FiniteDimensional ℂ (𝔤.frm ⧸ LinearMap.range 𝔤.D)] :
    ∃ k, 𝔤.polarRange (k + 1) ≤ 𝔤.polarRange k := by
  let q := (LinearMap.range 𝔤.D).mkQ
  have hmono : Monotone 𝔤.polarRange := fun j k hjk θ ⟨η, h, h1⟩ => ⟨η, polar_mono hjk h, h1⟩
  have hr : ∀ k, LinearMap.range 𝔤.D ≤ 𝔤.polarRange k := by
    rintro k _ ⟨η, rfl⟩
    exact ⟨η.1, sec_subset_polar k η.2, rfl⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2
    (inferInstance : IsNoetherian ℂ (𝔤.frm ⧸ LinearMap.range 𝔤.D))
    ⟨fun k => (𝔤.polarRange k).map q, fun j k hjk => Submodule.map_mono (hmono hjk)⟩
  refine ⟨n, fun θ hθ => ?_⟩
  have h1 : q θ ∈ (𝔤.polarRange (n + 1)).map q := ⟨θ, hθ, rfl⟩
  have h2 : (𝔤.polarRange n).map q = (𝔤.polarRange (n + 1)).map q := hn (n + 1) n.le_succ
  rw [← h2] at h1
  obtain ⟨θ', h3, h4⟩ := h1
  have h5 : θ - θ' ∈ LinearMap.range 𝔤.D := (Submodule.Quotient.eq _).1 h4.symm
  have := add_mem (hr n h5) h3
  rwa [sub_add_cancel] at this

/-- A section with the leading term `w^(-k) c` at every point of `T`. -/
lemma exists_leading (k : ℕ) (c : W) : ∃ η ∈ (𝔤.polar k).sec, ∀ σ ∈ 𝔤.T, ∀ᶠ z in 𝓝 σ, z ∉ 𝔤.T →
    η z = (𝔤.polar k).g σ z c := by
  classical
  have h1 : ∀ σ : X.S, ∃ η ∈ (𝔤.polar k).sec, (∀ᶠ z in 𝓝 σ, z ∉ 𝔤.T → η z = (𝔤.polar k).g σ z c) ∧
      ∀ τ ∈ 𝔤.T, τ ≠ σ → ∀ᶠ z in 𝓝 τ, η z = 0 := by
    intro σ
    have hN : {z | z ≠ σ → z ∉ 𝔤.T} ∈ 𝓝 σ := eventually_notMem_of_ne 𝔤.T σ
    obtain ⟨η, h1, h2, N', h3, h4, h5⟩ := (𝔤.polar k).exists_sec_near (SmoothNear.const c) hN
    refine ⟨η, h1, h2, fun τ hτ hne => ?_⟩
    filter_upwards [h4.isOpen_compl.mem_nhds fun h => h3 h hne hτ] with z hz using h5 z hz
  choose η h2 h3 h4 using h1
  refine ⟨∑ σ ∈ 𝔤.T, η σ, Submodule.sum_mem _ fun σ _ => h2 σ, fun σ hσ => ?_⟩
  have h5 : ∀ᶠ z in 𝓝 σ, ∀ τ ∈ 𝔤.T, τ ≠ σ → η τ z = 0 := by
    rw [Filter.eventually_all_finset]
    intro τ hτ
    by_cases h : τ = σ
    · exact Eventually.of_forall fun z h' => absurd h h'
    · exact (h4 τ σ hσ (Ne.symm h)).mono fun z hz _ => hz
  filter_upwards [h3 σ, h5] with z h6 h7 hz
  rw [Finset.sum_apply, Finset.sum_eq_single σ h7 fun h => absurd hσ h, h6 hz]

/-- **Holomorphic sections off `T` with given leading terms at the points of `T`.** -/
theorem exists_polar_section [FiniteDimensional ℂ (𝔤.frm ⧸ LinearMap.range 𝔤.D)] :
    ∃ N, 0 < N ∧ ∀ c : W, ∃ η ∈ (𝔤.polar N).sec, ∀ y, ∃ h : X.S → W, HolAtW h y ∧ (y ∈ 𝔤.T → h y = c) ∧
      ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → η z = (𝔤.polar N).g y z (h z) := by
  obtain ⟨k, hk⟩ := 𝔤.exists_polarRange_stable
  refine ⟨k + 1, k.succ_pos, fun c => ?_⟩
  obtain ⟨η₀, h1, h2⟩ := 𝔤.exists_leading (k + 1) c
  -- `D η₀` has no poles
  have h3 : 𝔤.dfun η₀ ∈ 𝔤.frm := by
    refine ⟨fun z hz => dfun_of_mem hz, fun y => ?_⟩
    by_cases hy : y ∈ 𝔤.T
    · refine ⟨fun _ => 0, SmoothNear.const 0, ?_⟩
      filter_upwards [dfun_eq (𝔤 := 𝔤.polar (k + 1)) (SmoothNear.const c) (h2 y hy)] with z h4 h5
      have h6 := h4 h5
      rw [polar_dfun] at h6
      rw [h6, surfaceDbar, dbarW_eq, fderiv_fun_const]
      simp
    · obtain ⟨s, hs, h4⟩ := (dfun_mem h1).2 y
      refine ⟨s, hs, h4.mono fun z h5 hz => ?_⟩
      have h6 := h5 hz
      rw [polar_dfun] at h6
      rw [h6]
      change cf y z • (𝔤.polarFactor (k + 1) y z • 𝔤.g y z (s z)) = _
      rw [polarFactor_of_notMem hy, one_smul]
  obtain ⟨η', h4, h5⟩ := hk (show (⟨_, h3⟩ : 𝔤.frm) ∈ 𝔤.polarRange (k + 1) from ⟨η₀, h1, rfl⟩)
  have h4' := polar_mono k.le_succ h4
  have h6 : η₀ - η' ∈ (𝔤.polar (k + 1)).sec := Submodule.sub_mem _ h1 h4'
  have h7 : (𝔤.polar (k + 1)).dfun (η₀ - η') = 0 := by
    have := congrArg Subtype.val (map_sub (𝔤.polar (k + 1)).D ⟨η₀, h1⟩ ⟨η', h4'⟩)
    change (𝔤.polar (k + 1)).dfun (η₀ - η') =
      (𝔤.polar (k + 1)).dfun η₀ - (𝔤.polar (k + 1)).dfun η' at this
    rw [this, polar_dfun, polar_dfun, h5, sub_self]
  refine ⟨η₀ - η', h6, fun y => ?_⟩
  obtain ⟨h, hh, h8⟩ := hol_germ h6 h7 y
  refine ⟨h, hh, fun hy => ?_, h8⟩
  -- the leading term
  obtain ⟨f, hf, h9⟩ := h4.2 y
  have hc : SmoothNear (fun z => c - ctr y z • f z) y := (SmoothNear.const c).sub
    ((holAtW_chart (ctr_hol y) (mem_ctr y)).smoothNear.smulC hf)
  have h10 := germ_unique (𝔤 := 𝔤.polar (k + 1)) hh.smoothNear hc (by
    filter_upwards [h8, h9, h2 y hy, ctr_ne_zero_off hy] with z h11 h12 h13 h14 hz
    rw [← h11 hz, Pi.sub_apply, h12 hz, h13 hz, map_sub, map_smul]
    congr 1
    change 𝔤.polarFactor k y z • 𝔤.g y z (f z) =
      ctr y z • 𝔤.polarFactor (k + 1) y z • 𝔤.g y z (f z)
    rw [polarFactor_of_mem hy, polarFactor_of_mem hy, smul_smul, pow_succ', mul_inv,
      mul_inv_cancel_left₀ (h14 hz)])
  rw [h10.self_of_nhds]; beta_reduce; rw [ctr_self, zero_smul, sub_zero]

end FrameSystem

/-! ## 3. The trivialization -/

/-- **A meromorphic trivialization** `M` of the system `𝔤`: off `T'` the maps `M z` are invertible,
near `y` one has `M z = (g y z) Q_y(w)`, `w = ctr y z`, with germs `Q_y` which are holomorphic and
invertible for `y ∉ T'` and have the order `d y` for `y ∈ T'`. -/
structure MeroFrame (𝔤 : FrameSystem X W) (T' : Finset X.S) (M : X.S → W →L[ℂ] W)
    (Q : X.S → ℂ → W →L[ℂ] W) (d : X.S → ℤ) : Prop where
  sub : 𝔤.T ⊆ T'
  unit : ∀ z ∉ T', IsUnit (M z)
  near : ∀ y, ∀ᶠ z in 𝓝 y, z ∉ T' → M z = 𝔤.g y z * Q y (ctr y z)
  ord : ∀ σ ∈ T', GermOrd (Q σ) (d σ)
  reg : ∀ y ∉ T', AnalyticAt ℂ (Q y) 0 ∧ IsUnit (Q y 0)

/-- `ctr y` off `0` and `y` off itself. -/
lemma eventually_symm_ne {y : X.S} {P : X.S → Prop} (h : ∀ᶠ z in 𝓝[≠] y, P z) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), P ((ctr y).symm w) := by
  rw [eventually_nhdsWithin_iff] at h ⊢
  have h1 := tendsto_symm (mem_ctr y)
  rw [ctr_self] at h1
  filter_upwards [h1.eventually h, (ctr y).open_target.mem_nhds (zero_mem_ctr y)] with w h2 h3 h4
  refine h2 fun h => h4 ?_
  rw [mem_singleton_iff] at h ⊢
  rw [← (ctr y).right_inv h3, h, ctr_self]

variable [FiniteDimensional ℂ W]

/-- **A holomorphic bundle has a meromorphic trivialization**, if the cokernel of `D` is
finite-dimensional and `T` meets every component. -/
theorem FrameSystem.exists_meroFrame (𝔤 : FrameSystem X W)
    [FiniteDimensional ℂ (𝔤.frm ⧸ LinearMap.range 𝔤.D)]
    (hT : ∀ x : X.S, ∃ p ∈ 𝔤.T, p ∈ connectedComponent x) :
    ∃ T' M Q d, MeroFrame 𝔤 T' M Q d := by
  classical
  obtain ⟨N, -, hN⟩ := 𝔤.exists_polar_section
  let b := finBasis ℂ W
  choose η hη h hh hc hev using fun i => hN (b i)
  let co : Fin (finrank ℂ W) → W →L[ℂ] ℂ := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  let M : X.S → W →L[ℂ] W := fun z => ∑ i, (co i).smulRight (η i z)
  let H : X.S → X.S → W →L[ℂ] W := fun y z => ∑ i, (co i).smulRight (h i y z)
  have hsmul : ∀ (A : W →L[ℂ] W) (v : Fin (finrank ℂ W) → W),
      ∑ i, (co i).smulRight (A (v i)) = A * ∑ i, (co i).smulRight (v i) := by
    intro A v
    ext x
    rw [ContinuousLinearMap.mul_apply]
    simp [ContinuousLinearMap.sum_apply]
  have hHhol : ∀ y, HolAtW (H y) y := by
    intro y
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    let S : W →L[ℂ] W →L[ℂ] W := ContinuousLinearMap.smulRightL ℂ W W (co i)
    exact AnalyticAt.fun_comp (g := S) (S.analyticAt _) (hh i y)
  have hMH : ∀ y, ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → M z = (𝔤.polar N).g y z * H y z := by
    intro y
    have h1 : ∀ᶠ z in 𝓝 y, ∀ i, z ∉ 𝔤.T → η i z = (𝔤.polar N).g y z (h i y z) :=
      Filter.eventually_all.2 fun i => hev i y
    filter_upwards [h1] with z h2 hz
    rw [← hsmul]
    exact Finset.sum_congr rfl fun i _ => by rw [h2 i hz]
  have hHT : ∀ y ∈ 𝔤.T, H y y = 1 := by
    intro y hy
    ext x
    change (∑ i, (co i).smulRight (h i y y)) x = x
    rw [ContinuousLinearMap.sum_apply]
    conv_rhs => rw [← b.sum_repr x]
    exact Finset.sum_congr rfl fun i _ => by rw [hc i y hy]; rfl
  have hunit : ∀ y, ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → (IsUnit (M z) ↔ IsUnit (H y z)) := by
    intro y
    filter_upwards [hMH y, (𝔤.polar N).unit y] with z h1 h2 h3
    rw [h1 h3]
    obtain ⟨U, hU⟩ := h2 h3
    rw [← hU, Units.isUnit_units_mul]
  -- `M` is invertible near every point, off the point
  have hall : ∀ x, ∀ᶠ z in 𝓝[≠] x, IsUnit (M z) := by
    intro x
    obtain ⟨p, hp, hpx⟩ := hT x
    refine component_induction (P := fun x => ∀ᶠ z in 𝓝[≠] x, IsUnit (M z)) hpx ?_ ?_ ?_ x
      mem_connectedComponent
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [hunit p, eventually_isUnit_of_hol (hHhol p) (hHT p hp ▸ isUnit_one),
        eventually_notMem_of_ne 𝔤.T p] with z h1 h2 h3 h4 using (h1 (h3 h4)).2 h2
    · intro y _ hy
      rw [eventually_nhdsWithin_iff] at hy
      filter_upwards [eventually_eventually_nhds.2 hy] with z hz
      by_cases h1 : z = y
      · subst h1; rw [eventually_nhdsWithin_iff]; exact hz.self_of_nhds |> fun _ => hy
      · refine Eventually.filter_mono nhdsWithin_le_nhds ?_
        filter_upwards [hz, isOpen_ne.mem_nhds h1] with x h2 h3 using h2 h3
    · intro y _ hy
      have h1 : AnalyticAt ℂ (fun w => LinearMap.det (H y ((ctr y).symm w) : W →ₗ[ℂ] W)) 0 :=
        analyticAt_det (hHhol y)
      rcases h1.eventually_eq_zero_or_eventually_ne_zero with h2 | h2
      · exfalso
        rw [← ctr_self y] at h2
        have h3 : ∀ᶠ z in 𝓝 y, ¬ IsUnit (H y z) := by
          filter_upwards [(eventually_chart (mem_ctr y)).2 h2, eventually_mem_ctr y] with z h4 h5
          rw [(ctr y).left_inv h5] at h4
          exact fun h => isUnit_iff_det.1 h (h4.trans (ctr_self y))
        obtain ⟨z, h4, h5⟩ := (hy.and_eventually ((eventually_eventually_nhds.2 h3).and
          (eventually_eventually_nhds.2 (hunit y)))).exists
        have h6 : ∀ᶠ x in 𝓝[≠] z, x ∉ 𝔤.T := by
          rw [eventually_nhdsWithin_iff]; exact eventually_notMem_of_ne 𝔤.T z
        obtain ⟨x, h7, h8, h9, h10⟩ := (h4.and ((h5.1.filter_mono nhdsWithin_le_nhds).and
          ((h5.2.filter_mono nhdsWithin_le_nhds).and h6))).exists
        exact h8 ((h9 h10).1 h7)
      · rw [eventually_nhdsWithin_iff, ← ctr_self y] at h2
        rw [eventually_nhdsWithin_iff]
        filter_upwards [(eventually_chart (mem_ctr y)).2 h2, eventually_mem_ctr y, hunit y,
          eventually_notMem_of_ne 𝔤.T y] with z h3 h4 h5 h6 h7
        refine (h5 (h6 h7)).2 (isUnit_iff_det.2 ?_)
        have := h3 (by rw [ctr_self]; exact ctr_ne_zero h4 h7)
        rw [(ctr y).left_inv h4] at this
        exact fun h => this (h.trans (ctr_self y).symm)
  -- the points where `M` is not invertible
  have hfin : {z | ¬ IsUnit (M z)}.Finite := by
    have h1 : ∀ y ∈ (univ : Set X.S), ∃ U ∈ 𝓝[univ] y, (U ∩ {z | ¬ IsUnit (M z)}).Finite := by
      intro y _
      rw [nhdsWithin_univ]
      have h2 := hall y
      rw [eventually_nhdsWithin_iff] at h2
      refine ⟨_, h2, (finite_singleton y).subset ?_⟩
      rintro z ⟨h3, h4⟩
      exact by_contra fun h => h4 (h3 h)
    have := isCompact_univ.induction_on (p := fun s : Set X.S => (s ∩ {z | ¬ IsUnit (M z)}).Finite)
      (by simp) (fun s t hst ht => ht.subset (inter_subset_inter_left _ hst))
      (fun s t hs ht => by rw [union_inter_distrib_right]; exact hs.union ht) h1
    rwa [univ_inter] at this
  let T' : Finset X.S := 𝔤.T ∪ hfin.toFinset
  let Q : X.S → ℂ → W →L[ℂ] W := fun y w =>
    if y ∈ 𝔤.T then (w ^ N)⁻¹ • H y ((ctr y).symm w) else H y ((ctr y).symm w)
  have hMQ : ∀ y, ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → M z = 𝔤.g y z * Q y (ctr y z) := by
    intro y
    filter_upwards [hMH y, eventually_mem_ctr y] with z h1 h2 h3
    rw [h1 h3]
    change 𝔤.polarFactor N y z • 𝔤.g y z * H y z = _
    by_cases hy : y ∈ 𝔤.T
    · simp only [Q, if_pos hy]
      rw [FrameSystem.polarFactor_of_mem hy, (ctr y).left_inv h2, smul_mul_assoc, mul_smul_comm]
    · simp only [Q, if_neg hy]
      rw [FrameSystem.polarFactor_of_notMem hy, (ctr y).left_inv h2, one_smul]
  have hord : ∀ y, ∃ d, GermOrd (Q y) d := by
    intro y
    refine exists_germOrd ?_ ?_
    · have h1 : MeromorphicAt (fun w => H y ((ctr y).symm w)) 0 := AnalyticAt.meromorphicAt (hHhol y)
      by_cases hy : y ∈ 𝔤.T
      · simp only [Q, if_pos hy]
        exact ((analyticAt_id.pow N).meromorphicAt.inv).smul h1
      · simpa only [Q, if_neg hy] using h1
    · have h1 : ∀ᶠ z in 𝓝[≠] y, IsUnit (M z) ∧ (M z = 𝔤.g y z * Q y (ctr y z)) ∧
          IsUnit (𝔤.g y z) := by
        rw [eventually_nhdsWithin_iff]
        have h2 := hall y
        rw [eventually_nhdsWithin_iff] at h2
        filter_upwards [h2, hMQ y, 𝔤.unit y, eventually_notMem_of_ne 𝔤.T y] with z h3 h4 h5 h6 h7
        exact ⟨h3 h7, h4 (h6 h7), h5 (h6 h7)⟩
      filter_upwards [eventually_symm_ne h1, mem_nhdsWithin_of_mem_nhds
        ((ctr y).open_target.mem_nhds (zero_mem_ctr y))] with w h2 h3
      obtain ⟨h4, h5, U, hU⟩ := h2
      rwa [h5, (ctr y).right_inv h3, ← hU, Units.isUnit_units_mul] at h4
  choose d hd using hord
  refine ⟨T', M, Q, d, Finset.subset_union_left, fun z hz => ?_, fun y => ?_, fun σ _ => hd σ,
    fun y hy => ?_⟩
  · by_contra h
    exact hz (Finset.mem_union_right _ (hfin.mem_toFinset.2 h))
  · filter_upwards [hMQ y] with z h1 h2 using h1 fun h => h2 (Finset.mem_union_left _ h)
  · have hyT : y ∉ 𝔤.T := fun h => hy (Finset.mem_union_left _ h)
    have hyM : IsUnit (M y) := by
      by_contra h
      exact hy (Finset.mem_union_right _ (hfin.mem_toFinset.2 h))
    simp only [Q, if_neg hyT]
    refine ⟨hHhol y, ?_⟩
    rw [ctr_symm_zero]
    exact ((hunit y).self_of_nhds hyT).1 hyM

/-! ## 4. The index -/

variable (X W) in
/-- The trivial bundle, with the exceptional set `T`. -/
def constSys (T : Finset X.S) : FrameSystem X W where
  T := T
  g _ _ := 1
  unit _ := Eventually.of_forall fun _ _ => isUnit_one
  hol _ := Eventually.of_forall fun _ _ => HolAtW.const _

/-- **The index of a holomorphic bundle is the index of the trivial bundle plus the sum of the orders
of a meromorphic trivialization.** -/
theorem MeroFrame.index_eq {𝔤 : FrameSystem X W} {T' : Finset X.S} {M : X.S → W →L[ℂ] W}
    {Q : X.S → ℂ → W →L[ℂ] W} {d : X.S → ℤ} (h : MeroFrame 𝔤 T' M Q d) :
    ((constSys X W T').IsFinite ↔ 𝔤.IsFinite) ∧
      (𝔤.IsFinite → 𝔤.index = (constSys X W T').index + ∑ σ ∈ T', d σ) := by
  let 𝔪 : FrameSystem X W :=
    { T := T'
      g := fun _ z => M z
      unit := fun _ => Eventually.of_forall fun z hz => h.unit z hz
      hol := fun y => by
        refine Eventually.of_forall fun z hz => (HolAtW.const (1 : W →L[ℂ] W)).congr ?_
        filter_upwards [eventually_notMem_finset hz] with x hx
        rw [Ring.inverse_mul_cancel _ (h.unit x hx)] }
  obtain ⟨h3, h4⟩ := FrameSystem.mulGerms_index (𝔤 := 𝔤.enlarge h.sub) (𝔤' := 𝔪) (Q := Q)
    (d := d) (fun σ hσ => h.ord σ hσ) rfl (fun σ _ => h.near σ) fun y hy => by
      obtain ⟨h5, h6⟩ := h.reg y hy
      exact ⟨fun z => Q y (ctr y z), FrameSystem.holAtW_comp_ctr (mem_ctr y) (by rwa [ctr_self]),
        by beta_reduce; rwa [ctr_self], h.near y⟩
  let Φ : FrameSystem.Iso 𝔪 (constSys X W T') :=
    ⟨fun z => Ring.inverse (M z), rfl, fun z hz => isUnit_ringInverse (h.unit z hz), fun y =>
      ⟨fun _ => 1, HolAtW.const _, isUnit_one, Eventually.of_forall fun z hz => by
        change 1 = Ring.inverse (M z) * M z * 1
        rw [Ring.inverse_mul_cancel _ (h.unit z hz), mul_one]⟩⟩
  have e := 𝔤.enlarge_finite_iff h.sub
  refine ⟨⟨fun h5 => e.1 (h3.1 (Φ.symm.index h5).1), fun h5 => (Φ.index (h3.2 (e.2 h5))).1⟩,
    fun h5 => ?_⟩
  rw [(Φ.index (h3.2 (e.2 h5))).2, h4 (e.2 h5), (𝔤.enlarge_index h.sub h5).2]
  exact (sub_add_cancel _ _).symm

variable (X) in
/-- A finite set which contains a given finite set and meets every component. -/
lemma exists_finset_meets (T : Finset X.S) : ∃ T' : Finset X.S, T ⊆ T' ∧
    ∀ x : X.S, ∃ p ∈ T', p ∈ connectedComponent x := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  let _ := Fintype.ofFinite (ConnectedComponents X.S)
  refine ⟨T ∪ Finset.univ.image fun c : ConnectedComponents X.S => c.out, Finset.subset_union_left,
    fun x => ⟨(ConnectedComponents.mk x).out, Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩⟩
  have h : ConnectedComponents.mk (ConnectedComponents.mk x).out = ConnectedComponents.mk x :=
    Quotient.out_eq' _
  rw [ConnectedComponents.coe_eq_coe] at h
  rw [← h]; exact mem_connectedComponent

/-- **Every holomorphic bundle with finite index has a meromorphic trivialization.** -/
theorem FrameSystem.exists_meroFrame_index (𝔤 : FrameSystem X W) (hf : 𝔤.IsFinite) :
    ∃ T' M Q d, MeroFrame 𝔤 T' M Q d ∧ (constSys X W T').IsFinite ∧
      𝔤.index = (constSys X W T').index + ∑ σ ∈ T', d σ := by
  obtain ⟨T₁, h1, h2⟩ := exists_finset_meets X 𝔤.T
  obtain ⟨h3, -⟩ := 𝔤.enlarge_index h1 hf
  have : FiniteDimensional ℂ ((𝔤.enlarge h1).frm ⧸ LinearMap.range (𝔤.enlarge h1).D) := h3.2
  obtain ⟨T', M, Q, d, h4⟩ := (𝔤.enlarge h1).exists_meroFrame h2
  have h5 : MeroFrame 𝔤 T' M Q d := ⟨h1.trans h4.sub, h4.unit, h4.near, h4.ord, h4.reg⟩
  exact ⟨T', M, Q, d, h5, h5.index_eq.1.2 hf, h5.index_eq.2 hf⟩

end GWMemoir.General
