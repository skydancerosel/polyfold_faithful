import GWMemoir.General.IndexSurfaceDbar
import GWMemoir.General.IndexAlgebra
import GWMemoir.General.PatchForms
import GWMemoir.General.FiniteAutHolomorphic

/-!
# Holomorphic bundles on a closed surface, given by frames

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11): the
objects used for the index formula.  The fibres of a complex vector bundle of rank `n` over `S` are
identified, as sets and at each point separately, with a fixed vector space `W` of dimension `n`; the
smooth and the holomorphic structure are given by the local holomorphic frames.

* `FrameSystem X W`: a finite set `T ⊆ S` and for every `y ∈ S` a frame `g y : S → End W`, which is
  used near `y` and off `T`: there `g y z` is invertible and `(g z)⁻¹ (g y)` is holomorphic near `z`.
  At the points of `T` the frames may have zeros and poles.
* `FrameSystem.sec`: the smooth sections, `η = (g y) f` near `y` with `f` smooth, off `T`;
  `FrameSystem.frm`: the smooth `(0,1)`-forms, `ω = \bar c (g y) s`, by the coefficient of `d\bar w`,
  `w = ctr z`.
* `FrameSystem.D : sec → frm`: the operator `∂̄`; **`FrameSystem.dfun_eq`**: `D((g y) f) = (g y) ∂̄f`.
* `FrameSystem.exists_sec_near`, `FrameSystem.exists_frm_near`: sections and forms with given germs.
* **`FrameSystem.Iso`**, **`FrameSystem.Iso.index`**: isomorphic systems have the same index.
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

variable (X W) in
/-- **A holomorphic vector bundle over `S`, given by its frames.** -/
structure FrameSystem where
  /-- The points at which the frames may be singular; the values of sections there are not used. -/
  T : Finset X.S
  /-- The frame at `y`, used near `y`. -/
  g : X.S → X.S → W →L[ℂ] W
  unit : ∀ y, ∀ᶠ z in 𝓝 y, z ∉ T → IsUnit (g y z)
  hol : ∀ y, ∀ᶠ z in 𝓝 y, z ∉ T → HolAtW (fun x => Ring.inverse (g z x) * g y x) z

/-- The factor `\bar c` for the change from `d\bar w`, `w = ctr y`, to the coefficient at `z`. -/
def cf (y z : X.S) : ℂ := (starRingEnd ℂ) (coDeriv (ctr y) z)

lemma cf_ne_zero {y z : X.S} (hz : z ∈ (ctr y).source) : cf y z ≠ 0 := fun h =>
  coDeriv_ne_zero (ctr_hol y) hz (by
    have := congrArg (starRingEnd ℂ) h
    rwa [cf, Complex.conj_conj, map_zero] at this)

lemma eventually_mem_ctr (y : X.S) : ∀ᶠ z in 𝓝 y, z ∈ (ctr y).source :=
  (ctr y).open_source.mem_nhds (mem_ctr y)

lemma ringInverse_mul_apply {L : W →L[ℂ] W} (h : IsUnit L) (v : W) : Ring.inverse L (L v) = v :=
  congrArg (fun M : W →L[ℂ] W => M v) (Ring.inverse_mul_cancel _ h)

lemma mul_ringInverse_apply {L : W →L[ℂ] W} (h : IsUnit L) (v : W) : L (Ring.inverse L v) = v :=
  congrArg (fun M : W →L[ℂ] W => M v) (Ring.mul_inverse_cancel _ h)

lemma eventually_notMem_of_ne (T : Finset X.S) (y : X.S) : ∀ᶠ z in 𝓝 y, z ≠ y → z ∉ T := by
  have h : IsClosed ((T : Set X.S) \ {y}) := (T.finite_toSet.subset sdiff_subset).isClosed
  filter_upwards [h.isOpen_compl.mem_nhds (fun h => h.2 rfl)] with z hz h1 h2
  exact hz ⟨h2, h1⟩

lemma eventually_notMem_finset {T : Finset X.S} {y : X.S} (hy : y ∉ T) : ∀ᶠ z in 𝓝 y, z ∉ T :=
  T.finite_toSet.isClosed.isOpen_compl.mem_nhds hy

/-- Two continuous functions which agree off `T` near `y` have the same value at `y`. -/
lemma eq_of_eventually_off {V : Type} [NormedAddCommGroup V] {T : Finset X.S} {f f' : X.S → V}
    {y : X.S} (hf : ContinuousAt f y)
    (hf' : ContinuousAt f' y) (h : ∀ᶠ z in 𝓝 y, z ∉ T → f z = f' z) : f y = f' y := by
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] y) (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hf'.tendsto.mono_left nhdsWithin_le_nhds) ?_
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [h, eventually_notMem_of_ne T y] with z h1 h2 h3 using h1 (h2 h3)

lemma eventuallyEq_of_off {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {T : Finset X.S}
    {f f' : X.S → V} {y : X.S} (hf : SmoothNear f y)
    (hf' : SmoothNear f' y) (h : ∀ᶠ z in 𝓝 y, z ∉ T → f z = f' z) : f =ᶠ[𝓝 y] f' := by
  filter_upwards [hf.eventually_near, hf'.eventually_near, eventually_eventually_nhds.2 h]
    with z h1 h2 h3 using eq_of_eventually_off h1.continuousAt_near h2.continuousAt_near h3

namespace FrameSystem

variable (𝔤 : FrameSystem X W)

/-! ## 1. Sections and forms -/

/-- `η` is a smooth section near `y`. -/
def SecAt (η : X.S → W) (y : X.S) : Prop :=
  ∃ f : X.S → W, SmoothNear f y ∧ ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → η z = 𝔤.g y z (f z)

/-- `θ` is a smooth form near `y`. -/
def FrmAt (θ : X.S → W) (y : X.S) : Prop :=
  ∃ s : X.S → W, SmoothNear s y ∧ ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → θ z = cf y z • 𝔤.g y z (s z)

/-- **The smooth sections.** -/
def sec : Submodule ℂ (X.S → W) where
  carrier := {η | (∀ z ∈ 𝔤.T, η z = 0) ∧ ∀ y, 𝔤.SecAt η y}
  zero_mem' := ⟨fun _ _ => rfl, fun y => ⟨fun _ => 0, SmoothNear.const 0,
    Eventually.of_forall fun z _ => by simp⟩⟩
  add_mem' := by
    rintro η η' ⟨h0, h⟩ ⟨h0', h'⟩
    refine ⟨fun z hz => by simp [h0 z hz, h0' z hz], fun y => ?_⟩
    obtain ⟨f, hf, h1⟩ := h y
    obtain ⟨f', hf', h1'⟩ := h' y
    refine ⟨fun z => f z + f' z, hf.add hf', ?_⟩
    filter_upwards [h1, h1'] with z h2 h3 h4
    rw [Pi.add_apply, h2 h4, h3 h4, map_add]
  smul_mem' := by
    rintro c η ⟨h0, h⟩
    refine ⟨fun z hz => by simp [h0 z hz], fun y => ?_⟩
    obtain ⟨f, hf, h1⟩ := h y
    refine ⟨fun z => c • f z, (SmoothNear.const c).smulC hf, ?_⟩
    filter_upwards [h1] with z h2 h4
    rw [Pi.smul_apply, h2 h4, map_smul]

/-- **The smooth `(0,1)`-forms.** -/
def frm : Submodule ℂ (X.S → W) where
  carrier := {θ | (∀ z ∈ 𝔤.T, θ z = 0) ∧ ∀ y, 𝔤.FrmAt θ y}
  zero_mem' := ⟨fun _ _ => rfl, fun y => ⟨fun _ => 0, SmoothNear.const 0,
    Eventually.of_forall fun z _ => by simp⟩⟩
  add_mem' := by
    rintro η η' ⟨h0, h⟩ ⟨h0', h'⟩
    refine ⟨fun z hz => by simp [h0 z hz, h0' z hz], fun y => ?_⟩
    obtain ⟨f, hf, h1⟩ := h y
    obtain ⟨f', hf', h1'⟩ := h' y
    refine ⟨fun z => f z + f' z, hf.add hf', ?_⟩
    filter_upwards [h1, h1'] with z h2 h3 h4
    rw [Pi.add_apply, h2 h4, h3 h4, map_add, smul_add]
  smul_mem' := by
    rintro c η ⟨h0, h⟩
    refine ⟨fun z hz => by simp [h0 z hz], fun y => ?_⟩
    obtain ⟨f, hf, h1⟩ := h y
    refine ⟨fun z => c • f z, (SmoothNear.const c).smulC hf, ?_⟩
    filter_upwards [h1] with z h2 h4
    rw [Pi.smul_apply, h2 h4, map_smul, smul_comm]

variable {𝔤}

lemma SecAt.eventually {η : X.S → W} {y : X.S} (h : 𝔤.SecAt η y) : ∀ᶠ z in 𝓝 y, 𝔤.SecAt η z := by
  obtain ⟨f, hf, h1⟩ := h
  filter_upwards [hf.eventually_near, eventually_eventually_nhds.2 h1, 𝔤.hol y,
    eventually_notMem_of_ne 𝔤.T y] with z h2 h3 h4 h5
  by_cases hz : z = y
  · subst hz; exact ⟨f, hf, h1⟩
  have hzT := h5 hz
  refine ⟨fun x => (Ring.inverse (𝔤.g z x) * 𝔤.g y x) (f x),
    (h4 hzT).smoothNear.clm_applyC h2, ?_⟩
  filter_upwards [h3, 𝔤.unit z] with x h6 h7 h8
  rw [h6 h8]
  exact (mul_ringInverse_apply (h7 h8) _).symm

lemma FrmAt.eventually {η : X.S → W} {y : X.S} (h : 𝔤.FrmAt η y) : ∀ᶠ z in 𝓝 y, 𝔤.FrmAt η z := by
  obtain ⟨f, hf, h1⟩ := h
  filter_upwards [hf.eventually_near, eventually_eventually_nhds.2 h1, 𝔤.hol y,
    eventually_notMem_of_ne 𝔤.T y, eventually_mem_ctr y] with z h2 h3 h4 h5 h9
  by_cases hz : z = y
  · subst hz; exact ⟨f, hf, h1⟩
  have hzT := h5 hz
  -- the factor of the change of charts
  let c : X.S → ℂ := fun x => (starRingEnd ℂ) (deriv (fun w => ctr y ((ctr z).symm w)) (ctr z x))
  have hc : SmoothNear c z := by
    have h10 := (analyticAt_trans (ctr_hol y) (ctr_hol z) h9 (mem_ctr z)).deriv
    have h11 : HolAtW (fun x => deriv (fun w => ctr y ((ctr z).symm w)) (ctr z x)) z := by
      refine (holAtW_iff (ctr_hol z) (mem_ctr z)).2 (h10.congr ?_)
      filter_upwards [(ctr z).open_target.mem_nhds ((ctr z).map_source (mem_ctr z))] with w hw
      rw [(ctr z).right_inv hw]
    exact h11.smoothNear.comp_contDiff (T := starRingEnd ℂ) Complex.conjCLE.contDiff
  refine ⟨fun x => c x • (Ring.inverse (𝔤.g z x) * 𝔤.g y x) (f x),
    hc.smulC ((h4 hzT).smoothNear.clm_applyC h2), ?_⟩
  filter_upwards [h3, 𝔤.unit z, (ctr y).open_source.mem_nhds h9, eventually_mem_ctr z]
    with x h6 h7 h12 h13 h8
  have e : cf y x = cf z x * c x := by
    rw [cf, coDeriv_eq (ctr_hol y) (ctr_hol z) h12 h13, map_mul, mul_comm]; rfl
  rw [h6 h8, map_smul, smul_smul, ← e]
  congr 1
  exact (mul_ringInverse_apply (h7 h8) _).symm

lemma SecAt.congr {η η' : X.S → W} {y : X.S} (h : 𝔤.SecAt η y)
    (h' : ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → η z = η' z) : 𝔤.SecAt η' y := by
  obtain ⟨f, hf, h1⟩ := h
  refine ⟨f, hf, ?_⟩
  filter_upwards [h1, h'] with z h2 h3 h4; rw [← h3 h4, h2 h4]

lemma FrmAt.congr {η η' : X.S → W} {y : X.S} (h : 𝔤.FrmAt η y)
    (h' : ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → η z = η' z) : 𝔤.FrmAt η' y := by
  obtain ⟨f, hf, h1⟩ := h
  refine ⟨f, hf, ?_⟩
  filter_upwards [h1, h'] with z h2 h3 h4; rw [← h3 h4, h2 h4]

lemma SecAt.zero (y : X.S) : 𝔤.SecAt (fun _ => 0) y :=
  ⟨fun _ => 0, SmoothNear.const 0, Eventually.of_forall fun z _ => by simp⟩

lemma FrmAt.zero (y : X.S) : 𝔤.FrmAt (fun _ => 0) y :=
  ⟨fun _ => 0, SmoothNear.const 0, Eventually.of_forall fun z _ => by simp⟩

lemma SecAt.smul_real {η : X.S → W} {y : X.S} (h : 𝔤.SecAt η y) {χ : X.S → ℝ}
    (hχ : SmoothNear χ y) : 𝔤.SecAt (fun z => χ z • η z) y := by
  obtain ⟨f, hf, h1⟩ := h
  refine ⟨fun z => χ z • f z, hχ.smul_real hf, ?_⟩
  filter_upwards [h1] with z h2 h4
  rw [h2 h4, ← Complex.coe_smul, ← Complex.coe_smul, map_smul]

lemma FrmAt.smul_real {η : X.S → W} {y : X.S} (h : 𝔤.FrmAt η y) {χ : X.S → ℝ}
    (hχ : SmoothNear χ y) : 𝔤.FrmAt (fun z => χ z • η z) y := by
  obtain ⟨f, hf, h1⟩ := h
  refine ⟨fun z => χ z • f z, hχ.smul_real hf, ?_⟩
  filter_upwards [h1] with z h2 h4
  rw [h2 h4, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, smul_comm]

/-- Restriction of a function to a small neighbourhood of a point and to the complement of `T`. -/
lemma exists_localize {T : Finset X.S} {P : (X.S → W) → X.S → Prop}
    (hev : ∀ {η y}, P η y → ∀ᶠ z in 𝓝 y, P η z) (hzero : ∀ y, P (fun _ => 0) y)
    (hsm : ∀ {η y}, P η y → ∀ {χ : X.S → ℝ}, SmoothNear χ y → P (fun z => χ z • η z) y)
    (hcg : ∀ {η η' y}, P η y → (∀ᶠ z in 𝓝 y, z ∉ T → η z = η' z) → P η' y)
    {η : X.S → W} {y : X.S} (h : P η y) {N : Set X.S} (hN : N ∈ 𝓝 y) :
    ∃ η' : X.S → W, (∀ z ∈ T, η' z = 0) ∧ (∀ z, P η' z) ∧ (∀ᶠ z in 𝓝 y, z ∉ T → η' z = η z) ∧
      ∃ N' ⊆ N, IsClosed N' ∧ ∀ z ∉ N', η' z = 0 := by
  classical
  obtain ⟨O, hO, hOo, hyO⟩ := mem_nhds_iff.1 (inter_mem (hev h) hN)
  obtain ⟨χ, h1, h2, h3⟩ := exists_cut (X := X) isClosed_singleton hOo (singleton_subset_iff.2 hyO)
  have hc : ∀ x, SmoothNear χ x := fun x => Eventually.of_forall fun z => h1 z
  have h0 : ∀ z ∉ tsupport χ, χ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  refine ⟨fun z => if z ∈ T then 0 else χ z • η z, fun z hz => if_pos hz, fun z => ?_, ?_,
    tsupport χ, fun z hz => (hO (h3 hz)).2, isClosed_tsupport χ, fun z hz => ?_⟩
  · by_cases hz : z ∈ tsupport χ
    · refine hcg (hsm (hO (h3 hz)).1 (hc z)) (Eventually.of_forall fun x hx => (if_neg hx).symm)
    · refine hcg (hzero z) ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with x hx hxT
      rw [if_neg hxT, h0 x hx, zero_smul]
  · filter_upwards [h2 y rfl] with z hz hzT
    rw [if_neg hzT, hz, one_smul]
  · beta_reduce; rw [h0 z hz, zero_smul, ite_self]

variable (𝔤) in
/-- **A section with a given germ**, zero off a given neighbourhood. -/
theorem exists_sec_near {f : X.S → W} {y : X.S} (hf : SmoothNear f y) {N : Set X.S} (hN : N ∈ 𝓝 y) :
    ∃ η ∈ 𝔤.sec, (∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → η z = 𝔤.g y z (f z)) ∧
      ∃ N' ⊆ N, IsClosed N' ∧ ∀ z ∉ N', η z = 0 := by
  obtain ⟨η, h1, h2, h3, h4⟩ := exists_localize (P := 𝔤.SecAt)
    (fun h => h.eventually) SecAt.zero (fun h _ h' => h.smul_real h') (fun h h' => h.congr h')
    (η := fun z => 𝔤.g y z (f z)) ⟨f, hf, Eventually.of_forall fun _ _ => rfl⟩ hN
  exact ⟨η, ⟨h1, h2⟩, h3, h4⟩

variable (𝔤) in
/-- **A form with a given germ**, zero off a given neighbourhood. -/
theorem exists_frm_near {f : X.S → W} {y : X.S} (hf : SmoothNear f y) {N : Set X.S} (hN : N ∈ 𝓝 y) :
    ∃ θ ∈ 𝔤.frm, (∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → θ z = cf y z • 𝔤.g y z (f z)) ∧
      ∃ N' ⊆ N, IsClosed N' ∧ ∀ z ∉ N', θ z = 0 := by
  obtain ⟨η, h1, h2, h3, h4⟩ := exists_localize (P := 𝔤.FrmAt)
    (fun h => h.eventually) FrmAt.zero (fun h _ h' => h.smul_real h') (fun h h' => h.congr h')
    (η := fun z => cf y z • 𝔤.g y z (f z)) ⟨f, hf, Eventually.of_forall fun _ _ => rfl⟩ hN
  exact ⟨η, ⟨h1, h2⟩, h3, h4⟩

/-! ## 2. The operator -/

open Classical in
variable (𝔤) in
/-- `D η` at `z`: `g ∂̄(g⁻¹ η)` for the frame `g = g z`. -/
def dfun (η : X.S → W) (z : X.S) : W :=
  if z ∈ 𝔤.T then 0 else 𝔤.g z z (dbarS (fun x => Ring.inverse (𝔤.g z x) (η x)) z)

lemma dfun_of_mem {η : X.S → W} {z : X.S} (hz : z ∈ 𝔤.T) : 𝔤.dfun η z = 0 := if_pos hz

/-- **`D((g y) f) = (g y) ∂̄f`** near `y`. -/
theorem dfun_eq {η f : X.S → W} {y : X.S} (hf : SmoothNear f y)
    (h : ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → η z = 𝔤.g y z (f z)) :
    ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → 𝔤.dfun η z = cf y z • 𝔤.g y z (surfaceDbar (ctr y) f z) := by
  filter_upwards [eventually_eventually_nhds.2 h, 𝔤.hol y, hf.eventually_near,
    eventually_mem_ctr y] with z h1 h2 h3 h4 hzT
  have h5 : (fun x => Ring.inverse (𝔤.g z x) (η x)) =ᶠ[𝓝 z]
      fun x => (Ring.inverse (𝔤.g z x) * 𝔤.g y x) (f x) := by
    filter_upwards [h1, eventually_notMem_finset hzT] with x h6 h7
    rw [h6 h7]; rfl
  rw [dfun, if_neg hzT, dbarS_congr h5, dbarS_clm_apply (h2 hzT) h3]
  change 𝔤.g z z (Ring.inverse (𝔤.g z z) (𝔤.g y z _)) = _
  rw [mul_ringInverse_apply ((𝔤.unit z).self_of_nhds hzT), dbarS_eq_surfaceDbar (ctr_hol y) h4 h3,
    map_smul]
  rfl

lemma dfun_congr {η η' : X.S → W} {z : X.S} (h : ∀ᶠ x in 𝓝 z, x ∉ 𝔤.T → η x = η' x) :
    𝔤.dfun η z = 𝔤.dfun η' z := by
  by_cases hz : z ∈ 𝔤.T
  · rw [dfun_of_mem hz, dfun_of_mem hz]
  rw [dfun, dfun, if_neg hz, if_neg hz]
  congr 1
  refine dbarS_congr ?_
  filter_upwards [h, eventually_notMem_finset hz] with x h1 h2; rw [h1 h2]

lemma dfun_mem {η : X.S → W} (h : η ∈ 𝔤.sec) : 𝔤.dfun η ∈ 𝔤.frm := by
  refine ⟨fun z hz => dfun_of_mem hz, fun y => ?_⟩
  obtain ⟨f, hf, h1⟩ := h.2 y
  exact ⟨_, smoothNear_surfaceDbar (ctr_hol y) (mem_ctr y) hf, dfun_eq hf h1⟩

variable (𝔤) in
/-- **The operator `∂̄`** from the smooth sections to the smooth forms. -/
def D : 𝔤.sec →ₗ[ℂ] 𝔤.frm where
  toFun η := ⟨𝔤.dfun η.1, dfun_mem η.2⟩
  map_add' η η' := by
    refine Subtype.ext (funext fun z => ?_)
    change 𝔤.dfun (η.1 + η'.1) z = 𝔤.dfun η.1 z + 𝔤.dfun η'.1 z
    by_cases hz : z ∈ 𝔤.T
    · simp only [dfun_of_mem hz, add_zero]
    obtain ⟨f, hf, h⟩ := η.2.2 z
    obtain ⟨f', hf', h'⟩ := η'.2.2 z
    have h1 := (dfun_eq hf h).self_of_nhds hz
    have h2 := (dfun_eq hf' h').self_of_nhds hz
    have h3 := (dfun_eq (𝔤 := 𝔤) (η := η.1 + η'.1) (hf.add hf') (by
      filter_upwards [h, h'] with x h3 h4 h5
      rw [Pi.add_apply, h3 h5, h4 h5, map_add])).self_of_nhds hz
    rw [h1, h2, h3, ← smul_add, ← map_add]
    congr 2
    exact dbarW_add (hf.differentiableAt (ctr_hol z) (mem_ctr z))
      (hf'.differentiableAt (ctr_hol z) (mem_ctr z))
  map_smul' c η := by
    refine Subtype.ext (funext fun z => ?_)
    change 𝔤.dfun (c • η.1) z = c • 𝔤.dfun η.1 z
    by_cases hz : z ∈ 𝔤.T
    · simp only [dfun_of_mem hz, smul_zero]
    obtain ⟨f, hf, h⟩ := η.2.2 z
    have h1 := (dfun_eq hf h).self_of_nhds hz
    have h3 := (dfun_eq (𝔤 := 𝔤) (η := c • η.1) ((SmoothNear.const c).smulC hf) (by
      filter_upwards [h] with x h3 h5
      rw [Pi.smul_apply, h3 h5, map_smul])).self_of_nhds hz
    have h4 : surfaceDbar (ctr z) (fun z => c • f z) z = c • surfaceDbar (ctr z) f z :=
      dbarW_clm_apply (h := fun _ => c • ContinuousLinearMap.id ℂ W)
        (differentiableAt_const _) (hf.differentiableAt (ctr_hol z) (mem_ctr z))
    rw [h1, h3, h4, map_smul, smul_comm c]

lemma D_val (η : 𝔤.sec) : (𝔤.D η).1 = 𝔤.dfun η.1 := rfl

variable (𝔤) in
/-- The index over `ℂ`. -/
def index : ℤ := linIndex 𝔤.D

variable (𝔤) in
/-- The kernel and the cokernel are finite-dimensional. -/
def IsFinite : Prop := HasFiniteIndex 𝔤.D

/-- `D η` vanishes off a closed set outside of which `η` vanishes. -/
lemma dfun_eq_zero {η : X.S → W} {z : X.S} (h : ∀ᶠ x in 𝓝 z, x ∉ 𝔤.T → η x = 0) :
    𝔤.dfun η z = 0 := by
  by_cases hz : z ∈ 𝔤.T
  · exact dfun_of_mem hz
  · have h1 := (dfun_eq (𝔤 := 𝔤) (η := η) (f := fun _ => 0) (SmoothNear.const (0 : W)) (y := z)
      (h.mono fun x hx hxT => by rw [hx hxT, map_zero])).self_of_nhds hz
    rw [h1, surfaceDbar, dbarW_eq, fderiv_fun_const]
    simp

end FrameSystem

/-! ## 3. Isomorphisms -/

/-- **An isomorphism of frame systems**: linear maps `M z`, invertible off `T`, which transform the
frames into each other up to invertible holomorphic matrices. -/
structure FrameSystem.Iso (𝔤 𝔤' : FrameSystem X W) where
  M : X.S → W →L[ℂ] W
  same : 𝔤.T = 𝔤'.T
  unit : ∀ z ∉ 𝔤.T, IsUnit (M z)
  frame : ∀ y, ∃ h : X.S → W →L[ℂ] W, HolAtW h y ∧ IsUnit (h y) ∧
    ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → 𝔤'.g y z = M z * 𝔤.g y z * h z

lemma eventually_isUnit_of_hol {h : X.S → W →L[ℂ] W} {y : X.S} (hh : HolAtW h y)
    (hu : IsUnit (h y)) : ∀ᶠ z in 𝓝 y, IsUnit (h z) :=
  hh.continuousAt.eventually (Units.isOpen.mem_nhds hu)

lemma isUnit_ringInverse {L : W →L[ℂ] W} (h : IsUnit L) : IsUnit (Ring.inverse L) := by
  obtain ⟨U, rfl⟩ := h; rw [Ring.inverse_unit]; exact (U⁻¹).isUnit

namespace FrameSystem.Iso

variable {𝔤 𝔤' : FrameSystem X W} (Φ : Iso 𝔤 𝔤')

/-- The inverse isomorphism. -/
def symm : Iso 𝔤' 𝔤 where
  M z := Ring.inverse (Φ.M z)
  same := Φ.same.symm
  unit z hz := isUnit_ringInverse (Φ.unit z (by rwa [Φ.same]))
  frame y := by
    obtain ⟨h, h1, h2, h3⟩ := Φ.frame y
    refine ⟨fun z => Ring.inverse (h z), h1.inverse h2, isUnit_ringInverse h2, ?_⟩
    filter_upwards [h3, eventually_isUnit_of_hol h1 h2] with z h4 h5 hz
    have hz' : z ∉ 𝔤.T := by rwa [Φ.same]
    rw [h4 hz', ← mul_assoc, ← mul_assoc, Ring.inverse_mul_cancel _ (Φ.unit z hz'), one_mul,
      mul_assoc, Ring.mul_inverse_cancel _ h5, mul_one]

open Classical in
/-- `M η`, off `T`. -/
def map (η : X.S → W) (z : X.S) : W := if z ∈ 𝔤.T then 0 else Φ.M z (η z)

lemma map_symm_map {η : X.S → W} (h0 : ∀ z ∈ 𝔤.T, η z = 0) : Φ.symm.map (Φ.map η) = η := by
  funext z
  by_cases hz : z ∈ 𝔤.T
  · rw [map, if_pos (by rwa [← Φ.same]), h0 z hz]
  · rw [map, if_neg (by rwa [← Φ.same]), map, if_neg hz]
    exact ringInverse_mul_apply (Φ.unit z hz) _

/-- `M` maps germs of sections to germs of sections. -/
lemma sec_germ {η f : X.S → W} {y : X.S} {H : X.S → W →L[ℂ] W} (hH : HolAtW H y)
    (hu : IsUnit (H y)) (h3 : ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → 𝔤'.g y z = Φ.M z * 𝔤.g y z * H z)
    (h1 : ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → η z = 𝔤.g y z (f z)) :
    ∀ᶠ z in 𝓝 y, z ∉ 𝔤'.T → Φ.map η z = 𝔤'.g y z (Ring.inverse (H z) (f z)) := by
  filter_upwards [h1, h3, eventually_isUnit_of_hol hH hu] with z h4 h5 h6 hz
  have hz' : z ∉ 𝔤.T := by rwa [Φ.same]
  rw [map, if_neg hz', h4 hz', h5 hz']
  change _ = Φ.M z (𝔤.g y z (H z (Ring.inverse (H z) (f z))))
  rw [mul_ringInverse_apply h6]

lemma map_mem_sec {η : X.S → W} (h : η ∈ 𝔤.sec) : Φ.map η ∈ 𝔤'.sec := by
  refine ⟨fun z hz => if_pos (by rwa [Φ.same]), fun y => ?_⟩
  obtain ⟨f, hf, h1⟩ := h.2 y
  obtain ⟨H, hH, hu, h3⟩ := Φ.frame y
  exact ⟨fun z => Ring.inverse (H z) (f z), (hH.inverse hu).smoothNear.clm_applyC hf,
    Φ.sec_germ hH hu h3 h1⟩

lemma map_mem_frm {η : X.S → W} (h : η ∈ 𝔤.frm) : Φ.map η ∈ 𝔤'.frm := by
  refine ⟨fun z hz => if_pos (by rwa [Φ.same]), fun y => ?_⟩
  obtain ⟨f, hf, h1⟩ := h.2 y
  obtain ⟨H, hH, hu, h3⟩ := Φ.frame y
  refine ⟨fun z => Ring.inverse (H z) (f z), (hH.inverse hu).smoothNear.clm_applyC hf, ?_⟩
  filter_upwards [h1, h3, eventually_isUnit_of_hol hH hu] with z h4 h5 h6 hz
  have hz' : z ∉ 𝔤.T := by rwa [Φ.same]
  rw [map, if_neg hz', h4 hz', h5 hz', map_smul]
  change _ = cf y z • Φ.M z (𝔤.g y z (H z (Ring.inverse (H z) (f z))))
  rw [mul_ringInverse_apply h6]

lemma map_dfun {η : X.S → W} (h : η ∈ 𝔤.sec) : 𝔤'.dfun (Φ.map η) = Φ.map (𝔤.dfun η) := by
  funext z
  by_cases hz : z ∈ 𝔤.T
  · rw [dfun_of_mem (by rwa [← Φ.same]), map, if_pos hz]
  have hz' : z ∉ 𝔤'.T := by rwa [← Φ.same]
  obtain ⟨f, hf, h1⟩ := h.2 z
  obtain ⟨H, hH, hu, h3⟩ := Φ.frame z
  have hHi := hH.inverse hu
  rw [(dfun_eq (hHi.smoothNear.clm_applyC hf) (Φ.sec_germ hH hu h3 h1)).self_of_nhds hz',
    map, if_neg hz, (dfun_eq hf h1).self_of_nhds hz, h3.self_of_nhds hz, map_smul]
  change cf z z • Φ.M z (𝔤.g z z (H z _)) = _
  have h4 := dbarW_clm_apply (h := fun w => Ring.inverse (H ((ctr z).symm w)))
    (f := fun w => f ((ctr z).symm w)) (z := ctr z z)
    (hHi.read (ctr_hol z) (mem_ctr z)).differentiableAt (hf.differentiableAt (ctr_hol z) (mem_ctr z))
  rw [(ctr z).left_inv (mem_ctr z)] at h4
  have h5 : surfaceDbar (ctr z) (fun z => Ring.inverse (H z) (f z)) z =
      Ring.inverse (H z) (surfaceDbar (ctr z) f z) := h4
  rw [h5, mul_ringInverse_apply hu]

/-- The isomorphism on sections. -/
def mapSec : 𝔤.sec ≃ₗ[ℂ] 𝔤'.sec where
  toFun η := ⟨Φ.map η.1, Φ.map_mem_sec η.2⟩
  map_add' η η' := Subtype.ext (funext fun z => by
    change Φ.map (η.1 + η'.1) z = Φ.map η.1 z + Φ.map η'.1 z
    rw [map, map, map]; split_ifs
    · rw [add_zero]
    · rw [Pi.add_apply, map_add])
  map_smul' c η := Subtype.ext (funext fun z => by
    change Φ.map (c • η.1) z = c • Φ.map η.1 z
    rw [map, map]; split_ifs
    · rw [smul_zero]
    · rw [Pi.smul_apply, map_smul])
  invFun η := ⟨Φ.symm.map η.1, Φ.symm.map_mem_sec η.2⟩
  left_inv η := Subtype.ext (Φ.map_symm_map η.2.1)
  right_inv η := Subtype.ext (by
    funext z
    change Φ.map (Φ.symm.map η.1) z = η.1 z
    by_cases hz : z ∈ 𝔤.T
    · rw [map, if_pos hz, η.2.1 z (by rwa [← Φ.same])]
    · rw [map, if_neg hz, map, if_neg (by rwa [← Φ.same])]
      exact mul_ringInverse_apply (Φ.unit z hz) _)

/-- The isomorphism on forms. -/
def mapFrm : 𝔤.frm ≃ₗ[ℂ] 𝔤'.frm where
  toFun η := ⟨Φ.map η.1, Φ.map_mem_frm η.2⟩
  map_add' η η' := Subtype.ext (funext fun z => by
    change Φ.map (η.1 + η'.1) z = Φ.map η.1 z + Φ.map η'.1 z
    rw [map, map, map]; split_ifs
    · rw [add_zero]
    · rw [Pi.add_apply, map_add])
  map_smul' c η := Subtype.ext (funext fun z => by
    change Φ.map (c • η.1) z = c • Φ.map η.1 z
    rw [map, map]; split_ifs
    · rw [smul_zero]
    · rw [Pi.smul_apply, map_smul])
  invFun η := ⟨Φ.symm.map η.1, Φ.symm.map_mem_frm η.2⟩
  left_inv η := Subtype.ext (Φ.map_symm_map η.2.1)
  right_inv η := Subtype.ext (by
    funext z
    change Φ.map (Φ.symm.map η.1) z = η.1 z
    by_cases hz : z ∈ 𝔤.T
    · rw [map, if_pos hz, η.2.1 z (by rwa [← Φ.same])]
    · rw [map, if_neg hz, map, if_neg (by rwa [← Φ.same])]
      exact mul_ringInverse_apply (Φ.unit z hz) _)

include Φ in
/-- **Isomorphic systems have the same index.** -/
theorem index (h : 𝔤.IsFinite) : 𝔤'.IsFinite ∧ 𝔤'.index = 𝔤.index :=
  hasFiniteIndex_conj Φ.mapSec Φ.mapFrm
    (fun η => Subtype.ext (Φ.map_dfun η.2)) h

end FrameSystem.Iso

end GWMemoir.General
